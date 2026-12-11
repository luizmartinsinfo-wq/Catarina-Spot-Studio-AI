#include <QtWidgets>
#include <QAudioOutput>
#include <QNetworkAccessManager>
#include <QNetworkRequest>
#include <QNetworkReply>
#include <QSettings>
#include <QRegularExpression>
#include <QUuid>
#include <QCryptographicHash>
#include <QProcess>
#include <QLibrary>
#ifdef Q_OS_WIN
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#include <wincrypt.h>
#endif
#include <QMediaPlayer>
#include <QTemporaryDir>
#include <QDataStream>
#include <QSaveFile>
#include <QJsonDocument>
#include <QJsonObject>
#include <QJsonArray>
#include <algorithm>
#include <cmath>
#include <functional>
#include <vector>
constexpr int RATE=48000, LIMIT=180;
static bool studioLight=true;
static const QHash<QString,QString>& themeColors(){static const QHash<QString,QString> c{{"#171922","#ffffff"},{"#353745","#e1e0e9"},{"#a2a3b4","#5e6173"},{"#666879","#9a9baa"},{"#a98aff","#5838cf"},{"#161a23","#ffffff"},{"#343846","#e1e2e9"},{"#afb1bf","#56596b"},{"#a381ff","#5938d2"},{"#58a9df","#237db4"},{"#e5ae62","#ae680d"},{"#242733","#f0f1f5"},{"#777b8e","#676a7a"},{"#333541","#d8dae4"},{"#56596b","#aeb2c3"},{"#ff7777","#d52b47"},{"#d9baff","#7440c9"},{"#79e0b8","#138460"},{"#b2f0d6","#146c54"},{"#ffd17a","#b27815"},{"#f1edf9","#30215f"},{"#171a24","#f8f8fb"},{"#424552","#d7d9e3"},{"#9da0b3","#626575"},{"#373b4a","#dedfe7"},{"#535769","#a1a4b2"},{"#a891f6","#6545cf"},{"#d4cce9","#4a3a72"},{"#eeedf6","#202133"},{"#a0a1b1","#5d6071"},{"#7154e5","#5633cc"},{"#393056","#e9e3fd"},{"#252733","#f0eff5"},{"#aaaaba","#55586a"},{"#393b48","#dcdde6"},{"#9777f1","#6b48e2"},{"#a6a4c1","#55586c"},{"#b49aff","#5d38cb"},{"#f0b971","#9b600c"},{"#74cfa3","#167c58"},{"#c4a8ff","#5634c5"},{"#c8adff","#4d2dbb"},{"#aaa9b6","#505368"},{"#65519a","#c6b9ed"},{"#191b23","#ffffff"}};return c;}
static QColor studioColor(const char* s){QString key=QString::fromLatin1(s);return QColor(studioLight?themeColors().value(key,key):key);}
static QString studioCss(QString css){
 if(!studioLight)return css;
 static const QRegularExpression re("#[0-9a-fA-F]{6}\\b");
 QString result;int at=0;auto it=re.globalMatch(css);
 while(it.hasNext()){auto m=it.next();result+=css.mid(at,m.capturedStart()-at)+themeColors().value(m.captured(),m.captured());at=m.capturedEnd();}
 return result+css.mid(at);
}
static void studioStyle(QWidget* w,QString css){w->setStyleSheet(studioCss(css));}

struct GainPoint {double time=0,db=0;};
struct WavePeak {float low=0,high=0;};
struct Clip {
 QString path; int track=0, rate=0, channels=0;
 QVector<float> pcm;
 QVector<WavePeak> peakCache;
 QVector<GainPoint> automation;
 double start=0, trim=0, length=0, gain=0, fadeIn=0, fadeOut=0;
 double duration() const {return std::max(0.,std::min(length,double(pcm.size()/channels)/rate-trim));}
};
static constexpr int PEAK_BLOCK=64;
static void buildPeakCache(Clip& c){
 c.peakCache.clear();if(c.channels<1)return;int frames=int(c.pcm.size()/c.channels);
 c.peakCache.resize(((frames+PEAK_BLOCK-1)/PEAK_BLOCK)*c.channels);const auto& pcm=c.pcm;
 for(int a=0;a<frames;a+=PEAK_BLOCK)for(int ch=0;ch<c.channels;ch++){
  WavePeak peak;for(int j=a;j<std::min(frames,a+PEAK_BLOCK);j++){float x=pcm[j*c.channels+ch];peak.low=std::min(peak.low,x);peak.high=std::max(peak.high,x);}c.peakCache[(a/PEAK_BLOCK)*c.channels+ch]=peak;
 }
}
static WavePeak rawPeak(const Clip& c,int a,int b,int ch){
 WavePeak peak;int frames=int(c.pcm.size()/c.channels);a=std::clamp(a,0,frames);b=std::clamp(b,a,frames);
 const auto& pcm=c.pcm;const auto& cache=c.peakCache;
 while(a<b){if(a%PEAK_BLOCK==0&&b-a>=PEAK_BLOCK&&cache.size()>(a/PEAK_BLOCK)*c.channels+ch){auto v=cache.at((a/PEAK_BLOCK)*c.channels+ch);peak.low=std::min(peak.low,v.low);peak.high=std::max(peak.high,v.high);a+=PEAK_BLOCK;}
  else{float v=pcm[a*c.channels+ch];peak.low=std::min(peak.low,v);peak.high=std::max(peak.high,v);a++;}}
 return peak;
}
static std::vector<Clip> removeClipRegion(const Clip& source,double from,double to,bool closeGap){
 double len=source.duration();double a=std::clamp(from-source.start,0.,len),b=std::clamp(to-source.start,a,len);
 if(b-a<.001)return {source};std::vector<Clip> result;
 if(a>.001){Clip left=source;left.length=a;left.fadeIn=std::min(left.fadeIn,a);left.fadeOut=std::min(.005,a/2);result.push_back(std::move(left));}
 if(len-b>.001){Clip right=source;right.start=source.start+(closeGap?a:b);right.trim=source.trim+b;right.length=len-b;right.fadeIn=std::min(.005,right.length/2);right.fadeOut=std::min(right.fadeOut,right.length);result.push_back(std::move(right));}
 return result;
}
static bool loadWav(QString path,Clip &c){
 QFile f(path); if(!f.open(QIODevice::ReadOnly))return false;
 QDataStream d(&f);d.setByteOrder(QDataStream::LittleEndian);
 char id[4];quint32 size=0,hz=0,br=0;quint16 fmt=0,ch=0,align=0,bits=0;QByteArray data;
 if(d.readRawData(id,4)!=4||QByteArray(id,4)!="RIFF")return false;
 d>>size;if(d.readRawData(id,4)!=4||QByteArray(id,4)!="WAVE")return false;
 while(f.bytesAvailable()>=8){
  if(d.readRawData(id,4)!=4)return false;d>>size;
  qint64 next=f.pos()+qint64(size)+(size%2);if(f.pos()+qint64(size)>f.size())return false;
  QByteArray tag(id,4);
  if(tag=="fmt "&&size>=16)d>>fmt>>ch>>hz>>br>>align>>bits;
  if(tag=="data"){if(size>128u*1024*1024)return false;data=f.read(size);}
  if(!f.seek(next))break;
 }
 if(fmt!=1||bits!=16||(ch!=1&&ch!=2)||hz<8000||hz>192000||data.isEmpty()||data.size()%(2*ch))return false;
 if(data.size()/(2*ch)>qint64(hz)*LIMIT)return false;
 c.path=path;c.channels=ch;c.rate=int(hz);c.pcm.resize(size_t(data.size()/2));c.length=double(c.pcm.size()/ch)/hz;
 const auto*p=reinterpret_cast<const unsigned char*>(data.constData());
 for(size_t i=0;i<c.pcm.size();i++){int n=int(p[2*i])|(int(p[2*i+1])<<8);if(n>=32768)n-=65536;c.pcm[i]=n/32768.f;}buildPeakCache(c);return true;
}
static bool writeWav(QString path,const std::vector<float>&samples){
 QSaveFile f(path);if(!f.open(QIODevice::WriteOnly))return false;
 QDataStream d(&f);d.setByteOrder(QDataStream::LittleEndian);quint32 bytes=quint32(samples.size()*2);
 d.writeRawData("RIFF",4);d<<quint32(36+bytes);d.writeRawData("WAVEfmt ",8);
 d<<quint32(16)<<quint16(1)<<quint16(2)<<quint32(RATE)<<quint32(RATE*4)<<quint16(4)<<quint16(16);
 d.writeRawData("data",4);d<<bytes;
 for(float x:samples)d<<qint16(std::lround(std::clamp(x,-1.f,.999969f)*32768.f));
 return d.status()==QDataStream::Ok&&f.commit();
}
struct Fx{
 double threshold=-20,ratio=3,body=3,air=2,makeup=3;
 bool active=true,duck=true,master=true;
 double hp=75,attackMs=8,releaseMs=120,knee=6,deess=3,saturation=8,ceiling=-1,duckDb=-10;
 bool limiter=true;
};
struct RenderStats{double peakDb=-120,rmsDb=-120,maxGR=0,maxDeess=0,maxLimiter=0;bool clipped=false;};
static float amp(double db){return float(std::pow(10.,db/20.));}
static double dbLevel(double x){return 20*std::log10(std::max(1e-6,x));}
struct Biquad {
 double b0=1,b1=0,b2=0,a1=0,a2=0,z1=0,z2=0;
 float tick(float x){double y=b0*x+z1;z1=b1*x-a1*y+z2;z2=b2*x-a2*y;return float(y);}
 static Biquad make(int type,double hz,double q,double gain=0){
  const double w=6.283185307179586*hz/RATE,c=std::cos(w),sn=std::sin(w),alpha=sn/(2*q),A=std::pow(10.,gain/40.);
  double b0,b1,b2,a0,a1,a2;
  if(type==0){b0=(1+c)/2;b1=-(1+c);b2=b0;a0=1+alpha;a1=-2*c;a2=1-alpha;}
  else {b0=1+alpha*A;b1=-2*c;b2=1-alpha*A;a0=1+alpha/A;a1=-2*c;a2=1-alpha/A;}
  return {b0/a0,b1/a0,b2/a0,a1/a0,a2/a0,0,0};
 }
};
struct LoudnessResult {double lufs=-120,peak=-120,rms=-120;bool valid=false;};
static LoudnessResult measureLoudness(const std::vector<float>& audio){
 LoudnessResult result;int frames=int(audio.size()/2);if(frames<1)return result;
 // K weighting coefficients for 48 kHz stereo; 400 ms blocks, 100 ms hop.
 Biquad shelf[2],high[2];for(int k=0;k<2;k++){
  shelf[k]={1.53512485958697,-2.69169618940638,1.19839281085285,-1.69065929318241,.73248077421585,0,0};
  high[k]={1,-2,1,-1.99004745483398,.99007225036621,0,0};
 }
 const int window=RATE*4/10,hop=RATE/10;std::vector<double> ring(window,0),blocks;double sum=0,energy=0,peak=0;
 for(int i=0;i<frames;i++){double power=0;for(int k=0;k<2;k++){float x=audio[size_t(i)*2+k];peak=std::max(peak,double(std::abs(x)));energy+=double(x)*x;double y=high[k].tick(shelf[k].tick(x));power+=y*y;}
  sum+=power-ring[i%window];ring[i%window]=power;
  if(i+1>=window&&(i+1-window)%hop==0)blocks.push_back(std::max(0.,sum/window));
 }
 result.peak=dbLevel(peak);result.rms=dbLevel(std::sqrt(energy/(frames*2.)));
 if(blocks.empty())return result;
 auto level=[](double p){return -.691+10*std::log10(std::max(p,1e-15));};
 double total=0;int n=0;for(double p:blocks)if(level(p)>=-70){total+=p;n++;}
 if(!n)return result;double gate=std::max(-70.,level(total/n)-10);total=0;n=0;
 for(double p:blocks)if(level(p)>=gate){total+=p;n++;}
 if(n){result.lufs=level(total/n);result.valid=true;}return result;
}
static LoudnessResult masterTo(std::vector<float>& audio,double target,double ceiling,bool normalize){
 auto initial=measureLoudness(audio);if(audio.empty())return initial;
 // Constant gain, limited by the sample peak ceiling; no hidden clipping or dynamics changes.
 double gainDb=normalize&&initial.valid?std::clamp(target-initial.lufs,-24.,24.):0.;
 gainDb=std::min(gainDb,ceiling-initial.peak);
 float gain=amp(gainDb);for(float&x:audio)x*=gain;
 return measureLoudness(audio);
}
// DPAPI binds saved credentials to the current Windows user.
static bool protectCredential(const QByteArray& input,QByteArray& output,bool encrypt){
#ifdef Q_OS_WIN
 QLibrary lib("crypt32");if(!lib.load())return false;
 DATA_BLOB src{DWORD(input.size()),reinterpret_cast<BYTE*>(const_cast<char*>(input.constData()))},dst{};
 BOOL ok=FALSE;
 if(encrypt){auto fn=reinterpret_cast<decltype(&CryptProtectData)>(lib.resolve("CryptProtectData"));if(fn)ok=fn(&src,L"Catarina Spot Studio AI",nullptr,nullptr,nullptr,CRYPTPROTECT_UI_FORBIDDEN,&dst);}
 else{auto fn=reinterpret_cast<decltype(&CryptUnprotectData)>(lib.resolve("CryptUnprotectData"));if(fn)ok=fn(&src,nullptr,nullptr,nullptr,nullptr,CRYPTPROTECT_UI_FORBIDDEN,&dst);}
 if(!ok)return false;output=QByteArray(reinterpret_cast<const char*>(dst.pbData),int(dst.cbData));SecureZeroMemory(dst.pbData,dst.cbData);LocalFree(dst.pbData);return true;
#else
 Q_UNUSED(input);Q_UNUSED(output);Q_UNUSED(encrypt);return false;
#endif
}
static QString savedCredential(QString key,QString env){
 QString fromEnv=qEnvironmentVariable(env.toLatin1().constData());if(!fromEnv.isEmpty())return fromEnv;
 QSettings cfg("Catarina","SpotStudioAI");QByteArray encrypted=QByteArray::fromBase64(cfg.value("protected/"+key).toByteArray()),plain;
 if(encrypted.isEmpty()||!protectCredential(encrypted,plain,false))return {};
 QString result=QString::fromUtf8(plain);plain.fill('\0');return result;
}
static bool storeCredentials(QString open,QString google,bool persist){
 QSettings cfg("Catarina","SpotStudioAI");
 if(!persist){cfg.remove("protected");cfg.setValue("rememberCredentials",false);cfg.sync();return cfg.status()==QSettings::NoError;}
 QByteArray a,b;
 if((!open.isEmpty()&&!protectCredential(open.toUtf8(),a,true))||(!google.isEmpty()&&!protectCredential(google.toUtf8(),b,true)))return false;
 cfg.setValue("protected/openai",a.toBase64());cfg.setValue("protected/google",b.toBase64());cfg.setValue("rememberCredentials",true);cfg.sync();return cfg.status()==QSettings::NoError;
}
static QString ffmpegPath(){
 QSettings cfg("Catarina","SpotStudioAI");QString manual=cfg.value("ffmpegPath").toString();if(QFileInfo(manual).isFile())return manual;
 QString local=QCoreApplication::applicationDirPath()+"/ffmpeg.exe";if(QFileInfo(local).isFile())return local;
 return QStandardPaths::findExecutable("ffmpeg");
}
static bool runFFmpeg(const QString& exe,const QStringList& args,QString& error){
 if(exe.isEmpty()){error="FFmpeg não encontrado. Instale-o ou selecione ffmpeg.exe nas configurações de exportação.";return false;}
 QProcess p;p.setProgram(exe);p.setArguments(args);p.setProcessChannelMode(QProcess::MergedChannels);p.start();
 if(!p.waitForStarted(5000)){error=p.errorString();return false;}
 if(!p.waitForFinished(120000)){p.kill();p.waitForFinished(3000);error="Tempo limite do codificador excedido.";return false;}
 if(p.exitStatus()!=QProcess::NormalExit||p.exitCode()!=0){error=QString::fromLocal8Bit(p.readAll()).right(1200);return false;}return true;
}
static bool copyAtomic(const QString& src,const QString& dst){
 QFile input(src);if(!input.open(QIODevice::ReadOnly))return false;QSaveFile output(dst);if(!output.open(QIODevice::WriteOnly))return false;
 while(!input.atEnd()){QByteArray b=input.read(1024*1024);if(b.isEmpty()&&!input.atEnd())return false;if(output.write(b)!=b.size())return false;}
 return input.error()==QFile::NoError&&output.commit();
}
static bool writeMp3(const QString& dst,const std::vector<float>& samples,int bitrate,QString& error){
 QTemporaryDir folder;if(!folder.isValid()){error="Pasta temporária indisponível.";return false;}
 QString wav=folder.filePath("source.wav"),mp3=folder.filePath("encoded.mp3");
 if(!writeWav(wav,samples)){error="Não foi possível preparar o WAV temporário.";return false;}
 if(!runFFmpeg(ffmpegPath(),{"-nostdin","-hide_banner","-loglevel","error","-y","-i",wav,"-map","0:a:0","-c:a","libmp3lame","-b:a",QString::number(bitrate)+"k","-ar","48000",mp3},error))return false;
 if(QFileInfo(mp3).size()<128||!copyAtomic(mp3,dst)){error="Não foi possível salvar o MP3.";return false;}return true;
}
static double compressorReduction(double level,const Fx& fx){
 const double x=level-fx.threshold,k=fx.knee,slope=1-1/fx.ratio;
 if(k<=0)return slope*std::max(0.,x);
 if(x<=-k/2)return 0;
 if(x>=k/2)return slope*x;
 return slope*(x+k/2)*(x+k/2)/(2*k);
}
// Same clip gain/fade law for audio rendering and visual feedback.
// Automation is keyed to source time, so trim, split and duplication preserve the curve.
static double automationDb(const Clip& c,double sourceTime){
 const auto& p=c.automation;if(p.isEmpty())return 0;
 if(sourceTime<=p.first().time)return p.first().db;if(sourceTime>=p.last().time)return p.last().db;
 auto it=std::upper_bound(p.cbegin(),p.cend(),sourceTime,[](double t,const GainPoint& p){return t<p.time;});
 auto a=it-1;double fraction=(sourceTime-a->time)/std::max(1e-9,it->time-a->time);return a->db+(it->db-a->db)*fraction;
}
static float clipGainAt(const Clip& c,double sourceTime){
 return amp(std::clamp(c.gain+automationDb(c,sourceTime),-60.,24.));
}
static QJsonArray automationJson(const Clip& c){
 QJsonArray arr;for(const auto& p:c.automation)arr.append(QJsonObject{{"t",p.time},{"db",p.db}});return arr;
}
static bool readAutomation(Clip& c,const QJsonValue& v){
 if(v.isUndefined()||v.isNull())return true;if(!v.isArray()||v.toArray().size()>128)return false;
 double last=-1,total=double(c.pcm.size()/c.channels)/c.rate;
 for(auto entry:v.toArray()){auto p=entry.toObject();auto t=p.value("t"),db=p.value("db");
  if(!t.isDouble()||!db.isDouble()||!std::isfinite(t.toDouble())||!std::isfinite(db.toDouble())||t.toDouble()<0||t.toDouble()>total+.001||t.toDouble()<=last||db.toDouble()<-84||db.toDouble()>84)return false;
  last=t.toDouble();c.automation.append({std::min(last,total),db.toDouble()});
 }return true;
}
static bool insertGainPoint(Clip& c,double t,double db){
 double end=c.trim+c.duration();t=std::clamp(t,c.trim,end);
 db=std::clamp(db,-84.,84.);
 if(c.automation.isEmpty()){c.automation.append({c.trim,0});if(end-c.trim>1e-6)c.automation.append({end,0});}
 for(auto& p:c.automation)if(std::abs(p.time-t)<.001){p.db=db;return true;}
 if(c.automation.size()>=128)return false;
 auto it=std::lower_bound(c.automation.begin(),c.automation.end(),t,[](const GainPoint& p,double value){return p.time<value;});
 c.automation.insert(it,GainPoint{t,db});return true;
}
static double clipEnvelope(const Clip& c,double t,double duration){
 return std::min({1.,c.fadeIn>0?std::max(0.,t)/c.fadeIn:1.,c.fadeOut>0?std::max(0.,duration-t)/c.fadeOut:1.});
}
static std::vector<float> mix(const std::vector<Clip>&clips,Fx fx,bool onlyVoice=false,RenderStats* stats=nullptr){
 if(stats)*stats=RenderStats{};
 double end=0;for(auto&c:clips)if(!onlyVoice||c.track==0)end=std::max(end,c.start+c.duration());
 int frames=int(std::ceil(std::min(double(LIMIT),end)*RATE));if(frames<=0)return {};
 std::vector<float> v(size_t(frames)*2,0),bg(v.size(),0),effects(onlyVoice?0:v.size(),0);
 for(auto&c:clips){if(onlyVoice&&c.track!=0)continue;int start=int(c.start*RATE),n=std::min(frames-start,int(c.duration()*RATE));if(start<0||n<=0)continue;
 auto &dst=c.track==0?v:c.track==1?bg:effects;float gain=amp(c.gain);
 for(int i=0;i<n;i++){double time=double(i)/RATE;double fade=clipEnvelope(c,time,double(n-1)/RATE);float effectiveGain=c.automation.isEmpty()?gain:clipGainAt(c,c.trim+time);double p=(c.trim+time)*c.rate;int a=int(p),b=std::min(a+1,int(c.pcm.size()/c.channels)-1);if(a<0||a>b)continue;float t=float(p-a);for(int k=0;k<2;k++){int ch=std::min(k,c.channels-1);dst[size_t(start+i)*2+k]+=float(fade)*effectiveGain*((1-t)*c.pcm[size_t(a)*c.channels+ch]+t*c.pcm[size_t(b)*c.channels+ch]);}}
 }
 Biquad hp[2],body[2],presence[2],sibilance[2];
 for(int k=0;k<2;k++){hp[k]=Biquad::make(0,fx.hp,.707);body[k]=Biquad::make(1,210,.75,fx.body);presence[k]=Biquad::make(1,3300,.85,fx.air);sibilance[k]=Biquad::make(0,5500,.707);}
 const double attack=std::exp(-1./(RATE*fx.attackMs*.001)),release=std::exp(-1./(RATE*fx.releaseMs*.001));
 const double essAttack=std::exp(-1./(RATE*.003)),essRelease=std::exp(-1./(RATE*.065));
 const float makeup=amp(fx.makeup),duckTarget=amp(fx.duckDb);
 const double drive=1+fx.saturation*.035;
 double env=0,essEnv=0,gr=0,duck=1,maxGR=0,maxEss=0;
 for(int i=0;i<frames;i++){
  double peak=0,hfPeak=0;float high[2]={};
  for(int k=0;k<2;k++){auto&x=v[size_t(i)*2+k];
   if(fx.active){if(fx.hp>0)x=hp[k].tick(x);x=body[k].tick(x);x=presence[k].tick(x);high[k]=sibilance[k].tick(x);hfPeak=std::max(hfPeak,double(std::abs(high[k])));}
   peak=std::max(peak,double(std::abs(x)));
  }
  double a=peak>env?attack:release;env=a*env+(1-a)*peak;
  double sa=hfPeak>essEnv?essAttack:essRelease;essEnv=sa*essEnv+(1-sa)*hfPeak;
  double essGR=fx.active?std::clamp((dbLevel(essEnv)+32.)*.5,0.,fx.deess):0.;
  double targetGR=fx.active?compressorReduction(dbLevel(env),fx):0.;
  double ga=targetGR>gr?attack:release;gr=ga*gr+(1-ga)*targetGR;
  maxGR=std::max(maxGR,gr);maxEss=std::max(maxEss,essGR);
  const float g=fx.active?amp(-gr)*makeup:1.f,essGain=amp(-essGR);
  float target=fx.duck&&env>.018?duckTarget:1.f;duck+=(target-duck)*(target<duck?.002:.0004);
  for(int k=0;k<2;k++){size_t j=size_t(i)*2+k;float x=v[j];
   if(fx.active){x=(x+(essGain-1)*high[k])*g;if(fx.saturation>0)x=float(std::tanh(drive*x)/drive);}
   v[j]=x+float(bg[j]*duck)+(onlyVoice?0.f:effects[j]);
  }
 }
 if(fx.master){float peak=0;for(float x:v)peak=std::max(peak,std::abs(x));if(peak>1e-6f){float g=std::min(4.f,amp(fx.ceiling)/peak);for(float&x:v)x*=g;}}
 double maxLimiter=0;
 if(fx.limiter){const double cap=amp(fx.ceiling),recover=std::exp(-1./(RATE*.08));double gain=1;
  for(int i=0;i<frames;i++){size_t j=size_t(i)*2;double peak=std::max(std::abs(v[j]),std::abs(v[j+1])),target=std::min(1.,cap/std::max(peak,1e-9));
   gain=target<gain?target:recover*gain+(1-recover)*target;gain=std::min(gain,target);maxLimiter=std::max(maxLimiter,-dbLevel(gain));v[j]*=float(gain);v[j+1]*=float(gain);
  }
 }
 if(stats){double peak=0,energy=0;for(float x:v){peak=std::max(peak,double(std::abs(x)));energy+=double(x)*x;}stats->peakDb=dbLevel(peak);stats->rmsDb=dbLevel(std::sqrt(energy/v.size()));stats->maxGR=maxGR;stats->maxDeess=maxEss;stats->maxLimiter=maxLimiter;stats->clipped=peak>1.;}
 return v;
}
class DynamicsGraph:public QWidget{
public: Fx fx;explicit DynamicsGraph(QWidget*p=nullptr):QWidget(p){setMinimumHeight(170);}
 void paintEvent(QPaintEvent*)override{
  QPainter painter(this);painter.setRenderHint(QPainter::Antialiasing);painter.fillRect(rect(),studioColor("#171922"));
  QRectF r(42,12,std::max(1,width()-57),std::max(1,height()-40));auto point=[&](double x,double y){return QPointF(r.left()+(x+60)/60*r.width(),r.bottom()-(y+60)/60*r.height());};
  painter.setFont(QFont("Segoe UI",8));
  for(int i=-60;i<=0;i+=15){painter.setPen(studioColor("#353745"));painter.drawLine(point(i,-60),point(i,0));painter.drawLine(point(-60,i),point(0,i));painter.setPen(studioColor("#a2a3b4"));painter.drawText(QRectF(point(i,-60).x()-17,r.bottom()+4,34,16),Qt::AlignCenter,QString::number(i));painter.drawText(QRectF(0,point(-60,i).y()-8,36,16),Qt::AlignRight|Qt::AlignVCenter,QString::number(i));}
  painter.setPen(QPen(studioColor("#666879"),1,Qt::DashLine));painter.drawLine(point(-60,-60),point(0,0));
  QPainterPath path;for(int i=0;i<=240;i++){double x=-60+i*.25,y=x-(fx.active?compressorReduction(x,fx):0);if(i==0)path.moveTo(point(x,y));else path.lineTo(point(x,y));}
  painter.setPen(QPen(studioColor("#a98aff"),2.5));painter.drawPath(path);painter.setPen(studioColor("#a2a3b4"));painter.drawText(QRectF(r.left(),height()-16,r.width(),14),Qt::AlignCenter,"Entrada dBFS • curva estática sem ganho de saída");
 }
};
class Timeline:public QWidget{
 enum Mode{Move=0,TrimLeft,TrimRight,FadeIn,FadeOut,Gain,Cursor,Automation};
 int dragPoint=-1;
 bool rangeDrag=false;double rangeAnchor=0;
 int dragIndex=-1,dragMode=Move;double dragX=0,dragY=0,dragStart=0,dragTrim=0,dragLength=0,dragEnd=30,dragGain=0,dragFade=0;bool changed=false,cursorDrag=false;
 double gainY(const QRect& r,double g)const{
  double mid=r.top()+r.height()*.55,top=r.top()+28,bottom=r.bottom()-9;
  return g>=0?mid-(mid-top)*std::min(g,24.)/24.:mid+(bottom-mid)*std::min(-g,60.)/60.;
 }
 double gainAt(const QRect& r,double y)const{
  double mid=r.top()+r.height()*.55,top=r.top()+28,bottom=r.bottom()-9;
  return std::clamp(y<mid?(mid-y)*24/std::max(1.,mid-top):-(y-mid)*60/std::max(1.,bottom-mid),-60.,24.);
 }
 QPointF fadePoint(const Clip& c,const QRect& r,bool out)const{
  double duration=std::max(.001,c.duration());double fade=std::clamp(out?c.fadeOut:c.fadeIn,0.,duration);
  double distance=std::clamp(fade/duration*r.width(),6.,std::max(6.,double(r.width()-7)));
  return QPointF(out?r.right()-distance:r.left()+distance,r.top()+20);
 }
 QPointF automationPoint(const Clip& c,const QRect& r,const GainPoint& point)const{
  double f=(point.time-c.trim)/std::max(.001,c.duration());
  return QPointF(r.left()+std::clamp(f,0.,1.)*std::max(1,r.width()-1),gainY(r,c.gain+point.db));
 }
 int pointAt(const Clip& c,const QRect& r,QPointF pos)const{
  if(!automationMode)return -1;double best=10;int index=-1;
  for(int i=0;i<c.automation.size();i++){const auto&point=c.automation.at(i);if(point.time<c.trim-1e-6||point.time>c.trim+c.duration()+1e-6)continue;
   double d=QLineF(automationPoint(c,r,point),pos).length();if(d<best){best=d;index=i;}}
  return index;
 }
 int modeAt(const Clip& c,const QRect& r,QPointF p)const{
  if(pointAt(c,r,p)>=0)return Automation;
  if(r.width()>30){
   auto a=fadePoint(c,r,false),b=fadePoint(c,r,true);
   double da=QLineF(a,p).length(),db=QLineF(b,p).length();
   if(std::min(da,db)<=9)return da<=db?FadeIn:FadeOut;
   if(!automationMode&&p.x()>r.left()+9&&p.x()<r.right()-9&&std::abs(p.y()-gainY(r,c.gain))<=5)return Gain;
  }
  if(r.width()>18&&std::abs(p.x()-r.left())<=6)return TrimLeft;
  if(r.width()>18&&std::abs(p.x()-r.right())<=6)return TrimRight;
  return Move;
 }
 void placeCursor(double x){
  pos=std::clamp(timeFor(x),0.,std::min(span(),double(LIMIT)));if(seek)seek(pos);update();
 }
public:
 std::vector<Clip>*clips=nullptr;double pos=0;int selected=-1;bool snap=true,adjustedWave=true,automationMode=false,regionMode=false;
 int rangeClip=-1;double rangeStart=0,rangeEnd=0;
 std::function<void()> rangeChanged;std::function<void(int)> zoomBy;std::function<void(int)> panBy;
 bool hasRange()const{return rangeClip>=0&&clips&&rangeClip<int(clips->size())&&rangeEnd-rangeStart>=.001;}
 void clearRange(){rangeClip=-1;rangeStart=rangeEnd=0;rangeDrag=false;if(rangeChanged)rangeChanged();update();}
 std::function<void(int)> selectClip;std::function<void()> beginEdit,endEdit;std::function<void(double)> seek;
 std::function<void(int,double,QPoint)> contextClip;
 Timeline(){setMinimumHeight(250);setMouseTracking(true);setFocusPolicy(Qt::StrongFocus);}
 double span()const{if(dragIndex>=0)return dragEnd;double d=30;if(clips)for(auto&c:*clips)d=std::max(d,c.start+c.duration()+1);return d;}
 int trackHeight()const{return std::max(70,(height()-32)/3);}
 int xFor(double t)const{return 95+int(t/span()*std::max(1,width()-107));}
 double timeFor(double x)const{return (x-95)*span()/std::max(1,width()-107);}
 QRect clipRect(const Clip&c)const{int x=xFor(c.start),end=xFor(c.start+c.duration());return QRect(x,32+c.track*trackHeight()+4,std::max(2,end-x),trackHeight()-8);}
 int hit(QPoint p)const{if(!clips)return -1;for(int i=int(clips->size())-1;i>=0;i--)if(clipRect((*clips)[size_t(i)]).contains(p))return i;return -1;}
 void mousePressEvent(QMouseEvent*e)override{
  if(e->button()!=Qt::LeftButton||!clips)return;setFocus();auto p=e->position().toPoint();int i=hit(p);
  if(p.x()>=95&&(p.y()<32||i<0)){clearRange();cursorDrag=true;placeCursor(p.x());return;}
  if(i<0)return;
  clearRange();selected=i;if(selectClip)selectClip(i);auto&c=(*clips)[size_t(i)];QRect r=clipRect(c);
  if(regionMode||(e->modifiers()&Qt::ShiftModifier)){rangeClip=i;rangeAnchor=std::clamp(timeFor(p.x()),c.start,c.start+c.duration());rangeStart=rangeEnd=rangeAnchor;rangeDrag=true;pos=rangeAnchor;if(seek)seek(pos);if(rangeChanged)rangeChanged();update();return;}
  int mode=modeAt(c,r,e->position());if(mode==Move&&std::abs(p.x()-xFor(pos))<=4){cursorDrag=true;placeCursor(p.x());return;}
  dragEnd=span();dragIndex=i;dragX=e->position().x();dragY=e->position().y();dragStart=c.start;dragTrim=c.trim;dragLength=c.duration();dragGain=c.gain;dragMode=mode;dragPoint=mode==Automation?pointAt(c,r,e->position()):-1;dragFade=mode==FadeIn?c.fadeIn:c.fadeOut;changed=false;update();
 }
 void mouseMoveEvent(QMouseEvent*e)override{
  if(!clips)return;auto p=e->position().toPoint();
  if(rangeDrag&&(e->buttons()&Qt::LeftButton)&&rangeClip>=0&&rangeClip<int(clips->size())){const auto& c=(*clips)[size_t(rangeClip)];double t=std::clamp(timeFor(p.x()),c.start,c.start+c.duration());rangeStart=std::min(rangeAnchor,t);rangeEnd=std::max(rangeAnchor,t);if(rangeChanged)rangeChanged();update();return;}
  if(cursorDrag&&(e->buttons()&Qt::LeftButton)){placeCursor(p.x());return;}
  if(dragIndex<0){
   int i=hit(p);if(i<0){setCursor(p.x()>=95?Qt::IBeamCursor:Qt::ArrowCursor);return;}if(regionMode||(e->modifiers()&Qt::ShiftModifier)){setCursor(Qt::IBeamCursor);setToolTip("Arraste para marcar um trecho; Delete remove a seleção");return;}
   auto&c=(*clips)[size_t(i)];int mode=modeAt(c,clipRect(c),e->position());setCursor(mode==Gain||mode==Automation?Qt::SizeVerCursor:mode==Move?Qt::OpenHandCursor:Qt::SizeHorCursor);
   setToolTip(mode==Automation?"Arraste o ponto para ajustar o volume neste trecho":mode==Gain?"Arraste a linha para ajustar o ganho do clipe":mode==FadeIn?"Arraste o ponto para ajustar o fade-in":mode==FadeOut?"Arraste o ponto para ajustar o fade-out":mode==Move?"Arraste para mover; clique para posicionar o cursor":"Arraste a borda para recortar");return;
  }
  if(!(e->buttons()&Qt::LeftButton)||dragIndex>=int(clips->size()))return;
  double delta=(e->position().x()-dragX)*dragEnd/std::max(1,width()-107);
  if(!changed&&std::hypot(e->position().x()-dragX,e->position().y()-dragY)<3)return;
  if(!changed){if(beginEdit)beginEdit();changed=true;}
  auto&c=(*clips)[size_t(dragIndex)];double total=double(c.pcm.size()/c.channels)/c.rate;
  auto quant=[&](double t){return snap?std::round(t*20)/20:t;};
  if(dragMode==Move)c.start=std::clamp(quant(dragStart+delta),0.,std::max(0.,double(LIMIT)-dragLength));
  else if(dragMode==TrimLeft){double move=std::clamp(quant(dragStart+delta)-dragStart,-std::min(dragStart,dragTrim),std::max(0.,dragLength-.02));c.start=dragStart+move;c.trim=dragTrim+move;c.length=dragLength-move;}
  else if(dragMode==TrimRight)c.length=std::clamp(quant(dragStart+dragLength+delta)-dragStart,std::min(.02,dragLength),std::max(std::min(.02,dragLength),std::min(total-dragTrim,double(LIMIT)-dragStart)));
  else if(dragMode==FadeIn)c.fadeIn=std::clamp(quant(dragFade+delta),0.,std::max(0.,dragLength-c.fadeOut));
  else if(dragMode==FadeOut)c.fadeOut=std::clamp(quant(dragFade-delta),0.,std::max(0.,dragLength-c.fadeIn));
  else if(dragMode==Gain){QRect r=clipRect(c);double y=gainY(r,dragGain)+e->position().y()-dragY;c.gain=std::round(gainAt(r,y)*10)/10.;}
  else if(dragMode==Automation&&dragPoint>=0&&dragPoint<c.automation.size()){
   c.automation[dragPoint].db=std::clamp(std::round((gainAt(clipRect(c),e->position().y())-c.gain)*10)/10.,-84.,84.);
  }
  if(dragMode==TrimLeft||dragMode==TrimRight){c.fadeIn=std::min(c.fadeIn,c.duration());c.fadeOut=std::min(c.fadeOut,c.duration());}
  update();
 }
 void mouseReleaseEvent(QMouseEvent*e)override{
  if(rangeDrag){rangeDrag=false;if(!hasRange())clearRange();return;}
  if(cursorDrag){cursorDrag=false;return;}
  if(dragIndex>=0){int mode=dragMode;dragIndex=-1;if(changed){if(endEdit)endEdit();}else if(mode==Move)placeCursor(e->position().x());changed=false;update();}
 }
 void mouseDoubleClickEvent(QMouseEvent*e)override{
  if(regionMode||!automationMode||e->button()!=Qt::LeftButton||!clips)return;int i=hit(e->position().toPoint());if(i<0)return;
  auto&c=(*clips)[size_t(i)];QRect r=clipRect(c);if(r.width()<30||e->position().y()<r.top()+27)return;
  double t=c.trim+std::clamp(timeFor(e->position().x())-c.start,0.,c.duration());
  double db=std::round((gainAt(r,e->position().y())-c.gain)*10)/10.;if(c.automation.size()>=128&&pointAt(c,r,e->position())<0)return;
  selected=i;if(selectClip)selectClip(i);dragIndex=-1;if(beginEdit)beginEdit();insertGainPoint(c,t,db);if(endEdit)endEdit();update();
 }
 void wheelEvent(QWheelEvent*e)override{int delta=e->angleDelta().y();if(!delta)delta=e->pixelDelta().y();if(e->modifiers()&Qt::ShiftModifier){if(panBy)panBy(-delta);}else if(delta&&zoomBy)zoomBy(delta>0?1:-1);e->accept();}
 void contextMenuEvent(QContextMenuEvent*e)override{
  if(!clips)return;int i=hit(e->pos());if(i<0)return;setFocus();if(rangeClip!=i)clearRange();selected=i;if(selectClip)selectClip(i);update();if(contextClip)contextClip(i,std::clamp(timeFor(e->pos().x()),0.,double(LIMIT)),e->globalPos());
 }
 void paintEvent(QPaintEvent*event)override{
  QPainter p(this);p.fillRect(rect(),studioColor("#161a23"));if(!clips)return;
  const double end=span();const int h=trackHeight();double pixels=double(std::max(1,width()-107))/end;
  double step=1;for(double x:{.01,.02,.05,.1,.2,.5,1.,2.,5.,10.,15.,30.})if(x*pixels>=55){step=x;break;}else step=30;
  for(double t=0;t<=end+.0001;t+=step){int x=xFor(t);p.setPen(studioColor("#343846"));p.drawLine(x,28,x,height());p.setPen(studioColor("#afb1bf"));p.drawText(x+3,19,QString::number(t,'f',step<.1?2:step<1?1:0)+"s");}
  QStringList names={"VOZ","TRILHA","EFEITOS"};QColor colors[]={studioColor("#a381ff"),studioColor("#58a9df"),studioColor("#e5ae62")};
  for(int k=0;k<3;k++){int y=32+k*h;p.fillRect(0,y,90,h-4,studioColor("#242733"));p.setPen(colors[k]);p.drawText(10,y+24,names[k]);p.setPen(studioColor("#777b8e"));p.drawText(10,y+44,"L / R");p.setPen(studioColor("#333541"));p.drawLine(95,y+h-1,width(),y+h-1);}
  for(int idx=0;idx<int(clips->size());idx++){const auto&c=(*clips)[size_t(idx)];QRect r=clipRect(c);if(!r.intersects(event->rect()))continue;QColor col=colors[c.track],fill=col;fill.setAlpha(studioLight?(idx==selected?35:16):(idx==selected?65:27));QLinearGradient bg(r.topLeft(),r.bottomLeft());QColor lower=fill;lower.setAlpha(studioLight?(idx==selected?17:6):(idx==selected?25:12));bg.setColorAt(0,fill);bg.setColorAt(1,lower);p.fillRect(r,bg);p.setPen(QPen(col,idx==selected?2:1));p.drawRect(r.adjusted(0,0,-1,-1));p.save();p.setClipRect(r.adjusted(1,1,-1,-1));
   p.drawText(r.x()+7,r.y()+13,p.fontMetrics().elidedText(QFileInfo(c.path).completeBaseName(),Qt::ElideRight,std::max(1,r.width()-14)));
   int top=r.y()+28,waveH=std::max(6,r.bottom()-top-5),lanes=c.channels==2?2:1,lh=waveH/lanes,total=int(c.pcm.size()/c.channels),cw=r.width(),first=std::max(0,event->rect().left()-r.x()),last=std::min(cw,event->rect().right()-r.x()+1);
   const auto&pcm=c.pcm;
   for(int ch=0;ch<lanes;ch++){
    int cy=top+lh*ch+lh/2;p.setPen(studioColor("#56596b"));p.drawLine(r.left(),cy,r.right(),cy);p.setPen(col);
    const double dur=c.duration();const float gain=adjustedWave?amp(c.gain):1.f;
    for(int i=first;i<last;i++){
     int a=int((c.trim+dur*i/cw)*c.rate),b=std::min(total,std::max(a+1,int((c.trim+dur*(i+1)/cw)*c.rate)));
     WavePeak value=rawPeak(c,a,b,ch);
     double t=dur*(i+.5)/cw;
     float env=adjustedWave?float(clipEnvelope(c,t,std::max(0.,dur-1./RATE))):1.f;
     float actual=adjustedWave&&!c.automation.isEmpty()?clipGainAt(c,c.trim+t):gain;
     float low=value.low*actual*env,high=value.high*actual*env;int scale=std::max(2,lh/2-3);
     p.setPen(low< -1.f||high>1.f?studioColor("#ff7777"):col);
     p.drawLine(r.x()+i,cy-int(std::clamp(high,0.f,1.f)*scale),r.x()+i,cy-int(std::clamp(low,-1.f,0.f)*scale));
    }
   }
   if(cw>30){
    auto fi=fadePoint(c,r,false),fo=fadePoint(c,r,true);
    p.setRenderHint(QPainter::Antialiasing);p.setPen(QPen(studioColor("#d9baff"),1.2));p.setBrush(studioColor("#d9baff"));
    if(c.fadeIn>0)p.drawLine(QPointF(r.left(),r.bottom()-3),fi);if(c.fadeOut>0)p.drawLine(fo,QPointF(r.right(),r.bottom()-3));
    p.drawEllipse(fi,4,4);p.drawEllipse(fo,4,4);
    double gy=gainY(r,c.gain);p.setPen(QPen(studioColor("#79e0b8"),1.6));p.setBrush(studioColor("#79e0b8"));
    if(automationMode){
     QPainterPath curve;curve.moveTo(r.left(),gainY(r,c.gain+automationDb(c,c.trim)));
     for(const auto& pt:c.automation)if(pt.time>=c.trim&&pt.time<=c.trim+c.duration())curve.lineTo(automationPoint(c,r,pt));
     curve.lineTo(r.right(),gainY(r,c.gain+automationDb(c,c.trim+c.duration())));p.drawPath(curve);
     for(const auto& pt:c.automation)if(pt.time>=c.trim&&pt.time<=c.trim+c.duration())p.drawEllipse(automationPoint(c,r,pt),4,4);
    }else{p.drawLine(QPointF(r.left()+7,gy),QPointF(r.right()-7,gy));p.drawEllipse(QPointF(r.center().x(),gy),3.5,3.5);}
    if(cw>95){p.setPen(studioColor("#b2f0d6"));p.drawText(r.left()+10,int(gy)-4,QString("%1 dB").arg(c.gain,0,'f',1));}
    if(idx==selected){p.fillRect(r.left(),r.center().y()-8,4,16,studioLight?QColor("#4d2dbb"):QColor(Qt::white));p.fillRect(r.right()-3,r.center().y()-8,4,16,studioLight?QColor("#4d2dbb"):QColor(Qt::white));}
   }
   if(hasRange()&&rangeClip==idx){int a=xFor(rangeStart),b=xFor(rangeEnd);QRect area(a,r.top()+1,std::max(1,b-a),r.height()-2);p.fillRect(area,QColor(240,190,82,66));p.setPen(QPen(studioColor("#ffd17a"),1.5));p.drawLine(a,r.top(),a,r.bottom());p.drawLine(b,r.top(),b,r.bottom());}
   p.restore();
  }
  p.setPen(QPen(studioColor("#f1edf9"),1));int x=xFor(pos);p.drawLine(x,25,x,height());QPolygon marker;marker<<QPoint(x-6,22)<<QPoint(x+6,22)<<QPoint(x,32);p.setBrush(studioColor("#f1edf9"));p.drawPolygon(marker);
 }
};
class MixOverview:public QWidget{
 struct Peak{float low=0,high=0;};
 std::vector<Peak> values;double duration=0;bool stale=false;double cursor=0;
public:
 std::function<void(double)> seek;
 MixOverview(){setMinimumHeight(58);setMaximumHeight(76);setMouseTracking(true);setCursor(Qt::PointingHandCursor);}
 void setAudio(const std::vector<float>& audio){
  const size_t frames=audio.size()/2;duration=double(frames)/RATE;values.clear();stale=false;
  if(frames){const size_t bins=std::min<size_t>(frames,2048);values.resize(bins);
   for(size_t i=0;i<bins;i++){size_t a=i*frames/bins,b=(i+1)*frames/bins;Peak p;
    for(size_t j=a;j<b;j++)for(int ch=0;ch<2;ch++){float x=audio[j*2+ch];p.low=std::min(p.low,x);p.high=std::max(p.high,x);}values[i]=p;}
  }update();
 }
 void invalidate(){if(!values.empty()){stale=true;update();}}
 void setCursorTime(double t){cursor=t;update();}
 void mousePressEvent(QMouseEvent*e)override{if(e->button()==Qt::LeftButton&&duration>0&&!stale&&seek){seek(std::clamp(e->position().x()/std::max(1,width()),0.,1.)*duration);}}
 void paintEvent(QPaintEvent*)override{
  QPainter p(this);p.fillRect(rect(),studioColor("#171a24"));p.setPen(studioColor("#424552"));p.drawRect(rect().adjusted(0,0,-1,-1));int y=height()/2;
  if(values.empty()){p.setPen(studioColor("#9da0b3"));p.drawText(rect(),Qt::AlignCenter,"Onda final • renderize a mixagem para visualizar");return;}
  p.setPen(studioColor("#373b4a"));p.drawLine(0,y,width(),y);
  for(int x=0;x<width();x++){size_t a=size_t(x)*values.size()/std::max(1,width()),b=std::min(values.size(),std::max(a+1,size_t(x+1)*values.size()/std::max(1,width())));float lo=0,hi=0;for(size_t i=a;i<b;i++){lo=std::min(lo,values[i].low);hi=std::max(hi,values[i].high);}p.setPen(stale?studioColor("#535769"):(lo< -1||hi>1)?studioColor("#ff7777"):studioColor("#a891f6"));p.drawLine(x,y-int(std::clamp(hi,0.f,1.f)*(y-6)),x,y-int(std::clamp(lo,-1.f,0.f)*(y-6)));}
  if(stale){p.fillRect(rect(),studioLight?QColor(255,255,255,160):QColor(15,17,24,125));p.setPen(studioColor("#d4cce9"));p.drawText(rect(),Qt::AlignCenter,"Mixagem alterada • atualize a onda final");}
  else{int x=int(std::clamp(cursor/std::max(.001,duration),0.,1.)*std::max(1,width()-1));p.setPen(studioLight?QColor("#30215f"):QColor("#fff"));p.drawLine(x,0,x,height());}
 }
};
class Studio:public QMainWindow{
 std::vector<Clip> clips;QTemporaryDir temp;QAudioOutput out;QMediaPlayer player;
 QLineEdit*name;QPlainTextEdit*text;QComboBox*preset;QTabWidget*tabs;Timeline*timeline;QTableWidget*table;
 QDoubleSpinBox *threshold,*ratio,*body,*air,*makeup,*hp,*attackMs,*releaseMs,*knee,*deess,*saturation,*ceiling,*duckDb;QCheckBox *enabled,*duck,*master,*limiter;
 QDialog* processorDialog=nullptr;
 MixOverview* mixOverview=nullptr;
 void invalidateMixOverview(){if(mixOverview)mixOverview->invalidate();}
 void compareVoiceWave(){
  if(projectEnd(clips,true)<=0){msg("Adicione uma locução ao editor primeiro.");return;}
  Fx dry=settings();dry.active=false;dry.duck=false;dry.master=false;dry.limiter=false;
  Fx wet=settings();wet.duck=false;wet.master=false;
  auto before=mix(clips,dry,true),after=mix(clips,wet,true);
  if(before.empty()||after.empty()){msg("Não foi possível renderizar a voz.");return;}
  auto raw=measureLoudness(before),processed=measureLoudness(after);
  QDialog d(this);d.setWindowTitle("Comparação de ondas • voz");d.resize(850,370);auto*l=new QVBoxLayout(&d);l->setContentsMargins(22,20,22,20);l->addWidget(heading("Voz antes e depois do processamento",20));
  l->addWidget(muted("Mesmo ganho, recortes, fades e automação nas duas versões. A segunda usa o processador atual da voz, sem normalização global. Ondas renderizadas de áudio real, na mesma escala."));
  auto*top=new MixOverview;auto*bottom=new MixOverview;top->setAudio(before);bottom->setAudio(after);
  l->addWidget(heading(QString("A • Sem processador | RMS %1 dBFS | Pico %2 dBFS").arg(raw.rms,0,'f',1).arg(raw.peak,0,'f',1),14));l->addWidget(top);
  l->addWidget(heading(QString("B • Processada | RMS %1 dBFS | Pico %2 dBFS").arg(processed.rms,0,'f',1).arg(processed.peak,0,'f',1),14));l->addWidget(bottom);
  auto*row=new QHBoxLayout;l->addLayout(row);
  smallButton(row,"▶ Ouvir A",[this]{play(true,true);});smallButton(row,"▶ Ouvir B",[this]{play(true,false);});smallButton(row,"■ Parar",[this]{stopKeepCursor();});row->addStretch();smallButton(row,"Fechar",[&]{d.accept();});d.exec();stopKeepCursor();
 }
 void renderOverview(){RenderStats st;auto audio=mix(clips,settings(),false,&st);if(audio.empty()){msg("Importe áudio primeiro.");return;}mixOverview->setAudio(audio);mixOverview->setCursorTime(timeline->pos);reportRender(st,"Onda final renderizada");}

 DynamicsGraph* dynamicsGraph=nullptr;
 QLabel *processorStats=nullptr,*processorSummary=nullptr;
 void updateProcessorGraph(){invalidateMixOverview();if(dynamicsGraph){dynamicsGraph->fx=settings();dynamicsGraph->update();}if(processorSummary)processorSummary->setText(QString("Compressor %1:1  •  Corpo %2 dB  •  Presença %3 dB  •  %4").arg(ratio->value(),0,'f',1).arg(body->value(),0,'f',1).arg(air->value(),0,'f',1).arg(enabled->isChecked()?"Ativo":"Bypass"));}
 void setProcessorPreset(int index){
  const double p[6][13]={
   {-20,3,3,2,3,75,8,120,6,3,8,-1,-10},
   {-24,4,5,3,4,65,5,130,6,4,13,-1,-12},
   {-25,5,3,5,4,85,4,90,5,5,15,-1,-11},
   {-14,2,1,1,0,65,15,180,8,2,0,-1,-8},
   {-26,5,0,6,4,110,5,100,6,5,5,-1,-13},
   {-18,2.5,2,2,2,75,12,150,8,3,3,-1,-10}};
  if(index<0||index>=6)return;
  QDoubleSpinBox* controls[]={threshold,ratio,body,air,makeup,hp,attackMs,releaseMs,knee,deess,saturation,ceiling,duckDb};for(int i=0;i<13;i++)controls[i]->setValue(p[index][i]);
  updateProcessorGraph();
 }
 static QString responseText(const QByteArray& bytes){
  auto root=QJsonDocument::fromJson(bytes).object();if(root.value("status").toString()!="completed")return {};
  QString result;for(auto item:root.value("output").toArray()){auto o=item.toObject();if(o.value("type").toString()!="message")continue;
   for(auto part:o.value("content").toArray()){auto p=part.toObject();if(p.value("type").toString()=="refusal")return {};if(p.value("type").toString()=="output_text")result+=p.value("text").toString();}}
  return result.trimmed();
 }
 static bool trimVoiceEdges(Clip& c){
  if(c.track!=0||c.channels<1||c.rate<1)return false;
  const int count=int(c.pcm.size()/c.channels),first=std::clamp(int(c.trim*c.rate),0,count),last=std::clamp(int((c.trim+c.duration())*c.rate),first,count);
  int a=first,b=last-1;const float threshold=.008f;const auto& pcm=c.pcm;
  auto audible=[&](int i){for(int ch=0;ch<c.channels;ch++)if(std::abs(pcm[i*c.channels+ch])>=threshold)return true;return false;};
  while(a<last&&!audible(a))a++;while(b>a&&!audible(b))b--;
  if(a>=last)return false;
  const int pad=int(c.rate*.12);a=std::max(first,a-pad);b=std::min(last-1,b+pad);
  if(a==first&&b==last-1)return false;
  c.trim=double(a)/c.rate;c.length=double(b-a+1)/c.rate;c.fadeIn=std::min(c.fadeIn,c.length/2);c.fadeOut=std::min(c.fadeOut,c.length/2);return true;
 }
 // Detect only sustained, very quiet regions. Source PCM remains immutable.
 struct PauseOptions{double minimum=.30,keep=.15,threshold=-38;bool automatic=true;};
 static PauseOptions pauseOptions(){
  QSettings cfg("Catarina","SpotStudioAI");PauseOptions p;
  p.minimum=std::clamp(cfg.value("pauses/minimum",.30).toDouble(),.15,2.);
  p.keep=std::clamp(cfg.value("pauses/keep",.15).toDouble(),.06,.8);
  if(p.keep>=p.minimum)p.keep=std::max(.06,p.minimum-.05);
  p.threshold=std::clamp(cfg.value("pauses/threshold",-38).toDouble(),-65.,-20.);
  p.automatic=cfg.value("pauses/automatic",true).toBool();return p;
 }
 static void savePauseOptions(const PauseOptions& p){
  QSettings cfg("Catarina","SpotStudioAI");cfg.setValue("pauses/minimum",p.minimum);cfg.setValue("pauses/keep",p.keep);cfg.setValue("pauses/threshold",p.threshold);cfg.setValue("pauses/automatic",p.automatic);cfg.sync();
 }
 struct PauseReport{double threshold=-38,longest=0,quietTotal=0;int candidates=0;QStringList regions;};
 static std::vector<Clip> compactVoice(const Clip& source,double minimum,double keep,double thresholdDb,double& removed,int& cuts,bool automatic=false,PauseReport* report=nullptr){
  removed=0;cuts=0;if(report)*report=PauseReport{};
  if(source.track!=0||source.rate<1||source.channels<1||keep>=minimum)return {source};
  const int total=int(source.pcm.size()/source.channels),first=std::clamp(int(source.trim*source.rate),0,total),last=std::clamp(first+int(source.duration()*source.rate),first,total);
  const int block=std::max(1,source.rate/100),minFrames=int(minimum*source.rate),keepFrames=int(keep*source.rate);
  const auto& pcm=source.pcm;
  struct Window{int a,b;double db,peak;bool quiet;};std::vector<Window> windows;std::vector<double> levels;
  for(int a=first;a<last;a+=block){
   int b=std::min(a+block,last);double power=0,peak=0;
   for(int j=a;j<b;j++)for(int ch=0;ch<source.channels;ch++){double x=pcm[j*source.channels+ch];power+=x*x;peak=std::max(peak,std::abs(x));}
   double db=dbLevel(std::sqrt(power/std::max(1,(b-a)*source.channels)));
   windows.push_back({a,b,db,dbLevel(peak),false});levels.push_back(db);
  }
  if(windows.empty())return {source};
  if(automatic){
   std::sort(levels.begin(),levels.end());double floor=levels[size_t((levels.size()-1)*.12)],speech=levels[size_t((levels.size()-1)*.80)];
   // Do not raise the threshold into normal speech. A weak separation falls back to the manual setting.
   if(speech-floor>=15)thresholdDb=std::clamp(std::min(floor+10,speech-17),-55.,-28.);
  }
  if(report)report->threshold=thresholdDb;
  for(auto& w:windows)w.quiet=w.db<=thresholdDb&&w.peak<=thresholdDb+18;
  // Bridge only brief, moderately louder interruptions in otherwise quiet regions.
  // Strong speech transients are never bridged.
  for(size_t i=1;i<windows.size();){
   if(windows[i].quiet){i++;continue;}
   size_t j=i;bool mild=true;while(j<windows.size()&&!windows[j].quiet){if(windows[j].db>thresholdDb+8||windows[j].peak>thresholdDb+20)mild=false;j++;}
   if(j<windows.size()&&windows[i-1].quiet&&mild&&windows[j-1].b-windows[i].a<=int(source.rate*.035))for(size_t k=i;k<j;k++)windows[k].quiet=true;
   i=j;
  }
  std::vector<std::pair<int,int>> gaps;
  for(size_t i=0;i<windows.size();){
   if(!windows[i].quiet){i++;continue;}size_t j=i+1;while(j<windows.size()&&windows[j].quiet)j++;
   int a=windows[i].a,b=windows[j-1].b,n=b-a;
   if(a>first&&b<last){
    if(report){report->longest=std::max(report->longest,double(n)/source.rate);report->quietTotal+=double(n)/source.rate;}
    if(n>=minFrames&&n>keepFrames&&gaps.size()<200){
     int left=a+keepFrames/2,right=b-(keepFrames-keepFrames/2);
     if(right>left){gaps.emplace_back(left,right);if(report){report->candidates++;if(report->regions.size()<12)report->regions<<QString("%1 s — pausa %2 s; retirar %3 s").arg(source.start+double(a-first)/source.rate,0,'f',2).arg(double(n)/source.rate,0,'f',2).arg(double(right-left)/source.rate,0,'f',2);}}
    }
   }i=j;
  }
  if(gaps.empty())return {source};
  std::vector<Clip> parts;int cursor=first;double position=source.start;
  auto append=[&](int a,int b,bool final){
   if(b<=a)return;Clip c=source;c.start=position;c.trim=double(a)/source.rate;c.length=double(b-a)/source.rate;
   c.fadeIn=std::min(a==first?source.fadeIn:.008,c.length/2);c.fadeOut=std::min(final?source.fadeOut:.008,c.length/2);
   parts.push_back(c);position+=c.duration();
  };
  for(auto gap:gaps){append(cursor,gap.first,false);removed+=double(gap.second-gap.first)/source.rate;cuts++;cursor=gap.second;}
  append(cursor,last,true);return parts;
 }
 // Keep the original source ending. Search plausible crossfade positions using
 // waveform continuity; this is not a beat tracker and the splice may be audible.
 static bool naturalBed(std::vector<Clip>& audio,double tail,QString& error){
  double voiceEnd=projectEnd(audio,true);if(voiceEnd<=0){error="Adicione uma locução primeiro.";return false;}
  auto it=std::find_if(audio.begin(),audio.end(),[](const Clip& c){return c.track==1;});
  if(it==audio.end()){error="Não há trilha importada.";return false;}
  Clip bed=*it;double duration=double(bed.pcm.size()/bed.channels)/bed.rate,end=std::min(double(LIMIT),voiceEnd+tail);
  if(duration<.5||end<.5||end/duration>80){error="Trilha ou duração inadequada para o encerramento original.";return false;}
  bed.automation.clear();bed.fadeIn=bed.fadeOut=0;
  std::vector<Clip> parts;
  auto add=[&](double start,double trim,double length,double fi,double fo){Clip c=bed;c.start=start;c.trim=trim;c.length=length;c.fadeIn=fi;c.fadeOut=fo;parts.push_back(std::move(c));};
  if(end<=duration+.000001&&std::abs(end-duration)<.015){add(0,0,duration,0,0);}
  else{
   double overlap=std::min({.18,duration*.12,end*.12}),tailLen=std::min({5.,duration*.55,end*.55});
   // Choose a tail length that best matches the waveform at the overlap.
   const auto& pcm=bed.pcm;
   auto sample=[&](double sec,int ch){int frame=std::clamp(int(sec*bed.rate),0,int(pcm.size()/bed.channels)-1);return double(pcm[frame*bed.channels+ch]);};
   double best=1e99,chosen=tailLen;
   double lo=std::min(tailLen,std::max(overlap*2,1.2)),hi=std::min({7.,duration*.72,end*.72});
   for(double t=lo;t<=hi+.000001;t+=.05){
    double prefix=end-t+overlap;if(prefix<=overlap||t<=overlap)continue;
    double segment=std::max(.2,duration-t);double stride=std::max(.1,segment-overlap);
    double bodyStart=0;
    if(prefix>segment){double repeats=std::ceil((prefix-segment)/stride);bodyStart=repeats*stride;}
    double sourceAt=prefix-bodyStart-overlap;
    if(sourceAt<0||sourceAt+overlap>duration)continue;
    double err=0,energy=0;
    for(int n=0;n<64;n++){double off=overlap*n/64.;for(int ch=0;ch<bed.channels;ch++){double x=sample(sourceAt+off,ch),y=sample(duration-t+off,ch);err+=(x-y)*(x-y);energy+=x*x+y*y;}}
    double score=err/(energy+1e-6)+.03*energy/128.;if(score<best){best=score;chosen=t;}
   }
   tailLen=chosen;double prefix=end-tailLen+overlap,segment=std::max(.2,duration-tailLen),stride=std::max(.1,segment-overlap);
   for(double start=0;start<prefix-.00001;start+=stride){
    double len=std::min(segment,prefix-start);
    if(len<=0||parts.size()>100){error="Não foi possível encaixar a trilha.";return false;}
    bool lastPart=start+len>=prefix-.00001;
    add(start,0,len,start==0?0:std::min(overlap,len/2),std::min(overlap,len/2));
    if(lastPart)break;
   }
   add(end-tailLen,duration-tailLen,tailLen,std::min(overlap,tailLen/2),0);
  }
  audio.erase(std::remove_if(audio.begin(),audio.end(),[](const Clip& c){return c.track==1;}),audio.end());
  audio.insert(audio.end(),parts.begin(),parts.end());return true;
 }
 void compactSelectedVoice(){
  int index=selectedClip();if(index<0||clips[size_t(index)].track!=0){msg("Selecione uma locução na edição.");return;}
  QDialog d(this);d.setWindowTitle("Reduzir pausas da voz");d.resize(570,490);auto*l=new QVBoxLayout(&d);l->setContentsMargins(20,18,20,18);l->addWidget(heading("Remoção inteligente de pausas",20));l->addWidget(muted("Detecta pausas internas pela energia da voz original, tolerando breves ruídos fracos. Outras pistas não serão deslocadas. Os últimos parâmetros serão lembrados."));
  auto p=pauseOptions();auto*f=new QFormLayout;l->addLayout(f);
  auto*minimum=spin(f,"Pausa mínima (s)",.15,2,p.minimum);minimum->setDecimals(2);minimum->setSingleStep(.05);
  auto*keep=spin(f,"Pausa preservada (s)",.06,.8,p.keep);keep->setDecimals(2);keep->setSingleStep(.02);
  auto*level=spin(f,"Limite manual (dBFS)",-65,-20,p.threshold);level->setDecimals(1);level->setSingleStep(2);
  auto*automatic=new QCheckBox("Sensibilidade automática conforme a locução");automatic->setChecked(p.automatic);l->addWidget(automatic);level->setEnabled(!p.automatic);connect(automatic,&QCheckBox::toggled,level,&QWidget::setDisabled);
  auto*result=new QPlainTextEdit;result->setReadOnly(true);result->setPlaceholderText("Clique em Analisar para ver as pausas detectadas, duração e limite efetivamente utilizado.");l->addWidget(result,1);
  auto*row=new QHBoxLayout;l->addLayout(row);smallButton(row,"Restaurar padrão",[=]{minimum->setValue(.30);keep->setValue(.15);level->setValue(-38);automatic->setChecked(true);});row->addStretch();smallButton(row,"Fechar",[&]{d.reject();});
  std::vector<Clip> parts;double removed=0;int cuts=0;
  auto*apply=new QPushButton("Aplicar cortes");apply->setEnabled(false);
  auto invalidate=[&]{apply->setEnabled(false);result->clear();};
  connect(minimum,&QDoubleSpinBox::valueChanged,&d,[&](double){invalidate();});connect(keep,&QDoubleSpinBox::valueChanged,&d,[&](double){invalidate();});connect(level,&QDoubleSpinBox::valueChanged,&d,[&](double){invalidate();});connect(automatic,&QCheckBox::toggled,&d,[&](bool){invalidate();});
  smallButton(row,"Analisar",[&]{
   if(keep->value()>=minimum->value()){result->setPlainText("A pausa preservada deve ser menor que a mínima.");apply->setEnabled(false);return;}
   PauseOptions chosen{minimum->value(),keep->value(),level->value(),automatic->isChecked()};savePauseOptions(chosen);
   PauseReport info;parts=compactVoice(clips[size_t(index)],chosen.minimum,chosen.keep,chosen.threshold,removed,cuts,chosen.automatic,&info);
   QString summary=QString("Limite usado: %1 dBFS\nMaior pausa detectada: %2 s\n%3 pausa(s) elegível(is); redução de %4 s.\n").arg(info.threshold,0,'f',1).arg(info.longest,0,'f',2).arg(cuts).arg(removed,0,'f',2);
   if(cuts)summary+="\n"+info.regions.join("\n")+(cuts>12?"\n...":"");
   else summary+="\nTente reduzir a pausa mínima ou desligar o modo automático e aumentar o limite (por exemplo, de -38 para -34 dBFS). Confira se não há cortes de fala.";
   result->setPlainText(summary);apply->setEnabled(cuts>0);
  });
  row->addWidget(apply);connect(apply,&QPushButton::clicked,&d,[&]{if(cuts>0)d.accept();});
  if(d.exec()!=QDialog::Accepted)return;
  rememberEdit();clips.erase(clips.begin()+index);clips.insert(clips.begin()+index,parts.begin(),parts.end());refresh();selectEditorClip(index);saveCurrent();msg(QString("%1 pausa(s) reduzida(s); %2 s removidos.").arg(cuts).arg(removed,0,'f',2));
 }
 void finishMusic(){
  auto next=clips;QString error;
  if(!naturalBed(next,.8,error)){QMessageBox::warning(this,"Final musical",error);return;}
  if(QMessageBox::question(this,"Final musical original","Ajustar a primeira trilha à duração da locução e preservar seu encerramento original? Os recortes e automações anteriores da trilha serão substituídos. Ouça a emenda após aplicar.")!=QMessageBox::Yes)return;
  rememberEdit();clips=std::move(next);refresh();saveCurrent();play();
 }
 static double projectEnd(const std::vector<Clip>& audio,bool voiceOnly=false){double end=0;for(auto&c:audio)if(!voiceOnly||c.track==0)end=std::max(end,c.start+c.duration());return end;}
 static bool fitBed(std::vector<Clip>& audio,double tail,QString& error){
  const double voiceEnd=projectEnd(audio,true);if(voiceEnd<=0){error="Adicione uma locução antes de ajustar a trilha.";return false;}
  auto it=std::find_if(audio.begin(),audio.end(),[](const Clip& c){return c.track==1;});
  if(it==audio.end()){error="Não há trilha importada.";return false;}
  Clip bed=*it;double segment=bed.duration(),end=std::min(double(LIMIT),voiceEnd+tail);
  if(segment<.25||end/segment>100){error="A trilha é curta demais para repetir com segurança.";return false;}
  audio.erase(std::remove_if(audio.begin(),audio.end(),[](const Clip& c){return c.track==1;}),audio.end());
  for(double start=0;start<end-.001;start+=segment){
   Clip part=bed;part.start=start;part.length=std::min(segment,end-start);part.fadeIn=std::min(start==0?.15:.008,part.length/2);part.fadeOut=std::min(start+part.length>=end-.001?.8:.008,part.length/2);audio.push_back(std::move(part));
  }return true;
 }
 void localAutoMix(bool trimEdges,bool fitTrack,bool setVoicePreset,bool compactPauses=false,bool naturalEnd=false){
  if(clips.empty()){msg("Importe ou gere áudio primeiro.");return;}
  auto next=clips;int trims=0,pauses=0;double removed=0;
  if(trimEdges)for(auto&c:next)if(trimVoiceEdges(c))trims++;
  if(compactPauses&&std::count_if(next.begin(),next.end(),[](const Clip& c){return c.track==0;})==1){auto it=std::find_if(next.begin(),next.end(),[](const Clip& c){return c.track==0;});auto opt=pauseOptions();auto parts=compactVoice(*it,opt.minimum,opt.keep,opt.threshold,removed,pauses,opt.automatic);if(pauses){auto index=std::distance(next.begin(),it);next.erase(it);next.insert(next.begin()+index,parts.begin(),parts.end());}}
  bool hasBed=std::any_of(next.begin(),next.end(),[](const Clip&c){return c.track==1;});
  QString note;
  if(fitTrack&&hasBed&&!(naturalEnd?naturalBed(next,.8,note):fitBed(next,.5,note))){QMessageBox::warning(this,"Auto Producer",note);return;}
  rememberEdit();clips=std::move(next);
  if(setVoicePreset)setProcessorPreset(preset->currentIndex());
  enabled->setChecked(true);duck->setChecked(true);master->setChecked(true);limiter->setChecked(true);
  refresh();tabs->setCurrentIndex(3);saveCurrent();play();
  QMessageBox::information(this,"Auto Producer",QString("Mixagem preparada.\nDuração: %1 s (meta: %2 s).\n%3 locução(ões) com bordas de silêncio ajustadas.\n%4\nOs originais foram preservados; use Desfazer para reverter.").arg(projectEnd(clips),0,'f',2).arg(targetSeconds->value()).arg(trims).arg((hasBed?(fitTrack&&naturalEnd?QString("Final original da trilha preservado; confira a emenda."):QString("Trilha local utilizada.")):QString("Sem trilha: resultado somente com as pistas disponíveis."))+QString("\n%1 pausa(s) interna(s) reduzida(s); %2 s removidos.").arg(pauses).arg(removed,0,'f',2)));
 }
 void autoProducer(){
  QDialog d(this);d.setWindowTitle("AI Auto Producer");d.resize(570,450);auto*l=new QVBoxLayout(&d);l->setContentsMargins(22,20,22,20);l->addWidget(heading("✦  AI AUTO PRODUCER",23));l->addWidget(muted("Produza a locução pela IA e finalize com o motor de áudio local. Os arquivos originais permanecem intactos."));
  auto*source=new QComboBox;source->addItems({"Usar voz já inserida no editor (offline)","Gerar nova locução com o roteiro atual","Criar roteiro com IA e gerar nova locução"});if(text->toPlainText().trimmed().isEmpty()&&!brief->text().trimmed().isEmpty())source->setCurrentIndex(2);else if(projectEnd(clips,true)<=0)source->setCurrentIndex(1);
  l->addWidget(heading("Modo de produção",15));l->addWidget(source);
  auto*trim=new QCheckBox("Retirar silêncio no início e no final das locuções");trim->setChecked(true);l->addWidget(trim);
  auto*compact=new QCheckBox("Reduzir pausas internas excessivas (quando há uma única locução)");compact->setChecked(true);l->addWidget(compact);
  auto*fit=new QCheckBox("Ajustar a primeira trilha à voz, repetindo se necessário");fit->setChecked(true);l->addWidget(fit);auto*natural=new QCheckBox("Preservar final musical original (emenda automática)");natural->setChecked(true);l->addWidget(natural);connect(fit,&QCheckBox::toggled,natural,&QWidget::setEnabled);
  auto*pres=new QCheckBox("Aplicar preset de voz selecionado");pres->setChecked(true);l->addWidget(pres);
  l->addWidget(muted("A trilha precisa estar importada. Se houver várias trilhas, o ajuste substitui seus recortes pelo primeiro áudio. O final original substitui recortes e automações da trilha. Ouça a emenda musical. Não gera música nova nem altera a velocidade da fala. A duração real será exibida ao final. A geração por API pode consumir créditos."));
  auto*row=new QHBoxLayout;l->addStretch();l->addLayout(row);row->addStretch();smallButton(row,"Cancelar",[&]{d.reject();});smallButton(row,"Iniciar produção",[&]{d.accept();});
  if(d.exec()!=QDialog::Accepted)return;
  bool tr=trim->isChecked(),ft=fit->isChecked(),pr=pres->isChecked();int mode=source->currentIndex();
  bool cp=compact->isChecked(),ne=natural->isChecked();auto finish=[this,tr,ft,pr,cp,ne]{localAutoMix(tr,ft,pr,cp,ne);};
  if(mode==0){if(projectEnd(clips,true)<=0){msg("Insira uma voz no editor primeiro.");return;}finish();return;}
  if(googleKey->text().trimmed().isEmpty()){apiError("Configure a API Google na engrenagem.");return;}
  if(mode==1){generateVoice(false,finish);return;}
  if(brief->text().trimmed().isEmpty()){apiError("Informe o briefing do comercial.");return;}
  createScript(false,[this,finish]{
   if(QMessageBox::question(this,"Roteiro gerado","Revise o texto antes de gerar a voz. Gerar a locução com este roteiro agora?")!=QMessageBox::Yes)return;
   generateVoice(false,finish);
  });
 }
 static QJsonObject editSchema(){
  QJsonArray ops{"gain","fade_in","fade_out","body","presence","makeup","threshold","ratio","deess","saturation","duck_db","duck","limiter","trim_edges","fit_bed"};
  QJsonObject properties{{"op",QJsonObject{{"type","string"},{"enum",ops}}},{"target",QJsonObject{{"type","string"},{"enum",QJsonArray{"voice","music","effects","all"}}}},{"value",QJsonObject{{"type","number"}}}};
  QJsonObject action{{"type","object"},{"properties",properties},{"required",QJsonArray{"op","target","value"}},{"additionalProperties",false}};
  return QJsonObject{{"type","object"},{"properties",QJsonObject{{"summary",QJsonObject{{"type","string"}}},{"actions",QJsonObject{{"type","array"},{"items",action}}}}},{"required",QJsonArray{"summary","actions"}},{"additionalProperties",false}};
 }
 static bool prepareAIPlan(const QJsonArray& actions,std::vector<Clip>& next,Fx& fx,QStringList& changes,QString& error){
  if(actions.isEmpty()||actions.size()>20){error="Nenhuma ação válida ou plano muito longo.";return false;}
  for(auto item:actions){
   if(!item.isObject()){error="Ação inválida.";return false;}
   auto o=item.toObject();QString op=o.value("op").toString(),target=o.value("target").toString();auto val=o.value("value");double n=val.toDouble();
   if(!val.isDouble()||!std::isfinite(n)||!QStringList{"voice","music","effects","all"}.contains(target)){error="Parâmetros inválidos.";return false;}
   auto check=[&](double lo,double hi){return n>=lo&&n<=hi;};
   int track=target=="voice"?0:target=="music"?1:target=="effects"?2:-1;int count=0;
   if(op=="gain"||op=="fade_in"||op=="fade_out"){
    if((op=="gain"&&!check(-18,18))||(op!="gain"&&!check(0,20))){error="Ganho ou fade fora dos limites.";return false;}
    for(auto&c:next)if(track<0||c.track==track){if(op=="gain")c.gain=std::clamp(c.gain+n,-60.,24.);else if(op=="fade_in")c.fadeIn=std::min(n,c.duration());else c.fadeOut=std::min(n,c.duration());count++;}
    if(count==0){error="Não existem clipes na pista solicitada.";return false;}
    changes<<QString("%1 em %2 clipe(s) da pista %3: %4 %5").arg(op=="gain"?"Ganho relativo":op=="fade_in"?"Fade-in":"Fade-out").arg(count).arg(target).arg(n,0,'f',2).arg(op=="gain"?"dB":"s");
   }else if(op=="trim_edges"){if(!check(0,1)){error="Valor de recorte inválido.";return false;}for(auto&c:next)if(trimVoiceEdges(c))count++;changes<<QString("Ajustar bordas silenciosas de %1 locução(ões)").arg(count);}
   else if(op=="fit_bed"){if(!check(0,5)||!fitBed(next,n,error)){if(error.isEmpty())error="Final de trilha fora dos limites.";return false;}changes<<QString("Ajustar a primeira trilha à voz, com %1 s de cauda; substituir os recortes anteriores de trilha").arg(n);}
   else {
    bool ok=true;
    if(op=="body"&&check(-12,12))fx.body=n;
    else if(op=="presence"&&check(-12,12))fx.air=n;
    else if(op=="makeup"&&check(-12,24))fx.makeup=n;
    else if(op=="threshold"&&check(-60,0))fx.threshold=n;
    else if(op=="ratio"&&check(1,20))fx.ratio=n;
    else if(op=="deess"&&check(0,12))fx.deess=n;
    else if(op=="saturation"&&check(0,100))fx.saturation=n;
    else if(op=="duck_db"&&check(-30,0)){fx.duckDb=n;fx.duck=true;}
    else if(op=="duck"&&(n==0||n==1))fx.duck=n==1;
    else if(op=="limiter"&&(n==0||n==1))fx.limiter=n==1;
    else ok=false;
    if(!ok){error="Operação não suportada ou valor fora dos limites: "+op;return false;}
    if(op!="duck_db"&&op!="duck"&&op!="limiter")fx.active=true;
    changes<<QString("%1 = %2").arg(op).arg(n,0,'f',2);
   }
  }return true;
 }
 void assistantEdit(){
  if(clips.empty()){msg("Importe ou gere áudio antes de usar o assistente.");return;}
  QDialog dialog(this);dialog.setWindowTitle("Assistente de edição IA");dialog.resize(630,420);auto*l=new QVBoxLayout(&dialog);l->setContentsMargins(22,20,22,20);l->addWidget(heading("✦  Assistente de edição",22));
  l->addWidget(muted("Descreva o que deseja mudar. A IA recebe o comando e parâmetros numéricos do editor, não os arquivos de áudio, e propõe alterações. Você confirma antes de aplicar."));
  auto*command=new QPlainTextEdit;command->setPlaceholderText("Ex.: deixe a voz mais encorpada, aumente um pouco a trilha e aplique um fade no final.");l->addWidget(command,1);
  auto*examples=new QHBoxLayout;l->addLayout(examples);smallButton(examples,"Voz encorpada",[&]{command->setPlainText("Deixe a voz mais encorpada e presente, sem exagerar nos graves.");});smallButton(examples,"Carro de som",[&]{command->setPlainText("Aumente a inteligibilidade da voz para carro de som e equilibre a trilha.");});
  auto*row=new QHBoxLayout;l->addLayout(row);row->addStretch();smallButton(row,"Cancelar",[&]{dialog.reject();});smallButton(row,"Analisar comando",[&]{if(!command->toPlainText().trimmed().isEmpty())dialog.accept();});
  if(dialog.exec()!=QDialog::Accepted)return;
  auto fx=settings();QJsonArray info;for(auto&c:clips)info.append(QJsonObject{{"track",c.track},{"start",c.start},{"duration",c.duration()},{"gain",c.gain},{"fadeIn",c.fadeIn},{"fadeOut",c.fadeOut},{"automation",automationJson(c)}});
  QJsonObject context{{"clips",info},{"duration",projectEnd(clips)},{"targetSeconds",targetSeconds->value()},{"body",fx.body},{"presence",fx.air},{"makeup",fx.makeup},{"ratio",fx.ratio},{"threshold",fx.threshold},{"deess",fx.deess},{"saturation",fx.saturation},{"duckDb",fx.duckDb}};
  QString instruction="Você é um assistente de edição de áudio. Retorne somente ações suportadas e um resumo em português. Não finja ouvir o áudio: você recebe apenas metadados. Não altere texto, arquivos, duração da fala ou configurações de API. Se a ação não puder ser feita, explique no resumo e use actions vazio. track 0=voice, 1=music, 2=effects. gain é ajuste relativo em dB (-18 a 18); fade_in/out segundos (0 a 20); body/presence dB (-12 a 12); makeup (-12 a 24); threshold (-60 a 0), ratio (1 a 20), deess (0 a 12), saturation (0 a 100), duck_db (-30 a 0), duck e limiter (0/1), trim_edges remove apenas silêncio das bordas da voz (value=1), fit_bed ajusta primeira trilha à duração da voz e substitui as demais trilhas (value=cauda 0 a 5 segundos). Valores do processador são absolutos. Use target all nas operações globais. Não proponha mudanças não solicitadas. Contexto: "+QString::fromUtf8(QJsonDocument(context).toJson(QJsonDocument::Compact));
  QJsonObject format{{"type","json_schema"},{"name","audio_edit_plan"},{"strict",true},{"schema",editSchema()}};
  QJsonObject payload{{"model",textModel->text().trimmed()},{"instructions",instruction},{"input",command->toPlainText().trimmed()},{"text",QJsonObject{{"format",format}}},{"store",false}};
  request("https://api.openai.com/v1/responses",openKey->text(),false,payload,[this](QByteArray bytes){
   QJsonParseError pe;auto doc=QJsonDocument::fromJson(responseText(bytes).toUtf8(),&pe);if(pe.error!=QJsonParseError::NoError||!doc.isObject()){apiError("A IA não retornou um plano de edição válido.");return;}
   auto plan=doc.object();auto actions=plan.value("actions").toArray();QString summary=plan.value("summary").toString().left(1000);
   if(actions.isEmpty()){QMessageBox::information(this,"Assistente",summary.isEmpty()?"Nenhuma alteração proposta.":summary);return;}
   auto next=clips;auto fx=settings();QString error;QStringList changes;if(!prepareAIPlan(actions,next,fx,changes,error)){apiError(error);return;}
   QMessageBox confirm(this);confirm.setWindowTitle("Revisar alterações da IA");confirm.setTextFormat(Qt::PlainText);confirm.setText(summary+"\n\n"+changes.join("\n")+"\n\nAplicar estas alterações?");confirm.setStandardButtons(QMessageBox::Yes|QMessageBox::No);if(confirm.exec()!=QMessageBox::Yes)return;
   rememberEdit();clips=std::move(next);applyFx(fx);refresh();saveCurrent();play();
  });
 }
 bool loadImportedAudio(QString path,Clip& c,QString& error){
  if(loadWav(path,c))return true;
  QString dir=QStandardPaths::writableLocation(QStandardPaths::AppLocalDataLocation)+"/AudioImportado";
  QString id=QUuid::createUuid().toString(QUuid::WithoutBraces);
  dir+="/"+id;if(!QDir().mkpath(dir)){error="Não foi possível criar a pasta de conversão.";return false;}
  QString wav=dir+"/"+QFileInfo(path).completeBaseName()+".wav";
  if(!runFFmpeg(ffmpegPath(),{"-nostdin","-hide_banner","-loglevel","error","-y","-i",path,"-map","0:a:0","-vn","-t","181","-ac","2","-ar","48000","-c:a","pcm_s16le",wav},error)||!loadWav(wav,c)){
   QFile::remove(wav);QDir().rmdir(dir);if(error.isEmpty())error="Áudio inválido ou duração acima de 180 segundos.";return false;}
  return true;
 }
 void chooseEncoder(QWidget* parent,QLabel* info){
  QString path=QFileDialog::getOpenFileName(parent,"Localizar FFmpeg",{},"Executável (ffmpeg.exe)");if(path.isEmpty())return;
  QSettings cfg("Catarina","SpotStudioAI");cfg.setValue("ffmpegPath",path);info->setText("Codificador: "+ffmpegPath());
 }
 void exportMaster(bool voice){
  if(projectEnd(clips,voice)<=0){msg("Não há áudio.");return;}
  QDialog dialog(this);dialog.setWindowTitle("Masterização e exportação");dialog.resize(660,530);auto*l=new QVBoxLayout(&dialog);l->setContentsMargins(22,20,22,20);l->setSpacing(12);l->addWidget(heading("MASTER & EXPORT",22));l->addWidget(muted("Escolha o destino, a intensidade sonora e o formato de entrega. As configurações afetam somente o arquivo exportado."));
  QSettings cfg("Catarina","SpotStudioAI");auto*form=new QFormLayout;l->addLayout(form);
  auto*profile=new QComboBox;profile->addItems({"Rádio FM • equilibrado","Carro de som • presença","Redes sociais • digital","Personalizado","Sem ajuste de loudness"});profile->setCurrentIndex(std::clamp(cfg.value("masterProfile",0).toInt(),0,4));form->addRow("Finalização",profile);
  auto*target=new QDoubleSpinBox;target->setRange(-30,-8);target->setSuffix(" LUFS");target->setValue(cfg.value("masterTarget",-16).toDouble());form->addRow("Meta integrada",target);
  auto*cap=new QDoubleSpinBox;cap->setRange(-12,-.1);cap->setDecimals(1);cap->setSuffix(" dBFS");cap->setValue(cfg.value("masterCeiling",-1.5).toDouble());form->addRow("Teto de pico de amostra",cap);
  auto*format=new QComboBox;format->addItems({"WAV PCM 16-bit • 48 kHz","MP3 • 320 kbps","MP3 • 256 kbps","MP3 • 192 kbps","MP3 • 128 kbps"});format->setCurrentIndex(std::clamp(cfg.value("exportFormat",0).toInt(),0,4));form->addRow("Formato",format);
  auto*scope=new QComboBox;scope->addItems({"Comercial completo","Somente voz processada","Pistas separadas (WAV)"});scope->setCurrentIndex(voice?1:0);form->addRow("Exportar",scope);
  auto*encoder=muted(ffmpegPath().isEmpty()?"FFmpeg não localizado • WAV funciona sem ele.":"Codificador: "+ffmpegPath());auto*encRow=new QHBoxLayout;l->addLayout(encRow);encRow->addWidget(encoder,1);smallButton(encRow,"Localizar FFmpeg",[this,&dialog,encoder]{chooseEncoder(&dialog,encoder);});
  auto applyProfile=[=](int i){if(i<3){const double t[]={-16,-14,-16};const double c[]={-1.5,-1.5,-1.5};target->setValue(t[i]);cap->setValue(c[i]);}target->setEnabled(i==3);cap->setEnabled(i==3||i==4);};
  connect(profile,&QComboBox::currentIndexChanged,&dialog,applyProfile);applyProfile(profile->currentIndex());
  connect(scope,&QComboBox::currentIndexChanged,&dialog,[format](int i){format->setEnabled(i!=2);});
  auto*report=muted("Análise: pressione Medir para conferir a meta e o resultado estimado.");l->addWidget(report);
  l->addWidget(muted("LUFS integrado com ponderação K e gate de 400 ms. Pico de amostra, não true peak. Se o teto impedir a meta, o áudio ficará abaixo dela. As metas são presets internos, não normas obrigatórias de transmissão."));
  auto*row=new QHBoxLayout;l->addLayout(row);smallButton(row,"Medir",[this,report,profile,target,cap,scope]{if(scope->currentIndex()==2){report->setText("Pistas separadas são exportadas sem normalização individual para preservar seus níveis relativos.");return;}Fx fx=settings();fx.master=false;auto audio=mix(clips,fx,scope->currentIndex()==1);auto before=measureLoudness(audio),after=masterTo(audio,target->value(),cap->value(),profile->currentIndex()!=4);report->setText(QString("Entrada: %1 LUFS | Saída: %2 LUFS | Pico: %3 dBFS").arg(before.valid?QString::number(before.lufs,'f',1):"—").arg(after.valid?QString::number(after.lufs,'f',1):"—").arg(after.peak,0,'f',1));});row->addStretch();smallButton(row,"Cancelar",[&]{dialog.reject();});smallButton(row,"Exportar",[&]{dialog.accept();});
  if(dialog.exec()!=QDialog::Accepted)return;
  cfg.setValue("masterProfile",profile->currentIndex());cfg.setValue("masterTarget",target->value());cfg.setValue("masterCeiling",cap->value());cfg.setValue("exportFormat",format->currentIndex());
  int kind=scope->currentIndex();if(kind==2){
   QString folder=QFileDialog::getExistingDirectory(this,"Exportar pistas WAV");if(folder.isEmpty())return;double end=projectEnd(clips);QStringList saved;
   for(int k=0;k<3;k++){std::vector<Clip> track;for(auto&c:clips)if(c.track==k)track.push_back(c);if(track.empty())continue;Fx fx=settings();fx.master=false;fx.limiter=false;fx.duck=false;if(k!=0)fx.active=false;auto audio=mix(track,fx);audio.resize(size_t(std::ceil(end*RATE))*2,0);
    QString dest=QDir(folder).filePath(QStringList{"01_Voz","02_Trilha","03_Efeitos"}[k]+"_"+QUuid::createUuid().toString(QUuid::WithoutBraces).left(8)+".wav");
    auto peak=measureLoudness(audio);if(peak.peak>0){msg("A pista excede 0 dBFS. Reduza o ganho antes de exportar.");return;}if(!writeWav(dest,audio)){msg("Falha ao exportar "+dest);return;}saved<<dest;
   }QMessageBox::information(this,"Pistas exportadas",saved.join("\n"));return;
  }
  bool mp3=format->currentIndex()>0;if(mp3&&ffmpegPath().isEmpty()){apiError("Localize o FFmpeg em Master & Export antes de exportar MP3.");return;}
  QString suffix=mp3?".mp3":".wav";QString path=QFileDialog::getSaveFileName(this,"Salvar áudio",name->text()+suffix,mp3?"MP3 (*.mp3)":"WAV (*.wav)");if(path.isEmpty())return;if(!path.endsWith(suffix,Qt::CaseInsensitive))path+=suffix;
  Fx fx=settings();fx.master=false;auto audio=mix(clips,fx,kind==1);if(audio.empty()){msg("Não há áudio na seleção.");return;}
  auto result=masterTo(audio,target->value(),cap->value(),profile->currentIndex()!=4);
  QString error;const int bitrates[]={0,320,256,192,128};bool ok=mp3?writeMp3(path,audio,bitrates[format->currentIndex()],error):writeWav(path,audio);
  if(!ok){apiError(error.isEmpty()?"Não foi possível exportar o arquivo.":error);return;}
  if(kind==0){projectStatus->setCurrentText("Exportados");saveCurrent();}
  QMessageBox::information(this,"Exportação concluída",path+"\n\nLoudness: "+(result.valid?QString::number(result.lufs,'f',1)+" LUFS":"não mensurável")+"\nPico de amostra: "+QString::number(result.peak,'f',1)+" dBFS"+(mp3?"\nMedição antes da codificação MP3.":""));
 }
 void reportRender(const RenderStats& st,QString label){
  QString summary=QString("%1 | Pico %2 dBFS | RMS %3 dBFS | GR máx. %4 dB | De-Esser %5 dB | Limiter %6 dB").arg(label).arg(st.peakDb,0,'f',1).arg(st.rmsDb,0,'f',1).arg(st.maxGR,0,'f',1).arg(st.maxDeess,0,'f',1).arg(st.maxLimiter,0,'f',1);
  if(st.clipped)summary+=" | ATENÇÃO: excede 0 dBFS";
  if(processorStats)processorStats->setText(summary);msg(summary);
 }
 void makeProcessor(){
  processorDialog=new QDialog(this);processorDialog->setWindowTitle("Voice Processor Pro");processorDialog->resize(790,650);processorDialog->setModal(false);
  auto*l=new QVBoxLayout(processorDialog);l->setContentsMargins(20,16,20,16);l->setSpacing(9);l->addWidget(heading("VOICE PROCESSOR PRO",22));l->addWidget(muted("Processamento offline • ajustes não destrutivos • renderize a pré-escuta para ouvir as mudanças."));
  dynamicsGraph=new DynamicsGraph; l->addWidget(dynamicsGraph);
  auto*cols=new QHBoxLayout;l->addLayout(cols);QVBoxLayout* dyn;cols->addWidget(panel(dyn),1);dyn->addWidget(heading("Dinâmica",15));auto*df=new QFormLayout;dyn->addLayout(df);
  threshold=spin(df,"Threshold (dB)",-60,0,-20);ratio=spin(df,"Ratio",1,20,3);attackMs=spin(df,"Attack (ms)",.2,100,8);releaseMs=spin(df,"Release (ms)",10,1000,120);knee=spin(df,"Knee (dB)",0,24,6);makeup=spin(df,"Ganho de saída (dB)",-12,24,3);
  QVBoxLayout* tone;cols->addWidget(panel(tone),1);tone->addWidget(heading("Corpo e definição",15));auto*tf=new QFormLayout;tone->addLayout(tf);
  hp=spin(tf,"Passa-altas (Hz; 0 desliga)",0,200,75);body=spin(tf,"Corpo 210 Hz (dB)",-12,12,3);air=spin(tf,"Presença 3,3 kHz (dB)",-12,12,2);deess=spin(tf,"De-Esser máximo (dB)",0,12,3);saturation=spin(tf,"Saturação (%)",0,100,8);
  auto*switches=new QHBoxLayout;l->addLayout(switches);enabled=new QCheckBox("Processar voz");enabled->setChecked(true);switches->addWidget(enabled);duck=new QCheckBox("Ducking da trilha");duck->setChecked(true);switches->addWidget(duck);master=new QCheckBox("Normalizar pico");master->setChecked(true);switches->addWidget(master);limiter=new QCheckBox("Limiter");limiter->setChecked(true);switches->addWidget(limiter);
  auto*mf=new QFormLayout;l->addLayout(mf);ceiling=spin(mf,"Teto de pico (dBFS)",-12,-.1,-1);duckDb=spin(mf,"Redução da trilha (dB)",-30,0,-10);
  processorStats=muted("Medidores da última renderização: ainda não há áudio.");l->addWidget(processorStats);
  auto*pr=new QHBoxLayout;l->addLayout(pr);auto*choose=new QComboBox;for(int i=0;i<preset->count();i++)choose->addItem(preset->itemText(i));choose->setCurrentIndex(preset->currentIndex());pr->addWidget(choose,1);
  connect(choose,&QComboBox::currentIndexChanged,this,[this](int i){if(preset->currentIndex()!=i)preset->setCurrentIndex(i);else setProcessorPreset(i);});
  connect(preset,&QComboBox::currentIndexChanged,choose,[choose](int i){QSignalBlocker b(choose);choose->setCurrentIndex(i);});
  smallButton(pr,"Restaurar preset",[this]{setProcessorPreset(preset->currentIndex());});
  auto*buttons=new QHBoxLayout;l->addLayout(buttons);smallButton(buttons,"A • Voz sem efeitos",[this]{play(true,true);});smallButton(buttons,"B • Voz processada",[this]{play(true,false);});smallButton(buttons,"■ Parar",[this]{player.stop();});buttons->addStretch();smallButton(buttons,"Fechar",[this]{processorDialog->hide();});
  QDoubleSpinBox* controls[]={threshold,ratio,body,air,makeup,hp,attackMs,releaseMs,knee,deess,saturation,ceiling,duckDb};for(auto*c:controls)connect(c,&QDoubleSpinBox::valueChanged,this,[this](double){updateProcessorGraph();});
  connect(enabled,&QCheckBox::toggled,this,[this](bool){updateProcessorGraph();});for(auto*c:{duck,master,limiter})connect(c,&QCheckBox::toggled,this,[this](bool){invalidateMixOverview();});updateProcessorGraph();
 }

 bool updating=false;
 QDialog* replicationDialog=nullptr;
 QTableWidget* replicationTable=nullptr;
 QLineEdit *replicationName=nullptr,*replicationReference=nullptr,*replicationConsent=nullptr;
 QCheckBox* replicationAuthorized=nullptr;
 QLabel* replicationStatus=nullptr;
 QJsonArray replicatedVoices;
 QString replicaSamplePath;
 QPlainTextEdit* replicaScript=nullptr;
 QLineEdit* replicaStyle=nullptr;
 QString replicaProjectKey;
 QString currentGoogleFingerprint()const{return QString::fromLatin1(QCryptographicHash::hash(googleKey->text().trimmed().toUtf8(),QCryptographicHash::Sha256).toHex());}
 static bool validVoiceId(const QString& id){return QRegularExpression("^voice_[A-Za-z0-9_-]+$").match(id).hasMatch();}
 void refreshReplicas(){
  if(!replicationTable)return;replicationTable->setRowCount(0);
  for(auto item:replicatedVoices){auto o=item.toObject();QString id=o.value("id").toString();if(!validVoiceId(id))continue;int r=replicationTable->rowCount();replicationTable->insertRow(r);auto*n=new QTableWidgetItem(o.value("display_name").toString(id));n->setData(Qt::UserRole,id);replicationTable->setItem(r,0,n);replicationTable->setItem(r,1,new QTableWidgetItem(id));replicationTable->setItem(r,2,new QTableWidgetItem(o.value("expire_time").toString().left(10)));}
 }
 QString replicaId()const{int row=replicationTable->currentRow();auto*item=row>=0?replicationTable->item(row,0):nullptr;return item?item->data(Qt::UserRole).toString():QString();}
 void syncReplicas(){
  request("https://generativelanguage.googleapis.com/v1beta/voices?type=replicated&page_size=200",googleKey->text(),true,{},[this](QByteArray data){
   auto o=QJsonDocument::fromJson(data).object();if(!o.value("voices").isArray()&&!o.contains("voices")&&!o.isEmpty()&&o.contains("error")){apiError("Resposta de vozes inválida.");return;}
   replicatedVoices=o.value("voices").toArray();replicaProjectKey=currentGoogleFingerprint();refreshReplicas();refreshVoiceCards();
   replicationStatus->setText(QString("%1 voz(es) retornada(s) pelo projeto Google.").arg(replicationTable->rowCount()));
  },true);
 }
 bool readReplicaWav(const QString& path,bool reference,QJsonObject& out){
  Clip c;QFile file(path);if(!file.open(QIODevice::ReadOnly)||file.size()>16*1024*1024||!loadWav(path,c)){apiError("Escolha uma gravação WAV PCM de 16 bits válida, até 16 MB.");return false;}
  double d=c.duration();if(reference&&(d<10||d>30.05)){apiError("A referência precisa ter entre 10 e 30 segundos.");return false;}
  if(!reference&&(d<1||d>60)){apiError("Use uma gravação de consentimento de até 60 segundos.");return false;}
  out={{"mime_type","audio/wav"},{"data",QString::fromLatin1(file.readAll().toBase64())}};return true;
 }
 void createReplica(){
  if(!replicationAuthorized->isChecked()){apiError("Confirme a autorização do locutor adulto antes de enviar.");return;}
  QString name=replicationName->text().trimmed();if(name.isEmpty()){apiError("Informe o nome do locutor.");return;}
  if(replicationReference->text()==replicationConsent->text()){apiError("Escolha duas gravações distintas.");return;}
  QJsonObject ref,consent;if(!readReplicaWav(replicationReference->text(),true,ref)||!readReplicaWav(replicationConsent->text(),false,consent))return;
  if(ref.value("data")==consent.value("data")){apiError("As gravações precisam ser distintas.");return;}
  QJsonObject voice{{"model","gemini-3.8-flash-tts"},{"type","replicated"},{"display_name",name},{"replicated",QJsonObject{{"source_audio",ref},{"consent_audio",consent}}}};
  request("https://generativelanguage.googleapis.com/v1beta/voices",googleKey->text(),true,QJsonObject{{"store",true},{"voice",voice}},[this,name](QByteArray bytes){
   auto o=QJsonDocument::fromJson(bytes).object();QString id=o.value("id").toString();if(!validVoiceId(id)){apiError("O Google não retornou um identificador de voz válido.");return;}
   if(o.value("display_name").toString().isEmpty())o["display_name"]=name;
   replicaProjectKey=currentGoogleFingerprint();replicatedVoices.prepend(o);refreshReplicas();refreshVoiceCards();replicationReference->clear();replicationConsent->clear();replicationAuthorized->setChecked(false);replicationStatus->setText("Voz criada e armazenada no projeto Google: "+id);
  });
 }
 void previewReplica(){
  QString id=replicaId();if(id.isEmpty())return;QString dir=voiceStorage();if(!QDir().mkpath(dir))return;
  if(QMessageBox::question(this,"Pré-escuta","Gerar uma demonstração com a API Google? Pode consumir créditos.")!=QMessageBox::Yes)return;
  QString path=dir+"/replica_"+QUuid::createUuid().toString(QUuid::WithoutBraces)+".wav";
  QString script=replicaScript->toPlainText().trimmed();if(script.isEmpty()){apiError("Informe o texto para gerar a locução.");return;}
  synthesize(script,id,replicaStyle->text().trimmed(),path,[this,path](double){replicaSamplePath=path;audition(path,"Demonstração da voz replicada");replicationStatus->setText("Locução gerada. Ouça ou exporte o WAV.");});
 }
 void exportReplica(){
  if(replicaSamplePath.isEmpty()||!QFileInfo::exists(replicaSamplePath)){msg("Gere uma locução primeiro.");return;}
  QString path=QFileDialog::getSaveFileName(replicationDialog,"Exportar locução replicada","locucao.wav","WAV (*.wav)");if(path.isEmpty())return;if(!path.endsWith(".wav",Qt::CaseInsensitive))path+=".wav";
  if(!copyAtomic(replicaSamplePath,path)){apiError("Não foi possível exportar a locução.");return;}
  replicationStatus->setText("Locução salva: "+path);
 }
 void useReplica(){
  QString id=replicaId();if(id.isEmpty())return;if(!projectActive){replicationStatus->setText("Crie ou abra um comercial para usar esta voz.");return;}
  selectVoice(id,{},QString(),-1);replicationDialog->hide();tabs->setCurrentIndex(1);saveCurrent();msg("Voz replicada selecionada.");
 }
 void showReplication(){
  if(!replicationDialog){
   replicationDialog=new QDialog(this);replicationDialog->setWindowTitle("Catarina Voice Replication");replicationDialog->resize(1000,660);
   auto*l=new QVBoxLayout(replicationDialog);l->setContentsMargins(18,14,18,14);l->setSpacing(8);l->addWidget(heading("VOICE REPLICATION",23));l->addWidget(muted("Google Gemini • vozes próprias autorizadas • referência e consentimento do mesmo locutor adulto"));
   auto*cols=new QHBoxLayout;l->addLayout(cols,1);QVBoxLayout*left;cols->addWidget(panel(left),1);left->addWidget(heading("Cadastrar locutor",16));
   replicationName=new QLineEdit;replicationName->setPlaceholderText("Nome do locutor");left->addWidget(replicationName);
   auto fileRow=[this,left](QString title,QLineEdit*& field){left->addWidget(muted(title));auto*r=new QHBoxLayout;left->addLayout(r);field=new QLineEdit;field->setReadOnly(true);r->addWidget(field,1);auto*target=field;smallButton(r,"Importar WAV",[this,target]{auto path=QFileDialog::getOpenFileName(replicationDialog,"Selecionar gravação",{},"WAV (*.wav)");if(!path.isEmpty()){target->setText(path);replicationAuthorized->setChecked(false);}});smallButton(r,"▶",[this,target]{if(!target->text().isEmpty())audition(target->text(),"Gravação de referência / consentimento");});};
   fileRow("1. Amostra natural de 10–30 segundos",replicationReference);
   left->addWidget(muted("2. O locutor deve gravar a frase oficial de consentimento em português, sem alterações:"));
   auto*phrase=new QLabel("Eu sou o proprietário desta voz e autorizo o Google a usá-la para criar um modelo de voz sintética.");phrase->setWordWrap(true);phrase->setTextInteractionFlags(Qt::TextSelectableByMouse);left->addWidget(phrase);
   fileRow("Gravação separada de consentimento",replicationConsent);
   replicationAuthorized=new QCheckBox("O locutor é adulto e autorizou a replicação.");left->addWidget(replicationAuthorized);
   btn(left,"Criar voz replicada",[this]{createReplica();});left->addStretch();
   QVBoxLayout*right;cols->addWidget(panel(right),1);right->addWidget(heading("Minhas vozes no Google",16));right->addWidget(muted("A lista pertence ao projeto da chave Google configurada. A replicação exige plano pago e acesso ao recurso."));
   replicationTable=new QTableWidget(0,3);replicationTable->setHorizontalHeaderLabels({"Locutor","ID","Validade"});replicationTable->horizontalHeader()->setSectionResizeMode(0,QHeaderView::Stretch);replicationTable->horizontalHeader()->setSectionResizeMode(1,QHeaderView::Interactive);replicationTable->horizontalHeader()->setSectionResizeMode(2,QHeaderView::ResizeToContents);replicationTable->setSelectionBehavior(QAbstractItemView::SelectRows);replicationTable->setSelectionMode(QAbstractItemView::SingleSelection);replicationTable->setEditTriggers(QAbstractItemView::NoEditTriggers);right->addWidget(replicationTable,2);
   right->addWidget(muted("Texto de teste ou locução independente"));replicaScript=new QPlainTextEdit("Olá! Esta é uma demonstração da minha voz no Catarina Spot Studio.");replicaScript->setMinimumHeight(60);replicaScript->setMaximumHeight(90);right->addWidget(replicaScript);
   replicaStyle=new QLineEdit("Português brasileiro, locução natural e clara.");replicaStyle->setPlaceholderText("Direção de locução");right->addWidget(replicaStyle);
   auto*actions=new QHBoxLayout;right->addLayout(actions);smallButton(actions,"Atualizar",[this]{syncReplicas();});smallButton(actions,"▶ Gerar voz",[this]{previewReplica();});smallButton(actions,"Usar no comercial",[this]{useReplica();});
   replicationStatus=muted("Atualize para carregar as vozes do seu projeto.");l->addWidget(replicationStatus);
   auto*bottom=new QHBoxLayout;l->addLayout(bottom);smallButton(bottom,"■ Parar áudio",[this]{stopAudition();});smallButton(bottom,"Exportar WAV",[this]{exportReplica();});bottom->addStretch();smallButton(bottom,"Fechar",[this]{stopAudition();replicationDialog->hide();});
  }
  replicationDialog->show();replicationDialog->raise();replicationDialog->activateWindow();if(!busy&&!googleKey->text().trimmed().isEmpty()&&replicaProjectKey!=currentGoogleFingerprint())syncReplicas();
 }

 QTableWidget* libraryTable=nullptr;
 QLineEdit* librarySearch=nullptr;
 QComboBox *libraryFilter=nullptr,*libraryCategory=nullptr;
 QLabel *libraryInfo=nullptr,*libraryNow=nullptr;
 QSlider* librarySeek=nullptr;
 QJsonArray audioLibrary;
 QLabel* boardHeaders[4]={};
 void saveLibrary(){QSettings cfg("Catarina","SpotStudioAI");cfg.setValue("audioLibrary",QJsonDocument(audioLibrary).toJson(QJsonDocument::Compact));}
 void loadLibrary(){QSettings cfg("Catarina","SpotStudioAI");audioLibrary=QJsonDocument::fromJson(cfg.value("audioLibrary").toByteArray()).array();}
 void refreshLibrary(){
  if(!libraryTable)return;libraryTable->setRowCount(0);
  const QString search=librarySearch->text().trimmed();const int filter=libraryFilter->currentIndex();
  for(int i=0;i<audioLibrary.size();i++){auto o=audioLibrary.at(i).toObject();QString path=o.value("path").toString(),category=o.value("category").toString("Trilha");bool fav=o.value("favorite").toBool();QString label=QFileInfo(path).completeBaseName();
   if(filter==1&&category!="Trilha")continue;if(filter==2&&category!="Efeito")continue;if(filter==3&&!fav)continue;
   if(!(label+" "+path+" "+category).contains(search,Qt::CaseInsensitive))continue;
   int row=libraryTable->rowCount();libraryTable->insertRow(row);
   auto*nameItem=new QTableWidgetItem(label);nameItem->setData(Qt::UserRole,i);nameItem->setToolTip(path);libraryTable->setItem(row,0,nameItem);
   libraryTable->setItem(row,1,new QTableWidgetItem(category));libraryTable->setItem(row,2,new QTableWidgetItem(fav?"★":"☆"));libraryTable->setItem(row,3,new QTableWidgetItem(QFileInfo(path).isFile()?"Disponível":"Ausente"));
  }libraryInfo->setText(QString("%1 áudio(s) • %2 no acervo").arg(libraryTable->rowCount()).arg(audioLibrary.size()));
 }
 int libraryIndex()const{int row=libraryTable->currentRow();auto*item=row>=0?libraryTable->item(row,0):nullptr;int i=item?item->data(Qt::UserRole).toInt():-1;return i>=0&&i<audioLibrary.size()?i:-1;}
 void addLibraryFiles(bool folder){
  QStringList paths;QString category=libraryCategory->currentText();if(folder){QString dir=QFileDialog::getExistingDirectory(this,"Pasta de áudios");if(dir.isEmpty())return;
   QDirIterator it(dir,{"*.wav","*.mp3","*.flac","*.ogg","*.m4a","*.aac"},QDir::Files,QDirIterator::Subdirectories);
   while(it.hasNext()&&paths.size()<5000)paths<<it.next();
  }else paths=QFileDialog::getOpenFileNames(this,"Adicionar à biblioteca",{},"Áudio (*.wav *.mp3 *.flac *.ogg *.m4a *.aac)");
  if(paths.isEmpty())return;QSet<QString> known;for(auto v:audioLibrary)known.insert(v.toObject().value("path").toString().toCaseFolded());
  int added=0;for(auto&path:paths){path=QFileInfo(path).absoluteFilePath();if(!QFileInfo(path).isFile()||known.contains(path.toCaseFolded()))continue;known.insert(path.toCaseFolded());audioLibrary.append(QJsonObject{{"path",path},{"category",category},{"favorite",false}});added++;}
  saveLibrary();refreshLibrary();msg(QString("%1 áudio(s) adicionado(s) à biblioteca.").arg(added));
 }
 void previewLibrary(){int i=libraryIndex();if(i<0)return;QString path=audioLibrary.at(i).toObject().value("path").toString();audition(path,QFileInfo(path).completeBaseName());}
 void useLibrary(){
  int i=libraryIndex();if(i<0)return;auto o=audioLibrary.at(i).toObject();QString path=o.value("path").toString(),error;Clip c;
  if(!loadImportedAudio(path,c,error)){QMessageBox::warning(this,"Biblioteca",error);return;}
  c.track=o.value("category").toString()=="Efeito"?2:1;c.gain=c.track==1?-14:-8;
  rememberEdit();clips.push_back(std::move(c));refresh();saveCurrent();msg("Áudio adicionado ao editor.");
 }
 void toggleLibraryFavorite(){int i=libraryIndex();if(i<0)return;auto o=audioLibrary.at(i).toObject();o["favorite"]=!o.value("favorite").toBool();audioLibrary.replace(i,o);saveLibrary();refreshLibrary();}
 void removeLibraryEntry(){int i=libraryIndex();if(i<0)return;if(QMessageBox::question(this,"Biblioteca","Remover somente a referência da biblioteca? O arquivo original será preservado.")!=QMessageBox::Yes)return;audioLibrary.removeAt(i);saveLibrary();refreshLibrary();}
 void changeLibraryCategory(){int i=libraryIndex();if(i<0)return;auto o=audioLibrary.at(i).toObject();o["category"]=o.value("category").toString()=="Efeito"?"Trilha":"Efeito";audioLibrary.replace(i,o);saveLibrary();refreshLibrary();}
 void adjustTrackGain(int track,double value){bool found=false;for(auto&c:clips)if(c.track==track)found=true;if(!found){msg("Adicione áudio à pista primeiro.");return;}rememberEdit();for(auto&c:clips)if(c.track==track)c.gain=std::clamp(value,-60.,24.);refresh();saveCurrent();}

 struct EditState{std::vector<Clip> clips;Fx fx;};
 std::vector<EditState> undoStack,redoStack;
 void applyFx(const Fx& f){
  threshold->setValue(f.threshold);ratio->setValue(f.ratio);body->setValue(f.body);air->setValue(f.air);makeup->setValue(f.makeup);
  hp->setValue(f.hp);attackMs->setValue(f.attackMs);releaseMs->setValue(f.releaseMs);knee->setValue(f.knee);deess->setValue(f.deess);saturation->setValue(f.saturation);ceiling->setValue(f.ceiling);duckDb->setValue(f.duckDb);
  enabled->setChecked(f.active);duck->setChecked(f.duck);master->setChecked(f.master);limiter->setChecked(f.limiter);updateProcessorGraph();
 }
 QPushButton *undoButton=nullptr,*redoButton=nullptr;
 QLabel* editTime=nullptr;
 QScrollArea* timelineScroll=nullptr;
 QSlider* zoomSlider=nullptr;
 qint64 pendingSeek=-1;
 QWidget* editorPage=nullptr;
 void stopKeepCursor(){
  double where=timeline->pos;pendingSeek=-1;{QSignalBlocker block(&player);player.stop();}timeline->pos=where;updateCursor(where);timeline->update();
 }
 void toggleEditorPlayback(){if(player.playbackState()!=QMediaPlayer::StoppedState||pendingSeek>=0)stopKeepCursor();else play(false,false,true);}
 bool eventFilter(QObject* watched,QEvent* event)override{
  if(event->type()==QEvent::KeyPress&&editorPage&&editorPage->isVisible()&&!busy&&!QApplication::activeModalWidget()){
   auto*w=QApplication::focusWidget();auto*k=static_cast<QKeyEvent*>(event);
   if(w&&(w==editorPage||editorPage->isAncestorOf(w))&&!qobject_cast<QLineEdit*>(w)&&!qobject_cast<QPlainTextEdit*>(w)&&!qobject_cast<QTextEdit*>(w)&&!qobject_cast<QAbstractSpinBox*>(w)&&!qobject_cast<QComboBox*>(w)&&k->modifiers()==Qt::NoModifier){
    if(k->key()==Qt::Key_Space||k->key()==Qt::Key_T||k->key()==Qt::Key_Delete||k->key()==Qt::Key_Escape){if(!k->isAutoRepeat()){if(k->key()==Qt::Key_Space)toggleEditorPlayback();else if(k->key()==Qt::Key_T)splitClip();else if(k->key()==Qt::Key_Delete)deleteClip();else timeline->clearRange();}return true;}
    if(k->key()==Qt::Key_Up||k->key()==Qt::Key_Down){changeZoom(k->key()==Qt::Key_Up?1:-1);return true;}
    if(k->key()==Qt::Key_Left||k->key()==Qt::Key_Right){navigateCursor(k->key()==Qt::Key_Right?.1:-.1);return true;}
   }
  }return QMainWindow::eventFilter(watched,event);
 }
 void clipMenu(int i,double at,QPoint global){
  if(i<0||i>=int(clips.size()))return;QMenu menu;
  auto*split=menu.addAction("Dividir no cursor (T)");auto*splitHere=menu.addAction("Dividir neste ponto");auto*duplicate=menu.addAction("Duplicar");menu.addSeparator();auto*resetFade=menu.addAction("Zerar fades");auto*resetGain=menu.addAction("Restaurar ganho (0 dB)");auto*removePoint=menu.addAction("Remover ponto de automação mais próximo");auto*clearPoints=menu.addAction("Limpar automação de volume");removePoint->setEnabled(!clips[size_t(i)].automation.isEmpty());clearPoints->setEnabled(!clips[size_t(i)].automation.isEmpty());menu.addSeparator();auto*removeRegion=menu.addAction("Excluir seleção e juntar (Delete)");auto*leaveGap=menu.addAction("Excluir seleção mantendo espaço");removeRegion->setEnabled(timeline->hasRange());leaveGap->setEnabled(timeline->hasRange());auto*remove=menu.addAction("Excluir clipe inteiro");
  auto*action=menu.exec(global);if(!action)return;
  if(action==split)splitClip();else if(action==splitHere){timeline->pos=at;updateCursor(at);splitClip();}else if(action==duplicate)duplicateClip();else if(action==removeRegion)deleteRegion(true);else if(action==leaveGap)deleteRegion(false);else if(action==remove)deleteWholeClip();else if(action==resetFade||action==resetGain||action==removePoint||action==clearPoints){
   rememberEdit();auto&c=clips[size_t(i)];if(action==resetFade)c.fadeIn=c.fadeOut=0;else if(action==resetGain)c.gain=0;else if(action==clearPoints)c.automation.clear();
   else{double t=c.trim+at-c.start;int best=-1;double dist=1e9;for(int j=0;j<c.automation.size();j++){double d=std::abs(c.automation.at(j).time-t);if(d<dist){dist=d;best=j;}}if(best>=0)c.automation.removeAt(best);}
   refresh();
  }
 }

 void updateUndo(){if(undoButton)undoButton->setEnabled(!undoStack.empty());if(redoButton)redoButton->setEnabled(!redoStack.empty());}
 void rememberEdit(){invalidateMixOverview();stopKeepCursor();undoStack.push_back({clips,settings()});if(undoStack.size()>20)undoStack.erase(undoStack.begin());redoStack.clear();updateUndo();}
 void clearUndo(){undoStack.clear();redoStack.clear();updateUndo();}
 void restoreEdit(bool redo){auto&src=redo?redoStack:undoStack;auto&dst=redo?undoStack:redoStack;if(src.empty())return;player.stop();dst.push_back({clips,settings()});auto snapshot=std::move(src.back());src.pop_back();clips=std::move(snapshot.clips);applyFx(snapshot.fx);timeline->selected=-1;refresh();updateUndo();msg(redo?"Alteração refeita.":"Alteração desfeita.");}
 int selectedClip()const{int i=table->currentRow();return i>=0&&i<int(clips.size())?i:-1;}
 void selectEditorClip(int i){if(i>=0&&i<int(clips.size()))table->selectRow(i);else{table->clearSelection();table->setCurrentCell(-1,-1);}timeline->selected=i;timeline->update();}
 void deleteWholeClip(){int i=selectedClip();if(i<0)return;rememberEdit();clips.erase(clips.begin()+i);refresh();selectEditorClip(-1);}
 void deleteRegion(bool closeGap){
  if(!timeline->hasRange())return;int i=timeline->rangeClip;double from=timeline->rangeStart,to=timeline->rangeEnd;
  auto parts=removeClipRegion(clips[size_t(i)],from,to,closeGap);rememberEdit();clips.erase(clips.begin()+i);clips.insert(clips.begin()+i,parts.begin(),parts.end());refresh();selectEditorClip(parts.empty()?-1:i);timeline->pos=from;updateCursor(from);timeline->update();saveCurrent();msg(QString("Trecho de %1 s removido. Outras pistas preservadas.").arg(to-from,0,'f',3));
 }
 void deleteClip(){if(timeline->hasRange())deleteRegion(true);else deleteWholeClip();}
 QLabel* selectionInfo=nullptr;
 void showSelectionInfo(){if(selectionInfo)selectionInfo->setText(timeline->hasRange()?QString("Seleção: %1 – %2 s | %3 s").arg(timeline->rangeStart,0,'f',3).arg(timeline->rangeEnd,0,'f',3).arg(timeline->rangeEnd-timeline->rangeStart,0,'f',3):QString("Sem seleção de trecho"));}
 void navigateCursor(double delta){double t=std::clamp(timeline->pos+delta,0.,std::min(timeline->span(),double(LIMIT)));timeline->pos=t;updateCursor(t);timeline->update();if(player.playbackState()==QMediaPlayer::PlayingState)player.setPosition(qint64(t*1000));centerCursor(); }
 void centerCursor(){if(timelineScroll)timelineScroll->horizontalScrollBar()->setValue(timeline->xFor(timeline->pos)-timelineScroll->viewport()->width()/2);}
 void changeZoom(int delta){if(zoomSlider)zoomSlider->setValue(std::clamp(zoomSlider->value()+delta,zoomSlider->minimum(),zoomSlider->maximum()));}
 void duplicateClip(){int i=selectedClip();if(i<0)return;Clip c=clips[size_t(i)];c.start+=c.duration();if(c.start+c.duration()>LIMIT){msg("A cópia excede o limite de 180 segundos.");return;}rememberEdit();clips.push_back(std::move(c));refresh();selectEditorClip(int(clips.size())-1);}
 void splitClip(){int i=selectedClip();if(i<0)return;auto&c=clips[size_t(i)];double cut=timeline->pos-c.start,len=c.duration();if(cut<=.02||cut>=len-.02){msg("Posicione o cursor dentro do áudio selecionado.");return;}rememberEdit();Clip right=c;right.start+=cut;right.trim+=cut;right.length=len-cut;right.fadeIn=0;c.length=cut;c.fadeOut=0;c.fadeIn=std::min(c.fadeIn,cut);right.fadeOut=std::min(right.fadeOut,right.length);clips.insert(clips.begin()+i+1,std::move(right));refresh();selectEditorClip(i+1);}
 void updateZoom(){if(!timelineScroll||!zoomSlider)return;int base=std::max(640,timelineScroll->viewport()->width());int w=std::min(100000,int(base*std::pow(1.32,zoomSlider->value()-1)));timeline->setMinimumWidth(w);timeline->resize(w,timeline->height());timeline->update();centerCursor();QTimer::singleShot(0,this,[this]{centerCursor();});}
 void updateCursor(double seconds){if(mixOverview)mixOverview->setCursorTime(seconds);if(editTime)editTime->setText(QString("%1:%2.%3").arg(int(seconds)/60,2,10,QChar('0')).arg(int(seconds)%60,2,10,QChar('0')).arg(int(seconds*1000)%1000,3,10,QChar('0')));}

 QAudioOutput auditionOutput;
 QMediaPlayer auditionPlayer;
 QLineEdit* voiceSearch=nullptr;
 QComboBox* voiceFilter=nullptr;
 QGridLayout* voiceCards=nullptr;
 QVBoxLayout* takeRows=nullptr;
 QLabel *selectedVoice=nullptr,*takeCount=nullptr,*auditionLabel=nullptr;
 QSlider* auditionSeek=nullptr;
 QString profileId;
 QJsonArray profiles,takes;
 QStringList favorites;
 const QStringList studioVoices={"Kore","Puck","Charon","Fenrir","Aoede","Zephyr","Orus","Leda","Achird","Algenib","Algieba","Alnilam","Autonoe","Callirrhoe","Despina","Enceladus","Erinome","Gacrux","Iapetus","Laomedeia","Pulcherrima","Rasalgethi","Sadachbia","Sadaltager","Schedar","Sulafat","Umbriel","Vindemiatrix","Zubenelgenubi","Achernar"};
 QString voiceStorage() const {return QStandardPaths::writableLocation(QStandardPaths::AppLocalDataLocation)+"/Vozes";}
 void saveVoicePreferences(){
  QSettings cfg("Catarina","SpotStudioAI");
  cfg.setValue("voiceProfiles",QJsonDocument(profiles).toJson(QJsonDocument::Compact));
  cfg.setValue("favoriteVoices",favorites);
 }
 void readVoicePreferences(){
  QSettings cfg("Catarina","SpotStudioAI");profiles=QJsonDocument::fromJson(cfg.value("voiceProfiles").toByteArray()).array();favorites=cfg.value("favoriteVoices").toStringList();
 }
 void stopAudition(){auditionPlayer.stop();auditionPlayer.setSource(QUrl());if(auditionLabel)auditionLabel->setText("Pré-escuta • nenhuma faixa");if(libraryNow)libraryNow->setText("Nenhum áudio em pré-escuta");}
 void audition(QString path,QString label){
  if(!QFileInfo::exists(path)){msg("Áudio indisponível: "+path);return;}
  player.stop();auditionPlayer.stop();auditionPlayer.setSource(QUrl::fromLocalFile(path));auditionLabel->setText(label);if(libraryNow)libraryNow->setText(label);auditionPlayer.play();
 }
 void selectVoice(QString voice,QString id={},QString delivery={},int presetIndex=-1){
  profileId=id;{QSignalBlocker block(ttsVoice);ttsVoice->setCurrentText(voice);}
  if(!delivery.isEmpty())direction->setText(delivery);
  if(presetIndex>=0&&presetIndex<preset->count())preset->setCurrentIndex(presetIndex);
  refreshVoiceCards();
 }
 void createVoiceProfile(QString id={}){
  QJsonObject old;for(auto v:profiles)if(v.toObject().value("id").toString()==id)old=v.toObject();
  QDialog d(this);d.setWindowTitle(id.isEmpty()?"Criar perfil de locutor":"Editar perfil de locutor");d.resize(590,610);
  auto*l=new QVBoxLayout(&d);l->setContentsMargins(22,20,22,20);l->setSpacing(12);l->addWidget(heading(id.isEmpty()?"Criar voz própria":"Editar voz própria",22));
  l->addWidget(muted("Salve um perfil a partir de uma voz Gemini. Nome, interpretação e acabamento ficam disponíveis para os próximos comerciais. Não cria uma nova voz biométrica."));
  auto*f=new QFormLayout;l->addLayout(f);auto*n=new QLineEdit(old.value("name").toString());n->setPlaceholderText("Ex.: Carlos • Comercial");f->addRow("Nome do locutor",n);
  auto*base=new QComboBox;base->addItems(studioVoices);base->setEditable(true);base->setCurrentText(old.value("voice").toString(ttsVoice->currentText()));f->addRow("Voz base / ID",base);
  auto*category=new QComboBox;category->addItems({"Comercial","Institucional","Jornalismo","Jovem","Emocional","Carro de som","Outro"});category->setCurrentText(old.value("category").toString("Comercial"));f->addRow("Categoria",category);
  auto*pace=new QComboBox;pace->addItems({"Natural","Mais lento","Dinâmico","Rápido"});pace->setCurrentText(old.value("pace").toString("Natural"));f->addRow("Ritmo",pace);
  auto*energy=new QComboBox;energy->addItems({"Equilibrada","Suave","Alta","Muito alta"});energy->setCurrentText(old.value("energy").toString("Equilibrada"));f->addRow("Energia",energy);
  auto*finish=new QComboBox;for(int i=0;i<preset->count();i++)finish->addItem(preset->itemText(i));finish->setCurrentIndex(std::clamp(old.value("preset").toInt(preset->currentIndex()),0,finish->count()-1));f->addRow("Acabamento de voz",finish);
  l->addWidget(heading("Interpretação",15));auto*delivery=new QPlainTextEdit(old.value("direction").toString(direction->text()));delivery->setPlaceholderText("Intenção, emoção, ritmo, presença e instruções de locução");delivery->setMaximumHeight(125);l->addWidget(delivery);
  l->addWidget(muted("A direção é enviada separadamente do texto falado. O perfil não altera permanentemente a idade, o timbre ou a identidade da voz base."));
  auto*row=new QHBoxLayout;l->addLayout(row);row->addStretch();smallButton(row,"Cancelar",[&]{d.reject();});smallButton(row,"Salvar perfil",[&]{if(n->text().trimmed().isEmpty()||base->currentText().trimmed().isEmpty()){n->setFocus();return;}d.accept();});
  if(d.exec()!=QDialog::Accepted)return;
  QString newId=id.isEmpty()?QUuid::createUuid().toString(QUuid::WithoutBraces):id;
  QJsonObject item{{"id",newId},{"name",n->text().trimmed()},{"voice",base->currentText().trimmed()},{"category",category->currentText()},{"pace",pace->currentText()},{"energy",energy->currentText()},{"preset",finish->currentIndex()},{"direction",delivery->toPlainText().trimmed()}};
  bool found=false;for(int i=0;i<profiles.size();i++)if(profiles.at(i).toObject().value("id").toString()==newId){profiles.replace(i,item);found=true;break;}if(!found)profiles.append(item);
  saveVoicePreferences();selectVoice(item.value("voice").toString(),newId,profileDirection(item),finish->currentIndex());
 }
 QString profileDirection(const QJsonObject& p){return p.value("direction").toString()+" | Ritmo: "+p.value("pace").toString()+" | Energia: "+p.value("energy").toString();}
 void deleteVoiceProfile(QString id){
  if(QMessageBox::question(this,"Remover perfil","Remover este perfil da biblioteca? Os áudios existentes não serão apagados.")!=QMessageBox::Yes)return;
  for(int i=0;i<profiles.size();i++)if(profiles.at(i).toObject().value("id").toString()==id){profiles.removeAt(i);break;}
  if(profileId==id)profileId.clear();saveVoicePreferences();refreshVoiceCards();
 }
 void refreshVoiceCards(){
  if(!voiceCards)return;
  while(auto*item=voiceCards->takeAt(0)){if(auto*w=item->widget())w->deleteLater();delete item;}
  QString search=voiceSearch->text().trimmed();int filter=voiceFilter->currentIndex();int index=0;
  auto card=[&](QString title,QString voice,QString id,QString desc,QString delivery,int presetIndex){
   QString key=id.isEmpty()?voice:id;bool fav=favorites.contains(key);
   if(filter==1&&!fav)return;if(filter==2&&id.isEmpty()&&!validVoiceId(voice))return;if(filter==3&&!validVoiceId(voice))return;
   if(!(title+" "+voice+" "+desc).contains(search,Qt::CaseInsensitive))return;
   auto*w=new QWidget;w->setObjectName("voiceCard");auto*vl=new QVBoxLayout(w);vl->setContentsMargins(5,3,5,3);vl->setSpacing(2);
   auto*top=new QHBoxLayout;vl->addLayout(top);auto*b=new QPushButton(title);b->setCheckable(true);b->setChecked(id.isEmpty()?profileId.isEmpty()&&ttsVoice->currentText()==voice:profileId==id);b->setObjectName("voiceChoice");b->setToolTip(title+" • "+voice);top->addWidget(b,1);connect(b,&QPushButton::clicked,this,[this,voice,id,delivery,presetIndex]{selectVoice(voice,id,delivery,presetIndex);});
   auto*star=smallButton(top,fav?"★":"☆",[this,key]{if(favorites.contains(key))favorites.removeAll(key);else favorites.append(key);saveVoicePreferences();refreshVoiceCards();});star->setObjectName("iconButton");star->setToolTip("Favorito");star->setFixedWidth(28);
   auto*bottom=new QHBoxLayout;vl->addLayout(bottom);auto*subtitle=muted(desc);subtitle->setWordWrap(false);bottom->addWidget(subtitle,1);
   auto*play=smallButton(bottom,"▶",[this,voice,delivery,title]{previewVoice(voice,delivery,title);});play->setObjectName("iconButton");play->setToolTip("Ouvir demonstração");play->setFixedWidth(30);
   if(!id.isEmpty()){auto*edit=smallButton(bottom,"⋯",[this,id]{QMenu menu;auto*a=menu.addAction("Editar perfil");auto*b=menu.addAction("Remover perfil");auto*chosen=menu.exec(QCursor::pos());if(chosen==a)createVoiceProfile(id);else if(chosen==b)deleteVoiceProfile(id);});edit->setObjectName("iconButton");edit->setFixedWidth(28);}
   voiceCards->addWidget(w,index/3,index%3);index++;
  };
  QString label=ttsVoice->currentText();for(auto v:profiles){auto p=v.toObject();if(p.value("id").toString()==profileId)label=p.value("name").toString()+" • "+p.value("voice").toString();card(p.value("name").toString(),p.value("voice").toString(),p.value("id").toString(),p.value("category").toString(),profileDirection(p),p.value("preset").toInt(0));}
  for(auto v:replicatedVoices){auto o=v.toObject();QString id=o.value("id").toString();if(validVoiceId(id)){QString n=o.value("display_name").toString(id);if(ttsVoice->currentText()==id)label=n;card(n,id,{},"Voice Replication",{},-1);}}
  for(auto&v:studioVoices)card(v,v,{},"Gemini • Estúdio",{},-1);
  if(index==0)voiceCards->addWidget(muted("Nenhuma voz encontrada."),0,0,1,3);
  for(int i=0;i<3;i++)voiceCards->setColumnStretch(i,1);
  selectedVoice->setText("Selecionada: "+label);
 }
 void previewVoice(QString voice,QString delivery,QString title){
  QString sample="Olá! Esta é uma demonstração de voz do Catarina Spot Studio. Criatividade, presença e qualidade para o seu comercial.";
  if(delivery.isEmpty())delivery="Português brasileiro. Locução natural, clara e profissional.";
  QString dir=voiceStorage()+"/Previews";if(!QDir().mkpath(dir)){msg("Não foi possível criar a pasta de pré-escutas.");return;}
  QString hash=QString::fromLatin1(QCryptographicHash::hash((ttsModel->text()+"|"+voice+"|"+delivery+"|"+sample).toUtf8(),QCryptographicHash::Sha256).toHex());
  QString path=dir+"/"+hash+".wav";if(QFileInfo::exists(path)){audition(path,"Demonstração • "+title);return;}
  if(QMessageBox::question(this,"Pré-escuta","Gerar uma pequena amostra com a API Google? Pode consumir créditos. Depois de gerada, ficará disponível offline.")!=QMessageBox::Yes)return;
  synthesize(sample,voice,delivery,path,[this,path,title](double){audition(path,"Demonstração • "+title);});
 }
 void refreshTakes(){
  if(!takeRows)return;
  while(auto*item=takeRows->takeAt(0)){if(auto*w=item->widget())w->deleteLater();delete item;}
  takeCount->setText(QString("%1 locução(ões) gerada(s)").arg(takes.size()));
  if(takes.isEmpty())takeRows->addWidget(muted("As locuções geradas aparecerão aqui. Ouça e escolha a melhor versão antes de adicionar ao editor."));
  for(int i=0;i<takes.size();i++){
   auto t=takes.at(i).toObject();QString path=t.value("path").toString(),title=t.value("title").toString();auto*w=new QWidget;w->setObjectName("voiceCard");auto*row=new QHBoxLayout(w);row->setContentsMargins(7,4,7,4);row->setSpacing(4);
   auto*desc=new QVBoxLayout;row->addLayout(desc,1);desc->addWidget(heading(title,14));desc->addWidget(muted(QString("%1 s • %2").arg(t.value("seconds").toDouble(),0,'f',1).arg(t.value("date").toString())));
   smallButton(row,"▶ Ouvir",[this,path,title]{audition(path,title);});
   smallButton(row,"Salvar WAV",[this,path]{QString dest=QFileDialog::getSaveFileName(this,"Salvar voz original",QFileInfo(path).fileName(),"WAV (*.wav)");if(dest.isEmpty())return;if(!dest.endsWith(".wav",Qt::CaseInsensitive))dest+=".wav";QFile src(path);if(!src.open(QIODevice::ReadOnly)){msg("Voz original indisponível.");return;}QSaveFile f(dest);QByteArray b=src.readAll();msg(f.open(QIODevice::WriteOnly)&&f.write(b)==b.size()&&f.commit()?"Voz original exportada.":"Falha ao salvar voz.");});
   smallButton(row,"Usar voz",[this,path]{if(useTake(path,false))tabs->setCurrentIndex(2);});takeRows->addWidget(w);
  }
 }
 bool useTake(QString path,bool autoMix){
  Clip c;if(!loadWav(path,c)){apiError("Não foi possível abrir esta locução.");return false;}
  bool hasVoice=std::any_of(clips.begin(),clips.end(),[](const Clip& c){return c.track==0;});
  bool replaceExisting=false;
  if(hasVoice){QMessageBox d(this);d.setWindowTitle("Usar locução");d.setText("Já há uma voz no editor. O que deseja fazer?");auto*r=d.addButton("Substituir vozes",QMessageBox::AcceptRole);auto*a=d.addButton("Adicionar ao final",QMessageBox::ActionRole);d.addButton(QMessageBox::Cancel);d.exec();if(d.clickedButton()==r)replaceExisting=true;else if(d.clickedButton()!=a)return false;}
  c.track=0;if(!replaceExisting)for(auto&v:clips)if(v.track==0)c.start=std::max(c.start,v.start+v.duration());
  if(c.start+c.duration()>LIMIT){apiError("A locução excede o limite de 180 segundos do editor.");return false;}
  stopAudition();rememberEdit();if(replaceExisting)clips.erase(std::remove_if(clips.begin(),clips.end(),[](const Clip& c){return c.track==0;}),clips.end());
  clips.push_back(std::move(c));if(projectStatus->currentIndex()==0)projectStatus->setCurrentIndex(1);refresh();saveCurrent();msg("Locução selecionada. Original preservado.");
  if(autoMix){tabs->setCurrentIndex(3);enabled->setChecked(true);duck->setChecked(true);master->setChecked(true);play();}
  return true;
 }

 QStackedWidget* pages=nullptr;
 QWidget *homePage=nullptr,*workPage=nullptr;
 QLineEdit* searchProjects=nullptr;
 QComboBox* projectStatus=nullptr;
 QLabel *projectCount=nullptr,*wordCount=nullptr;
 QVBoxLayout* boardColumns[4]={};
 QPushButton* stepButtons[4]={};
 QString projectPath;
 bool projectActive=false;
 const QStringList phases={"Ideias","Em andamento","Revisão","Exportados"};
 QString projectsDir() const {return QStandardPaths::writableLocation(QStandardPaths::AppLocalDataLocation)+"/Projetos";}
 QLabel* heading(QString t,int px=19){
  auto*q=new QLabel(t);studioStyle(q,QString("font-size:%1px;font-weight:600;color:#eeedf6;background:transparent;").arg(px));return q;
 }
 QLabel* muted(QString t){auto*q=new QLabel(t);q->setWordWrap(true);studioStyle(q,"color:#a0a1b1;background:transparent;");return q;}
 QWidget* panel(QVBoxLayout*& l){
  auto*w=new QWidget;w->setObjectName("panel");l=new QVBoxLayout(w);l->setContentsMargins(18,16,18,16);l->setSpacing(10);return w;
 }
 QPushButton* smallButton(QLayout*l,QString title,std::function<void()> fn){auto*b=btn(l,title,fn);b->setSizePolicy(QSizePolicy::Fixed,QSizePolicy::Fixed);return b;}
 void showWorkspace(){projectActive=true;pages->setCurrentWidget(workPage);}
 void updateSteps(int index){for(int i=0;i<4;i++)if(stepButtons[i]){
  QString bg=i==index?"#7154e5":i<index?"#393056":"#252733";QString fg=i==index?"#fff":i<index?(studioLight?"#5634c5":"#fff"):"#aaaaba";
  studioStyle(stepButtons[i],QString("QPushButton{background:%1;color:%2;border:1px solid #393b48;border-radius:18px;padding:6px 15px;font-weight:600;} QPushButton:hover{border-color:#9777f1;}").arg(bg,fg));
 }}
 void populateBoard(){
  if(!searchProjects)return;for(auto*l:boardColumns)if(l){while(auto*item=l->takeAt(0)){if(auto*w=item->widget())w->deleteLater();delete item;}}
  QDir().mkpath(projectsDir());
  QSettings cfg("Catarina","SpotStudioAI");QStringList paths=cfg.value("projectFiles").toStringList();
  QDir dir(projectsDir());for(auto&file:dir.entryInfoList({"*.spot.json"},QDir::Files,QDir::Time))paths.append(file.absoluteFilePath());
  paths.removeDuplicates();
  struct Entry{QString path,title,phase,summary;QDateTime updated;int seconds;};QList<Entry> entries;
  for(auto&path:paths){QFile file(path);if(!file.open(QIODevice::ReadOnly))continue;auto doc=QJsonDocument::fromJson(file.readAll());if(!doc.isObject())continue;auto o=doc.object();QString t=o.value("name").toString("Sem título"),summary=o.value("brief").toString();if(summary.isEmpty())summary=o.value("text").toString().simplified();if(!searchProjects->text().trimmed().isEmpty()&&!QString(t+" "+summary).contains(searchProjects->text().trimmed(),Qt::CaseInsensitive))continue;
   entries.append(Entry{path,t,o.value("status").toString("Ideias"),summary,QFileInfo(path).lastModified(),o.value("targetSeconds").toInt(30)});
  }
  std::sort(entries.begin(),entries.end(),[](const Entry&a,const Entry&b){return a.updated>b.updated;});
  int counts[4]={};for(auto&e:entries){int i=phases.indexOf(e.phase);if(i<0)i=0;counts[i]++;
   auto*card=new QPushButton;card->setObjectName("projectCard");card->setMinimumHeight(88);card->setSizePolicy(QSizePolicy::Expanding,QSizePolicy::Fixed);card->setCursor(Qt::PointingHandCursor);
   card->setText(e.title+"\n"+QString::number(e.seconds)+" s  •  "+e.updated.toString("dd/MM/yyyy  HH:mm")+"\n"+(e.summary.isEmpty()?"Sem roteiro ainda":e.summary.simplified().left(68)+(e.summary.size()>68?"…":"")));
   card->setToolTip(e.title+"\n"+e.path);connect(card,&QPushButton::clicked,this,[this,path=e.path]{if(loadProject(path))showWorkspace();});boardColumns[i]->addWidget(card);
  }
  for(int i=0;i<4;i++){if(boardHeaders[i])boardHeaders[i]->setText(phases[i]+"   "+QString::number(counts[i]));if(!counts[i])boardColumns[i]->addWidget(muted("Nenhum projeto nesta etapa"));boardColumns[i]->addStretch();}
  projectCount->setText(QString("%1 projeto(s)").arg(entries.size()));
 }
 void makeHome(){
  homePage=new QWidget;auto*l=new QVBoxLayout(homePage);l->setContentsMargins(16,12,16,12);l->setSpacing(10);
  auto*top=new QHBoxLayout;l->addLayout(top);auto*labels=new QVBoxLayout;top->addLayout(labels,1);labels->addWidget(heading("Meus projetos",25));labels->addWidget(muted("Organize e acompanhe a produção dos seus comerciais."));
  smallButton(top,"+ Novo projeto",[this]{newProject();});smallButton(top,"Abrir arquivo",[this]{open();});
  auto*filters=new QHBoxLayout;l->addLayout(filters);searchProjects=new QLineEdit;searchProjects->setPlaceholderText("Buscar projetos…");searchProjects->setMaximumWidth(400);filters->addWidget(searchProjects);filters->addStretch();projectCount=muted("");filters->addWidget(projectCount);
  auto*board=new QHBoxLayout;l->addLayout(board,1);board->setSpacing(12);
  for(int i=0;i<4;i++){auto*column=new QWidget;column->setObjectName("boardColumn");auto*cl=new QVBoxLayout(column);cl->setContentsMargins(8,8,8,8);cl->setSpacing(6);boardHeaders[i]=heading(phases[i],15);const QStringList accent={"#a6a4c1","#b49aff","#f0b971","#74cfa3"};studioStyle(boardHeaders[i],"color:"+accent[i]+";font-size:15px;font-weight:600;background:transparent;border-bottom:2px solid "+accent[i]+";padding:7px 2px;");cl->addWidget(boardHeaders[i]);
   auto*scroll=new QScrollArea;scroll->setWidgetResizable(true);scroll->setFrameShape(QFrame::NoFrame);scroll->setHorizontalScrollBarPolicy(Qt::ScrollBarAlwaysOff);auto*inner=new QWidget;inner->setStyleSheet("background:transparent;");boardColumns[i]=new QVBoxLayout(inner);boardColumns[i]->setContentsMargins(0,0,0,0);boardColumns[i]->setSpacing(8);scroll->setWidget(inner);cl->addWidget(scroll,1);board->addWidget(column,1);}
  connect(searchProjects,&QLineEdit::textChanged,this,[this]{populateBoard();});
  pages->addWidget(homePage);
 }
 void rememberProject(QString path){QSettings cfg("Catarina","SpotStudioAI");QStringList paths=cfg.value("projectFiles").toStringList();path=QFileInfo(path).absoluteFilePath();paths.removeAll(path);paths.prepend(path);cfg.setValue("projectFiles",paths);}
 void newProject(){
  QDialog dialog(this);dialog.setWindowTitle("Novo projeto");dialog.setMinimumWidth(440);auto*l=new QVBoxLayout(&dialog);l->setContentsMargins(22,22,22,22);l->addWidget(heading("Novo projeto"));
  auto*form=new QFormLayout;l->addLayout(form);auto*title=new QLineEdit;title->setPlaceholderText("Ex.: Campanha de Natal");auto*client=new QLineEdit;client->setPlaceholderText("Cliente / informações iniciais");auto*sec=new QSpinBox;sec->setRange(10,120);sec->setValue(30);sec->setSuffix(" s");
  form->addRow("Nome do comercial",title);form->addRow("Cliente / briefing",client);form->addRow("Duração",sec);
  auto*row=new QHBoxLayout;l->addLayout(row);row->addStretch();smallButton(row,"Cancelar",[&]{dialog.reject();});smallButton(row,"Criar projeto",[&]{if(title->text().trimmed().isEmpty()){title->setFocus();return;}dialog.accept();});title->setFocus();
  if(dialog.exec()!=QDialog::Accepted)return;
  if(!QDir().mkpath(projectsDir())){msg("Não foi possível criar a pasta de projetos.");return;}
  if(projectActive&&!saveCurrent())return;
  stopAudition();player.stop();player.setSource(QUrl());clips.clear();clearUndo();takes=QJsonArray();profileId.clear();refreshTakes();timeline->pos=0;name->setText(title->text().trimmed());brief->setText(client->text());text->clear();targetSeconds->setValue(sec->value());style->setCurrentIndex(0);ttsVoice->setCurrentIndex(0);direction->setText("Locução comercial brasileira, empolgante, clara, com presença e energia natural.");preset->setCurrentIndex(0);setProcessorPreset(0);enabled->setChecked(true);duck->setChecked(true);master->setChecked(true);limiter->setChecked(true);projectStatus->setCurrentIndex(0);refreshVoiceCards();
  projectPath=projectsDir()+"/"+QUuid::createUuid().toString(QUuid::WithoutBraces)+".spot.json";refresh();tabs->setCurrentIndex(0);showWorkspace();saveCurrent();
 }
 void goHome(){if(projectActive&&!saveCurrent())return;stopAudition();player.stop();projectActive=false;pages->setCurrentWidget(homePage);populateBoard();}

 QNetworkAccessManager network;
 QLineEdit *openKey,*googleKey,*textModel,*ttsModel,*brief,*direction;
 QComboBox *ttsVoice,*style;QSpinBox*targetSeconds;
 QDialog* apiDialog=nullptr;
 bool busy=false;
 void apiError(QString message){msg(message);QMessageBox::warning(this,"Inteligência artificial",message);}
 void request(QString url,QString key,bool google,const QJsonObject& payload,std::function<void(QByteArray)> done,bool get=false){
  if(busy)return;
  if(key.trimmed().isEmpty()){apiError("Configure sua chave de API na aba Ajustes.");return;}
  QNetworkRequest req{QUrl(url)};req.setHeader(QNetworkRequest::ContentTypeHeader,"application/json");req.setTransferTimeout(180000);
  req.setAttribute(QNetworkRequest::RedirectPolicyAttribute,QNetworkRequest::ManualRedirectPolicy);
  if(google)req.setRawHeader("x-goog-api-key",key.trimmed().toUtf8());else req.setRawHeader("Authorization","Bearer "+key.trimmed().toUtf8());
  busy=true;centralWidget()->setEnabled(false);if(apiDialog)apiDialog->setEnabled(false);if(processorDialog)processorDialog->setEnabled(false);if(replicationDialog)replicationDialog->setEnabled(false);msg("Solicitação à API em andamento...");
  QNetworkReply*reply=get?network.get(req):network.post(req,QJsonDocument(payload).toJson(QJsonDocument::Compact));
  connect(reply,&QNetworkReply::finished,this,[this,reply,done,key]{
   auto bytes=reply->readAll();int status=reply->attribute(QNetworkRequest::HttpStatusCodeAttribute).toInt();auto err=reply->error();QString error=reply->errorString();reply->deleteLater();
   busy=false;centralWidget()->setEnabled(true);if(apiDialog)apiDialog->setEnabled(true);if(processorDialog)processorDialog->setEnabled(true);if(replicationDialog)replicationDialog->setEnabled(true);
   if(err!=QNetworkReply::NoError||status<200||status>=300){
    auto obj=QJsonDocument::fromJson(bytes).object().value("error").toObject();QString detail=obj.value("message").toString();
    detail.replace(key,"[chave oculta]");error.replace(key,"[chave oculta]");
    apiError(QString("HTTP %1: %2").arg(status).arg(detail.isEmpty()?error:detail.left(500)));return;
   }done(bytes);
  });
 }
 void testApi(bool google){
  request(google?"https://generativelanguage.googleapis.com/v1beta/models":"https://api.openai.com/v1/models",google?googleKey->text():openKey->text(),google,{},[this,google](QByteArray){msg(google?"Conexão Google OK.":"Conexão OpenAI OK.");QMessageBox::information(this,"API","Conexão autorizada. A geração depende do modelo e da cota.");},true);
 }
 void createScript(bool improve,std::function<void()> continuation={}){
  QString input=improve?text->toPlainText().trimmed():brief->text().trimmed();
  if(input.isEmpty()){apiError(improve?"Insira um texto para melhorar.":"Informe os dados do comercial.");return;}
  if(!text->toPlainText().trimmed().isEmpty()&&QMessageBox::question(this,"Roteiro","Substituir o texto atual pelo resultado da IA?")!=QMessageBox::Yes)return;
  QString prompt=QString("Produza somente o texto falado de um comercial de rádio em português brasileiro. Estilo: %1. Duração aproximada: %2 segundos. Preserve todos os dados fornecidos, não invente ofertas, datas, endereços ou preços. %3\n\n%4").arg(style->currentText()).arg(targetSeconds->value()).arg(improve?"Melhore este roteiro:":"Crie a partir deste briefing:").arg(input);
  QJsonObject payload{{"model",textModel->text().trimmed()},{"input",prompt},{"store",false}};
  request("https://api.openai.com/v1/responses",openKey->text(),false,payload,[this,continuation](QByteArray b){
   auto root=QJsonDocument::fromJson(b).object();QString result;
   for(auto item:root.value("output").toArray()){
    auto o=item.toObject();if(o.value("type").toString()!="message")continue;
    for(auto part:o.value("content").toArray()){auto p=part.toObject();if(p.value("type").toString()=="output_text")result+=p.value("text").toString();}
   }
   result=result.trimmed();
   if(result.isEmpty()){apiError("A API retornou um roteiro vazio.");return;}text->setPlainText(result);msg("Roteiro gerado. Revise o conteúdo antes de gravar.");if(continuation)continuation();
  });
 }
 void synthesize(QString transcript,QString voiceName,QString delivery,QString path,std::function<void(double)> done){
  if(googleKey->text().trimmed().isEmpty()){apiError("Configure a chave Google na engrenagem.");return;}
  QJsonObject annotation{{"type","speech_metadata"},{"style",delivery}};
  QJsonObject content{{"type","text"},{"text",transcript},{"annotations",QJsonArray{annotation}}};
  QJsonObject turn{{"type","user_input"},{"content",QJsonArray{content}}};
  QJsonObject voice{{"voice",voiceName}};
  QJsonObject config{{"speech_config",QJsonArray{voice}}};
  QJsonObject payload{{"model",validVoiceId(voiceName)?"gemini-3.8-flash-tts":ttsModel->text().trimmed()},{"input",QJsonArray{turn}},{"response_format",QJsonObject{{"type","audio"}}},{"generation_config",config}};
  request("https://generativelanguage.googleapis.com/v1beta/interactions",googleKey->text(),true,payload,[this,path,done](QByteArray bytes){
   auto root=QJsonDocument::fromJson(bytes).object();QByteArray wav;
   for(auto step:root.value("steps").toArray()){auto o=step.toObject();if(o.value("type").toString()!="model_output")continue;for(auto part:o.value("content").toArray()){auto p=part.toObject();if(p.value("type").toString()=="audio")wav=QByteArray::fromBase64(p.value("data").toString().toLatin1());}}
   if(!wav.startsWith("RIFF")||wav.size()>128*1024*1024){apiError("A API não retornou WAV PCM válido. Verifique modelo e cota.");return;}
   QSaveFile file(path);if(!file.open(QIODevice::WriteOnly)||file.write(wav)!=wav.size()||!file.commit()){apiError("Não foi possível salvar a voz.");return;}
   Clip c;if(!loadWav(path,c)){apiError("Voz salva, mas não é compatível com o editor: "+path);return;}
   done(c.duration());
  });
 }
 void generateVoice(bool autoMix,std::function<void()> continuation={}){
  QString transcript=text->toPlainText().trimmed();if(transcript.isEmpty()){apiError("Escreva ou gere um roteiro primeiro.");return;}
  QString dir=voiceStorage();if(!QDir().mkpath(dir)){apiError("Não foi possível criar a pasta de vozes.");return;}
  QString path=dir+"/voz_"+QUuid::createUuid().toString(QUuid::WithoutBraces)+".wav";QString label=ttsVoice->currentText();
  for(auto v:profiles){auto p=v.toObject();if(p.value("id").toString()==profileId)label=p.value("name").toString();}
  synthesize(transcript,ttsVoice->currentText().trimmed(),direction->text().trimmed(),path,[this,path,label,autoMix,continuation](double seconds){
   QString title=QString("Take %1 • %2").arg(takes.size()+1).arg(label);
   takes.append(QJsonObject{{"title",title},{"path",path},{"seconds",seconds},{"date",QDateTime::currentDateTime().toString("dd/MM/yyyy HH:mm")}});
   if(projectStatus->currentIndex()==0)projectStatus->setCurrentIndex(1);
   refreshTakes();saveCurrent();
   if(continuation){if(useTake(path,false))continuation();}else if(autoMix)useTake(path,true);else{msg("Locução gerada. Escolha a versão desejada antes de inserir no editor.");audition(path,title);}
  });
 }
 void apiPage(){
  QSettings cfg("Catarina","SpotStudioAI");apiDialog=new QDialog(this);apiDialog->setWindowTitle("Configurações do estúdio");apiDialog->setMinimumWidth(570);apiDialog->setModal(false);
  auto*p=apiDialog;auto*l=new QVBoxLayout(p);l->setContentsMargins(24,24,24,24);l->setSpacing(14);
  auto*heading=new QLabel("Integrações e inteligência artificial");studioStyle(heading,"font-size:19px;font-weight:600;color:#c4a8ff;");l->addWidget(heading);
  auto*f=new QFormLayout;l->addLayout(f);
  openKey=new QLineEdit(savedCredential("openai","OPENAI_API_KEY"));openKey->setEchoMode(QLineEdit::Password);
  googleKey=new QLineEdit(savedCredential("google","GEMINI_API_KEY"));googleKey->setEchoMode(QLineEdit::Password);
  QString saved=cfg.value("textModel","gpt-6.2-astra").toString();if(saved=="gpt-4.1-mini"||saved.trimmed().isEmpty())saved="gpt-6.2-astra";
  textModel=new QLineEdit(saved);ttsModel=new QLineEdit(cfg.value("ttsModel","gemini-3.8-flash-tts").toString());
  f->addRow("OpenAI API Key",openKey);f->addRow("Modelo de texto",textModel);f->addRow("Google API Key",googleKey);connect(googleKey,&QLineEdit::textChanged,this,[this]{replicatedVoices=QJsonArray();replicaProjectKey.clear();refreshReplicas();refreshVoiceCards();});f->addRow("Modelo Gemini TTS",ttsModel);
  auto*choices=new QHBoxLayout;l->addLayout(choices);
  btn(choices,"GPT-6.2 Astra • Premium",[this]{textModel->setText("gpt-6.2-astra");});
  btn(choices,"GPT-6.2 Sol • Alternativo",[this]{textModel->setText("gpt-6.2-sol");});
  auto*remember=new QCheckBox("Lembrar chaves neste usuário do Windows (DPAPI)");remember->setChecked(cfg.value("rememberCredentials",false).toBool());l->addWidget(remember);
  auto*note=new QLabel("Modelos dependem do acesso da sua conta. As chaves, se você optar por lembrar, são criptografadas pelo Windows para seu usuário e não são incluídas nos projetos. Variáveis de ambiente têm prioridade ao abrir. Chamadas de IA podem gerar cobrança.");note->setWordWrap(true);l->addWidget(note);
  auto*row=new QHBoxLayout;l->addLayout(row);btn(row,"Testar OpenAI",[this]{testApi(false);});btn(row,"Testar Google",[this]{testApi(true);});
  btn(row,"Salvar ajustes",[this,remember]{QSettings cfg("Catarina","SpotStudioAI");cfg.setValue("textModel",textModel->text());cfg.setValue("ttsModel",ttsModel->text());if(!storeCredentials(openKey->text().trimmed(),googleKey->text().trimmed(),remember->isChecked())){QMessageBox::warning(this,"Configurações","Não foi possível salvar as credenciais de forma segura. As chaves permanecem disponíveis na sessão.");return;}msg(remember->isChecked()?"Ajustes e chaves protegidas salvos.":"Ajustes salvos. Chaves locais removidas.");});
  auto*bottom=new QHBoxLayout;l->addLayout(bottom);bottom->addStretch();btn(bottom,"Fechar",[this]{apiDialog->hide();});
 }
 QPushButton*btn(QLayout*l,QString title,std::function<void()> f){auto*b=new QPushButton(title);l->addWidget(b);connect(b,&QPushButton::clicked,this,[f]{f();});return b;}
 QDoubleSpinBox*spin(QFormLayout*l,QString title,double min,double max,double val){auto*s=new QDoubleSpinBox;s->setRange(min,max);s->setValue(val);l->addRow(title,s);return s;}
 Fx settings(){return {threshold->value(),ratio->value(),body->value(),air->value(),makeup->value(),enabled->isChecked(),duck->isChecked(),master->isChecked(),hp->value(),attackMs->value(),releaseMs->value(),knee->value(),deess->value(),saturation->value(),ceiling->value(),duckDb->value(),limiter->isChecked()};}
 void msg(QString s){statusBar()->showMessage(s,10000);}
 void refresh(){invalidateMixOverview();if(timeline)timeline->clearRange();updating=true;table->setRowCount(int(clips.size()));for(int i=0;i<int(clips.size());i++){auto&c=clips[size_t(i)];QStringList vals={QStringList{"Voz","Trilha","Efeitos"}[c.track],QFileInfo(c.path).completeBaseName(),QString::number(c.start,'f',3),QString::number(c.trim,'f',3),QString::number(c.length,'f',3),QString::number(c.gain,'f',1),QString::number(c.fadeIn,'f',3),QString::number(c.fadeOut,'f',3)};for(int k=0;k<8;k++){auto*item=new QTableWidgetItem(vals[k]);if(k<2)item->setFlags(item->flags()&~Qt::ItemIsEditable);table->setItem(i,k,item);}}updating=false;timeline->selected=selectedClip();timeline->update();}
 void importAudio(int track){bool recorded=false;for(auto&path:QFileDialog::getOpenFileNames(this,"Importar áudio",{},"Áudio (*.wav *.mp3 *.flac *.ogg *.m4a *.aac);;Todos os arquivos (*)")){Clip c;QString error;if(!loadImportedAudio(path,c,error)){QMessageBox::warning(this,"Importação",error);continue;}c.track=track;c.gain=track==0?0:track==1?-14:-8;if(track==0)for(auto&a:clips)if(a.track==0)c.start=std::max(c.start,a.start+a.duration());if(c.start+c.duration()>LIMIT){msg("Limite de 180 segundos.");continue;}if(!recorded){rememberEdit();recorded=true;}clips.push_back(std::move(c));}refresh();}
 void quickResult(){
  if(projectEnd(clips)<=0){msg("Insira voz ou trilha antes de visualizar o resultado.");return;}
  QDialog d(this);d.setWindowTitle("Resultado do comercial");d.resize(670,300);auto*l=new QVBoxLayout(&d);l->setContentsMargins(20,18,20,18);l->setSpacing(12);
  l->addWidget(heading("Resultado • "+name->text(),22));l->addWidget(muted(QString("Duração estimada: %1 s • estéreo • 48 kHz • processamento atual").arg(projectEnd(clips),0,'f',2)));
  auto*transport=new QHBoxLayout;l->addLayout(transport);smallButton(transport,"▶ Ouvir spot",[this]{play();});smallButton(transport,"■ Parar",[this]{stopKeepCursor();});auto*seekBar=new QSlider(Qt::Horizontal);seekBar->setRange(0,0);transport->addWidget(seekBar,1);auto*time=muted("00:00");transport->addWidget(time);
  connect(&player,&QMediaPlayer::durationChanged,&d,[seekBar](qint64 ms){seekBar->setRange(0,int(std::min<qint64>(ms,2147483647)));});
  connect(&player,&QMediaPlayer::positionChanged,&d,[seekBar,time](qint64 ms){if(!seekBar->isSliderDown())seekBar->setValue(int(ms));time->setText(QString("%1:%2").arg(ms/60000,2,10,QChar('0')).arg((ms/1000)%60,2,10,QChar('0')));});
  connect(seekBar,&QSlider::sliderMoved,&d,[this](int ms){player.setPosition(ms);});
  l->addWidget(muted("Ouça a mixagem atual. Exporte diretamente ou abra o editor multipista para realizar ajustes precisos."));
  l->addStretch();auto*row=new QHBoxLayout;l->addLayout(row);smallButton(row,"‹ Ajustar mixagem",[&]{d.done(3);});row->addStretch();smallButton(row,"Abrir editor",[&]{d.done(2);});smallButton(row,"Exportar comercial",[&]{d.done(1);});
  int action=d.exec();stopKeepCursor();if(action==1)exportMaster(false);else if(action==2)tabs->setCurrentIndex(3);else if(action==3)tabs->setCurrentIndex(2);
 }
 void play(bool voiceOnly=false,bool dry=false,bool fromCursor=false){
  double requested=fromCursor?timeline->pos:0.;stopAudition();stopKeepCursor();player.setSource(QUrl());pendingSeek=qint64(requested*1000);timeline->pos=requested;updateCursor(requested);Fx fx=settings();if(dry){fx.active=false;fx.duck=false;fx.master=false;fx.limiter=false;}else if(voiceOnly){fx.master=false;}
  RenderStats st;auto audio=mix(clips,fx,voiceOnly,&st);if(audio.empty()){pendingSeek=-1;msg("Importe áudio primeiro.");return;}
  QString path=temp.filePath("preview.wav");if(!writeWav(path,audio)){pendingSeek=-1;msg("Erro na pré-escuta.");return;}if(requested>=double(audio.size()/2)/RATE){pendingSeek=0;timeline->pos=0;updateCursor(0);}if(!voiceOnly&&!dry&&mixOverview){mixOverview->setAudio(audio);mixOverview->setCursorTime(timeline->pos);}player.setSource(QUrl::fromLocalFile(path));player.play();reportRender(st,dry?"Voz sem efeitos":voiceOnly?"Voz processada":"Mixagem");
 }
 void exportAudio(bool voice){RenderStats st;auto audio=mix(clips,settings(),voice,&st);if(audio.empty()){msg("Não há áudio.");return;}if(st.clipped&&QMessageBox::question(this,"Pico excedido","A mixagem excede 0 dBFS e poderá distorcer na exportação. Continuar?")!=QMessageBox::Yes)return;QString path=QFileDialog::getSaveFileName(this,"Exportar áudio",name->text()+".wav","WAV (*.wav)");if(path.isEmpty())return;if(!path.endsWith(".wav",Qt::CaseInsensitive))path+=".wav";bool ok=writeWav(path,audio);msg(ok?"Exportado.":"Erro ao exportar.");if(ok)reportRender(st,"WAV exportado");if(ok&&!voice){projectStatus->setCurrentText("Exportados");saveCurrent();}}
 bool saveCurrent(){
  if(!projectActive)return true;
  if(projectPath.isEmpty()){msg("Projeto sem caminho.");return false;}
  QJsonArray items;for(auto&c:clips)items.append(QJsonObject{{"path",c.path},{"track",c.track},{"start",c.start},{"trim",c.trim},{"length",c.length},{"gain",c.gain},{"fadeIn",c.fadeIn},{"fadeOut",c.fadeOut}});
  auto fx=settings();QJsonObject obj{{"name",name->text()},{"text",text->toPlainText()},{"brief",brief->text()},{"style",style->currentText()},{"targetSeconds",targetSeconds->value()},{"ttsVoice",ttsVoice->currentText()},{"profileId",profileId},{"takes",takes},{"direction",direction->text()},{"status",projectStatus->currentText()},{"clips",items},{"threshold",fx.threshold},{"ratio",fx.ratio},{"body",fx.body},{"air",fx.air},{"makeup",fx.makeup},{"enabled",fx.active},{"duck",fx.duck},{"master",fx.master},{"presetIndex",preset->currentIndex()},{"hp",fx.hp},{"attackMs",fx.attackMs},{"releaseMs",fx.releaseMs},{"knee",fx.knee},{"deess",fx.deess},{"saturation",fx.saturation},{"ceiling",fx.ceiling},{"duckDb",fx.duckDb},{"limiter",fx.limiter}};
  QSaveFile file(projectPath);auto data=QJsonDocument(obj).toJson();
  if(!file.open(QIODevice::WriteOnly)||file.write(data)!=data.size()||!file.commit()){QMessageBox::warning(this,"Projeto","Não foi possível salvar:\n"+projectPath);return false;}
  rememberProject(projectPath);msg("Projeto salvo.");return true;
 }
 void save(){saveCurrent();}
 void open(){QString path=QFileDialog::getOpenFileName(this,"Abrir projeto",projectsDir(),"Projeto (*.json)");if(path.isEmpty())return;if(projectActive&&!saveCurrent())return;if(loadProject(path))showWorkspace();}
 void closeEvent(QCloseEvent* event) override {if(busy){event->ignore();return;}if(projectActive&&!saveCurrent()){event->ignore();return;}event->accept();}
 bool loadProject(QString path){if(path.isEmpty())return false;QFile f(path);if(!f.open(QIODevice::ReadOnly))return false;auto doc=QJsonDocument::fromJson(f.readAll());if(!doc.isObject()){msg("Projeto inválido.");return false;}auto o=doc.object();std::vector<Clip> list;for(auto item:o["clips"].toArray()){auto x=item.toObject();Clip c;if(!loadWav(x["path"].toString(),c)){msg("Áudio ausente ou inválido: "+x["path"].toString());return false;}c.track=x["track"].toInt();c.start=x["start"].toDouble();c.trim=x["trim"].toDouble();c.length=x["length"].toDouble();c.gain=x["gain"].toDouble();c.fadeIn=std::max(0.,x.value("fadeIn").toDouble());c.fadeOut=std::max(0.,x.value("fadeOut").toDouble());if(!readAutomation(c,x.value("automation"))){msg("Automação de volume inválida.");return false;}if(c.track<0||c.track>2||c.start<0||c.trim<0||c.length<=0||c.duration()<=0||c.start+c.duration()>LIMIT||c.gain< -60||c.gain>24){msg("Projeto inválido.");return false;}list.push_back(std::move(c));}stopAudition();player.stop();clips=std::move(list);clearUndo();takes=o.value("takes").toArray();refreshTakes();name->setText(o["name"].toString());text->setPlainText(o["text"].toString());{QSignalBlocker b(preset);preset->setCurrentIndex(std::clamp(o.value("presetIndex").toInt(0),0,preset->count()-1));}threshold->setValue(o["threshold"].toDouble(-20));ratio->setValue(o["ratio"].toDouble(3));body->setValue(o["body"].toDouble(3));air->setValue(o["air"].toDouble(2));makeup->setValue(o["makeup"].toDouble(3));enabled->setChecked(o["enabled"].toBool(true));duck->setChecked(o["duck"].toBool(true));master->setChecked(o["master"].toBool(true));hp->setValue(o.value("hp").toDouble(75));attackMs->setValue(o.value("attackMs").toDouble(8));releaseMs->setValue(o.value("releaseMs").toDouble(120));knee->setValue(o.value("knee").toDouble(6));deess->setValue(o.value("deess").toDouble(3));saturation->setValue(o.value("saturation").toDouble(8));ceiling->setValue(o.value("ceiling").toDouble(-1));duckDb->setValue(o.value("duckDb").toDouble(-10));limiter->setChecked(o.value("limiter").toBool(true));updateProcessorGraph();brief->setText(o.value("brief").toString());style->setCurrentText(o.value("style").toString("Promocional"));targetSeconds->setValue(o.value("targetSeconds").toInt(30));ttsVoice->setCurrentText(o.value("ttsVoice").toString("Kore"));profileId=o.value("profileId").toString();refreshVoiceCards();direction->setText(o.value("direction").toString("Locução comercial brasileira, empolgante, clara, com presença e energia natural."));projectStatus->setCurrentText(o.value("status").toString("Ideias"));if(projectStatus->findText(o.value("status").toString("Ideias"))<0)projectStatus->setCurrentIndex(0);projectPath=QFileInfo(path).absoluteFilePath();rememberProject(projectPath);timeline->pos=0;refresh();tabs->setCurrentIndex(0);msg("Projeto aberto.");return true;}
public:
 static bool selfTestProducer(){
  Clip speech;speech.track=0;speech.rate=10000;speech.channels=1;speech.length=3;speech.pcm.resize(30000);for(int i=0;i<30000;i++)speech.pcm[i]=(i<10000||i>=20000)?.2f:0.f;double removed=0;int cuts=0;auto pieces=compactVoice(speech,.5,.24,-48,removed,cuts);if(cuts!=1||pieces.size()!=2||std::abs(removed-.76)>.02||std::abs(projectEnd(pieces)-2.24)>.02)return false;
  Clip noisy=speech;for(int i=10000;i<20000;i++)noisy.pcm[i]=.009f;for(int i=14000;i<14200;i++)noisy.pcm[i]=.022f;
  PauseReport info;auto noisyParts=compactVoice(noisy,.30,.15,-38,removed,cuts,false,&info);if(cuts!=1||noisyParts.size()!=2||std::abs(removed-.85)>.03)return false;
  auto adaptiveParts=compactVoice(noisy,.30,.15,-38,removed,cuts,true,&info);if(cuts!=1||adaptiveParts.size()!=2||info.threshold>=-20)return false;
  Clip music;music.track=1;music.rate=10000;music.channels=1;music.length=10;music.pcm.resize(100000);std::vector<Clip> arranged{speech,music};QString naturalError;if(!naturalBed(arranged,.8,naturalError)||std::abs(projectEnd(arranged)-3.8)>.001||std::abs(arranged.back().trim+arranged.back().duration()-10)>.001||arranged.back().fadeOut!=0)return false;
  Clip c;c.track=0;c.rate=10000;c.channels=1;c.length=2;c.pcm.resize(20000);for(int i=5000;i<15000;i++)c.pcm[i]=.2f;
  if(!trimVoiceEdges(c)||c.trim<.37||c.trim>.39||c.duration()<1.23||c.duration()>1.25)return false;
  Clip b;b.track=1;b.rate=10000;b.channels=1;b.length=.5;b.pcm.resize(5000);
  std::vector<Clip> next{c,b};QString error;if(!fitBed(next,.5,error)||std::abs(projectEnd(next)-projectEnd(next,true)-.5)>.001)return false;
  Fx fx;QStringList changes;QJsonArray good{QJsonObject{{"op","body"},{"target","all"},{"value",5}}};
  if(!prepareAIPlan(good,next,fx,changes,error)||fx.body!=5)return false;
  QJsonArray bad{QJsonObject{{"op","ratio"},{"target","all"},{"value",0}}};
  return !prepareAIPlan(bad,next,fx,changes,error);
 }
 Studio(){setWindowTitle("Catarina Spot Studio AI | Nativo 0.16");resize(1200,780);player.setAudioOutput(&out);out.setVolume(.8);
 auto*root=new QWidget;setCentralWidget(root);auto*shell=new QVBoxLayout(root);shell->setContentsMargins(10,6,10,5);shell->setSpacing(5);
 auto*h=new QHBoxLayout;shell->addLayout(h);auto*brand=new QLabel("◉  CATARINA  /  SPOT STUDIO");studioStyle(brand,"font-size:20px;font-weight:bold;color:#c8adff;");h->addWidget(brand);h->addStretch();auto*version=muted("ESTÚDIO DE PRODUÇÃO  •  R16");h->addWidget(version);
 smallButton(h,"Voice Replication",[this]{showReplication();});smallButton(h,studioLight?"Tema escuro":"Tema claro",[this]{QSettings cfg("Catarina","SpotStudioAI");cfg.setValue("appearance/light",!studioLight);cfg.sync();QMessageBox::information(this,"Aparência","Tema salvo. Feche e reabra o programa para aplicar. Seus projetos serão preservados.");});auto*gear=smallButton(h,"⚙",[this]{apiDialog->show();apiDialog->raise();apiDialog->activateWindow();});gear->setToolTip("Configurações do estúdio");gear->setAccessibleName("Configurações do estúdio");gear->setFixedSize(36,32);studioStyle(gear,"QPushButton{background:#252733;color:#aaa9b6;font-size:18px;padding:0;} QPushButton:hover{background:#353745;color:#fff;}");
 pages=new QStackedWidget;shell->addWidget(pages,1);makeHome();workPage=new QWidget;auto*l=new QVBoxLayout(workPage);l->setContentsMargins(8,4,8,4);l->setSpacing(5);pages->addWidget(workPage);
 auto*projectBar=new QHBoxLayout;l->addLayout(projectBar);smallButton(projectBar,"‹ Projetos",[this]{goHome();});name=new QLineEdit("Novo comercial");name->setMaximumWidth(440);projectBar->addWidget(name,1);projectStatus=new QComboBox;projectStatus->addItems(phases);projectBar->addWidget(projectStatus);projectBar->addStretch();smallButton(projectBar,"Salvar",[this]{save();});
 auto*steps=new QHBoxLayout;steps->addStretch();QStringList stepNames={"01  Roteiro","02  Voz","03  Trilha","04  Resultado"};
 for(int i=0;i<4;i++){if(i){auto*line=new QLabel("────");studioStyle(line,"color:#65519a;");steps->addWidget(line);}stepButtons[i]=smallButton(steps,stepNames[i],[this,i]{tabs->setCurrentIndex(i);});}steps->addStretch();l->addLayout(steps);
 tabs=new QTabWidget;tabs->setDocumentMode(true);tabs->tabBar()->hide();l->addWidget(tabs,1);
 connect(tabs,&QTabWidget::currentChanged,this,[this](int i){updateSteps(i);if(auditionLabel)stopAudition();});
 auto*r=new QWidget;auto*rl=new QVBoxLayout(r);rl->setContentsMargins(8,5,8,5);rl->setSpacing(7);rl->addWidget(heading("Roteiro do comercial"));rl->addWidget(muted("Defina o briefing e prepare o texto que será gravado."));
 auto*scriptRow=new QHBoxLayout;rl->addLayout(scriptRow,1);scriptRow->setSpacing(8);
 QVBoxLayout* side;auto*sidebar=panel(side);sidebar->setMinimumWidth(235);sidebar->setMaximumWidth(290);scriptRow->addWidget(sidebar);
 side->addWidget(heading("Briefing",16));side->addWidget(muted("Cliente, ofertas, datas e informações da campanha"));brief=new QLineEdit;brief->setPlaceholderText("Dados do comercial");side->addWidget(brief);side->addWidget(muted("Estilo de locução"));
 style=new QComboBox;style->addItems({"Promocional","Institucional","Emocional","Varejo","Natal","Black Friday","Carro de som"});side->addWidget(style);side->addWidget(muted("Duração aproximada"));targetSeconds=new QSpinBox;targetSeconds->setRange(10,120);targetSeconds->setValue(30);targetSeconds->setSuffix(" s");side->addWidget(targetSeconds);btn(side,"✦  Criar roteiro com IA",[this]{createScript(false);});btn(side,"Melhorar texto existente",[this]{createScript(true);});side->addStretch();side->addWidget(muted("A criação com IA é opcional. Você também pode escrever ou colar um texto manualmente."));
 QVBoxLayout* edit;auto*editor=panel(edit);scriptRow->addWidget(editor,1);auto*editHeader=new QHBoxLayout;edit->addLayout(editHeader);editHeader->addWidget(heading("Texto da locução",16));editHeader->addStretch();wordCount=muted("0 palavras");editHeader->addWidget(wordCount);
 text=new QPlainTextEdit;text->setPlaceholderText("Escreva aqui o texto que o locutor deverá ler…");studioStyle(text,"QPlainTextEdit{font-size:16px;padding:14px;background:#191b23;line-height:1.4;}");edit->addWidget(text,1);
 connect(text,&QPlainTextEdit::textChanged,this,[this]{int words=text->toPlainText().simplified().split(' ',Qt::SkipEmptyParts).size();wordCount->setText(QString("%1 palavras  •  ~%2 s").arg(words).arg(int(std::ceil(words/2.3))));});
 edit->addWidget(muted("Tempo estimado a partir de 138 palavras por minuto. A duração real depende da interpretação."));
 auto*next=new QHBoxLayout;rl->addLayout(next);smallButton(next,"✦ AI Auto Producer",[this]{autoProducer();});next->addStretch();smallButton(next,"Próxima etapa: Voz  ›",[this]{tabs->setCurrentIndex(1);});tabs->addTab(r,"Roteiro");
 auto*v=new QWidget;auto*vl=new QVBoxLayout(v);vl->setContentsMargins(8,5,8,5);vl->setSpacing(6);vl->addWidget(heading("Voz"));vl->addWidget(muted("Escolha o locutor, ouça uma demonstração e gere a locução."));
 auto*voiceColumns=new QHBoxLayout;vl->addLayout(voiceColumns,1);voiceColumns->setSpacing(8);auto*voiceBody=new QWidget;auto*vb=new QVBoxLayout(voiceBody);vb->setContentsMargins(0,0,0,0);vb->setSpacing(6);voiceColumns->addWidget(voiceBody,2);auto*voiceRight=new QWidget;auto*vr=new QVBoxLayout(voiceRight);vr->setContentsMargins(0,0,0,0);vr->setSpacing(6);voiceColumns->addWidget(voiceRight,2);
 QVBoxLayout* cat;vb->addWidget(panel(cat),1);auto*filters=new QHBoxLayout;cat->addLayout(filters);voiceSearch=new QLineEdit;voiceSearch->setPlaceholderText("Buscar voz ou locutor…");filters->addWidget(voiceSearch,2);voiceFilter=new QComboBox;voiceFilter->addItems({"Todas","Favoritos","Meus perfis","Replicadas"});filters->addWidget(voiceFilter);filters->addStretch();smallButton(filters,"+ Perfil",[this]{createVoiceProfile();});smallButton(filters,"Replicar",[this]{showReplication();});
 selectedVoice=muted("");cat->addWidget(selectedVoice);
 auto*catalog=new QWidget;voiceCards=new QGridLayout(catalog);voiceCards->setContentsMargins(0,3,0,3);voiceCards->setSpacing(6);auto*catalogScroll=new QScrollArea;catalogScroll->setMinimumHeight(0);catalogScroll->setSizePolicy(QSizePolicy::Expanding,QSizePolicy::Expanding);catalogScroll->setWidgetResizable(true);catalogScroll->setFrameShape(QFrame::NoFrame);catalogScroll->setWidget(catalog);cat->addWidget(catalogScroll,1);
 QVBoxLayout* interp;vr->addWidget(panel(interp));interp->addWidget(heading("Interpretação e acabamento",16));auto*form=new QFormLayout;interp->addLayout(form);
 ttsVoice=new QComboBox;ttsVoice->setEditable(true);ttsVoice->addItems(studioVoices);form->addRow("Voz Gemini / ID",ttsVoice);
 preset=new QComboBox;preset->addItems({"Comercial Premium","Locutor FM","Super Promocional","Voz Natural","Carro de Som","Institucional"});form->addRow("Processamento",preset);
 direction=new QLineEdit("Locução comercial brasileira, empolgante, clara, com presença e energia natural.");form->addRow("Direção de locução",direction);interp->addWidget(muted("A direção é enviada separadamente do texto a ser falado."));
 auto*voiceActions=new QHBoxLayout;interp->addLayout(voiceActions);smallButton(voiceActions,"Gerar locução",[this]{generateVoice(false);});smallButton(voiceActions,"Gerar + Auto Mix",[this]{generateVoice(true);});smallButton(voiceActions,"Importar voz OFF",[this]{importAudio(0);});voiceActions->addStretch();
 QVBoxLayout* playback;vr->addWidget(panel(playback));playback->addWidget(heading("Pré-escuta",15));auto*transport=new QHBoxLayout;playback->addLayout(transport);auditionLabel=muted("Pré-escuta • nenhuma faixa");transport->addWidget(auditionLabel,1);smallButton(transport,"▶ / II",[this]{if(auditionPlayer.playbackState()==QMediaPlayer::PlayingState)auditionPlayer.pause();else if(!auditionPlayer.source().isEmpty())auditionPlayer.play();});smallButton(transport,"■",[this]{stopAudition();});auditionSeek=new QSlider(Qt::Horizontal);auditionSeek->setRange(0,0);playback->addWidget(auditionSeek);
 QVBoxLayout* takePanel;vr->addWidget(panel(takePanel),1);takePanel->addWidget(heading("Locuções geradas",16));takeCount=muted("");takePanel->addWidget(takeCount);auto*takeScroll=new QScrollArea;takeScroll->setWidgetResizable(true);takeScroll->setFrameShape(QFrame::NoFrame);auto*takeBody=new QWidget;takeRows=new QVBoxLayout(takeBody);takeRows->setAlignment(Qt::AlignTop);takeScroll->setWidget(takeBody);takePanel->addWidget(takeScroll,1);
 auto*voiceNext=new QHBoxLayout;vl->addLayout(voiceNext);smallButton(voiceNext,"‹ Roteiro",[this]{tabs->setCurrentIndex(0);});voiceNext->addStretch();smallButton(voiceNext,"Próxima etapa: Trilha ›",[this]{tabs->setCurrentIndex(2);});tabs->addTab(v,"02  Voz");
 auditionPlayer.setAudioOutput(&auditionOutput);auditionOutput.setVolume(.8);
 connect(&auditionPlayer,&QMediaPlayer::durationChanged,this,[this](qint64 ms){auditionSeek->setRange(0,int(std::min<qint64>(ms,2147483647)));});
 connect(&auditionPlayer,&QMediaPlayer::positionChanged,this,[this](qint64 ms){if(!auditionSeek->isSliderDown())auditionSeek->setValue(int(ms));});
 connect(auditionSeek,&QSlider::sliderMoved,this,[this](int ms){auditionPlayer.setPosition(ms);});
 connect(&auditionPlayer,&QMediaPlayer::errorOccurred,this,[this](QMediaPlayer::Error, const QString&err){msg("Falha na pré-escuta: "+err);});
 connect(voiceSearch,&QLineEdit::textChanged,this,[this]{refreshVoiceCards();});connect(voiceFilter,&QComboBox::currentIndexChanged,this,[this](int){refreshVoiceCards();});connect(ttsVoice,&QComboBox::currentTextChanged,this,[this](const QString&){profileId.clear();refreshVoiceCards();});
 readVoicePreferences();refreshVoiceCards();refreshTakes();
 auto*t=new QWidget;auto*tl=new QVBoxLayout(t);tl->setContentsMargins(8,5,8,5);tl->setSpacing(6);tl->addWidget(heading("Trilha e efeitos"));tl->addWidget(muted("Escolha a ambientação sonora, faça a pré-escuta e ajuste a mixagem."));
 QVBoxLayout* library;tl->addWidget(panel(library),3);auto*libTitle=new QHBoxLayout;library->addLayout(libTitle);libTitle->addWidget(heading("Biblioteca de áudio",16));libTitle->addStretch();libraryInfo=muted("");libTitle->addWidget(libraryInfo);
 auto*filtersLib=new QHBoxLayout;library->addLayout(filtersLib);librarySearch=new QLineEdit;librarySearch->setPlaceholderText("Buscar na biblioteca…");filtersLib->addWidget(librarySearch,2);libraryFilter=new QComboBox;libraryFilter->addItems({"Todos","Trilhas","Efeitos","Favoritos"});filtersLib->addWidget(libraryFilter);libraryCategory=new QComboBox;libraryCategory->addItems({"Trilha","Efeito"});filtersLib->addWidget(libraryCategory);smallButton(filtersLib,"+ Arquivos",[this]{addLibraryFiles(false);});smallButton(filtersLib,"+ Pasta",[this]{addLibraryFiles(true);});
 libraryTable=new QTableWidget(0,4);libraryTable->setHorizontalHeaderLabels({"Nome do áudio","Categoria","★","Arquivo"});libraryTable->horizontalHeader()->setSectionResizeMode(0,QHeaderView::Stretch);for(int i=1;i<4;i++)libraryTable->horizontalHeader()->setSectionResizeMode(i,QHeaderView::ResizeToContents);libraryTable->verticalHeader()->hide();libraryTable->setEditTriggers(QAbstractItemView::NoEditTriggers);libraryTable->setSelectionMode(QAbstractItemView::SingleSelection);libraryTable->setSelectionBehavior(QAbstractItemView::SelectRows);libraryTable->setMinimumHeight(150);library->addWidget(libraryTable,1);
 auto*libActions=new QHBoxLayout;library->addLayout(libActions);smallButton(libActions,"▶ Ouvir",[this]{previewLibrary();});smallButton(libActions,"★ Favorito",[this]{toggleLibraryFavorite();});smallButton(libActions,"Categoria",[this]{changeLibraryCategory();});smallButton(libActions,"Remover",[this]{removeLibraryEntry();});libActions->addStretch();smallButton(libActions,"Usar no comercial",[this]{useLibrary();});
 connect(libraryTable,&QTableWidget::cellDoubleClicked,this,[this](int,int){previewLibrary();});connect(librarySearch,&QLineEdit::textChanged,this,[this]{refreshLibrary();});connect(libraryFilter,&QComboBox::currentIndexChanged,this,[this](int){refreshLibrary();});loadLibrary();refreshLibrary();
 auto*transportLib=new QHBoxLayout;library->addLayout(transportLib);libraryNow=muted("Nenhum áudio em pré-escuta");transportLib->addWidget(libraryNow,1);smallButton(transportLib,"▶ / II",[this]{if(auditionPlayer.playbackState()==QMediaPlayer::PlayingState)auditionPlayer.pause();else if(!auditionPlayer.source().isEmpty())auditionPlayer.play();});smallButton(transportLib,"■",[this]{stopAudition();});librarySeek=new QSlider(Qt::Horizontal);librarySeek->setRange(0,0);transportLib->addWidget(librarySeek,2);
 connect(&auditionPlayer,&QMediaPlayer::durationChanged,this,[this](qint64 ms){librarySeek->setRange(0,int(std::min<qint64>(ms,2147483647)));});connect(&auditionPlayer,&QMediaPlayer::positionChanged,this,[this](qint64 ms){if(!librarySeek->isSliderDown())librarySeek->setValue(int(ms));});connect(librarySeek,&QSlider::sliderMoved,this,[this](int ms){auditionPlayer.setPosition(ms);});
 QVBoxLayout* mixBox;tl->addWidget(panel(mixBox));mixBox->addWidget(heading("Mixagem automática",16));
 auto*mixGrid=new QGridLayout;mixBox->addLayout(mixGrid);auto gainControl=[this,mixGrid](QString title,int track,int row,int col,int initial){auto*label=muted(title);mixGrid->addWidget(label,row,col);auto*slide=new QSlider(Qt::Horizontal);slide->setRange(-40,12);slide->setValue(initial);mixGrid->addWidget(slide,row,col+1);auto*db=muted(QString::number(initial)+" dB");mixGrid->addWidget(db,row,col+2);connect(slide,&QSlider::valueChanged,this,[db](int v){db->setText(QString::number(v)+" dB");});auto*apply=new QPushButton("Aplicar");mixGrid->addWidget(apply,row,col+3);connect(apply,&QPushButton::clicked,this,[this,slide,track]{adjustTrackGain(track,slide->value());});};
 gainControl("Voz",0,0,0,0);gainControl("Trilha",1,0,4,-14);gainControl("Efeitos",2,1,0,-8);
 auto*mixActions=new QHBoxLayout;mixBox->addLayout(mixActions);smallButton(mixActions,"Importar direto",[this]{importAudio(1);});smallButton(mixActions,"Importar efeito",[this]{importAudio(2);});mixActions->addStretch();smallButton(mixActions,"▶ Prévia do spot",[this]{play();});smallButton(mixActions,"Parar",[this]{player.stop();stopAudition();});smallButton(mixActions,"✦ Auto Producer",[this]{autoProducer();});
 auto*trailNext=new QHBoxLayout;tl->addLayout(trailNext);smallButton(trailNext,"‹ Voz",[this]{tabs->setCurrentIndex(1);});trailNext->addStretch();smallButton(trailNext,"Abrir editor",[this]{tabs->setCurrentIndex(3);});smallButton(trailNext,"Resultado rápido ›",[this]{quickResult();});tabs->addTab(t,"Trilha");
 auto*m=new QWidget;editorPage=m;auto*ml=new QVBoxLayout(m);ml->setContentsMargins(4,2,4,2);ml->setSpacing(4);
 auto*tools=new QHBoxLayout;ml->addLayout(tools);smallButton(tools,"+ Voz",[this]{importAudio(0);});smallButton(tools,"+ Trilha",[this]{importAudio(1);});smallButton(tools,"+ Efeito",[this]{importAudio(2);});undoButton=smallButton(tools,"↶ Desfazer",[this]{restoreEdit(false);});redoButton=smallButton(tools,"↷ Refazer",[this]{restoreEdit(true);});smallButton(tools,"✂ Dividir (T)",[this]{splitClip();});smallButton(tools,"Duplicar",[this]{duplicateClip();});smallButton(tools,"Excluir",[this]{deleteClip();});tools->addStretch();smallButton(tools,"✦ Assistente IA",[this]{assistantEdit();});updateUndo();
 auto*viewTools=new QHBoxLayout;ml->addLayout(viewTools);editTime=heading("00:00.000",17);viewTools->addWidget(editTime);selectionInfo=muted("Sem seleção de trecho");viewTools->addWidget(selectionInfo);viewTools->addStretch();auto*rangeBox=new QCheckBox("Selecionar trecho");viewTools->addWidget(rangeBox);connect(rangeBox,&QCheckBox::toggled,this,[this](bool v){timeline->regionMode=v;timeline->clearRange();});auto*snapBox=new QCheckBox("Encaixe 0,05 s");snapBox->setChecked(true);viewTools->addWidget(snapBox);viewTools->addWidget(muted("Zoom"));zoomSlider=new QSlider(Qt::Horizontal);zoomSlider->setRange(1,17);zoomSlider->setValue(1);zoomSlider->setMaximumWidth(160);viewTools->addWidget(zoomSlider);
 timeline=new Timeline;timeline->clips=&clips;timeline->rangeChanged=[this]{showSelectionInfo();};timeline->zoomBy=[this](int d){changeZoom(d);};timeline->panBy=[this](int d){if(timelineScroll)timelineScroll->horizontalScrollBar()->setValue(timelineScroll->horizontalScrollBar()->value()+d);};timelineScroll=new QScrollArea;timelineScroll->setWidgetResizable(true);timelineScroll->setWidget(timeline);timelineScroll->setMinimumHeight(250);timelineScroll->setHorizontalScrollBarPolicy(Qt::ScrollBarAsNeeded);ml->addWidget(timelineScroll,5);
 auto*waveOptions=new QHBoxLayout;ml->addLayout(waveOptions);auto*waveMode=new QCheckBox("Onda com ganho e fades");waveMode->setChecked(true);waveOptions->addWidget(waveMode);auto*autoMode=new QCheckBox("Automação de volume");waveOptions->addWidget(autoMode);connect(autoMode,&QCheckBox::toggled,this,[this](bool v){timeline->automationMode=v;timeline->update();});waveOptions->addStretch();smallButton(waveOptions,"Reduzir pausas",[this]{compactSelectedVoice();});smallButton(waveOptions,"Final musical",[this]{finishMusic();});smallButton(waveOptions,"Comparar voz A/B",[this]{compareVoiceWave();});smallButton(waveOptions,"Atualizar onda final",[this]{renderOverview();});connect(waveMode,&QCheckBox::toggled,this,[this](bool v){timeline->adjustedWave=v;timeline->update();});
 mixOverview=new MixOverview;mixOverview->setMinimumHeight(36);mixOverview->setMaximumHeight(48);ml->addWidget(mixOverview);mixOverview->seek=[this](double t){timeline->pos=t;updateCursor(t);timeline->update();if(player.playbackState()==QMediaPlayer::PlayingState)player.setPosition(qint64(t*1000));};
 mixOverview->setToolTip("Onda final renderizada; vermelho nos clipes indica excesso de amplitude antes dos efeitos.");

 table=new QTableWidget(0,8);table->setHorizontalHeaderLabels({"Pista","Arquivo","Início (s)","Recorte (s)","Duração (s)","Ganho (dB)","Fade in (s)","Fade out (s)"});table->horizontalHeader()->setSectionResizeMode(QHeaderView::Stretch);table->setSelectionBehavior(QAbstractItemView::SelectRows);table->setSelectionMode(QAbstractItemView::SingleSelection);table->setMinimumHeight(90);table->setMaximumHeight(135);ml->addWidget(table,1);auto*showDetails=new QCheckBox("Ajustes numéricos dos clipes");showDetails->setChecked(false);table->hide();waveOptions->insertWidget(2,showDetails);connect(showDetails,&QCheckBox::toggled,table,&QWidget::setVisible);
 timeline->selectClip=[this](int i){selectEditorClip(i);};timeline->contextClip=[this](int i,double at,QPoint global){clipMenu(i,at,global);};timeline->beginEdit=[this]{rememberEdit();};timeline->endEdit=[this]{refresh();};timeline->seek=[this](double pos){updateCursor(pos);if(player.playbackState()==QMediaPlayer::PlayingState)player.setPosition(qint64(pos*1000));};
 connect(table,&QTableWidget::currentCellChanged,this,[this](int i,int,int,int){if(!updating){if(timeline->rangeClip!=i)timeline->clearRange();timeline->selected=i;timeline->update();}});
 connect(snapBox,&QCheckBox::toggled,this,[this](bool x){timeline->snap=x;});connect(zoomSlider,&QSlider::valueChanged,this,[this](int){updateZoom();});
 connect(table,&QTableWidget::cellChanged,this,[this](int i,int k){
  if(updating||i<0||i>=int(clips.size())||k<2)return;bool ok=false;double x=table->item(i,k)->text().toDouble(&ok);const auto&c=clips[size_t(i)];Clip next=c;
  if(ok&&std::isfinite(x)){if(k==2)next.start=x;if(k==3)next.trim=x;if(k==4)next.length=x;if(k==5)next.gain=x;if(k==6)next.fadeIn=x;if(k==7)next.fadeOut=x;
   if(next.start>=0&&next.trim>=0&&next.trim<double(next.pcm.size()/next.channels)/next.rate&&next.length>0&&next.start+next.duration()<=LIMIT&&next.gain>=-60&&next.gain<=24&&next.fadeIn>=0&&next.fadeOut>=0&&next.fadeIn<=LIMIT&&next.fadeOut<=LIMIT){rememberEdit();clips[size_t(i)]=std::move(next);}else msg("Valor inválido.");
  }refresh();
 });
 auto*undoKey=new QShortcut(QKeySequence::Undo,timeline);undoKey->setContext(Qt::WidgetShortcut);connect(undoKey,&QShortcut::activated,this,[this]{restoreEdit(false);});auto*redoKey=new QShortcut(QKeySequence::Redo,timeline);redoKey->setContext(Qt::WidgetShortcut);connect(redoKey,&QShortcut::activated,this,[this]{restoreEdit(true);});
 makeProcessor();
 auto*editMenuButton=new QPushButton("Ferramentas ▾");auto*editMenu=new QMenu(editMenuButton);editMenuButton->setMenu(editMenu);tools->addWidget(editMenuButton);
 editMenu->addAction("Voice Processor Pro",[this]{processorDialog->show();processorDialog->raise();processorDialog->activateWindow();});
 editMenu->addAction("Ajustes numéricos",[showDetails]{showDetails->toggle();});
 editMenu->addAction("Atalhos do editor",[this]{QMessageBox::information(this,"Atalhos","Espaço: play/stop\nT: dividir\nRoda ou ↑/↓: zoom\n←/→: cursor\nShift+arrastar: selecionar\nDelete: excluir\nCtrl+Z/Y: desfazer/refazer");});
 smallButton(tools,"Processador",[this]{processorDialog->show();processorDialog->raise();processorDialog->activateWindow();});
 updateProcessorGraph();
 auto*bar=new QHBoxLayout;ml->addLayout(bar);btn(bar,"▶ Do início",[this]{play();});btn(bar,"▶ / ■ Espaço",[this]{toggleEditorPlayback();});btn(bar,"Parar",[this]{stopKeepCursor();});btn(bar,"Auto Mix & Master",[this]{autoProducer();});btn(bar,"Exportar voz",[this]{exportMaster(true);});smallButton(bar,"Resultado rápido",[this]{quickResult();});btn(bar,"Master & Export",[this]{exportMaster(false);});tabs->addTab(m,"04  Resultado / Editor");apiPage();qApp->installEventFilter(this);
 auto*autosave=new QTimer(this);autosave->setInterval(30000);connect(autosave,&QTimer::timeout,this,[this]{if(projectActive&&!busy)saveCurrent();});autosave->start();
 connect(&player,&QMediaPlayer::positionChanged,this,[this](qint64 ms){if(pendingSeek<0&&player.playbackState()!=QMediaPlayer::StoppedState){timeline->pos=ms/1000.;updateCursor(timeline->pos);timeline->update();}});connect(&player,&QMediaPlayer::mediaStatusChanged,this,[this](QMediaPlayer::MediaStatus status){if(pendingSeek>=0&&(status==QMediaPlayer::LoadedMedia||status==QMediaPlayer::BufferedMedia)){qint64 target=pendingSeek;pendingSeek=-1;player.setPosition(std::min(target,player.duration()));timeline->pos=double(std::min(target,player.duration()))/1000.;updateCursor(timeline->pos);timeline->update();}});connect(&player,&QMediaPlayer::errorOccurred,this,[this](QMediaPlayer::Error,const QString& error){pendingSeek=-1;msg("Falha na reprodução: "+error);});
 connect(preset,&QComboBox::currentIndexChanged,this,[this](int i){setProcessorPreset(i);});updateSteps(0);pages->setCurrentWidget(homePage);populateBoard();msg("Pronto • projetos e edição offline");
 }
};
int main(int argc,char**argv){
 QApplication app(argc,argv);
 if(app.arguments().contains("--self-test")){if(!Studio::selfTestProducer())return 7;
  Clip region;region.rate=RATE;region.channels=1;region.length=3;region.start=2;region.pcm.resize(RATE*3);region.pcm[100]=-.8f;region.pcm[101]=.7f;buildPeakCache(region);
  auto peak=rawPeak(region,64,192,0);if(std::abs(peak.low+.8f)>1e-6||std::abs(peak.high-.7f)>1e-6)return 16;
  auto joined=removeClipRegion(region,2.5,3.5,true),gap=removeClipRegion(region,2.5,3.5,false);
  if(joined.size()!=2||gap.size()!=2||std::abs(joined[1].start-2.5)>1e-6||std::abs(joined[1].trim-1.5)>1e-6||std::abs(gap[1].start-3.5)>1e-6||!removeClipRegion(region,2,5,true).empty())return 17;
  Clip autom;autom.rate=RATE;autom.channels=1;autom.length=2;autom.pcm.resize(RATE*2);std::fill(autom.pcm.begin(),autom.pcm.end(),.1f);
  if(!insertGainPoint(autom,1.,6.)||std::abs(automationDb(autom,.5)-3)>1e-6||std::abs(automationDb(autom,1.5)-3)>1e-6)return 12;
  Fx autoDry;autoDry.active=autoDry.duck=autoDry.master=autoDry.limiter=false;auto autoSamples=mix(std::vector<Clip>{autom},autoDry,true);
  if(std::abs(autoSamples[RATE*2]-.1*amp(6))>1e-5)return 13;
  Clip restored=autom;restored.automation.clear();if(!readAutomation(restored,automationJson(autom))||std::abs(automationDb(restored,1.)-6)>1e-6)return 14;
  restored.trim=.5;restored.length=1.;if(std::abs(automationDb(restored,restored.trim)-3)>1e-6)return 15;
  Clip visual;visual.fadeIn=.5;visual.fadeOut=.5;visual.gain=6;
  if(std::abs(clipEnvelope(visual,.25,2)-.5)>1e-9||std::abs(clipEnvelope(visual,1.75,2)-.5)>1e-9||std::abs(amp(visual.gain)-1.995262)>1e-5)return 11;
  std::vector<float> tone(size_t(RATE)*2*2);for(int i=0;i<RATE*2;i++){float v=.1f*std::sin(i*6.283185307179586*1000/RATE);tone[size_t(i)*2]=tone[size_t(i)*2+1]=v;}auto loud=measureLoudness(tone);if(!loud.valid||std::abs(loud.lufs+20)>0.3)return 8;auto mastered=masterTo(tone,-16,-1.5,true);if(!mastered.valid||std::abs(mastered.lufs+16)>.05||mastered.peak>-1.49)return 9;
  QTemporaryDir tmp;Clip c;c.rate=RATE;c.channels=1;c.length=1;c.pcm.resize(RATE);for(int i=0;i<RATE;i++)c.pcm[size_t(i)]=.6f*std::sin(i*6.2831853*440/RATE);
  std::vector<Clip> clips{c};Fx dry;dry.active=dry.duck=dry.master=dry.limiter=false;RenderStats raw,processed,limited;
  auto original=mix(clips,dry,true,&raw);if(original.size()!=size_t(RATE)*2||std::abs(original[200]-c.pcm[100])>1e-5||raw.maxGR!=0)return 2;
  Fx fx;fx.master=false;fx.limiter=false;fx.threshold=-30;fx.ratio=6;fx.makeup=0;auto wet=mix(clips,fx,true,&processed);
  if(wet.size()!=original.size()||processed.maxGR<3||!std::isfinite(processed.rmsDb)||processed.rmsDb>=raw.rmsDb)return 3;
  Fx lim=dry;lim.limiter=true;lim.ceiling=-6;auto samples=mix(clips,lim,true,&limited);
  if(limited.peakDb> -5.99||limited.maxLimiter<=0||limited.clipped)return 4;
  Clip faded=c;faded.fadeIn=.1;faded.fadeOut=.1;auto fades=mix(std::vector<Clip>{faded},dry,true);if(fades.size()!=original.size()||std::abs(fades[200])>=std::abs(original[200])*.2||std::abs(fades.back())>1e-6)return 6;
  Clip decoded;QString path=tmp.filePath("test.wav");return writeWav(path,samples)&&loadWav(path,decoded)&&decoded.pcm.size()==samples.size()&&clips[0].pcm==c.pcm?0:5;
 }
 if(app.arguments().contains("--self-test-mp3")){QTemporaryDir folder;std::vector<float> tone(size_t(RATE)*2);for(int i=0;i<RATE;i++){float v=.15f*std::sin(i*6.283185307179586*440/RATE);tone[size_t(i)*2]=tone[size_t(i)*2+1]=v;}QString error,path=folder.filePath("test.mp3");return writeMp3(path,tone,320,error)&&QFileInfo(path).size()>1024?0:10;}
 app.setStyle("Fusion");{QSettings cfg("Catarina","SpotStudioAI");studioLight=cfg.value("appearance/light",true).toBool();}if(studioLight){QPalette palette;palette.setColor(QPalette::Window,QColor("#f7f7fa"));palette.setColor(QPalette::WindowText,QColor("#242537"));palette.setColor(QPalette::Base,Qt::white);palette.setColor(QPalette::Text,QColor("#242537"));palette.setColor(QPalette::Highlight,QColor("#6440d1"));palette.setColor(QPalette::HighlightedText,Qt::white);app.setPalette(palette);app.setStyleSheet(R"QSS(QWidget{background:#f7f7fa;color:#242537;font-size:13px;} QLabel{background:transparent;} QLineEdit,QPlainTextEdit,QComboBox,QDoubleSpinBox,QSpinBox,QTableWidget{background:#ffffff;color:#242537;border:1px solid #d9dae4;border-radius:5px;padding:4px;selection-background-color:#ddd3fa;selection-color:#25184f;} QLineEdit:focus,QPlainTextEdit:focus,QComboBox:focus,QDoubleSpinBox:focus,QSpinBox:focus{border:1px solid #7048db;} QPushButton{background:#5d38cf;color:white;border:1px solid #5d38cf;border-radius:5px;padding:6px 10px;font-weight:500;} QPushButton:hover{background:#7048e3;} QPushButton:pressed{background:#4925b0;} QPushButton:disabled{background:#ebebf0;color:#9293a0;border-color:#e3e3ea;} QWidget#panel{background:#ffffff;border:1px solid #e0e1ea;border-radius:8px;} QWidget#boardColumn{background:#f1f1f6;border:1px solid #e2e2eb;border-radius:7px;} QPushButton#projectCard{background:#eee9fc;border:1px solid #d5c8f9;border-left:3px solid #6940d4;border-radius:6px;color:#30224c;text-align:left;padding:9px;font-size:13px;} QPushButton#projectCard:hover{background:#e4dbfc;border-color:#7852e0;} QWidget#voiceCard{background:#faf9fe;border:1px solid #e4dff2;border-radius:5px;} QPushButton#voiceChoice{background:transparent;color:#29283b;text-align:left;font-weight:600;padding:4px;border:1px solid transparent;} QPushButton#voiceChoice:checked{background:#e8e0fc;color:#4d2cb9;border:1px solid #9270e9;} QPushButton#iconButton{background:#eee9fa;color:#5634c5;padding:3px;border:1px solid #ddd4f3;} QPushButton#iconButton:hover{background:#ded2fa;} QTabWidget::pane,QScrollArea{border:0;} QHeaderView::section{background:#f1f1f6;color:#4d4e62;padding:5px;border:0;border-bottom:1px solid #dbdce6;} QTableWidget{gridline-color:#e7e7ee;alternate-background-color:#f7f7fb;} QTableWidget::item:selected{background:#e5dcfb;color:#392283;} QScrollBar:vertical{background:#f1f1f5;width:10px;border:0;} QScrollBar::handle:vertical{background:#c3bfd2;border-radius:4px;min-height:26px;} QScrollBar::add-line:vertical,QScrollBar::sub-line:vertical{height:0;} QSlider::groove:horizontal{height:5px;background:#dcd9e8;border-radius:2px;} QSlider::sub-page:horizontal{background:#7653df;border-radius:2px;} QSlider::handle:horizontal{background:#5d38cf;width:13px;margin:-5px 0;border-radius:6px;} QCheckBox{background:transparent;spacing:6px;} QCheckBox::indicator{width:15px;height:15px;} QCheckBox::indicator:unchecked{background:#fff;border:1px solid #9c9bac;border-radius:3px;} QGroupBox{border:1px solid #dddde6;border-radius:7px;margin-top:10px;padding:7px;} QGroupBox::title{subcontrol-origin:margin;left:10px;} QMenu{background:white;color:#242537;border:1px solid #dcdce5;padding:4px;} QMenu::item{padding:6px 18px;} QMenu::item:selected{background:#eae2fc;color:#4c2cb4;} QLineEdit,QComboBox,QSpinBox{min-height:21px;})QSS");}else app.setStyleSheet("QWidget{background:#191b23;color:#e8e8ef;font-size:13px;} QLineEdit,QPlainTextEdit,QComboBox,QDoubleSpinBox,QTableWidget{background:#242733;border:1px solid #393b48;border-radius:5px;padding:5px;} QPushButton{background:#6b4de1;color:white;border:0;border-radius:5px;padding:8px 14px;} QPushButton:hover{background:#8567f1;} QTabWidget::tab-bar{alignment:center;} QTabBar::tab{background:#252733;padding:12px 34px;margin:3px;border-radius:5px;} QTabBar::tab:selected{background:#7254e6;} QTabWidget::pane{border:0;} QGroupBox{border:1px solid #393b48;border-radius:7px;margin-top:12px;padding:8px;} QGroupBox::title{subcontrol-origin:margin;left:12px;} QHeaderView::section{background:#303342;padding:5px;border:0;} QWidget#panel,QWidget#boardColumn{background:#22242e;border:1px solid #30323d;border-radius:9px;} QPushButton#projectCard{background:#2b2e39;border:1px solid #3b3c48;border-radius:8px;color:#eee;text-align:left;padding:13px;font-size:13px;} QPushButton#projectCard:hover{background:#343047;border-color:#9b7cf6;} QWidget#voiceCard{background:#262832;border:1px solid #363843;border-radius:6px;} QPushButton#voiceChoice{background:transparent;color:#dedee8;text-align:left;font-weight:600;padding:5px;} QPushButton#voiceChoice:checked{background:#3b305c;color:#fff;border:1px solid #8b6bf1;} QPushButton#iconButton{background:#30323e;color:#c6b5ff;padding:4px;} QPushButton#iconButton:hover{background:#6248bc;} QScrollArea{border:0;} QScrollBar:vertical{background:#20212b;width:10px;border:0;} QScrollBar::handle:vertical{background:#555369;border-radius:4px;min-height:26px;} QScrollBar::add-line:vertical,QScrollBar::sub-line:vertical{height:0;} QSlider::groove:horizontal{height:5px;background:#3b3d4c;border-radius:2px;} QSlider::handle:horizontal{background:#ad92ff;width:13px;margin:-5px 0;border-radius:6px;} QPushButton:disabled{background:#30313c;color:#777988;} QTableWidget::item:selected{background:#493875;color:white;} QLineEdit,QComboBox,QSpinBox{min-height:23px;}");Studio w;if(app.arguments().contains("--self-test-ui")){w.show();app.processEvents();return 0;}w.show();return app.exec();
}
