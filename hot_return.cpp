// Paired BAOAB runs on 3 layers, transverse period 2 (parallel bonds counted).
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
using V=std::array<double,12>;
struct State {
 V q{},p{},f{};
 double hit=0,maxcold=0;
 double force_energy(){
   double e=1;
   for(int i=0;i<12;i++){
     const double x=q[i],v=p[i];
     const double site=0.5*v*v+0.25*x*x*x*x;
     double force=-x-x*x*x;
     e+=site+0.5*x*x;
     for(int j:{i^1,i^1,i^2,i^2,i-4,i+4}){
       if(j<0||j>=12)continue;
       const double dif=x-q[j];
       force-=dif;
       e+=0.25*dif*dif;
     }
     f[i]=force;
   }
   return e;
 }
 void start(double B){
   q[4]=std::sqrt(-7+std::sqrt(49+4*(B-1)));
   if(std::abs(force_energy()-B)>1e-7)std::abort();
 }
 void step(double dt,double a,double noise,const V& z,double t,double B,double d){
   if(hit>0)return;
   for(int i=0;i<12;i++){
     p[i]+=0.5*dt*f[i];
     q[i]+=0.5*dt*p[i];
     if(i<4||i>=8)p[i]=a*p[i]+noise*(i<4?std::sqrt(1+d/2):std::sqrt(1-d/2))*z[i];
     q[i]+=0.5*dt*p[i];
   }
   const double e=force_energy();
   double after=e,cold=0;
   for(int i=0;i<12;i++){
     after-=0.5*p[i]*p[i];
     p[i]+=0.5*dt*f[i];
     after+=0.5*p[i]*p[i];
     if(i!=4)cold+=0.5*p[i]*p[i]+0.25*q[i]*q[i]*q[i]*q[i];
   }
   maxcold=std::max(cold,maxcold);
   if(!std::isfinite(after))std::abort();
   if(after<=B/2)hit=t;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 const double rate=std::stod(argv[1]);
 std::cout<<std::setprecision(15)<<"d,energy,seed,dt,horizon,fine_hit,coarse_hit,fine_max_cold_fraction,coarse_max_cold_fraction\n";
 for(int arm:{0,1})for(int B:{256,1024,4096,16384})for(int j=0;j<12;j++){
   const double d=arm?1/std::sqrt(B):.4;
   const unsigned seed=490000+17*B+j+arm*1000000;
   std::mt19937_64 rng(seed);
   std::normal_distribution<double> normal;
   State f,c; f.start(B); c.start(B);
   const double dt=0.035/std::pow(B,0.25),a=std::exp(-dt);
   const double v=std::sqrt(1-a*a),w=std::sqrt(1+a*a);
   const int cap=std::ceil(3*B/(2*rate)/(2*dt));
   for(int k=0;k<cap && !(f.hit&&c.hit);k++){
     V u{},z{},b{};
     for(int i:{0,1,2,3,8,9,10,11}){
       u[i]=normal(rng);z[i]=normal(rng);b[i]=(a*u[i]+z[i])/w;
     }
     f.step(dt,a,v,u,(2*k+1)*dt,B,d);
     f.step(dt,a,v,z,(2*k+2)*dt,B,d);
     c.step(2*dt,a*a,v*w,b,(2*k+2)*dt,B,d);
   }
   std::cout<<d<<','<<B<<','<<seed<<','<<dt<<','<<cap*2*dt<<','<<f.hit<<','<<c.hit<<','<<f.maxcold/B<<','<<c.maxcold/B<<std::endl;
 }
}
