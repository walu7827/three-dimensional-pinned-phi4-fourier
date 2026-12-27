// Two adjacent, initially equal actions, on a 3 by 2 by 2 pinned slab.
// Transverse bonds with equal endpoints are counted with multiplicity.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
using V = std::array<double,12>;
struct Path {
    V q{},p{},force{};
    double first=0, heat=0, balance=0, min_hot=1, max_cold=0;
    double potential() {
        double v=0;
        for(int i=0;i<12;i++) {
            double x=q[i],x2=x*x;
            v+=.5*x2+.25*x2*x2;
            force[i]=-x*(1+x2);
            for(int j:{i^1,i^1,i^2,i^2,i-4,i+4}) {
                if(j<0||j>=12) continue;
                const double diff=x-q[j];
                v+=.25*diff*diff;
                force[i]-=diff;
            }
        }
        return v;
    }
    void start(int U,int sign) {
        double k=7-2*sign;
        q[4]=std::sqrt(std::sqrt(k*k+2*(U-1))-k);
        q[5]=sign*q[4];
        if(std::abs(1+potential()-U)>1.e-7) std::abort();
    }
    void advance(double U,double dt,double a,double sd,const V& z,double time) {
        if(first) return;
        double d=1/std::sqrt(U);
        for(int i=0;i<12;i++) {
            p[i]+=.5*dt*force[i];
            q[i]+=.5*dt*p[i];
            if(i<4||i>=8) {
                double before=p[i];
                p[i]=a*p[i]+sd*std::sqrt(1+(i<4?.5:-.5)*d)*z[i];
                heat+=.5*(p[i]*p[i]-before*before);
            }
            q[i]+=.5*dt*p[i];
        }
        double E=1+potential(),cold=0,low=U;
        for(int i=0;i<12;i++) {
            p[i]+=.5*dt*force[i];
            E+=.5*p[i]*p[i];
            double e=.5*p[i]*p[i]+.25*q[i]*q[i]*q[i]*q[i];
            if(i==4||i==5) low=std::min(low,e);
            else cold+=e;
        }
        if(!std::isfinite(E)) std::abort();
        balance=std::max(balance,std::abs(E-U-heat)/U);
        min_hot=std::min(min_hot,low/E);
        max_cold=std::max(max_cold,cold/E);
        if(E<=U/2) first=time;
    }
};
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    const double one=std::stod(argv[1]);
    std::cout<<std::setprecision(15)
      <<"U,sign,seed,dt,cap,fine,coarse,min_hot,max_cold,fine_balance,coarse_balance\n";
    for(int U:{2048,8192,32768}) for(int sign:{1,-1}) for(int k=0;k<12;k++) {
        unsigned seed=5000000+31*U+200*sign+k;
        std::mt19937_64 rng(seed);
        std::normal_distribution<double> normal;
        Path f,c;
        f.start(U,sign); c.start(U,sign);
        double dt=.032/std::pow(U,.25),a=std::exp(-dt);
        double sd=std::sqrt(1-a*a),norm=std::sqrt(1+a*a);
        int cap=std::ceil(3*U/(4*one)/(2*dt));
        for(int s=0;s<cap && !(f.first&&c.first);s++) {
            V x{},y{},b{};
            for(int i:{0,1,2,3,8,9,10,11}) {
                x[i]=normal(rng); y[i]=normal(rng);
                b[i]=(a*x[i]+y[i])/norm;
            }
            f.advance(U,dt,a,sd,x,(2*s+1)*dt);
            f.advance(U,dt,a,sd,y,(2*s+2)*dt);
            c.advance(U,2*dt,a*a,sd*norm,b,(2*s+2)*dt);
        }
        std::cout<<U<<','<<sign<<','<<seed<<','<<dt<<','<<2*cap*dt<<','
                 <<f.first<<','<<c.first<<','<<f.min_hot<<','<<f.max_cold<<','
                 <<f.balance<<','<<c.balance<<std::endl;
    }
}
