// Independent verifier for the torsion multiplier counterexample.
// c++ -O3 -std=c++17 direct.cpp -o direct
// ./direct [rows.bin [relative.txt]]     (optional outputs must not exist)
// No input files, third-party libraries or floating-point arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using Vec = std::array<int,4>;
using Mask = std::array<unsigned char,11>;
static constexpr int M=249680, H=6242, K=13312053, lambda=8762364;
static constexpr int V=M*81, N=1<<19;
static constexpr u32 P=2013265921u;
static_assert(N>=2*M-1 && (P-1)%(3*N)==0 && P>V && 2ull*P<(1ull<<32));
static void check(bool test, const char* why){
    if(!test) throw std::runtime_error(why);
}
static bool prime(u32 a){
    for(u32 i=2;i<=a/i;++i) if(a%i==0) return false;
    return a>1;
}
static u32 power(u32 b, u32 e, u32 mod){
    u64 r=1;
    while(e){
        if(e&1) r=r*b%mod;
        b=u64(b)*b%mod;
        e>>=1;
    }
    return u32(r);
}

// Quadratic tower, independent of the quartic-field implementation.
// Let A^2=3 in F_(79^2), B=41+13A. The roots of X^2-AX+B are
// u,u^6241 (up to choice of embedding). S_i=Tr(u^i) satisfies
// S_0=2, S_1=A, S_(i+2)=A*S_(i+1)-B*S_i. Scan the full trace-one set.
static std::vector<int> trace_one(){
    std::vector<int> exps;
    int a=2,b=0,c=0,d=1;
    for(int i=0;i<38950080;++i){
        if(a==1 && b==0) exps.push_back(i%(3*M));
        int e=(3*d+38*a+40*b)%79, f=(c+66*a+38*b)%79;
        a=c; b=d; c=e; d=f;
    }
    check(a==2 && b==0 && c==0 && d==1, "trace period");
    std::sort(exps.begin(),exps.end());
    check(exps.size()==6241 && std::adjacent_find(exps.begin(),exps.end())==exps.end(),
          "trace size or duplicates");
    return exps;
}

// Ordinary labels in increasing lexicographic order of the normal vectors.
static Vec normal(int t){
    int q=t-1-t/5; // index among t=1,2,3,4,6,...
    if(q==0) return {0,0,0,1};
    if(q<=3) return {0,0,1,q-1};
    if(q<=12) return {0,1,(q-4)/3,(q-4)%3};
    if(q==13) return {1,0,0,0};
    q-=14;
    return {1,q/6,(q/2)%3,1+q%2};
}
static Vec digits(int i){
    return {i/27,(i/9)%3,(i/3)%3,i%3};
}
static bool belongs(int t,int sigma,const Vec& x){
    if(t%5){
        const Vec f=normal(t);
        int u=-sigma;
        for(int j=0;j<4;++j) u+=x[j]*f[j];
        return (u%3==0)==(t==1);
    }
    // Equivalent point rule. Depending on x1,x2, interchange either
    // the odd or the even pairs j,j+4. No rational convolution is used.
    int j=t/5;
    // Flip the two pairs whose parity differs from that of a zero
    // among the four linear forms below. At (0,0) no flip changes a bit.
    const bool even_zero=(x[2]==0 || (x[1]+x[2])%3==0);
    if((j%2==1)==even_zero) j=(j+4)%8;
    int terms[4]={x[1]+x[2],x[2]-x[1],-x[2],-x[1]};
    return (x[0]-sigma+(j<4?1:-1)*terms[j%4])%3!=0;
}
static std::vector<Mask> generate(const std::vector<int>& R){
    std::vector<Mask> rows(M,Mask{});
    std::vector<bool> seen(M,false);
    for(int r:R) for(int t=0;t<40;++t){
        int c=(r+t*H)%M;
        check(!seen[c],"cyclic overlap");
        seen[c]=true;
        for(int i=0;i<81;++i){
            if(belongs(t,r%3,digits(i))) rows[c][i/8] |= 1u<<(i%8);
        }
    }
    return rows;
}

static bool bit(const Mask& row,int i){
    return ((row[i/8]>>(i%8))&1u)!=0;
}
// Evaluate directly in F_241 via zeta_48 -> 11. A torsion value in
// Q(zeta_48) has order dividing 48 and would force Y^48 = X^48.
static void finite_witness(const std::vector<Mask>& rows){
    constexpr u32 ell=241, zeta=11;
    check(prime(ell) && power(zeta,48,ell)==1 && power(zeta,24,ell)!=1
          && power(zeta,16,ell)!=1, "order of residue root");
    check(M%16==0 && (3*16)%48==0 && (M*15)%48==0, "character periods");
    u64 X=0,Y=0,card=0;
    u32 vals[48];
    for(u32 s=0;s<48;++s) vals[s]=power(zeta,s,ell);
    for(int i=0;i<81;++i){
        auto x=digits(i);
        for(int c=0;c<M;++c) if(bit(rows[c],i)){
            int s=(16*(x[0]+x[1]+x[2])+15*c)%48;
            X+=vals[s]; Y+=vals[(79*s)%48];
            ++card;
        }
    }
    check(card==K, "cardinality");
    X%=ell; Y%=ell;
    check(X!=0 && power(X,48,ell)!=power(Y,48,ell), "torsion obstruction absent");
    std::cout << "Cardinality " << card << ". F_241: X=" << X << ", Y=" << Y
              << ", X^48=" << power(X,48,ell) << ", Y^48=" << power(Y,48,ell)
              << std::endl;
}

// Exact group transform. Each length-M fiber is padded to N, so its
// *linear* positive and negative differences never alias. The other
// four coordinates are transformed cyclically, each at length three.
static inline u32 add(u32 a,u32 b){u32 c=a+b;return c>=P?c-P:c;}
static inline u32 sub(u32 a,u32 b){return a>=b?a-b:a+P-b;}
static inline u32 mul(u32 a,u32 b){return u64(a)*b%P;}
static void binary_axis(std::vector<u32>& a,bool inverse){
    u32 root=power(31,(P-1)/N,P);
    if(inverse) root=power(root,P-2,P);
    check(power(root,N,P)==1 && power(root,N/2,P)==P-1,"binary transform order");
    std::vector<int> rev(N);
    for(int j=1;j<N;++j) rev[j]=(rev[j/2]>>1)+((j&1)?N/2:0);
    std::vector<u32> tw(N);
    for(int s=1;s<N;s*=2){
        u32 w=power(root,N/(2*s),P);
        tw[s]=1;
        for(int j=1;j<s;++j) tw[s+j]=mul(tw[s+j-1],w);
    }
    for(int r=0;r<81;++r){
        u32 *b=a.data()+r*N;
        for(int j=0;j<N;++j) if(j<rev[j]) std::swap(b[j],b[rev[j]]);
        for(int s=1;s<N;s*=2){
            for(int lo=0;lo<N;lo+=2*s) for(int j=0;j<s;++j){
                u32 x=b[lo+j], y=mul(b[lo+j+s],tw[s+j]);
                b[lo+j]=add(x,y);
                b[lo+j+s]=sub(x,y);
            }
        }
        if(r%27==26) std::cout<<(inverse?"Inverse":"Forward")<<" rows "<<r+1<<"/81"<<std::endl;
    }
}
static void ternary_axes(std::vector<u32>& a,bool inverse){
    u32 w=power(31,(P-1)/3,P);
    if(inverse) w=mul(w,w);
    u32 u=mul(w,w);
    check(w!=1 && mul(w,u)==1, "ternary transform order");
    for(int s=1;s<81;s*=3){
        for(int r=0;r<81;r+=3*s) for(int i=r*N;i<(r+s)*N;++i){
            u32 x=a[i],y=a[i+s*N],z=a[i+2*s*N];
            a[i]=add(x,add(y,z));
            a[i+s*N]=add(x,add(mul(w,y),mul(u,z)));
            a[i+2*s*N]=add(x,add(mul(u,y),mul(w,z)));
        }
    }
}
static void differences(const std::vector<Mask>& rows){
    check(prime(P),"arithmetic modulus");
    std::vector<u32> a(81*N);
    for(int r=0;r<81;++r) for(int c=0;c<M;++c) a[r*N+c]=bit(rows[c],r);
    binary_axis(a,false);
    ternary_axes(a,false);
    check(a[0]==K,"principal frequency");
    const u32 scale=power(81*N,P-2,P);
    check(mul(scale,81*N)==1,"inverse length");
    for(int r=0;r<81;++r){
        int nr=0;
        for(auto d:digits(r)) nr=3*nr+(3-d)%3;
        for(int c=0;c<N;++c){
            int i=r*N+c, j=nr*N+(c==0?0:N-c);
            if(i<=j){
                u32 value=mul(scale,mul(a[i],a[j]));
                a[i]=value;
                a[j]=value;
            }
        }
    }
    ternary_axes(a,true);
    binary_axis(a,true);
    u64 mass=0;
    int ordinary=0;
    for(int r=0;r<81;++r){
        const u32 *b=a.data()+r*N;
        for(int c=M;c<=N-M;++c) check(b[c]==0,"unexpected zero-padding residue");
        for(int c=0;c<M;++c){
            // Each coefficient counts a subset of D and is at most K<P.
            u64 count=b[c]+u64(c?b[N-M+c]:0);
            const bool principal=(r==0 && c==0);
            if(count!=u64(principal?K:lambda)){
                std::cerr<<"Mismatch at vector index "<<r<<", cyclic index "<<c
                         <<": "<<count<<std::endl;
                throw std::runtime_error("difference multiplicity");
            }
            ordinary+=!principal;
            mass+=count;
        }
    }
    check(ordinary==V-1 && mass==u64(K)*K,"total ordered pairs");
    std::cout<<"All "<<V<<" shifts verified. Identity "<<a[0]<<", each of "
             <<ordinary<<" others "<<lambda<<", total pairs "<<mass<<std::endl;
}

int main(int argc,char** argv){
    try{
        check(argc<=3,"usage: direct [rows.bin [relative.txt]]");
        check(prime(79) && V%79!=0 && (K-lambda)%79==0 && K>lambda,
              "ineligible prime");
        check(u64(K)*(K-1)==u64(lambda)*(V-1),"parameters");
        auto R=trace_one();
        auto rows=generate(R);
        std::cout<<"Trace elements "<<R.size()<<". Generated "<<rows.size()<<" rows."<<std::endl;
        finite_witness(rows);
        differences(rows);
        if(argc>=2){
            check(!std::ifstream(argv[1]).good(),"row file exists");
            std::ofstream out(argv[1],std::ios::binary);
            for(const auto &row:rows) out.write(reinterpret_cast<const char*>(row.data()),row.size());
            out.close();
            check(bool(out),"cannot save rows");
        }
        if(argc>=3){
            check(!std::ifstream(argv[2]).good(),"relative file exists");
            std::ofstream out(argv[2]);
            for(int t:R) out<<t<<'\n';
            out.close();
            check(bool(out),"cannot save relative set");
        }
        std::cout<<"PASS: full binary difference vector and finite-field obstruction."<<std::endl;
        return 0;
    }catch(const std::exception& e){
        std::cerr<<"FAIL: "<<e.what()<<std::endl;
        return 1;
    }
}
