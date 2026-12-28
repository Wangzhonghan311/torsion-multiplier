// C++17 independent incidence test and direct base autocorrelations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Point=array<int,4>;
using Profile=vector<vector<int>>;
using Hist=array<int,3240>;
vector<Point> X,P;
set<Mask> lines,planes;
int diffx[81][81];
void need(bool b,const char *what){if(!b) throw runtime_error(what);}
int dot(Point x,Point y){
  int s=0;for(int i=0;i<4;i++)s+=x[i]*y[i];return s%3;
}
int weight(Mask s){int n=0;while(s){s&=s-1;++n;}return n;}
bool has(Mask s,int i){return (s>>i)&1;}
void geometry(){
  for(int n=0;n<81;n++){
    Point p={n/27,n/9%3,n/3%3,n%3}; X.push_back(p);
    if(n && *find_if(p.begin(),p.end(),[](int t){return t!=0;})==1)P.push_back(p);
  }
  for(Point n:P){
    Mask h=0;
    for(int j=0;j<40;j++)if(!dot(n,P[j]))h|=Mask(1)<<j;
    planes.insert(h);
  }
  for(Mask h:planes)for(Mask k:planes)if(h!=k)lines.insert(h&k);
  need(lines.size()==130 && planes.size()==40,"incidence");
  for(int x=0;x<81;x++)for(int y=0;y<81;y++){
    int q=0; for(int i=0;i<4;i++)q=3*q+(X[x][i]-X[y][i]+3)%3;
    diffx[x][y]=q;
  }
}
Profile profile(Mask s){
  Profile a;
  for(int i=0;i<40;i++){
    vector<int> row(20);
    row[0]=has(s,i);
    for(Mask h:lines)if(has(h,i))++row[1+weight(h&s)];
    for(Mask h:planes)if(has(h,i))++row[6+weight(h&s)];
    a.push_back(row);
  }
  sort(a.begin(),a.end());return a;
}
// The plane is spanned by a hole and two distinct points on the horizon.
array<Point,3> frame(Mask a){
  need(weight(a)==8,"patch size");
  for(Mask h:planes)if((h&a)==a)
    for(Mask l:lines)if(!(l&a) && (l&h)==l){
      vector<Point> B;
      for(int i=0;i<40;i++)if(has(h^a^l,i))B.push_back(P[i]);
      for(int i=0;i<40;i++)if(has(l,i))B.push_back(P[i]);
      need(B.size()==5,"frame");return {B[0],B[1],B[2]};
    }
  throw runtime_error("not a patch");
}
using Block=array<array<int,81>,40>;
Block layout(vector<Mask> parts,int sigma,vector<Point>& normals){
  Block b{};
  Mask s=0;
  const int u[]={1,-1,0,-1,-1,1,0,1},v[]={1,1,-1,0,-1,-1,1,0};
  const int w[]={1,1,0,1,2,-1,0,-1};
  int r=0;
  for(Mask a:parts){
    need(!(s&a),"overlapping patches");s|=a;
    auto F=frame(a);
    for(int j=0;j<8;j++){
      Point y{};
      for(int c=0;c<4;c++)y[c]=(F[0][c]+u[j]*F[1][c]+v[j]*F[2][c]+6)%3;
      normals.push_back(y);
    }
    for(int i=0;i<81;i++){
      int tmp[8];
      for(int j=0;j<8;j++)
        tmp[j]=(dot(X[i],F[0])+u[j]*dot(X[i],F[1])+v[j]*dot(X[i],F[2])-sigma)%3!=0;
      for(int j=0;j<8;j++){
        int num=0;for(int k=0;k<8;k++)num+=w[k]*tmp[(j+8-k)%8];
        need(num==0 || num==3,"nonbinary switch");b[r+5*j][i]=num/3;
      }
    }
    ++r;
  }
  int i=0;
  for(int t=0;t<40;t++)if(t%5>=r){
    while(i<40 && has(s,i))i++;
    need(i<40,"missing direction");
    for(int x=0;x<81;x++)b[t][x]=(dot(P[i],X[x])==sigma)==(t==4);
    normals.push_back(P[i]);++i;
  }
  return b;
}
struct Entry{int t,x;};
vector<Entry> entries(const Block& b){
  vector<Entry> e;
  for(int t=0;t<40;t++)for(int x=0;x<81;x++)if(b[t][x])e.push_back({t,x});
  need(e.size()==2133,"base size");return e;
}
Hist countpairs(const vector<Entry>& a,const vector<Entry>& b){
  Hist h{};
  for(auto x:a)for(auto y:b)++h[81*((40+x.t-y.t)%40)+diffx[x.x][y.x]];
  return h;
}
int main(int argc,char **argv)try{
  need(argc==2,"pass representatives.txt");
  ifstream in(argv[1]);need(bool(in),"missing input");
  geometry();set<Profile> seen;int counts[5]={};uint64_t pairs=0;
  vector<vector<Mask>> all(1);
  for(string line;getline(in,line);){
    istringstream row(line);Mask a;vector<Mask> p;
    while(row>>hex>>a)p.push_back(a);
    need(row.eof() && !p.empty() && p.size()<=4,"row");all.push_back(p);
  }
  for(auto parts:all){
    Mask s=0; for(Mask a:parts){need(!(a>>40) && !(a&s),"invalid union");frame(a);s|=a;}
    need(seen.insert(profile(s)).second,"duplicate profile");
    ++counts[parts.size()];
    vector<vector<Entry>> base;
    vector<Point> normals;
    for(int i=0;i<3;i++){
      normals.clear();base.push_back(entries(layout(parts,i,normals)));
    }
    need(normals.size()==40,"number of normals");
    array<Hist,3> ref;
    for(int j=0;j<3;j++)for(int i=0;i<3;i++){
      Hist h=countpairs(base[i],base[j]);pairs+=2133ULL*2133;
      if(i==j)for(int k=0;k<3240;k++)need(h[k]==(k?1404:2133),"autocorrelation");
      int d=(i+3-j)%3;
      for(int k=0;k<3240;k++){
        int expected=1404;
        if(k<81){
          expected=1053;
          for(Point f:normals)if(dot(f,X[k])==d)expected+=27;
        }
        need(h[k]==expected,"cross-correlation");
      }
      if(!j)ref[i]=h;
      else need(h==ref[(i+3-j)%3],"shift dependence");
    }
    for(int k=0;k<3240;k++)need(ref[0][k]+ref[1][k]+ref[2][k]==(k<81?4239:4212),"shift sum");
  }
  const int goal[]={1,1,4,17,12};
  need(equal(counts,counts+5,goal),"class counts");
  cout<<"distinct profiles incl. empty: "<<seen.size()<<"; ordered base pairs: "<<pairs<<"\n";
}catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
