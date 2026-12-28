// Candidate certificate for the support of the least common multiple of p-1.
// All divisions directed. Compile with c++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using I=int64_t;
using Mask=uint64_t;
constexpr int U=60000,M=3*5*7*13,Max=47,H=374;
constexpr I S=1000000000000000LL,Y=8000000000LL;
void need(bool b,const char *s){if(!b)throw runtime_error(s);}
I up(I n,I d){return (n+d-1)/d;}
vector<int> ordering,aux; int ordinary;
vector<int> selectP{2},primes,lf(U+1);
vector<Mask> bit(U+1,0),banned(U+1,0);
vector<bool> prime;
struct Term{Mask mask;I val;};
vector<vector<Term>> sub(U+1);
array<int,M> ok;
I removed=0,visits=0;
I stop(int p){
    return p<=5000?Y:p<=8000?400000000:p<=14000?30000000:p<=20000?1500000:U;
}
void init(){
    for(int i=0;i<M;i++)ok[i]=gcd(i+1,M)==1;
    int count=0;vector<bool> conflict(U+1);
    for(int p=2;p<=U;p++)if(!lf[p]){
        primes.push_back(p);
        bool ref=p>=5&&!conflict[p];
        if(ref && p>313 && p<=3500)aux.push_back(p);
        else ordering.push_back(p);
        if(ref)for(int q=2*p+1;q<=U;q+=p*2)conflict[q]=true;
        if(p>2 && (p<=Max||ref) && count<64){bit[p]=Mask(1)<<count++;selectP.push_back(p);}
        for(int j=p;j<=U;j+=p)lf[j]=p;
        for(int j=p+1;j<=U;j+=p)banned[j]|=bit[p];
    }
    ordinary=int(ordering.size());
    ordering.insert(ordering.end(),aux.rbegin(),aux.rend());
    for(int r:ordering)for(int i=r;i<=U;i+=r)lf[i]=r;
    cout<<"selectors";for(int r:selectP)cout<<" "<<r;cout<<endl;
    need(count==64&&primes.size()==6057,"sieve");
    need(lf[16]==2&&lf[12]==3&&(banned[11]&bit[5])&&!(banned[13]&bit[5]),"small controls");
    // abs product bound for p>U, for both the current and any smaller H.
    I bound=S;
    for(int i=0;i<H;i++)bound+=up(bound,primes[i]-1);
    need(bound<144*S/10,"Euler product");
    cout<<"Euler "<<bound<<" / "<<S<<endl;
    prime.assign(Y/2+1,true);prime[0]=false;
    for(I p=3;p*p<=Y;p+=2)if(prime[p/2])
        for(I q=p*p;q<=Y;q+=2*p)prime[q/2]=false;
}
void rec(I x,int hi,Mask m,I stop,unordered_map<Mask,I>& rows){
    visits++;
    if(ok[x%M]&&(x<U||!prime[x/2])){
        rows[m]+=S/x;removed++;
    }
    for(int i=0;i<=min(hi,ordinary-1)&&x*ordering[i]<stop;i++)
        rec(x*ordering[i],i,m|bit[ordering[i]],stop,rows);
    for(int i=hi;i>=ordinary&&x*ordering[i]<stop;i--)
        rec(x*ordering[i],i,m|bit[ordering[i]],stop,rows);
}
void aggregate(){
    I size=0;
    for(int i=0;i<int(ordering.size());i++){
        int r=ordering[i];
        unordered_map<Mask,I> rows;
        // Every removed term has even shift x=2*r*t and x+1 <=stop(r).
        if(2*r<stop(r))rec(2*r,i,bit[r],stop(r),rows);
        sub[r].reserve(rows.size());
        for(auto [m,z]:rows)sub[r].push_back({m,z});
        size+=rows.size();
    }
    cout<<"enumerated "<<visits<<" removed "<<removed<<" groups "<<size<<endl;
    prime.clear();prime.shrink_to_fit();
}
using Bin=array<I,M>;
void extend(Bin& v,int p){
    // Add every power of p. At the last step the total of all unprocessed
    // powers is at most sum(x)/(p-1), assigned to each possible residue.
    Bin x=v;
    int mult=1; I total=0;
    do{
        mult=mult*(p%M)%M;
        total=0;int pos=0;
        for(int j=0;j<M;j++){
            x[j]=up(x[j],p);total+=x[j];
            v[pos]+=x[j];
            pos+=mult;if(pos>=M)pos-=M;
        }
    }while(total>2*M);
    I allowance=up(total,p-1);
    for(I& y:v)y+=allowance;
    need(accumulate(v.begin(),v.end(),I(0))<100*S,"envelope bound");
}
vector<I> large(Mask T){
    Bin v{};v[1]=S;
    vector<I> result(U+1);
    for(int r:ordering)if(!(bit[r]&T)){
        extend(v,r);
        int mult=(2*r)%M,pos=0;I total=0;
        for(int j=0;j<M;j++){
            if(ok[pos])total+=v[j];
            pos+=mult;if(pos>=M)pos-=M;
        }
        I bound=up(total,2*r);
        for(auto const& row:sub[r])if(!(row.mask&T))bound-=row.val;
        need(bound>=0,"negative bound");
        result[r]=bound;
    }
    return result;
}
pair<I,int> price(const vector<I>&w,Mask T,int B){
    I best=100*S;int tag=0;
    for(int j=120;j<=340;j+=5){
        I rho=j*(S/1000000),sum=H*rho;
        auto a=w;
        for(int i=int(primes.size())-1;i>=0;i--){
            int p=primes[i];
            I c=(T&bit[p])?0:max(I(0),a[p]-rho);
            sum+=c;
            if(p>2 && !(banned[p]&T) && (bit[p]==0 || p>B || (bit[p]&T)))
                a[lf[p-1]]+=max(I(0),up(S,p)-c);
        }
        if(sum<best)best=sum,tag=j;
    }
    return {best,tag};
}
I nodes=0,leaves=0,unresolved=0,worst=0,builds=0;
int depth=0;
void walk(Mask T,int i){
    auto w=large(T);builds++;
    if(builds%20==0)cerr<<"evaluations "<<builds<<" open "<<unresolved<<" depth "<<depth<<endl;
    for(;;i++){
        auto [value,unit]=price(w,T,selectP[i]);
        nodes++;depth=max(depth,i);
        if(value<=S){
            leaves++;worst=max(worst,value);
            cout<<"leaf "<<i<<" "<<T<<" "<<unit<<" "<<value<<'\n';
            return;
        }
        if(i==64){
            unresolved++;need(unresolved<=25,"case stop");cout<<"OPEN "<<T<<" "<<unit<<" "<<value<<endl;return;
        }
        int p=selectP[i+1];
        if(!(banned[p]&T))walk(T|bit[p],i+1);
    }
}
int main(){
    init();aggregate();walk(0,0);
    cout<<"H "<<H<<" nodes "<<nodes<<" evaluations "<<builds<<" closed "<<leaves<<" open "<<unresolved
        <<" depth "<<depth<<" maximum "<<worst<<"/"<<S<<endl;
    need(unresolved==0,"unresolved");
}
