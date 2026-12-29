// Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
// Census for Section 3 of "Perfect matchings in random graphs and in cubic graphs, and edge colourings": reads graph6 cubic graphs (n <= 62) and prints the 3-connected ones whose 2-factors all have the same cycle type.
// Replay: nauty-geng -cq -d3 -D3 N | ./census   (g++ -O2 -o census equal-factors.cpp)
#include <bits/stdc++.h>
using namespace std;
int n; int adj[64][3]; int mate[64]; vector<int> first; bool fail; long long cnt;
vector<int> type_of(){ // cycle type of the complement of the matching mate[]
  static int seen[64]; for(int i=0;i<n;i++) seen[i]=0; vector<int> t;
  for(int s=0;s<n;s++) if(!seen[s]){ int len=0,prev=-1,cur=s;
    while(!seen[cur]){ seen[cur]=1; len++; int nxt=-1; for(int k=0;k<3;k++){int w=adj[cur][k]; if(w!=mate[cur] && w!=prev && !seen[w]){nxt=w;break;}} if(nxt<0) break; prev=cur; cur=nxt; }
    t.push_back(len);} sort(t.begin(),t.end()); return t; }
void rec(){ if(fail) return; int v=-1; for(int i=0;i<n;i++) if(mate[i]<0){v=i;break;}
  if(v<0){ cnt++; vector<int> t=type_of(); if(first.empty()) first=t; else if(t!=first) fail=true; return; }
  for(int k=0;k<3;k++){int w=adj[v][k]; if(mate[w]<0){ mate[v]=w; mate[w]=v; rec(); mate[v]=mate[w]=-1; if(fail) return; }} }
bool connected_without(int a,int b){ vector<int> st; vector<char> vis(n,0); int s=0; while(s==a||s==b) s++; st.push_back(s); vis[s]=1; int c=1;
  while(!st.empty()){int x=st.back(); st.pop_back(); for(int k=0;k<3;k++){int w=adj[x][k]; if(w!=a&&w!=b&&!vis[w]){vis[w]=1;c++;st.push_back(w);}}}
  return c==n-2-(a==b?-1:0); }
bool three_connected(){ for(int a=0;a<n;a++) for(int b=a;b<n;b++){ if(a==b){ /* single vertex */ vector<char> vis(n,0); int s=(a==0)?1:0; vector<int> st{s}; vis[s]=1; int c=1; while(!st.empty()){int x=st.back(); st.pop_back(); for(int k=0;k<3;k++){int w=adj[x][k]; if(w!=a&&!vis[w]){vis[w]=1;c++;st.push_back(w);}}} if(c!=n-1) return false; }
  else if(!connected_without(a,b)) return false; } return true; }
int main(){ string line; long long total=0, found=0;
  while(getline(cin,line)){ if(line.empty()) continue; total++; n=line[0]-63; int deg[64]={0}; int bit=0; int pos=1;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=line[pos+bit/6]-63; int b=(byte>>(5-bit%6))&1; bit++; if(b){ adj[i][deg[i]++]=j; adj[j][deg[j]++]=i; } }
    for(int i=0;i<n;i++) mate[i]=-1; first.clear(); fail=false; cnt=0; rec();
    if(!fail && cnt>0 && three_connected()){ found++; printf("%s n=%d pm=%lld type=(",line.c_str(),n,cnt); for(size_t i=0;i<first.size();i++) printf(i?",%d":"%d",first[i]); printf(")\n"); } }
  fprintf(stderr,"graphs %lld, 2-factor isomorphic and 3-connected %lld\n",total,found); }
