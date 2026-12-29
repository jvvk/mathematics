using Rule=vector<pair<I,I>>;
Rule rules[K+1];
void gauss(){
 FILE* fp=fopen("gauss.txt","r");assert(fp);
 for(int n=1;n<=K;n++)for(int i=0;i<n;i++){
 int j;double x,w;
 assert(fscanf(fp,"%d %la %la",&j,&x,&w)==3 && j==n);
 rules[n].push_back({(I(1)+x+I(-0x1p-54,0x1p-54))*.5,I(w)*I(1-0x1p-52,1+0x1p-52)});
 }
 fclose(fp);
}
