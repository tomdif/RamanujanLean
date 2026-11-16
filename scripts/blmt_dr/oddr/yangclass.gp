\\ Identify the Shimura class of S_{lam+1/2}(SL2Z, nu_eta^{-s}) = eta^{-s} S_{k'}, k' = lam+(s+1)/2,
\\ by matching charpoly(T_{p^2}) with c*a_p over newform orbits of weight 2lam on Gamma0(N), N | 6.
default(nbthreads,1);
E4s(M)=1+240*sum(n=1,M,sigma(n,3)*'q^n)+O('q^(M+1));
E6s(M)=1-504*sum(n=1,M,sigma(n,5)*'q^n)+O('q^(M+1));
\\ basis of eta^{-s}S_{k'} as series H_i = G_i * P^s (coefficient of q^m <-> a(24m-s))
halfbasis(s,lam,M)={my(kp=lam+(s+1)/2, d, E4=E4s(M), E6=E6s(M), et=eta('q+O('q^(M+1))), D='q*et^24, P=1/et^s, B=List());
  if(kp%2, return([]));
  d=mfdim([1,kp],1);
  for(i=1,d, my(w=kp-12*i, a=-1, b=0); for(bb=0,w\6, if((w-6*bb)%4==0, a=(w-6*bb)/4; b=bb; break)); if(a<0, error("basis")); listput(B, D^i*E4^a*E6^b*P));
  Vec(B)};
co(H,m)=polcoef(H,m,'q);
\\ matrix of T_{p^2} on the basis; tries eps=+-1 for the middle term and checks stability
halfT(s,lam,p)={my(kp=lam+(s+1)/2, d=mfdim([1,kp],1), extra=6, M=p^2*(d+extra+1)+5, B=halfbasis(s,lam,M), res=[]);
  if(d==0, return([[;],0]));
  for(eps=-1,1, if(eps==0,next); my(T=matrix(d,d), ok=1);
    for(j=1,d, my(H=B[j], b=vector(d+extra));
      for(m=1,d+extra, my(n=24*m-s, v=co(H,(p^2*n+s)/24)+eps*kronecker((-1)^lam*n,p)*p^(lam-1)*co(H,m));
        if(n%(p^2)==0, v+=p^(2*lam-1)*co(H,(n/p^2+s)/24)); b[m]=v);
      \\ triangular solve
      my(c=vector(d), r=b);
      for(i=1,d, c[i]=r[i]; for(m=1,d+extra, r[m]-=c[i]*co(B[i],m)));
      if(r!=vector(d+extra), ok=0; break);
      T[,j]=c~);
    if(ok, res=[T,eps]; break));
  res};
\\ newform orbits of weight k, levels 1,2,3,6: list of [N, w2, w3, charpoly a_p (p=5), charpoly a_7, dim]
nfdata(k)={my(L=List());
  foreach([1,2,3,6],N, my(mf=mfinit([N,k],0)); if(mfdim(mf)==0,next);
    my(B=mfeigenbasis(mf), F=mffields(mf), al2=if(N%2==0,mfatkineigenvalues(mf,2),0), al3=if(N%3==0,mfatkineigenvalues(mf,3),0));
    for(i=1,#B, my(v=mfcoefs(B[i],7), K=F[i], cp5, cp7);
      cp5=if(poldegree(K)>1, charpoly(Mod(liftpol(v[6]),K)), 'x-v[6]);
      cp7=if(poldegree(K)>1, charpoly(Mod(liftpol(v[8]),K)), 'x-v[8]);
      listput(L,[N, if(N%2==0,al2[i][1],0), if(N%3==0,al3[i][1],0), cp5, cp7, poldegree(cp5)])));
  Vec(L)};
\\ find classes: which orbits (with twist c) have charpoly dividing charpoly(T_{p^2})
ident(s,lam)={my(r5=halfT(s,lam,5), r7=halfT(s,lam,7), d, nf, out=List());
  if(#r5==0||#r5[1]==0, return(0)); d=#r5[1];
  my(P5=charpoly(r5[1],'x), P7=charpoly(r7[1],'x)); nf=nfdata(2*lam);
  for(c5=-1,1, if(c5==0,next); for(c7=-1,1, if(c7==0,next);
    my(Q5=P5, Q7=P7, used=List(), tot=0);
    for(i=1,#nf, my(f5=subst(nf[i][4],'x,c5*'x), f7=subst(nf[i][5],'x,c7*'x));
      if(poldegree(f5)>0 && type(Q5/f5)=="t_POL" && type(Q7/f7)=="t_POL", Q5=Q5/f5; Q7=Q7/f7; tot+=nf[i][6]; listput(used,[nf[i][1],nf[i][2],nf[i][3],nf[i][6]])));
    if(tot==d, listput(out,[c5,c7,Vec(used)]))));
  [d, r5[2], r7[2], Vec(out)]};
