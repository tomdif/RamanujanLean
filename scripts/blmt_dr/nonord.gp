default(nbthreads,1);
\\ for weights w, levels N in {1,2,3,6}: newforms, AL eigenvalues, primes ell<=L with ell | Norm(a_ell)
L = 200;
for(w = 6, 14, if(w%2, next); foreach([1,2,3,6], N, mf = mfinit([N,w],0); if(mfdim(mf)==0, next); L1 = mfeigenbasis(mf); \
  for(i=1,#L1, f=L1[i]; co = mfcoefs(f, L); \
    al = vector(2); \
    if(N%2==0, al[1] = co[3]); if(N%3==0, al[2]= co[4]); \
    bad = []; forprime(p=5, L, if(N%p==0, next); a = co[p+1]; if(type(a)=="t_POLMOD", a = norm(a)); if(a % p == 0, bad = concat(bad,p))); \
    print("w=",w," N=",N," a2=",al[1]," a3=",al[2]," field_deg=",poldegree(mffields(mf)[i])," nonord<=",L,": ",bad))));
