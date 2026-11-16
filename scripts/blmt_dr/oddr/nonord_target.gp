\\ For r with nonempty target class: primes ell in [r+6, L] with ell | Norm(a_ell(G)) for G in target class (weight r+5).
default(nbthreads,1); default(parisizemax, 800000000);
L=10000;
scan(r)={my(K=r+5, N=if(r%3,6,2), m=if(r%3,r,r/3), mf=mfinit([N,K],0), B=mfeigenbasis(mf), al2=mfatkineigenvalues(mf,2), al3=if(N==6,mfatkineigenvalues(mf,3),0), F=mffields(mf));
  for(i=1,#B, my(w2=al2[i][1], w3=if(N==6,al3[i][1],0));
    if(!(w2==-kronecker(8,m) && (N==2 || w3==-kronecker(12,r))), next);
    my(c=mfcoefs(B[i],L), bad=List());
    forprime(p=r+6, L, my(a=c[p+1]); if(type(a)=="t_POLMOD", a=norm(a)); if(a%p==0, listput(bad,p)));
    print("r=",r," weight ",K," level ",N," target newform ",i," field ",F[i]," coeffs ",c[2..6]," nonordinary ell in [",r+6,",",L,"]: ",Vec(bad)));}
foreach([9,13,15,17,19,21,23], r, scan(r));
