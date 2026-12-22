// Run with Node.js. These are floating-point regression checks, separate from Lean.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runInThisContext } from "node:vm";

function functionsIn(file, names, extra="") {
  const html = readFileSync(new URL(file,import.meta.url),"utf8");
  const core = html.split("<script>")[1].split("const el=id=>")[0];
  assert(core.startsWith('\n"use strict";'));
  return runInThisContext("(()=>{\n" + core + "\n" + extra + "\nreturn {" + names + "}})()", {timeout:3000});
}
function near(x,y,tol=1e-10) {
  assert.ok(Number.isFinite(x) && Math.abs(x-y)<tol, x + " vs " + y + ", tolerance " + tol);
}

// The trial matrices are those of the synthetic model, supplied to the residual
// test. The separate inverse below receives only a table of 42 probabilities.
const {simulate,decode,scheck}=functionsIn("ClocksLight.html","simulate,decode,scheck",`
function scheck(m,r,t,angle,logE=1e-14){
 const prob=simulate(m,r,t,angle);
 const U=prob.map(row=>row.slice(1).map(p=>(1+(Math.log(p)-Math.log(row[0]))/Math.PI)/2));
 const B=scale(-1,block(U,0,0)), A=block(U,0,3), D=scale(-1,block(U,3,0)), C=block(U,3,3);
 const M=tr(eye(3).map(e=>minus(mul(B,skew(e)),mul(skew(e),B)).flat()));
 const V=minus(D,A);
 const N=solve(mul(tr(M),M),tr(M)), L=solve(B,eye(3));
 const s=(1-maxNorm(minus(eye(3),mul(N,M))))/(2*maxNorm(N));
 const g=(1-maxNorm(minus(eye(3),mul(L,B))))/maxNorm(L);
 const a=m/r**3, b=a*(1+3*m/(r-3*m));
 const KT=diag([-a-b,b,a]), J=skew([0,Math.sqrt(a),0]);
 const Q=mul(expm(skew([0,angle*rad,0])),expm(skew([.59,.23,-.31])));
 const W=mul(mul(tr(Q),J),Q), K=mul(mul(tr(Q),KT),Q);
 const rw=maxNorm(minus(minus(mul(B,W),mul(W,B)),V));
 const rk=maxNorm(minus(mul(B,K),minus(minus(mul(A,W),mul(W,A)),C)));
 const cost=(eps)=>{
 let e=3*eps/Math.PI, ew=(rw+2*e*(1+maxNorm(W)))/(s-2*e);
 return (rk+2*(maxNorm(A)+e)*ew+e*(2*maxNorm(W)+1+maxNorm(K)))/(g-e);
 };
 return [r,t, Math.min(...prob.flat()),s,g,maxNorm(A),maxNorm(W),maxNorm(K),rw,rk,cost(logE)/a]
}
`);
const sample=[[5.9,1.45,8],[6,1.5,24],[6.1,1.47,70],[11.9,1.55,64],[12,1.6,38],[12.1,1.5,20]];
let sMin=Infinity,gMin=Infinity,spin=0,tide=0;
for (const [r,t,angle] of sample) {
  const table=simulate(1,r,t,angle), fit=decode(table);
  near(fit.mass,1,1e-6); near(fit.time,t,1e-6); near(fit.radius,r,1e-5);
  near(fit.q,1-3/r,1e-6); near(fit.a,1/r**3,1e-9);
  const [,,p,s,g,A,W,K,rW,rK,fraction]=scheck(1,r,t,angle,1e-13);
  assert.ok(p>0 && s>=0.000035 && g>=1.4 && A<=1.05 && W<=.15 && K<=.03);
  assert.ok(rW<=1e-14 && rK<=1e-14 && 2*fraction<=4e-5);
  sMin=Math.min(sMin,s);gMin=Math.min(gMin,g);
  spin=Math.max(spin,rW);tide=Math.max(tide,rK);
}
console.log("Six synthetic tables passed. Smallest margins and largest residuals", {sMin,gMin,spin,tide});

const {models,predictions,gate,shell,pi,tau,comparePair,readRatio,singlePair,twoRatios,bounds,ensemble,recover,cross,data,readout,testPair,distort,sparseBound}=
  functionsIn("OrbitSurvey.html","models,predictions,gate,shell,pi,tau,comparePair,readRatio,singlePair,twoRatios,bounds,ensemble,recover,cross,data,readout,testPair,distort,sparseBound");
let total=0,maxMiss=0,maxRefinement=0;
for(const [name,m] of Object.entries(models)){
  const halo=name==="halo",forecast=predictions(m);
  near(pi/(5*pi+4*Math.log(forecast.marker)),m.q/m.a,1e-8);
  near(forecast.angle,halo?35.26438968275:28.71051480359);
  near(forecast.gaps[0],halo?100.6604876504:33.0100929861);
  near(forecast.gaps[1],halo?52.29250460415:22.35506362785);
  near(pi*(1/forecast.gaps[1]-1/forecast.gaps[0]),Math.sqrt(forecast.v));
  near(Math.sqrt(forecast.gaps[0]*forecast.gaps[1])/(tau*Math.sin(forecast.angle*pi/180)),m.observer);
  for(let j=0;j<=1000;j++){
    const y=1/m.observer+(1/m.min-1/m.observer)*j/1000;
    near(m.b-y*y*m.F(y),m.K(y)*(y-1/m.photon)**2,1e-15);
    assert(m.D(y)>0 && m.F(y)>0);
  }
  for(const s of new Set([m.min,(m.max+m.min)/2,m.start,m.max])){
    for(const deg of [0,.1,12,44,85,135,180,206,278,344,359.9,360]){
      const d=deg*pi/180;
      for(const sign of [1,-1]){
        let previous=0, priorChance=0;
        const limit=forecast.gaps[sign===1?0:1];
        const rows=[];
        for(const n of [0,1,2,3,4,5,6,10]){
          const t=gate(m,s,d,n,sign);
          rows.push(t);total++;
          const {first,next,gap,chance,miss}=t;
          maxMiss=Math.max(maxMiss,miss);
          assert.ok(gap>0 && gap>=previous-1e-8 && gap<limit+1e-8);
          if(!halo) assert.ok(chance>=priorChance-1e-9);
          previous=gap;priorChance=chance;
          if(n>=3&&halo) assert.ok(sign===1 ? chance<.06 : chance>.98);
          if(n>=1&&!halo){
            const late=n>=3;
            assert.ok(sign===1?
              (chance>(late ? .965 : .905)&&chance<.978&&gap>(late?32.54:30.84)&&gap<33.03):
              (chance>(late ? .396 : .341)&&chance<.42&&gap>(late?22.09:20.97)&&gap<22.37));
          }
          if(n===0||n===3||n===6){
            const g=gate(m,s,d,n,sign,true,.4);
            maxRefinement=Math.max(maxRefinement,Math.abs(g.gap-gap));
            near(g.first.path[0][0],s);
            near(g.first.path.at(-1)[0],m.observer);
            near(g.first.path.at(-1)[1],first.bend);
            near(next.bend-first.bend,tau+sign*Math.sqrt(forecast.v)*gap);
          }
          if(n===10)near(gap,limit,1e-8);
        }
        if(sign===-1) {
          const phase=rows.at(-1).gap*Math.sqrt(forecast.v);
          assert.ok(phase>0 && phase<pi);
          const before=gate(m,s,d,3,1).gap*Math.sqrt(forecast.v);
          assert.ok(before<pi*phase/(pi-phase)+1e-9);
        }
      }
    }
  }
}
assert.ok(maxMiss<1e-8 && maxRefinement<1e-8);
console.log("Finite light intervals passed",{total,maxMiss,maxRefinement});
for(let n=0;n<=50;n++){
  const R=1.95+n/1000;
  near(shell(R,R).f,0);
  let last=R;
  for(let j=0;j<=1000;j++){
    const r=R+(3.5-R)*j/1000;
    const {f,H,mass,rho}=shell(R,r);
    assert.ok(mass>=last-1e-11 && rho>=-1e-11 && f>=-1e-11 && H>=-1e-11);
    last=mass;
    if(r>=2.75){near(f,1-2/r);near(H,f);near(mass,2)}
  }
}
console.log("All 51 inner-radius settings passed.");

// Extra finite tests and a numerical approach to the one-axis inverse.
let earlier=0,cases=0,largestMeanError=0;
for (const [name,m] of Object.entries(models)){
  const halo=name==="halo",mu=Math.sqrt(m.b/m.a);
  for (const s of [m.min,(m.min+m.max)/2,m.max]){
    const one=comparePair(m,s,tau,0,-1),ten=comparePair(m,s,tau,9,-1);
    const decision=twoRatios(one.ratio,ten.ratio);
    assert.equal(decision.pass,halo);
    for(const scale of [.01,1,100]){
      near(readRatio((scale*one.shift)/(scale*one.ref)),decision.a);
      near(readRatio((scale*ten.shift)/(scale*ten.ref)),decision.b);
    }
    const raw=readout(m,s,10);
    for(const [i,pair] of raw.entries()){
      const {phase,strength}=singlePair(pair);
      near(phase,Math.sqrt(m.a/m.q)*gate(m,s,tau,i,-1).gap,1e-9);
      near(strength,m.a/m.q,1e-13);
      if(i===0||i===9) near(pair.shift/pair.ref,i===0?one.ratio:ten.ratio,1e-11);
      const {lo,hi}=bounds(raw.slice(0,i+1));
      assert.ok(lo<mu+1e-10&&hi>mu-1e-10);
    }
    for (let j=1;j<10;j++) {
      const {upper,lower}=sparseBound(raw[0],raw[j],j);
      assert.ok(lower<mu+1e-9 && mu<upper+1e-9);
    }
    const earlyInput=comparePair(m,s,tau,3,-1);
    for(const e of [0,.0003]){
      for(const s1 of [-e,0,e]) for(const s2 of [-e,0,e]){
        const r0=distort(one,s1).ratio, r3=distort(earlyInput,s2).ratio;
        const quick=testPair(r0,r3,3,e);
        assert.equal(quick.pass,halo);
      }
    }
    if(halo&&s===6){
      const {x,y}=bounds(raw.slice(0,4));
      assert.ok(x>=3/16&&y<=.908&&readRatio(raw[1].shift/raw[1].ref)>=1.5);
    }
    for (const d of [0,1.3,pi,4.1,tau]){
      const early=comparePair(m,s,d,2,-1),after=comparePair(m,s,d,0,1);
      if(early.ratio<Math.exp(-tau)) assert.ok(after.ratio<Math.exp(-pi));
      if(!halo) {
        assert.ok(early.ratio*Math.exp(.08)<Math.exp(-tau-.08));
        assert.ok(after.ratio*Math.exp(.08)<Math.exp(-pi+.08));
      }
      for (const n of [3,4,6,9,15]){
        const a=comparePair(m,s,d,n,1),b=comparePair(m,s,d,n,-1);
        if(halo){
          assert.ok(a.ratio/b.ratio>391 && a.ref<.06 && b.ref>.98);
          assert.ok(distort(a,-.0003).ratio>390*distort(b,.0003).ratio);
        }
        earlier++;
      }
      for(const n of [9,10,15]){
        const plus=comparePair(m,s,d,n,1),minus=comparePair(m,s,d,n,-1);
        if(decision.pass){
          assert.ok(plus.ratio>Math.exp(.9*pi)&&minus.ratio<Math.exp(-pi));
          assert.ok(plus.ratio>391*minus.ratio&&plus.ref<.06&&minus.ref>.98);
          assert.ok(mu>3.099&&mu<3.2);
        }
        cases++;
      }
    }
    let previous=Infinity;
    for(const h of [1,.2,.01]){
      const list=ensemble(m,s,h),decoded=recover(list);
      const r=m.observer,f=m.F(1/r),W=f/m.b,H=f*m.D(1/r);
      const sorted=list.map(data).sort((x,y)=>y.slope-x.slope);
      assert.ok(cross(sorted[1],sorted[2])<r*r&&r*r<cross(sorted[2],sorted[3]));
      near(decoded.r,recover([...list].reverse()).r);
      near(decoded.H,recover([list[4],list[2],list[0],list[3],list[1]]).H);
      const error=Math.abs(H-decoded.H);
      assert.ok(error<previous);
      previous=error;
      if(h===.01){
        near(decoded.r,r,3e-6); near(decoded.W,W,4e-5);
        near(decoded.H,H,2e-6);near(decoded.angle,predictions(m).angle,1e-5);
        largestMeanError=Math.max(error,largestMeanError);
      }
    }
    // Independent check on the deficit, integrating the finite critical action
    // in reciprocal radius and splitting the interval at the photon circle.
    const f=y=>1/(Math.sqrt(m.b*m.D(y))*(1+Math.abs(y-1/m.photon)*Math.sqrt(m.K(y)/m.b)));
    function integrateRate(a,b){
      let total=0;
      for(let j=0;j<4096;j++){
        const l=a+(b-a)*j/4096,h=a+(b-a)*(j+1)/4096;
        total+=(f(l)+4*f((l+h)/2)+f(h))*(h-l)/6;
      }
      return total;
    }
    near(data(raw).total,integrateRate(1/m.observer,1/m.photon)+integrateRate(1/m.photon,1/s),2e-8);
  }
}
console.log("Two pairs, critical action, finite bounds and five receivers passed.",{cases,earlier,largestMeanError});

// Compare the three-station finite inequalities to independent model values.
// The input consists of twelve probabilities. Deliberately permute the stations.
const {takeThree,threeReport,projectThree,rateBand,rawReport,fixedThree,rejects} =
  functionsIn("OrbitSurvey.html","takeThree,threeReport,projectThree,rateBand,rawReport,fixedThree,rejects");
const reference={angle:predictions(models.halo).angle,r:models.halo.observer,W:160};
function checkForecast(res){
  for(const id of ["r","angle","W"]){
    const [l,h]=res[id];assert.ok(l<reference[id]&&reference[id]<h,[id,l,h]);
  }
}
for(const t of fixedThree){
  assert.ok(rejects(t,32,1)>0 && rejects(t,32,t.l)>0);
  assert.ok(t.u>((1-t.lo)/t.lo)**2);
}
checkForecast(projectThree(fixedThree));
let good=0,unresolved=0;
for(const s of [6,6.5,7.99]){
  for(const h of [.1,.2,.3,.5,.75,1,1.5,2]){
    for(const j of [3,5,9,16,24,32,48]){
      const set=takeThree(s,h,j);
      assert.equal(set.flat(2).length,12);
      for(const eps of [0,1e-9,1e-8,3e-8,1e-7,1e-6,3e-6,1e-5]){
        const {report}=threeReport(set,j,eps,false);
        const flip=threeReport([...set].reverse(),j,eps,false);
        assert.deepEqual(flip.report,report);
        if(report){good++;checkForecast(report)} else unresolved++;
        const fixed=threeReport(set,j,eps,true).report;
        if(fixed)checkForecast(fixed);
        if(j===32&&h===.5&&eps===0)assert.ok(fixed);
        if(j!==32||h!==.5)assert.ok(!fixed);
        const skewed=set.map((p,i)=>p.map((q,k)=>q.map((r,d)=>r*Math.exp(((i+k+d)%2?1:-1)*eps))));
        for(let i=0;i<set.length;i++){
          const t=rawReport(skewed[i],eps);
          if(t){
            const exact=rawReport(set[i],0);
            assert.ok(t.x<=exact.first&&t.lo<=exact.late&&exact.late<=t.hi);
            assert.ok(t.Z<=exact.z&&exact.z<=t.H);
            const q=rateBand(t,j);
            if(q){
              const r=20+[1,-1,0][i]*h;
              const v=r*(r+4)**2/1152;
              assert.ok(q.l<v&&v<q.u);
            }
          }
        }
        const other=threeReport(skewed,j,eps,false).report;
        if(other)checkForecast(other);
      }
    }
  }
}
const canonical=takeThree(6,.5,32);
assert.ok(threeReport(canonical,32,1e-8,true).report);
assert.equal(threeReport(canonical,32,1e-5,true).report,null);
const displayed=canonical.map(station=>station.map(pair=>pair.map(v=>Number(v.toFixed(11)))));
assert.ok(threeReport(displayed,32,1e-8,true).report);
assert.ok(good>0&&unresolved>0);
console.log("Three-station cases passed.",{good,unresolved});

// Quantum feedback: the simulated returns must obey every proved inequality the viewer applies.
{
  const {gaps,region,intervals,coupling,verdict,matterReturn}=
    functionsIn("QuantumFeedback.html","gaps,region,intervals,coupling,verdict,matterReturn");
  const flat=gaps(0,0);
  near(flat.R0,5,1e-12); near(flat.K,75,1e-10); near(flat.D2,0,1e-12); near(flat.D3,0,1e-12);
  near(matterReturn(20/9),601/625,1e-14);
  assert.ok(Number.isNaN(verdict(flat.D2,flat.D3).r));
  const bent=gaps(0,0.1);
  near(bent.D2,-0.004745,1e-6); near(bent.D3,-0.029255,1e-6); near(bent.K,75.5637,1e-4);
  const inside=(poly,L,k)=>{
    let s=0;
    for(let i=0;i<poly.length;i++){
      const P=poly[i],Q=poly[(i+1)%poly.length],c=(Q[0]-P[0])*(k-P[1])-(Q[1]-P[1])*(L-P[0]);
      if(Math.abs(c)<1e-15)continue;
      if(s===0)s=Math.sign(c);else if(Math.sign(c)!==s)return false;
    }
    return true;
  };
  let checked=0,signs=0,vacua=0,worst=0;
  for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++){
    const L=i/120,k=j/12;
    if(k===0&&L===0)continue;
    const g=gaps(L,k),v=verdict(g.D2,g.D3);
    worst=Math.max(worst,Math.abs(matterReturn(g.T2)-601/625));
    assert.ok(Math.abs(matterReturn(g.T2)-601/625)<=7/1250);
    if(v.sign!==null){assert.equal(v.sign,Math.sign(k));signs++;}
    if(v.vac){assert.notEqual(L,0);vacua++;}
    if(v.vsign!==null)assert.equal(v.vsign,Math.sign(L));
    if(L===0&&k!==0)assert.ok(6<v.r&&v.r<32/5);
    const own=region(g.D2,g.D3).filter(({q})=>(q[0]>0?L>=0:L<=0)&&(q[1]>0?k>0:k<0));
    if(k===0)continue;
    // With Λ = 0 both vacuum-sign cases apply.
    assert.equal(own.length,L===0?2:1);
    for(const {q,poly} of own){
      assert.ok(inside(poly,L,k));
      const iv=intervals(g.D2,g.D3,q),c=coupling(q,poly);
      assert.ok(iv.L[0]<L&&L<iv.L[1]&&iv.k[0]<k&&k<iv.k[1]);
      assert.ok(c[0]<=g.K&&g.K<=c[1]);
      checked++;
    }
  }
  assert.ok(signs>0&&vacua>0);
  // The later test of probe_later_curved_margin: whenever it gives a verdict, the verdict holds.
  const {integrate,later}=functionsIn("QuantumFeedback.html","integrate,later");
  near(integrate(5,0,0,5/3,3000)[0],140/9,1e-9);
  let fired=0;
  for(let i=-12;i<=12;i++)for(let j=-12;j<=12;j++){
    const L=i/3000,k=j/60,g=gaps(L,k),r4=matterReturn(g.T2),T5=integrate(g.R0,L,k,5/3,3000)[0];
    const lv=later(r4,T5,matterReturn(T5));
    if(lv.sign===1){assert.ok(L>0||k<0);fired++;}
    if(lv.sign===-1){assert.ok(L<0||k>0);fired++;}
  }
  assert.ok(fired>0);
  console.log("Quantum feedback cases passed.",{checked,signs,vacua,worst,later:fired});
}
