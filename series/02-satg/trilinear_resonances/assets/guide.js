// SATG 02-A1 · KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const tau = 2*Math.PI, I = [6,7,8,9,10], F = Array.from({length:10},(_,i)=>i+1);
  const powers = F.map(t=>2**(t-1)%11);
  const position = n => powers.indexOf(n);
  const unit = t => [Math.cos(t),Math.sin(t)];
  const norm2 = ([x,y]) => x*x+y*y;
  const add = ([x,y],[u,v]) => [x+u,y+v];
  const sum = terms => terms.reduce(add,[0,0]);
  const near = (x,d=3) => (Math.abs(x)<0.5*10**(-d)?0:x).toFixed(d);
  const svg = (tag,attrs,text='') =>
    '<'+tag+' '+Object.entries(attrs).map(([k,v])=>k+'="'+v+'"').join(' ')+'>'+text+'</'+tag+'>';
  const line = (x1,y1,x2,y2,stroke,w=1) => svg('line',{x1,y1,x2,y2,stroke,'stroke-width':w,'stroke-linecap':'round'});
  const circle = (cx,cy,r,fill,stroke='none',w=1) => svg('circle',{cx,cy,r,fill,stroke,'stroke-width':w});
  const label = (x,y,s,fill,size=16) => svg('text',{x,y,fill,'font-family':'system-ui,sans-serif',
    'font-size':size,'dominant-baseline':'central','text-anchor':'middle'},s);
  const dark='#102734', teal='#087369', grey='#b9cacb', mint='#65e0c5', gold='#ffd180';
  const point = (r,t) => [195+r*Math.cos(t),170-r*Math.sin(t)];
  let wheel = '';
  for(const r of [56,87,118,143]) wheel+=circle(195,170,r,'none','#385563');
  for(let k=0;k<50;k++) {
    const t=tau*k/50;
    wheel+=line(...point(137,t),...point(142,t),'#56737c',1.4);
  }
  powers.forEach((n,k)=>{
    const angle=tau*k/10, c=I.includes(n)?mint:'#93acb3';
    wheel+=line(...point(56,angle),...point(117,angle),c,1.3);
    wheel+=circle(...point(118,angle),I.includes(n)?7:4,c);
    wheel+=label(...point(162,angle),n,c,19);
  });
  wheel+=label(195,168,'χ₁',gold,34);
  $('wheel').innerHTML=wheel;

  function phaseFigure() {
    const turns=+$('phase').value/360;
    const rows=[1,1,+$('third').value];
    const angles=rows.map((j,i)=>I.map(n=>tau*((i===0?turns:i===1?0.25:0.5)-j*position(n)/10)));
    const coefficient=(a,j)=>Math.sqrt(norm2(sum(a.map((v,k)=>unit(v+tau*j*position(I[k])/10)))))/5;
    const errors=F.slice(0,9).map(j=>Math.max(...angles.map(a=>Math.max(0,2-2*coefficient(a,j)))));
    const colors=[teal,'#a24027','#41589c'];
    let diagram='';
    I.forEach((n,k)=>{diagram+=label(95+k*90,23,'n = '+n,dark,18);});
    angles.forEach((a,i)=>{
      const y=76+85*i, color=colors[i];
      diagram+=label(33,y,'uvw'[i],color,24);
      a.forEach((v,k)=>{
        const x=95+k*90, dx=Math.cos(v),dy=-Math.sin(v);
        diagram+=circle(x,y,31,'white','#c1d2d1',1.4);
        diagram+=line(x-28,y,x+28,y,'#d9e5e3')+line(x,y-28,x,y+28,'#d9e5e3');
        diagram+=line(x,y,x+28*dx,y+28*dy,color,3)+circle(x+28*dx,y+28*dy,4.5,color);
      });
    });
    $('vectors').innerHTML=diagram;
    $('angle').textContent=$('phase').value+'°';
    $('uMatch').textContent=near(coefficient(angles[0],1));
    $('wMatch').textContent=near(coefficient(angles[2],1));
    $('defect').textContent=near(Math.min(...errors));
  }
  $('phase').addEventListener('input',phaseFigure);
  $('third').addEventListener('change',phaseFigure);
  $('reset').onclick=()=>{ $('phase').value='0'; $('third').value='1'; phaseFigure(); };
  phaseFigure();

  // Positive additive phase. Direct sums for the 25 products at each frequency.
  function energyFigure() {
    const j=+$('weights').value, h=+$('h').value;
    const B=y=>sum(I.flatMap(m=>I.map(k=>unit(tau*((m*k*y%11)/11-j*(position(m)+position(k))/10)))));
    const energy=F.map(y=>norm2(B(y)));
    const active=I.map(n=>n*h%11).sort((a,b)=>a-b);
    const total=energy.reduce((s,v)=>s+v,0), local=active.reduce((s,y)=>s+energy[y-1],0);
    const cap=j===1?200:40;
    let bars='';
    for(let i=0;i<=4;i++) {
      const y=244-55*i;
      bars+=line(50,y,638,y,'#c9d9d7')+label(25,y,cap*i/4,dark,17);
    }
    F.forEach((n,i)=>{
      const x=80+58*i, height=energy[i]*220/cap, on=active.includes(n);
      bars+=svg('rect',{x:x-19,y:244-height,width:38,height,rx:4,fill:on?teal:grey},
        svg('title',{},'y = '+n+', |B(y)|² = '+near(energy[i])));
      bars+=label(x,265,n,on?teal:dark,18);
      if(on) bars+=circle(x,283,3.3,teal);
    });
    $('bars').innerHTML=bars;
    $('hValue').textContent=h;
    $('residues').textContent='{'+active.join(', ')+'}';
    $('local').textContent=near(local,2);
    $('average').textContent=near(total/2,2);
    $('centred').textContent=near(10*local/3125-total/625,4);
    $('raw').innerHTML=F.map((y,i)=>'<tr><td>'+y+'</td><td>'+near(energy[i],5)+'</td><td>'+(active.includes(y)?'✓':'—')+'</td></tr>').join('');
  }
  $('weights').addEventListener('change',energyFigure);
  $('h').addEventListener('input',energyFigure);
  $('next').onclick=()=>{ $('h').value=String(+$('h').value%10+1); energyFigure(); };
  energyFigure();

  const play=$('play'), movie=$('movie');
  play.onclick=()=>{
    const running=play.getAttribute('aria-pressed')!=='true';
    movie.src=running?'assets/windows.gif':'assets/windows.png';
    play.setAttribute('aria-pressed',String(running));
    play.textContent=running?play.dataset.stop:play.dataset.start;
  };
})();
