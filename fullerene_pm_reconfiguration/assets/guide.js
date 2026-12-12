// Gemini 4 Neon, GPT 6.3 Astra and Igniz
// December 12, 2026
'use strict';
const cn = document.documentElement.lang.startsWith('zh');
const tr = (en,zh) => cn ? zh : en;
const get = id => document.getElementById(id);
const width = get('width'), lengthInput = get('length');
let picked = new Set();
function paint() {
  const p=+width.value, k=+lengthInput.value, q=2*picked.size;
  const phi=p-q;
  const intra = q===0 ? 0 : p===5 ? (q===2 && k>=4 ? 14 : 8) :
      q===2 ? (k>=5 ? 18 : 8) : 12;
  get('lengthNow').textContent=k;
  get('order').textContent=2*p*k;
  get('cross').textContent=4*k;
  get('global').textContent=p===6?Math.max(12,4*k):4*k;
  get('flux').textContent=phi;
  get('q').textContent=q;
  get('intra').textContent=intra;
  for (let j=0;j<3;j++) {
    const button=get('b'+j);
    button.hidden=j>=Math.floor(p/2);
    button.setAttribute('aria-pressed',picked.has(j));
  }
  const x=i=>60+i*380/(p-1), y=r=>55+r*306/(2*k-1);
  let bg='',strokes='',nodes='';
  const line=(a,b,c,d,kind)=>'<line x1="'+a+'" y1="'+b+'" x2="'+c+'" y2="'+d+'" class="'+kind+'"/>';
  const txt=(a,b,v)=>'<text x="'+a+'" y="'+b+'">'+v+'</text>';
  const active=i=>picked.has(Math.floor(i/2));
  const wrap=(r,t)=>{
    let mid=(y(r)+y(t))/2;
    bg+=line(33,mid,x(0),y(r),'faint')+line(x(p-1),y(t),467,mid,'faint');
  };
  for (let r=0;r<2*k;r+=2) {
    let mid=(y(r)+y(r+1))/2;
    bg+=line(37,mid,463,mid,'cut')+txt(18,mid+5,1+r/2)+txt(483,mid+5,phi);
  }
  for(let i=0;i<p;i++){
    nodes+=txt(x(i),30,i);
    for(let r=0;r<2*k;r++){
      nodes+='<circle cx="'+x(i)+'" cy="'+y(r)+'" r="'+(k>5?4:5.5)+'"/>';
      if(r===2*k-1)continue;
      const kind = r%2===0 ? (!active(i)?'kept':'faint') : (active(i)?'new':'faint');
      strokes+=line(x(i),y(r),x(i),y(r+1),kind);
      if(r%2 && i>0) bg+=line(x(i),y(r),x(i-1),y(r+1),'faint');
      if(r%2 && i===0)wrap(r,r+1);
    }
    if(i<p-1)for(const r of [0,2*k-1])
      strokes+=line(x(i),y(r),x(i+1),y(r),i%2===0&&active(i)?'new':'faint');
  }
  wrap(0,0);wrap(2*k-1,2*k-1);
  get('tube').innerHTML=bg+strokes+nodes+txt(483,30,'Φ');
  get('tube').setAttribute('aria-label',tr('Tube with ','纳米管的列数为 ')+p+tr(' columns, ','，截面数为 ')+k+tr(' cuts. Selected edges per cut: ','，每个截面选中的边数为 ')+phi);
  get('formula').textContent='Φ = '+p+' − 2 × '+picked.size+' = '+phi;
}
for(let j=0;j<3;j++)get('b'+j).onclick=()=>{
  if(picked.has(j))picked.delete(j);else picked.add(j);
  paint();
};
width.onchange=()=>{picked.clear();paint()};
lengthInput.oninput=paint;
get('reset').onclick=()=>{width.value=5;lengthInput.value=3;picked.clear();paint()};
paint();

let running=false;
get('play').onclick=()=>{
  running=!running;
  get('movie').src='assets/flip.'+(running?'gif':'png');
  get('play').textContent=running?tr('Stop animation','停止动画'):tr('Play animation','播放翻转');
  get('play').setAttribute('aria-pressed',running);
};

// Enumerate the 24-vertex graph in the browser. Use edge lists, with
// adjacency on changed edges tested by an explicit graph traversal.
function c24() {
  const adj=Array.from({length:24},()=>[]), edges=[], cut=new Set();
  function edge(a,b){
    const i=edges.push([a,b])-1;
    adj[a].push([b,i]);adj[b].push([a,i]);
    return i;
  }
  for(let i=0;i<6;i++){
    edge(i,(i+1)%6);edge(18+i,18+(i+1)%6);
    cut.add(edge(i,6+2*i));edge(7+2*i,18+i);
  }
  for(let i=0;i<12;i++)edge(6+i,6+(i+1)%12);
  const states=[];
  function visit(free,taken){
    if(!free){states.push({set:new Set(taken),flux:taken.filter(i=>cut.has(i)).length});return}
    let v=0;while(!(free & (1<<v)))v++;
    for(const [w,e] of adj[v])if(free & (1<<w))
      visit(free ^ (1<<v) ^ (1<<w),taken.concat(e));
  }
  visit((1<<24)-1,[]);
  const moves=[];
  states.forEach(({set:a,flux:f},i)=>{
    for(let j=0;j<i;j++){
      const b=states[j].set;
      const diff=edges.filter((_,t)=>a.has(t)!==b.has(t));
      if(diff.length>12)continue;
      const seen=new Set([diff[0][0]]);
      let last=0;
      while(last<seen.size){
        last=seen.size;
        for(const [x,y] of diff)if(seen.has(x)||seen.has(y)){seen.add(x);seen.add(y)}
      }
      if(seen.size===diff.length)moves.push([i,j,diff.length,f===states[j].flux]);
    }
  });
  function draw(){
    const L=+get('bound').value, within=get('within').checked;
    const p=states.map((_,i)=>i);
    function root(i){while(p[i]!==i)i=p[i];return i}
    for(const [i,j,d,same] of moves)if(d<=L&&(same||!within))p[root(i)]=root(j);
    const by=new Map();
    states.forEach((a,i)=>{
      const j=root(i);if(!by.has(j))by.set(j,[]);
      by.get(j).push(a.flux);
    });
    const groups=Array.from(by.values()).sort((a,b)=>b.length-a.length);
    const tone=['#a64319','#086d64','#444e88','#8c6426'];
    get('boundNow').textContent=L;
    get('components').textContent=groups.length;
    get('largest').textContent=groups[0].length;
    get('alone').textContent=groups.filter(g=>g.length===1).length;
    get('tiles').innerHTML=groups.map(g=>'<span class="group">'+
      g.sort((a,b)=>a-b).map(f=>'<span class="dot" style="background:'+tone[f/2]+'">'+f+'</span>').join('')+'</span>').join('');
    get('sizes').textContent=Array.from(new Set(groups.map(g=>g.length)))
      .map(size=>groups.filter(g=>g.length===size).length+' × '+size).join('  +  ');
  }
  get('bound').oninput=draw;
  get('within').onchange=draw;
  draw();
}
c24();
