import ParityTunneling.WidthPatch

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Locate the three cuts and the two ring words of a certified window in
the independent physical edge labels of a complete nanotube. -/
namespace ParityTunneling.WidthRows
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open PhysicalMoves WidthPatch
abbrev Row := Word × Word
abbrev Valid (w L : Nat) (accept : Word → Bool) := {x // x∈closedCodes w L accept}
abbrev Proper (w L : Nat) (accept : Word → Bool) := {g // IsProper w L accept g}
noncomputable def physical {w L accept} (x : Valid w L accept) : Proper w L accept :=
  ⟨(GraphRows.sound w L accept x.property).choose,(GraphRows.sound w L accept x.property).choose_spec.2⟩
theorem decoded {w L accept} (x : Valid w L accept) : decode L x.val=some (physical x).val :=
  (GraphRows.sound w L accept x.property).choose_spec.1
private def circuit (w : Nat) (t : Tile) := t.edgeColors.drop (2*w)
private def bottom (w : Nat) (p : Pair) := (p.1.edgeColors.drop w).take w
private def middle (w : Nat) (v : Word) (p : Pair) : List Row := [(p.1.upper,(circuit w) p.2),(v,(circuit w) p.1)]

structure Layout (w : Nat) (d : Nat) (p q : Pair) (x y : EdgeColoring) : Prop where
  data : ∃ (north south : List Row) (top : Row) (v : Word),
    north.length=d ∧ top.1=p.2.upper ∧ top.1=q.2.upper ∧ v=(bottom w) p ∧ v=(bottom w) q ∧
    (rows x.cap).reverse=north ++ top::(middle w) v p ++ south ∧
    (rows y.cap).reverse=north ++ top::(middle w) v q ++ south ∧ x.south=y.south

private theorem lower_word {w v f t} (allowed : w=5 ∨ w=6) (width : v.length=w) (ht : t∈beltTiles f v) :
    (t.edgeColors.drop w).take w=v := by
  have tst : ∀ a : Bool, (words w).all (fun u => (beltTiles a u).all
      (fun z => decide ((z.edgeColors.drop w).take w=u)))=true := by rcases allowed with rfl|rfl <;> native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (tst f) v ((mem_words _ _).mpr width)) t ht)
private theorem mem_step {n v p xs} (h : p::xs∈codes (n+1) v) :
    p∈beltTiles (n%2==0) v ∧ xs∈codes n p.upper := by
  simpa [codes,List.mem_flatMap,List.mem_map] using h

private theorem last_row (g : CapEdges) : ∃ ns last, (rows g).reverse=ns++[last] ∧ last.1=g.boundary := by
  cases g with
  | north u e => exact ⟨[],(u,e),rfl,rfl⟩
  | belt g u e => exact ⟨_,(u,e),List.reverse_cons,rfl⟩

private theorem cap_layout {w : Nat} (allowed : w=5 ∨ w=6) (pre : Code) (n : Nat) {v : Word} {p q : Pair} {xs : Code} {g h : CapEdges}
    (width : v.length=w) (upper : p.2.upper=q.2.upper)
    (cx : pre++p.1::p.2::xs∈codes (pre.length+(2*n+2)) v)
    (cy : pre++q.1::q.2::xs∈codes (pre.length+(2*n+2)) v)
    (dx : decodeCap (pre.length+(2*n+2)) v (pre++p.1::p.2::xs)=some g)
    (dy : decodeCap (pre.length+(2*n+2)) v (pre++q.1::q.2::xs)=some h) :
    ∃ (north south : List Row) (top : Row) (u : Word), north.length=2*n ∧ top.1=p.2.upper ∧
      top.1=q.2.upper ∧ u=(bottom w) p ∧ u=(bottom w) q ∧ (rows g).reverse=north++top::(middle w) u p++south ∧
      (rows h).reverse=north++top::(middle w) u q++south := by
  induction pre generalizing v g h with
  | nil =>
    simp only [List.length_nil,List.nil_append,Nat.zero_add] at cx cy dx dy
    obtain ⟨lp,lpTail⟩ := mem_step cx
    obtain ⟨lq,lqTail⟩ := mem_step cy
    obtain ⟨hp,tail⟩ := mem_step lpTail
    obtain ⟨hq,_⟩ := mem_step lqTail
    have lpw := (belt_local lp).1.trans width
    have lqw := (belt_local lq).1.trans width
    have hpw := (belt_local hp).1.trans lpw
    have hqw : q.2.upper.length=w := by rwa [← upper]
    obtain ⟨a,dec,proper,boundary⟩ := cap_sound w (2*n) hpw tail
    have dec' : decodeCap (2*n) q.2.upper xs=some a := upper ▸ dec
    simp only [decodeCap,dec,dec',Option.map_some,Option.some.injEq,width,lpw,lqw,hpw,hqw] at dx dy
    subst g; subst h
    obtain ⟨north,top,last,front⟩ := last_row a
    have ln := rows_length proper
    have ex := congrArg List.length last
    simp only [List.length_reverse,List.length_append,List.length_cons,List.length_nil] at ex
    refine ⟨north,[],top,v,by omega,front.trans boundary,(front.trans boundary).trans upper,
      (lower_word allowed width lp).symm,(lower_word allowed width lq).symm,?_,?_⟩ <;>
      simp [rows,last,middle,circuit,ringEdges,List.append_assoc,Nat.two_mul,lpw,lqw,hpw,hqw,width]
  | cons b pre ih =>
    have nstep : (b::pre).length+(2*n+2)=(pre.length+(2*n+2))+1 := by simp; omega
    rw [nstep] at cx cy dx dy
    obtain ⟨hb,tailX⟩ := mem_step cx
    obtain ⟨_,tailY⟩ := mem_step cy
    have bw := (belt_local hb).1.trans width
    cases ex : decodeCap (pre.length+(2*n+2)) b.upper (pre++p.1::p.2::xs) with
    | none => simp [List.cons_append,decodeCap,ex] at dx
    | some g' =>
      cases ey : decodeCap (pre.length+(2*n+2)) b.upper (pre++q.1::q.2::xs) with
      | none => simp [List.cons_append,decodeCap,ey] at dy
      | some h' =>
        simp only [List.cons_append,decodeCap,ex,ey,Option.map_some,Option.some.injEq] at dx dy
        subst g; subst h
        obtain ⟨north,south,top,u,len,upperP,upperQ,lowP,lowQ,picX,picY⟩ := ih bw tailX tailY ex ey
        refine ⟨north,south++[(v,ringEdges (b.upper.length+v.length) b)],top,u,len,upperP,upperQ,lowP,lowQ,?_,?_⟩ <;>
          simp only [rows,List.reverse_cons,picX,picY,List.append_assoc]

theorem closed_layout {w : Nat} {accept : Word → Bool} (allowed : w=5 ∨ w=6) (pre : Code) (n : Nat) {L : Nat} {p q : Pair} {xs : Code}
    (x y : Valid w L accept) (hp : pre≠[]) (depth : L=pre.length-1+(2*n+2))
    (cx : x.val=pre++p.1::p.2::xs) (cy : y.val=pre++q.1::q.2::xs) (upper : p.2.upper=q.2.upper) :
    (Layout w) (2*n) p q (physical x).val (physical y).val := by
  cases pre with
  | nil => contradiction
  | cons b pre =>
    have dep : L=pre.length+(2*n+2) := by simpa using depth
    have hx := x.property
    have hy := y.property
    rw [cx] at hx
    rw [cy] at hy
    have take {t U} (h : b::t∈closedCodes w L U) : b∈ends w U ∧ t∈codes L b.upper := by
      obtain ⟨u,hu,part⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,con⟩ := List.mem_map.mp part
      obtain ⟨rfl,rfl⟩ := List.cons.inj con
      exact ⟨hu,hr⟩
    obtain ⟨hb,tailX⟩ := take hx
    obtain ⟨_,tailY⟩ := take hy
    have dx := decoded x
    have dy := decoded y
    rw [cx] at dx
    rw [cy] at dy
    cases ex : decodeCap L b.upper (pre++p.1::p.2::xs) with
    | none => simp [List.cons_append,decode,ex] at dx
    | some g =>
      cases ey : decodeCap L b.upper (pre++q.1::q.2::xs) with
      | none => simp [List.cons_append,decode,ey] at dy
      | some h =>
        simp only [List.cons_append,decode,ex,ey,Option.map_some,Option.some.injEq] at dx dy
        obtain ⟨north,south,top,u,len,a,b',c,d,picX,picY⟩ :=
          cap_layout allowed pre n (ends_good hb).1 upper (dep ▸ tailX) (dep ▸ tailY) (dep ▸ ex) (dep ▸ ey)
        exact ⟨north,south,top,u,len,a,b',c,d,by rw [← dx]; exact picX,
          by rw [← dy]; exact picY,by rw [← dx,← dy]⟩

private theorem after (head tail : List Word) (d : Nat) (len : head.length=d) (r j : Nat) :
    entry (head++tail) (d+r) j=entry tail r j := by
  unfold entry
  rw [List.getElem?_append_right (by omega : head.length≤d+r),show d+r-head.length=r from by omega]

private theorem cut_key {w r j} : Key.cut r j∈keys w ↔ (r=0 ∨ r=1 ∨ r=2) ∧ j<w := by
  simp [keys,List.mem_flatMap,List.mem_map] <;> grind
private theorem ring_key {w r j} : Key.ring r j∈keys w ↔ (r=1 ∨ r=2) ∧ j<(2*w) := by
  simp [keys,List.mem_flatMap,List.mem_map] <;> grind

theorem Layout.symm {w d p q x y} (h : (Layout w) d p q x y) : (Layout w) d q p y x := by
  obtain ⟨n,s,t,v,ln,a,b,c,e,X,Y,eq⟩ := h.data
  exact ⟨n,s,t,v,ln,b,a,e,c,Y,X,eq.symm⟩

theorem Layout.reads {w d p q x y} (h : (Layout w) d p q x y) (e : Key) (he : e∈keys w) :
    read x (shift d e)=label w p e := by
  obtain ⟨north,south,top,v,len,upperP,_,lowP,_,X,_,_⟩ := h.data
  have size (f : Row → Word) : (north.map f).length=d := by simpa using len
  cases e with
  | cut r j =>
    have m := (cut_key.mp he).1
    change entry (cuts x) (d+r) j=_
    simp only [cuts,X,List.map_append,List.map_cons,List.map_nil,middle,List.append_assoc,
      List.cons_append,List.nil_append,after _ _ _ (size Prod.fst),upperP,lowP]
    rcases m with rfl|rfl|rfl <;> rfl
  | ring r j =>
    have m := (ring_key.mp he).1
    change entry (rings x) (d+r) j=_
    simp only [rings,X,List.map_append,List.map_cons,List.map_nil,middle,List.append_assoc,List.cons_append,
      List.nil_append,after _ _ _ (size Prod.snd)]
    rcases m with rfl|rfl <;> rfl

private theorem row_bounds {w L g} (h : ProperCap w L g) :
    ∀ t∈rows g, t.1.length=w ∧ t.2.length≤(2*w) := by
  induction h with
  | @pole v e width c =>
    intro t mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,loop⟩ := c
    exact ⟨width,by have := loop.length_eq; change e.length≤(2*w); omega⟩
  | @belt L g v e pre width c ih =>
    intro t mem
    rcases List.mem_cons.mp mem with rfl|old
    · obtain ⟨_,loop⟩ := c
      have len := stripSpokes_length (L%2==0) g.boundary v (pre.width.trans width.symm)
      exact ⟨width,by have := loop.length_eq; have := pre.width; change e.length≤(2*w); omega⟩
    · exact ih _ old

theorem outside_width {w L accept} (x : Proper w L accept) (r j : Nat) :
    (w≤j → read x.val (.cut r j)=none) ∧ ((2*w)≤j → read x.val (.ring r j)=none) := by
  have bound {ws : List Word} {n : Nat} (caps : ∀ v∈ws, v.length≤n) (large : n≤j) :
      entry ws r j=none := by
    unfold entry
    cases hit : ws[r]? with
    | none => rfl
    | some v => exact List.getElem?_eq_none ((caps _ (List.mem_of_getElem? hit)).trans large)
  constructor
  · apply bound
    intro v mem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    exact (row_bounds x.property.1 t (List.mem_reverse.mp ht)).1.le
  · apply bound
    intro v mem
    rcases List.mem_append.mp mem with m|m
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
      exact (row_bounds x.property.1 t (List.mem_reverse.mp ht)).2
    · obtain rfl := List.mem_singleton.mp m
      obtain ⟨_,loop⟩ := x.property.2.1
      have w := x.property.1.width; have h := loop.length_eq; omega

private theorem other_rows (n s : List Word) (a b u v : Word) (r j : Nat)
    (h0 : r≠n.length) (h1 : r≠n.length+1) :
    entry ((n++[a,b])++s) r j=entry ((n++[u,v])++s) r j := by
  by_cases low : r<n.length
  · simp only [List.append_assoc,entry,List.getElem?_append_left low]
  · have hi : n.length+2≤r := by omega
    have h (x y : Word) : (n++[x,y]).length≤r := by simpa using hi
    simp only [entry,List.getElem?_append_right (h _ _),List.length_append,List.length_cons,List.length_nil]

private theorem cap_outside {w d p q x y} (h : (Layout w) d p q x y) (r j : Nat)
    (h1 : r≠d+1) (h2 : r≠d+2) : read x (.cut r j)=read y (.cut r j) ∧
    read x (.ring r j)=read y (.ring r j) := by
  obtain ⟨n,s,t,v,len,_,_,_,_,X,Y,same⟩ := h.data
  have equal (f : Row → Word) (tail : List Word) :
      entry ((n++t::(middle w) v p++s).map f ++tail) r j=entry ((n++t::(middle w) v q++s).map f ++tail) r j := by
    have nlen : (n.map f++[f t]).length=d+1 := by simp [len]
    have z := other_rows (n.map f++[f t]) (s.map f++tail) (f (p.1.upper,(circuit w) p.2)) (f (v,(circuit w) p.1))
      (f (q.1.upper,(circuit w) q.2)) (f (v,(circuit w) q.1)) r j (nlen ▸ h1) (by rw [nlen]; exact h2)
    simpa only [middle,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using z
  constructor
  · simpa only [PhysicalMoves.read,cuts,X,Y,List.append_nil] using equal Prod.fst []
  · simpa only [PhysicalMoves.read,rings,X,Y,same] using equal Prod.snd [y.south]

theorem Layout.changes {w L accept d p q} {x y : Proper w L accept} (layout : (Layout w) d p q x.val y.val)
    {o es a} (cert : Certified w p q o es a) (e : Key) :
    read y.val e=if e∈es.map (shift d) then (read x.val e).map (flip o) else read x.val e := by
  by_cases localEdge : ∃ k∈keys w, shift d k=e
  · obtain ⟨k,hk,rfl⟩ := localEdge
    have member : shift d k∈es.map (shift d) ↔ k∈es := by
      refine ⟨fun h => ?_,List.mem_map_of_mem⟩
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
      exact shift_injective d eq ▸ hj
    simpa only [member,layout.reads _ hk,layout.symm.reads _ hk] using cert.switched k hk
  · have none : e∉es.map (shift d) := by
      rintro hit
      obtain ⟨k,hk,eq⟩ := List.mem_map.mp hit
      exact localEdge ⟨k,(cert.inside _ hk).1,eq⟩
    rw [if_neg none]
    cases e with
    | cut r j =>
      by_cases w : w≤j
      · rw [(outside_width _ _ _).1 w,(outside_width _ _ _).1 w]
      · have no (m) (hm : m=1 ∨ m=2) : r≠d+m := fun rr =>
          localEdge ⟨.cut m j,cut_key.mpr ⟨Or.inr hm,by omega⟩,congrArg (fun l => Key.cut l j) rr.symm⟩
        exact (cap_outside layout r j (no 1 (Or.inl rfl)) (no 2 (Or.inr rfl))).1.symm
    | ring r j =>
      by_cases w : (2*w)≤j
      · rw [(outside_width _ _ _).2 w,(outside_width _ _ _).2 w]
      · have no (m) (hm : m=1 ∨ m=2) : r≠d+m := fun rr =>
          localEdge ⟨.ring m j,ring_key.mpr ⟨hm,by omega⟩,congrArg (fun l => Key.ring l j) rr.symm⟩
        exact (cap_outside layout r j (no 1 (Or.inl rfl)) (no 2 (Or.inr rfl))).2.symm
end ParityTunneling.WidthRows
