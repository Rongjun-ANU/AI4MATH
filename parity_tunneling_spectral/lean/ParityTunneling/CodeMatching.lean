import ParityTunneling.RowColorings

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The local matching masks of Paper I test equality of the actual
omitted-color edge set, including cut edges shared by successive tiles. -/
namespace ParityTunneling.CodeMatching
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows RowColorings PhysicalMoves
private def wordEq (o : Color) (v u : Word) :=
  v.map (fun x => decide (x=o))=u.map (fun x => decide (x=o))
private theorem splitWord {o a b c d} (len : a.length=c.length) :
    wordEq o (a++b) (c++d) ↔ wordEq o a c ∧ wordEq o b d := by
  unfold wordEq
  rw [List.map_append,List.map_append]
  exact ⟨fun h => List.append_inj h (by simpa using len),fun ⟨h,g⟩ => h ▸ g ▸ rfl⟩
private def capEq (o : Color) : CapEdges → CapEdges → Prop
  | .north u a,.north v b => wordEq o u v ∧ wordEq o a b
  | .belt g u a,.belt h v b => capEq o g h ∧ wordEq o u v ∧ wordEq o a b
  | _,_ => False
private theorem top {o g h} (ok : capEq o g h) : wordEq o g.boundary h.boundary := by
  cases g <;> cases h <;> first | exact ok.1 | exact ok.2.1 | contradiction
private theorem mask_iff {p q : Tile} (o : Color) (a : p.marks=marksOf p.edgeColors) (b : q.marks=marksOf q.edgeColors) :
    p.marks.atColor o=q.marks.atColor o ↔ wordEq o p.edgeColors q.edgeColors := by
  rw [a,b]; refine ⟨marked_edges p.edgeColors q.edgeColors o,?_⟩
  intro h
  cases o <;> exact congrArg bits h
private def poleTest (w : Nat) (f : Bool) (v : Word) := (poleTiles f v).all (fun p => decide
  (p.marks=marksOf p.edgeColors ∧ p.edgeColors=v++ringEdges w p))
private def beltTest (w : Nat) (f : Bool) (v : Word) := (beltTiles f v).all (fun p => decide
  (p.marks=marksOf p.edgeColors ∧ p.edgeColors=p.upper++(v++ringEdges (2*w) p)))
private theorem local_data {w} (width : w=5 ∨ w=6) (f : Bool) :
    (words w).all (poleTest w f)=true ∧ (words w).all (beltTest w f)=true := by
  rcases width with rfl|rfl <;> cases f <;> native_decide
private theorem pole_match {w f v u p q} (width : w=5 ∨ w=6) (wv : v.length=w) (wu : u.length=w)
    (a : p∈poleTiles f v) (b : q∈poleTiles f u) (o : Color) :
    p.marks.atColor o=q.marks.atColor o ↔ wordEq o v u ∧ wordEq o (ringEdges w p) (ringEdges w q) := by
  have get {v t} (len : v.length=w) (ht : t∈poleTiles f v) :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (local_data width f).1 v ((mem_words ..).mpr len)) t ht)
  obtain ⟨pa,pe⟩ := get wv a
  obtain ⟨qa,qe⟩ := get wu b
  rw [mask_iff o pa qa,pe,qe,splitWord (wv.trans wu.symm)]
private theorem belt_match {w f v u p q} (width : w=5 ∨ w=6) (wv : v.length=w) (wu : u.length=w)
    (a : p∈beltTiles f v) (b : q∈beltTiles f u) (o : Color) :
    p.marks.atColor o=q.marks.atColor o ↔ wordEq o p.upper q.upper ∧ wordEq o v u ∧
      wordEq o (ringEdges (2*w) p) (ringEdges (2*w) q) := by
  have get {v t} (len : v.length=w) (ht : t∈beltTiles f v) :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (local_data width f).2 v ((mem_words ..).mpr len)) t ht)
  obtain ⟨pa,pe⟩ := get wv a
  obtain ⟨qa,qe⟩ := get wu b
  rw [mask_iff o pa qa,pe,qe,splitWord ((belt_local a).1.trans ((wv.trans wu.symm).trans (belt_local b).1.symm)),
    splitWord (wv.trans wu.symm)]

private theorem cap_match {w} (width : w=5 ∨ w=6) (o : Color) (L : Nat) {u v xs ys g h}
    (wu : u.length=w) (wv : v.length=w) (a : xs∈codes L u) (b : ys∈codes L v)
    (ax : decodeCap L u xs=some g) (by' : decodeCap L v ys=some h) : agree o xs ys=true ↔ capEq o g h := by
  induction L generalizing u v xs ys g h with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp a
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp b
    simp only [decodeCap,Option.some.injEq] at ax by'
    subst g; subst h
    simpa [agree,capEq,wu,wv] using pole_match width wu wv hp hq o
  | succ L ih =>
    obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp a
    obtain ⟨as,ha,rfl⟩ := List.mem_map.mp tail
    obtain ⟨q,hq,rest⟩ := List.mem_flatMap.mp b
    obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp rest
    have pw := (belt_local hp).1.trans wu
    have qw := (belt_local hq).1.trans wv
    obtain ⟨g',dg,_,ug⟩ := cap_sound w L pw ha
    obtain ⟨h',dh,_,vh⟩ := cap_sound w L qw hb
    simp only [decodeCap,dg,dh,Option.map_some,Option.some.injEq,pw,qw,wu,wv,← Nat.two_mul] at ax by'
    subst g; subst h
    simp only [agree,Bool.and_eq_true,beq_iff_eq,capEq,belt_match width wu wv hp hq o,ih pw qw ha hb dg dh]
    have prior (a : capEq o g' h') : wordEq o p.upper q.upper := ug ▸ vh ▸ top a
    grind

private theorem endTile {w accept p} (a : p∈ends w accept) :
    p.upper.length=w ∧ p∈poleTiles false p.upper := by
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp a
  obtain eq := (pole_local hp).1
  rw [eq]
  exact ⟨(mem_words ..).mp (List.mem_filter.mp hv).1,hp⟩

private theorem code_rows {w L accept xs ys x y} (width : w=5 ∨ w=6) (o : Color)
    (a : xs∈closedCodes w L accept) (b : ys∈closedCodes w L accept)
    (ax : decode L xs=some x) (by' : decode L ys=some y) :
    agree o xs ys=true ↔ capEq o x.cap y.cap ∧ wordEq o x.south y.south := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp a
  obtain ⟨as,ha,rfl⟩ := List.mem_map.mp tail
  obtain ⟨q,hq,rest⟩ := List.mem_flatMap.mp b
  obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp rest
  obtain ⟨pw,pp⟩ := endTile hp
  obtain ⟨qw,qp⟩ := endTile hq
  obtain ⟨g,dg,_,ug⟩ := cap_sound w L pw ha
  obtain ⟨h,dh,_,vh⟩ := cap_sound w L qw hb
  simp only [decode,dg,dh,Option.map_some,Option.some.injEq,pw,qw] at ax by'
  subst x; subst y
  simp only [agree,Bool.and_eq_true,beq_iff_eq,pole_match width pw qw pp qp o,cap_match width o L pw qw ha hb dg dh]
  have prior (a : capEq o g h) : wordEq o p.upper q.upper := ug ▸ vh ▸ top a
  grind

private theorem table_bits (o : Color) (n : Nat) (f g : Nat → Color) :
    wordEq o (table n f) (table n g) ↔ ∀ j<n, (f j=o ↔ g j=o) := by
  simp [wordEq,table,List.map_map,Function.comp_def]
private def cutMatch (o : Color) (w i : Nat) (f g : Paint) := ∀ j<w, (f (.cut i j)=o ↔ g (.cut i j)=o)
private def ringMatch (o : Color) (w i : Nat) (f g : Paint) := ∀ j<w, (f (.ring i j)=o ↔ g (.ring i j)=o)
private theorem cap_bits (o : Color) (w : Nat) (f g : Paint) (L : Nat) :
    capEq o (cap w f L) (cap w g L) ↔ ∀ i≤L, cutMatch o w i f g ∧ ringMatch o (if i=0 then w else 2*w) i f g := by
  induction L with
  | zero => simp [cap,capEq,table_bits,cutMatch,ringMatch]
  | succ n ih =>
    simp only [cap,capEq,ih,table_bits]
    constructor
    · rintro ⟨pr,c,r⟩ i hi
      rcases Nat.lt_or_eq_of_le hi with lt|rfl
      · exact pr i (by omega)
      · exact ⟨c,by simpa [ringMatch] using r⟩
    · intro h
      exact ⟨fun i hi => h i (by omega),(h (n+1) (by omega)).1,by simpa [ringMatch] using (h (n+1) (by omega)).2⟩

/-- The mask stored in each tile represents the physical matching exactly. -/
theorem agree_iff {w L xs ys x y} (width : w=5 ∨ w=6) (o : Color)
    (a : xs∈closedCodes w L Sector.all.accepts) (b : ys∈closedCodes w L Sector.all.accepts)
    (ax : decode L xs=some x) (by' : decode L ys=some y) :
    agree o xs ys=true ↔ ∀ k, (read x k=some o ↔ read y k=some o) := by
  obtain ⟨_,da,px⟩ := GraphRows.sound w L _ a
  obtain ⟨_,db,py⟩ := GraphRows.sound w L _ b
  rw [ax] at da; rw [by'] at db
  cases Option.some.inj da; cases Option.some.inj db
  obtain ⟨f,rfl⟩ := exists_build _ px
  obtain ⟨g,rfl⟩ := exists_build _ py
  rw [code_rows width o a b ax by']
  simp only [build,cap_bits,table_bits]
  change (_ ∧ _) ↔ ∀ k, (read (build w L f) k=some o ↔ read (build w L g) k=some o)
  simp only [read_build]
  constructor
  · rintro ⟨p,s⟩ k
    by_cases live : Live w L k
    · simp only [if_pos live,Option.some.injEq]
      cases k with
      | cut r j => exact (p r live.1).1 j live.2
      | ring r j =>
        rcases Nat.lt_or_eq_of_le live.1 with lower|rfl
        · have bound : j<(if r=0 then w else 2*w) := by simpa [rowSize,show r≠L+1 by omega] using live.2
          exact (p r (by omega)).2 j bound
        · exact s j (by simpa [rowSize] using live.2)
    · simp [live]
  · intro p
    have get (k) (h : Live w L k) : f k=o ↔ g k=o := by simpa only [if_pos h,Option.some.injEq] using p k
    refine ⟨fun r hr => ⟨fun j hj => get (.cut r j) ⟨hr,hj⟩,fun j hj => get (.ring r j) ⟨by omega,?_⟩⟩,
      fun j hj => get (.ring (L+1) j) ⟨by omega,by simpa [rowSize] using hj⟩⟩
    simpa [rowSize,show r≠L+1 by omega] using hj
theorem fixed_boundary {w L} (width : w=5 ∨ w=6) (o : Color)
    (x y : WidthRows.Proper w L Sector.all.accepts) (fixed : ∀ k, read x.val k=some o ↔ read y.val k=some o) :
    x.val.cap.boundary.map (fun c => decide (c=o))=y.val.cap.boundary.map (fun c => decide (c=o)) := by
  obtain ⟨a,ha,da⟩ := GraphRows.complete x.property
  obtain ⟨b,hb,db⟩ := GraphRows.complete y.property
  exact top (((code_rows width o ha hb da db).mp ((agree_iff width o ha hb da db).mpr fixed)).1)
end ParityTunneling.CodeMatching
