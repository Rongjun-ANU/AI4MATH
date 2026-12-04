import ParityTunneling.WidthMoves

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
A path and closure certificate on all edges incident to two consecutive
interior rings, including the external spokes at both ends. -/
namespace ParityTunneling.WidthPatch
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows PhysicalMoves WidthMoves
abbrev Pair := Tile × Tile
def keys (w : Nat) : List Key :=
  ([0,1,2].flatMap fun r => (List.range w).map (Key.cut r)) ++
  ([1,2].flatMap fun r => (List.range (2*w)).map (Key.ring r))
def inner : Key → Bool
  | .cut r _ => r==1
  | .ring r _ => r==1 || r==2
def label (w : Nat) (p : Pair) : Key → Option Color
  | .cut 0 j => p.2.upper[j]?
  | .cut 1 j => p.1.upper[j]?
  | .cut 2 j => ((p.1.edgeColors.drop w).take w)[j]?
  | .ring 1 j => (p.2.edgeColors.drop (2*w))[j]?
  | .ring 2 j => (p.1.edgeColors.drop (2*w))[j]?
  | _ => none
def stars (w : Nat) := ([1,2] : List Nat).flatMap fun r => (List.range (2*w)).map (incidence w 3 r)
private def atVertex (w : Nat) (i : Nat) := incidence w 3 (if i<(2*w) then 1 else 2) (i%(2*w))
def pathEdges (w : Nat) (vs : List Nat) : List Key :=
  (vs.zip (vs.drop 1 ++ vs.take 1)).filterMap fun (a,b) => ((atVertex w) a).find? (fun e => decide (e∈(atVertex w) b))
def meets (w : Nat) (a b : Key) := (stars w).any (fun s => decide (a∈s ∧ b∈s))
private def follows (w : Nat) (r : Key) : List Key → Bool
  | [] => true
  | b::bs => meets w r b && follows w b bs
def validate (w : Nat) (p q : Pair) (o : Color) (vs : List Nat) : Bool :=
  let es := (pathEdges w) vs
  match es with
  | [] => false
  | a::tail => es.all (fun e => decide (e∈(keys w)) && inner e && active o ((label w) p e)) &&
      (follows w) a tail &&
      (stars w).all (fun s => let live := s.filter (fun e => active o ((label w) p e))
        !live.any (fun e => decide (e∈es)) || live.all (fun e => decide (e∈es))) &&
      (keys w).all (fun e => decide ((label w) q e=if e∈es then ((label w) p e).map (flip o) else (label w) p e))

def Near (w : Nat) (p : Pair) (o : Color) (a b : Key) := (meets w) a b=true ∧
  active o ((label w) p a)=true ∧ active o ((label w) p b)=true

structure Certified (w : Nat) (p q : Pair) (o : Color) (es : List Key) (a : Key) : Prop where
  start : a∈es
  inside : ∀ e∈es, e∈(keys w) ∧ inner e=true ∧ active o ((label w) p e)=true
  reaches : ∀ e∈es, Path ((Near w) p o) a e
  closed : ∀ s∈(stars w), ∀ e∈s, e∈es → ∀ t∈s, active o ((label w) p t)=true → t∈es
  switched : ∀ e∈(keys w), (label w) q e=if e∈es then ((label w) p e).map (flip o) else (label w) p e

private theorem follows_path {w : Nat} {p o} (a : Key) (xs : List Key) (h : (follows w) a xs=true)
    (activeAll : ∀ e∈a::xs, active o ((label w) p e)=true) : ∀ e∈a::xs, Path ((Near w) p o) a e := by
  induction xs generalizing a with
  | nil => intro e he; obtain rfl := List.mem_singleton.mp he; exact .refl _
  | cons k ks ih =>
    obtain ⟨adj,rest⟩ := Bool.and_eq_true_iff.mp h
    intro e he
    rcases List.mem_cons.mp he with rfl|tail
    · exact .refl _
    · have edge : (Near w) p o a k := ⟨adj,activeAll _ (by simp),activeAll _ (by simp)⟩
      exact .trans (.edge edge) (ih k rest (fun v hv => activeAll v (List.mem_cons_of_mem _ hv)) e tail)

theorem sound {w : Nat} {p q o vs} (h : (validate w) p q o vs=true) :
    ∃ a, (Certified w) p q o ((pathEdges w) vs) a := by
  cases walk : (pathEdges w) vs with
  | nil => simp [validate,walk] at h
  | cons a tail =>
    simp only [validate,walk,Bool.and_eq_true] at h
    have ins (e) (he : e∈a::tail) : e∈(keys w) ∧ inner e=true ∧ active o ((label w) p e)=true := by
      have w := List.all_eq_true.mp h.1.1.1 e he
      simp only [Bool.and_eq_true,decide_eq_true_eq] at w
      exact ⟨w.1.1,w.1.2,w.2⟩
    refine ⟨a,⟨by simp,ins,follows_path a tail h.1.1.2 (fun e he => (ins e he).2.2),?_,?_⟩⟩
    · intro s hs e he inc t ht live
      have yes : (s.filter (fun j => active o ((label w) p j))).any (fun j => decide (j∈a::tail))=true :=
        List.any_eq_true.mpr ⟨e,List.mem_filter.mpr ⟨he,(ins e inc).2.2⟩,decide_eq_true inc⟩
      have side := List.all_eq_true.mp h.1.2 s hs
      simp only [yes,Bool.not_true,Bool.false_or] at side
      exact of_decide_eq_true (List.all_eq_true.mp side t (List.mem_filter.mpr ⟨ht,live⟩))
    · intro e he
      exact of_decide_eq_true (List.all_eq_true.mp h.2 e he)

def shift (d : Nat) : Key → Key
  | .ring r i => .ring (d+r) i
  | .cut r i => .cut (d+r) i
theorem shift_injective (d : Nat) : Function.Injective (shift d) := by
  rintro (⟨r,i⟩|⟨r,i⟩) (⟨t,j⟩|⟨t,j⟩) h <;> simp_all [shift]

private theorem belt_star {w : Nat} {L r} (pos : 0<r) (below : r≤L) (i : Nat) : incidence w L r i =
    if (2*w) ≤ i then [] else [spoke w L r i,.ring r ((i+(2*w)-1)%(2*w)),.ring r i] := by
  have lo : r≠0 := by omega
  have hi : r≠L+1 := by omega
  have inside : ¬L+1<r := by omega
  simp [incidence,lo,hi,inside]
theorem shifted_star {w : Nat} {d L : Nat} (even : d%2=0) (room : d+2≤L) {r : Nat} (row : r=1 ∨ r=2) (i : Nat) :
    incidence w L (d+r) i=(incidence w 3 r i).map (shift d) := by
  rw [belt_star (by omega : 0<d+r) (by omega : d+r≤L),belt_star (by omega : 0<r) (by omega : r≤3)]
  by_cases out : (2*w) ≤ i
  · simp only [out,ite_true,List.map_nil]
  · simp only [if_neg out,List.map_cons,List.map_nil,shift,List.cons.injEq,and_true,true_and]
    have phase : (d+r-1)%2=(r-1)%2 := by omega
    have h1 : d+r≠0 := by omega
    have h2 : d+r≠L+1 := by omega
    have h3 : r≠0 := by omega
    have h4 : r≠3+1 := by omega
    simp only [spoke,if_neg h1,if_neg h2,if_neg h3,if_neg h4,phase,shift,Key.cut.injEq,and_true]
    split <;> omega

private def atLayer (r : Nat) : Key → Prop
  | .cut t _ => r=t ∨ r=t+1
  | .ring t _ => r=t

private theorem layer_bound {w : Nat} {L r i e} (mem : e∈incidence w L r i) : atLayer r e := by
  by_cases bad : r>L+1 ∨ i ≥ (if r=0 ∨ r=L+1 then w else (2*w))
  · simp only [incidence,if_pos bad,List.not_mem_nil] at mem
  · simp only [incidence,if_neg bad,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · by_cases hz : r=0
      · subst r; exact Or.inl rfl
      · by_cases hy : r=L+1
        · subst r
          rw [show spoke w L (L+1) i=Key.cut L i by simp [spoke,hz]]
          exact Or.inr rfl
        · let s := (slots w ((r-1)%2==0))[i]?.getD ⟨false,0⟩
          rw [show spoke w L r i=Key.cut (if s.lower then r else r-1) s.column by
            simp only [spoke,if_neg hz,if_neg hy]; rfl]
          change r=(if s.lower then r else r-1) ∨ r=(if s.lower then r else r-1)+1
          cases z : s.lower <;> simp [z] <;> omega
    · rfl
    · rfl

private theorem stars_valid {w : Nat} (width : w=5 ∨ w=6) : (stars w).all (fun s => s.all (fun e => decide (e∈(keys w))))=true := by
  rcases width with rfl|rfl <;> native_decide
private theorem live_mem {w : Nat} {s e} (width : w=5 ∨ w=6) (hs : s∈(stars w)) (he : e∈s) : e∈(keys w) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (stars_valid width) s hs) e he)
private theorem get_star {w : Nat} {s : List Key} (hs : s∈(stars w)) : ∃ r i, (r=1 ∨ r=2) ∧ i<(2*w) ∧ s=incidence w 3 r i := by
  obtain ⟨r,hr,tail⟩ := List.mem_flatMap.mp hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp tail
  exact ⟨r,i,by simpa using hr,List.mem_range.mp hi,rfl⟩
private theorem in_stars {w : Nat} {r i} (hr : r=1 ∨ r=2) (hi : i<(2*w)) : incidence w 3 r i∈(stars w) :=
  List.mem_flatMap.mpr ⟨r,by simpa using hr,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩
private theorem local_row {w : Nat} {d L j i e} (innerEdge : inner e=true) (inStar : shift d e∈incidence w L j i) :
    j=d+1 ∨ j=d+2 := by
  have h := layer_bound inStar
  cases e with
  | cut t k => simp [inner] at innerEdge; subst t; exact h
  | ring t k =>
    simp [inner] at innerEdge
    rcases innerEdge with rfl|rfl <;> first | exact Or.inl h | exact Or.inr h

/-- A certified local component remains a whole two-color component in
every exterior agreeing on the patch, because both external cuts are
outside its support. -/
theorem embed {w : Nat} {L d : Nat} (width : w=5 ∨ w=6) (even : d%2=0) (room : d+2≤L) {p q : Pair} {o : Color}
    {es : List Key} {a : Key} (cert : (Certified w) p q o es a) {x y : EdgeColoring}
    (reads : ∀ e∈(keys w), read x (shift d e)=(label w) p e)
    (edits : ∀ e, read y e=if e∈es.map (shift d) then (read x e).map (flip o) else read x e) :
    SingleAt w L x y := by
  classical
  let set := es.map (shift d)
  have mapPath {u v} (path : Path ((Near w) p o) u v) : Path (Related w L x o) (shift d u) (shift d v) := by
    induction path with
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh
    | edge e =>
      obtain ⟨s,hs,test⟩ := List.any_eq_true.mp e.1
      obtain ⟨uIn,vIn⟩ := of_decide_eq_true test
      obtain ⟨r,i,hr,_,rfl⟩ := get_star hs
      refine .edge ⟨⟨d+r,i,?_,?_⟩,?_,?_⟩
      · rw [shifted_star (w:=w) even room hr]; exact List.mem_map_of_mem uIn
      · rw [shifted_star (w:=w) even room hr]; exact List.mem_map_of_mem vIn
      · rw [reads _ (live_mem width hs uIn)]; exact e.2.1
      · rw [reads _ (live_mem width hs vIn)]; exact e.2.2
  have stays {u v} (e : Related w L x o u v) (h : u∈set) : v∈set := by
    obtain ⟨u',inPart,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨j,i,uj,vj⟩,_,vOn⟩ := e
    have handle {r : Nat} (hr : r=1 ∨ r=2) (rj : j=d+r) : v∈set := by
      rw [rj,shifted_star (w:=w) even room hr] at uj vj
      obtain ⟨t,ut,eq⟩ := List.mem_map.mp uj
      have same := shift_injective d eq
      subst t
      obtain ⟨v',vt,rfl⟩ := List.mem_map.mp vj
      have hi : i<(2*w) := by
        by_contra bad
        have big : (2*w) ≤ i := by omega
        rw [belt_star (by omega : 0<r) (by omega : r≤3),if_pos big] at ut
        contradiction
      have ss := in_stars hr hi
      exact List.mem_map.mpr ⟨v',cert.closed _ ss _ ut inPart _ vt (by rwa [← reads _ (live_mem width ss vt)]),rfl⟩
    exact (local_row (cert.inside _ inPart).2.1 uj).elim (handle (Or.inl rfl)) (handle (Or.inr rfl))
  have uniform {u v} (path : Path (Related w L x o) u v) : u∈set ↔ v∈set := by
    induction path with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
    | edge e =>
      obtain ⟨⟨r,i,h,k⟩,ua,va⟩ := e
      exact ⟨stays ⟨⟨r,i,h,k⟩,ua,va⟩,stays ⟨⟨r,i,k,h⟩,va,ua⟩⟩
  have root : shift d a∈set := List.mem_map_of_mem cert.start
  refine ⟨o,shift d a,by rw [reads _ (cert.inside _ cert.start).1]; exact (cert.inside _ cert.start).2.2,?_⟩
  intro e
  have equiv : Path (Related w L x o) (shift d a) e ↔ e∈set := by
    refine ⟨fun h => (uniform h).mp root,?_⟩
    rintro hit
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp hit
    exact mapPath (cert.reaches v h)
  simpa only [switched,propext equiv] using edits e
end ParityTunneling.WidthPatch
