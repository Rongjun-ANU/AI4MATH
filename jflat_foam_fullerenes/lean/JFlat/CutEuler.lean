/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutPaint

/-! Both cuts contribute the same middle term exactly once.
The equality holds on each individual coloring before summing. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut
noncomputable section
open Set Topology Rays Radial Roots Interface

theorem read_pair {w : Web} {V : View w} (D E : Body V) (a : D.Traced) (b : E.Traced)
    (ok : Exhaust.Exact w (enumerate w).toList)
    (twice : (w.flatMap labels).Perm (edges w ++ edges w))
    (F : Stack.Color D E) {c : Paint} (m : c ∈ (enumerate w).toList)
    (s : D.Color c) (t : E.Color c)
    (hs : Stack.first D E F.val = s.val) (ht : Stack.second D E F.val = t.val) :
    Stack.cellTerm D E a b ok F = (D.term s).attach (E.term t) := by
  rw [Stack.term_eq D E a b ok twice]
  exact congrArg (Stack.both D E) (Stack.pair_unique D E a b ok (F:=F)
    (p:=Stack.splitPair D E a b ok F) (q:=⟨⟨c,m⟩,s,t⟩) rfl rfl hs ht)

theorem associate (s t : Term) (i : Interface.Link) :
    ((elbow i).attach s).attach t = s.attach ((elbow i).attach t) := by
  simp only [Term.attach,elbow,List.nil_append]
  congr 1 <;> omega

variable {C : Cut} {F : Stack.Color C.A C.E} {G : Stack.Color C.D C.B}

theorem Together.ends (h : C.Together F.val G.val) :
    ∃ i ∈ interfaces C.a C.j,
      C.A.legal (tag C.a C.j true (position true i)) (Stack.first C.A C.E F.val) ∧
      C.B.legal (tag C.a C.j false (position false i)) (Stack.second C.D C.B G.val) := by
  obtain ⟨d,s,t⟩ := Stack.restriction C.A C.E C.l C.e C.y F
  change C.P.legal false C.D d.val (Stack.first C.A C.E F.val) at s
  obtain ⟨_,u,c,l,k⟩ := s
  obtain ⟨j,hj,p⟩ := tag_exists (a:=C.a) (j:=C.j) (o:=false) c
  obtain ⟨n,hn,q⟩ := tag_exists (a:=C.a) (j:=C.j) (o:=true) d
  obtain ⟨i,hi,b,a⟩ := C.ok.found (o:=false) hj hn
    (by rw [p]; erw [q]; exact C.P.equal_at false k u)
  change position true i = n at a
  refine ⟨i,hi,?_⟩
  rw [a,b,p,q]
  refine ⟨⟨d.property,u,c,l,k⟩,?_⟩
  rw [h.film] at u k
  rw [h.top] at t
  exact ⟨c.property,k,d,t,u⟩

set_option maxHeartbeats 950000 in
theorem Together.term (h : C.Together F.val G.val) :
    Stack.cellTerm C.A C.E C.l C.e C.y F = Stack.cellTerm C.D C.B C.d C.r C.x G := by
  obtain ⟨i,hi,a,b⟩ := Together.ends (C:=C) (F:=F) (G:=G) h
  let s : C.P.Color false C.D (tag C.a C.j true (position true i)) := ⟨Stack.first C.A C.E F.val,a⟩
  let t : C.P.Color true C.E (tag C.a C.j false (position false i)) := ⟨Stack.second C.D C.B G.val,b⟩
  let u := C.P.down (e:=i) false C.D C.ok hi s
  let v := C.P.down (e:=i) true C.E C.ok hi t
  have l := read_pair C.A C.E C.l C.e C.y C.dy F (tag_mem (C.ok.bounds _ hi true)) s v rfl h.top
  have r := read_pair C.D C.B C.d C.r C.x C.dx G (tag_mem (C.ok.bounds _ hi false)) u t h.bottom.symm rfl
  rw [l,r]
  exact (congrArg (fun z => Term.attach z (C.E.term v)) (C.P.read (e:=i) false C.D C.d C.ok hi s)).trans
    ((associate (C.D.term u) (C.E.term v) i).trans
      (congrArg (C.D.term u).attach (C.P.read (e:=i) true C.E C.e C.ok hi t).symm))

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Cut
