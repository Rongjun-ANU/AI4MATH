/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnStar

/-! Exact real incidences. An open edge or vertex in the real
    support meets exactly the triangles used to compute its link.
    The claim includes pairs of triangles of the same page. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
noncomputable section
open Rays Tri

def Incident (S : List Cell) (x : XYZ) (L : List Cell) :=
  ∀ A, A ∈ L ↔ A ∈ S ∧ x ∈ Closed A
def Interior (A : Cell) (x : XYZ) :=
  ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r+s+t = 1 ∧ x = bary A.p.point A.q.point A.r.point r s t
def OpenBar (e : Node × Node) (x : XYZ) :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = mix e.1.point e.2.point t

variable {a : Input} {j : Nat} {p q : Node} {A B : Cell} {S L : List Cell}
  {e : Node × Node} {x : XYZ}

theorem halfspace (ok : test S = true) (ha : A ∈ S) (hb : B ∈ S) (ne : A ≠ B) :
    ∃ g : Plane, (∀ x ∈ Closed A, 0 ≤ g.score x) ∧ (∀ x ∈ Closed B, g.score x ≤ 0) ∧
      (∀ p ∈ nodes A, p ∉ nodes B → 0 < g.score p.point) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
  have z := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 A ha) B hb)).2
  simp only [beq_iff_eq,ne,↓reduceIte,cuts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,Bool.or_eq_true] at z
  let g := propose A B
  refine ⟨g,nonneg (h _ ha) (fun p m => (z.1 p m).1),nonpos (h _ hb) z.2,?_⟩
  intro p m no
  have d := (Cell.bounds (h _ ha) _ m).1
  rw [g.evaluate p d]
  exact div_pos (by exact_mod_cast ((z.1 p m).2.resolve_left no)) (by exact_mod_cast d)

theorem inside_only (ok : test S = true) (nom : named S = true)
    (ha : A ∈ S) (m : Interior A x) : Incident S x [A] := by
  obtain ⟨r,s,t,hr,hs,ht,e,rfl⟩ := m
  intro B
  constructor
  · intro v
    obtain rfl := List.mem_singleton.mp v
    exact ⟨ha,_,_,_,hr.le,hs.le,ht.le,e,rfl⟩
  rintro ⟨hb,u⟩
  by_cases eq : A = B
  · exact List.mem_singleton.mpr eq.symm
  obtain ⟨g,l,k,w⟩ := halfspace ok ha hb eq
  have z := k _ u
  rw [g.linear _ _ _ _ _ _ e] at z
  have pa := mul_nonneg hr.le (l _ Tri.left)
  have pb := mul_nonneg hs.le (l _ Tri.mid)
  have pc := mul_nonneg ht.le (l _ Tri.right)
  have all : (nodes A).all (nodes B).contains = true := by
    apply List.all_eq_true.mpr
    intro p v
    apply List.contains_iff_mem.mpr
    by_contra no
    have gt := w p v no
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl
    · linarith only [z,pb,pc,mul_pos hr gt]
    · linarith only [z,pa,pc,mul_pos hs gt]
    · linarith only [z,pa,pb,mul_pos ht gt]
  have u := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp nom).2).2 A ha) B hb
  simp [all,eq] at u

theorem point_incident (ok : test S = true) (hp : p ∈ pool S) :
    Incident S p.point (atVertex S p) := by
  obtain ⟨A,ha,u⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
  intro B
  rw [atVertex,List.mem_filter,List.contains_iff_mem]
  constructor
  · exact fun m => ⟨m.1,atNode m.2⟩
  rintro ⟨hb,m⟩
  refine ⟨hb,?_⟩
  by_cases v : A = B
  · exact v ▸ u
  obtain ⟨g,_,l,k⟩ := halfspace ok ha hb v
  exact by_contradiction fun no => (l _ m).not_gt (k _ u no)

theorem bar_endpoints (he : e ∈ bars S) :
    ∃ A ∈ S, e.1 ∈ nodes A ∧ e.2 ∈ nodes A := by
  obtain ⟨A,ha,u⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
  refine ⟨A,ha,?_⟩
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl <;> unfold spoke <;> split <;> simp [nodes]

theorem bar_incident (ok : test S = true) (he : e ∈ bars S) (hx : OpenBar e x) :
    Incident S x (atBar S e) := by
  obtain ⟨A,ha,u,v⟩ := bar_endpoints he
  obtain ⟨t,ht,lt,rfl⟩ := hx
  intro B
  simp only [atBar,List.mem_filter,pair,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨hb,p,q⟩
    exact ⟨hb,closed_mix _ _ _ (atNode p) (atNode q) ht.le lt.le⟩
  rintro ⟨hb,m⟩
  refine ⟨hb,?_⟩
  by_cases eq : A = B
  · exact eq ▸ And.intro u v
  obtain ⟨g,l,k,w⟩ := halfspace ok ha hb eq
  have z := k _ m
  rw [g.mix] at z
  constructor
  · by_contra no
    exact z.not_gt (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) (w _ u no))
      (mul_nonneg ht.le (l _ (atNode v))))
  · by_contra no
    exact z.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr lt.le) (l _ (atNode u)))
      (mul_pos ht (w _ v no)))

def Stratum (S : List Cell) (x : XYZ) :=
  (∃ p ∈ pool S, x = p.point) ∨ (∃ e ∈ bars S, OpenBar e x) ∨ (∃ A ∈ S, Interior A x)

theorem edge_stratum (he : spoke p q ∈ bars S) {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    Stratum S (mix p.point q.point t) := by
  obtain ⟨A,ha,u,v⟩ := bar_endpoints he
  have k : p ∈ nodes A ∧ q ∈ nodes A := by
    unfold spoke at u v
    split at u <;> simp_all
  rcases ht.eq_or_lt with rfl|h
  · exact Or.inl ⟨_,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,ha,k.1⟩),by simp [mix]⟩
  rcases lt.eq_or_lt with rfl|l
  · exact Or.inl ⟨_,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,ha,k.2⟩),by simp [mix]⟩
  refine Or.inr (Or.inl ⟨_,he,?_⟩)
  unfold spoke
  split
  · exact ⟨_,h,l,rfl⟩
  · exact ⟨1-t,by linarith,by linarith,by simp [mix,add_comm]⟩

theorem strata (m : x ∈ support S) : Stratum S x := by
  obtain ⟨A,ha,r,s,t,hr,hs,ht,e,rfl⟩ := m
  have k (u : Node × Node) (v : u ∈ sides A) : u ∈ bars S :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,ha,v⟩)
  rcases hr.eq_or_lt with rfl|l
  · rw [bary,zero_smul,zero_add,show s = 1-t by linarith]
    exact edge_stratum (k (spoke A.q A.r) (by simp [sides])) ht (by linarith)
  rcases hs.eq_or_lt with rfl|u
  · rw [bary,zero_smul,add_zero,add_comm,show t = 1-r by linarith]
    exact edge_stratum (k (spoke A.r A.p) (by simp [sides])) hr (by linarith)
  rcases ht.eq_or_lt with rfl|v
  · rw [bary,zero_smul,add_zero,show r = 1-s by linarith]
    exact edge_stratum (k (spoke A.p A.q) (by simp [sides])) hs (by linarith)
  exact Or.inr (Or.inr ⟨_,ha,_,_,_,l,u,v,e,rfl⟩)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
