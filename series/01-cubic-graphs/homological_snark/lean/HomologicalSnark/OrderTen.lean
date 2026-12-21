import HomologicalSnark.TerminalBarrier

/-! The order-ten case of the odd-cover characterization.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical
noncomputable section
namespace HomologicalSnark.CutDecomposition
open Presentation ActiveEdmonds MatchingPivots
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

namespace Five
variable {I : Type} [Fintype I]

structure Polygon (R : I → I → Prop) : Prop where
  symm : ∀ {i j}, R i j → R j i
  loop : ∀ i, ¬ R i i
  two : ∀ i, ∃ j k, j ≠ k ∧ ∀ x, R i x ↔ x = j ∨ x = k

variable {R : I → I → Prop} (P : Polygon R)
include P

omit [Fintype I] in
lemma other {i j : I} (h : R i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ R i k ∧ ∀ x, R i x → x = j ∨ x = k := by
  obtain ⟨l,r,ne,f⟩ := P.two i
  have left : R i l := (f _).mpr (.inl rfl)
  have right : R i r := (f _).mpr (.inr rfl)
  rcases (f _).mp h with rfl|rfl
  · exact ⟨r,fun e => P.loop i (e ▸ right),ne.symm,right,fun x => (f x).mp⟩
  · exact ⟨l,fun e => P.loop i (e ▸ left),ne,left,fun x h => ((f x).mp h).symm⟩

omit [Fintype I] in
lemma exactly {i j k : I} (ij : R i j) (ik : R i k) (ne : j ≠ k) :
    ∀ x, R i x ↔ x = j ∨ x = k := by
  obtain ⟨u,_,_,_,fu⟩ := other P ij
  have h := (fu k ik).resolve_left ne.symm
  subst u
  exact fun x => ⟨fu x,fun e => e.elim (fun h => h.symm ▸ ij) (fun h => h.symm ▸ ik)⟩

omit P in
lemma unpack {a b c d e : I} (size : Fintype.card I = 5)
    (h : [a,b,c,d,e].Nodup) : ∀ x : I, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  have univ : [a,b,c,d,e].toFinset = Finset.univ := Finset.eq_univ_of_card _
    (by rw [List.toFinset_card_of_nodup h,size]; rfl)
  intro x
  have hx : x ∈ [a,b,c,d,e].toFinset := univ.symm ▸ Finset.mem_univ x
  simpa using hx

omit P in
lemma extend (size : Fintype.card I = 5) (l : List I) (small : l.length < 5) :
    ∃ i, i ∉ l := by
  have h : l.toFinset.card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ,size]
    exact lt_of_le_of_lt (List.toFinset_card_le _) small
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨i,fun h => hi (List.mem_toFinset.mpr h)⟩

lemma no_triangle (size : Fintype.card I = 5) {a b c : I}
    (ab : R a b) (bc : R b c) (ca : R c a) : False := by
  have nab : a ≠ b := fun h => P.loop b (h ▸ ab)
  have nbc : b ≠ c := fun h => P.loop c (h ▸ bc)
  have nca : c ≠ a := fun h => P.loop a (h ▸ ca)
  obtain ⟨d,hd⟩ := extend size [a,b,c] (by simp)
  obtain ⟨e,he⟩ := extend size [d,a,b,c] (by simp)
  have all := unpack (a:=e) (b:=d) (c:=a) (d:=b) (e:=c) size
    (List.nodup_cons.mpr ⟨he,List.nodup_cons.mpr ⟨hd,by simp [nab,nbc,nca.symm]⟩⟩)
  have only (x : I) (h : R d x) : x = e := by
    rcases all x with h'|rfl|rfl|rfl|rfl
    · exact h'
    · exact (P.loop _ h).elim
    · have := (exactly P ab (P.symm ca) nbc _).mp (P.symm h)
      simp at hd
      exact (this.elim hd.2.1 hd.2.2).elim
    · have := (exactly P (P.symm ab) bc nca.symm _).mp (P.symm h)
      simp at hd
      exact (this.elim hd.1 hd.2.2).elim
    · have := (exactly P ca (P.symm bc) nab _).mp (P.symm h)
      simp at hd
      exact (this.elim hd.1 hd.2.1).elim
  obtain ⟨i,j,ne,h⟩ := P.two d
  exact ne ((only i ((h i).mpr (.inl rfl))).trans (only j ((h j).mpr (.inr rfl))).symm)

lemma order (size : Fintype.card I = 5) {a b : I} (ab : R a b) :
    ∃ p : Fin 5 ≃ I, p 0 = a ∧ p 1 = b ∧ ∀ i, R (p i) (p (i+1)) := by
  obtain ⟨c,cb,ca,bc,_⟩ := other P (P.symm ab)
  obtain ⟨d,dc,db,cd,_⟩ := other P (P.symm bc)
  have ba : b ≠ a := fun h => P.loop a (h ▸ ab)
  have da : d ≠ a := fun h => no_triangle P size ab bc (h ▸ cd)
  obtain ⟨e,he⟩ := extend size [a,b,c,d] (by simp)
  simp at he
  have nd : [a,b,c,d,e].Nodup := by
    simp [ba.symm,ca.symm,cb.symm,da.symm,db.symm,dc.symm,Ne.symm he.1,Ne.symm he.2.1,
      Ne.symm he.2.2.1,Ne.symm he.2.2.2]
  have all := unpack size nd
  have ends (x : I) (h : R e x) : x = a ∨ x = d := by
    rcases all x with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · have := (exactly P (P.symm ab) bc ca.symm _).mp (P.symm h)
      exact (this.elim he.1 he.2.2.1).elim
    · have := (exactly P (P.symm bc) cd db.symm _).mp (P.symm h)
      exact (this.elim he.2.1 he.2.2.2).elim
    · exact .inr rfl
    · exact (P.loop _ h).elim
  obtain ⟨x,y,ne,f⟩ := P.two e
  have hx := ends x ((f x).mpr (.inl rfl))
  have hy := ends y ((f y).mpr (.inr rfl))
  have de : R d e := P.symm ((f d).mpr (by grind))
  have ea : R e a := (f a).mpr (by grind)
  let p := Equiv.ofBijective [a,b,c,d,e].get ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨List.nodup_iff_injective_get.mp nd,by rw [Fintype.card_fin,size]; rfl⟩)
  refine ⟨p,rfl,rfl,fun i => ?_⟩
  fin_cases i
  · exact ab
  · exact bc
  · exact cd
  · exact de
  · exact ea

end Five

variable {G : Presentation m}

private def Adj (G : Presentation m) (a b : Vertices G) : Prop :=
  b ∈ neighbours G a

private lemma adj_iff {a b : Vertices G} :
    Adj G a b ↔ b ≠ a ∧ ∃ e, e ∈ starList (G.stars.get a) ∧ e ∈ starList (G.stars.get b) := by
  unfold Adj neighbours
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

private lemma adj_symm {a b : Vertices G} (h : Adj G a b) : Adj G b a := by
  obtain ⟨ne,e,h₁,h₂⟩ := adj_iff.mp h
  exact adj_iff.mpr ⟨ne.symm,e,h₂,h₁⟩

private lemma adj_active {H : Model G} (real : Realizes H) {a b : Vertices G} :
    Adj G a b ↔ b ≠ a ∧ ∃ e, H.Incident a e ∧ H.Incident b e := by
  rw [adj_iff]
  constructor
  · rintro ⟨ne,e,h₁,h₂⟩
    have active : incident G.stars e := ⟨_,G.stars.get_mem a,by simpa [starList,touches] using h₁⟩
    exact ⟨ne,⟨e,active⟩,(real _ _).mpr h₁,(real _ _).mpr h₂⟩
  · rintro ⟨ne,e,h₁,h₂⟩
    exact ⟨ne,e.val,(real _ _).mp h₁,(real _ _).mp h₂⟩

private structure Frame (G : Presentation m) where
  v : Bool × Fin 5 ≃ Vertices G
  spoke : ∀ s i, Adj G (v (s,i)) (v (!s,i))
  across : ∀ s i j, Adj G (v (s,i)) (v (!s,j)) → i = j

private theorem endpoints {H : Model G} {a b : Vertices G} {e}
    (ne : b ≠ a) (ha : H.Incident a e) (hb : H.Incident b e) :
    (H.left e = a ∧ H.right e = b) ∨ (H.left e = b ∧ H.right e = a) := by
  unfold Incident at *
  grind

private theorem makeFrame {H : Model G} (real : Realizes H) (M : H.Matching)
    (S : Finset (Vertices G)) (ten : G.stars.length = 10) (eq : H.cut S = M.val)
    (size : M.val.card = 5) : Nonempty (Frame G) := by
  let p : Fin 5 ≃ ↥M.val := (Fintype.equivFinOfCardEq ((Fintype.card_coe M.val).trans size)).symm
  let e (i) := (p i).val
  have on (i) : e i ∈ M.val := (p i).property
  have cross (i) : H.Crosses S (e i) := (H.mem_cut _ _).mp (eq.symm ▸ on i)
  let f (s : Bool × Fin 5) :=
    if decide (H.left (e s.2) ∈ S) = s.1 then H.left (e s.2) else H.right (e s.2)
  have inc (s : Bool × Fin 5) : H.Incident (f s) (e s.2) := by
    unfold Incident f
    split <;> simp
  have side (s : Bool × Fin 5) : decide (f s ∈ S) = s.1 := by
    obtain ⟨s,i⟩ := s
    rcases cross i with ⟨hl,hr⟩|⟨hl,hr⟩ <;> cases s <;> simp [f,hl,hr]
  have same {s : Bool × Fin 5} {d} (hd : d ∈ M.val) (h : H.Incident (f s) d) : d = e s.2 :=
    (M.property _).unique ⟨hd,h⟩ ⟨on _,inc s⟩
  have inj : Function.Injective f := by
    intro a b h
    exact Prod.ext ((side a).symm.trans ((congrArg (fun v => decide (v ∈ S)) h).trans (side b)))
      (p.injective (Subtype.ext (same (s:=b) (on a.2) (h ▸ inc a : H.Incident (f b) (e a.2)))))
  let v := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [Vertices,ten]⟩)
  have diff (s : Bool) (i j) : v (!s,j) ≠ v (s,i) := by
    intro h
    have := congrArg Prod.fst (v.injective h)
    cases s <;> contradiction
  refine ⟨v,fun s i => (adj_active real).mpr ⟨diff _ _ _,e i,inc _,inc _⟩,?_⟩
  intro s i j h
  obtain ⟨ne,d,a,b⟩ := (adj_active real).mp h
  have sep : decide (v (s,i) ∈ S) ≠ decide (v (!s,j) ∈ S) := by
    change decide (f (s,i) ∈ S) ≠ decide (f (!s,j) ∈ S)
    rw [side,side]
    cases s <;> simp
  have hd : d ∈ M.val := by
    rw [← eq,mem_cut]
    unfold Crosses
    rcases endpoints ne a b with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rw [hl,hr] <;> grind
  exact p.injective (Subtype.ext ((same (s:=(s,i)) hd a).symm.trans (same (s:=(!s,j)) hd b)))

private def Frame.row (w : Frame G) (s : Bool) (i j : Fin 5) := Adj G (w.v (s,i)) (w.v (s,j))

private theorem Frame.polygon (w : Frame G) (bar : BarrierLeaf G) (s : Bool) :
    Five.Polygon (w.row s) := by
  refine ⟨fun h => adj_symm h,fun _ h => (adj_iff.mp h).1 rfl,?_⟩
  intro i
  let N := (neighbours G (w.v (s,i))).erase (w.v (!s,i))
  have size : N.card = 2 := by
    rw [Finset.card_erase_of_mem (w.spoke s i),(bar.simple _).1]
  have side (x) (hx : x ∈ N) : ∃ j, x = w.v (s,j) := by
    obtain ⟨⟨t,j⟩,rfl⟩ := w.v.surjective x
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hx
    by_cases e : t = s
    · exact ⟨j,by rw [e]⟩
    have flip : t = !s := by cases t <;> cases s <;> simp_all
    subst t
    exact (ne (congrArg (fun l => w.v (!s,l)) (w.across s i j h).symm)).elim
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp size
  obtain ⟨j,rfl⟩ := side a (by simp [eq])
  obtain ⟨k,rfl⟩ := side b (by simp [eq])
  refine ⟨j,k,fun h => ne (by rw [h]),fun x => ?_⟩
  have diff : w.v (s,x) ≠ w.v (!s,i) := by simp
  have iff : w.row s i x ↔ w.v (s,x) ∈ N := by simp [N,diff,Frame.row,Adj]
  rw [iff,eq]
  simp

private theorem disjoint_mates {H : Model G} (real : Realizes H)
    (bar : BarrierLeaf G) (f g : Vertices G → Vertices G)
    (a : ∀ v, Adj G v (f v)) (b : ∀ v, Adj G v (g v))
    (ff : Function.Involutive f) (gg : Function.Involutive g)
    (ne : ∀ v, f v ≠ g v) : G.MatchingLatticeOne := by
  let selected (r : Vertices G → Vertices G) := Finset.univ.filter
    (fun e => r (H.left e) = H.right e)
  have ok (r) (adj : ∀ v, Adj G v (r v)) (inv : Function.Involutive r) :
      H.IsPerfectMatching (selected r) := by
    intro v
    obtain ⟨diff,e,hv,hw⟩ := (adj_active real).mp (adj v)
    refine ⟨e,⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hv⟩,?_⟩
    · rcases endpoints diff hv hw with ⟨l,t⟩|⟨l,t⟩ <;> rw [l,t]
      exact inv _
    · rintro d ⟨hd,h⟩
      have he := (Finset.mem_filter.mp hd).2
      have hd' : H.Incident (r v) d := by
        rcases h with h|h
        · exact .inr (by rw [← h,he])
        · exact .inl (by rw [← h,← he,inv _])
      exact Subtype.ext (((bar.simple v).2 _ (adj v)).unique
        ⟨(real _ _).mp h,(real _ _).mp hd'⟩ ⟨(real _ _).mp hv,(real _ _).mp hw⟩)
  exact lattice_of_disjoint real bar.terminal.distinct ⟨_,ok f a ff⟩ ⟨_,ok g b gg⟩
    (Finset.disjoint_left.mpr fun e h k => ne (H.left e)
      ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp k).2.symm))

/-- Omit vertex zero on each ring, or omit vertex one. The two remaining
paths have disjoint alternating pairings, and the two spokes differ. -/
private def pairOn (b : Bool) (x : Bool × Fin 5) : Bool × Fin 5 :=
  if x.2 = (if b then 1 else 0) then (!x.1,x.2) else
    (x.1, (if b then ![4,1,3,2,0] else ![0,2,1,4,3]) x.2)

private theorem pair_rules :
    (∀ b x, pairOn b (pairOn b x) = x) ∧
    (∀ x, pairOn false x ≠ pairOn true x) ∧
    (∀ b x, pairOn b x = (!x.1,x.2) ∧ (x.2 = 0 ∨ x.2 = 1) ∨
      pairOn b x = (x.1,x.2+1) ∨ ∃ j, j+1 = x.2 ∧ pairOn b x = (x.1,j)) := by decide

private theorem common_pair {H : Model G} (real : Realizes H) (w : Frame G)
    (bar : BarrierLeaf G) {a b : Fin 5} (shared : ∀ s, w.row s a b) : G.MatchingLatticeOne := by
  choose p zero one next using fun s => Five.order (w.polygon bar s) (Fintype.card_fin _) (shared s)
  let re : Equiv.Perm (Bool × Fin 5) :=
    ⟨fun x => (x.1,p x.1 x.2),fun x => (x.1,(p x.1).symm x.2),
      by rintro ⟨s,i⟩; simp,by rintro ⟨s,i⟩; simp⟩
  let v := re.trans w.v
  let f (t : Bool) (x) := v (pairOn t (v.symm x))
  have mate (t x) : f t (v x) = v (pairOn t x) := by simp [f]
  have inv (t) : Function.Involutive (f t) := by
    intro x
    simp [f,pair_rules.1]
  have diff (x) : f false x ≠ f true x := fun h =>
    pair_rules.2.1 (v.symm x) (v.injective h)
  have edge (t x) : Adj G x (f t x) := by
    obtain ⟨⟨s,i⟩,rfl⟩ := v.surjective x
    rw [mate]
    rcases pair_rules.2.2 t (s,i) with ⟨h,hi⟩|h|⟨j,hj,h⟩
    · rw [h]
      change Adj G (w.v (s,p s i)) (w.v (!s,p (!s) i))
      change i = 0 ∨ i = 1 at hi
      rcases hi with rfl|rfl
      · rw [zero,zero]; exact w.spoke _ _
      · rw [one,one]; exact w.spoke _ _
    · rw [h]
      exact next s i
    · rw [h]
      change j+1 = i at hj
      subst i
      exact adj_symm (next s j)
  exact disjoint_mates real bar _ _ (edge false) (edge true) (inv false) (inv true) diff

private abbrev Point := Bool × Fin 5

private def label : Fin petersen.stars.length → Point :=
  ![(false,0),(false,1),(false,2),(false,3),(false,4),
    (true,0),(true,1),(true,2),(true,3),(true,4)]

private def fromEnd : Fin 15 → Point :=
  ![(false,0),(false,1),(false,2),(false,3),(false,4),
    (true,0),(true,2),(true,4),(true,1),(true,3),
    (false,0),(false,1),(false,2),(false,3),(false,4)]

private def toEnd : Fin 15 → Point :=
  ![(false,1),(false,2),(false,3),(false,4),(false,0),
    (true,2),(true,4),(true,1),(true,3),(true,0),
    (true,0),(true,1),(true,2),(true,3),(true,4)]

set_option maxHeartbeats 1000000 in
private theorem table :
    Function.Bijective label ∧
    (∀ e f, (fromEnd e = fromEnd f ∧ toEnd e = toEnd f) ∨
      (fromEnd e = toEnd f ∧ toEnd e = fromEnd f) → e = f) ∧
    (∀ i e, e ∈ starList (petersen.stars.get i) →
      fromEnd e = label i ∨ toEnd e = label i) ∧
    (∀ i, (starList (petersen.stars.get i)).Nodup) ∧
    (∀ e, ∃ i, (fromEnd e = (false,i) ∧ toEnd e = (false,i+1)) ∨
      (fromEnd e = (true,i) ∧ toEnd e = (true,i+2)) ∨
      (fromEnd e = (false,i) ∧ toEnd e = (true,i))) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

private theorem sorted_star {s t : Star m} (hs : (starList s).Nodup)
    (ht : (starList t).Nodup) (sub : ∀ e ∈ starList s, e ∈ starList t) :
    (starList s).mergeSort = (starList t).mergeSort := by
  have same : (starList s).toFinset = (starList t).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun e h => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp h))
    · rw [List.toFinset_card_of_nodup hs,List.toFinset_card_of_nodup ht]
      exact le_rfl
  have h := (List.perm_ext_iff_of_nodup hs ht).mpr (fun x => by
    rw [← List.mem_toFinset,same,List.mem_toFinset])
  exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) _)
    (List.pairwise_mergeSort' (· ≤ ·) _)
    ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm))

/-- Transport the Petersen incidence table to the retained edge labels.
No numbering of the inactive coordinates is needed. -/
private theorem identify {H : Model G} (real : Realizes H) (dist : DistinctStars G)
    (v : Point ≃ Vertices G) (adj : ∀ e, Adj G (v (fromEnd e)) (v (toEnd e))) :
    IsPetersen G := by
  obtain ⟨bij,unique,mem,nodup,_⟩ := table
  choose d start finish using fun e => ((adj_active real).mp (adj e)).2
  have ends (e) := endpoints ((adj_iff.mp (adj e)).1) (start e) (finish e)
  let edge := fun e => (d e).val
  have inj : Function.Injective edge := by
    intro e f h
    have eq : d e = d f := Subtype.ext h
    have left := ends e
    rw [eq] at left
    apply unique
    rcases left with ⟨l,r⟩|⟨l,r⟩ <;> rcases ends f with ⟨l',r'⟩|⟨l',r'⟩
    · exact .inl ⟨v.injective (l.symm.trans l'),v.injective (r.symm.trans r')⟩
    · exact .inr ⟨v.injective (l.symm.trans l'),v.injective (r.symm.trans r')⟩
    · exact .inr ⟨v.injective (r.symm.trans r'),v.injective (l.symm.trans l')⟩
    · exact .inl ⟨v.injective (r.symm.trans r'),v.injective (l.symm.trans l')⟩
  let f := (Equiv.ofBijective label bij).trans v
  let row := fun s : Star m => (starList s).mergeSort
  have rows (i) : row (mapStar edge (petersen.stars.get i)) = row (G.stars.get (f i)) := by
    apply sorted_star
    · exact (nodup i).map inj
    · simpa [starList,and_assoc] using dist _ (G.stars.get_mem (f i))
    · intro x hx
      change x ∈ (starList (petersen.stars.get i)).map edge at hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      apply (real _ (d e)).mp
      change H.Incident (v (label i)) (d e)
      rcases mem i e he with h|h
      · rw [← h]; exact start _
      · rw [← h]; exact finish _
  have verts : ((List.finRange _).map f).Perm (List.finRange _) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map f.injective)
      (List.nodup_finRange _)).mpr
    intro a
    obtain ⟨i,rfl⟩ := f.surjective a
    simp
  have perm := (verts.map G.stars.get).map row
  rw [List.map_get_finRange,List.map_map,List.map_map] at perm
  refine ⟨edge,fun _ _ h => inj h,?_⟩
  have h := (List.map_get_finRange petersen.stars)
  have hrows : petersen.stars.map (fun s => row (mapStar edge s)) =
      (List.finRange _).map (fun i => row (G.stars.get (f i))) := by
    conv_lhs => rw [← h,List.map_map]
    exact List.map_congr_left (fun i _ => rows i)
  change (petersen.stars.map (fun s => row (mapStar edge s))).Perm (G.stars.map row)
  rw [hrows]
  exact perm

private theorem complementary {H : Model G} (real : Realizes H)
    (w : Frame G) (bar : BarrierLeaf G) (fail : ¬ G.MatchingLatticeOne) : IsPetersen G := by
  have no (i j) (a : w.row false i j) (b : w.row true i j) : False :=
    fail (common_pair real w bar (a:=i) (b:=j) (by rintro (_|_); exact a; exact b))
  obtain ⟨b,_,_,adj⟩ := (w.polygon bar false).two 0
  obtain ⟨p,_,_,next⟩ := Five.order (w.polygon bar false) (Fintype.card_fin _)
    ((adj b).mpr (.inl rfl))
  have skip (i) : w.row true (p i) (p (i+2)) := by
    obtain ⟨a,b,ne,iff⟩ := (w.polygon bar true).two (p i)
    obtain ⟨j,rfl⟩ := p.surjective a
    obtain ⟨k,rfl⟩ := p.surjective b
    have out (x) (h : w.row true (p i) (p x)) : x ≠ i ∧ x ≠ i+1 ∧ x+1 ≠ i := by
      refine ⟨fun eq => (w.polygon bar true).loop _ (eq ▸ h),fun eq => no _ _ (next i) (eq ▸ h),?_⟩
      intro eq
      exact no _ _ (next x) ((w.polygon bar true).symm (eq.symm ▸ h))
    have cases5 : ∀ a b c : Fin 5, b ≠ c → (b ≠ a ∧ b ≠ a+1 ∧ b+1 ≠ a) →
        (c ≠ a ∧ c ≠ a+1 ∧ c+1 ≠ a) → a+2 = b ∨ a+2 = c := by decide
    exact (iff _).mpr ((cases5 i j k (fun eq => ne (congrArg p eq))
      (out j ((iff _).mpr (.inl rfl))) (out k ((iff _).mpr (.inr rfl)))).imp
        (congrArg p) (congrArg p))
  let v := (Equiv.prodCongr (Equiv.refl Bool) p).trans w.v
  apply identify real bar.terminal.distinct v
  intro e
  obtain ⟨i,h⟩ := table.2.2.2.2 e
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact next i
  · exact skip i
  · exact w.spoke false (p i)

/-- Every failure on at most ten vertices is a labelled Petersen leaf. -/
theorem petersen_of_small_failure (term : TerminalComponent G) (law : UniformLaw G)
    (small : G.stars.length ≤ 10) (fail : ¬ G.MatchingLatticeOne) : IsPetersen G := by
  have bar := lattice_barrier_leaf term law fail
  have ten := le_antisymm small bar.lower
  obtain ⟨H,real,M,S,_,_,_,big,left,_,tenCase,_⟩ := bar.obstruction
  obtain ⟨five,_,cut⟩ := tenCase ten
  obtain ⟨w⟩ := makeFrame real M S ten cut (by rw [← cut]; omega)
  exact complementary real w bar fail

theorem odd_cover_through_ten (term : TerminalComponent G) (law : UniformLaw G)
    (small : G.stars.length ≤ 10) (np : ¬ IsPetersen G) : OddMatchingCover G :=
  odd_cover_of_lattice_one term.distinct
    (of_not_not (fun h => np (petersen_of_small_failure term law small h)))

open BridgelessMatching

/-- Any unresolved leaf of any order has at least twelve vertices and
the separating-cut structure. -/
def LargeBarrier (G : Presentation m) : Prop :=
  BarrierLeaf G ∧ 12 ≤ G.stars.length ∧ ¬ IsPetersen G

theorem lattice_or_large (term : TerminalComponent G) (law : UniformLaw G)
    (np : ¬ IsPetersen G) (fail : ¬ G.MatchingLatticeOne) : LargeBarrier G := by
  have lt : 10 < G.stars.length := lt_of_not_ge
    (fun small => np (petersen_of_small_failure term law small fail))
  obtain ⟨k,hk⟩ := even_vertices term.ends
  exact ⟨lattice_barrier_leaf term law fail,by omega,np⟩

/-- The integral and binary conclusions hold simultaneously for any
decomposition avoiding the remaining barriers, with no order bound on G. -/
theorem decomposition_without_large (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected)
    (t : Tree G) (none : ¬ SomeLeaf LargeBarrier t) :
    (G.MatchingLatticeOne ↔ ¬ SomeLeaf IsPetersen t) ∧
      (OddMatchingCover G ↔ ¬ SomeLeaf IsPetersen t) := by
  have lift {P : Presentation m} (tree : Tree P) (law : UniformLaw P)
      (hs : AllLeaves TerminalComponent tree) (no : ¬ SomeLeaf LargeBarrier tree)
      (np : ¬ SomeLeaf IsPetersen tree) : AllLeaves Presentation.MatchingLatticeOne tree := by
    induction tree with
    | leaf => exact of_not_not (fun h => no (lattice_or_large hs law np h))
    | branch d _ _ l r =>
      exact ⟨l (law.left d) hs.1 (fun h => no (.inl h)) (fun h => np (.inl h)),
        r (law.right d) hs.2 (fun h => no (.inr h)) (fun h => np (.inr h))⟩
  have one (np : ¬ SomeLeaf IsPetersen t) := (lattice_one_iff_all_leaves t).mpr
    (lift t (Edmonds.uniformLaw I hb) (connected_matching_covered_leaves I hb conn t) none np)
  exact ⟨⟨lattice_one_excludes_petersen I conn t,one⟩,⟨fun odd found =>
    (rank_one_iff_no_odd_matching_cover G).mp (rank_one_of_petersen_leaf t found) odd,
    fun np => odd_cover_of_lattice_one I.distinct (one np)⟩⟩

end HomologicalSnark.CutDecomposition
end
