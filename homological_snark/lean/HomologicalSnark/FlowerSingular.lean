import HomologicalSnark.GraphRealization
import HomologicalSnark.FlowerRank

/-! The twisted Flower graph as a topological graph of intervals. Its edge
cycles give singular classes under every continuous map.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory
open scoped Simplicial

namespace HomologicalSnark.FlowerSingular
open FlowerCells Singular

private def swapStrand (j : Fin 3) : Fin 3 := if j = 0 then 1 else if j = 1 then 0 else 2

abbrev Vertex (k : Nat) := Fin k × Option (Fin 3)
abbrev Edge (k : Nat) := Fin k × Bool × Fin 3

/-- A true edge bit selects a spoke. The outgoing links at the last petal
interchange strands zero and one and fix strand two. -/
def ends (k : Nat) [NeZero k] (e : Edge k) (i : Fin 2) : Vertex k :=
  if i = 0 then (e.1, some e.2.2)
  else if e.2.1 then (e.1, none)
  else if h : e.1.val+1 < k then (⟨e.1.val+1,h⟩,some e.2.2)
  else (0,some (swapStrand e.2.2))

noncomputable abbrev realization (k : Nat) [NeZero k] := graphSpace (ends k)

private def selectBit {A : Type} [Zero A] (b : Bool) (a : A) : A := if b then a else 0

private def readBits {A : Type} [AddCommMonoid A] (p : Link) (v : Fin 3 → A) :=
  ∑ j, selectBit (p.getLsbD j.val) (v j)

private theorem read_xor {A : Type} [AddCommGroup A] [Module F₂ A] (p q : Link) (v : Fin 3 → A) :
    readBits (p ^^^ q) v = readBits p v + readBits q v := by
  unfold readBits
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [BitVec.getLsbD_xor]
  cases p.getLsbD j.val <;> cases q.getLsbD j.val <;> simp [selectBit,add_self_mod_two]

private theorem read_add {A : Type} [AddCommMonoid A] (p : Link) (v w : Fin 3 → A) :
    readBits p (fun j => v j + w j) = readBits p v + readBits p w := by
  unfold readBits
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases p.getLsbD j.val <;> simp [selectBit]

private theorem read_even {A : Type} [AddCommGroup A] [Module F₂ A] (p : Link)
    (h : FlowerCells.parity p = false) (a : A) : readBits p (fun _ => a) = 0 := by
  simp only [readBits,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl]
  unfold FlowerCells.parity at h
  cases e₀ : p.getLsbD 0 <;> cases e₁ : p.getLsbD 1 <;> cases e₂ : p.getLsbD 2 <;>
    simp_all [selectBit,add_self_mod_two]

private theorem read_seam {A : Type} [AddCommMonoid A] (p : Link) (v : Fin 3 → A) :
    readBits (seam p) (v ∘ swapStrand) = readBits p v := by
  have bits : ∀ p : Link, (seam p).getLsbD 0 = p.getLsbD 1 ∧
    (seam p).getLsbD 1 = p.getLsbD 0 ∧ (seam p).getLsbD 2 = p.getLsbD 2 := by decide
  obtain ⟨h₀,h₁,h₂⟩ := bits p
  simp only [readBits,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
    Function.comp_apply]
  rw [h₀,h₁,h₂]
  change (_ + _ + _) = _
  simp [swapStrand,add_comm,add_assoc]

private theorem read_comp {A B C : ModuleCat F₂} (p : Link) (v : Fin 3 → (A ⟶ B)) (d : B ⟶ C) :
    readBits p v ≫ d = readBits p (fun j => v j ≫ d) := by
  unfold readBits
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  cases p.getLsbD j.val <;> simp [selectBit]

variable {k : Nat} [NeZero k] {Y : TopCat.{0}} (f : realization k ⟶ Y)

private noncomputable def vertex (v : Vertex k) : coeff ⟶ (chains Y).X 0 :=
  (Sing Y).ιChainComplex ((TopCat.toSSet.map f).app _ (point (ends k) v))

noncomputable def edgePath (e : Edge k) : (Sing Y) _⦋1⦌ :=
  (TopCat.toSSet.map f).app _ (interval (ends k) e)

private noncomputable def edge (e : Edge k) : coeff ⟶ (chains Y).X 1 :=
  (Sing Y).ιChainComplex (edgePath f e)

private theorem edge_boundary (e : Edge k) :
    edge f e ≫ (chains Y).d 1 0 = vertex f (ends k e 0) + vertex f (ends k e 1) := by
  have neg (a : coeff ⟶ (chains Y).X 0) : -a = a := neg_eq_of_add_eq_zero_left (add_self_mod_two a)
  simp [edge,edgePath,vertex,SSet.ιChainComplex_d,Fin.sum_univ_two,← SSet.δ_naturality_apply,interval_face,neg]

private noncomputable def frame (i : Nat) (j : Fin 3) : coeff ⟶ (chains Y).X 0 :=
  vertex f (Fin.ofNat k i,some (if i = k then swapStrand j else j))

private noncomputable def petal (i : Nat) (s : Cell) : coeff ⟶ (chains Y).X 1 :=
  readBits s.link (fun j => edge f (Fin.ofNat k i,false,j)) +
    readBits s.spoke (fun j => edge f (Fin.ofNat k i,true,j))

private theorem link_ends (i : Nat) (hi : i < k) (j : Fin 3) :
    edge f (Fin.ofNat k i,false,j) ≫ (chains Y).d 1 0 = frame f i j + frame f (i+1) j := by
  rw [edge_boundary]
  by_cases h : i+1 < k
  · simp [ends,frame,h,hi.ne,h.ne,Fin.ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt h]
  · have eq : i+1 = k := by omega
    simp [ends,frame,hi.ne,eq,Fin.ofNat,Nat.mod_eq_of_lt hi]

private theorem spoke_ends (i : Nat) (hi : i < k) (j : Fin 3) :
    edge f (Fin.ofNat k i,true,j) ≫ (chains Y).d 1 0 =
      frame f i j + vertex f (Fin.ofNat k i,none) := by
  simp [edge_boundary,ends,frame,hi.ne]

private theorem petal_boundary (i : Nat) (hi : i < k) (p : Link) (s : Cell) (h : cycleAt p s) :
    petal f i s ≫ (chains Y).d 1 0 = readBits p (frame f i) + readBits s.link (frame f (i+1)) := by
  have sp := ((cycle_rule p s.link s.spoke).mp h).1
  simp only [petal,Preadditive.add_comp,read_comp,link_ends f i hi,spoke_ends f i hi,read_add]
  rw [read_even s.spoke h.1,add_zero,sp,read_xor]
  generalize readBits s.link (frame f i) = a
  generalize readBits s.link (frame f (i+1)) = b
  generalize readBits p (frame f i) = c
  calc (a+b)+(c+a) = (a+a)+(c+b) := by ac_rfl
       _ = c+b := by rw [add_self_mod_two,zero_add]

private noncomputable def walkChain (i : Nat) (xs : List Cell) : coeff ⟶ (chains Y).X 1 :=
  match xs with
  | [] => 0
  | s :: ss => petal f i s + walkChain (i+1) ss

private theorem trail_boundary {ss : List Cell} {p q : Link} (h : Trail cycleAt p ss q)
    (i : Nat) (bound : i+ss.length ≤ k) :
    walkChain f i ss ≫ (chains Y).d 1 0 = readBits p (frame f i) + readBits q (frame f (i+ss.length)) := by
  induction ss generalizing i p with
  | nil => cases h; simp [walkChain,add_self_mod_two]
  | cons s ss ih =>
    have lim : i+1+ss.length ≤ k := by simp only [List.length_cons] at bound; omega
    rw [walkChain,Preadditive.add_comp,petal_boundary f i (by omega) p s h.1,ih h.2 _ lim]
    rw [show i+(s::ss).length = i+1+ss.length by simp; omega]
    generalize readBits p (frame f i) = a
    generalize readBits s.link (frame f (i+1)) = b
    generalize readBits q (frame f (i+1+ss.length)) = c
    calc (a+b)+(b+c) = (b+b)+(a+c) := by ac_rfl
         _ = a+c := by rw [add_self_mod_two,zero_add]

private theorem closed (a : Space k) : walkChain f 0 a.val ≫ (chains Y).d 1 0 = 0 := by
  obtain ⟨p,h⟩ := a.property.2
  rw [trail_boundary f h 0 (by simp [a.property.1]),Nat.zero_add,a.property.1]
  have twist : frame f k = frame f 0 ∘ swapStrand := by
    funext j
    simp [frame,Fin.ofNat,Ne.symm (NeZero.ne k)]
  rw [twist,read_seam,add_self_mod_two]

noncomputable def flowerClass (a : Space k) : H₁ Y :=
  singularClass Y (walkChain f 0 a.val) (closed f a)

/-- The bit of a cycle on one labelled link or spoke. -/
def edgeBit (a : Space k) (e : Edge k) : Bool :=
  let c := a.val[e.1.val]'(a.property.1.symm ▸ e.1.isLt)
  (if e.2.1 then c.spoke else c.link).getLsbD e.2.2.val

private theorem indexed (xs : List Cell) (n : Nat) :
    walkChain f n xs = ∑ j : Fin xs.length, petal f (n+j.val) xs[j.val] := by
  induction xs generalizing n with
  | nil => simp [walkChain]
  | cons s ss ih =>
    have split := Fin.sum_univ_succ (fun j : Fin (ss.length+1) => petal f (n+j.val) (s::ss)[j.val])
    rw [walkChain,ih]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using split.symm

theorem walkChain_eq_edges (a : Space k) : walkChain f 0 a.val =
    ∑ e : Edge k, if edgeBit a e then (Sing Y).ιChainComplex (edgePath f e) else 0 := by
  have enumerate (n : Nat) (h : a.val.length = n) :
      walkChain f 0 a.val = ∑ j : Fin n, petal f j.val (a.val.get ⟨j.val,h.symm ▸ j.isLt⟩) := by
    subst n
    simpa using indexed f a.val 0
  rw [enumerate k a.property.1,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [petal,readBits,selectBit,edgeBit,edge,Fin.ofNat,Nat.mod_eq_of_lt i.isLt,add_comm]

theorem flowerClass_zero_of_boundary (a : Space k) (z : coeff ⟶ (chains Y).X 2)
    (hz : (∑ e : Edge k, if edgeBit a e then (Sing Y).ιChainComplex (edgePath f e) else 0) =
      z ≫ (chains Y).d 2 1) : flowerClass f a = 0 := by
  have eq := (walkChain_eq_edges f a).trans hz
  exact congrArg (fun g : coeff ⟶ H₁ Y => g (1 : F₂))
    ((chains Y).liftCycles_homologyπ_eq_zero_of_boundary _ 0 (ChainComplex.next_nat_succ 0) z eq)

private theorem walk_add (ss ts : List Cell) (h : ss.length = ts.length) (i : Nat) :
    walkChain f i (edgeXor ss ts) = walkChain f i ss + walkChain f i ts := by
  induction ss generalizing ts i with
  | nil => cases ts <;> simp_all [edgeXor,walkChain]
  | cons s ss ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      have ht : ss.length = ts.length := by simpa using h
      simp only [edgeXor,List.zipWith_cons_cons,walkChain,ih ts ht,petal,cellXor,read_xor]
      ac_rfl

theorem flowerClass_add (a b : Space k) : flowerClass f (addCycles a b) = flowerClass f a + flowerClass f b :=
  singularClass_add (walk_add f a.val b.val (a.property.1.trans b.property.1.symm) 0) _ _ _

theorem flowerClass_natural {Z : TopCat.{0}} (g : Y ⟶ Z) (a : Space k) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).map g)
      (flowerClass f a) = flowerClass (f ≫ g) a := by
  let D := (SSet.chainComplexMap (TopCat.toSSet.map g) coeff).f 1
  have one (e : Edge k) : edge f e ≫ D = edge (f ≫ g) e := by
    simp [edge,edgePath,D]
  have allEdges (xs : List Cell) (i : Nat) : walkChain f i xs ≫ D = walkChain (f ≫ g) i xs := by
    induction xs generalizing i with
    | nil => simp [walkChain]
    | cons s ss ih => simp only [walkChain,Preadditive.add_comp,petal,read_comp,one,ih]
  exact singularClass_natural g _ _ (allEdges a.val 0)

/-- An unconditional obstruction for all continuous maps of the Flower graph
into a space of finite first Betti number below 2k. -/
theorem flower_map_low_betti (large : 5 ≤ k) (odd : k%2 = 1) [Module.Finite F₂ (H₁ Y)]
    (low : Module.finrank F₂ (H₁ Y) < 2*k) :
    ∃ a b c : Space k, Factor a.val ∧ Factor b.val ∧ Factor c.val ∧
      flowerClass f a + flowerClass f b = flowerClass f c := by
  classical
  let L : FlowerCells.LinearMap k (Module.finrank F₂ (H₁ Y)) :=
    ⟨fun a => coord (flowerClass f a),fun a b => by rw [flowerClass_add,coord_add]⟩
  let faces := 2*k+2 - Module.finrank F₂ (H₁ Y)
  have euler : Module.finrank F₂ (H₁ Y) + faces = 2*k+2 := by dsimp [faces]; omega
  by_contra no
  apply flower_euler_obstruction large odd euler (by dsimp [faces]; omega) L
  intro a b c ha hb hc h
  apply no
  refine ⟨a,b,c,ha,hb,hc,coord_inj ?_⟩
  rw [coord_add]
  apply BitVec.xor_eq_zero_iff.mp
  rw [show 0#(Module.finrank F₂ (H₁ Y)) = (0 : BitVec (Module.finrank F₂ (H₁ Y))) from
    BitVec.eq_of_toNat_eq (by simp)]
  exact h

end HomologicalSnark.FlowerSingular
