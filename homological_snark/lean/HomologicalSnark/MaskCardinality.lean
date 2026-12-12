import HomologicalSnark.SignedDarts
import HomologicalSnark.BlanusaCycleCounts

/-! Counts of cycles in the kernel of a surjective class map.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationMasks
open Presentation BlanusaCensus BinarySubspaces CutElimination

theorem codewords_length (c : Chart) (z : X) : (codewords c z).length = 1024 := by
  simp only [codewords,List.length_append,List.length_map,vectors,List.length_ofFn]

variable {G : Presentation 27} {c : Chart} {z : X}

def FullChart (G : Presentation 27) (c : Chart) (z : X) :=
  Coordinates c G ∧ G.IsCycle z ∧ ((vectors 9).all fun v => c.embed v != z) = true ∧
    Nat.card G.Cycle = 1024

set_option maxHeartbeats 5000000 in
theorem fullOne : FullChart blanusaOne BlanusaCensus.first 0x98c :=
  ⟨first_coordinates,by decide,by decide +kernel,blanusaOne_cycle_card⟩

set_option maxHeartbeats 5000000 in
theorem fullTwo : FullChart blanusaTwo BlanusaCensus.second 0xf8 :=
  ⟨second_coordinates,by decide,by decide +kernel,blanusaTwo_cycle_card⟩

theorem FullChart.nodup (h : FullChart G c z) : (codewords c z).Nodup := by
  have nd : (vectors 9).Nodup := by
    unfold vectors
    apply List.nodup_ofFn.mpr
    intro i j e
    simpa using congrArg BitVec.toFin e
  have a : Function.Injective c.embed := fun _ _ e => h.1.injective e
  have b : Function.Injective (fun u => z ^^^ c.embed u) :=
    fun _ _ e => a ((BitVec.xor_right_inj z).mp e)
  refine List.nodup_append.mpr ⟨nd.map a,nd.map b,?_⟩
  rintro w l w' r rfl
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp l
  obtain ⟨v,_,e⟩ := List.mem_map.mp r
  apply bne_iff_ne.mp (List.all_eq_true.mp h.2.2.1 (u ^^^ v) (mem_vectors _))
  rw [h.1.additive,← e,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem FullChart.cycle (h : FullChart G c z) {x} (m : x ∈ codewords c z) : G.IsCycle x := by
  have span (a) (ha : FactorSpan G a) : G.IsCycle a := by
    induction ha with
    | zero => exact G.zero_isCycle
    | factor t => exact t.isCycle
    | add _ _ u v => exact xor_isCycle u v
  have inside (u) := span _ ((h.1.span_eq _).mpr ⟨u,rfl⟩)
  rcases List.mem_append.mp m with a|a
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
    exact inside u
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
  exact xor_isCycle h.2.1 (inside u)

theorem FullChart.count (h : FullChart G c z) (p : X → Bool) :
    (codewords c z).countP p = Nat.card {x : G.Cycle // p x.val = true} := by
  letI : Finite G.Cycle := Finite.of_injective (fun x : G.Cycle => x.val.toFin)
    (fun _ _ q => Subtype.ext (BitVec.eq_of_toNat_eq (congrArg Fin.val q)))
  let L := codewords c z
  let toC (x : ↥L.toFinset) : G.Cycle := ⟨x.val,h.cycle (List.mem_toFinset.mp x.property)⟩
  have inj : Function.Injective toC := fun _ _ eq => Subtype.ext (congrArg (fun x : G.Cycle => x.val) eq)
  have card : Nat.card ↥L.toFinset = Nat.card G.Cycle := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup h.nodup,
      codewords_length,h.2.2.2]
  have onto := (Nat.bijective_iff_injective_and_card toC).mpr ⟨inj,card⟩
  let f (x : ↥(L.filter p).toFinset) : {x : G.Cycle // p x.val = true} :=
    let t := List.mem_filter.mp (List.mem_toFinset.mp x.property)
    ⟨⟨x.val,h.cycle t.1⟩,t.2⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => Subtype.ext (congrArg (fun x : {x : G.Cycle // p x.val = true} => x.val.val) e),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := onto.2 x
    exact ⟨⟨a.val,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp a.property,hx⟩)⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup (h.nodup.filter p),List.countP_eq_length_filter]

theorem FullChart.fibre_count (h : FullChart G c z)
    {Y : Type} [AddCommGroup Y] (two : ∀ y : Y, y + y = 0)
    (f : G.Cycle → Y) (onto : Function.Surjective f)
    (add : ∀ a b, f (cycleSum a b) = f a + f b)
    (p : X → Bool) (ker : ∀ x : G.Cycle, p x.val = true ↔ f x = 0)
    (r : Nat) (dim : Nat.card Y = 2^r) (le : r ≤ 10) :
    (codewords c z).countP p = 2^(10-r) := by
  rw [h.count]
  choose u hu using onto
  let fibres := {x : G.Cycle // p x.val = true}
  let forward (a : Y × fibres) := cycleSum (u a.1) a.2.val
  let back (x : G.Cycle) : Y × fibres :=
    ⟨f x,cycleSum (u (f x)) x,(ker _).mpr (by rw [add,hu,two])⟩
  have cancel (a b : G.Cycle) : cycleSum a (cycleSum a b) = b := by
    apply Subtype.ext
    simp [cycleSum,← BitVec.xor_assoc]
  have left : Function.LeftInverse back forward := by
    rintro ⟨a,b⟩
    have eq : f (cycleSum (u a) b.val) = a := by
      rw [add,hu,(ker _).mp b.property,add_zero]
    apply Prod.ext
    · exact eq
    · apply Subtype.ext
      change cycleSum (u (f (cycleSum (u a) b.val))) (cycleSum (u a) b.val) = b.val
      rw [eq,cancel]
  have right : Function.RightInverse back forward := fun x => cancel _ _
  have card := Nat.card_congr (show (Y × fibres) ≃ G.Cycle from ⟨forward,back,left,right⟩)
  rw [Nat.card_prod,dim,h.2.2.2] at card
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
  rw [← Nat.pow_add,Nat.add_sub_of_le le]
  exact card

end HomologicalSnark.RotationMasks
