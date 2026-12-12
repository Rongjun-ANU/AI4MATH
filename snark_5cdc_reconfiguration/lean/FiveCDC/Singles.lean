-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.ComponentsTable
namespace FiveCDC.Parallel
open scoped Classical
variable {E : Type} [Fintype E] {G : Code E} {sizes : List Nat} {n m : Nat}

def Alone (x : State G) := ∀ y, ¬ Adj x y

omit [Fintype E] in
theorem alone_iff (x : State G) : Alone x ↔ ∀ y, part x = part y → x = y := by
  constructor
  · intro h y q
    rw [connected_iff] at q
    induction q with
    | refl => rfl
    | tail _ e ih => exact False.elim (h _ (ih.symm ▸ e))
  intro h y q; exact q.1 (h _ ((connected_iff _ _).mpr (.single q)))

theorem size_one (x : State G) : size (part x) = 1 ↔ Alone x := by
  rw [size,← Finset.card_filter,Finset.card_eq_one,alone_iff]
  constructor
  · rintro ⟨z,q⟩ y p
    have f (i : State G) (t : part i = part x) : i = z := by
      have u : i ∈ Finset.univ.filter (fun j => part j = part x) := Finset.mem_filter.mpr ⟨Finset.mem_univ i,t⟩
      rw [q,Finset.mem_singleton] at u; exact u
    exact (f x rfl).trans (f y p.symm).symm
  intro q
  refine ⟨x,?_⟩
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨fun h => (q i h.symm).symm,congrArg part⟩

theorem Profile.frequency_eq (a : Profile G sizes) (k : Nat) :
    frequency G k = Graph.addAll (fun i : Fin sizes.length => if sizes.get i = k then 1 else 0) := by
  obtain ⟨f,h⟩ := a
  rw [frequency,← Equiv.sum_comp f,Graph.sum_eq]
  simp only [h]

theorem freq_card (G : Code E) (m) :
    Fintype.card {x : Cluster G // size x = m} = frequency G m := by
  rw [Fintype.card_subtype,Finset.card_filter]; rfl

theorem numAlone (G : Code E) :
    Fintype.card {x : State G // Alone x} = frequency G 1 := by
  let f : {x : State G // Alone x} → {k : Cluster G // size k = 1} :=
    fun x => ⟨part x.val,(size_one _).mpr x.property⟩
  have e : Function.Bijective f := by
    constructor
    · exact fun x y h => Subtype.ext ((alone_iff _).mp x.property _ (congrArg Subtype.val h))
    rintro ⟨k,h⟩
    have p : part (state k.out) = k := (part_state _).trans k.out_eq
    exact ⟨⟨_,(size_one _).mp (p.symm ▸ h)⟩,Subtype.ext p⟩
  exact (Fintype.card_congr (Equiv.ofBijective f e)).trans (freq_card G 1)

theorem exhaust_family {α : Type} [Fintype α] (p : α → Prop) (f : Fin n → α)
    (h : Function.Injective f) (v : ∀ i, p (f i))
    (a : Fintype.card {x // p x} = n) (x) : p x ↔ ∃ i, x = f i := by
  let g : Fin n → {x // p x} := fun i => ⟨f i,v i⟩
  have e : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ z => h (congrArg Subtype.val z),(Fintype.card_fin _).trans a.symm⟩
  constructor
  · intro u
    obtain ⟨i,q⟩ := e.2 ⟨x,u⟩
    exact ⟨i,(congrArg Subtype.val q).symm⟩
  rintro ⟨i,rfl⟩; exact v i
end FiveCDC.Parallel
