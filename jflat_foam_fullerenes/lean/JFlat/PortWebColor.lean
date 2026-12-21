/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortPattern
import JFlat.Cardinality

/-! Read a Tait key on the active edge set. This construction works
for every finite web, independently of the paint enumerator. -/
namespace JFlat.Disk.Transfer
noncomputable section

variable {w : Web} {e : ℕ} {v : Vertex}

def Colored (w : Web) (f : ℕ → Fin 3) :=
  ∀ v ∈ w, triple (f v.1) (f v.2.1) (f v.2.2)

theorem colored_iff (w : Web) (f : ℕ → Fin 3) :
    Colored w f ↔ Exhaust.Tait w (fun e => (f e).val) := by
  simp [Colored,Exhaust.Tait,triple,Fin.val_inj]

theorem active_iff : e ∈ edges w ↔ ∃ v ∈ w, e ∈ labels v := by
  rw [edges,(List.mergeSort_perm _ _).mem_iff,List.mem_eraseDups,List.mem_flatMap]

theorem active (h : v ∈ w) :
    v.1 ∈ edges w ∧ v.2.1 ∈ edges w ∧ v.2.2 ∈ edges w :=
  ⟨active_iff.mpr ⟨v,h,by simp [labels]⟩,
   active_iff.mpr ⟨v,h,by simp [labels]⟩,
   active_iff.mpr ⟨v,h,by simp [labels]⟩⟩

theorem colored_congr {f g : ℕ → Fin 3} (h : ∀ e ∈ edges w, f e = g e) :
    Colored w f ↔ Colored w g := by
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  obtain ⟨a,b,c⟩ := active hv
  rw [h _ a,h _ b,h _ c]

def ink (C : Exhaust.Coloring w) (e : ℕ) : Fin 3 :=
  Fin.ofNat 3 (C.property.choose e)

theorem ink_key (C : Exhaust.Coloring w) :
    (edges w).map (fun e => (ink C e).val) = C.val := by
  refine Eq.trans (List.map_congr_left ?_) C.property.choose_spec.2
  intro e h
  obtain ⟨v,hv,m⟩ := active_iff.mp h
  have t := C.property.choose_spec.1 v hv
  have b : C.property.choose e < 3 := by
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact t.1
    · exact t.2.1
    · exact t.2.2.1
  exact Nat.mod_eq_of_lt b

theorem ink_eq (C : Exhaust.Coloring w) (f : ℕ → ℕ)
    (k : (edges w).map f = C.val) (e : ℕ) (h : e ∈ edges w) : (ink C e).val = f e :=
  List.map_inj_left.mp ((ink_key C).trans k.symm) e h

theorem ink_colored (C : Exhaust.Coloring w) : Colored w (ink C) := by
  rw [colored_iff]
  intro v h
  obtain ⟨a,b,c⟩ := active h
  have t := ink_eq C _ C.property.choose_spec.2
  simp only [t _ a,t _ b,t _ c]
  exact C.property.choose_spec.1 v h

theorem ink_ext {C D : Exhaust.Coloring w} (h : ∀ e ∈ edges w, ink C e = ink D e) :
    C = D := by
  apply Subtype.ext
  rw [← ink_key C,← ink_key D]
  exact List.map_congr_left fun e m => congrArg Fin.val (h e m)

def pack (f : ℕ → Fin 3) (h : Colored w f) : Exhaust.Coloring w :=
  ⟨_,_,(colored_iff w f).mp h,rfl⟩

theorem ink_pack (f : ℕ → Fin 3) (h : Colored w f) (e : ℕ) (m : e ∈ edges w) :
    ink (pack f h) e = f e :=
  Fin.ext (ink_eq _ (fun e => (f e).val) rfl e m)

instance finiteColoring (w : Web) : Finite (Exhaust.Coloring w) := by
  apply Finite.of_injective
    (fun C : Exhaust.Coloring w => fun i : Fin (edges w).length => ink C ((edges w).get i))
  intro C D h
  apply ink_ext
  intro e m
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  exact congrFun h i

end
end JFlat.Disk.Transfer
