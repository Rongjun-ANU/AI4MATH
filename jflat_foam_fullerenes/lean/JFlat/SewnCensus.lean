/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnTally

/-! The permutation test holds before a color is chosen. Applying
    a characteristic function to both sides of it recovers the
    alternating count for every admissible coloring. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film

variable {a : Input} {j : Nat} {f : Key → Nat} {L : List Cell} {vs : List (List Cell)}

theorem token (c : covers a j f) (h : witnessed a j (lists a j) L = true) (k : Nat) :
    survives f k (markCell a j L) = active (f ∘ key a j) k L := by
  obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp h
  have hx : L.head! ∈ L := by cases L <;> simp_all
  rw [markCell]
  split
  case isTrue r =>
    rw [survives]
    apply Bool.eq_iff_iff.mpr
    rw [active,List.any_eq_true]
    constructor
    · intro u
      exact ⟨_,hx,u⟩
    · rintro ⟨A,ha,v⟩
      have e := eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp r _ hx) _ ha)
      rwa [e]
  case isFalse r =>
    obtain ⟨v,hv,t⟩ := List.any_eq_true.mp ((Bool.or_eq_true_iff.mp m).resolve_left r)
    obtain ⟨x,px,ne⟩ := c v hv k
    have g := List.contains_iff_mem.mp (List.all_eq_true.mp t _ px)
    obtain ⟨A,ha,eq⟩ := List.mem_map.mp g
    subst x
    symm
    exact List.any_eq_true.mpr ⟨A,ha,bne_iff_ne.mpr ne⟩

theorem count_tokens (c : covers a j f) (h : ∀ l ∈ vs, witnessed a j (lists a j) l = true)
    (k : Nat) : ((vs.map (markCell a j)).countP (survives f k)) =
      vs.countP (active (f ∘ key a j) k) := by
  rw [List.countP_map]
  exact List.countP_congr fun _ m => by rw [Function.comp_apply,token c (h _ m) k]

def kept (c : Slot → Nat) (k : Nat) (l : List Slot) : Int := l.countP fun s => c s != k

theorem census (c : covers a j f) (h : tally a j = true) (k : Nat) :
    let F := f ∘ key a j
    euler (scene a j) F k =
      (((localTags a j).countP (survives f k) : Int)
        - (Middle.tile j).ridges.length + (Middle.tile j).center)
      + (((a.web[0]!.length-2 : Nat) : Int) - kept F k (outerSlots a)) - kept F k (portSlots a j) := by
  obtain ⟨q,r⟩ := Bool.and_eq_true_iff.mp h
  have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp q).2
  have eq := List.Perm.countP_eq (survives f k) (of_decide_eq_true r)
  have center : (((Middle.tile j).center.toNat : Nat) : Int) = (Middle.tile j).center := by
    cases Middle.tile j <;> rfl
  simp only [plusList,minusList,List.countP_append,List.countP_replicate,survives,↓reduceIte] at eq
  rw [count_tokens c (fun _ m => t _ (List.mem_append_left _ m)) k,
    count_tokens c (fun _ m => t _ (List.mem_append_right _ m)) k] at eq
  simp only [List.countP_map,Function.comp_def,markPage,survives] at eq
  dsimp only [euler,kept,Function.comp_def]
  omega

theorem slots_ok (h : tally a j = true) :
    (legs a j false).length = 4 ∧
    ∀ s ∈ localSlots a j ++ outerSlots a ++ portSlots a j, Present a j s := by
  obtain ⟨q,r⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  exact ⟨eq_of_beq q,fun s m => slot_iff.mp (List.contains_iff_mem.mp (List.all_eq_true.mp r s m))⟩

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
