import SnarkRank.Oddness
/-! Parity after deleting one edge. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/
namespace SnarkRank.Colour
open Bl
variable {m : Nat} {ss : List (Star m)}

def ports (s : Star m) := [s.1, s.2.1, s.2.2]

/-- Each edge occurs in two distinct vertex positions in the star list. -/
structure Cubic (ss : List (Star m)) : Prop where
  distinct : ∀ s ∈ ss, (ports s).Nodup
  twice : ∀ e, (ss.flatMap ports).count e = 2

private def total (l : List Hue) := l.foldr (· ^^^ ·) 0

private theorem total_append (x y : List Hue) : total (x ++ y) = total x ^^^ total y := by
  induction x with
  | nil => simp [total]
  | cons a t ih =>
    change a ^^^ total (t ++ y) = (a ^^^ total t) ^^^ total y
    rw [ih, BitVec.xor_assoc]

private theorem cancels {l r : List Hue} (h : l.Perm (r ++ r)) : total l = 0 := by
  have perm {x y : List Hue} (p : x.Perm y) : total x = total y := by
    induction p with
    | nil => rfl
    | cons a _ ih => exact congrArg (a ^^^ ·) ih
    | swap a b t => simp only [total, List.foldr_cons, ← BitVec.xor_assoc, BitVec.xor_comm b a]
    | trans _ _ i j => exact i.trans j
  rw [perm h, total_append, BitVec.xor_self]
  rfl

-- Encode the three colours as the nonzero elements of F₂² and deletion as zero.
private def label (x : Hue) := x ^^^ 3
private def gap (f : Fin m → Hue) (s : Star m) := total ((ports s).map (label ∘ f))
private def fill (d x : Hue) := if x = 3 then label d else x

private theorem localGap (a b c : Hue) (hp : proper a b c)
    (hd : (a = 3 → b ≠ 3 ∧ c ≠ 3) ∧ (b = 3 → c ≠ 3)) :
    let d := total [label a, label b, label c]
    (d ≠ 0 ↔ a = 3 ∨ b = 3 ∨ c = 3) ∧ proper (fill d a) (fill d b) (fill d c) := by
  unfold proper OK at *
  decide +revert

private def gaps (t : List (Star m)) (f : Fin m → Hue) :=
  (t.map (gap f)).filter (· != 0)

private theorem balance (t : List (Star m)) (f : Fin m → Hue) :
    total (gaps t f) = total ((t.flatMap ports).map (label ∘ f)) := by
  induction t with
  | nil => rfl
  | cons s t ih =>
    rw [List.flatMap_cons, List.map_append, total_append, ← ih]
    change total (((gap f s) :: t.map (gap f)).filter (· != 0)) = gap f s ^^^ total (gaps t f)
    rw [List.filter_cons]
    split
    · rfl
    · next h => simp at h; rw [h]; exact BitVec.zero_xor.symm

theorem restoreOne (G : Cubic ss) (h : Delete ss 1) : Delete ss 0 := by
  obtain ⟨f,bad,hp,hb,hl⟩ := h
  by_cases hd : ∃ e, f e = 3
  case neg => exact ⟨f,[],hp,fun e he => (hd ⟨e,he⟩).elim,by simp⟩
  obtain ⟨e,he⟩ := hd
  have unique (x) : f x = 3 ↔ x = e := by
    have hm := hb e he
    match bad with
    | [] => simp at hm
    | [a] => simp at hm; exact ⟨fun hx => by simpa [hm] using hb x hx, fun hx => hx ▸ he⟩
    | _ :: _ :: _ => simp at hl
  have loc (s : Star m) (hs : s ∈ ss) :
      (gap f s ≠ 0 ↔ e ∈ ports s) ∧
      proper (fill (gap f s) (f s.1)) (fill (gap f s) (f s.2.1)) (fill (gap f s) (f s.2.2)) := by
    have hn := G.distinct s hs
    simp [ports] at hn
    have h := localGap _ _ _ (hp s hs) (by simp only [unique]; grind)
    refine ⟨h.1.trans ?_, h.2⟩
    simp only [unique, ports, List.mem_cons]
    grind
  have two : (gaps ss f).length = 2 := by
    rw [← G.twice e]
    suffices ∀ t : List (Star m), (∀ s ∈ t, s ∈ ss) →
        (gaps t f).length = (t.flatMap ports).count e from this ss (by simp)
    intro t ht
    induction t with
    | nil => rfl
    | cons s t ih =>
      specialize ih (fun a ha => ht a (by simp [ha]))
      have hs := ht s (by simp)
      rw [List.flatMap_cons, List.count_append, (G.distinct s hs).count, ← ih]
      unfold gaps
      rw [List.map_cons, List.filter_cons]
      simp only [bne_iff_ne, (loc s hs).1]
      split <;> simp [Nat.add_comm]
  have hz : total (gaps ss f) = 0 := by
    have p : (ss.flatMap ports).Perm (List.finRange m ++ List.finRange m) :=
      List.perm_iff_count.mpr fun x => by simp [G.twice, (List.nodup_finRange m).count]
    rw [balance]
    have hh := p.map (label ∘ f)
    rw [List.map_append] at hh
    exact cancels hh
  obtain ⟨d,hd⟩ : ∃ d, gaps ss f = [d,d] := by
    cases eq : gaps ss f with
    | nil => simp [eq] at two
    | cons a t =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 by simpa [eq] using two)
      have eab : a = b := by simpa [eq,total] using hz
      exact ⟨b,by rw [eab]⟩
  refine ⟨fun x => fill d (f x),[],?_,?_,by simp⟩
  · intro s hs
    by_cases hm : e ∈ ports s
    · have mem : gap f s ∈ gaps ss f := List.mem_filter.mpr
        ⟨List.mem_map_of_mem hs, bne_iff_ne.mpr ((loc s hs).1.mpr hm)⟩
      have eq : gap f s = d := by simpa [hd] using mem
      rw [← eq]
      exact (loc s hs).2
    · simp [ports] at hm
      simp only [fill, unique, Ne.symm hm.1, Ne.symm hm.2.1, Ne.symm hm.2.2, ite_false]
      exact hp s hs
  · have nz : d ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp
      (show d ∈ gaps ss f by simp [hd])).2
    intro x hx
    have safe : ∀ a b : Hue, a ≠ 0 → fill a b ≠ 3 := by decide
    exact (safe d _ nz hx).elim

theorem noResistanceOne (G : Cubic ss) : ¬Resistance ss 1 :=
  fun h => Nat.not_succ_le_zero 0 (h.2 0 (restoreOne G h.1))

theorem resistanceTwo (G : Cubic ss) (nc : ¬Delete ss 0) (ho : Oddness ss 2) :
    Resistance ss 2 := by
  obtain ⟨C,hc,he⟩ := ho.1
  refine ⟨he ▸ C.delete hc, ?_⟩
  rintro t ⟨f,b,hf,hb,hl⟩
  by_cases h : 2 ≤ t
  · exact h
  · exact (nc (restoreOne G ⟨f,b,hf,hb,by omega⟩)).elim
end SnarkRank.Colour
