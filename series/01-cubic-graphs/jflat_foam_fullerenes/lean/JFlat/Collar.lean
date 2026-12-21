/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Bands

/-! A local chart inside a vertical cylinder and the product on the
untouched exterior are glued exactly on the prescribed vertical ports.
The top and bottom draws include the exterior, even when a single
exterior edge supplies more than one port. -/
namespace JFlat.PL
noncomputable section
open Topology Set JFlat.Disk.Cells

def cylinder (E : Set Plane) (he : IsCompact E) : Surface :=
  letI : CompactSpace E := isCompact_iff_compactSpace.mp he
  { Dom := E × Segment ℝ
    pt := fun z => atLevel z.1.val z.2.val
    cont := by unfold atLevel; fun_prop
    inj := by
      intro x y e
      simp only [atLevel,Prod.mk.injEq] at e
      exact Prod.ext (Subtype.ext (Prod.ext e.1 e.2.1)) (Subtype.ext e.2.2) }

theorem cylinder_slice (E : Set Plane) (he : IsCompact E) {h : ℝ} (hh : unit h) :
    (cylinder E he).slice h = E := by
  ext u
  constructor
  · rintro ⟨z,e⟩
    have eq : z.1.val = u := congrArg xy e
    exact eq ▸ z.1.property
  · exact fun h => ⟨(⟨u,h⟩,⟨_,hh⟩),rfl⟩

structure Chart (t : Tile) (n : ℕ) where
  route : Space → Space
  continuous : Continuous route
  faithful : Set.InjOn route (Set.range (placement (K:=ℝ) t))
  region : Set Plane
  outside : Set Plane
  compact : IsCompact outside
  pin : Fin n ↪ Plane
  cut : region ∩ outside = Set.range pin
  inside : ∀ x, xy (route (placement t x)) ∈ region
  height : ∀ x, unit (up (route (placement t x)))
  strand : Fin n → Segment ℝ → Local ℝ t
  boundary : ∀ i z, route (placement t (strand i z)) = atLevel (pin i) z.val

namespace Chart
variable {t : Tile} {n : ℕ} (c : Chart t n)

def core : Surface where
  Dom := Local ℝ t
  pt x := c.route (placement t x)
  cont := c.continuous.comp (template_embedding t).continuous
  inj := fun x y e => (placement t).injective
    (c.faithful (mem_range_self x) (mem_range_self y) e)

def trace (h : ℝ) := c.core.slice h ∪ c.outside

def port (x : c.core.Dom) (y : (cylinder c.outside c.compact).Dom) : Prop :=
  ∃ i, c.pin i = y.1.val ∧ c.strand i y.2 = x

theorem overlap : c.core.touches (cylinder c.outside c.compact) c.port := by
  intro x y
  constructor
  · intro e
    have ep : xy (c.core.pt x) = y.1.val := congrArg xy e
    have meet : y.1.val ∈ c.region ∩ c.outside := ⟨ep ▸ c.inside x,y.1.property⟩
    obtain ⟨i,p⟩ := (show y.1.val ∈ Set.range c.pin by rw [← c.cut]; exact meet)
    refine ⟨i,p,c.core.inj ?_⟩
    exact (c.boundary i y.2).trans ((congrArg (fun u => atLevel u y.2.val) p).trans e.symm)
  · rintro ⟨i,p,e⟩
    rw [← e]
    exact (c.boundary i y.2).trans (congrArg (fun u => atLevel u y.2.val) p)

def collar : Band (c.trace 0) (c.trace 1) 1 where
  toSurface := Surface.join c.overlap
  positive := zero_lt_one
  level := by
    intro x
    rcases (Surface.join_point c.overlap _).mp ⟨x,rfl⟩ with ⟨u,e⟩|⟨v,e⟩
    · rw [← e]
      exact c.height u
    · rw [← e]
      exact v.2.property
  bottom := (Surface.join_slice c.overlap 0).trans
    (by rw [cylinder_slice _ _ (show unit (0:ℝ) from ⟨le_rfl,zero_le_one⟩)]; rfl)
  roof := (Surface.join_slice c.overlap 1).trans
    (by rw [cylinder_slice _ _ (show unit (1:ℝ) from ⟨zero_le_one,le_rfl⟩)]; rfl)

end Chart

namespace Cap

abbrev Rays (C : Set Plane) := C × Segment ℝ
def cone {C : Set Plane} (p : Rays C) : Space :=
  (p.2.val*p.1.val.1,p.2.val*p.1.val.2,(p.2.val+1)/2)

def tip {C : Set Plane} (p q : Rays C) :=
  p = q ∨ (p.2.val = 0 ∧ q.2.val = 0)

theorem contact {C : Set Plane} (p q : Rays C) : cone p = cone q ↔ tip p q := by
  constructor
  · intro e
    simp only [cone,Prod.mk.injEq] at e
    have ht : p.2.val = q.2.val := by linarith [e.2.2]
    by_cases h : p.2.val = 0
    · exact Or.inr ⟨h,ht ▸ h⟩
    · have a := e.1
      have b := e.2.1
      rw [← ht] at a b
      exact Or.inl (Prod.ext (Subtype.ext (Prod.ext (mul_left_cancel₀ h a)
        (mul_left_cancel₀ h b))) (Subtype.ext ht))
  · rintro (rfl|⟨a,b⟩)
    · rfl
    · simp [cone,a,b]

def filling (C : Set Plane) (hc : IsCompact C) : Band ∅ C 1 :=
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  { toSurface :=
      { Dom := Quot (tip (C:=C))
        pt := sew cone contact
        cont := (closed_sew (f:=cone (C:=C)) (by unfold cone; fun_prop) contact).continuous
        inj := (sew cone contact).injective }
    positive := zero_lt_one
    level := by
      intro x
      induction x using Quot.inductionOn with
      | _ p =>
        change 0 ≤ (p.2.val+1)/2 ∧ (p.2.val+1)/2 ≤ 1
        constructor <;> linarith [p.2.property.1,p.2.property.2]
    bottom := by
      ext u
      refine iff_of_false ?_ (notMem_empty _)
      rintro ⟨x,e⟩
      induction x using Quot.inductionOn with
      | _ p =>
        have h : (p.2.val+1)/2 = 0 := congrArg up e
        linarith [p.2.property.1]
    roof := by
      ext u
      constructor
      · rintro ⟨x,e⟩
        induction x using Quot.inductionOn with
        | _ p =>
          change cone p = atLevel u 1 at e
          simp only [cone,atLevel,Prod.mk.injEq] at e
          have h : p.2.val = 1 := by linarith [e.2.2]
          have eq : p.1.val = u := Prod.ext (by simpa [h] using e.1) (by simpa [h] using e.2.1)
          exact eq ▸ p.1.property
      · intro h
        let p : Rays C := (⟨u,h⟩,⟨1,zero_le_one,le_rfl⟩)
        refine ⟨Quot.mk tip p,?_⟩
        change cone p = atLevel u 1
        simp [cone,p,atLevel] }

end Cap
end
end JFlat.PL
