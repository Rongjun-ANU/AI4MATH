/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWebGlue

/-! All four corners use the same exterior coloring set. On a
smoothing, read each old edge at its label after the two mergers. -/
namespace JFlat.Disk.Transfer
noncomputable section

structure Exterior where
  rest : Web
  mark : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  fresh : mark ∉ edges rest
  ha : a ∈ edges rest
  hb : b ∈ edges rest
  hc : c ∈ edges rest
  hd : d ∈ edges rest

namespace Exterior

variable (E : Exterior)

abbrev X := Exhaust.Coloring E.rest

def ports (f : ℕ → Fin 3) : Ports := ⟨f E.a,f E.b,f E.c,f E.d⟩

def read (x : E.X) := E.ports (ink x)

/-- Expand a corner coloring to the old edges by precomposition with
this map. An old pair of labels is read at one new label. -/
def expand (j : Fin 4) : ℕ → ℕ :=
  match j.val with
  | 0 | 1 => id
  | 2 => weld E.a E.b E.c E.d
  | _ => weld E.a E.d E.b E.c

def corner (j : Fin 4) : Web :=
  match j.val with
  | 0 => joinPair E.rest E.mark E.a E.b E.c E.d
  | 1 => joinPair E.rest E.mark E.d E.a E.b E.c
  | _ => relabel E.rest (E.expand j)

theorem in_corner (j : Fin 4) (e : ℕ) (m : e ∈ edges E.rest) :
    E.expand j e ∈ edges (E.corner j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · exact in_join _ m
  · exact in_join _ m
  · exact in_relabel _ _ m
  · exact in_relabel _ _ m

theorem pull (j : Fin 4) {f : ℕ → Fin 3} (h : Colored (E.corner j) f) :
    Colored E.rest (f ∘ E.expand j) ∧ Fits (E.ports (f ∘ E.expand j)) j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · obtain ⟨u,v⟩ := join_iff.mp h
    exact ⟨u,f E.mark,v⟩
  · obtain ⟨u,v⟩ := join_iff.mp h
    exact ⟨u,f E.mark,v⟩
  · exact ⟨relabel_iff.mp h,weld_pair E.a E.b E.c E.d f⟩
  · exact ⟨relabel_iff.mp h,weld_pair E.a E.d E.b E.c f⟩

theorem determine (j : Fin 4) {f g : ℕ → Fin 3}
    (u : Colored (E.corner j) f) (v : Colored (E.corner j) g)
    (h : ∀ e ∈ edges E.rest, f (E.expand j e) = g (E.expand j e)) :
    ∀ e ∈ edges (E.corner j), f e = g e := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · exact join_ext E.ha E.hb E.hc E.hd u v h
  · exact join_ext E.hd E.ha E.hb E.hc u v h
  · exact relabel_ext h
  · exact relabel_ext h

theorem lift (j : Fin 4) {f : ℕ → Fin 3} (u : Colored E.rest f)
    (v : Fits (E.ports f) j) : ∃ g, Colored (E.corner j) g ∧
      ∀ e ∈ edges E.rest, g (E.expand j e) = f e := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · exact join_lift E.fresh E.ha E.hb E.hc E.hd u v
  · exact join_lift E.fresh E.hd E.ha E.hb E.hc u v
  · exact weld_lift u v
  · exact weld_lift u v

variable (j : Fin 4)

def restrict (C : Exhaust.Coloring (E.corner j)) :
    {x : E.X // Fits (E.read x) j} := by
  obtain ⟨h,k⟩ := E.pull j (ink_colored C)
  refine ⟨pack _ h,?_⟩
  have p : E.read (pack _ h) = E.ports (ink C ∘ E.expand j) := by
    unfold read ports
    rw [ink_pack _ h _ E.ha,ink_pack _ h _ E.hb,ink_pack _ h _ E.hc,ink_pack _ h _ E.hd]
  rwa [p]

theorem restrict_ink (C : Exhaust.Coloring (E.corner j)) (e : ℕ) (h : e ∈ edges E.rest) :
    ink (E.restrict j C).val e = ink C (E.expand j e) :=
  ink_pack _ (E.pull j (ink_colored C)).1 e h

theorem restrict_bijective : Function.Bijective (E.restrict j) := by
  constructor
  · intro C D p
    apply ink_ext
    apply E.determine j (ink_colored C) (ink_colored D)
    intro e m
    rw [← E.restrict_ink j C e m,← E.restrict_ink j D e m,p]
  · rintro ⟨x,h⟩
    obtain ⟨g,u,v⟩ := E.lift j (ink_colored x) h
    refine ⟨pack g u,Subtype.ext (ink_ext ?_)⟩
    intro e m
    rw [E.restrict_ink j _ e m,ink_pack _ _ _ (E.in_corner j e m),v _ m]

def identify : Exhaust.Coloring (E.corner j) ≃ {x : E.X // Fits (E.read x) j} :=
  Equiv.ofBijective _ (E.restrict_bijective j)

theorem identify_ink (C : Exhaust.Coloring (E.corner j)) (e : ℕ) (h : e ∈ edges E.rest) :
    ink (E.identify j C).val e = ink C (E.expand j e) :=
  E.restrict_ink j C e h

theorem identify_read (C : Exhaust.Coloring (E.corner j)) :
    E.read (E.identify j C).val = E.ports (ink C ∘ E.expand j) := by
  rw [read,ports,ports]
  rw [E.identify_ink j C _ E.ha,E.identify_ink j C _ E.hb,
    E.identify_ink j C _ E.hc,E.identify_ink j C _ E.hd]
  rfl

theorem identify_symm_ink (x : {x : E.X // Fits (E.read x) j}) (e : ℕ) (h : e ∈ edges E.rest) :
    ink ((E.identify j).symm x) (E.expand j e) = ink x.val e := by
  rw [← E.identify_ink j _ e h,Equiv.apply_symm_apply]

end Exterior

end
end JFlat.Disk.Transfer
