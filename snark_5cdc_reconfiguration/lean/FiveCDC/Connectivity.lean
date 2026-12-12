-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Paths

namespace FiveCDC
variable {E : Type} {G : Code E} {p : Port → E} {A A' : Lab E}
variable {B D : Lab (Up E)} {σ : Equiv.Perm Col}

theorem relabel_over (h : Same (contract B) A) :
    ∃ D, Same B D ∧ contract D = A := by
  obtain ⟨τ,h⟩ := h
  exact ⟨B ∘ τ,⟨τ,fun _ => rfl⟩,funext fun i => (h i).symm⟩

theorem lift_step (s : Star G p) (v : Valid (expand G p) B) (h : Step G (contract B) A) :
    ∃ D, Step (expand G p) B D ∧ contract D = A := by
  rcases h with h | ⟨i,j,c,m,h⟩
  · obtain ⟨D,r,q⟩ := relabel_over h
    exact ⟨D,.inl r,q⟩
  let H := diff B i j
  have eH : (expand G p).even H := (expand G p).plus (v.1 i) (v.1 j)
  have up : Move (expand G p) B i j (piece p H c) :=
    ⟨lift_circuit s eH m.1 m.2, piece_sub p m.2⟩
  obtain ⟨D,r,q⟩ := relabel_over (B := flip B i j (piece p H c)) h
  exact ⟨D,.inr ⟨_,_,_,up,r⟩,q⟩

theorem lift_path (s : Star G p) (v : Valid (expand G p) B) (h : Path G (contract B) A) :
    ∃ D, Path (expand G p) B D ∧ contract D = A := by
  generalize hB : contract B = Y at h
  induction h generalizing B with
  | one h =>
    rw [← hB] at h
    obtain ⟨D,r,q⟩ := lift_step s v h
    exact ⟨D,.one r,q⟩
  | concat _ _ h k =>
    obtain ⟨C,r,q⟩ := h v hB
    obtain ⟨D,t,u⟩ := k (r.valid v) q
    exact ⟨D,r.concat t,u⟩

theorem fibre_step (s : Star G p) (v : Valid (expand G p) B) (w : Valid (expand G p) D)
    (eq : contract B = contract D) (t : straight p B ↔ straight p D) :
    Step (expand G p) B D := by
  obtain ⟨σ,fr⟩ := frame_exists s (contract_valid v)
  obtain ⟨u,hu⟩ := lift_exhaust v fr
  obtain ⟨r,hr⟩ := lift_exhaust w (eq ▸ fr : Frame p (contract D) σ)
  rw [← eq] at hr
  rw [hu,hr,lift_straight,lift_straight] at t
  rw [hu,hr]
  have e : Step (expand G p) (liftLab p (contract B) σ 1) (liftLab p (contract B) σ 2) := by
    obtain ⟨m,q⟩ := triangle_switch (G := G) fr
    exact .inr ⟨_,_,_,m,by rw [q]; exact Same.refl _⟩
  fin_cases u <;> fin_cases r <;> first
    | exact .inl (Same.refl _)
    | exact e
    | exact e.symm
    | exfalso; revert t; decide

theorem path_iff (s : Star G p) (v : Valid (expand G p) B) (w : Valid (expand G p) D) :
    Path (expand G p) B D ↔ Path G (contract B) (contract D) ∧ (straight p B ↔ straight p D) := by
  refine ⟨project_path s v,?_⟩
  rintro ⟨h,t⟩
  obtain ⟨C,r,q⟩ := lift_path s v h
  have ht := (project_path s v r).2.symm.trans t
  exact r.concat (.one (fibre_step s (r.valid v) w q ht))

theorem straight_unique (b : straight p B) (d : straight p D) (h : Same (contract B) (contract D)) :
    Same B D := by
  obtain ⟨τ,h⟩ := h
  refine ⟨τ,fun i => ?_⟩
  funext u
  cases u with
  | inl e => exact congrFun (h i) e
  | inr a => rw [b,d,h]

/-- Adjacency, including the diagonal, is preserved and reflected on Type I. -/
theorem straight_iso (s : Star G p) (v : Valid (expand G p) B)
    (b : straight p B) (d : straight p D) :
    Step (expand G p) B D ↔ Step G (contract B) (contract D) := by
  refine ⟨project_step s,fun h => ?_⟩
  obtain ⟨C,k,q⟩ := lift_step s v h
  exact k.after (straight_unique (preserve_straight s v b k) d (q ▸ Same.refl _))

end FiveCDC
