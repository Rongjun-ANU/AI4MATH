/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisChains

/-! Build chain maps and homotopies by induction over proper faces.
The auxiliary bound disappears from the equations on words. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {x y : XYZ} {w v u : Word} {c b : Chains} {A B C : Op}

def stage (f : Word → Chains → Chains) : ℕ → Op
  | 0 => 0
  | n+1 => extend fun w => f w (stage f n (d (pt w)))

def build (f : Word → Chains → Chains) := extend fun w => stage f (w.length+1) (pt w)

theorem stable (f : Word → Chains → Chains) (n : ℕ) (h : w.length < n) :
    stage f n (pt w) = build f (pt w) := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [build,run,stage,stage,run,run]
    congr 1
    apply agree
    intro v k
    have p := (face k).2
    rw [ih (by omega),build,run,p]

theorem build_eq (f : Word → Chains → Chains) (w : Word) :
    build f (pt w) = f w (build f (d (pt w))) := by
  conv_lhs => rw [build,run,stage,run]
  congr 1
  apply agree
  exact fun v k => stable f _ (by have := (face k).2; omega)

theorem by_faces {P : Word → Prop}
    (step : ∀ w, (∀ v, d (pt w) v ≠ 0 → P v) → P w) : ∀ w, P w := by
  suffices ∀ n, ∀ w : Word, w.length < n → P w from fun w => this _ w (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro w h
    exact step w fun v k => ih v (by have := (face k).2; omega)

theorem commutes (h : ∀ w, d (A (pt w)) = A (d (pt w))) : Commutes A :=
  fun c => agree (A := d.comp A) (B := A.comp d) c fun w _ => h w

theorem cycle (h : ∀ v, d (pt w) v ≠ 0 → d (A (pt v)) = A (d (pt v))) :
    d (A (d (pt w))) = 0 := by
  have k := agree (A := d.comp A) (B := A.comp d) (d (pt w)) h
  simpa only [LinearMap.comp_apply,square,map_zero] using k

def fan (p : Word → XYZ) := build fun w c =>
  if w = [] then pt [] else cone (p w) c

variable {p : Word → XYZ}

@[simp] theorem fan_nil (p : Word → XYZ) : fan p (pt []) = pt [] := by
  rw [fan,build_eq,ite_eq_left rfl]

theorem fan_eq (p : Word → XYZ) (k : w ≠ []) :
    fan p (pt w) = cone (p w) (fan p (d (pt w))) := by
  unfold fan
  rw [build_eq,ite_eq_right k]

theorem fan_map (p : Word → XYZ) : Commutes (fan p) := by
  apply commutes
  apply by_faces
  intro w ih
  by_cases k : w = []
  · simp [k]
  rw [fan_eq p k,contraction,cycle ih,map_zero,sub_zero]

theorem fan_face (k : w ≠ []) (h : fan p (pt w) v ≠ 0) :
    ∃ t u, d (pt w) t ≠ 0 ∧ fan p (pt t) u ≠ 0 ∧ v = p w :: u := by
  rw [fan_eq p k] at h
  obtain ⟨u,a,e⟩ := tip h
  obtain ⟨t,b,g⟩ := spread (fan p) a
  exact ⟨t,u,b,g,e⟩

theorem fan_grade (p : Word → XYZ) : Graded (fan p) := by
  apply by_faces
  intro w ih v h
  by_cases k : w = []
  · rw [k,fan_nil] at h
    rw [atom h,k]
  obtain ⟨t,u,m,g,rfl⟩ := fan_face k h
  rw [List.length_cons,ih t m u g,(face m).2]

/-- A homotopy to the identity for maps preserving augmentation.
Control on its support will be proved separately. -/
def hom (A : Op) := build fun w c =>
  match w with
  | [] => 0
  | x::_ => cone x (A (pt w) - pt w - c)

@[simp] theorem hom_nil (A : Op) : hom A (pt []) = 0 := by
  rw [hom,build_eq]

theorem hom_cons (A : Op) (x : XYZ) (w : Word) :
    hom A (pt (x::w)) =
      cone x (A (pt (x::w)) - pt (x::w) - hom A (d (pt (x::w)))) := by
  unfold hom
  rw [build_eq]

theorem hom_eq (a : Commutes A) (e : A (pt []) = pt []) (c : Chains) :
    d (hom A c) = A c - c - hom A (d c) := by
  let B : Op := A - LinearMap.id - (hom A).comp d
  have g : ∀ w, (d.comp (hom A)) (pt w) = B (pt w) := by
    apply by_faces
    intro w ih
    change d (hom A (pt w)) = A (pt w) - pt w - hom A (d (pt w))
    cases w with
    | nil => simp [e]
    | cons x w =>
      have l := agree (A := d.comp (hom A)) (B := B) (d (pt (x::w))) ih
      simp only [B,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
        square,map_zero,sub_zero] at l
      rw [hom_cons,contraction,map_sub d,map_sub d,a,l,sub_self,map_zero,sub_zero]
  exact agree (A := d.comp (hom A)) (B := B) c fun w _ => g w

def InSet (w : Word) (S : Piece) := ∀ x ∈ w, x ∈ S

theorem InSet.sub {S : Piece} (g : InSet w S) (i : v.Sublist w) : InSet v S :=
  fun x j => g x (i.subset j)

theorem hom_image {S : Piece} (b : InSet w S)
    (g : ∀ t : Word, t.Sublist w → ∀ u, A (pt t) u ≠ 0 → InSet u S)
    (h : hom A (pt w) v ≠ 0) : InSet v S := by
  suffices ∀ t : Word, t.Sublist w → ∀ u, hom A (pt t) u ≠ 0 → InSet u S from
    this w (.refl _) v h
  apply by_faces
  intro t ih i u k
  cases t with
  | nil => simp at k
  | cons x t =>
    rw [hom_cons] at k
    obtain ⟨z,m,rfl⟩ := tip k
    have f := b.sub i
    have e : InSet z S := by
      rcases diff m with l|l
      · rcases diff l with a|a
        · exact g _ i _ a
        rw [atom a]; exact f
      obtain ⟨s,l,r⟩ := spread (hom A) l
      exact ih s l ((face l).1.trans i) z r
    intro y q
    rcases List.mem_cons.mp q with rfl|p
    · exact f _ (List.mem_cons_self ..)
    exact e y p

theorem fan_image {S : Piece}
    (g : ∀ t : Word, t.Sublist w → t ≠ [] → p t ∈ S)
    (h : fan p (pt w) v ≠ 0) : InSet v S := by
  suffices ∀ t : Word, t.Sublist w → ∀ u, fan p (pt t) u ≠ 0 → InSet u S from
    this w (.refl _) v h
  apply by_faces
  intro t ih i u k
  by_cases l : t = []
  · rw [l,fan_nil] at k
    simp [atom k,InSet]
  obtain ⟨s,z,m,r,rfl⟩ := fan_face l k
  intro y q
  rcases List.mem_cons.mp q with rfl|b
  · exact g t i l
  exact ih s m ((face m).1.trans i) z r y b


end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
