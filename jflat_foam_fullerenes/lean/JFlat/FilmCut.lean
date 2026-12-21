/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FilmSlice

/-! The correction in every sewing and reflection is the Euler integral
of the actual closed overlap. In particular that integral vanishes. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
noncomputable section
open Set Topology Sewn Sewn.Film Tri
open Rays (XYZ)
open scoped Classical
variable {S : List Cell} {A : Cell} {x y : XYZ} {u v : Node} {e : Node × Node}

open Film.Boundary
variable {a : Input} {j : ℕ} {w : Web} {c : Paint} {k d f : ℕ}
  {s : ℤ} {r : Spherical.Ring}

theorem raise_inj (z : ℝ) : Function.Injective (raise z) := by
  rintro ⟨x,y,t⟩ ⟨u,v,h⟩ e
  simpa [raise,PL.axis,PL.atLevel,PL.xy,PL.up] using e

theorem raise_line (z : ℝ) (x y : XYZ) :
    raise z '' Sweep.line x y = Sweep.line (raise z x) (raise z y) := by
  have f (u : ℝ) : raise z ((1-u) • x + u • y) = (1-u) • raise z x + u • raise z y := by
    simp [raise,PL.axis,PL.atLevel,PL.xy,PL.up]
    ring
  ext
  constructor
  · rintro ⟨_,⟨t,p,q,rfl⟩,rfl⟩
    exact ⟨t,p,q,f _⟩
  · rintro ⟨t,p,q,rfl⟩
    exact ⟨_,⟨t,p,q,rfl⟩,f _⟩

def low : Part → Prop
  | .tri _ => False
  | _ => True

variable (z : ℝ) (p : test S = true) (q : Film.named S = true)

include p q in
theorem part_count (i : Part) (m : i ∈ parts S) (u : low i) :
    Sweep.Measure 2 (Sweep.char (raise z '' i.region)) i.sign := by
  cases i with
  | pt v => rw [Part.region,image_singleton]; exact Sweep.vertex 2 _
  | bar e =>
    change Sweep.Measure 2 (Sweep.char (raise z '' Sweep.line e.1.point e.2.point)) (-1)
    rw [raise_line]
    exact Sweep.edge 1 ((raise_inj z).ne (bar_ne p q (mem_bar.mp m)))
  | tri _ => exact False.elim u

include p q in
theorem cut_count (l : List Part) (sub : l ⊆ parts S) (n : l.Nodup) (u : ∀ i ∈ l, low i) :
    Sweep.Measure 2 (Sweep.char (raise z '' region l)) (l.map Part.sign).sum := by
  induction l with
  | nil =>
    have e : region [] = ∅ := by ext; simp [region]
    rw [e,image_empty]
    exact Sweep.blank _
  | cons i l ih =>
    obtain ⟨r,t⟩ := List.nodup_cons.mp n
    have h := part_count z p q i (sub List.mem_cons_self) (u i List.mem_cons_self)
    have g := ih (fun _ m => sub (List.mem_cons_of_mem _ m)) t
      (fun _ m => u _ (List.mem_cons_of_mem _ m))
    have e : region (i::l) = i.region ∪ region l := by ext; simp [region,or_and_right,exists_or]
    rw [e,image_union,List.map_cons,List.sum_cons]
    convert h.add g using 1
    ext y
    have r' : y ∈ raise z '' i.region → y ∉ raise z '' region l := by
      rintro ⟨x,w,rfl⟩ ⟨v,⟨j,m,k⟩,d⟩
      obtain rfl := raise_inj z d
      exact r ((Part.unique p q (sub List.mem_cons_self) (sub (List.mem_cons_of_mem _ m)) w k).symm ▸ m)
    by_cases j : y ∈ raise z '' i.region
    · simp [Sweep.char,j,r' j]
    · simp [Sweep.char,j]

theorem signs (t : Exhaust.Tait w (hue c)) (b : k < 3) :
    ((list w c k).map Part.sign).sum = webEuler w (hue c) k := by
  have u : w.countP (fun v => keep (hue c) k (labels v)) = w.length :=
    List.countP_eq_length.mpr fun _ m => (two_legs t m b).1
  rw [webEuler,u,List.countP_eq_length_filter]
  simp [list,List.map_map,Function.comp_def,Part.sign,List.map_const',sub_eq_add_neg]

theorem web_count {h : sighted a.web[j]! = true} {W : View a.web[(j+1)%4]!}
    {P : Strip a j (chart _ h) W} (B : Triangulated P) (D : Boundary.Drawing (chart _ h) s r)
    (o : AtRim (chart _ h)) (T : Body (chart _ h)) (t : Exhaust.Tait a.web[j]! (hue c))
    (b : k < 3) : Sweep.Measure 3 (Sweep.char (closure (T.traceSet c k)))
      (webEuler a.web[j]! (hue c) k) := by
  rw [closure_cut D o,cut B.embedded D t b,← signs t b]
  apply Sweep.promote
  apply cut_count _ B.embedded (stars_named B.links) _ (sublist D) (list_nodup B.product)
  intro i m
  rcases List.mem_append.mp m with v|v <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp v <;> trivial

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.FilmCount
