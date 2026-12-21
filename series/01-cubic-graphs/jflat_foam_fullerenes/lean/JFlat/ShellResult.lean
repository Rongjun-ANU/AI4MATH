/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellRecipe

/-! Each cut computes the next drawing including its new edge labels.
The terminal web carries a single label. Its cone contributes precisely
one disk term whenever that label is retained. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

theorem relabel (z : Patch) (T : Sketch) (q : Fused z I) :
    showAt I T = showAt I (push z T) := by
  rw [show_push]
  have m : I = I ∘ rep (strands z) := by
    funext i
    exact propext (q i _ (rep_idem (strands z) i).symm)
  exact congrArg (fun f => showAt f T) m

theorem cap_trace (j : Features R z Q) (u : Uses w R) (s : Step w z [] [z.cap])
    (f : Fused z I) :
    showAt I Q.inner = select I z.cap (showAt all Q.inner) := by
  have yes (t) (m : t ∈ Q.inner) : I t.1 ↔ I z.cap := by
    apply f
    have g := j.last u s t m
    exact g.trans (by rw [← g,rep_idem])
  ext x
  rw [shown]
  constructor
  · rintro ⟨e,d,i,r⟩
    exact ⟨(yes e d).mp i,shown.mpr ⟨e,d,trivial,r⟩⟩
  · rintro ⟨i,q⟩
    obtain ⟨e,d,_,r⟩ := shown.mp q
    exact ⟨e,d,(yes e d).mpr i,r⟩

inductive Recipe : Sketch → Path → Prop
  | finish {R : Sketch} {z : Patch} {Q : Board} :
      Cut R z Q → Recipe R [z]
  | step {R : Sketch} {z : Patch} {Q : Board} {p : Path} :
      Cut R z Q → Recipe (push z Q.inner) p → Recipe R (z::p)

theorem no_nil (a : Complete w b₀ p) : p ≠ [] := by cases a <;> simp

theorem CellTree.nonempty (p : CellTree S) : S.Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · have v := p.count.2
    rw [zero] at v
    omega
  · exact h

theorem Move.nonempty (m : Move z Q) : (showAt all Q.inner).Nonempty := by
  cases m with
  | zip j =>
    obtain ⟨x,h⟩ := j.low.nonempty
    exact ⟨x,Or.inl ⟨trivial,h⟩⟩
  | bigon j =>
    obtain ⟨x,h⟩ := j.arc.nonempty
    exact ⟨x,Or.inl ⟨trivial,h⟩⟩
  | triangle j =>
    obtain ⟨x,h⟩ := j.left.nonempty
    exact ⟨x,Or.inl ⟨trivial,h⟩⟩
  | square j =>
    obtain ⟨x,h⟩ := j.left.nonempty
    exact ⟨x,Or.inl ⟨trivial,h⟩⟩

theorem last_count (j : Features R z Q) (u : Uses w R) (s : Step w z [] [z.cap])
    (v : Proper z c) (k : ℕ) :
    Sweep.euler (cone (showAt (retain c k) Q.inner)) = keep c k z.cap := by
  rw [cap_trace j u s (v.fused k)]
  by_cases p : hue c z.cap = k
  · rw [dark (show ¬retain c k z.cap by simp [retain,p]),cone,void,zero]
    simp [keep,p]
  · rw [lit (show retain c k z.cap from p),cap_value (j.curves.part all).1 j.move.nonempty]
    simp [keep,p]

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

structure MarkedBoard (w : Web) (Q : Board) : Prop where
  drawn : Q.Drawn
  outer : Uses w Q.outer
  panel : Uses w Q.panel

theorem Uses.lift (u : Uses v R) (h : edges v ⊆ edges w) : Uses w R :=
  fun e m => h (u e m)

theorem MarkedBoard.lift (m : MarkedBoard v Q) (h : edges v ⊆ edges w) : MarkedBoard w Q :=
  ⟨m.drawn,m.outer.lift h,m.panel.lift h⟩

theorem Cut.mark {loose : List ℕ} (r : Cut R z Q) (u : Uses w R)
    (s : Step w z v loose) (d : Curves R) : MarkedBoard w Q := by
  have m := (r.facts s d).move
  have k := s.labels.1
  have i : Uses w Q.inner := fun e l => ((r.facts s d).available u s e l).1
  refine ⟨(r.facts s d).drawn,?_,?_⟩
  all_goals
    cases m <;> simp [Uses,two,three,four,wings,List.subset_def] at i k ⊢ <;> grind

end
end JFlat.Disk.Unbounded.Shell

/-! Build one uncolored stack. The same stack restricts to all
three surfaces for any compatible paint. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

structure Tape where
  cuts : List Board
  base : Sketch

namespace Tape

def core (T : Tape) (I : Ink) := showAt I T.base

def levels (T : Tape) (I : Ink) := arrange I T.cuts

def top (T : Tape) (I : Ink) := Beam.boundary (T.core I) (T.levels I)

def Fits (T : Tape) (I : Ink) := Beam.Fit (T.core I) (T.levels I)

end Tape

structure Run (R : Sketch) (p : Path) (T : Tape) : Prop where
  length : T.cuts.length = p.length
  full : T.Fits all
  outer : T.top all = showAt all R
  sections : ∀ c, (∀ z ∈ p, Proper z c) → ∀ k < 3,
    T.Fits (retain c k) ∧ T.top (retain c k) = showAt (retain c k) R ∧
    Sweep.euler (cone (T.core (retain c k))) + ((T.levels (retain c k)).map Beam.gain).sum =
      (p.map fun z => totalChange z c k).sum

theorem plain (z : Patch) : Fused z all := fun _ _ _ => Iff.rfl

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

structure Stamped (w : Web) (T : Tape) : Prop where
  base : Curves T.base
  labels : Uses w T.base
  boards : ∀ Q ∈ T.cuts, MarkedBoard w Q

theorem Stamped.add {T : Tape} (t : Stamped v T) (m : MarkedBoard w Q) (h : edges v ⊆ edges w) :
    Stamped w ⟨Q::T.cuts,T.base⟩ := by
  refine ⟨t.base,t.labels.lift h,?_⟩
  intro P l
  rcases List.mem_cons.mp l with rfl|i
  · exact m
  · exact (t.boards P i).lift h

end
end JFlat.Disk.Unbounded.Shell

/-! A retained surface is an actual subset of the same solid ball.
The weight uses the Euler valuation on these subsets. -/
namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

variable {T₀ : Tape}

def region (T : Tape) (I : Ink) := Beam.body (T.core I) (T.levels I)

theorem sub (I : Ink) (R : Sketch) : showAt I R ⊆ showAt all R := by
  intro x h
  obtain ⟨e,m,_,l⟩ := shown.mp h
  exact shown.mpr ⟨e,m,trivial,l⟩

theorem domain_sub (B : Sketch) (L : List Board) (I : Ink) :
    Beam.domain (showAt I B) (arrange I L) ⊆ Beam.domain (showAt all B) (arrange all L) := by
  induction L with
  | nil => exact Set.prod_mono (sub I _) Subset.rfl
  | cons Q L ih =>
    simp only [arrange,List.map_cons,Beam.domain,Board.read,Beam.height,List.length_map] at *
    exact union_subset_union (union_subset_union ih (Set.prod_mono (sub I _) Subset.rfl))
      (Set.prod_mono (sub I _) Subset.rfl)

theorem region_sub (T : Tape) (I : Ink) : region T I ⊆ region T all := by
  simp only [region,← Beam.image]
  exact image_mono (domain_sub T.base T.cuts I)

theorem Run.integral (o : Run R p T₀) (a : Complete w b₀ p) (t : Tait w (hue c))
    (h : Passes p (hue c)) (hk : k < 3) :
    T₀.Fits (retain c k) ∧
    Sweep.Measure 3 (Sweep.char (region T₀ (retain c k))) (Disk.euler p c k) := by
  obtain ⟨j,_,u⟩ := o.sections c (fun z m => ⟨h z m,(a.propagate t h z m).2⟩) k hk
  rw [a.euler_sum t h hk,← u,← (Beam.Fit.result j).2.2]
  exact ⟨j,(covered (Beam.Fit.result j).1.poly).count⟩

def weight {K : Type} [Field K] (s : Specialization K) (T : Tape)
    (p : Path) (c : Paint) (ds : List ℕ) : K :=
  if Passes p (hue c) then
    s.surface (fun k => Sweep.euler (region T (retain c k))) *
      s.marks ((p.flatMap dotLabels).map (hue c)) ds
  else 0

theorem Run.formula {K : Type} [Field K] (o : Run R p T₀)
    (a : Complete w b₀ p) (t : Tait w (hue c)) (s : Specialization K) (ds : List ℕ) :
    weight s T₀ p c ds = s.coordinate p c ds := by
  by_cases h : Passes p (hue c)
  · have val := fun (k : ℕ) (hk : k < 3) => Sweep.read (o.integral a t h hk).2
    simp only [weight,h,↓reduceIte,Specialization.coordinate,sewn,(a.accepts_iff t).mpr h,
      Specialization.surface,val 0 (by decide),val 1 (by decide),val 2 (by decide)]
    rfl
  · rw [weight,ite_eq_right h,s.failure a t h]

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

/-- At the initial zip two different stubs can carry the same
continuing sheet. Read the boundary for every selection of entire
sheets, including when no Tait coloring passes the local tests. -/
def Respects (p : Path) (I : Ink) :=
  ∀ d ∈ p.flatMap joins, I d.1 ↔ I d.2

theorem Respects.merge (r : Respects p I) (m : z ∈ p) (q : ∃ u, model z = some u) :
    Fused z I := by
  have ok : strands z ⊆ joins z := by
    obtain ⟨q,m⟩ := q
    unfold model at m
    split at m <;> simp_all [strands,joins,List.subset_def]
  let f := fun i => if I i then 1 else (0 : ℕ)
  have h : EqualOn f (strands z) := by
    intro d k
    have e := r d (List.mem_flatMap.mpr ⟨z,m,ok k⟩)
    simp [f,e]
  intro i j e
  have a := (rep_iff _ _ _).mp e f h
  unfold f at a
  split_ifs at a <;> simp_all

def Aligned (R : Sketch) (p : Path) (A : Tape) :=
  ∀ I, Respects p I → A.top I = showAt I R

theorem Aligned.rim (h : Aligned R p A) (o : Run R p A) (r : Respects p I) :
    level (showAt I R) ((p.length : ℝ)+1) ⊆ region A I := by
  have e : Beam.height (A.levels I) = (p.length : ℝ) + 1 :=
    by simp [Tape.levels,arrange,Beam.height,o.length]
  rw [← h I r,← e,Tape.top,region]
  generalize A.core I = B
  generalize A.levels I = L
  cases L with
  | nil =>
    simp only [Beam.boundary,Beam.body,Beam.height,List.length_nil,Nat.cast_zero,zero_add]
    exact upper zero_le_one
  | cons d l =>
    rw [Beam.boundary,Beam.body,Beam.height_cons]
    exact (upper (by linarith : Beam.height l ≤ Beam.height l + 1)).trans subset_union_right

def single (p : Path) (i : Label w) : Ink :=
  fun j => ∃ u : Label w, u.val = j ∧ outer p u = outer p i

theorem one_class (a : Complete w b₀ p) (i : Label w) : Respects p (single p i) := by
  intro e m
  have l := a.labels.1 e m
  let j : Label w := ⟨e.1,l.1⟩
  let k : Label w := ⟨e.2,l.2⟩
  have h := a.contact j k m
  constructor
  · rintro ⟨u,b,g⟩
    have v : u = j := Subtype.ext b
    exact ⟨k,rfl,h.symm.trans (v ▸ g)⟩
  · rintro ⟨u,b,g⟩
    have v : u = k := Subtype.ext b
    exact ⟨j,rfl,h.trans (v ▸ g)⟩

def rimAt (R : Sketch) (p : Path) (i : Label w) :=
  level (edge R i.val) ((p.length : ℝ) + 1)

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

theorem build_spatial (a : Complete w b₀ p) (d : Curves R) (u : Uses w R) (l : Recipe R p) :
    ∃ T, Stamped w T ∧ Aligned R p T ∧ Run R p T := by
  induction a generalizing R with
  | @fill w z b zip nz s =>
    cases l with
    | step _ impossible => cases impossible
    | @finish _ _ Q r =>
      have j := r.facts s d
      have f := j.curves.part all
      refine ⟨⟨[Q], Q.inner⟩,
        ⟨j.curves,fun e m => (j.available u s e m).1,by simpa using r.mark u s d⟩,
        fun I k => j.boundary I (fun _ => k.merge (by simp) s.labels.2.2.1),rfl,
        .add (j.drawn.valid j.move.full) rfl (.empty f.1 f.2),
        j.boundary all (fun _ => plain z),?_⟩
      intro c v k hk
      have y := v z (by simp)
      have m := j.move.computes y hk
      have i := j.curves.part (retain c k)
      refine ⟨.add (j.drawn.valid m.1) rfl (.empty i.1 i.2),
        j.boundary _ (fun _ => y.fused k),?_⟩
      simp only [Tape.core,Tape.levels,arrange,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,m.2,last_count j u s y k,totalChange,capLabels,beq_iff_eq,nz,↓reduceIte,
        kept_cons,kept_nil]
      ring
  | @add w v z b p zip nc s tail ih =>
    cases l with
    | finish => exact (no_nil tail rfl).elim
    | @step _ _ Q _ r l =>
      have j := r.facts s d
      obtain ⟨T,labeled,_,t⟩ := ih (j.curves.push z) (j.next u s) l
      refine ⟨⟨Q::T.cuts,T.base⟩,
        labeled.add (r.mark u s d) (by simpa using s.labels.2.1),
        fun I k => j.boundary I (fun _ => k.merge (by simp) s.labels.2.2.1),by simp [t.length],
        .add (j.drawn.valid j.move.full) ((relabel z _ (plain z)).trans t.outer.symm) t.full,
        j.boundary all (fun _ => plain z),?_⟩
      intro c g k hk
      have y := g z (by simp)
      have m := j.move.computes y hk
      obtain ⟨a,b,h⟩ := t.sections c (fun i u => g i (List.mem_cons_of_mem _ u)) k hk
      refine ⟨.add (j.drawn.valid m.1) ((relabel z _ (y.fused k)).trans b.symm) a,
        j.boundary _ (fun _ => y.fused k),?_⟩
      change Sweep.euler (cone (T.core (retain c k))) +
        ((Q.read (retain c k)).gain + ((T.levels (retain c k)).map Beam.gain).sum) = _
      rw [add_left_comm,h,m.2,List.map_cons,List.sum_cons]
      simp [totalChange,capLabels,nc,kept_nil]

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

theorem assemble (a : Complete w b₀ p) (d : Curves R) (u : Uses w R) (l : Recipe R p) :
    ∃ T, Run R p T := by
  obtain ⟨T,_,_,r⟩ := build_spatial a d u l
  exact ⟨T,r⟩

end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}

def Realizes (T : Tape) (R : Sketch) (I : Ink) (n : ℕ) :=
  ∃ F : PL.Surface, IsClosedEmbedding F.pt ∧ F.flat ∧ range F.pt = region T I ∧
    (∀ x ∈ region T I, size x ≤ (n : ℝ) + 1) ∧
    region T I ∩ {x | size x = (n : ℝ) + 1} = level (showAt I R) ((n : ℝ) + 1)

theorem realize {T : Tape} (h : T.Fits I) (q : T.top I = showAt I R)
    (l : T.cuts.length = n) : Realizes T R I n := by
  have j := Beam.Fit.realization h
  have v := (Beam.Fit.result h).1
  have e : Beam.height (T.levels I) = (n : ℝ) + 1 := by simp [Tape.levels,arrange,Beam.height,l]
  refine ⟨_,j.1,j.2.1,j.2.2.1,?_,?_⟩
  · rw [← e]
    exact fun x m => (v.range x m).2
  · rw [← e,← q]
    exact j.2.2.2.1

/-- One spatial realization works for all colorings, dot counts and fields.
Even the initial zip and the cap, when present, use that same support. -/
theorem realization (a : Complete w b₀ p) (d : Curves R) (u : Uses w R) (l : Recipe R p) :
    ∃ T, Run R p T ∧ Realizes T R all p.length ∧
      ∀ f, Tait w f → ∃ c, (∀ e ∈ edges w, hue c e = f e) ∧
        (Passes p f ↔ ∃! g, Follows w p c g) ∧
        (Passes p f → ∀ k < 3, Realizes T R (retain c k) p.length ∧
          region T (retain c k) ⊆ region T all ∧
          Sweep.Measure 3 (Sweep.char (region T (retain c k))) (Disk.euler p c k)) ∧
        ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
          (Passes p f → 2 * (ds.sum : ℤ) -
            ((Sweep.euler (region T (retain c 0))) + (Sweep.euler (region T (retain c 1))) +
             (Sweep.euler (region T (retain c 2)))) = (Word.mk p ds).deg) ∧
          ∀ {K : Type} [Field K] (s : Specialization K),
            weight s T p c ds = s.coordinate p c ds ∧
            (Passes p f → weight s T p c ds = s.product c p ds) ∧
            (¬Passes p f → weight s T p c ds = 0) := by
  obtain ⟨T,o⟩ := assemble a d u l
  refine ⟨T,o,realize o.full o.outer o.length,?_⟩
  intro f t
  obtain ⟨c,read,tc,h⟩ := a.paint t
  refine ⟨c,read,h.trans (a.page_extension tc),?_,?_⟩
  · intro v k hk
    have b := h.mp v
    have m := o.integral a tc b hk
    have r := o.sections c (fun z e => ⟨b z e,(a.propagate tc b z e).2⟩) k hk
    exact ⟨realize m.1 r.2.1 o.length,region_sub T _,m.2⟩
  intro ds hd
  constructor
  · intro v
    have n := fun k (hk : k < 3) => Sweep.read (o.integral a tc (h.mp v) hk).2
    rw [n 0 (by decide),n 1 (by decide),n 2 (by decide)]
    exact (a.degree tc ds).1
  · intro K inst s
    have m := (a.degree tc ds).2.trans (Spherical.Schedule.exponents hd).symm
    rw [o.formula a tc s ds]
    exact ⟨rfl,fun v => s.success a tc (h.mp v) ds m,fun v => s.failure a tc (mt h.mpr v) ds⟩

end
end JFlat.Disk.Unbounded.Shell
