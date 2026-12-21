/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellTrack

/-! Vertex types after deleting a rim. A through point joins just two
old arcs of one lower label. At a retained point the three lower
labels occur once each. The middle triangle corner becomes its hub. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open Exhaust Cells
open Terminal (Strand Ends)
open scoped Classical
variable {w v r : Web} {z : Patch} {R : Sketch} {D V W S T : Set Space}
  {x y u : Space} {i j k : ℕ} {l : List ℕ}

open Rotation
variable {a b c t : Vertex} {P : Prescribed.Diagram} {U : Set PL.Plane} {h : ℝ}


def Hit (z : Patch) (a : Vertex) (k i : ℕ) := i ∈ labels a ∧ Goes z i k

def Keeps (z : Patch) (a b : Vertex) :=
  (∀ k, (∃ i, Hit z a k i) ↔ k ∈ labels (recolor z b)) ∧
  ∀ k i j, Hit z a k i → Hit z a k j → i = j

def Through (z : Patch) (a : Vertex) :=
  ∃ i j k, i ≠ j ∧ ∀ o l, Hit z a l o ↔ (o = i ∨ o = j) ∧ l = k

theorem keeps_outside (m : CutList w z v r) (p : PolygonData z)
    (q : Unlooped v) (e : a ∈ r) : Keeps z a a := by
  have n := q _ (m.lower.symm ▸ (show recolor z a ∈ (r ++ hub z).map (recolor z)
    from List.mem_map.mpr ⟨_,List.mem_append_left _ e,rfl⟩))
  have f (i k) : Hit z a k i ↔ i ∈ labels a ∧ rep (strands z) i = k :=
    and_congr_right fun h => outside_iff p (m.away a e i h)
  constructor
  · intro k
    simp only [f,labels,recolor,List.mem_cons,List.not_mem_nil,or_false]
    grind
  · simp only [f,labels,List.mem_cons,List.not_mem_nil,or_false]
    simp [labels,recolor] at n
    grind

theorem keeps_turn (d : Keeps z a b) (m : t ∈ flags a) (n : c ∈ flags b) :
    Keeps z t c := by
  have eq (i k) : Hit z t k i ↔ Hit z a k i := and_congr_left' (labels_at m i).symm
  exact ⟨fun k => (exists_congr fun i => eq i k).trans ((d.1 k).trans
    (labels_at (recolor_flag z n) k)),fun k i j p q =>
      d.2 k i j ((eq i k).mp p) ((eq j k).mp q)⟩

theorem simple_hit {o p q : ℕ} (s : Step w z v l) (pd : PolygonData z)
    (f : ∀ i, i ∈ labels a ↔ i = o ∨ i = p ∨ i = q)
    (a₀ : p ∉ z.r) (r₀ : o ∈ z.r) (r₁ : q ∈ z.r)
    (u : ∀ i j, (i,j) ∈ rails z → i ≠ o)
    (t : ∃ j, (q,j) ∈ rails z ∧ rep (strands z) j = rep (strands z) p) :
    Through z a := by
  obtain ⟨j,g,y⟩ := t
  refine ⟨p,q,rep (strands z) p,fun h => a₀ (h.symm ▸ r₁),?_⟩
  intro i k
  rw [Hit,f]
  constructor
  · rintro ⟨h,b⟩
    rcases h with h|h|h <;> subst i
    · obtain ⟨⟨i,j⟩,l,f,_⟩ := b.resolve_left (fun r => r.1 r₀)
      exact (u _ _ l f).elim
    · exact ⟨.inl rfl,dest s pd b (.inl ⟨a₀,rfl⟩)⟩
    · exact ⟨.inr rfl,dest s pd b (.inr ⟨_,g,rfl,y⟩)⟩
  · rintro ⟨h,rfl⟩
    rcases h with h|h <;> subst i
    · exact ⟨.inr (.inl rfl),.inl ⟨a₀,rfl⟩⟩
    · exact ⟨.inr (.inr rfl),.inr ⟨_,g,rfl,y⟩⟩

theorem triangle_hub {e f g o p q n : ℕ}
    (s : Step w ⟨[e,f,g],[o,p,q],n⟩ v l) (nd : [o,p,q].Nodup) :
    Keeps ⟨[e,f,g],[o,p,q],n⟩ (e,p,f) (o,p,q) := by
  have a := s.apart
  have r := s.rim
  simp [Keeps,Hit,labels,Goes,strands,recolor,rep,rails] at nd r a ⊢
  grind

theorem classify (s : Step w z v l) (h : z.r.length ≠ 1) (m : CutList w z v r)
    (q : Unlooped v) (e : a ∈ corners z ++ r) :
    Through z a ∨ ∃ b ∈ r ++ hub z, Keeps z a b := by
  have pd := polygon_data s h
  rcases List.mem_append.mp e with i|i
  · have n : ∀ b ∈ hub z, (labels (recolor z b)).Nodup := by
      intro b g
      apply q
      rw [m.lower]
      exact List.mem_map.mpr ⟨_,List.mem_append_right _ g,rfl⟩
    have f := s.rim
    have y := s.apart
    have u := rep_equal (strands z)
    obtain ⟨vs,used,rest,sec,other⟩ := s.cut
    clear other used rest
    rcases z with ⟨l₁,l₂,t⟩
    dsimp only at sec h
    unfold sectors at sec
    split at sec
    · simp_all
    · rename_i v₀ v₁ a₀ a₁ h₁ h₂
      dsimp only at h₁ h₂
      subst l₁ l₂
      simp [corners,sectors] at i
      simp [EqualOn,strands] at u
      left
      rcases i with rfl|rfl
      · apply simple_hit (o:=v₁) (p:=a₀) (q:=v₀) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
      · apply simple_hit (o:=v₁) (p:=a₁) (q:=v₀) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
    · rename_i v₀ v₁ v₂ a₀ a₁ a₂ h₁ h₂
      dsimp only at h₁ h₂
      subst l₁ l₂
      simp [corners,sectors] at i
      rcases i with rfl|rfl|rfl
      · left
        apply simple_hit (o:=v₂) (p:=a₀) (q:=v₀) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
      · refine .inr ⟨_,List.mem_append_right _ (show (a₀,a₁,a₂) ∈ _ from
          List.mem_singleton_self _),triangle_hub s ?_⟩
        exact n _ (List.mem_singleton_self _)
      · left
        apply simple_hit (o:=v₂) (p:=a₂) (q:=v₁) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
    · rename_i v₀ v₁ v₂ v₃ a₀ a₁ a₂ a₃ h₁ h₂
      dsimp only at h₁ h₂
      subst l₁ l₂
      simp [corners,sectors] at i
      simp [EqualOn,strands] at u
      left
      rcases i with rfl|rfl|rfl|rfl
      · apply simple_hit (o:=v₃) (p:=a₀) (q:=v₀) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
      · apply simple_hit (o:=v₁) (p:=a₁) (q:=v₀) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
      · apply simple_hit (o:=v₁) (p:=a₂) (q:=v₂) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
      · apply simple_hit (o:=v₃) (p:=a₃) (q:=v₂) s pd
        all_goals simp [labels,rails,strands] at y f ⊢
        all_goals grind
    · contradiction
  · exact .inr ⟨a,List.mem_append_left _ i,keeps_outside m pd q i⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
