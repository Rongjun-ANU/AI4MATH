import ParityTunneling.ProtectedRotation

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Partial triangle expansion preserves connectivity after any two vertex
deletions. A surviving corner in a damaged cell can reach an intact cell. -/
namespace ParityTunneling.ProtectedConnectivity
open Tait Tait.Truncation
open Tait.Nanotube.Connectivity (Path connects connects_sound)
open Truncation ProtectedIterates ProtectedRotation
def edge (G : Graph V) (a b : V) := ∃ i j, G.join a i b j
def live (d e v : V) := v≠d ∧ v≠e
def safe (G : Graph V) (d e : V) (a b : V) := live d e a ∧ live d e b ∧ edge G a b
def Three (G : Graph V) := ∀ d e a b : V, live d e a → live d e b → Path (safe G d e) a b
private def available (d e : ProtectedSeed.V) := ProtectedSeed.verts.filter (fun v => decide (v≠d ∧ v≠e))
private def near (a b : ProtectedSeed.V) := Tait.Finite.ports.any (fun i => decide (ProtectedSeed.next a i=b))
private theorem seeds : ∀ d e, connects near (available d e)=true := by native_decide
theorem base : Three ProtectedSeed.G := by
  intro d e a b ha hb
  have mem (x : ProtectedSeed.V) : x∈available d e ↔ live d e x := by simp [available,ProtectedSeed.verts,live]
  apply connects_sound near _ (seeds d e) (safe _ d e) id _ a ((mem a).mpr ha) b ((mem b).mpr hb)
  intro x hx y hy h
  obtain ⟨i,_,eq⟩ := List.any_eq_true.mp h
  have e : (seed.twin (x,i)).1=y := of_decide_eq_true eq
  exact .edge ⟨(mem x).mp hx,(mem y).mp hy,i,(seed.twin (x,i)).2,
    (seed.joins (x,i) (y,(seed.twin (x,i)).2)).mpr (Prod.ext e rfl)⟩

private theorem same_cell {G : Graph V} {s : V → Bool} {d e : Point s} {v i j}
    (ha : live d e (attach s v i)) (hb : live d e (attach s v j)) :
    Path (safe (glued G s) d e) (attach s v i) (attach s v j) := by
  by_cases h : s v=true
  · rcases (by decide : ∀ i j : Port, i=j ∨ i+1=j ∨ j+1=i) i j with eq|eq|eq
    · rw [eq]; exact .refl _
    · exact .edge ⟨ha,hb,1,2,eq ▸ (Join.forward (G:=G) v h i)⟩
    · exact .edge ⟨ha,hb,2,1,eq ▸ (Join.backward (G:=G) v h j)⟩
  · have eq : attach s v i=attach s v j := by simp [attach,h]
    rw [eq]; exact .refl _
private theorem live_of_parent {s : V → Bool} {d e : Point s} {v} (h : live d.1 e.1 v) (i : Port) :
    live d e (attach s v i) :=
  ⟨fun eq => h.1 ((attach_fst s v i).symm.trans (congrArg Sigma.fst eq)),
   fun eq => h.2 ((attach_fst s v i).symm.trans (congrArg Sigma.fst eq))⟩
private theorem intact {G : Graph V} {s : V → Bool} (conn : Three G) {d e x y : Point s}
    (hx : live d.1 e.1 x.1) (hy : live d.1 e.1 y.1) : Path (safe (glued G s) d e) x y := by
  have one {a b : V} (h : safe G d.1 e.1 a b) :
      Path (safe (glued G s) d e) (attach s a 0) (attach s b 0) := by
    obtain ⟨ha,hb,i,j,h⟩ := h
    exact .trans (same_cell (live_of_parent ha 0) (live_of_parent ha i))
      (.trans (.edge ⟨live_of_parent ha i,live_of_parent hb j,_,_,Join.external h⟩)
        (same_cell (live_of_parent hb j) (live_of_parent hb 0)))
  have transport {a b : V} (p : Path (safe G d.1 e.1) a b) :
      Path (safe (glued G s) d e) (attach s a 0) (attach s b 0) := by
    induction p with
    | refl => exact .refl _
    | edge e => exact one e
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh
  have front := same_cell (G:=G) (live_of_parent hx x.2.val) (live_of_parent hx 0)
  have back := same_cell (G:=G) (live_of_parent hy 0) (live_of_parent hy y.2.val)
  rw [attach_self] at front back
  exact .trans front (.trans (transport (conn _ _ _ _ hx hy)) back)
private theorem exit_port {G : Graph V} (R : Rotation G) (v w : V) (j : Port) :
    ∃ i : Port, i≠j ∧ (R.twin (v,i)).1≠w := by
  have p := (by decide : ∀ j : Port, j+1≠j ∧ j-1≠j ∧ j+1≠j-1) j
  by_cases h : (R.twin (v,j+1)).1=w
  · exact ⟨j-1,p.2.1,fun e => p.2.2 (R.simple v _ _ (h.trans e.symm))⟩
  · exact ⟨j+1,p.1,h⟩
private theorem escape_one {G : Graph V} (R : Rotation G) {s : V → Bool} {d e x : Point s}
    (hx : live d e x) (parent : x.1=d.1) : ∃ y, live d.1 e.1 y.1 ∧ Path (safe (glued G s) d e) x y := by
  let v := x.1
  have rep : attach s v x.2.val=x := attach_self x
  have other : attach s v d.2.val=d :=
    (congrArg (fun z => attach s z d.2.val) parent).trans (attach_self d)
  have hx' : live d e (attach s v x.2.val) := (congrArg (live d e) rep).mpr hx
  have exit (i : Port) (hi : live d e (attach s v i)) (out : live d.1 e.1 (R.twin (v,i)).1) :
      ∃ y, live d.1 e.1 y.1 ∧ Path (safe (glued G s) d e) x y := by
    let n := R.twin (v,i)
    refine ⟨attach s n.1 n.2,(congrArg (live d.1 e.1) (attach_fst s n.1 n.2)).mpr out,?_⟩
    have p := same_cell (G:=G) hx' hi
    rw [rep] at p
    exact .trans p (.edge ⟨hi,live_of_parent out n.2,_,_,Join.external ((R.joins (v,i) n).mpr rfl)⟩)
  by_cases both : v=e.1
  · have ne := R.noLoop (v,x.2.val)
    exact exit x.2.val hx' ⟨fun eq => ne (eq.trans parent.symm),fun eq => ne (eq.trans both.symm)⟩
  · have active : s v=true := by
      by_contra h
      exact hx.1 (rep.symm.trans ((show attach s v x.2.val=attach s v d.2.val by simp [attach,h]).trans other))
    obtain ⟨i,ij,away⟩ := exit_port R v e.1 d.2.val
    have hi : live d e (attach s v i) := ⟨fun eq => ij (corner_inj active (eq.trans other.symm)),
      fun eq => both ((attach_fst s v i).symm.trans (congrArg Sigma.fst eq))⟩
    exact exit i hi ⟨parent ▸ R.noLoop (v,i),away⟩
private theorem swap_live {a b v : V} (h : live a b v) : live b a v := ⟨h.2,h.1⟩
private theorem swap_path {G : Graph V} {d e a b} (p : Path (safe G d e) a b) : Path (safe G e d) a b := by
  induction p with
  | refl => exact .refl _
  | edge h => exact .edge ⟨swap_live h.1,swap_live h.2.1,h.2.2⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
theorem grow_three {G : Graph V} (R : Rotation G) (conn : Three G) (s : V → Bool) : Three (glued G s) := by
  intro d e x y hx hy
  have reach (x : Point s) (hx : live d e x) : ∃ a, live d.1 e.1 a.1 ∧ Path (safe (glued G s) d e) x a := by
    by_cases pd : x.1=d.1
    · exact escape_one R hx pd
    by_cases pe : x.1=e.1
    · obtain ⟨a,ha,p⟩ := escape_one R (swap_live hx) pe
      exact ⟨a,swap_live ha,swap_path p⟩
    exact ⟨x,⟨pd,pe⟩,.refl _⟩
  obtain ⟨a,ha,p⟩ := reach x hx
  obtain ⟨b,hb,q⟩ := reach y hy
  exact .trans p (.trans (intact conn ha hb) (.symm q))
theorem three_at_stage : ∀ m, Three (iterate ProtectedSeed.stage m).graph
  | 0 => base
  | m+1 => grow_three (atStage m) (three_at_stage m) _
end ParityTunneling.ProtectedConnectivity
