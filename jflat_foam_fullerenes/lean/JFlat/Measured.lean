/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Entries

namespace JFlat.Disk.Roots
noncomputable section

variable {K : Type} [Field K] (r : Roots K) {t : Frame} {s : Square} {lift : Bool}

structure Blocks (t : Frame) (d : Quad) (s : Square) : Prop where
  g0 : r.GramSum t 0 d.a s.g[0]!
  g1 : r.GramSum t 1 d.b s.g[1]!
  g2 : r.GramSum t 2 d.c s.g[2]!
  g3 : r.GramSum t 3 d.d s.g[3]!
  p0 : r.ImageSum t 0 d.b d.a s.p[0]!
  p1 : r.ImageSum t 1 d.c d.b s.p[1]!
  p2 : r.ImageSum t 2 d.d d.c s.p[2]!
  p3 : r.ImageSum t 3 d.a d.d s.p[3]!

theorem blocks {d : Quad} {web : Web} {mark : ℕ} (dir : r.Direct t)
    (src : t.source web mark d lift = true) (ok : t.valid d s = true) : r.Blocks t d s := by
  simp only [Frame.source,Bool.and_eq_true] at src
  obtain ⟨⟨⟨⟨_,x⟩,y⟩,z⟩,w⟩ := src
  simp only [Frame.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨gx,gy⟩,gz⟩,gw⟩,pa⟩,pb⟩,pc⟩,pd⟩ := ok
  exact ⟨r.gram_sum dir (by decide) x gx,r.gram_sum dir (by decide) y gy,
    r.gram_sum dir (by decide) z gz,r.gram_sum dir (by decide) w gw,
    r.image_sum dir (by decide) x y pa,r.image_sum dir (by decide) y z pb,
    r.image_sum dir (by decide) z w pc,r.image_sum dir (by decide) w x pd⟩

theorem blocks_c30 :
    ∃ t s, cFrame = some t ∧ c30FromRotation = some s ∧ r.Blocks t cDims s := by
  obtain ⟨s,e,_⟩ := c30_certificate
  have h := (Bool.and_eq_true_iff.mp four_replay).1
  obtain ⟨t,q⟩ := actual_frames.1
  rw [q,e] at h
  obtain ⟨p,g⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨t,s,q,e,r.blocks (r.direct_c30 q) p g⟩

theorem blocks_w4 :
    ∃ raw t u z, wFrames = some (raw,t,u) ∧ w4FromRotation = some z ∧
      r.Blocks t wSmall z.small ∧ r.Blocks u wDims z.one := by
  obtain ⟨z,e,_⟩ := w4_certificate
  have h := (Bool.and_eq_true_iff.mp four_replay).2
  obtain ⟨raw,t,u,q⟩ := actual_frames.2
  rw [q,e] at h
  simp only [wPass,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,x⟩,a⟩,y⟩,b⟩ := h
  obtain ⟨_,d,f⟩ := r.direct_w4 q
  exact ⟨raw,t,u,z,q,e,r.blocks d x a,r.blocks f y b⟩

/-- The adapted raw sample has a nine-word expression in column 127.
It is homogeneous, but the one-word branch of Frame.prepared does not
apply to that column. -/
theorem raw_sum {raw u : Frame} {z : WResult} (trace : wFrames = some (raw,t,u))
    (e : w4FromRotation = some z) : r.GramSum raw 0 180 z.base[0]! := by
  have h := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,e] at h
  simp only [wPass,Bool.and_eq_true] at h
  have ok := h.1.1.1.1.1.1
  have p := Parity.raw_ok trace
  obtain ⟨size,rows⟩ := Bool.and_eq_true_iff.mp p
  have mem (i : Fin 180) : raw.original 0 i.val ∈ raw.words[0]!.toList := by
    have hi : i.val < raw.words[0]!.size := by rw [eq_of_beq size]; exact i.isLt
    unfold Frame.original
    rw [getElem!_pos raw.words[0]! i.val hi]
    exact Array.getElem_mem_toList hi
  have col (i : Fin 180) : raw.v 0 i.val = raw.observe 0 (raw.original 0 i.val) :=
    of_decide_eq_true (List.all_eq_true.mp rows i (List.mem_finRange i))
  intro i k
  have pair := ((r.direct_w4 trace).1 0 (by decide) _ (mem k)).1 _ (mem i)
  rw [← col k,← col i] at pair
  exact r.filter_sum pair (block_bit ok i k)

end
end JFlat.Disk.Roots
