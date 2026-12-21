/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SplitField
import JFlat.Measured
import JFlat.PrintedSum

namespace JFlat.Disk.Scalar4
noncomputable section

/-- All twenty-five matrix blocks and, separately, the four-by-four
printed probe. No drawing, gluing law or state-space data are premises. -/
theorem closed_tables :
    (∃ t s, cFrame = some t ∧ c30FromRotation = some s ∧ roots.Blocks t cDims s) ∧
    (∃ raw t u z, wFrames = some (raw,t,u) ∧ w4FromRotation = some z ∧
      roots.GramSum raw 0 180 z.base[0]! ∧ roots.Blocks t wSmall z.small ∧
      roots.Blocks u wDims z.one ∧ roots.PrintedSum t ∧ roots.PrintedSum u) := by
  obtain ⟨raw,t,u,z,e,q,a,b⟩ := roots.blocks_w4
  exact ⟨roots.blocks_c30,raw,t,u,z,e,q,roots.raw_sum e q,a,b,roots.printed_w4 e⟩

end
end JFlat.Disk.Scalar4
