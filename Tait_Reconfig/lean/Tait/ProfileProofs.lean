import Tait.Fullerenes

namespace Tait.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem c20_color_count : (colorings c20).size = 10 := by decide +kernel
theorem c28_color_count : (colorings c28).size = 30 := by decide +kernel

/-- Exhaustive embedded graph calculations in Section 4. These two larger evaluations
use Lean native decision. Their axiom reports expose this dependency. -/
theorem inscribed_tetrahedra : dodecahedronProfile = true := by native_decide
theorem tetrahedral_rigidity : tetrahedralProfile = true := by native_decide

end Tait.Finite
