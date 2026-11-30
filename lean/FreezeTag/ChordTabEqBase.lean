import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored base of the merged bin equals the generator's base with the reflection row `g_1 ≥ g_8`. -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem baseAll_eq : baseAll = (base P9 ++ [ge (Form.var 1) (Form.var 8) false]).map toSparse := by
  decide +kernel

end FreezeTag.Chord.T9
