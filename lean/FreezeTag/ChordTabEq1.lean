import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 1 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info1_eq : info1 = genInfo P9 1 := by
  decide +kernel

theorem srows1_eq : srows1 = genSrows P9 1 := by
  decide +kernel

theorem jrows1_eq : jrows1 = genJrows P9 1 := by
  decide +kernel

theorem srv1_eq : srv1 = genSrv P9 1 := by
  decide +kernel

theorem groups1_eq : groups1 = genGroups P9 1 := by
  decide +kernel

theorem grows1_eq : grows1 = genGrows P9 1 := by
  decide +kernel

end FreezeTag.Chord.T9
