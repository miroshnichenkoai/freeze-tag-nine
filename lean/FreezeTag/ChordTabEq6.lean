import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 6 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info6_eq : info6 = genInfo P9 6 := by
  decide +kernel

theorem srows6_eq : srows6 = genSrows P9 6 := by
  decide +kernel

theorem jrows6_eq : jrows6 = genJrows P9 6 := by
  decide +kernel

theorem srv6_eq : srv6 = genSrv P9 6 := by
  decide +kernel

theorem groups6_eq : groups6 = genGroups P9 6 := by
  decide +kernel

theorem grows6_eq : grows6 = genGrows P9 6 := by
  decide +kernel

end FreezeTag.Chord.T9
