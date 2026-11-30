import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 7 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info7_eq : info7 = genInfo P9 7 := by
  decide +kernel

theorem srows7_eq : srows7 = genSrows P9 7 := by
  decide +kernel

theorem jrows7_eq : jrows7 = genJrows P9 7 := by
  decide +kernel

theorem srv7_eq : srv7 = genSrv P9 7 := by
  decide +kernel

theorem groups7_eq : groups7 = genGroups P9 7 := by
  decide +kernel

theorem grows7_eq : grows7 = genGrows P9 7 := by
  decide +kernel

end FreezeTag.Chord.T9
