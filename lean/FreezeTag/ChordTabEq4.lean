import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 4 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info4_eq : info4 = genInfo P9 4 := by
  decide +kernel

theorem srows4_eq : srows4 = genSrows P9 4 := by
  decide +kernel

theorem jrows4_eq : jrows4 = genJrows P9 4 := by
  decide +kernel

theorem srv4_eq : srv4 = genSrv P9 4 := by
  decide +kernel

theorem groups4_eq : groups4 = genGroups P9 4 := by
  decide +kernel

theorem grows4_eq : grows4 = genGrows P9 4 := by
  decide +kernel

end FreezeTag.Chord.T9
