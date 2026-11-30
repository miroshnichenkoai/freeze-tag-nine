import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 8 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info8_eq : info8 = genInfo P9 8 := by
  decide +kernel

theorem srows8_eq : srows8 = genSrows P9 8 := by
  decide +kernel

theorem jrows8_eq : jrows8 = genJrows P9 8 := by
  decide +kernel

theorem srv8_eq : srv8 = genSrv P9 8 := by
  decide +kernel

theorem groups8_eq : groups8 = genGroups P9 8 := by
  decide +kernel

theorem grows8_eq : grows8 = genGrows P9 8 := by
  decide +kernel

end FreezeTag.Chord.T9
