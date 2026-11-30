import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 5 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info5_eq : info5 = genInfo P9 5 := by
  decide +kernel

theorem srows5_eq : srows5 = genSrows P9 5 := by
  decide +kernel

theorem jrows5_eq : jrows5 = genJrows P9 5 := by
  decide +kernel

theorem srv5_eq : srv5 = genSrv P9 5 := by
  decide +kernel

theorem groups5_eq : groups5 = genGroups P9 5 := by
  decide +kernel

theorem grows5_eq : grows5 = genGrows P9 5 := by
  decide +kernel

end FreezeTag.Chord.T9
