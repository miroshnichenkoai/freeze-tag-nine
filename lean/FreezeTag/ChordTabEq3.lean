import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 3 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info3_eq : info3 = genInfo P9 3 := by
  decide +kernel

theorem srows3_eq : srows3 = genSrows P9 3 := by
  decide +kernel

theorem jrows3_eq : jrows3 = genJrows P9 3 := by
  decide +kernel

theorem srv3_eq : srv3 = genSrv P9 3 := by
  decide +kernel

theorem groups3_eq : groups3 = genGroups P9 3 := by
  decide +kernel

theorem grows3_eq : grows3 = genGrows P9 3 := by
  decide +kernel

end FreezeTag.Chord.T9
