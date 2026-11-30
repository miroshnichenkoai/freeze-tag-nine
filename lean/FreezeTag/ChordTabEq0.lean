import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 0 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info0_eq : info0 = genInfo P9 0 := by
  decide +kernel

theorem srows0_eq : srows0 = genSrows P9 0 := by
  decide +kernel

theorem jrows0_eq : jrows0 = genJrows P9 0 := by
  decide +kernel

theorem srv0_eq : srv0 = genSrv P9 0 := by
  decide +kernel

theorem groups0_eq : groups0 = genGroups P9 0 := by
  decide +kernel

theorem grows0_eq : grows0 = genGrows P9 0 := by
  decide +kernel

end FreezeTag.Chord.T9
