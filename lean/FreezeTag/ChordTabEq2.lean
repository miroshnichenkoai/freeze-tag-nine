import FreezeTag.ChordTabGen
import FreezeTag.T9All

/-! The stored tables of point 2 equal the generator's (kernel computation). -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 100000

theorem info2_eq : info2 = genInfo P9 2 := by
  decide +kernel

theorem srows2_eq : srows2 = genSrows P9 2 := by
  decide +kernel

theorem jrows2_eq : jrows2 = genJrows P9 2 := by
  decide +kernel

theorem srv2_eq : srv2 = genSrv P9 2 := by
  decide +kernel

theorem groups2_eq : groups2 = genGroups P9 2 := by
  decide +kernel

theorem grows2_eq : grows2 = genGrows P9 2 := by
  decide +kernel

end FreezeTag.Chord.T9
