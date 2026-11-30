import FreezeTag.T9P0
import FreezeTag.T9P1
import FreezeTag.T9P2
import FreezeTag.T9P3
import FreezeTag.T9P4
import FreezeTag.T9P5
import FreezeTag.T9P6
import FreezeTag.T9P7
import FreezeTag.T9P8
import FreezeTag.T9G0
import FreezeTag.T9G1
import FreezeTag.T9G2
import FreezeTag.T9G3
import FreezeTag.T9G4
import FreezeTag.T9G5
import FreezeTag.T9G6
import FreezeTag.T9G7
import FreezeTag.T9G8
import FreezeTag.T9BaseAll

/-! The tables of the nine-point search for the merged bin `Λ ∈ [2.8284, 4]`, `β ≤ 0.747`, `g1 ≥ 0.09`, with the
reflection row `g_1 ≥ g_8` at the end of the base. -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

def P9 : Params := ⟨9, 900, 7470, 28284, 40000⟩

def tabs9 : Tables2 :=
  { base := baseAll
    info := [info0, info1, info2, info3, info4, info5, info6, info7, info8]
    srows := [srows0, srows1, srows2, srows3, srows4, srows5, srows6, srows7, srows8]
    jrows := [jrows0, jrows1, jrows2, jrows3, jrows4, jrows5, jrows6, jrows7, jrows8]
    srv := [srv0, srv1, srv2, srv3, srv4, srv5, srv6, srv7, srv8]
    groups := [groups0, groups1, groups2, groups3, groups4, groups5, groups6, groups7, groups8]
    grows := [grows0, grows1, grows2, grows3, grows4, grows5, grows6, grows7, grows8] }

theorem tabs9_base_len : tabs9.base.length = 2833 := by
  decide +kernel

end FreezeTag.Chord.T9
