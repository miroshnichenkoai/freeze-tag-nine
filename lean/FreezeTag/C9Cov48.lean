import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 5)]) hint9 119 [(80, 5)] = true := by
  decide +kernel

theorem cov_80x6 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 6)]) hint9 119 [(80, 6)] = true := by
  decide +kernel

theorem cov_80x7 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 7)]) hint9 119 [(80, 7)] = true := by
  decide +kernel

theorem cov_80x8 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 8)]) hint9 119 [(80, 8)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
