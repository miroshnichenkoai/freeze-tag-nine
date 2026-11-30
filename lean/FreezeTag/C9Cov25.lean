import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 2)]) hint9 112 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 1)]) hint9 113 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 5)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 5)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x6 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 6)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 6)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x7 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 7)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 7)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x8 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 8)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 8)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 2)]) hint9 116 [(80, 4), (81, 2), (82, 0), (83, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 1)]) hint9 117 [(80, 4), (81, 2), (82, 1)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
