import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x2_82x0_83x1_48x3_49x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 1)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x3_49x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 2)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x3_49x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 3)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x3_49x4_50x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4), (50, 0)]) hint9 113 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4), (50, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x3_49x4_50x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4), (50, 1)]) hint9 113 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4), (50, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x3_49x4_50x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4), (50, 2)]) hint9 113 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4), (50, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x3_49x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 5)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 5)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 0)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 0)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
