import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 1)]) hint9 113 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 3)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 4)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 4)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 0)]) hint9 112 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 0)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 1)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 2)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 3)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 3)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
