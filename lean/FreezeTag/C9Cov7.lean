import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x2_82x0_83x1_48x4_49x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 1)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 0)]) hint9 112 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 0)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 1)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 2)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 0)]) hint9 110 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 1)]) hint9 110 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 2)]) hint9 110 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 2)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
