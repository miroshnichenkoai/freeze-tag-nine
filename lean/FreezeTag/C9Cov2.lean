import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x1_82x1_84x1_83x1_48x3_49x4_50x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4), (50, 1)]) hint9 112 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4), (50, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x1_48x3_49x4_50x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4), (50, 2)]) hint9 112 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4), (50, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x1_48x3_49x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 5)]) hint9 113 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 5)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x1_48x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 4)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 4)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x1_48x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 5)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 5)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x1_48x6 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 6)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 6)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x1_48x7 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 7)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 7)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x1_48x8 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 8)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 8)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
