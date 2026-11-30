import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x1_82x1_84x1_83x2_48x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 0)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x2_48x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 1)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x2_48x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 2)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x2_48x3_49x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 0)]) hint9 113 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x2_48x3_49x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 1)]) hint9 113 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x2_48x3_49x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 2)]) hint9 113 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x2_48x3_49x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 3)]) hint9 113 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x2_48x3_49x4_50x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 4), (50, 0)]) hint9 112 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 4), (50, 0)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
