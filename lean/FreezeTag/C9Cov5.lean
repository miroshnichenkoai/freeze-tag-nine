import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x1_82x1_84x1_83x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 3)]) hint9 115 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 2)]) hint9 116 [(80, 4), (81, 1), (82, 1), (84, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 2)]) hint9 117 [(80, 4), (81, 1), (82, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 0)]) hint9 116 [(80, 4), (81, 2), (82, 0), (83, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 0)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 1)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 2)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x2_82x0_83x1_48x3_49x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 0)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 0)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
