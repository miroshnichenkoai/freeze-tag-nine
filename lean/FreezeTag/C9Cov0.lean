import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 0)]) hint9 119 [(80, 0)] = true := by
  decide +kernel

theorem cov_80x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 1)]) hint9 119 [(80, 1)] = true := by
  decide +kernel

theorem cov_80x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 2)]) hint9 119 [(80, 2)] = true := by
  decide +kernel

theorem cov_80x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 3)]) hint9 119 [(80, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 0)]) hint9 118 [(80, 4), (81, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 0)]) hint9 117 [(80, 4), (81, 1), (82, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 0)]) hint9 116 [(80, 4), (81, 1), (82, 1), (84, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x1_82x1_84x1_83x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 0)]) hint9 115 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 0)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
