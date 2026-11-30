import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 3)]) hint9 118 [(80, 4), (81, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 4)]) hint9 118 [(80, 4), (81, 4)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 0)]) hint9 116 [(80, 4), (81, 5), (82, 0), (83, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 0)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 1)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 2)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 3)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 0)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 0)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
