import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x5_82x0_83x1_112x5_113x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 3)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x5_113x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 4)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 4)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x5_113x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 5)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 5)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x6 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 6)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 6)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x7 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 7)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 7)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x8 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 8)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 8)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 2)]) hint9 116 [(80, 4), (81, 5), (82, 0), (83, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 1)]) hint9 117 [(80, 4), (81, 5), (82, 1)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
