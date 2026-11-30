import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x6 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 6)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 6)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x7 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 7)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 7)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x8 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 8)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 8)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 2)]) hint9 112 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 1)]) hint9 113 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x5_113x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 0)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x5_113x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 1)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x5_113x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 2)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5), (113, 2)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
