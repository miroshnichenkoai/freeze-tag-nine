import FreezeTag.C9CovDefs

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

theorem cov_80x4_81x5_82x0_83x1_112x4_113x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 1)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 0)]) hint9 112 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 0)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 1)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 1)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 2)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 2)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 3)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 3)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 0)]) hint9 110 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 0)] = true := by
  decide +kernel

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 1)]) hint9 110 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 1)] = true := by
  decide +kernel

end FreezeTag.Chord.T9
