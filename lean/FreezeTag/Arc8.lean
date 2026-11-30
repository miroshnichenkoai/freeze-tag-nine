import FreezeTag.Arc8Part0
import FreezeTag.Arc8Part1
import FreezeTag.Arc8Part2
import FreezeTag.Arc8Part3
import FreezeTag.Arc8Part4
import FreezeTag.Arc8Part5
import FreezeTag.Arc8Part6
import FreezeTag.Arc8Part7
import FreezeTag.Arc8Part8
import FreezeTag.Arc8Part9
import FreezeTag.Arc8Part10
import FreezeTag.Arc8Part11
import FreezeTag.Arc8Part12
import FreezeTag.Arc8Part13
import FreezeTag.Arc8Part14
import FreezeTag.Arc8Part15
import FreezeTag.Arc8Part16
import FreezeTag.Arc8Part17
import FreezeTag.Arc8Part18
import FreezeTag.Arc8Part19
import FreezeTag.Arc8Part20
import FreezeTag.Arc8Part21
import FreezeTag.Arc8Part22
import FreezeTag.Arc8Part23
import FreezeTag.Arc8Part24
import FreezeTag.Arc8Part25
import FreezeTag.Arc8Part26
import FreezeTag.Arc8Part27
import FreezeTag.Arc8Part28
import FreezeTag.Arc8Part29
import FreezeTag.Arc8Part30
import FreezeTag.Arc8Part31
import FreezeTag.Arc8Part32
import FreezeTag.Arc8Part33
import FreezeTag.Arc8Part34
import FreezeTag.Arc8Part35
import FreezeTag.Arc8Part36
import FreezeTag.Arc8Part37
import FreezeTag.Arc8Part38
import FreezeTag.Arc8Part39
import FreezeTag.Arc8Part40
import FreezeTag.Arc8Part41
import FreezeTag.Arc8Part42
import FreezeTag.Arc8Part43
import FreezeTag.Arc8Part44
import FreezeTag.Arc8Part45
import FreezeTag.Arc8Part46
import FreezeTag.Arc8Part47
import FreezeTag.Arc8Part48
import FreezeTag.Arc8Part49
import FreezeTag.Arc8Part50
import FreezeTag.Arc8Part51
import FreezeTag.Arc8Part52
import FreezeTag.Arc8Part53
import FreezeTag.Arc8Part54
import FreezeTag.Arc8Part55
import FreezeTag.Arc8Part56
import FreezeTag.Arc8Part57
import FreezeTag.Arc8Part58
import FreezeTag.Arc8Part59
import FreezeTag.Arc8Part60
import FreezeTag.Arc8Part61
import FreezeTag.Arc8Part62
import FreezeTag.Arc8Part63
import FreezeTag.Arc8Part64
import FreezeTag.Arc8Part65
import FreezeTag.Arc8Part66
import FreezeTag.Arc8Part67
import FreezeTag.Arc8Part68
import FreezeTag.Arc8Part69
import FreezeTag.Arc8Part70
import FreezeTag.Arc8Part71
import FreezeTag.Arc8Part72
import FreezeTag.Arc8Part73
import FreezeTag.Arc8Part74
import FreezeTag.Arc8Part75
import FreezeTag.Arc8Part76
import FreezeTag.Arc8Part77
import FreezeTag.Arc8Part78
import FreezeTag.Arc8Part79
import FreezeTag.Arc8Part80
import FreezeTag.Arc8Part81
import FreezeTag.Arc8Part82
import FreezeTag.Arc8Part83
import FreezeTag.Arc8Part84
import FreezeTag.Arc8Part85
import FreezeTag.Arc8Part86
import FreezeTag.Arc8Part87
import FreezeTag.Arc8Part88
import FreezeTag.Arc8Part89
import FreezeTag.Arc8Part90
import FreezeTag.Arc8Part91
import FreezeTag.Arc8Part92
import FreezeTag.Arc8Part93
import FreezeTag.Arc8Part94
import FreezeTag.Arc8Part95
import FreezeTag.Arc8Part96
import FreezeTag.Arc8Part97
import FreezeTag.Arc8Part98
import FreezeTag.Arc8Part99
import FreezeTag.Arc8Part100
import FreezeTag.Arc8Part101
import FreezeTag.Arc8Part102
import FreezeTag.Arc8Part103
import FreezeTag.Arc8Part104
import FreezeTag.Arc8Part105
import FreezeTag.Arc8Part106
import FreezeTag.Arc8Part107
import FreezeTag.Arc8Part108
import FreezeTag.Arc8Part109
import FreezeTag.Arc8Part110
import FreezeTag.Arc8Part111
import FreezeTag.Arc8Part112
import FreezeTag.Arc8Part113
import FreezeTag.Arc8Part114
import FreezeTag.Arc8Part115

/-! The arc search `Arc8`, checked by the kernel branch by branch: one part per option of point 0. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

theorem Arc8_len0 : (badSides Arc8P 0).length = 116 := by
  decide +kernel

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem Arc8_refute (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x) (hbase : AllHold (base Arc8P) x)
    (hopts : ∀ j < 8, ∃ o ∈ badSides Arc8P j, AllHold o x) : False := by
  obtain ⟨o, ho, hox⟩ := hopts 0 (by norm_num)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
  have hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [j]) x := by
    rw [nodeCons_single _ _ hj]
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hbase r h
    · exact hox r h
  have hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x := fun l _ hl => hopts l hl
  have hj' : j < 116 := Arc8_len0 ▸ hj
  clear hox ho hj
  match j, hj', hx with
  | 0, _, h => exact Arc8Part0 x hbox h hlev
  | 1, _, h => exact Arc8Part1 x hbox h hlev
  | 2, _, h => exact Arc8Part2 x hbox h hlev
  | 3, _, h => exact Arc8Part3 x hbox h hlev
  | 4, _, h => exact Arc8Part4 x hbox h hlev
  | 5, _, h => exact Arc8Part5 x hbox h hlev
  | 6, _, h => exact Arc8Part6 x hbox h hlev
  | 7, _, h => exact Arc8Part7 x hbox h hlev
  | 8, _, h => exact Arc8Part8 x hbox h hlev
  | 9, _, h => exact Arc8Part9 x hbox h hlev
  | 10, _, h => exact Arc8Part10 x hbox h hlev
  | 11, _, h => exact Arc8Part11 x hbox h hlev
  | 12, _, h => exact Arc8Part12 x hbox h hlev
  | 13, _, h => exact Arc8Part13 x hbox h hlev
  | 14, _, h => exact Arc8Part14 x hbox h hlev
  | 15, _, h => exact Arc8Part15 x hbox h hlev
  | 16, _, h => exact Arc8Part16 x hbox h hlev
  | 17, _, h => exact Arc8Part17 x hbox h hlev
  | 18, _, h => exact Arc8Part18 x hbox h hlev
  | 19, _, h => exact Arc8Part19 x hbox h hlev
  | 20, _, h => exact Arc8Part20 x hbox h hlev
  | 21, _, h => exact Arc8Part21 x hbox h hlev
  | 22, _, h => exact Arc8Part22 x hbox h hlev
  | 23, _, h => exact Arc8Part23 x hbox h hlev
  | 24, _, h => exact Arc8Part24 x hbox h hlev
  | 25, _, h => exact Arc8Part25 x hbox h hlev
  | 26, _, h => exact Arc8Part26 x hbox h hlev
  | 27, _, h => exact Arc8Part27 x hbox h hlev
  | 28, _, h => exact Arc8Part28 x hbox h hlev
  | 29, _, h => exact Arc8Part29 x hbox h hlev
  | 30, _, h => exact Arc8Part30 x hbox h hlev
  | 31, _, h => exact Arc8Part31 x hbox h hlev
  | 32, _, h => exact Arc8Part32 x hbox h hlev
  | 33, _, h => exact Arc8Part33 x hbox h hlev
  | 34, _, h => exact Arc8Part34 x hbox h hlev
  | 35, _, h => exact Arc8Part35 x hbox h hlev
  | 36, _, h => exact Arc8Part36 x hbox h hlev
  | 37, _, h => exact Arc8Part37 x hbox h hlev
  | 38, _, h => exact Arc8Part38 x hbox h hlev
  | 39, _, h => exact Arc8Part39 x hbox h hlev
  | 40, _, h => exact Arc8Part40 x hbox h hlev
  | 41, _, h => exact Arc8Part41 x hbox h hlev
  | 42, _, h => exact Arc8Part42 x hbox h hlev
  | 43, _, h => exact Arc8Part43 x hbox h hlev
  | 44, _, h => exact Arc8Part44 x hbox h hlev
  | 45, _, h => exact Arc8Part45 x hbox h hlev
  | 46, _, h => exact Arc8Part46 x hbox h hlev
  | 47, _, h => exact Arc8Part47 x hbox h hlev
  | 48, _, h => exact Arc8Part48 x hbox h hlev
  | 49, _, h => exact Arc8Part49 x hbox h hlev
  | 50, _, h => exact Arc8Part50 x hbox h hlev
  | 51, _, h => exact Arc8Part51 x hbox h hlev
  | 52, _, h => exact Arc8Part52 x hbox h hlev
  | 53, _, h => exact Arc8Part53 x hbox h hlev
  | 54, _, h => exact Arc8Part54 x hbox h hlev
  | 55, _, h => exact Arc8Part55 x hbox h hlev
  | 56, _, h => exact Arc8Part56 x hbox h hlev
  | 57, _, h => exact Arc8Part57 x hbox h hlev
  | 58, _, h => exact Arc8Part58 x hbox h hlev
  | 59, _, h => exact Arc8Part59 x hbox h hlev
  | 60, _, h => exact Arc8Part60 x hbox h hlev
  | 61, _, h => exact Arc8Part61 x hbox h hlev
  | 62, _, h => exact Arc8Part62 x hbox h hlev
  | 63, _, h => exact Arc8Part63 x hbox h hlev
  | 64, _, h => exact Arc8Part64 x hbox h hlev
  | 65, _, h => exact Arc8Part65 x hbox h hlev
  | 66, _, h => exact Arc8Part66 x hbox h hlev
  | 67, _, h => exact Arc8Part67 x hbox h hlev
  | 68, _, h => exact Arc8Part68 x hbox h hlev
  | 69, _, h => exact Arc8Part69 x hbox h hlev
  | 70, _, h => exact Arc8Part70 x hbox h hlev
  | 71, _, h => exact Arc8Part71 x hbox h hlev
  | 72, _, h => exact Arc8Part72 x hbox h hlev
  | 73, _, h => exact Arc8Part73 x hbox h hlev
  | 74, _, h => exact Arc8Part74 x hbox h hlev
  | 75, _, h => exact Arc8Part75 x hbox h hlev
  | 76, _, h => exact Arc8Part76 x hbox h hlev
  | 77, _, h => exact Arc8Part77 x hbox h hlev
  | 78, _, h => exact Arc8Part78 x hbox h hlev
  | 79, _, h => exact Arc8Part79 x hbox h hlev
  | 80, _, h => exact Arc8Part80 x hbox h hlev
  | 81, _, h => exact Arc8Part81 x hbox h hlev
  | 82, _, h => exact Arc8Part82 x hbox h hlev
  | 83, _, h => exact Arc8Part83 x hbox h hlev
  | 84, _, h => exact Arc8Part84 x hbox h hlev
  | 85, _, h => exact Arc8Part85 x hbox h hlev
  | 86, _, h => exact Arc8Part86 x hbox h hlev
  | 87, _, h => exact Arc8Part87 x hbox h hlev
  | 88, _, h => exact Arc8Part88 x hbox h hlev
  | 89, _, h => exact Arc8Part89 x hbox h hlev
  | 90, _, h => exact Arc8Part90 x hbox h hlev
  | 91, _, h => exact Arc8Part91 x hbox h hlev
  | 92, _, h => exact Arc8Part92 x hbox h hlev
  | 93, _, h => exact Arc8Part93 x hbox h hlev
  | 94, _, h => exact Arc8Part94 x hbox h hlev
  | 95, _, h => exact Arc8Part95 x hbox h hlev
  | 96, _, h => exact Arc8Part96 x hbox h hlev
  | 97, _, h => exact Arc8Part97 x hbox h hlev
  | 98, _, h => exact Arc8Part98 x hbox h hlev
  | 99, _, h => exact Arc8Part99 x hbox h hlev
  | 100, _, h => exact Arc8Part100 x hbox h hlev
  | 101, _, h => exact Arc8Part101 x hbox h hlev
  | 102, _, h => exact Arc8Part102 x hbox h hlev
  | 103, _, h => exact Arc8Part103 x hbox h hlev
  | 104, _, h => exact Arc8Part104 x hbox h hlev
  | 105, _, h => exact Arc8Part105 x hbox h hlev
  | 106, _, h => exact Arc8Part106 x hbox h hlev
  | 107, _, h => exact Arc8Part107 x hbox h hlev
  | 108, _, h => exact Arc8Part108 x hbox h hlev
  | 109, _, h => exact Arc8Part109 x hbox h hlev
  | 110, _, h => exact Arc8Part110 x hbox h hlev
  | 111, _, h => exact Arc8Part111 x hbox h hlev
  | 112, _, h => exact Arc8Part112 x hbox h hlev
  | 113, _, h => exact Arc8Part113 x hbox h hlev
  | 114, _, h => exact Arc8Part114 x hbox h hlev
  | 115, _, h => exact Arc8Part115 x hbox h hlev
  | _ + 116, h, _ => exact absurd h (by omega)

end FreezeTag.Arc
