import FreezeTag.Arc8Sub99_0
import FreezeTag.Arc8Sub99_1
import FreezeTag.Arc8Sub99_2
import FreezeTag.Arc8Sub99_3
import FreezeTag.Arc8Sub99_4
import FreezeTag.Arc8Sub99_5
import FreezeTag.Arc8Sub99_6
import FreezeTag.Arc8Sub99_7
import FreezeTag.Arc8Sub99_8
import FreezeTag.Arc8Sub99_9
import FreezeTag.Arc8Sub99_10
import FreezeTag.Arc8Sub99_11
import FreezeTag.Arc8Sub99_12
import FreezeTag.Arc8Sub99_13
import FreezeTag.Arc8Sub99_14

namespace FreezeTag.Arc

open FreezeTag.Lin

theorem Arc8Part99 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False := by
  obtain ⟨o, ho, hox⟩ := hlev 1 le_rfl (by norm_num)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
  have hlen : (badSides Arc8P 1).length = 116 := by decide +kernel
  have hlev2 : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x := fun l h1 h2 => hlev l (by omega) h2
  have hk' : k < 116 := hlen ▸ hk
  have hx2 : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, k]) x :=
    allHold_child (badSides Arc8P) (base Arc8P) [99] hk hx hox
  clear hox ho hk
  match k, hk', hx2 with
  | 0, _, h => exact Arc8Part99_0 x hbox h hlev2
  | 1, _, h => exact Arc8Part99_1 x hbox h hlev2
  | 2, _, h => exact Arc8Part99_2 x hbox h hlev2
  | 3, _, h => exact Arc8Part99_3 x hbox h hlev2
  | 4, _, h => exact Arc8Part99_4 x hbox h hlev2
  | 5, _, h => exact Arc8Part99_5 x hbox h hlev2
  | 6, _, h => exact Arc8Part99_6 x hbox h hlev2
  | 7, _, h => exact Arc8Part99_7 x hbox h hlev2
  | 8, _, h => exact Arc8Part99_8 x hbox h hlev2
  | 9, _, h => exact Arc8Part99_9 x hbox h hlev2
  | 10, _, h => exact Arc8Part99_10 x hbox h hlev2
  | 11, _, h => exact Arc8Part99_11 x hbox h hlev2
  | 12, _, h => exact Arc8Part99_12 x hbox h hlev2
  | 13, _, h => exact Arc8Part99_13 x hbox h hlev2
  | 14, _, h => exact Arc8Part99_14 x hbox h hlev2
  | 15, _, h => exact Arc8Part99_15 x hbox h hlev2
  | 16, _, h => exact Arc8Part99_16 x hbox h hlev2
  | 17, _, h => exact Arc8Part99_17 x hbox h hlev2
  | 18, _, h => exact Arc8Part99_18 x hbox h hlev2
  | 19, _, h => exact Arc8Part99_19 x hbox h hlev2
  | 20, _, h => exact Arc8Part99_20 x hbox h hlev2
  | 21, _, h => exact Arc8Part99_21 x hbox h hlev2
  | 22, _, h => exact Arc8Part99_22 x hbox h hlev2
  | 23, _, h => exact Arc8Part99_23 x hbox h hlev2
  | 24, _, h => exact Arc8Part99_24 x hbox h hlev2
  | 25, _, h => exact Arc8Part99_25 x hbox h hlev2
  | 26, _, h => exact Arc8Part99_26 x hbox h hlev2
  | 27, _, h => exact Arc8Part99_27 x hbox h hlev2
  | 28, _, h => exact Arc8Part99_28 x hbox h hlev2
  | 29, _, h => exact Arc8Part99_29 x hbox h hlev2
  | 30, _, h => exact Arc8Part99_30 x hbox h hlev2
  | 31, _, h => exact Arc8Part99_31 x hbox h hlev2
  | 32, _, h => exact Arc8Part99_32 x hbox h hlev2
  | 33, _, h => exact Arc8Part99_33 x hbox h hlev2
  | 34, _, h => exact Arc8Part99_34 x hbox h hlev2
  | 35, _, h => exact Arc8Part99_35 x hbox h hlev2
  | 36, _, h => exact Arc8Part99_36 x hbox h hlev2
  | 37, _, h => exact Arc8Part99_37 x hbox h hlev2
  | 38, _, h => exact Arc8Part99_38 x hbox h hlev2
  | 39, _, h => exact Arc8Part99_39 x hbox h hlev2
  | 40, _, h => exact Arc8Part99_40 x hbox h hlev2
  | 41, _, h => exact Arc8Part99_41 x hbox h hlev2
  | 42, _, h => exact Arc8Part99_42 x hbox h hlev2
  | 43, _, h => exact Arc8Part99_43 x hbox h hlev2
  | 44, _, h => exact Arc8Part99_44 x hbox h hlev2
  | 45, _, h => exact Arc8Part99_45 x hbox h hlev2
  | 46, _, h => exact Arc8Part99_46 x hbox h hlev2
  | 47, _, h => exact Arc8Part99_47 x hbox h hlev2
  | 48, _, h => exact Arc8Part99_48 x hbox h hlev2
  | 49, _, h => exact Arc8Part99_49 x hbox h hlev2
  | 50, _, h => exact Arc8Part99_50 x hbox h hlev2
  | 51, _, h => exact Arc8Part99_51 x hbox h hlev2
  | 52, _, h => exact Arc8Part99_52 x hbox h hlev2
  | 53, _, h => exact Arc8Part99_53 x hbox h hlev2
  | 54, _, h => exact Arc8Part99_54 x hbox h hlev2
  | 55, _, h => exact Arc8Part99_55 x hbox h hlev2
  | 56, _, h => exact Arc8Part99_56 x hbox h hlev2
  | 57, _, h => exact Arc8Part99_57 x hbox h hlev2
  | 58, _, h => exact Arc8Part99_58 x hbox h hlev2
  | 59, _, h => exact Arc8Part99_59 x hbox h hlev2
  | 60, _, h => exact Arc8Part99_60 x hbox h hlev2
  | 61, _, h => exact Arc8Part99_61 x hbox h hlev2
  | 62, _, h => exact Arc8Part99_62 x hbox h hlev2
  | 63, _, h => exact Arc8Part99_63 x hbox h hlev2
  | 64, _, h => exact Arc8Part99_64 x hbox h hlev2
  | 65, _, h => exact Arc8Part99_65 x hbox h hlev2
  | 66, _, h => exact Arc8Part99_66 x hbox h hlev2
  | 67, _, h => exact Arc8Part99_67 x hbox h hlev2
  | 68, _, h => exact Arc8Part99_68 x hbox h hlev2
  | 69, _, h => exact Arc8Part99_69 x hbox h hlev2
  | 70, _, h => exact Arc8Part99_70 x hbox h hlev2
  | 71, _, h => exact Arc8Part99_71 x hbox h hlev2
  | 72, _, h => exact Arc8Part99_72 x hbox h hlev2
  | 73, _, h => exact Arc8Part99_73 x hbox h hlev2
  | 74, _, h => exact Arc8Part99_74 x hbox h hlev2
  | 75, _, h => exact Arc8Part99_75 x hbox h hlev2
  | 76, _, h => exact Arc8Part99_76 x hbox h hlev2
  | 77, _, h => exact Arc8Part99_77 x hbox h hlev2
  | 78, _, h => exact Arc8Part99_78 x hbox h hlev2
  | 79, _, h => exact Arc8Part99_79 x hbox h hlev2
  | 80, _, h => exact Arc8Part99_80 x hbox h hlev2
  | 81, _, h => exact Arc8Part99_81 x hbox h hlev2
  | 82, _, h => exact Arc8Part99_82 x hbox h hlev2
  | 83, _, h => exact Arc8Part99_83 x hbox h hlev2
  | 84, _, h => exact Arc8Part99_84 x hbox h hlev2
  | 85, _, h => exact Arc8Part99_85 x hbox h hlev2
  | 86, _, h => exact Arc8Part99_86 x hbox h hlev2
  | 87, _, h => exact Arc8Part99_87 x hbox h hlev2
  | 88, _, h => exact Arc8Part99_88 x hbox h hlev2
  | 89, _, h => exact Arc8Part99_89 x hbox h hlev2
  | 90, _, h => exact Arc8Part99_90 x hbox h hlev2
  | 91, _, h => exact Arc8Part99_91 x hbox h hlev2
  | 92, _, h => exact Arc8Part99_92 x hbox h hlev2
  | 93, _, h => exact Arc8Part99_93 x hbox h hlev2
  | 94, _, h => exact Arc8Part99_94 x hbox h hlev2
  | 95, _, h => exact Arc8Part99_95 x hbox h hlev2
  | 96, _, h => exact Arc8Part99_96 x hbox h hlev2
  | 97, _, h => exact Arc8Part99_97 x hbox h hlev2
  | 98, _, h => exact Arc8Part99_98 x hbox h hlev2
  | 99, _, h => exact Arc8Part99_99 x hbox h hlev2
  | 100, _, h => exact Arc8Part99_100 x hbox h hlev2
  | 101, _, h => exact Arc8Part99_101 x hbox h hlev2
  | 102, _, h => exact Arc8Part99_102 x hbox h hlev2
  | 103, _, h => exact Arc8Part99_103 x hbox h hlev2
  | 104, _, h => exact Arc8Part99_104 x hbox h hlev2
  | 105, _, h => exact Arc8Part99_105 x hbox h hlev2
  | 106, _, h => exact Arc8Part99_106 x hbox h hlev2
  | 107, _, h => exact Arc8Part99_107 x hbox h hlev2
  | 108, _, h => exact Arc8Part99_108 x hbox h hlev2
  | 109, _, h => exact Arc8Part99_109 x hbox h hlev2
  | 110, _, h => exact Arc8Part99_110 x hbox h hlev2
  | 111, _, h => exact Arc8Part99_111 x hbox h hlev2
  | 112, _, h => exact Arc8Part99_112 x hbox h hlev2
  | 113, _, h => exact Arc8Part99_113 x hbox h hlev2
  | 114, _, h => exact Arc8Part99_114 x hbox h hlev2
  | 115, _, h => exact Arc8Part99_115 x hbox h hlev2
  | _ + 116, h, _ => exact absurd h (by omega)

end FreezeTag.Arc
