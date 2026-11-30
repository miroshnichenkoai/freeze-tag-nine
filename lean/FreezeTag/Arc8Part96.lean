import FreezeTag.Arc8Sub96_0
import FreezeTag.Arc8Sub96_1
import FreezeTag.Arc8Sub96_2
import FreezeTag.Arc8Sub96_3
import FreezeTag.Arc8Sub96_4
import FreezeTag.Arc8Sub96_5
import FreezeTag.Arc8Sub96_6
import FreezeTag.Arc8Sub96_7
import FreezeTag.Arc8Sub96_8
import FreezeTag.Arc8Sub96_9
import FreezeTag.Arc8Sub96_10
import FreezeTag.Arc8Sub96_11
import FreezeTag.Arc8Sub96_12
import FreezeTag.Arc8Sub96_13
import FreezeTag.Arc8Sub96_14

namespace FreezeTag.Arc

open FreezeTag.Lin

theorem Arc8Part96 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False := by
  obtain ⟨o, ho, hox⟩ := hlev 1 le_rfl (by norm_num)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
  have hlen : (badSides Arc8P 1).length = 116 := by decide +kernel
  have hlev2 : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x := fun l h1 h2 => hlev l (by omega) h2
  have hk' : k < 116 := hlen ▸ hk
  have hx2 : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, k]) x :=
    allHold_child (badSides Arc8P) (base Arc8P) [96] hk hx hox
  clear hox ho hk
  match k, hk', hx2 with
  | 0, _, h => exact Arc8Part96_0 x hbox h hlev2
  | 1, _, h => exact Arc8Part96_1 x hbox h hlev2
  | 2, _, h => exact Arc8Part96_2 x hbox h hlev2
  | 3, _, h => exact Arc8Part96_3 x hbox h hlev2
  | 4, _, h => exact Arc8Part96_4 x hbox h hlev2
  | 5, _, h => exact Arc8Part96_5 x hbox h hlev2
  | 6, _, h => exact Arc8Part96_6 x hbox h hlev2
  | 7, _, h => exact Arc8Part96_7 x hbox h hlev2
  | 8, _, h => exact Arc8Part96_8 x hbox h hlev2
  | 9, _, h => exact Arc8Part96_9 x hbox h hlev2
  | 10, _, h => exact Arc8Part96_10 x hbox h hlev2
  | 11, _, h => exact Arc8Part96_11 x hbox h hlev2
  | 12, _, h => exact Arc8Part96_12 x hbox h hlev2
  | 13, _, h => exact Arc8Part96_13 x hbox h hlev2
  | 14, _, h => exact Arc8Part96_14 x hbox h hlev2
  | 15, _, h => exact Arc8Part96_15 x hbox h hlev2
  | 16, _, h => exact Arc8Part96_16 x hbox h hlev2
  | 17, _, h => exact Arc8Part96_17 x hbox h hlev2
  | 18, _, h => exact Arc8Part96_18 x hbox h hlev2
  | 19, _, h => exact Arc8Part96_19 x hbox h hlev2
  | 20, _, h => exact Arc8Part96_20 x hbox h hlev2
  | 21, _, h => exact Arc8Part96_21 x hbox h hlev2
  | 22, _, h => exact Arc8Part96_22 x hbox h hlev2
  | 23, _, h => exact Arc8Part96_23 x hbox h hlev2
  | 24, _, h => exact Arc8Part96_24 x hbox h hlev2
  | 25, _, h => exact Arc8Part96_25 x hbox h hlev2
  | 26, _, h => exact Arc8Part96_26 x hbox h hlev2
  | 27, _, h => exact Arc8Part96_27 x hbox h hlev2
  | 28, _, h => exact Arc8Part96_28 x hbox h hlev2
  | 29, _, h => exact Arc8Part96_29 x hbox h hlev2
  | 30, _, h => exact Arc8Part96_30 x hbox h hlev2
  | 31, _, h => exact Arc8Part96_31 x hbox h hlev2
  | 32, _, h => exact Arc8Part96_32 x hbox h hlev2
  | 33, _, h => exact Arc8Part96_33 x hbox h hlev2
  | 34, _, h => exact Arc8Part96_34 x hbox h hlev2
  | 35, _, h => exact Arc8Part96_35 x hbox h hlev2
  | 36, _, h => exact Arc8Part96_36 x hbox h hlev2
  | 37, _, h => exact Arc8Part96_37 x hbox h hlev2
  | 38, _, h => exact Arc8Part96_38 x hbox h hlev2
  | 39, _, h => exact Arc8Part96_39 x hbox h hlev2
  | 40, _, h => exact Arc8Part96_40 x hbox h hlev2
  | 41, _, h => exact Arc8Part96_41 x hbox h hlev2
  | 42, _, h => exact Arc8Part96_42 x hbox h hlev2
  | 43, _, h => exact Arc8Part96_43 x hbox h hlev2
  | 44, _, h => exact Arc8Part96_44 x hbox h hlev2
  | 45, _, h => exact Arc8Part96_45 x hbox h hlev2
  | 46, _, h => exact Arc8Part96_46 x hbox h hlev2
  | 47, _, h => exact Arc8Part96_47 x hbox h hlev2
  | 48, _, h => exact Arc8Part96_48 x hbox h hlev2
  | 49, _, h => exact Arc8Part96_49 x hbox h hlev2
  | 50, _, h => exact Arc8Part96_50 x hbox h hlev2
  | 51, _, h => exact Arc8Part96_51 x hbox h hlev2
  | 52, _, h => exact Arc8Part96_52 x hbox h hlev2
  | 53, _, h => exact Arc8Part96_53 x hbox h hlev2
  | 54, _, h => exact Arc8Part96_54 x hbox h hlev2
  | 55, _, h => exact Arc8Part96_55 x hbox h hlev2
  | 56, _, h => exact Arc8Part96_56 x hbox h hlev2
  | 57, _, h => exact Arc8Part96_57 x hbox h hlev2
  | 58, _, h => exact Arc8Part96_58 x hbox h hlev2
  | 59, _, h => exact Arc8Part96_59 x hbox h hlev2
  | 60, _, h => exact Arc8Part96_60 x hbox h hlev2
  | 61, _, h => exact Arc8Part96_61 x hbox h hlev2
  | 62, _, h => exact Arc8Part96_62 x hbox h hlev2
  | 63, _, h => exact Arc8Part96_63 x hbox h hlev2
  | 64, _, h => exact Arc8Part96_64 x hbox h hlev2
  | 65, _, h => exact Arc8Part96_65 x hbox h hlev2
  | 66, _, h => exact Arc8Part96_66 x hbox h hlev2
  | 67, _, h => exact Arc8Part96_67 x hbox h hlev2
  | 68, _, h => exact Arc8Part96_68 x hbox h hlev2
  | 69, _, h => exact Arc8Part96_69 x hbox h hlev2
  | 70, _, h => exact Arc8Part96_70 x hbox h hlev2
  | 71, _, h => exact Arc8Part96_71 x hbox h hlev2
  | 72, _, h => exact Arc8Part96_72 x hbox h hlev2
  | 73, _, h => exact Arc8Part96_73 x hbox h hlev2
  | 74, _, h => exact Arc8Part96_74 x hbox h hlev2
  | 75, _, h => exact Arc8Part96_75 x hbox h hlev2
  | 76, _, h => exact Arc8Part96_76 x hbox h hlev2
  | 77, _, h => exact Arc8Part96_77 x hbox h hlev2
  | 78, _, h => exact Arc8Part96_78 x hbox h hlev2
  | 79, _, h => exact Arc8Part96_79 x hbox h hlev2
  | 80, _, h => exact Arc8Part96_80 x hbox h hlev2
  | 81, _, h => exact Arc8Part96_81 x hbox h hlev2
  | 82, _, h => exact Arc8Part96_82 x hbox h hlev2
  | 83, _, h => exact Arc8Part96_83 x hbox h hlev2
  | 84, _, h => exact Arc8Part96_84 x hbox h hlev2
  | 85, _, h => exact Arc8Part96_85 x hbox h hlev2
  | 86, _, h => exact Arc8Part96_86 x hbox h hlev2
  | 87, _, h => exact Arc8Part96_87 x hbox h hlev2
  | 88, _, h => exact Arc8Part96_88 x hbox h hlev2
  | 89, _, h => exact Arc8Part96_89 x hbox h hlev2
  | 90, _, h => exact Arc8Part96_90 x hbox h hlev2
  | 91, _, h => exact Arc8Part96_91 x hbox h hlev2
  | 92, _, h => exact Arc8Part96_92 x hbox h hlev2
  | 93, _, h => exact Arc8Part96_93 x hbox h hlev2
  | 94, _, h => exact Arc8Part96_94 x hbox h hlev2
  | 95, _, h => exact Arc8Part96_95 x hbox h hlev2
  | 96, _, h => exact Arc8Part96_96 x hbox h hlev2
  | 97, _, h => exact Arc8Part96_97 x hbox h hlev2
  | 98, _, h => exact Arc8Part96_98 x hbox h hlev2
  | 99, _, h => exact Arc8Part96_99 x hbox h hlev2
  | 100, _, h => exact Arc8Part96_100 x hbox h hlev2
  | 101, _, h => exact Arc8Part96_101 x hbox h hlev2
  | 102, _, h => exact Arc8Part96_102 x hbox h hlev2
  | 103, _, h => exact Arc8Part96_103 x hbox h hlev2
  | 104, _, h => exact Arc8Part96_104 x hbox h hlev2
  | 105, _, h => exact Arc8Part96_105 x hbox h hlev2
  | 106, _, h => exact Arc8Part96_106 x hbox h hlev2
  | 107, _, h => exact Arc8Part96_107 x hbox h hlev2
  | 108, _, h => exact Arc8Part96_108 x hbox h hlev2
  | 109, _, h => exact Arc8Part96_109 x hbox h hlev2
  | 110, _, h => exact Arc8Part96_110 x hbox h hlev2
  | 111, _, h => exact Arc8Part96_111 x hbox h hlev2
  | 112, _, h => exact Arc8Part96_112 x hbox h hlev2
  | 113, _, h => exact Arc8Part96_113 x hbox h hlev2
  | 114, _, h => exact Arc8Part96_114 x hbox h hlev2
  | 115, _, h => exact Arc8Part96_115 x hbox h hlev2
  | _ + 116, h, _ => exact absurd h (by omega)

end FreezeTag.Arc
