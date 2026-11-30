import FreezeTag.Arc8Sub107_0
import FreezeTag.Arc8Sub107_1
import FreezeTag.Arc8Sub107_2
import FreezeTag.Arc8Sub107_3
import FreezeTag.Arc8Sub107_4
import FreezeTag.Arc8Sub107_5
import FreezeTag.Arc8Sub107_6
import FreezeTag.Arc8Sub107_7
import FreezeTag.Arc8Sub107_8
import FreezeTag.Arc8Sub107_9
import FreezeTag.Arc8Sub107_10
import FreezeTag.Arc8Sub107_11
import FreezeTag.Arc8Sub107_12
import FreezeTag.Arc8Sub107_13
import FreezeTag.Arc8Sub107_14

namespace FreezeTag.Arc

open FreezeTag.Lin

theorem Arc8Part107 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False := by
  obtain ⟨o, ho, hox⟩ := hlev 1 le_rfl (by norm_num)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
  have hlen : (badSides Arc8P 1).length = 116 := by decide +kernel
  have hlev2 : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x := fun l h1 h2 => hlev l (by omega) h2
  have hk' : k < 116 := hlen ▸ hk
  have hx2 : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, k]) x :=
    allHold_child (badSides Arc8P) (base Arc8P) [107] hk hx hox
  clear hox ho hk
  match k, hk', hx2 with
  | 0, _, h => exact Arc8Part107_0 x hbox h hlev2
  | 1, _, h => exact Arc8Part107_1 x hbox h hlev2
  | 2, _, h => exact Arc8Part107_2 x hbox h hlev2
  | 3, _, h => exact Arc8Part107_3 x hbox h hlev2
  | 4, _, h => exact Arc8Part107_4 x hbox h hlev2
  | 5, _, h => exact Arc8Part107_5 x hbox h hlev2
  | 6, _, h => exact Arc8Part107_6 x hbox h hlev2
  | 7, _, h => exact Arc8Part107_7 x hbox h hlev2
  | 8, _, h => exact Arc8Part107_8 x hbox h hlev2
  | 9, _, h => exact Arc8Part107_9 x hbox h hlev2
  | 10, _, h => exact Arc8Part107_10 x hbox h hlev2
  | 11, _, h => exact Arc8Part107_11 x hbox h hlev2
  | 12, _, h => exact Arc8Part107_12 x hbox h hlev2
  | 13, _, h => exact Arc8Part107_13 x hbox h hlev2
  | 14, _, h => exact Arc8Part107_14 x hbox h hlev2
  | 15, _, h => exact Arc8Part107_15 x hbox h hlev2
  | 16, _, h => exact Arc8Part107_16 x hbox h hlev2
  | 17, _, h => exact Arc8Part107_17 x hbox h hlev2
  | 18, _, h => exact Arc8Part107_18 x hbox h hlev2
  | 19, _, h => exact Arc8Part107_19 x hbox h hlev2
  | 20, _, h => exact Arc8Part107_20 x hbox h hlev2
  | 21, _, h => exact Arc8Part107_21 x hbox h hlev2
  | 22, _, h => exact Arc8Part107_22 x hbox h hlev2
  | 23, _, h => exact Arc8Part107_23 x hbox h hlev2
  | 24, _, h => exact Arc8Part107_24 x hbox h hlev2
  | 25, _, h => exact Arc8Part107_25 x hbox h hlev2
  | 26, _, h => exact Arc8Part107_26 x hbox h hlev2
  | 27, _, h => exact Arc8Part107_27 x hbox h hlev2
  | 28, _, h => exact Arc8Part107_28 x hbox h hlev2
  | 29, _, h => exact Arc8Part107_29 x hbox h hlev2
  | 30, _, h => exact Arc8Part107_30 x hbox h hlev2
  | 31, _, h => exact Arc8Part107_31 x hbox h hlev2
  | 32, _, h => exact Arc8Part107_32 x hbox h hlev2
  | 33, _, h => exact Arc8Part107_33 x hbox h hlev2
  | 34, _, h => exact Arc8Part107_34 x hbox h hlev2
  | 35, _, h => exact Arc8Part107_35 x hbox h hlev2
  | 36, _, h => exact Arc8Part107_36 x hbox h hlev2
  | 37, _, h => exact Arc8Part107_37 x hbox h hlev2
  | 38, _, h => exact Arc8Part107_38 x hbox h hlev2
  | 39, _, h => exact Arc8Part107_39 x hbox h hlev2
  | 40, _, h => exact Arc8Part107_40 x hbox h hlev2
  | 41, _, h => exact Arc8Part107_41 x hbox h hlev2
  | 42, _, h => exact Arc8Part107_42 x hbox h hlev2
  | 43, _, h => exact Arc8Part107_43 x hbox h hlev2
  | 44, _, h => exact Arc8Part107_44 x hbox h hlev2
  | 45, _, h => exact Arc8Part107_45 x hbox h hlev2
  | 46, _, h => exact Arc8Part107_46 x hbox h hlev2
  | 47, _, h => exact Arc8Part107_47 x hbox h hlev2
  | 48, _, h => exact Arc8Part107_48 x hbox h hlev2
  | 49, _, h => exact Arc8Part107_49 x hbox h hlev2
  | 50, _, h => exact Arc8Part107_50 x hbox h hlev2
  | 51, _, h => exact Arc8Part107_51 x hbox h hlev2
  | 52, _, h => exact Arc8Part107_52 x hbox h hlev2
  | 53, _, h => exact Arc8Part107_53 x hbox h hlev2
  | 54, _, h => exact Arc8Part107_54 x hbox h hlev2
  | 55, _, h => exact Arc8Part107_55 x hbox h hlev2
  | 56, _, h => exact Arc8Part107_56 x hbox h hlev2
  | 57, _, h => exact Arc8Part107_57 x hbox h hlev2
  | 58, _, h => exact Arc8Part107_58 x hbox h hlev2
  | 59, _, h => exact Arc8Part107_59 x hbox h hlev2
  | 60, _, h => exact Arc8Part107_60 x hbox h hlev2
  | 61, _, h => exact Arc8Part107_61 x hbox h hlev2
  | 62, _, h => exact Arc8Part107_62 x hbox h hlev2
  | 63, _, h => exact Arc8Part107_63 x hbox h hlev2
  | 64, _, h => exact Arc8Part107_64 x hbox h hlev2
  | 65, _, h => exact Arc8Part107_65 x hbox h hlev2
  | 66, _, h => exact Arc8Part107_66 x hbox h hlev2
  | 67, _, h => exact Arc8Part107_67 x hbox h hlev2
  | 68, _, h => exact Arc8Part107_68 x hbox h hlev2
  | 69, _, h => exact Arc8Part107_69 x hbox h hlev2
  | 70, _, h => exact Arc8Part107_70 x hbox h hlev2
  | 71, _, h => exact Arc8Part107_71 x hbox h hlev2
  | 72, _, h => exact Arc8Part107_72 x hbox h hlev2
  | 73, _, h => exact Arc8Part107_73 x hbox h hlev2
  | 74, _, h => exact Arc8Part107_74 x hbox h hlev2
  | 75, _, h => exact Arc8Part107_75 x hbox h hlev2
  | 76, _, h => exact Arc8Part107_76 x hbox h hlev2
  | 77, _, h => exact Arc8Part107_77 x hbox h hlev2
  | 78, _, h => exact Arc8Part107_78 x hbox h hlev2
  | 79, _, h => exact Arc8Part107_79 x hbox h hlev2
  | 80, _, h => exact Arc8Part107_80 x hbox h hlev2
  | 81, _, h => exact Arc8Part107_81 x hbox h hlev2
  | 82, _, h => exact Arc8Part107_82 x hbox h hlev2
  | 83, _, h => exact Arc8Part107_83 x hbox h hlev2
  | 84, _, h => exact Arc8Part107_84 x hbox h hlev2
  | 85, _, h => exact Arc8Part107_85 x hbox h hlev2
  | 86, _, h => exact Arc8Part107_86 x hbox h hlev2
  | 87, _, h => exact Arc8Part107_87 x hbox h hlev2
  | 88, _, h => exact Arc8Part107_88 x hbox h hlev2
  | 89, _, h => exact Arc8Part107_89 x hbox h hlev2
  | 90, _, h => exact Arc8Part107_90 x hbox h hlev2
  | 91, _, h => exact Arc8Part107_91 x hbox h hlev2
  | 92, _, h => exact Arc8Part107_92 x hbox h hlev2
  | 93, _, h => exact Arc8Part107_93 x hbox h hlev2
  | 94, _, h => exact Arc8Part107_94 x hbox h hlev2
  | 95, _, h => exact Arc8Part107_95 x hbox h hlev2
  | 96, _, h => exact Arc8Part107_96 x hbox h hlev2
  | 97, _, h => exact Arc8Part107_97 x hbox h hlev2
  | 98, _, h => exact Arc8Part107_98 x hbox h hlev2
  | 99, _, h => exact Arc8Part107_99 x hbox h hlev2
  | 100, _, h => exact Arc8Part107_100 x hbox h hlev2
  | 101, _, h => exact Arc8Part107_101 x hbox h hlev2
  | 102, _, h => exact Arc8Part107_102 x hbox h hlev2
  | 103, _, h => exact Arc8Part107_103 x hbox h hlev2
  | 104, _, h => exact Arc8Part107_104 x hbox h hlev2
  | 105, _, h => exact Arc8Part107_105 x hbox h hlev2
  | 106, _, h => exact Arc8Part107_106 x hbox h hlev2
  | 107, _, h => exact Arc8Part107_107 x hbox h hlev2
  | 108, _, h => exact Arc8Part107_108 x hbox h hlev2
  | 109, _, h => exact Arc8Part107_109 x hbox h hlev2
  | 110, _, h => exact Arc8Part107_110 x hbox h hlev2
  | 111, _, h => exact Arc8Part107_111 x hbox h hlev2
  | 112, _, h => exact Arc8Part107_112 x hbox h hlev2
  | 113, _, h => exact Arc8Part107_113 x hbox h hlev2
  | 114, _, h => exact Arc8Part107_114 x hbox h hlev2
  | 115, _, h => exact Arc8Part107_115 x hbox h hlev2
  | _ + 116, h, _ => exact absurd h (by omega)

end FreezeTag.Arc
