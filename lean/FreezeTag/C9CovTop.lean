import FreezeTag.C9Cov0
import FreezeTag.C9Cov1
import FreezeTag.C9Cov2
import FreezeTag.C9Cov3
import FreezeTag.C9Cov4
import FreezeTag.C9Cov5
import FreezeTag.C9Cov6
import FreezeTag.C9Cov7
import FreezeTag.C9Cov8
import FreezeTag.C9Cov9
import FreezeTag.C9Cov10
import FreezeTag.C9Cov11
import FreezeTag.C9Cov12
import FreezeTag.C9Cov13
import FreezeTag.C9Cov14
import FreezeTag.C9Cov15
import FreezeTag.C9Cov16
import FreezeTag.C9Cov17
import FreezeTag.C9Cov18
import FreezeTag.C9Cov19
import FreezeTag.C9Cov20
import FreezeTag.C9Cov21
import FreezeTag.C9Cov22
import FreezeTag.C9Cov23
import FreezeTag.C9Cov24
import FreezeTag.C9Cov25
import FreezeTag.C9Cov26
import FreezeTag.C9Cov27
import FreezeTag.C9Cov28
import FreezeTag.C9Cov29
import FreezeTag.C9Cov30
import FreezeTag.C9Cov31
import FreezeTag.C9Cov32
import FreezeTag.C9Cov33
import FreezeTag.C9Cov34
import FreezeTag.C9Cov35
import FreezeTag.C9Cov36
import FreezeTag.C9Cov37
import FreezeTag.C9Cov38
import FreezeTag.C9Cov39
import FreezeTag.C9Cov40
import FreezeTag.C9Cov41
import FreezeTag.C9Cov42
import FreezeTag.C9Cov43
import FreezeTag.C9Cov44
import FreezeTag.C9Cov45
import FreezeTag.C9Cov46
import FreezeTag.C9Cov47
import FreezeTag.C9Cov48
import Mathlib.Tactic.IntervalCases
import FreezeTag.LinSparseCover2

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

/-- A prefix filter of the entries is contained in a shorter prefix filter. -/
theorem pre_sub (p : List (Nat × Nat)) (hj : Nat × Nat) :
    ∀ q, (E9Pre (p ++ [hj])).contains q = true → (E9Pre p).contains q = true := by
  intro q hq
  simp only [E9Pre, List.contains_iff_mem, List.mem_filter, beq_iff_eq] at hq ⊢
  refine ⟨hq.1, ?_⟩
  have h2 := hq.2
  have e1 : (p ++ [hj]).length = p.length + 1 := by simp
  rw [e1] at h2
  have e2 : q.take p.length = (q.take (p.length + 1)).take p.length := by
    rw [List.take_take]; congr 1; omega
  rw [e2, h2, List.take_left' (by simp)]

theorem cov_80x4_81x1_82x1_84x1_83x1_48x3_49x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4)]) hint9 113 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4)] = 50 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4)] (hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3), (49, 4)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 112 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x4_50x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x4_50x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x4_50x2

theorem cov_80x4_81x1_82x1_84x1_83x1_48x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3)] = 49 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3)] (hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1), (48, 3)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 113 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3_49x5

theorem cov_80x4_81x1_82x1_84x1_83x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1)]) hint9 115 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1)] = 48 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1)] (hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 114 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1_48x8

theorem cov_80x4_81x1_82x1_84x1_83x2_48x3_49x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 4)]) hint9 113 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 4)] = 50 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 4)] (hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3), (49, 4)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 112 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x4_50x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x4_50x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x4_50x2

theorem cov_80x4_81x1_82x1_84x1_83x2_48x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3)]) hint9 114 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3)] = 49 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3)] (hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2), (48, 3)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 113 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3_49x5

theorem cov_80x4_81x1_82x1_84x1_83x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2)]) hint9 115 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2)] = 48 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2)] (hint9 [(80, 4), (81, 1), (82, 1), (84, 1), (83, 2)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 114 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2_48x8

theorem cov_80x4_81x1_82x1_84x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1), (84, 1)]) hint9 116 [(80, 4), (81, 1), (82, 1), (84, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1), (84, 1)] = 83 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1), (84, 1)] (hint9 [(80, 4), (81, 1), (82, 1), (84, 1)])).map List.length = some 4 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 115 _ 4 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1_83x3

theorem cov_80x4_81x1_82x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1), (82, 1)]) hint9 117 [(80, 4), (81, 1), (82, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 1), (82, 1)] = 84 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1), (82, 1)] (hint9 [(80, 4), (81, 1), (82, 1)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 116 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1_84x2

theorem cov_80x4_81x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 1)]) hint9 118 [(80, 4), (81, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 1)] = 82 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 1)] (hint9 [(80, 4), (81, 1)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 117 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1_82x2

theorem cov_80x4_81x2_82x0_83x1_48x3_49x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4)] = 50 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3), (49, 4)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 113 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x4_50x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x4_50x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x4_50x2

theorem cov_80x4_81x2_82x0_83x1_48x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3)] = 49 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 3)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 114 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3_49x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 4)]) hint9 110 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 4)] = 98 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3), (97, 4)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 109 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x4_98x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x4_98x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x4_98x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3)] = 97 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 3)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 110 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3_97x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1), (112, 4)]) hint9 99 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1), (112, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1), (112, 4)] = 113 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1), (112, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1), (112, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 98 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4_113x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4_113x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4_113x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4_113x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4_113x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4_113x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1)]) hint9 100 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1)] = 112 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0), (35, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 99 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1_112x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0)]) hint9 101 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0)] = 35 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5), (34, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 100 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0_35x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5)]) hint9 102 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5)] = 34 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4), (33, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 101 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5_34x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4)]) hint9 103 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4)] = 33 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1), (32, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 102 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4_33x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1)]) hint9 104 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = 32 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0), (19, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 103 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1_32x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0)]) hint9 105 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0)] = 19 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5), (18, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 104 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0_19x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5)]) hint9 106 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5)] = 18 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4), (17, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 105 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5_18x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4)]) hint9 107 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4)] = 17 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1), (16, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 106 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4_17x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1)]) hint9 108 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1)] = 16 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0), (99, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 107 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1_16x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0)]) hint9 109 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0)] = 99 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5), (98, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 108 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0_99x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5)]) hint9 110 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5)] = 98 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4), (97, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 109 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5_98x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4)] = 97 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1), (96, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 110 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4_97x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1)]) hint9 112 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1)] = 96 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0), (51, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 111 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1_96x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0)]) hint9 113 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0)] = 51 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2), (50, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 112 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0_51x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2)] = 50 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 113 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2_50x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0), (115, 1)]) hint9 100 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0), (115, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0), (115, 1)] = 0 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0), (115, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0), (115, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 99 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1_0x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0)]) hint9 101 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0)] = 115 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2), (114, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 100 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0_115x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2)]) hint9 102 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2)] = 114 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 101 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2_114x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0), (115, 1)]) hint9 100 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0), (115, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0), (115, 1)] = 0 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0), (115, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0), (115, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 99 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1_0x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0)]) hint9 101 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0)] = 115 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5), (114, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 100 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0_115x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5)]) hint9 102 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5)] = 114 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4), (113, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 101 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5_114x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4)]) hint9 103 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4)] = 113 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1), (112, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 102 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4_113x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1)]) hint9 104 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = 112 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0), (19, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 103 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1_112x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0)]) hint9 105 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0)] = 19 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5), (18, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 104 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0_19x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5)]) hint9 106 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5)] = 18 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4), (17, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 105 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5_18x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4)]) hint9 107 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4)] = 17 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1), (16, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 106 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4_17x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1)]) hint9 108 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1)] = 16 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0), (35, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 107 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1_16x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0)]) hint9 109 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0)] = 35 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5), (34, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 108 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0_35x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5)]) hint9 110 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5)] = 34 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4), (33, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 109 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5_34x1

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4)]) hint9 111 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4)] = 33 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1), (32, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 110 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4_33x5

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1)]) hint9 112 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1)] = 32 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0), (51, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 111 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1_32x8

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0)]) hint9 113 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0)] = 51 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5), (50, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 112 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0_51x2

theorem cov_80x4_81x2_82x0_83x1_48x4_49x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5)]) hint9 114 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5)] = 50 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4), (49, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 113 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5_50x1

theorem cov_80x4_81x2_82x0_83x1_48x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4)]) hint9 115 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4)] = 49 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1), (48, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 114 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4_49x5

theorem cov_80x4_81x2_82x0_83x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0), (83, 1)]) hint9 116 [(80, 4), (81, 2), (82, 0), (83, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0), (83, 1)] = 48 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0), (83, 1)] (hint9 [(80, 4), (81, 2), (82, 0), (83, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 115 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1_48x8

theorem cov_80x4_81x2_82x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2), (82, 0)]) hint9 117 [(80, 4), (81, 2), (82, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 2), (82, 0)] = 83 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2), (82, 0)] (hint9 [(80, 4), (81, 2), (82, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 116 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0_83x2

theorem cov_80x4_81x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 2)]) hint9 118 [(80, 4), (81, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 2)] = 82 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 2)] (hint9 [(80, 4), (81, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 117 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2_82x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1), (32, 4)]) hint9 99 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1), (32, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1), (32, 4)] = 33 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1), (32, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1), (32, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 98 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4_33x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4_33x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4_33x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4_33x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4_33x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4_33x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1)]) hint9 100 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1)] = 32 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0), (99, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 99 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1_32x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0)]) hint9 101 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0)] = 99 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5), (98, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 100 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0_99x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5)]) hint9 102 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5)] = 98 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4), (97, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 101 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5_98x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4)]) hint9 103 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4)] = 97 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (96, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 102 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4_97x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)]) hint9 104 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = 96 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 103 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_96x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)]) hint9 105 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)] = 19 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 104 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)]) hint9 106 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)] = 18 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 105 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5_18x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)]) hint9 107 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)] = 17 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 106 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4_17x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1)]) hint9 108 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1)] = 16 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0), (3, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 107 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1_16x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0)]) hint9 109 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0)] = 3 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2), (2, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 108 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0_3x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2)]) hint9 110 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2)] = 2 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4), (1, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 109 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2_2x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4)] = 1 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1), (0, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 110 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4_1x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1)]) hint9 112 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1)] = 0 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0), (115, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 111 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1_0x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0)]) hint9 113 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0)] = 115 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2), (114, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 112 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0_115x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2)] = 114 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 113 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2_114x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4), (97, 5)]) hint9 94 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4), (97, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4), (97, 5)] = 98 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4), (97, 5)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4), (97, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 93 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x5_98x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x5_98x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4)]) hint9 95 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4)] = 97 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1), (96, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 94 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4_97x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1)]) hint9 96 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1)] = 96 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0), (131, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 95 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1_96x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0)]) hint9 97 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0)] = 131 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2), (130, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 96 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0_131x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2)]) hint9 98 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2)] = 130 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4), (129, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 97 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2_130x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4)]) hint9 99 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4)] = 129 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1), (128, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 98 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4_129x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)]) hint9 100 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)] = 128 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0), (19, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 99 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1_128x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)]) hint9 101 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)] = 19 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5), (18, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 100 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0_19x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)]) hint9 102 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)] = 18 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4), (17, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 101 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5_18x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)]) hint9 103 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)] = 17 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1), (16, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 102 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4_17x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1)]) hint9 104 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1)] = 16 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0), (3, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 103 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1_16x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0)]) hint9 105 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0)] = 3 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2), (2, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 104 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0_3x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2)]) hint9 106 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2)] = 2 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4), (1, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 105 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2_2x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4)]) hint9 107 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4)] = 1 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1), (0, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 106 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4_1x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1)]) hint9 108 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1)] = 0 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0), (67, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 107 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1_0x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0)]) hint9 109 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0)] = 67 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2), (66, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 108 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0_67x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2)]) hint9 110 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2)] = 66 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4), (65, 2)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 109 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2_66x1

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4)] = 65 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 110 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4_65x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x2 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5), (65, 2)]) hint9 110 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5), (65, 2)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5), (65, 2)] = 66 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5), (65, 2)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5), (65, 2)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 109 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x2_66x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x2_66x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x2_66x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5)]) hint9 111 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5)] = 65 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1), (64, 5)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 110 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5_65x5

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1)]) hint9 112 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1)] = 64 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0), (115, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 111 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1_64x8

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0)]) hint9 113 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0)] = 115 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5), (114, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 112 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0_115x2

theorem cov_80x4_81x5_82x0_83x1_112x4_113x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5)]) hint9 114 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5)] = 114 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4), (113, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 113 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5_114x1

theorem cov_80x4_81x5_82x0_83x1_112x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4)] = 113 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 114 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4_113x5

theorem cov_80x4_81x5_82x0_83x1_112x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5)]) hint9 115 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5)] = 113 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1), (112, 5)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 114 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x5_113x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x5_113x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x5_113x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x5_113x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x5_113x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x5_113x5

theorem cov_80x4_81x5_82x0_83x1 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0), (83, 1)]) hint9 116 [(80, 4), (81, 5), (82, 0), (83, 1)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0), (83, 1)] = 112 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0), (83, 1)] (hint9 [(80, 4), (81, 5), (82, 0), (83, 1)])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 115 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1_112x8

theorem cov_80x4_81x5_82x0 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5), (82, 0)]) hint9 117 [(80, 4), (81, 5), (82, 0)] = true := by
  have hh : hint9 [(80, 4), (81, 5), (82, 0)] = 83 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5), (82, 0)] (hint9 [(80, 4), (81, 5), (82, 0)])).map List.length = some 3 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 116 _ 3 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0_83x2

theorem cov_80x4_81x5 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4), (81, 5)]) hint9 118 [(80, 4), (81, 5)] = true := by
  have hh : hint9 [(80, 4), (81, 5)] = 82 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4), (81, 5)] (hint9 [(80, 4), (81, 5)])).map List.length = some 2 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 117 _ 2 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5_82x1

theorem cov_80x4 : coversHS (chordOptsT2 P9 tabs9) (E9Pre [(80, 4)]) hint9 119 [(80, 4)] = true := by
  have hh : hint9 [(80, 4)] = 81 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [(80, 4)] (hint9 [(80, 4)])).map List.length = some 6 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 118 _ 6 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4_81x5

theorem cov_root : coversHS (chordOptsT2 P9 tabs9) (E9Pre []) hint9 120 [] = true := by
  have hh : hint9 [] = 80 := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 [] (hint9 [])).map List.length = some 9 := by
    decide +kernel
  refine coversHS_of_len _ _ _ 119 _ 9 hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x0
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x1
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x2
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x3
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x4
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x5
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x6
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x7
  · exact coversHS_mono _ _ (pre_sub _ _) _ _ cov_80x8

end FreezeTag.Chord.T9
