import FreezeTag.PropGReduce
import FreezeTag.PropGSG0Top
import FreezeTag.PropGSG9Top
import FreezeTag.PropGSB1Top
import FreezeTag.PropGSB2Top
import FreezeTag.PropGSB3Top
import FreezeTag.PropGSB4Top
import FreezeTag.PropGSB5Top
import FreezeTag.PropGSB6Top
import FreezeTag.PropGSB7Top
import FreezeTag.PropGSB8Top
import FreezeTag.PropGSB9Top
import FreezeTag.PropGSB10Top
import FreezeTag.PropGSB11Top
import FreezeTag.PropGSB12Top

/-!
# The 14 checked statements

For each statement (Proposition G with margins 0 and 9/100, the 12 rows of Lemma B), the kernel-checked search
tree (`PropGS<tag>Top.lean` and its chunks) gives, through `std_bound`, the bound `octB < (c1 (A + B) + c0) / cN`
on `Pi` with `A + B` in the row's range of `L`.
-/

namespace FreezeTag.PropG

theorem boundG0 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((28284271 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((28284271 : ℤ) : ℝ) + ((11715729 : ℤ) : ℝ)) / ((10000000 : ℕ) : ℝ)) :
    octB A B al be < (((2 : ℤ) : ℝ) * (A + B) + ((-2 : ℤ) : ℝ)) / ((1 : ℤ) : ℝ) := by
  have hst : stG0 = stdStmt 28284271 11715729 10000000 := by decide
  have h1 := skelG0_ok
  have h2 := EG0_ok
  rw [hst] at h1 h2
  exact std_bound 28284271 11715729 10000000 (by norm_num) (by norm_num) (by norm_num) 2 (-2) 1 (by norm_num)
    pcsG0 pcsG0_eq pcsG0_shape skelG0 EG0 h1 h2 A B al be h hlo hhi

theorem boundG9 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((28284271 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((28284271 : ℤ) : ℝ) + ((11715729 : ℤ) : ℝ)) / ((10000000 : ℕ) : ℝ)) :
    octB A B al be < (((200 : ℤ) : ℝ) * (A + B) + ((-209 : ℤ) : ℝ)) / ((100 : ℤ) : ℝ) := by
  have hst : stG9 = stdStmt 28284271 11715729 10000000 := by decide
  have h1 := skelG9_ok
  have h2 := EG9_ok
  rw [hst] at h1 h2
  exact std_bound 28284271 11715729 10000000 (by norm_num) (by norm_num) (by norm_num) 200 (-209) 100 (by norm_num)
    pcsG9 pcsG9_eq pcsG9_shape skelG9 EG9 h1 h2 A B al be h hlo hhi

theorem boundB1 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((7071 : ℤ) : ℝ) / ((2500 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((7071 : ℤ) : ℝ) + ((29 : ℤ) : ℝ)) / ((2500 : ℕ) : ℝ)) :
    octB A B al be < (((1000 : ℤ) : ℝ) * (A + B) + ((747 : ℤ) : ℝ)) / ((1000 : ℤ) : ℝ) := by
  have hst : stB1 = stdStmt 7071 29 2500 := by decide
  have h1 := skelB1_ok
  have h2 := EB1_ok
  rw [hst] at h1 h2
  exact std_bound 7071 29 2500 (by norm_num) (by norm_num) (by norm_num) 1000 (747) 1000 (by norm_num)
    pcsB1 pcsB1_eq pcsB1_shape skelB1 EB1 h1 h2 A B al be h hlo hhi

theorem boundB2 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((142 : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((142 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((50 : ℕ) : ℝ)) :
    octB A B al be < (((1000 : ℤ) : ℝ) * (A + B) + ((733 : ℤ) : ℝ)) / ((1000 : ℤ) : ℝ) := by
  have hst : stB2 = stdStmt 142 1 50 := by decide
  have h1 := skelB2_ok
  have h2 := EB2_ok
  rw [hst] at h1 h2
  exact std_bound 142 1 50 (by norm_num) (by norm_num) (by norm_num) 1000 (733) 1000 (by norm_num)
    pcsB2 pcsB2_eq pcsB2_shape skelB2 EB2 h1 h2 A B al be h hlo hhi

theorem boundB3 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((143 : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((143 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((50 : ℕ) : ℝ)) :
    octB A B al be < (((250 : ℤ) : ℝ) * (A + B) + ((177 : ℤ) : ℝ)) / ((250 : ℤ) : ℝ) := by
  have hst : stB3 = stdStmt 143 1 50 := by decide
  have h1 := skelB3_ok
  have h2 := EB3_ok
  rw [hst] at h1 h2
  exact std_bound 143 1 50 (by norm_num) (by norm_num) (by norm_num) 250 (177) 250 (by norm_num)
    pcsB3 pcsB3_eq pcsB3_shape skelB3 EB3 h1 h2 A B al be h hlo hhi

theorem boundB4 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((144 : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((144 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((50 : ℕ) : ℝ)) :
    octB A B al be < (((1000 : ℤ) : ℝ) * (A + B) + ((683 : ℤ) : ℝ)) / ((1000 : ℤ) : ℝ) := by
  have hst : stB4 = stdStmt 144 1 50 := by decide
  have h1 := skelB4_ok
  have h2 := EB4_ok
  rw [hst] at h1 h2
  exact std_bound 144 1 50 (by norm_num) (by norm_num) (by norm_num) 1000 (683) 1000 (by norm_num)
    pcsB4 pcsB4_eq pcsB4_shape skelB4 EB4 h1 h2 A B al be h hlo hhi

theorem boundB5 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((58 : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((58 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((20 : ℕ) : ℝ)) :
    octB A B al be < (((500 : ℤ) : ℝ) * (A + B) + ((329 : ℤ) : ℝ)) / ((500 : ℤ) : ℝ) := by
  have hst : stB5 = stdStmt 58 1 20 := by decide
  have h1 := skelB5_ok
  have h2 := EB5_ok
  rw [hst] at h1 h2
  exact std_bound 58 1 20 (by norm_num) (by norm_num) (by norm_num) 500 (329) 500 (by norm_num)
    pcsB5 pcsB5_eq pcsB5_shape skelB5 EB5 h1 h2 A B al be h hlo hhi

theorem boundB6 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((59 : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((59 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((20 : ℕ) : ℝ)) :
    octB A B al be < (((1000 : ℤ) : ℝ) * (A + B) + ((601 : ℤ) : ℝ)) / ((1000 : ℤ) : ℝ) := by
  have hst : stB6 = stdStmt 59 1 20 := by decide
  have h1 := skelB6_ok
  have h2 := EB6_ok
  rw [hst] at h1 h2
  exact std_bound 59 1 20 (by norm_num) (by norm_num) (by norm_num) 1000 (601) 1000 (by norm_num)
    pcsB6 pcsB6_eq pcsB6_shape skelB6 EB6 h1 h2 A B al be h hlo hhi

theorem boundB7 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((30 : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((30 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((10 : ℕ) : ℝ)) :
    octB A B al be < (((20 : ℤ) : ℝ) * (A + B) + ((11 : ℤ) : ℝ)) / ((20 : ℤ) : ℝ) := by
  have hst : stB7 = stdStmt 30 1 10 := by decide
  have h1 := skelB7_ok
  have h2 := EB7_ok
  rw [hst] at h1 h2
  exact std_bound 30 1 10 (by norm_num) (by norm_num) (by norm_num) 20 (11) 20 (by norm_num)
    pcsB7 pcsB7_eq pcsB7_shape skelB7 EB7 h1 h2 A B al be h hlo hhi

theorem boundB8 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((31 : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((31 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((10 : ℕ) : ℝ)) :
    octB A B al be < (((25 : ℤ) : ℝ) * (A + B) + ((11 : ℤ) : ℝ)) / ((25 : ℤ) : ℝ) := by
  have hst : stB8 = stdStmt 31 1 10 := by decide
  have h1 := skelB8_ok
  have h2 := EB8_ok
  rw [hst] at h1 h2
  exact std_bound 31 1 10 (by norm_num) (by norm_num) (by norm_num) 25 (11) 25 (by norm_num)
    pcsB8 pcsB8_eq pcsB8_shape skelB8 EB8 h1 h2 A B al be h hlo hhi

theorem boundB9 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((16 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((16 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((5 : ℕ) : ℝ)) :
    octB A B al be < (((20 : ℤ) : ℝ) * (A + B) + ((7 : ℤ) : ℝ)) / ((20 : ℤ) : ℝ) := by
  have hst : stB9 = stdStmt 16 1 5 := by decide
  have h1 := skelB9_ok
  have h2 := EB9_ok
  rw [hst] at h1 h2
  exact std_bound 16 1 5 (by norm_num) (by norm_num) (by norm_num) 20 (7) 20 (by norm_num)
    pcsB9 pcsB9_eq pcsB9_shape skelB9 EB9 h1 h2 A B al be h hlo hhi

theorem boundB10 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((17 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((17 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((5 : ℕ) : ℝ)) :
    octB A B al be < (((5 : ℤ) : ℝ) * (A + B) + ((1 : ℤ) : ℝ)) / ((5 : ℤ) : ℝ) := by
  have hst : stB10 = stdStmt 17 1 5 := by decide
  have h1 := skelB10_ok
  have h2 := EB10_ok
  rw [hst] at h1 h2
  exact std_bound 17 1 5 (by norm_num) (by norm_num) (by norm_num) 5 (1) 5 (by norm_num)
    pcsB10 pcsB10_eq pcsB10_shape skelB10 EB10 h1 h2 A B al be h hlo hhi

theorem boundB11 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((18 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((18 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((5 : ℕ) : ℝ)) :
    octB A B al be < (((200 : ℤ) : ℝ) * (A + B) + ((19 : ℤ) : ℝ)) / ((200 : ℤ) : ℝ) := by
  have hst : stB11 = stdStmt 18 1 5 := by decide
  have h1 := skelB11_ok
  have h2 := EB11_ok
  rw [hst] at h1 h2
  exact std_bound 18 1 5 (by norm_num) (by norm_num) (by norm_num) 200 (19) 200 (by norm_num)
    pcsB11 pcsB11_eq pcsB11_shape skelB11 EB11 h1 h2 A B al be h hlo hhi

theorem boundB12 (A B al be : ℝ) (h : inPi A B al be) (hlo : ((19 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ≤ A + B)
    (hhi : A + B ≤ (((19 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / ((5 : ℕ) : ℝ)) :
    octB A B al be < (((200 : ℤ) : ℝ) * (A + B) + ((7 : ℤ) : ℝ)) / ((200 : ℤ) : ℝ) := by
  have hst : stB12 = stdStmt 19 1 5 := by decide
  have h1 := skelB12_ok
  have h2 := EB12_ok
  rw [hst] at h1 h2
  exact std_bound 19 1 5 (by norm_num) (by norm_num) (by norm_num) 200 (7) 200 (by norm_num)
    pcsB12 pcsB12_eq pcsB12_shape skelB12 EB12 h1 h2 A B al be h hlo hhi

end FreezeTag.PropG
