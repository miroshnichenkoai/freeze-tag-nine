import FreezeTag.Defs

/-!
# Fact 1: total variation of finite real sequences

`two_mul_abs_sub_le_sum` (W): along a closed walk `y 0, ..., y N = y 0` of reals the total
variation is at least twice the distance between any two of its values.

`sum_abs_sub_le_of_noPattern` (U'): a finite sequence `y 0, ..., y n` with no values
`> s, < s, > s, < s`, nor `< s, > s, < s, > s`, at four increasing indices has total variation at
most `2 (B - A)` when all its values lie in `[A, B]`.
-/

open Finset

namespace FreezeTag

namespace Fact1Seq

/-- Telescoping along a run on which the sequence does not decrease. -/
theorem sum_abs_Ico_of_le (y : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k ∈ Ico a b, y k ≤ y (k + 1)) :
    ∑ k ∈ Ico a b, |y (k + 1) - y k| = y b - y a := by
  rw [← Finset.sum_Ico_sub y hab]
  exact Finset.sum_congr rfl fun k hk => abs_of_nonneg (sub_nonneg.mpr (h k hk))

/-- Telescoping along a run on which the sequence does not increase. -/
theorem sum_abs_Ico_of_ge (y : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k ∈ Ico a b, y (k + 1) ≤ y k) :
    ∑ k ∈ Ico a b, |y (k + 1) - y k| = y a - y b := by
  have h1 : ∑ k ∈ Ico a b, |y (k + 1) - y k| = -∑ k ∈ Ico a b, (y (k + 1) - y k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk => abs_of_nonpos (sub_nonpos.mpr (h k hk))
  rw [h1, Finset.sum_Ico_sub y hab, neg_sub]

/-- The triangle inequality along a run. -/
theorem abs_sub_le_sum_Ico (y : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    |y b - y a| ≤ ∑ k ∈ Ico a b, |y (k + 1) - y k| := by
  have h := dist_le_Ico_sum_dist y hab
  simp only [Real.dist_eq] at h
  rw [abs_sub_comm]
  exact h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => abs_sub_comm _ _))

/-- (W): the total variation of a closed walk of reals is at least twice the distance between two
of its values. -/
theorem two_mul_abs_sub_le_sum (y : ℕ → ℝ) {N a b : ℕ} (hN : y N = y 0) (ha : a ≤ N) (hb : b ≤ N) :
    2 * |y a - y b| ≤ ∑ k ∈ range N, |y (k + 1) - y k| := by
  have key : ∀ a b : ℕ, a ≤ b → b ≤ N → 2 * |y a - y b| ≤ ∑ k ∈ range N, |y (k + 1) - y k| := by
    intro a b hab hbN
    have h1 := abs_sub_le_sum_Ico y (Nat.zero_le a)
    have h2 := abs_sub_le_sum_Ico y hab
    have h3 := abs_sub_le_sum_Ico y hbN
    rw [hN] at h3
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le a) (hab.trans hbN),
      ← Finset.sum_Ico_consecutive _ hab hbN]
    have t := abs_sub_le (y a) (y 0) (y b)
    have e1 : |y a - y 0| = |y 0 - y a| := abs_sub_comm _ _
    have e2 : |y 0 - y b| = |y b - y 0| := abs_sub_comm _ _
    have e3 : |y b - y a| = |y a - y b| := abs_sub_comm _ _
    linarith
  rcases le_total a b with hab | hba
  · exact key a b hab hb
  · rw [abs_sub_comm]
    exact key b a hba ha

/-- (U') with the argmax before the argmin. -/
theorem sum_abs_sub_le_core (y : ℕ → ℝ) {n p q : ℕ} (hpq : p ≤ q) (hqn : q ≤ n)
    (hmax : ∀ k ≤ n, y k ≤ y p) (hmin : ∀ k ≤ n, y q ≤ y k)
    (h1 : ∀ (a b c d : ℕ) (s : ℝ), a ≤ b → b ≤ c → c ≤ d → d ≤ n →
      s < y a → y b < s → s < y c → y d < s → False)
    (h2 : ∀ (a b c d : ℕ) (s : ℝ), a ≤ b → b ≤ c → c ≤ d → d ≤ n →
      y a < s → s < y b → y c < s → s < y d → False) :
    ∑ k ∈ range n, |y (k + 1) - y k| ≤ 2 * (y p - y q) := by
  have i1 : ∀ k ∈ Ico 0 p, y k ≤ y (k + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine not_lt.mp fun hlt => ?_
    exact h1 k (k + 1) p q ((y k + y (k + 1)) / 2) (Nat.le_succ k) hk.2 hpq hqn (by linarith)
      (by linarith) (by linarith [hmax k (by omega)]) (by linarith [hmin (k + 1) (by omega)])
  have i2 : ∀ k ∈ Ico p q, y (k + 1) ≤ y k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine not_lt.mp fun hlt => ?_
    exact h1 p k (k + 1) q ((y k + y (k + 1)) / 2) hk.1 (Nat.le_succ k) hk.2 hqn
      (by linarith [hmax (k + 1) (by omega)]) (by linarith) (by linarith)
      (by linarith [hmin k (by omega)])
  have i3 : ∀ k ∈ Ico q n, y k ≤ y (k + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine not_lt.mp fun hlt => ?_
    exact h1 p q k (k + 1) ((y k + y (k + 1)) / 2) hpq hk.1 (Nat.le_succ k) hk.2
      (by linarith [hmax k (by omega)]) (by linarith [hmin (k + 1) (by omega)]) (by linarith)
      (by linarith)
  have i4 : y n ≤ y 0 := by
    refine not_lt.mp fun hlt => ?_
    exact h2 0 p q n ((y 0 + y n) / 2) (Nat.zero_le p) hpq hqn le_rfl (by linarith)
      (by linarith [hmax n le_rfl]) (by linarith [hmin 0 (Nat.zero_le n)]) (by linarith)
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le p) (hpq.trans hqn),
    ← Finset.sum_Ico_consecutive _ hpq hqn, sum_abs_Ico_of_le y (Nat.zero_le p) i1,
    sum_abs_Ico_of_ge y hpq i2, sum_abs_Ico_of_le y hqn i3]
  linarith

/-- (U'): a finite real sequence without alternation of length four around a level has total
variation at most twice the length of any interval containing its values. -/
theorem sum_abs_sub_le_of_noPattern (y : ℕ → ℝ) (n : ℕ) {A B : ℝ}
    (hy : ∀ k ≤ n, A ≤ y k ∧ y k ≤ B)
    (h1 : ∀ (a b c d : ℕ) (s : ℝ), a ≤ b → b ≤ c → c ≤ d → d ≤ n →
      s < y a → y b < s → s < y c → y d < s → False)
    (h2 : ∀ (a b c d : ℕ) (s : ℝ), a ≤ b → b ≤ c → c ≤ d → d ≤ n →
      y a < s → s < y b → y c < s → s < y d → False) :
    ∑ k ∈ range n, |y (k + 1) - y k| ≤ 2 * (B - A) := by
  have hne : (range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (range (n + 1)) y hne
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image (range (n + 1)) y hne
  have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hmax : ∀ k ≤ n, y k ≤ y p := fun k hk =>
    hpmax k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hmin : ∀ k ≤ n, y q ≤ y k := fun k hk =>
    hqmin k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hB := (hy p hpn).2
  have hA := (hy q hqn).1
  suffices h : ∑ k ∈ range n, |y (k + 1) - y k| ≤ 2 * (y p - y q) by linarith
  rcases le_total p q with hpq | hqp
  · exact sum_abs_sub_le_core y hpq hqn hmax hmin h1 h2
  · have h := sum_abs_sub_le_core (fun k => -y k) hqp hpn (fun k hk => neg_le_neg (hmin k hk))
      (fun k hk => neg_le_neg (hmax k hk))
      (fun a b c d s hab hbc hcd hdn ha hb hc hd =>
        h2 a b c d (-s) hab hbc hcd hdn (by linarith) (by linarith) (by linarith) (by linarith))
      (fun a b c d s hab hbc hcd hdn ha hb hc hd =>
        h1 a b c d (-s) hab hbc hcd hdn (by linarith) (by linarith) (by linarith) (by linarith))
    have e : ∀ k, |-y (k + 1) - -y k| = |y (k + 1) - y k| := fun k => by
      rw [neg_sub_neg, abs_sub_comm]
    simp only [e] at h
    linarith

end Fact1Seq

end FreezeTag
