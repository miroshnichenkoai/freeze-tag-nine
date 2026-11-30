import FreezeTag.LinCheck
import FreezeTag.ArcGen

/-!
# Meaning of the arc systems

The point `x : ℕ → ℝ` of the arc search: `x k = g_k` for `k < n` (the arc gaps), `x n = β`. `offCcw n x i s` is the
counterclockwise arc from point `i` to the `s`-th point after it, `offCw` the clockwise one. `BadSide` says that a
side, given by the offsets `o` of the other points on it (in order), the gap `d` next to the point, `Λ`, `L` and
whether the window is closed at `L`, is served neither by Lemma W2a nor by Lemma W3a: some window `a..b` with a
nonempty A part, at least two window points, not the W3a-served case `a = 2, b = 3`, and the split walk from `lo`
(`a + 1` if `a = 2`, else `a`) longer than `Λ - 2 - d` at every split.
-/

open Finset

namespace FreezeTag.Arc

open FreezeTag.Lin

noncomputable def offCcw (n : ℕ) (x : ℕ → ℝ) (i s : ℕ) : ℝ := ∑ l ∈ range s, x ((i + l) % n)

noncomputable def offCw (n : ℕ) (x : ℕ → ℝ) (i s : ℕ) : ℝ := ∑ l ∈ range s, x ((i + n - (l + 1) % n) % n)

noncomputable def halfLen (n : ℕ) (x : ℕ → ℝ) : ℝ := (∑ k ∈ range n, x k) / 2

noncomputable def lamOf (n : ℕ) (x : ℕ → ℝ) : ℝ := halfLen n x - x n

/-- The start of the split walk: the second window point if A holds one point (`a = 2`, Lemma W3a), else the first. -/
def splitStart (a : ℕ) : ℕ := if a = 2 then a + 1 else a

/-- A side served neither by Lemma W2a nor by Lemma W3a, in terms of its offsets. -/
def BadSide (n : ℕ) (o : ℕ → ℝ) (d lam L : ℝ) (closed : Bool) : Prop :=
  ∃ a b : ℕ, 2 ≤ a ∧ a < b ∧ b ≤ n - 1 ∧ o (a - 1) ≤ lam ∧ lam < o a ∧
    (if closed then o b ≤ L else o b < L) ∧ (b ≤ n - 2 → if closed then L < o (b + 1) else L ≤ o (b + 1)) ∧
    ¬(a = 2 ∧ b = 3) ∧
    ∀ k, splitStart a ≤ k → k ≤ b → lam - 2 < d + max (o k - o (splitStart a)) (o b - o k)

/-! ## Values of the integer forms

`evalF f x` is the real value of the form `f` at `x`; every form of `ArcGen` is `D = 10000` times its real
counterpart. -/

/-- The real value of a form at `x`. -/
noncomputable def evalF (f : Form) (x : ℕ → ℝ) : ℝ := dot f.coef x + f.const

theorem val_ge (a b : Form) (s : Bool) (x : ℕ → ℝ) : (ge a b s).val x = evalF a x - evalF b x := by
  simp only [Row.val, ge, Form.sub, evalF, dot_addScaled]
  push_cast
  ring

theorem holds_ge_true (a b : Form) (x : ℕ → ℝ) : (ge a b true).Holds x ↔ evalF b x < evalF a x := by
  have hs : (ge a b true).strict = true := rfl
  rw [Row.Holds, hs, ite_eq_left rfl, val_ge, sub_pos]

theorem holds_ge_false (a b : Form) (x : ℕ → ℝ) : (ge a b false).Holds x ↔ evalF b x ≤ evalF a x := by
  have hs : (ge a b false).strict = false := rfl
  rw [Row.Holds, hs, ite_eq_right (show ¬(false = true) by decide), val_ge, sub_nonneg]

theorem evalF_add (a b : Form) (x : ℕ → ℝ) : evalF (a.add b) x = evalF a x + evalF b x := by
  simp only [evalF, Form.add, dot_addScaled]
  push_cast
  ring

theorem evalF_sub (a b : Form) (x : ℕ → ℝ) : evalF (a.sub b) x = evalF a x - evalF b x := by
  simp only [evalF, Form.sub, dot_addScaled]
  push_cast
  ring

theorem evalF_cnst (c : ℤ) (x : ℕ → ℝ) : evalF (Form.cnst c) x = c := by
  simp [evalF, Form.cnst, dot]

theorem dot_replicate_zero_append (k : ℕ) (l : List ℤ) (x : ℕ → ℝ) :
    dot (List.replicate k 0 ++ l) x = dot l (fun j => x (j + k)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, dot, ih]
    simp only [Int.cast_zero, zero_mul, zero_add]
    rfl

theorem evalF_var (k : ℕ) (x : ℕ → ℝ) : evalF (Form.var k) x = 10000 * x k := by
  show dot (List.replicate k 0 ++ [D]) x + ((0 : ℤ) : ℝ) = 10000 * x k
  rw [dot_replicate_zero_append]
  simp [dot, D]

theorem dot_replicate (n : ℕ) (c : ℤ) (x : ℕ → ℝ) :
    dot (List.replicate n c) x = c * ∑ k ∈ range n, x k := by
  induction n generalizing x with
  | zero => simp [dot]
  | succ n ih =>
    simp only [List.replicate_succ, dot, ih, Finset.sum_range_succ']
    ring

theorem evalF_formL (P : Params) (x : ℕ → ℝ) : evalF (formL P) x = 10000 * halfLen P.n x := by
  have hD : D / 2 = 5000 := by decide
  simp only [evalF, formL, dot_replicate, hD, halfLen]
  push_cast
  ring

theorem evalF_formBeta (P : Params) (x : ℕ → ℝ) : evalF (formBeta P) x = 10000 * x P.n :=
  evalF_var P.n x

theorem evalF_formLam (P : Params) (x : ℕ → ℝ) : evalF (formLam P) x = 10000 * lamOf P.n x := by
  rw [formLam, evalF_sub, evalF_formL, evalF_formBeta, lamOf]
  ring

theorem evalF_formLamM2 (P : Params) (x : ℕ → ℝ) :
    evalF (formLamM2 P) x = 10000 * (lamOf P.n x - 2) := by
  rw [formLamM2, evalF_sub, evalF_formLam, evalF_cnst]
  simp only [D]
  push_cast
  ring

theorem evalF_formG1 (P : Params) (x : ℕ → ℝ) :
    evalF (formG1 P) x = 10000 * (lamOf P.n x - 2 - x P.n) := by
  rw [formG1, evalF_sub, evalF_formLamM2, evalF_formBeta]
  ring

theorem evalF_sumVars (ks : List ℕ) (x : ℕ → ℝ) :
    evalF (Form.sumVars ks) x = 10000 * (ks.map x).sum := by
  induction ks with
  | nil => simp [Form.sumVars, evalF_cnst]
  | cons k ks ih =>
    have h : Form.sumVars (k :: ks) = (Form.var k).add (Form.sumVars ks) := rfl
    rw [h, evalF_add, evalF_var, ih, List.map_cons, List.sum_cons]
    ring

theorem list_sum_map_range (f : ℕ → ℝ) (o : ℕ) : ((List.range o).map f).sum = ∑ l ∈ range o, f l := by
  induction o with
  | zero => simp
  | succ o ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem evalF_ccw (P : Params) (x : ℕ → ℝ) (i o : ℕ) : evalF (ccw P i o) x = 10000 * offCcw P.n x i o := by
  rw [ccw, evalF_sumVars, List.map_map, offCcw]
  exact congrArg (fun s => 10000 * s) (list_sum_map_range _ o)

theorem evalF_cw (P : Params) (x : ℕ → ℝ) (i o : ℕ) : evalF (cw P i o) x = 10000 * offCw P.n x i o := by
  rw [cw, evalF_sumVars, List.map_map, offCw]
  exact congrArg (fun s => 10000 * s) (list_sum_map_range _ o)

theorem evalF_sideGap0 (P : Params) (x : ℕ → ℝ) (i : ℕ) : evalF (sideGap P 0 i) x = 10000 * x i := by
  simp [sideGap, evalF_var]

theorem evalF_sideGap1 (P : Params) (x : ℕ → ℝ) (i : ℕ) :
    evalF (sideGap P 1 i) x = 10000 * x ((i + P.n - 1) % P.n) := by
  simp [sideGap, evalF_var]

/-- Every row of `base P` holds at `x` iff the base hypotheses hold. (Only the direction used is stated.) -/
theorem base_holds (P : Params) (x : ℕ → ℝ)
    (hpos : ∀ k < P.n, 0 < x k) (hL3 : 3 ≤ halfLen P.n x) (hL4 : halfLen P.n x ≤ 4) (hb0 : 0 ≤ x P.n)
    (hbh : x P.n ≤ P.betaHigh / 10000) (hll : P.lamLow / 10000 ≤ lamOf P.n x)
    (hlh : lamOf P.n x ≤ P.lamHigh / 10000) (hg1 : P.g1Low / 10000 ≤ lamOf P.n x - 2 - x P.n)
    (hrot : ∀ k < P.n, x k ≤ x 0) :
    AllHold (base P) x := by
  intro r hr
  simp only [base, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
  · rw [holds_ge_true, evalF_var, evalF_cnst]
    have := hpos k hk
    push_cast
    linarith
  · rw [holds_ge_false, evalF_formL, evalF_cnst]
    simp only [D]
    push_cast
    linarith
  · rw [holds_ge_false, evalF_formL, evalF_cnst]
    simp only [D]
    push_cast
    linarith
  · rw [holds_ge_false, evalF_formBeta, evalF_cnst]
    push_cast
    linarith
  · rw [holds_ge_false, evalF_formBeta, evalF_cnst]
    linarith
  · rw [holds_ge_false, evalF_formLam, evalF_cnst]
    linarith
  · rw [holds_ge_false, evalF_formLam, evalF_cnst]
    linarith
  · rw [holds_ge_false, evalF_formG1, evalF_cnst]
    linarith
  · rw [holds_ge_false, evalF_var, evalF_var]
    have := hrot (k + 1) (by omega)
    linarith

/-- The box of the search contains every arc point with `L ≤ 4` and `0 ≤ β ≤ 4`. -/
theorem inBox (P : Params) (x : ℕ → ℝ) (hpos : ∀ k < P.n, 0 < x k) (hL4 : halfLen P.n x ≤ 4)
    (hb0 : 0 ≤ x P.n) (hb4 : x P.n ≤ 4) : InBox (ub P) x := by
  intro k hk
  have hlen : (ub P).length = P.n + 1 := by simp [ub]
  have hk' : k < P.n + 1 := hlen ▸ hk
  by_cases hkn : k < P.n
  · have hub : (ub P)[k] = 8 := by simp [ub, hkn]
    rw [hub]
    have hle : x k ≤ ∑ j ∈ range P.n, x j :=
      Finset.single_le_sum (fun j hj => le_of_lt (hpos j (Finset.mem_range.mp hj))) (Finset.mem_range.mpr hkn)
    have hsum : ∑ j ∈ range P.n, x j = 2 * halfLen P.n x := by unfold halfLen; ring
    have h0 := hpos k hkn
    push_cast
    constructor <;> linarith
  · have hkeq : k = P.n := by omega
    subst hkeq
    have hub : (ub P)[P.n] = 4 := by simp [ub]
    rw [hub]
    push_cast
    exact ⟨hb0, hb4⟩

/-! ## The bad-side systems -/

/-- The split lemma: if at every split point `k ∈ [lo, b]` one of the two walks is longer than `c`, then some
`k0 = lo - 1 + t ∈ [lo - 1, b]` has a long right walk from `k0` (if `lo ≤ k0`) and a long left walk to `k0 + 1`
(if `k0 + 1 ≤ b`). No monotonicity of `o` is needed. -/
theorem split_exists (o : ℕ → ℝ) (c : ℝ) (lo b : ℕ) (hlo : 1 ≤ lo) (hlob : lo ≤ b)
    (h : ∀ k, lo ≤ k → k ≤ b → c < max (o k - o lo) (o b - o k)) :
    ∃ t < b + 2 - lo, (lo ≤ lo - 1 + t → c < o b - o (lo - 1 + t)) ∧
      (lo - 1 + t + 1 ≤ b → c < o (lo - 1 + t + 1) - o lo) := by
  classical
  by_cases hex : ∃ k, k ≤ b ∧ lo ≤ k ∧ c < o b - o k
  · obtain ⟨k1, hk1b, hk1⟩ := hex
    have hQ : lo ≤ Nat.findGreatest (fun k => lo ≤ k ∧ c < o b - o k) b ∧
        c < o b - o (Nat.findGreatest (fun k => lo ≤ k ∧ c < o b - o k) b) :=
      Nat.findGreatest_spec (P := fun k => lo ≤ k ∧ c < o b - o k) hk1b hk1
    have hle : Nat.findGreatest (fun k => lo ≤ k ∧ c < o b - o k) b ≤ b := Nat.findGreatest_le b
    have hgr : ∀ k, Nat.findGreatest (fun k => lo ≤ k ∧ c < o b - o k) b < k → k ≤ b →
        ¬(lo ≤ k ∧ c < o b - o k) := fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
    generalize Nat.findGreatest (fun k => lo ≤ k ∧ c < o b - o k) b = k0 at hQ hle hgr
    have hk0 : lo ≤ k0 := hQ.1
    have e : lo - 1 + (k0 + 1 - lo) = k0 := by omega
    refine ⟨k0 + 1 - lo, by omega, ?_, ?_⟩
    · rw [e]
      intro _
      exact hQ.2
    · rw [e]
      intro hk
      have hn := hgr (k0 + 1) (by omega) hk
      rcases lt_max_iff.mp (h (k0 + 1) (by omega) hk) with h' | h'
      · exact h'
      · exact absurd ⟨by omega, h'⟩ hn
  · simp only [not_exists, not_and, not_lt] at hex
    refine ⟨0, by omega, ?_, ?_⟩
    · intro h0
      exact absurd h0 (by omega)
    · intro hk
      have e : lo - 1 + 0 + 1 = lo := by omega
      rw [e] at hk ⊢
      rcases lt_max_iff.mp (h lo le_rfl hk) with h' | h'
      · exact h'
      · exact absurd h' (not_lt.mpr (hex lo hk le_rfl))

theorem mem_windows (P : Params) {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ P.n - 1) :
    (a, b) ∈ windows P := by
  unfold windows
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨b, List.mem_range.mpr (by omega), ite_eq_left ⟨ha, hab, hb⟩⟩

theorem mem_badSides (P : Params) (i side : ℕ) (hside : side = 0 ∨ side = 1) {a b : ℕ} (ha : 2 ≤ a)
    (hab : a < b) (hb : b ≤ P.n - 1) (hne : ¬(a = 2 ∧ b = 3)) {extra : List Row}
    (he : extra ∈ splitCons P side i (splitStart a) b) :
    windowCons P side i a b ++ extra ∈ badSides P i := by
  unfold badSides
  refine List.mem_flatMap.mpr ⟨side, by rcases hside with rfl | rfl <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨(a, b), mem_windows P ha hab hb, ?_⟩
  show windowCons P side i a b ++ extra ∈
    (if a = 2 ∧ b = 3 then [] else (splitCons P side i (splitStart a) b).map (fun e => windowCons P side i a b ++ e))
  rw [ite_eq_right hne]
  exact List.mem_map.mpr ⟨extra, he, rfl⟩

/-- The split system number `t` holds when its two walks are long. -/
theorem exists_split_holds (P : Params) (x : ℕ → ℝ) (side i lo b t : ℕ) (ht : t < b + 2 - lo)
    (o : ℕ → ℝ) (d : ℝ)
    (hdist : ∀ s, evalF ((if side = 0 then ccw P i else cw P i) s) x = 10000 * o s)
    (hgap : evalF (sideGap P side i) x = 10000 * d)
    (hA : lo ≤ lo - 1 + t → lamOf P.n x - 2 - d < o b - o (lo - 1 + t))
    (hB : lo - 1 + t + 1 ≤ b → lamOf P.n x - 2 - d < o (lo - 1 + t + 1) - o lo) :
    ∃ extra ∈ splitCons P side i lo b, AllHold extra x := by
  have hmem : ((if lo ≤ lo - 1 + t then
        [ge (((if side = 0 then ccw P i else cw P i) b).sub ((if side = 0 then ccw P i else cw P i) (lo - 1 + t)))
          ((formLamM2 P).sub (sideGap P side i)) true] else []) ++
      (if lo - 1 + t + 1 ≤ b then
        [ge (((if side = 0 then ccw P i else cw P i) (lo - 1 + t + 1)).sub ((if side = 0 then ccw P i else cw P i) lo))
          ((formLamM2 P).sub (sideGap P side i)) true] else [])) ∈ splitCons P side i lo b :=
    List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  refine ⟨_, hmem, ?_⟩
  generalize (if side = 0 then ccw P i else cw P i) = dist at hdist ⊢
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · split_ifs at hr with hc
    · rw [List.mem_singleton] at hr
      subst hr
      rw [holds_ge_true, evalF_sub, evalF_sub, evalF_formLamM2, hgap, hdist, hdist]
      linarith [hA hc]
    · simp at hr
  · split_ifs at hr with hc
    · rw [List.mem_singleton] at hr
      subst hr
      rw [holds_ge_true, evalF_sub, evalF_sub, evalF_formLamM2, hgap, hdist, hdist]
      linarith [hB hc]
    · simp at hr

theorem holds_window_ccw (P : Params) (x : ℕ → ℝ) (i a b : ℕ)
    (h1 : offCcw P.n x i (a - 1) ≤ lamOf P.n x) (h2 : lamOf P.n x < offCcw P.n x i a)
    (h3 : offCcw P.n x i b ≤ halfLen P.n x) (h4 : b ≤ P.n - 2 → halfLen P.n x < offCcw P.n x i (b + 1)) :
    AllHold (windowCons P 0 i a b) x := by
  have hw : windowCons P 0 i a b =
      [ge (formLam P) (ccw P i (a - 1)) false, ge (ccw P i a) (formLam P) true] ++
        ([ge (formL P) (ccw P i b) false] ++
          (if b ≤ P.n - 2 then [ge (ccw P i (b + 1)) (formL P) true] else [])) := rfl
  intro r hr
  rw [hw] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl | hr
  · rw [holds_ge_false, evalF_formLam, evalF_ccw]
    linarith
  · rw [holds_ge_true, evalF_formLam, evalF_ccw]
    linarith
  · rw [holds_ge_false, evalF_formL, evalF_ccw]
    linarith
  · split_ifs at hr with hb
    · rw [List.mem_singleton] at hr
      subst hr
      rw [holds_ge_true, evalF_formL, evalF_ccw]
      linarith [h4 hb]
    · simp at hr

theorem holds_window_cw (P : Params) (x : ℕ → ℝ) (i a b : ℕ)
    (h1 : offCw P.n x i (a - 1) ≤ lamOf P.n x) (h2 : lamOf P.n x < offCw P.n x i a)
    (h3 : offCw P.n x i b < halfLen P.n x) (h4 : b ≤ P.n - 2 → halfLen P.n x ≤ offCw P.n x i (b + 1)) :
    AllHold (windowCons P 1 i a b) x := by
  have hw : windowCons P 1 i a b =
      [ge (formLam P) (cw P i (a - 1)) false, ge (cw P i a) (formLam P) true] ++
        ([ge (formL P) (cw P i b) true] ++
          (if b ≤ P.n - 2 then [ge (cw P i (b + 1)) (formL P) false] else [])) := rfl
  intro r hr
  rw [hw] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl | hr
  · rw [holds_ge_false, evalF_formLam, evalF_cw]
    linarith
  · rw [holds_ge_true, evalF_formLam, evalF_cw]
    linarith
  · rw [holds_ge_true, evalF_formL, evalF_cw]
    linarith
  · split_ifs at hr with hb
    · rw [List.mem_singleton] at hr
      subst hr
      rw [holds_ge_false, evalF_formL, evalF_cw]
      linarith [h4 hb]
    · simp at hr

theorem splitStart_pos {a : ℕ} (ha : 2 ≤ a) : 1 ≤ splitStart a := by
  unfold splitStart
  split_ifs <;> omega

theorem splitStart_le {a b : ℕ} (hab : a < b) : splitStart a ≤ b := by
  unfold splitStart
  split_ifs <;> omega

/-- A bad counterclockwise side of point `i` makes some system of `badSides P i` hold. -/
theorem badSides_of_ccw (P : Params) (x : ℕ → ℝ) {i : ℕ} (hi : i < P.n)
    (h : BadSide P.n (offCcw P.n x i) (x i) (lamOf P.n x) (halfLen P.n x) true) :
    ∃ o ∈ badSides P i, AllHold o x := by
  obtain ⟨a, b, ha, hab, hbn, h1, h2, h3, h4, hne, hsp⟩ := h
  rw [ite_eq_left rfl] at h3
  have h4' : b ≤ P.n - 2 → halfLen P.n x < offCcw P.n x i (b + 1) := fun hb => by
    have := h4 hb
    rwa [ite_eq_left rfl] at this
  obtain ⟨t, ht, hA, hB⟩ := split_exists (offCcw P.n x i) (lamOf P.n x - 2 - x i) (splitStart a) b
    (splitStart_pos ha) (splitStart_le hab) (fun k hk1 hk2 => by have := hsp k hk1 hk2; linarith)
  obtain ⟨extra, hex, hhold⟩ := exists_split_holds P x 0 i (splitStart a) b t ht (offCcw P.n x i) (x i)
    (fun s => by rw [ite_eq_left rfl]; exact evalF_ccw P x i s) (evalF_sideGap0 P x i) hA hB
  refine ⟨windowCons P 0 i a b ++ extra, mem_badSides P i 0 (Or.inl rfl) ha hab hbn hne hex, ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact holds_window_ccw P x i a b h1 h2 h3 h4' r hr
  · exact hhold r hr

/-- A bad clockwise side of point `i` makes some system of `badSides P i` hold. -/
theorem badSides_of_cw (P : Params) (x : ℕ → ℝ) {i : ℕ} (hi : i < P.n)
    (h : BadSide P.n (offCw P.n x i) (x ((i + P.n - 1) % P.n)) (lamOf P.n x) (halfLen P.n x) false) :
    ∃ o ∈ badSides P i, AllHold o x := by
  obtain ⟨a, b, ha, hab, hbn, h1, h2, h3, h4, hne, hsp⟩ := h
  rw [ite_eq_right (show ¬(false = true) by decide)] at h3
  have h4' : b ≤ P.n - 2 → halfLen P.n x ≤ offCw P.n x i (b + 1) := fun hb => by
    have := h4 hb
    rwa [ite_eq_right (show ¬(false = true) by decide)] at this
  obtain ⟨t, ht, hA, hB⟩ := split_exists (offCw P.n x i) (lamOf P.n x - 2 - x ((i + P.n - 1) % P.n))
    (splitStart a) b (splitStart_pos ha) (splitStart_le hab) (fun k hk1 hk2 => by have := hsp k hk1 hk2; linarith)
  obtain ⟨extra, hex, hhold⟩ := exists_split_holds P x 1 i (splitStart a) b t ht (offCw P.n x i)
    (x ((i + P.n - 1) % P.n))
    (fun s => by rw [ite_eq_right (show (1 : ℕ) ≠ 0 by decide)]; exact evalF_cw P x i s)
    (evalF_sideGap1 P x i) hA hB
  refine ⟨windowCons P 1 i a b ++ extra, mem_badSides P i 1 (Or.inr rfl) ha hab hbn hne hex, ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact holds_window_cw P x i a b h1 h2 h3 h4' r hr
  · exact hhold r hr

end FreezeTag.Arc
