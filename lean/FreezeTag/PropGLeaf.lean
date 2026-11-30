import FreezeTag.PropGSound

/-!
# Soundness of the leaf test, the tree runner and a whole statement

`Nmax A B al be` is the numerator of the bound (the maximum of the forms in each group) and `Nsel` the numerator
with one form chosen per group. On a leaf, the box tests of `PropGCore.lean` (signs of `sb`, `t`, `t'`, and
`|be| ≤ B`, `al ≤ A`) show that `Nmax = Nsel` for a choice among the relevant pieces (`mask10_sem`, ...), whose
polynomials the checker bounds below on the box. `stmt_sound`: if the checker accepts a statement, then
`Nmax < Φ` on the whole search box (at points with `L ≥ 2`, `L / 2 ≤ A ≤ 2`, `sa ≥ 0`).
-/

namespace FreezeTag.PropG

/-! ## The forms and the bound -/

/-- The four forms whose maximum is `N10` (`o01` is `o10` with `A, B, be` replaced by `B, A, al`). -/
def o10 (i : ℕ) (A B be : ℝ) : ℝ :=
  if i = 0 then A * B + (2 - A) * be else if i = 1 then A * B - (2 - A) * be
  else if i = 2 then (2 + A) * be - A * B else -(2 + A) * be - A * B
def o1m (i : ℕ) (A B tp : ℝ) : ℝ := if i = 0 then -A * tp else -(2 - B) * tp
def o11 (i : ℕ) (A B t : ℝ) : ℝ := if i = 0 then A * t else (2 - B) * t

def max4 (f : ℕ → ℝ) : ℝ := max (max (f 0) (f 1)) (max (f 2) (f 3))

/-- The numerator of the bound with one form chosen in each group. -/
noncomputable def Nsel (i10 i01 i1m i11 : ℕ) (A B al be : ℝ) : ℝ :=
  (A + B - 2) * (o10 i10 A B be + o10 i01 B A al) +
    (2 - (A + B + al + be) / 2) * (2 * (A + be) + o1m i1m A B (A - al + be - B)) +
    (2 - (A + B - al - be) / 2) * (2 * (A - be) + o11 i11 A B (be + B - A - al))

/-- The numerator of the bound: the maximum in each group. -/
noncomputable def Nmax (A B al be : ℝ) : ℝ :=
  (A + B - 2) * (max4 (fun i => o10 i A B be) + max4 (fun i => o10 i B A al)) +
    (2 - (A + B + al + be) / 2) *
      (2 * (A + be) + max (o1m 0 A B (A - al + be - B)) (o1m 1 A B (A - al + be - B))) +
    (2 - (A + B - al - be) / 2) *
      (2 * (A - be) + max (o11 0 A B (be + B - A - al)) (o11 1 A B (be + B - A - al)))

/-- The conditions on the search box used by the dominance rules. -/
def Dom (L A sa : ℝ) : Prop := 2 ≤ L ∧ L / 2 ≤ A ∧ A ≤ 2 ∧ 0 ≤ sa

/-! ## Dominance in each group -/

theorem le_max4 (f : ℕ → ℝ) (j : ℕ) (hj : j < 4) : f j ≤ max4 f := by
  unfold max4
  interval_cases j
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem max4_eq_of (f : ℕ → ℝ) (j : ℕ) (hj : j < 4) (h : ∀ i, i < 4 → f i ≤ f j) : max4 f = f j :=
  le_antisymm (max_le (max_le (h 0 (by norm_num)) (h 1 (by norm_num))) (max_le (h 2 (by norm_num)) (h 3 (by norm_num))))
    (le_max4 f j hj)

theorem max4_attained (f : ℕ → ℝ) : ∃ j, j < 4 ∧ ∀ i, i < 4 → f i ≤ f j := by
  have hle : ∀ i, i < 4 → f i ≤ max4 f := fun i hi => le_max4 f i hi
  have key : max4 f = f 0 ∨ max4 f = f 1 ∨ max4 f = f 2 ∨ max4 f = f 3 := by
    unfold max4
    rcases max_choice (max (f 0) (f 1)) (max (f 2) (f 3)) with h | h <;> rw [h]
    · rcases max_choice (f 0) (f 1) with h' | h' <;> simp [h']
    · rcases max_choice (f 2) (f 3) with h' | h' <;> simp [h']
  rcases key with h | h | h | h
  · exact ⟨0, by norm_num, fun i hi => h ▸ hle i hi⟩
  · exact ⟨1, by norm_num, fun i hi => h ▸ hle i hi⟩
  · exact ⟨2, by norm_num, fun i hi => h ▸ hle i hi⟩
  · exact ⟨3, by norm_num, fun i hi => h ▸ hle i hi⟩

theorem pick2 (f : ℕ → ℝ) (i j : ℕ) : ∃ m, (m = i ∨ m = j) ∧ f i ≤ f m ∧ f j ≤ f m := by
  by_cases h : f i ≤ f j
  · exact ⟨j, Or.inr rfl, h, le_rfl⟩
  · exact ⟨i, Or.inl rfl, le_rfl, le_of_lt (not_le.mp h)⟩

section O10
variable (A B be : ℝ)
theorem o10_0 : o10 0 A B be = A * B + (2 - A) * be := by simp [o10]
theorem o10_1 : o10 1 A B be = A * B - (2 - A) * be := by simp [o10]
theorem o10_2 : o10 2 A B be = (2 + A) * be - A * B := by simp [o10]
theorem o10_3 : o10 3 A B be = -(2 + A) * be - A * B := by simp [o10]
end O10

theorem mask10_sem (A B be : ℝ) (hA : 0 ≤ A) (hA2 : A ≤ 2) (sp sn bs : Bool) (hsp : sp = true → 0 ≤ be)
    (hsn : sn = true → be ≤ 0) (hbs : bs = true → |be| ≤ B) :
    ∃ i ∈ mask10 sp sn bs, ∀ k, k < 4 → o10 k A B be ≤ o10 i A B be := by
  have F1 : 0 ≤ be → o10 1 A B be ≤ o10 0 A B be := fun h => by
    rw [o10_0, o10_1]; nlinarith [mul_nonneg (sub_nonneg.mpr hA2) h]
  have F2 : 0 ≤ be → o10 3 A B be ≤ o10 2 A B be := fun h => by
    rw [o10_2, o10_3]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + A) h]
  have F3 : be ≤ 0 → o10 0 A B be ≤ o10 1 A B be := fun h => by
    rw [o10_0, o10_1]; nlinarith [mul_nonneg (sub_nonneg.mpr hA2) (neg_nonneg.mpr h)]
  have F4 : be ≤ 0 → o10 2 A B be ≤ o10 3 A B be := fun h => by
    rw [o10_2, o10_3]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + A) (neg_nonneg.mpr h)]
  have F5 : 0 ≤ be → be ≤ B → o10 2 A B be ≤ o10 0 A B be := fun h h' => by
    rw [o10_0, o10_2]; nlinarith [mul_nonneg hA (sub_nonneg.mpr h')]
  have F6 : 0 ≤ be → be ≤ B → o10 3 A B be ≤ o10 0 A B be := fun h h' => by
    rw [o10_0, o10_3]; nlinarith [mul_nonneg hA (le_trans h h'), mul_nonneg hA h]
  have F7 : be ≤ 0 → -be ≤ B → o10 2 A B be ≤ o10 1 A B be := fun h h' => by
    rw [o10_1, o10_2]; nlinarith [mul_nonneg hA (le_trans (neg_nonneg.mpr h) h'), mul_nonneg hA (neg_nonneg.mpr h)]
  have F8 : be ≤ 0 → -be ≤ B → o10 3 A B be ≤ o10 1 A B be := fun h h' => by
    rw [o10_1, o10_3]; nlinarith [mul_nonneg hA (by linarith : (0 : ℝ) ≤ B + be)]
  cases sp with
  | true =>
    have hbe := hsp rfl
    cases bs with
    | true =>
      have hbB : be ≤ B := le_trans (le_abs_self be) (hbs rfl)
      refine ⟨0, by simp [mask10], fun k hk => ?_⟩
      interval_cases k
      · exact le_rfl
      · exact F1 hbe
      · exact F5 hbe hbB
      · exact F6 hbe hbB
    | false =>
      obtain ⟨m, hm, h0, h2⟩ := pick2 (fun i => o10 i A B be) 0 2
      refine ⟨m, by rcases hm with rfl | rfl <;> simp [mask10], fun k hk => ?_⟩
      interval_cases k
      · exact h0
      · exact le_trans (F1 hbe) h0
      · exact h2
      · exact le_trans (F2 hbe) h2
  | false =>
    cases sn with
    | true =>
      have hbe := hsn rfl
      cases bs with
      | true =>
        have hbB : -be ≤ B := le_trans (neg_le_abs be) (hbs rfl)
        refine ⟨1, by simp [mask10], fun k hk => ?_⟩
        interval_cases k
        · exact F3 hbe
        · exact le_rfl
        · exact F7 hbe hbB
        · exact F8 hbe hbB
      | false =>
        obtain ⟨m, hm, h1, h3⟩ := pick2 (fun i => o10 i A B be) 1 3
        refine ⟨m, by rcases hm with rfl | rfl <;> simp [mask10], fun k hk => ?_⟩
        interval_cases k
        · exact le_trans (F3 hbe) h1
        · exact h1
        · exact le_trans (F4 hbe) h3
        · exact h3
    | false =>
      cases bs with
      | true =>
        have hab := hbs rfl
        obtain ⟨m, hm, h0, h1⟩ := pick2 (fun i => o10 i A B be) 0 1
        refine ⟨m, by rcases hm with rfl | rfl <;> simp [mask10], fun k hk => ?_⟩
        interval_cases k
        · exact h0
        · exact h1
        · rcases le_total 0 be with hbe | hbe
          · exact le_trans (F5 hbe (le_trans (le_abs_self be) hab)) h0
          · exact le_trans (F7 hbe (le_trans (neg_le_abs be) hab)) h1
        · rcases le_total 0 be with hbe | hbe
          · exact le_trans (F6 hbe (le_trans (le_abs_self be) hab)) h0
          · exact le_trans (F8 hbe (le_trans (neg_le_abs be) hab)) h1
      | false =>
        obtain ⟨j, hj, hmax⟩ := max4_attained (fun i => o10 i A B be)
        refine ⟨j, ?_, hmax⟩
        simp only [mask10, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        omega

theorem mask01_sem (A B al : ℝ) (hal : 0 ≤ al) (hB : 0 ≤ B) (hB2 : B ≤ 2) (as : Bool)
    (has : as = true → al ≤ A) :
    ∃ j ∈ mask01 as, ∀ k, k < 4 → o10 k B A al ≤ o10 (2 * j) B A al := by
  have G1 : o10 1 B A al ≤ o10 0 B A al := by
    rw [o10_0, o10_1]; nlinarith [mul_nonneg (sub_nonneg.mpr hB2) hal]
  have G2 : o10 3 B A al ≤ o10 2 B A al := by
    rw [o10_2, o10_3]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + B) hal]
  cases as with
  | true =>
    have hA := has rfl
    have G3 : o10 2 B A al ≤ o10 0 B A al := by
      rw [o10_0, o10_2]; nlinarith [mul_nonneg hB (sub_nonneg.mpr hA)]
    refine ⟨0, by simp [mask01], fun k hk => ?_⟩
    interval_cases k
    · exact le_rfl
    · exact G1
    · exact G3
    · exact le_trans G2 G3
  | false =>
    by_cases h : o10 0 B A al ≤ o10 2 B A al
    · refine ⟨1, by simp [mask01], fun k hk => ?_⟩
      interval_cases k
      · exact h
      · exact le_trans G1 h
      · exact le_rfl
      · exact G2
    · have h' := le_of_lt (not_le.mp h)
      refine ⟨0, by simp [mask01], fun k hk => ?_⟩
      interval_cases k
      · exact le_rfl
      · exact G1
      · exact h'
      · exact le_trans G2 h'

theorem mask1m_sem (A B tp : ℝ) (hAB : 2 - B ≤ A) (p n : Bool) (hp : p = true → 0 ≤ tp)
    (hn : n = true → tp ≤ 0) : ∃ i ∈ mask1m p n, max (o1m 0 A B tp) (o1m 1 A B tp) = o1m i A B tp := by
  have e0 : o1m 0 A B tp = -A * tp := by simp [o1m]
  have e1 : o1m 1 A B tp = -(2 - B) * tp := by simp [o1m]
  cases p with
  | true =>
    refine ⟨1, by simp [mask1m], max_eq_right ?_⟩
    rw [e0, e1]; nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (hp rfl)]
  | false =>
    cases n with
    | true =>
      refine ⟨0, by simp [mask1m], max_eq_left ?_⟩
      rw [e0, e1]; nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (neg_nonneg.mpr (hn rfl))]
    | false =>
      rcases max_choice (o1m 0 A B tp) (o1m 1 A B tp) with h | h
      · exact ⟨0, by simp [mask1m], h⟩
      · exact ⟨1, by simp [mask1m], h⟩

theorem mask11_sem (A B t : ℝ) (hAB : 2 - B ≤ A) (p n : Bool) (hp : p = true → 0 ≤ t)
    (hn : n = true → t ≤ 0) : ∃ i ∈ mask11 p n, max (o11 0 A B t) (o11 1 A B t) = o11 i A B t := by
  have e0 : o11 0 A B t = A * t := by simp [o11]
  have e1 : o11 1 A B t = (2 - B) * t := by simp [o11]
  cases p with
  | true =>
    refine ⟨0, by simp [mask11], max_eq_left ?_⟩
    rw [e0, e1]; nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (hp rfl)]
  | false =>
    cases n with
    | true =>
      refine ⟨1, by simp [mask11], max_eq_right ?_⟩
      rw [e0, e1]; nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (neg_nonneg.mpr (hn rfl))]
    | false =>
      rcases max_choice (o11 0 A B t) (o11 1 A B t) with h | h
      · exact ⟨0, by simp [mask11], h⟩
      · exact ⟨1, by simp [mask11], h⟩

theorem mask10_lt {sp sn bs : Bool} {i : ℕ} (h : i ∈ mask10 sp sn bs) : i < 4 := by
  unfold mask10 at h; cases sp <;> cases sn <;> cases bs <;> simp at h <;> omega
theorem mask01_lt {as : Bool} {i : ℕ} (h : i ∈ mask01 as) : i < 2 := by
  unfold mask01 at h; cases as <;> simp at h <;> omega
theorem mask1m_lt {p n : Bool} {i : ℕ} (h : i ∈ mask1m p n) : i < 2 := by
  unfold mask1m at h; cases p <;> cases n <;> simp at h <;> omega
theorem mask11_lt {p n : Bool} {i : ℕ} (h : i ∈ mask11 p n) : i < 2 := by
  unfold mask11 at h; cases p <;> cases n <;> simp at h <;> omega

/-! ## The box tests -/

section Tests

variable {st : Stmt} (hst : st.Ok) (b : DBox)
include hst

theorem Llo_pos : (Llo st b).Pos := sideLo_pos _ _ _ hst.LQ
theorem Lhi_pos : (Lhi st b).Pos := sideHi_pos _ _ _ hst.LQ
theorem Alo_pos : (Alo st b).Pos := sideLo_pos _ _ _ hst.AQ
theorem Ahi_pos : (Ahi st b).Pos := sideHi_pos _ _ _ hst.AQ
theorem salo_pos : (salo st b).Pos := sideLo_pos _ _ _ hst.aQ
theorem sahi_pos : (sahi st b).Pos := sideHi_pos _ _ _ hst.aQ
theorem sblo_pos : (sblo st b).Pos := sideLo_pos _ _ _ hst.bQ
theorem sbhi_pos : (sbhi st b).Pos := sideHi_pos _ _ _ hst.bQ

theorem salo_nonneg : 0 ≤ (salo st b).toR := by
  unfold salo; rw [sideLo_toR]
  have := hst.ap; have := hst.as; have := hst.aQ
  apply div_nonneg
  · have : (0 : ℝ) ≤ st.axa.p := by exact_mod_cast hst.ap
    have : (0 : ℝ) ≤ st.axa.s := by exact_mod_cast le_of_lt hst.as
    positivity
  · positivity

end Tests

/-- The values of the test quantities, and what each test says at a point of the box. -/
theorem tests_sem {st : Stmt} (hst : st.Ok) (b : DBox) (L A sa sb : ℝ) (hin : InBox st b L A sa sb)
    (hD : Dom L A sa) :
    (sbPos st b = true → 0 ≤ sb) ∧ (sbNeg st b = true → sb ≤ 0) ∧
    (beSmall st b = true → |(2 - (L - A)) * sb| ≤ L - A) ∧ (alSmall st b = true → (2 - A) * sa ≤ A) ∧
    (tPos st b = true → 0 ≤ (2 - (L - A)) * sb + (L - A) - A - (2 - A) * sa) ∧
    (tNeg st b = true → (2 - (L - A)) * sb + (L - A) - A - (2 - A) * sa ≤ 0) ∧
    (tpPos st b = true → 0 ≤ A - (2 - A) * sa + (2 - (L - A)) * sb - (L - A)) ∧
    (tpNeg st b = true → A - (2 - A) * sa + (2 - (L - A)) * sb - (L - A) ≤ 0) := by
  obtain ⟨hL1, hL2, hA1, hA2, ha1, ha2, hb1, hb2⟩ := hin
  obtain ⟨hD1, hD2, hD3, hD4⟩ := hD
  have p0 := QQ.pos_ofInt 0
  have p2 := QQ.pos_ofInt 2
  have pLl := Llo_pos hst b; have pLh := Lhi_pos hst b; have pAl := Alo_pos hst b; have pAh := Ahi_pos hst b
  have pal := salo_pos hst b; have pah := sahi_pos hst b; have pbl := sblo_pos hst b; have pbh := sbhi_pos hst b
  have hsal := salo_nonneg hst b
  set lL := (Llo st b).toR with elL
  set uL := (Lhi st b).toR with euL
  set lA := (Alo st b).toR with elA
  set uA := (Ahi st b).toR with euA
  set la := (salo st b).toR with ela
  set ua := (sahi st b).toR with eua
  set lb := (sblo st b).toR with elb
  set ub := (sbhi st b).toR with eub
  -- positivity of composite quantities
  have pBmin := QQ.pos_sub pLl pAh
  have pcmin : (cmin st b).Pos := QQ.pos_sub p2 (QQ.pos_sub pLh pAl)
  have pcmax : (cmax st b).Pos := QQ.pos_sub p2 (QQ.pos_sub pLl pAh)
  have pbeLo : (beLo st b).Pos := QQ.pos_min (QQ.pos_mul pcmin pbl) (QQ.pos_mul pcmax pbl)
  have pbeHi : (beHi st b).Pos := QQ.pos_max (QQ.pos_mul pcmin pbh) (QQ.pos_mul pcmax pbh)
  have palHi : (alHi st b).Pos := QQ.pos_mul (QQ.pos_sub p2 pAl) pah
  have palLo : (alLo st b).Pos := QQ.pos_mul (QQ.pos_sub p2 pAh) pal
  have ecmin : (cmin st b).toR = 2 - (uL - lA) := by
    simp only [cmin, QQ.toR_sub p2 (QQ.pos_sub pLh pAl), QQ.toR_sub pLh pAl, QQ.toR_ofInt]; push_cast; rfl
  have ecmax : (cmax st b).toR = 2 - (lL - uA) := by
    simp only [cmax, QQ.toR_sub p2 (QQ.pos_sub pLl pAh), QQ.toR_sub pLl pAh, QQ.toR_ofInt]; push_cast; rfl
  have ebeLo : (beLo st b).toR = min ((2 - (uL - lA)) * lb) ((2 - (lL - uA)) * lb) := by
    simp only [beLo, QQ.toR_min (QQ.pos_mul pcmin pbl) (QQ.pos_mul pcmax pbl), QQ.toR_mul, ecmin, ecmax]; rfl
  have ebeHi : (beHi st b).toR = max ((2 - (uL - lA)) * ub) ((2 - (lL - uA)) * ub) := by
    simp only [beHi, QQ.toR_max (QQ.pos_mul pcmin pbh) (QQ.pos_mul pcmax pbh), QQ.toR_mul, ecmin, ecmax]; rfl
  have ealHi : (alHi st b).toR = (2 - lA) * ua := by
    simp only [alHi, QQ.toR_mul, QQ.toR_sub p2 pAl, QQ.toR_ofInt]; push_cast; rfl
  have ealLo : (alLo st b).toR = (2 - uA) * la := by
    simp only [alLo, QQ.toR_mul, QQ.toR_sub p2 pAh, QQ.toR_ofInt]; push_cast; rfl
  -- the facts at the point
  set B := L - A with eB
  have hB2 : B ≤ 2 := by linarith
  have hBmin : lL - uA ≤ B := by linarith
  have hBmax : B ≤ uL - lA := by linarith
  have hc0 : 0 ≤ 2 - B := by linarith
  have hbeL : min ((2 - (uL - lA)) * lb) ((2 - (lL - uA)) * lb) ≤ (2 - B) * sb := by
    have h1 : (2 - B) * lb ≤ (2 - B) * sb := mul_le_mul_of_nonneg_left hb1 hc0
    rcases le_total 0 lb with h | h
    · exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_right (by linarith) h) h1)
    · exact le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_right (by linarith) h) h1)
  have hbeU : (2 - B) * sb ≤ max ((2 - (uL - lA)) * ub) ((2 - (lL - uA)) * ub) := by
    have h1 : (2 - B) * sb ≤ (2 - B) * ub := mul_le_mul_of_nonneg_left hb2 hc0
    rcases le_total 0 ub with h | h
    · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right (by linarith) h) (le_max_right _ _))
    · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right (by linarith) h) (le_max_left _ _))
  have halU : (2 - A) * sa ≤ (2 - lA) * ua := by
    have : 0 ≤ ua := le_trans hD4 ha2
    nlinarith [mul_le_mul_of_nonneg_left ha2 (by linarith : (0 : ℝ) ≤ 2 - A)]
  have halL : (2 - uA) * la ≤ (2 - A) * sa := by
    nlinarith [mul_le_mul_of_nonneg_left ha1 (by linarith : (0 : ℝ) ≤ 2 - A),
      mul_nonneg (by linarith : (0 : ℝ) ≤ uA - A) hsal]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [sbPos, QQ.le_iff p0 pbl, QQ.toR_ofInt] at h; push_cast at h; linarith
  · rw [sbNeg, QQ.le_iff pbh p0, QQ.toR_ofInt] at h; push_cast at h; linarith
  · simp only [beSmall, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [QQ.lt_iff p0 pBmin, QQ.toR_ofInt, QQ.toR_sub pLl pAh] at h1
    rw [QQ.le_iff (QQ.pos_mul pcmax (QQ.pos_max (QQ.pos_abs pbl) (QQ.pos_abs pbh))) pBmin, QQ.toR_mul,
      QQ.toR_max (QQ.pos_abs pbl) (QQ.pos_abs pbh), QQ.toR_abs pbl, QQ.toR_abs pbh, ecmax,
      QQ.toR_sub pLl pAh] at h2
    have hsb : |sb| ≤ max |lb| |ub| := by
      rw [abs_le]; constructor
      · have := neg_abs_le lb; have := le_max_left |lb| |ub|; linarith
      · have := le_abs_self ub; have := le_max_right |lb| |ub|; linarith
    rw [abs_mul, abs_of_nonneg hc0]
    calc (2 - B) * |sb| ≤ (2 - (lL - uA)) * max |lb| |ub| :=
          mul_le_mul (by linarith) hsb (abs_nonneg _) (by linarith)
      _ ≤ lL - uA := h2
      _ ≤ B := hBmin
  · rw [alSmall, QQ.le_iff palHi pAl, ealHi] at h; linarith
  · rw [tPos, tLo, QQ.le_iff p0 (QQ.pos_sub (QQ.pos_add pbeLo (QQ.pos_sub pLl (QQ.pos_mul p2 pAh))) palHi),
      QQ.toR_ofInt, QQ.toR_sub (QQ.pos_add pbeLo (QQ.pos_sub pLl (QQ.pos_mul p2 pAh))) palHi,
      QQ.toR_add pbeLo (QQ.pos_sub pLl (QQ.pos_mul p2 pAh)), QQ.toR_sub pLl (QQ.pos_mul p2 pAh), QQ.toR_mul,
      QQ.toR_ofInt, ebeLo, ealHi] at h
    push_cast at h; linarith
  · rw [tNeg, tHi, QQ.le_iff (QQ.pos_sub (QQ.pos_add pbeHi (QQ.pos_sub pLh (QQ.pos_mul p2 pAl))) palLo) p0,
      QQ.toR_ofInt, QQ.toR_sub (QQ.pos_add pbeHi (QQ.pos_sub pLh (QQ.pos_mul p2 pAl))) palLo,
      QQ.toR_add pbeHi (QQ.pos_sub pLh (QQ.pos_mul p2 pAl)), QQ.toR_sub pLh (QQ.pos_mul p2 pAl), QQ.toR_mul,
      QQ.toR_ofInt, ebeHi, ealLo] at h
    push_cast at h; linarith
  · rw [tpPos, tpLo, QQ.le_iff p0 (QQ.pos_add (QQ.pos_sub (QQ.pos_sub (QQ.pos_mul p2 pAl) pLh) palHi) pbeLo),
      QQ.toR_ofInt, QQ.toR_add (QQ.pos_sub (QQ.pos_sub (QQ.pos_mul p2 pAl) pLh) palHi) pbeLo,
      QQ.toR_sub (QQ.pos_sub (QQ.pos_mul p2 pAl) pLh) palHi, QQ.toR_sub (QQ.pos_mul p2 pAl) pLh, QQ.toR_mul,
      QQ.toR_ofInt, ebeLo, ealHi] at h
    push_cast at h; linarith
  · rw [tpNeg, tpHi, QQ.le_iff (QQ.pos_add (QQ.pos_sub (QQ.pos_sub (QQ.pos_mul p2 pAh) pLl) palLo) pbeHi) p0,
      QQ.toR_ofInt, QQ.toR_add (QQ.pos_sub (QQ.pos_sub (QQ.pos_mul p2 pAh) pLl) palLo) pbeHi,
      QQ.toR_sub (QQ.pos_sub (QQ.pos_mul p2 pAh) pLl) palLo, QQ.toR_sub (QQ.pos_mul p2 pAh) pLl, QQ.toR_mul,
      QQ.toR_ofInt, ebeHi, ealLo] at h
    push_cast at h; linarith

/-! ## A leaf -/

/-- The pieces of a statement: well shaped, and `κ (Φ - Nsel)` for the corresponding choice. -/
def PiecesOk (pcs : List T4) (κ : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ i10 j01 i1m i11, i10 < 4 → j01 < 2 → i1m < 2 → i11 < 2 →
    sh4 (pcs.getD (pidx i10 j01 i1m i11) []) ∧ ∀ L A sa sb,
      ev4 (pcs.getD (pidx i10 j01 i1m i11) []) L A sa sb =
        κ * (Φ L A sa sb - Nsel i10 (2 * j01) i1m i11 A (L - A) ((2 - A) * sa) ((2 - (L - A)) * sb))

/-- At every point of the box the bound holds. -/
def Good (st : Stmt) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) (b : DBox) : Prop :=
  ∀ L A sa sb, InBox st b L A sa sb → Dom L A sa →
    Nmax A (L - A) ((2 - A) * sa) ((2 - (L - A)) * sb) < Φ L A sa sb

theorem leafOk_sound {st : Stmt} (hst : st.Ok) {pcs : List T4} {κ : ℝ} (hκ : 0 < κ)
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ} (hpcs : PiecesOk pcs κ Φ) (b : DBox) (hb : leafOk st pcs b = true) :
    Good st Φ b := by
  intro L A sa sb hin hD
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := tests_sem hst b L A sa sb hin hD
  obtain ⟨hD1, hD2, hD3, hD4⟩ := hD
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ L - A := by linarith
  have hB2 : L - A ≤ 2 := by linarith
  have hAB : 2 - (L - A) ≤ A := by linarith
  obtain ⟨i10, h10, e10⟩ := mask10_sem A (L - A) ((2 - (L - A)) * sb) hA0 hD3 _ _ _
    (fun h => mul_nonneg (by linarith) (hs1 h)) (fun h => mul_nonpos_of_nonneg_of_nonpos (by linarith) (hs2 h)) hs3
  obtain ⟨j01, h01, e01⟩ := mask01_sem A (L - A) ((2 - A) * sa) (mul_nonneg (by linarith) hD4) hB0 hB2 _ hs4
  obtain ⟨i1m, h1m, e1m⟩ := mask1m_sem A (L - A) (A - (2 - A) * sa + (2 - (L - A)) * sb - (L - A)) hAB _ _
    hs7 hs8
  obtain ⟨i11, h11, e11⟩ := mask11_sem A (L - A) ((2 - (L - A)) * sb + (L - A) - A - (2 - A) * sa) hAB _ _
    hs5 hs6
  have hNeq : Nmax A (L - A) ((2 - A) * sa) ((2 - (L - A)) * sb) =
      Nsel i10 (2 * j01) i1m i11 A (L - A) ((2 - A) * sa) ((2 - (L - A)) * sb) := by
    unfold Nmax Nsel
    rw [max4_eq_of _ i10 (mask10_lt h10) e10, max4_eq_of _ (2 * j01) (by have := mask01_lt h01; omega) e01, e1m, e11]
  have hrel : pidx i10 j01 i1m i11 ∈ relevant st b := by
    simp only [relevant, List.mem_flatMap, List.mem_map]
    exact ⟨i10, h10, j01, h01, i1m, h1m, i11, h11, rfl⟩
  obtain ⟨hsh, hval⟩ := hpcs i10 j01 i1m i11 (mask10_lt h10) (mask01_lt h01) (mask1m_lt h1m) (mask11_lt h11)
  simp only [leafOk, List.all_eq_true, decide_eq_true_eq] at hb
  have hlb := hb _ hrel
  obtain ⟨hin1, hin2, hin3, hin4, hin5, hin6, hin7, hin8⟩ := hin
  obtain ⟨τ0, hτ0, e0⟩ := leafAff_cover st.axL hst.Ls hst.LQ b.kL b.jL L hin1 hin2
  obtain ⟨τ1, hτ1, e1⟩ := leafAff_cover st.axA hst.As hst.AQ b.kA b.jA A hin3 hin4
  obtain ⟨τ2, hτ2, e2⟩ := leafAff_cover st.axa hst.as hst.aQ b.ka b.ja sa hin5 hin6
  obtain ⟨τ3, hτ3, e3⟩ := leafAff_cover st.axb hst.bs hst.bQ b.kb b.jb sb hin7 hin8
  have hQ : ∀ (a : Aff) (k j : ℕ), 0 < a.Q → 0 < (leafAff a k j).Q := fun a k j h =>
    Nat.mul_pos h (Nat.two_pow_pos _)
  have hev := ev4_substAll (leafAff st.axL b.kL b.jL) (leafAff st.axA b.kA b.jA) (leafAff st.axa b.ka b.ja)
    (leafAff st.axb b.kb b.jb) (hQ _ b.kL b.jL hst.LQ) (hQ _ b.kA b.jA hst.AQ) (hQ _ b.ka b.ja hst.aQ)
    (hQ _ b.kb b.jb hst.bQ) _ hsh τ0 τ1 τ2 τ3
  rw [e0, e1, e2, e3] at hev
  have hlow := lowerB_le (substAll (leafAff st.axL b.kL b.jL) (leafAff st.axA b.kA b.jA) (leafAff st.axa b.ka b.ja)
    (leafAff st.axb b.kb b.jb) (pcs.getD (pidx i10 j01 i1m i11) [])) τ0 τ1 τ2 τ3 hτ0 hτ1 hτ2 hτ3
  have hpos : (0 : ℝ) < (lowerB (substAll (leafAff st.axL b.kL b.jL) (leafAff st.axA b.kA b.jA)
      (leafAff st.axa b.ka b.ja) (leafAff st.axb b.kb b.jb) (pcs.getD (pidx i10 j01 i1m i11) [])) : ℝ) := by
    exact_mod_cast hlb
  have hfac : (0 : ℝ) < ((leafAff st.axL b.kL b.jL).Q : ℝ) ^ 3 * ((leafAff st.axA b.kA b.jA).Q : ℝ) ^ 3 *
      ((leafAff st.axa b.ka b.ja).Q : ℝ) ^ 2 * ((leafAff st.axb b.kb b.jb).Q : ℝ) ^ 2 := by
    have := hQ _ b.kL b.jL hst.LQ; have := hQ _ b.kA b.jA hst.AQ
    have := hQ _ b.ka b.ja hst.aQ; have := hQ _ b.kb b.jb hst.bQ
    positivity
  have hP : 0 < ev4 (pcs.getD (pidx i10 j01 i1m i11) []) L A sa sb := by
    rw [hev] at hlow
    by_contra hcon
    have hcon := not_lt.mp hcon
    have : _ * ev4 (pcs.getD (pidx i10 j01 i1m i11) []) L A sa sb ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfac) hcon
    linarith
  rw [hval] at hP
  rw [hNeq]
  have := (mul_pos_iff_of_pos_left hκ).mp hP
  linarith

/-! ## The tree -/

theorem sideLo_two (a : Aff) (k j : ℕ) : (sideLo a (2 * k) (j + 1)).toR = (sideLo a k j).toR := by
  rw [sideLo_toR, sideLo_toR]
  have : (0 : ℝ) < 2 ^ j := by positivity
  rw [pow_succ]; push_cast
  rcases Nat.eq_zero_or_pos a.Q with h | h
  · simp [h]
  · have : (0 : ℝ) < a.Q := by exact_mod_cast h
    field_simp
theorem sideHi_two (a : Aff) (k j : ℕ) : (sideHi a (2 * k + 1) (j + 1)).toR = (sideHi a k j).toR := by
  rw [sideHi_toR, sideHi_toR]
  have : (0 : ℝ) < 2 ^ j := by positivity
  rw [pow_succ]; push_cast
  rcases Nat.eq_zero_or_pos a.Q with h | h
  · simp [h]
  · have : (0 : ℝ) < a.Q := by exact_mod_cast h
    field_simp
    ring_nf
theorem side_mid (a : Aff) (k j : ℕ) : (sideHi a (2 * k) (j + 1)).toR = (sideLo a (2 * k + 1) (j + 1)).toR := by
  rw [sideLo_toR, sideHi_toR]; push_cast; ring_nf

theorem half_cover (st : Stmt) (b : DBox) (v : ℕ) (L A sa sb : ℝ) (h : InBox st b L A sa sb) :
    InBox st (half b v 0) L A sa sb ∨ InBox st (half b v 1) L A sa sb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases v with _ | _ | _ | v
  · rcases le_total L (sideHi st.axL (2 * b.kL) (b.jL + 1)).toR with hm | hm
    · left
      refine ⟨?_, hm, h3, h4, h5, h6, h7, h8⟩
      simp only [half, Llo, Nat.add_zero]; rw [sideLo_two]; exact h1
    · right
      refine ⟨?_, ?_, h3, h4, h5, h6, h7, h8⟩
      · simp only [half, Llo]; rw [← side_mid]; exact hm
      · simp only [half, Lhi]; rw [sideHi_two]; exact h2
  · rcases le_total A (sideHi st.axA (2 * b.kA) (b.jA + 1)).toR with hm | hm
    · left
      refine ⟨h1, h2, ?_, hm, h5, h6, h7, h8⟩
      simp only [half, Alo, Nat.add_zero]; rw [sideLo_two]; exact h3
    · right
      refine ⟨h1, h2, ?_, ?_, h5, h6, h7, h8⟩
      · simp only [half, Alo]; rw [← side_mid]; exact hm
      · simp only [half, Ahi]; rw [sideHi_two]; exact h4
  · rcases le_total sa (sideHi st.axa (2 * b.ka) (b.ja + 1)).toR with hm | hm
    · left
      refine ⟨h1, h2, h3, h4, ?_, hm, h7, h8⟩
      simp only [half, salo, Nat.add_zero]; rw [sideLo_two]; exact h5
    · right
      refine ⟨h1, h2, h3, h4, ?_, ?_, h7, h8⟩
      · simp only [half, salo]; rw [← side_mid]; exact hm
      · simp only [half, sahi]; rw [sideHi_two]; exact h6
  · rcases le_total sb (sideHi st.axb (2 * b.kb) (b.jb + 1)).toR with hm | hm
    · left
      refine ⟨h1, h2, h3, h4, h5, h6, ?_, hm⟩
      simp only [half, sblo, Nat.add_zero]; rw [sideLo_two]; exact h7
    · right
      refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
      · simp only [half, sblo]; rw [← side_mid]; exact hm
      · simp only [half, sbhi]; rw [sideHi_two]; exact h8

theorem emptyOk_sound {st : Stmt} (hst : st.Ok) (b : DBox) (h : emptyOk st b = true) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    Good st Φ b := by
  intro L A sa sb hin hD
  exfalso
  have p2 := QQ.pos_ofInt 2
  rw [emptyOk, QQ.lt_iff (QQ.pos_mul p2 (sideHi_pos _ _ _ hst.AQ)) (sideLo_pos _ _ _ hst.LQ), QQ.toR_mul,
    QQ.toR_ofInt] at h
  obtain ⟨h1, _, _, h4, _⟩ := hin
  obtain ⟨_, hD2, _⟩ := hD
  simp only [Llo, Ahi] at h1 h4
  push_cast at h
  linarith

theorem run_sound {st : Stmt} (hst : st.Ok) {pcs : List T4} {κ : ℝ} (hκ : 0 < κ)
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ} (hpcs : PiecesOk pcs κ Φ) :
    ∀ (fuel : ℕ) (b : DBox) (toks rest : List ℕ) (ds : List DBox), run st pcs fuel b toks = some (rest, ds) →
      (∀ d ∈ ds, Good st Φ d) → Good st Φ b := by
  intro fuel
  induction fuel with
  | zero =>
    intro b toks rest ds h hds
    rcases toks with _ | ⟨t, toks⟩
    · simp [run] at h
    · simp only [run] at h
      split_ifs at h with h4 hl h5 he h6
      · exact leafOk_sound hst hκ hpcs b hl
      · exact emptyOk_sound hst b he Φ
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hds b (by rw [← h.2]; simp)
  | succ f ih =>
    intro b toks rest ds h hds
    rcases toks with _ | ⟨t, toks⟩
    · simp [run] at h
    · simp only [run] at h
      split_ifs at h with h4 hl h5 he h6 hlt
      · exact leafOk_sound hst hκ hpcs b hl
      · exact emptyOk_sound hst b he Φ
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hds b (by rw [← h.2]; simp)
      · cases h1 : run st pcs f (half b t 0) toks with
        | none => simp [h1] at h
        | some p =>
          obtain ⟨r, d1⟩ := p
          cases h2 : run st pcs f (half b t 1) r with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r2, d2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            have g1 := ih _ _ _ _ h1 (fun d hd => hds d (by rw [← h.2]; exact List.mem_append_left _ hd))
            have g2 := ih _ _ _ _ h2 (fun d hd => hds d (by rw [← h.2]; exact List.mem_append_right _ hd))
            intro L A sa sb hin hD
            rcases half_cover st b t L A sa sb hin with hh | hh
            · exact g1 L A sa sb hh hD
            · exact g2 L A sa sb hh hD

/-- A statement checked by a skeleton tree and its chunks. -/
theorem stmt_sound {st : Stmt} (hst : st.Ok) {pcs : List T4} {κ : ℝ} (hκ : 0 < κ)
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ} (hpcs : PiecesOk pcs κ Φ) (skel : List ℕ) (E : List (DBox × List ℕ))
    (h1 : checkTop st pcs rootBox skel (E.map Prod.fst) = true)
    (h2 : E.all (fun e => checkAt st pcs e.1 e.2) = true) : Good st Φ rootBox := by
  have hE : ∀ e ∈ E, Good st Φ e.1 := by
    intro e he
    have hc := List.all_eq_true.mp h2 e he
    simp only [checkAt] at hc
    split at hc
    · rename_i hr
      exact run_sound hst hκ hpcs 64 e.1 e.2 [] [] hr (by simp)
    · simp at hc
  simp only [checkTop] at h1
  split at h1
  · rename_i d hr
    have hd : d = E.map Prod.fst := by simpa using h1
    refine run_sound hst hκ hpcs 64 rootBox skel [] d hr ?_
    intro x hx
    rw [hd] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hE e he
  · simp at h1

end FreezeTag.PropG
