import FreezeTag.Circle

/-!
# Helper lemmas for `exists_octagon` (Proposition G, geometric part)

Coordinates: for norming functionals `fp, fm` of `u + v` and `u - v`, a point `x` has
coordinates `(fp x, fm x)`. `octA su sv` and `octB su sv` are the coordinates of the vertices
`V1, ..., V8` of the octagon `{|a| ≤ 1, |b| ≤ 1, |a + b| ≤ su, |a - b| ≤ sv}`, listed
counterclockwise, and `ptOf` is the point with given coordinates, written in the basis
`u + v, u - v`.

- `octagon_cover`: every point of the octagon lies in a triangle `(0, V_i, V_{i+1})`.
- `octagon_hull`, `octagon_supports`, `octagon_edges`, `direction_bounds`: steps 5-7 of
  `exists_octagon`; `octagon_core` (in `PropGGeomAuxCore`) puts them together.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag.Octagon

/-! ## The octagon in coordinates -/

/-- First coordinates of the vertices `V1, ..., V8`. -/
def octA (su sv : ℝ) : Fin 8 → ℝ := ![1, 1, su - 1, 1 - sv, -1, -1, 1 - su, sv - 1]

/-- Second coordinates of the vertices `V1, ..., V8`. -/
def octB (su sv : ℝ) : Fin 8 → ℝ := ![1 - sv, su - 1, 1, 1, sv - 1, 1 - su, -1, -1]

theorem octA_add_four (su sv : ℝ) (i : Fin 8) : octA su sv (i + 4) = -octA su sv i := by
  fin_cases i <;> simp [octA]

theorem octB_add_four (su sv : ℝ) (i : Fin 8) : octB su sv (i + 4) = -octB su sv i := by
  fin_cases i <;> simp [octB]

/-- A point `(a, b)` of the cone spanned by `P = (p1, p2)` and `Q = (q1, q2)` (in counterclockwise
order) on the inner side of a line `g = h` through `P` and `Q` (`h > 0`) is `s P + t Q` with
`s, t ≥ 0`, `s + t ≤ 1`. -/
theorem sector {p1 p2 q1 q2 g1 g2 h a b : ℝ} (hk : 0 < p1 * q2 - p2 * q1) (hP : 0 ≤ p1 * b - p2 * a)
    (hQ : q1 * b - q2 * a ≤ 0) (hgP : g1 * p1 + g2 * p2 = h) (hgQ : g1 * q1 + g2 * q2 = h)
    (hh : 0 < h)
    (hg : g1 * a + g2 * b ≤ h) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ a = s * p1 + t * q1 ∧ b = s * p2 + t * q2 := by
  have hk0 : p1 * q2 - p2 * q1 ≠ 0 := hk.ne'
  obtain ⟨s, t, hs, ht, ha, hb⟩ :
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ a = s * p1 + t * q1 ∧ b = s * p2 + t * q2 := by
    refine ⟨-(q1 * b - q2 * a) / (p1 * q2 - p2 * q1), (p1 * b - p2 * a) / (p1 * q2 - p2 * q1),
      div_nonneg (by linarith) hk.le, div_nonneg hP hk.le, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hk0]
      ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hk0]
      ring
  refine ⟨s, t, hs, ht, ?_, ha, hb⟩
  have hgx : g1 * a + g2 * b = s * (g1 * p1 + g2 * p2) + t * (g1 * q1 + g2 * q2) := by
    rw [ha, hb]
    ring
  rw [hgP, hgQ] at hgx
  have h' : (s + t) * h ≤ 1 * h := by linarith
  exact le_of_mul_le_mul_right h' hh

/-- The half of the octagon on the left of the ray through `V1` lies in the triangles
`(0, V_i, V_{i+1})`, `i = 1, ..., 4`. -/
theorem octagon_half {su sv a b : ℝ} (hsu0 : 0 < su) (hsu2 : su ≤ 2) (hsv0 : 0 < sv) (hsv2 : sv ≤ 2)
    (hl : 2 < su + sv) (ha : a ≤ 1) (hb : b ≤ 1) (hab : a + b ≤ su) (hba : b - a ≤ sv)
    (hc : 0 ≤ 1 * b - (1 - sv) * a) :
    ∃ i : Fin 8, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      a = s * octA su sv i + t * octA su sv (i + 1) ∧
      b = s * octB su sv i + t * octB su sv (i + 1) := by
  by_cases h2 : 1 * b - (su - 1) * a ≤ 0
  · obtain ⟨s, t, hs, ht, hst, e1, e2⟩ := sector (p1 := 1) (p2 := 1 - sv) (q1 := 1) (q2 := su - 1)
      (g1 := 1) (g2 := 0) (h := 1) (by linarith) hc h2 (by ring) (by ring) one_pos (by linarith)
    exact ⟨0, s, t, hs, ht, hst, by simpa [octA] using e1, by simpa [octB] using e2⟩
  rw [not_le] at h2
  by_cases h3 : (su - 1) * b - 1 * a ≤ 0
  · have hsu : su < 2 := by
      by_contra hcon
      have h22 : su = 2 := by linarith
      subst h22
      linarith
    obtain ⟨s, t, hs, ht, hst, e1, e2⟩ := sector (p1 := 1) (p2 := su - 1) (q1 := su - 1) (q2 := 1)
      (g1 := 1) (g2 := 1) (h := su) (by nlinarith) h2.le h3 (by ring) (by ring) hsu0 (by linarith)
    exact ⟨1, s, t, hs, ht, hst, by simpa [octA] using e1, by simpa [octB] using e2⟩
  rw [not_le] at h3
  by_cases h4 : (1 - sv) * b - 1 * a ≤ 0
  · obtain ⟨s, t, hs, ht, hst, e1, e2⟩ := sector (p1 := su - 1) (p2 := 1) (q1 := 1 - sv) (q2 := 1)
      (g1 := 0) (g2 := 1) (h := 1) (by linarith) h3.le h4 (by ring) (by ring) one_pos (by linarith)
    exact ⟨2, s, t, hs, ht, hst, by simpa [octA] using e1, by simpa [octB] using e2⟩
  rw [not_le] at h4
  have hsv : sv < 2 := by
    by_contra hcon
    have h22 : sv = 2 := by linarith
    subst h22
    linarith
  obtain ⟨s, t, hs, ht, hst, e1, e2⟩ := sector (p1 := 1 - sv) (p2 := 1) (q1 := -1) (q2 := sv - 1)
    (g1 := -1) (g2 := 1) (h := sv) (by nlinarith) h4.le (by linarith) (by ring) (by ring) hsv0
    (by linarith)
  exact ⟨3, s, t, hs, ht, hst, by simpa [octA] using e1, by simpa [octB] using e2⟩

/-- Every point of the octagon lies in one of the triangles `(0, V_i, V_{i+1})`. -/
theorem octagon_cover {su sv a b : ℝ} (hsu0 : 0 < su) (hsu2 : su ≤ 2) (hsv0 : 0 < sv)
    (hsv2 : sv ≤ 2)
    (hl : 2 < su + sv) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a + b| ≤ su) (hba : |a - b| ≤ sv) :
    ∃ i : Fin 8, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      a = s * octA su sv i + t * octA su sv (i + 1) ∧
      b = s * octB su sv i + t * octB su sv (i + 1) := by
  rw [abs_le] at ha hb hab hba
  by_cases hc : 0 ≤ 1 * b - (1 - sv) * a
  · exact octagon_half hsu0 hsu2 hsv0 hsv2 hl ha.2 hb.2 hab.2 (by linarith) hc
  · rw [not_le] at hc
    obtain ⟨i, s, t, hs, ht, hst, e1, e2⟩ := octagon_half (a := -a) (b := -b) hsu0 hsu2 hsv0 hsv2 hl
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hi : i + 4 + 1 = i + 1 + 4 := add_right_comm i 4 1
    refine ⟨i + 4, s, t, hs, ht, hst, ?_, ?_⟩
    · rw [hi, octA_add_four, octA_add_four]
      linarith
    · rw [hi, octB_add_four, octB_add_four]
      linarith

/-- Cramer's rule for a system with nonzero determinant and zero right-hand side. -/
theorem coeffs_eq_zero {A B al be s t : ℝ} (hD : A * B - al * be ≠ 0) (h1 : s * A + t * al = 0)
    (h2 : s * be + t * B = 0) : s = 0 ∧ t = 0 := by
  constructor
  · have h : s * (A * B - al * be) = 0 := by linear_combination B * h1 - al * h2
    exact (mul_eq_zero.mp h).resolve_right hD
  · have h : t * (A * B - al * be) = 0 := by linear_combination A * h2 - be * h1
    exact (mul_eq_zero.mp h).resolve_right hD

theorem le_min_div {w n1 n2 D : ℝ} (hD : 0 < D) (h1 : w ≤ n1 / D) (h2 : w ≤ n2 / D) :
    w ≤ min n1 n2 / D := by
  rw [le_div_iff₀ hD] at h1 h2 ⊢
  exact le_min h1 h2

/-! ## Vectors -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem abs_apply_le {f : V →L[ℝ] ℝ} (hf : ‖f‖ = 1) (y : V) : |f y| ≤ ‖y‖ := by
  have h := f.le_opNorm y
  rwa [hf, one_mul, Real.norm_eq_abs] at h

/-- `‖λ p + μ q‖ ≤ |λ| + |μ|` for `p, q` in the unit ball. -/
theorem norm_combo_le {p q : V} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {D : ℝ} (hD : 0 < D) (l m : ℝ) :
    ‖(l / D) • p + (m / D) • q‖ ≤ (|l| + |m|) / D := by
  calc ‖(l / D) • p + (m / D) • q‖ ≤ ‖(l / D) • p‖ + ‖(m / D) • q‖ := norm_add_le _ _
    _ = |l| / D * ‖p‖ + |m| / D * ‖q‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
          abs_of_pos hD]
    _ ≤ |l| / D * 1 + |m| / D * 1 := by gcongr
    _ = (|l| + |m|) / D := by ring

/-- A convex set containing `0`, `P` and `Q` contains the triangle `(0, P, Q)`. -/
theorem tri_mem {S : Set V} (hS : Convex ℝ S) (h0 : (0 : V) ∈ S) {P Q : V} (hP : P ∈ S) (hQ : Q ∈ S)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) : s • P + t • Q ∈ S := by
  have h := hS.sum_mem (t := Finset.univ) (w := ![s, t, 1 - s - t]) (z := ![P, Q, 0])
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three])
    (by intro i _; fin_cases i <;> simp [hP, hQ, h0])
  simpa [Fin.sum_univ_three] using h

/-- A nonzero combination `c1 fp + c2 fm` that is maximal on the vertices at `q i` and
`q (i + 1)` gives a supporting line through the edge `q i q (i + 1)`. -/
theorem support_of_coeffs (fp fm : V →L[ℝ] ℝ) (q : Fin 8 → V) (xa xb : Fin 8 → ℝ)
    (hqa : ∀ j, fp (q j) = xa j) (hqb : ∀ j, fm (q j) = xb j) (i : Fin 8) (c1 c2 : ℝ)
    (hpos : 0 < c1 * xa i + c2 * xb i)
    (hedge : c1 * xa (i + 1) + c2 * xb (i + 1) = c1 * xa i + c2 * xb i)
    (hall : ∀ j, c1 * xa j + c2 * xb j ≤ c1 * xa i + c2 * xb i) :
    ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ f (q (i + 1)) = f (q i) ∧ ∀ j, f (q j) ≤ f (q i) := by
  have hval : ∀ j, (c1 • fp + c2 • fm) (q j) = c1 * xa j + c2 * xb j := by
    intro j
    simp [hqa, hqb]
  refine ⟨c1 • fp + c2 • fm, ?_, by rw [hval, hval, hedge],
    fun j => by rw [hval, hval]; exact hall j⟩
  intro h0
  have h := hval i
  rw [h0, zero_apply] at h
  linarith

/-- The point with coordinates `(a, b)` for functionals taking the values `A, be` at `P` and
`al, B` at `M` (`D = A * B - al * be`). -/
def ptOf (P M : V) (A B al be D a b : ℝ) : V :=
  ((a * B - b * al) / D) • P + ((A * b - be * a) / D) • M

/-- If the coordinates of `w` are those of `λ p + μ q` (`λ = l / D`, `μ = m / D`) for `p, q` in
the unit ball, then `‖w‖ ≤ |λ| + |μ|`. -/
theorem norm_le_of_coords (fp fm : V →L[ℝ] ℝ) (hext : ∀ x y : V, fp x = fp y → fm x = fm y → x = y)
    {w p q : V} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) {D : ℝ} (hD : 0 < D) (l m : ℝ)
    (ha : fp w = l / D * fp p + m / D * fp q) (hb : fm w = l / D * fm p + m / D * fm q) :
    ‖w‖ ≤ (|l| + |m|) / D := by
  have h : w = (l / D) • p + (m / D) • q := hext _ _ (by simp [ha]) (by simp [hb])
  rw [h]
  exact norm_combo_le hp hq hD l m

/-- The unit ball lies in the convex hull of the vertices of the octagon. -/
theorem octagon_hull (fp fm : V →L[ℝ] ℝ) (hext : ∀ x y : V, fp x = fp y → fm x = fm y → x = y)
    {su sv : ℝ} (hsu0 : 0 < su) (hsu2 : su ≤ 2) (hsv0 : 0 < sv) (hsv2 : sv ≤ 2) (hl : 2 < su + sv)
    (q : Fin 8 → V) (hqa : ∀ i, fp (q i) = octA su sv i) (hqb : ∀ i, fm (q i) = octB su sv i)
    (h1 : ∀ x : V, ‖x‖ ≤ 1 → |fp x| ≤ 1) (h2 : ∀ x : V, ‖x‖ ≤ 1 → |fm x| ≤ 1)
    (h3 : ∀ x : V, ‖x‖ ≤ 1 → fp x + fm x ≤ su) (h4 : ∀ x : V, ‖x‖ ≤ 1 → fp x - fm x ≤ sv) :
    Metric.closedBall (0 : V) 1 ⊆ convexHull ℝ (Set.range q) := by
  have hmemq : ∀ i, q i ∈ convexHull ℝ (Set.range q) :=
    fun i => subset_convexHull ℝ _ (Set.mem_range_self i)
  have h0 : (0 : V) ∈ convexHull ℝ (Set.range q) := by
    have h : (0 : V) = (1 / 2 : ℝ) • q 0 + (1 / 2 : ℝ) • q 4 := by
      apply hext
      · simp [hqa, octA]
      · simp [hqb, octB]
        ring
    rw [h]
    exact convex_convexHull ℝ _ (hmemq 0) (hmemq 4) (by norm_num) (by norm_num) (by norm_num)
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have hnx : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  have c1 := h3 x hx
  have c2 := h3 (-x) hnx
  have c3 := h4 x hx
  have c4 := h4 (-x) hnx
  rw [map_neg, map_neg] at c2 c4
  obtain ⟨i, s, t, hs, ht, hst, ha, hb⟩ := octagon_cover hsu0 hsu2 hsv0 hsv2 hl (h1 x hx) (h2 x hx)
    (abs_le.mpr ⟨by linarith, c1⟩) (abs_le.mpr ⟨by linarith, c3⟩)
  have hx' : x = s • q i + t • q (i + 1) := by
    apply hext
    · rw [ha, map_add, map_smul, map_smul, hqa, hqa, smul_eq_mul, smul_eq_mul]
    · rw [hb, map_add, map_smul, map_smul, hqb, hqb, smul_eq_mul, smul_eq_mul]
  rw [hx']
  exact tri_mem (convex_convexHull ℝ _) h0 (hmemq i) (hmemq (i + 1)) hs ht hst

/-- Every edge of the octagon lies on a supporting line of all the vertices: `a = ±1`, `b = ±1`,
`a + b = ±su`, `a - b = ±sv`. -/
theorem octagon_supports (fp fm : V →L[ℝ] ℝ) {su sv : ℝ} (hsu0 : 0 < su) (hsu2 : su ≤ 2)
    (hsv0 : 0 < sv) (hsv2 : sv ≤ 2) (hl : 2 < su + sv) (q : Fin 8 → V)
    (hqa : ∀ i, fp (q i) = octA su sv i) (hqb : ∀ i, fm (q i) = octB su sv i) :
    ∀ i : Fin 8, ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ f (q (i + 1)) = f (q i) ∧ ∀ j, f (q j) ≤ f (q i) := by
  intro i
  fin_cases i
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ 1 0 (by simp [octA, octB])
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ 1 1 (by simp [octA, octB]; linarith)
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ 0 1 (by simp [octA, octB])
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ (-1) 1 (by simp [octA, octB]; linarith)
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ (-1) 0 (by simp [octA, octB])
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ (-1) (-1) (by simp [octA, octB]; linarith)
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ 0 (-1) (by simp [octA, octB])
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)
  · exact support_of_coeffs fp fm q _ _ hqa hqb _ 1 (-1) (by simp [octA, octB]; linarith)
      (by simp [octA, octB]) (fun j => by fin_cases j <;> simp [octA, octB] <;> linarith)

/-- The edges of the octagon are `ℓ (0, 1)`, `(2 - su) (-1, 1)`, `ℓ (-1, 0)`, `(2 - sv) (-1, -1)`
and their negatives (`ℓ = su + sv - 2`), so its perimeter is
`2 (ℓ ‖w10‖ + ℓ ‖w01‖ + (2 - su) ‖w1m‖ + (2 - sv) ‖w11‖)`. -/
theorem octagon_edges (fp fm : V →L[ℝ] ℝ) (hext : ∀ x y : V, fp x = fp y → fm x = fm y → x = y)
    {su sv : ℝ} (hsu2 : su ≤ 2) (hsv2 : sv ≤ 2) (hl : 2 < su + sv) (q : Fin 8 → V)
    (hqa : ∀ i, fp (q i) = octA su sv i) (hqb : ∀ i, fm (q i) = octB su sv i) {w10 w01 w11 w1m : V}
    (hw10a : fp w10 = 1) (hw10b : fm w10 = 0) (hw01a : fp w01 = 0) (hw01b : fm w01 = 1)
    (hw11a : fp w11 = 1) (hw11b : fm w11 = 1) (hw1ma : fp w1m = 1) (hw1mb : fm w1m = -1) :
    ∑ i, ‖q (i + 1) - q i‖ = 2 * ((su + sv - 2) * ‖w10‖ + (su + sv - 2) * ‖w01‖ +
      (2 - su) * ‖w1m‖ + (2 - sv) * ‖w11‖) := by
  have he0 : q (0 + 1) - q 0 = (su + sv - 2) • w01 := by
    apply hext <;> simp [hqa, hqb, hw01a, hw01b, octA, octB]
    linarith
  have he1 : q (1 + 1) - q 1 = (su - 2) • w1m := by
    apply hext <;> simp [hqa, hqb, hw1ma, hw1mb, octA, octB] <;> linarith
  have he2 : q (2 + 1) - q 2 = (2 - su - sv) • w10 := by
    apply hext <;> simp [hqa, hqb, hw10a, hw10b, octA, octB]
    linarith
  have he3 : q (3 + 1) - q 3 = (sv - 2) • w11 := by
    apply hext <;> simp [hqa, hqb, hw11a, hw11b, octA, octB] <;> linarith
  have he4 : q (4 + 1) - q 4 = (2 - su - sv) • w01 := by
    apply hext <;> simp [hqa, hqb, hw01a, hw01b, octA, octB]
    linarith
  have he5 : q (5 + 1) - q 5 = (2 - su) • w1m := by
    apply hext <;> simp [hqa, hqb, hw1ma, hw1mb, octA, octB] <;> linarith
  have he6 : q (6 + 1) - q 6 = (su + sv - 2) • w10 := by
    apply hext <;> simp [hqa, hqb, hw10a, hw10b, octA, octB]
    linarith
  have he7 : q (7 + 1) - q 7 = (2 - sv) • w11 := by
    apply hext <;> simp [hqa, hqb, hw11a, hw11b, octA, octB] <;> linarith
  rw [Fin.sum_univ_eight, he0, he1, he2, he3, he4, he5, he6, he7]
  simp only [norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ su + sv - 2), abs_of_nonpos (by linarith : su - 2 ≤ 0),
    abs_of_nonpos (by linarith : 2 - su - sv ≤ 0), abs_of_nonpos (by linarith : sv - 2 ≤ 0),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - su), abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - sv)]
  ring

/-- Step 7: the bounds on the norms of the four side directions, from two representations each. -/
theorem direction_bounds (fp fm : V →L[ℝ] ℝ) (hext : ∀ x y : V, fp x = fp y → fm x = fm y → x = y)
    {u v p3 p4 w10 w01 w11 w1m : V} {A B al be D : ℝ}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hp3 : ‖p3‖ ≤ 1) (hp4 : ‖p4‖ ≤ 1)
    (hA0 : 0 < A) (hB0 : 0 < B) (hD : 0 < D) (hDdef : A * B - al * be = D)
    (hAbe : 0 < A - be) (hApbe : 0 < A + be) (hBal : 0 < B - al) (hBpal : 0 < B + al)
    (hpu : fp u = (A + al) / 2) (hpv : fp v = (A - al) / 2) (hmu : fm u = (be + B) / 2)
    (hmv : fm v = (be - B) / 2) (hp3a : fp p3 = 1) (hp3b : fm p3 = be / A) (hp4a : fp p4 = al / B)
    (hp4b : fm p4 = 1)
    (hw10a : fp w10 = 1) (hw10b : fm w10 = 0) (hw01a : fp w01 = 0) (hw01b : fm w01 = 1)
    (hw11a : fp w11 = 1) (hw11b : fm w11 = 1) (hw1ma : fp w1m = 1) (hw1mb : fm w1m = -1) :
    ‖w10‖ ≤ min (2 * |be| + A * |B - be|) (2 * |be| + A * |B + be|) / D ∧
    ‖w01‖ ≤ min (2 * |al| + B * |A - al|) (2 * |al| + B * |A + al|) / D ∧
    ‖w1m‖ ≤ min (2 * (A + be) + A * |A - al + be - B|) (2 * (B + al) + B * |A - al + be - B|) / D ∧
    ‖w11‖ ≤
      min (2 * (A - be) + A * |be + B - A - al|) (2 * (B - al) + B * |be + B - A - al|) / D := by
  have hD0 : D ≠ 0 := hD.ne'
  have hA0' : A ≠ 0 := hA0.ne'
  have hB0' : B ≠ 0 := hB0.ne'
  have hvn : ‖-v‖ ≤ 1 := by rwa [norm_neg]
  have hp4n : ‖-p4‖ ≤ 1 := by rwa [norm_neg]
  have hnva : fp (-v) = -((A - al) / 2) := by rw [map_neg, hpv]
  have hnvb : fm (-v) = -((be - B) / 2) := by rw [map_neg, hmv]
  have hnp4a : fp (-p4) = -(al / B) := by rw [map_neg, hp4a]
  have hnp4b : fm (-p4) = -1 := by rw [map_neg, hp4b]
  refine ⟨le_min_div hD ?_ ?_, le_min_div hD ?_ ?_, le_min_div hD ?_ ?_, le_min_div hD ?_ ?_⟩
  · calc ‖w10‖ ≤ (|2 * be| + |A * (B - be)|) / D :=
          norm_le_of_coords fp fm hext hv hp3 hD _ _
            (by rw [hw10a, hpv, hp3a]; field_simp; rw [← hDdef]; ring)
            (by rw [hw10b, hmv, hp3b]; field_simp; ring)
      _ = (2 * |be| + A * |B - be|) / D := by rw [abs_mul, abs_mul, abs_two, abs_of_pos hA0]
  · calc ‖w10‖ ≤ (|-(2 * be)| + |A * (B + be)|) / D :=
          norm_le_of_coords fp fm hext hu hp3 hD _ _
            (by rw [hw10a, hpu, hp3a]; field_simp; rw [← hDdef]; ring)
            (by rw [hw10b, hmu, hp3b]; field_simp; ring)
      _ = (2 * |be| + A * |B + be|) / D := by
          rw [abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos hA0]
  · calc ‖w01‖ ≤ (|2 * al| + |B * (A - al)|) / D :=
          norm_le_of_coords fp fm hext hvn hp4 hD _ _
            (by rw [hw01a, hnva, hp4a]; field_simp; ring)
            (by rw [hw01b, hnvb, hp4b]; field_simp; rw [← hDdef]; ring)
      _ = (2 * |al| + B * |A - al|) / D := by rw [abs_mul, abs_mul, abs_two, abs_of_pos hB0]
  · calc ‖w01‖ ≤ (|-(2 * al)| + |B * (A + al)|) / D :=
          norm_le_of_coords fp fm hext hu hp4 hD _ _
            (by rw [hw01a, hpu, hp4a]; field_simp; ring)
            (by rw [hw01b, hmu, hp4b]; field_simp; rw [← hDdef]; ring)
      _ = (2 * |al| + B * |A + al|) / D := by
          rw [abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos hB0]
  · calc ‖w1m‖ ≤ (|2 * (A + be)| + |-(A * (A - al + be - B))|) / D :=
          norm_le_of_coords fp fm hext hv hp3 hD _ _
            (by rw [hw1ma, hpv, hp3a]; field_simp; rw [← hDdef]; ring)
            (by rw [hw1mb, hmv, hp3b]; field_simp; rw [← hDdef]; ring)
      _ = (2 * (A + be) + A * |A - al + be - B|) / D := by
          rw [abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos hA0, abs_of_pos hApbe]
  · calc ‖w1m‖ ≤ (|2 * (B + al)| + |B * (A - al + be - B)|) / D :=
          norm_le_of_coords fp fm hext hv hp4n hD _ _
            (by rw [hw1ma, hpv, hnp4a]; field_simp; rw [← hDdef]; ring)
            (by rw [hw1mb, hmv, hnp4b]; field_simp; rw [← hDdef]; ring)
      _ = (2 * (B + al) + B * |A - al + be - B|) / D := by
          rw [abs_mul, abs_mul, abs_two, abs_of_pos hB0, abs_of_pos hBpal]
  · calc ‖w11‖ ≤ (|2 * (A - be)| + |A * (be + B - A - al)|) / D :=
          norm_le_of_coords fp fm hext hu hp3 hD _ _
            (by rw [hw11a, hpu, hp3a]; field_simp; rw [← hDdef]; ring)
            (by rw [hw11b, hmu, hp3b]; field_simp; rw [← hDdef]; ring)
      _ = (2 * (A - be) + A * |be + B - A - al|) / D := by
          rw [abs_mul, abs_mul, abs_two, abs_of_pos hA0, abs_of_pos hAbe]
  · calc ‖w11‖ ≤ (|2 * (B - al)| + |-(B * (be + B - A - al))|) / D :=
          norm_le_of_coords fp fm hext hu hp4 hD _ _
            (by rw [hw11a, hpu, hp4a]; field_simp; rw [← hDdef]; ring)
            (by rw [hw11b, hmu, hp4b]; field_simp; rw [← hDdef]; ring)
      _ = (2 * (B - al) + B * |be + B - A - al|) / D := by
          rw [abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos hB0, abs_of_pos hBal]

/-- The maximum of `‖u + v‖ + ‖u - v‖` over the unit ball is attained. -/
theorem exists_extremal_pair [FiniteDimensional ℝ V] :
    ∃ u v : V, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖u + v‖ + ‖u - v‖ = bigLambda V := by
  have hK : IsCompact (Metric.closedBall (0 : V) 1 ×ˢ Metric.closedBall (0 : V) 1) :=
    (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  have hne : (Metric.closedBall (0 : V) 1 ×ˢ Metric.closedBall (0 : V) 1).Nonempty :=
    ⟨(0, 0), by simp⟩
  have hcont : ContinuousOn (fun p : V × V => ‖p.1 + p.2‖ + ‖p.1 - p.2‖)
      (Metric.closedBall (0 : V) 1 ×ˢ Metric.closedBall (0 : V) 1) := by
    fun_prop
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hmax⟩ := hK.exists_isMaxOn hne hcont
  rw [mem_closedBall_zero_iff] at hu hv
  refine ⟨u, v, hu, hv, le_antisymm (le_bigLambda hu hv) ?_⟩
  refine csSup_le ⟨_, 0, 0, by simp, by simp, rfl⟩ ?_
  rintro r ⟨u', v', hu', hv', rfl⟩
  exact isMaxOn_iff.mp hmax (u', v')
    ⟨mem_closedBall_zero_iff.mpr hu', mem_closedBall_zero_iff.mpr hv'⟩

end FreezeTag.Octagon
