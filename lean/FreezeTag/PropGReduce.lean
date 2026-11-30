import FreezeTag.PropGLeaf
import FreezeTag.PropGPoly

/-!
# From the checked pieces to the octagon bound

* `base_*`: the 14 base coefficient lists of `PropGPoly.lean` are the polynomials `4 L D`, `4 D`, `4 (L - 2) o10`,
  `4 (L - 2) o01`, `4 (2 - su)(2(A + be) + o1m)`, `4 (2 - sv)(2(A - be) + o11)` in the search coordinates
  `B = L - A`, `al = (2 - A) sa`, `be = (2 - B) sb`; `piecesOk_of`: so are the pieces `mkPieces base c1 c0 cN`.
* `octB_eq`: on `Pi`, the octagon bound (`octB`, the expression of `octagonBound` in `PropGAlg.lean`) is
  `Nmax / D`: in each direction the smaller of the two pair values is the maximum of the forms.
* `octB_neg`, `octB_swap`: the bound is invariant under `(al, be) ↦ (-al, -be)` and `(A, B, al, be) ↦ (B, A, be, al)`.
* `bound_of_good`: a checked statement gives `octB < ℓ (A + B)` on `Pi` with `A + B` in the range of `L`.
-/

namespace FreezeTag.PropG

/-! ## Trimming does not change a polynomial -/

theorem evalL_append {α : Type} (E : α → ℝ) :
    ∀ (l s : List α) (x : ℝ), evalL E (l ++ s) x = evalL E l x + x ^ l.length * evalL E s x
  | [], s, x => by simp
  | a :: as, s, x => by
    simp only [List.cons_append, evalL_cons, evalL_append E as s x, List.length_cons, pow_succ]; ring

theorem evalL_zero {α : Type} (E : α → ℝ) : ∀ (s : List α), (∀ z ∈ s, E z = 0) → ∀ x, evalL E s x = 0
  | [], _, x => rfl
  | a :: as, h, x => by
    simp only [evalL_cons, h a (by simp), evalL_zero E as (fun z hz => h z (by simp [hz])) x]; ring

theorem evalL_trimR {α : Type} (E : α → ℝ) (p : α → Bool) (l : List α) (h : ∀ z ∈ l, p z = true → E z = 0)
    (x : ℝ) : evalL E (l.reverse.dropWhile p).reverse x = evalL E l x := by
  have hl : l = (l.reverse.dropWhile p).reverse ++ (l.reverse.takeWhile p).reverse := by
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  conv_rhs => rw [hl]
  rw [evalL_append, evalL_zero E (l.reverse.takeWhile p).reverse (fun z hz => h z ?_ ?_) x]
  · ring
  · exact List.mem_reverse.mp ((List.takeWhile_sublist _).subset (List.mem_reverse.mp hz))
  · exact List.mem_takeWhile_imp (List.mem_reverse.mp hz)

theorem evalL_congr {α : Type} (E E' : α → ℝ) (l : List α) (h : ∀ a ∈ l, E a = E' a) (x : ℝ) :
    evalL E l x = evalL E' l x := by
  have := evalL_congr_mul E E' 1 l (fun a ha => by rw [h a ha, one_mul]) x
  rw [this, one_mul]

theorem ev1_trim (c : T1) (x3 : ℝ) : ev1 (trim1 c) x3 = ev1 c x3 := by
  unfold ev1 trim1
  exact evalL_trimR _ _ c (fun z _ hz => by simp at hz; simp [hz]) x3
theorem ev2_trim (b : T2) (x2 x3 : ℝ) : ev2 (trim2 b) x2 x3 = ev2 b x2 x3 := by
  unfold ev2 trim2
  rw [evalL_trimR _ _ _ (fun z _ hz => by simp at hz; simp [hz, ev1]) x2, evalL_map]
  exact evalL_congr _ _ b (fun a _ => ev1_trim a x3) x2
theorem ev3_trim (a : T3) (x1 x2 x3 : ℝ) : ev3 (trim3 a) x1 x2 x3 = ev3 a x1 x2 x3 := by
  unfold ev3 trim3
  rw [evalL_trimR _ _ _ (fun z _ hz => by simp at hz; simp [hz, ev2]) x1, evalL_map]
  exact evalL_congr _ _ a (fun b _ => ev2_trim b x2 x3) x1
theorem ev4_trim (T : T4) (x0 x1 x2 x3 : ℝ) : ev4 (trim4 T) x0 x1 x2 x3 = ev4 T x0 x1 x2 x3 := by
  unfold ev4 trim4
  rw [evalL_trimR _ _ _ (fun z _ hz => by simp at hz; simp [hz, ev3]) x0, evalL_map]
  exact evalL_congr _ _ T (fun a _ => ev3_trim a x1 x2 x3) x0

/-! ## The base polynomials -/

/-- `D = A B - al be` in the search coordinates. -/
def DX (L A sa sb : ℝ) : ℝ := A * (L - A) - ((2 - A) * sa) * ((2 - (L - A)) * sb)

theorem base_LD (L A sa sb : ℝ) : ev4 base.LD L A sa sb = 4 * (L * DX L A sa sb) := by
  simp [base, ev4, ev3, ev2, ev1, evalL, DX]; ring

theorem base_D (L A sa sb : ℝ) : ev4 base.D L A sa sb = 4 * DX L A sa sb := by
  simp [base, ev4, ev3, ev2, ev1, evalL, DX]; ring

theorem base_f10 (i : ℕ) (hi : i < 4) (L A sa sb : ℝ) :
    ev4 (base.f10.getD i []) L A sa sb = 4 * ((L - 2) * o10 i A (L - A) ((2 - (L - A)) * sb)) := by
  interval_cases i <;> simp [base, ev4, ev3, ev2, ev1, evalL, o10] <;> ring

theorem base_f01 (i : ℕ) (hi : i < 4) (L A sa sb : ℝ) :
    ev4 (base.f01.getD i []) L A sa sb = 4 * ((L - 2) * o10 i (L - A) A ((2 - A) * sa)) := by
  interval_cases i <;> simp [base, ev4, ev3, ev2, ev1, evalL, o10] <;> ring

theorem base_f1m (i : ℕ) (hi : i < 2) (L A sa sb : ℝ) :
    ev4 (base.f1m.getD i []) L A sa sb =
      4 * ((2 - (A + (L - A) + (2 - A) * sa + (2 - (L - A)) * sb) / 2) *
        (2 * (A + (2 - (L - A)) * sb) +
          o1m i A (L - A) (A - (2 - A) * sa + (2 - (L - A)) * sb - (L - A)))) := by
  interval_cases i <;> simp [base, ev4, ev3, ev2, ev1, evalL, o1m] <;> ring

theorem base_f11 (i : ℕ) (hi : i < 2) (L A sa sb : ℝ) :
    ev4 (base.f11.getD i []) L A sa sb =
      4 * ((2 - (A + (L - A) - (2 - A) * sa - (2 - (L - A)) * sb) / 2) *
        (2 * (A - (2 - (L - A)) * sb) +
          o11 i A (L - A) ((2 - (L - A)) * sb + (L - A) - A - (2 - A) * sa))) := by
  interval_cases i <;> simp [base, ev4, ev3, ev2, ev1, evalL, o11] <;> ring

theorem piecesOk_of (c1 c0 cN : ℤ) (hcN : 0 < cN) (pcs : List T4) (hp : pcs = mkPieces base c1 c0 cN)
    (hsh : pcs.all shapeOk = true) :
    PiecesOk pcs (4 * cN) (fun L A sa sb => ((c1 * L + c0) / cN) * DX L A sa sb) := by
  intro i10 j01 i1m i11 h10 h01 h1m h11
  have hk : pidx i10 j01 i1m i11 < 32 := by unfold pidx; omega
  have hlen : pcs.length = 32 := by rw [hp]; simp [mkPieces]
  have hget : pcs.getD (pidx i10 j01 i1m i11) [] = pcs[pidx i10 j01 i1m i11]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : pidx i10 j01 i1m i11 < pcs.length)]
  constructor
  · rw [hget]
    exact sh4_of_shapeOk (List.all_eq_true.mp hsh _ (List.getElem_mem _))
  · intro L A sa sb
    have hm : pcs.getD (pidx i10 j01 i1m i11) [] = mkPiece base c1 c0 cN (pidx i10 j01 i1m i11) := by
      rw [hget]; simp only [hp, mkPieces, List.getElem_map, List.getElem_range]
    rw [hm]
    have e11 : pidx i10 j01 i1m i11 % 2 = i11 := by unfold pidx; omega
    have e1m : pidx i10 j01 i1m i11 / 2 % 2 = i1m := by unfold pidx; omega
    have e01 : pidx i10 j01 i1m i11 / 4 % 2 = j01 := by unfold pidx; omega
    have e10 : pidx i10 j01 i1m i11 / 8 = i10 := by unfold pidx; omega
    simp only [mkPiece, e11, e1m, e01, e10, ev4_trim, ev4_add, ev4_smul, base_LD, base_D,
      base_f10 i10 h10, base_f01 (2 * j01) (by omega), base_f1m i1m h1m, base_f11 i11 h11]
    have hc : (cN : ℝ) ≠ 0 := by exact_mod_cast hcN.ne'
    unfold Nsel
    push_cast
    field_simp
    ring

/-! ## The octagon bound on `Pi` -/

/-- The expression of `octagonBound` (`FreezeTag/PropGAlg.lean`). -/
noncomputable def octB (A B al be : ℝ) : ℝ :=
  let lam := A + B
  let su := (lam + al + be) / 2
  let sv := (lam - al - be) / 2
  let D := A * B - al * be
  let t := be + B - A - al
  let t' := A - al + be - B
  (lam - 2) * (min (2 * |be| + A * |B - be|) (2 * |be| + A * |B + be|) / D +
      min (2 * |al| + B * |A - al|) (2 * |al| + B * |A + al|) / D) +
    (2 - su) * (min (2 * (A + be) + A * |t'|) (2 * (B + al) + B * |t'|) / D) +
    (2 - sv) * (min (2 * (A - be) + A * |t|) (2 * (B - al) + B * |t|) / D)

/-- The parameter set `Pi` (`InPi` of `FreezeTag/PropGAlg.lean`). -/
def inPi (A B al be : ℝ) : Prop :=
  A ≤ 2 ∧ B ≤ 2 ∧ (28284271 : ℝ) / 10000000 ≤ A + B ∧ |al| ≤ 2 - A ∧ |be| ≤ 2 - B

theorem min10 (A B be : ℝ) (hA : 0 ≤ A) (hA2 : A ≤ 2) (hB : 0 ≤ B) :
    min (2 * |be| + A * |B - be|) (2 * |be| + A * |B + be|) = max4 (fun i => o10 i A B be) := by
  rcases le_total 0 be with hbe | hbe
  · rw [abs_of_nonneg hbe, abs_of_nonneg (by linarith : 0 ≤ B + be)]
    rcases le_total be B with hbB | hbB
    · rw [abs_of_nonneg (by linarith : 0 ≤ B - be), min_eq_left (by nlinarith [mul_nonneg hA hbe]),
        max4_eq_of _ 0 (by norm_num) ?_]
      · simp [o10]; ring
      · intro k hk
        interval_cases k <;> simp [o10] <;>
          nlinarith [mul_nonneg (sub_nonneg.mpr hA2) hbe, mul_nonneg hA (sub_nonneg.mpr hbB), mul_nonneg hA hbe,
            mul_nonneg hA hB]
    · rw [abs_of_nonpos (by linarith : B - be ≤ 0), min_eq_left (by nlinarith [mul_nonneg hA hB]),
        max4_eq_of _ 2 (by norm_num) ?_]
      · simp [o10]; ring
      · intro k hk
        interval_cases k <;> simp [o10] <;>
          nlinarith [mul_nonneg (sub_nonneg.mpr hA2) hbe, mul_nonneg hA (sub_nonneg.mpr hbB), mul_nonneg hA hbe,
            mul_nonneg hA hB]
  · rw [abs_of_nonpos hbe, abs_of_nonneg (by linarith : 0 ≤ B - be)]
    rcases le_total (-be) B with hbB | hbB
    · rw [abs_of_nonneg (by linarith : 0 ≤ B + be), min_eq_right (by nlinarith [mul_nonneg hA (neg_nonneg.mpr hbe)]),
        max4_eq_of _ 1 (by norm_num) ?_]
      · simp [o10]; ring
      · intro k hk
        interval_cases k <;> simp [o10] <;>
          nlinarith [mul_nonneg (sub_nonneg.mpr hA2) (neg_nonneg.mpr hbe),
            mul_nonneg hA (by linarith : (0 : ℝ) ≤ B + be),
            mul_nonneg hA (neg_nonneg.mpr hbe), mul_nonneg hA hB]
    · rw [abs_of_nonpos (by linarith : B + be ≤ 0), min_eq_right (by nlinarith [mul_nonneg hA hB]),
        max4_eq_of _ 3 (by norm_num) ?_]
      · simp [o10]; ring
      · intro k hk
        interval_cases k <;> simp [o10] <;>
          nlinarith [mul_nonneg (sub_nonneg.mpr hA2) (neg_nonneg.mpr hbe),
            mul_nonneg hA (by linarith : (0 : ℝ) ≤ -be - B),
            mul_nonneg hA (neg_nonneg.mpr hbe), mul_nonneg hA hB]

theorem min11 (A B al be : ℝ) (hA : 0 ≤ A) (hA2 : A ≤ 2) (hB : 0 ≤ B) (hB2 : B ≤ 2) (hAB : 2 ≤ A + B) :
    min (2 * (A - be) + A * |be + B - A - al|) (2 * (B - al) + B * |be + B - A - al|) =
      2 * (A - be) + max (o11 0 A B (be + B - A - al)) (o11 1 A B (be + B - A - al)) := by
  simp only [o11, ↓reduceIte, one_ne_zero]
  set t := be + B - A - al with ht
  have e : 2 * (B - al) = 2 * (A - be) + 2 * t := by rw [ht]; ring
  rw [e]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, min_eq_left (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + B - A) h]),
      max_eq_left (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A + B - 2) h])]
  · rw [abs_of_nonpos h,
      min_eq_right (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - B + A) (neg_nonneg.mpr h)]),
      max_eq_right (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A + B - 2) (neg_nonneg.mpr h)])]
    ring

theorem min1m (A B al be : ℝ) (hA : 0 ≤ A) (hA2 : A ≤ 2) (hB : 0 ≤ B) (hB2 : B ≤ 2) (hAB : 2 ≤ A + B) :
    min (2 * (A + be) + A * |A - al + be - B|) (2 * (B + al) + B * |A - al + be - B|) =
      2 * (A + be) + max (o1m 0 A B (A - al + be - B)) (o1m 1 A B (A - al + be - B)) := by
  simp only [o1m, ↓reduceIte, one_ne_zero]
  set t := A - al + be - B with ht
  have e : 2 * (B + al) = 2 * (A + be) - 2 * t := by rw [ht]; ring
  rw [e]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, min_eq_right (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + A - B) h]),
      max_eq_right (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A + B - 2) h])]
    ring
  · rw [abs_of_nonpos h, min_eq_left (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + B - A) (neg_nonneg.mpr h)]),
      max_eq_left (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A + B - 2) (neg_nonneg.mpr h)])]
    ring

theorem inPi_facts {A B al be : ℝ} (h : inPi A B al be) :
    0 ≤ A ∧ 0 ≤ B ∧ 2 ≤ A + B ∧ 0 < A * B - al * be := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hA : 0 ≤ A := by linarith
  have hB : 0 ≤ B := by linarith
  refine ⟨hA, hB, by linarith, ?_⟩
  have : al * be ≤ |al| * |be| := by rw [← abs_mul]; exact le_abs_self _
  have : |al| * |be| ≤ (2 - A) * (2 - B) := mul_le_mul h4 h5 (abs_nonneg _) (by linarith)
  nlinarith

theorem octB_eq {A B al be : ℝ} (h : inPi A B al be) : octB A B al be = Nmax A B al be / (A * B - al * be) := by
  obtain ⟨hA, hB, hAB, _⟩ := inPi_facts h
  have hA2 := h.1
  have hB2 := h.2.1
  simp only [octB]
  rw [min10 A B be hA hA2 hB, min10 B A al hB hB2 hA, min11 A B al be hA hA2 hB hB2 hAB,
    min1m A B al be hA hA2 hB hB2 hAB]
  unfold Nmax
  ring

/-- The four minima of the bound. -/
noncomputable def m10 (A B be : ℝ) : ℝ := min (2 * |be| + A * |B - be|) (2 * |be| + A * |B + be|)
noncomputable def mt (A B al be : ℝ) : ℝ :=
  min (2 * (A - be) + A * |be + B - A - al|) (2 * (B - al) + B * |be + B - A - al|)
noncomputable def mtp (A B al be : ℝ) : ℝ :=
  min (2 * (A + be) + A * |A - al + be - B|) (2 * (B + al) + B * |A - al + be - B|)

theorem octB_split (A B al be : ℝ) : octB A B al be =
    (A + B - 2) * (m10 A B be / (A * B - al * be) + m10 B A al / (A * B - al * be)) +
      (2 - (A + B + al + be) / 2) * (mtp A B al be / (A * B - al * be)) +
      (2 - (A + B - al - be) / 2) * (mt A B al be / (A * B - al * be)) := rfl

theorem m10_neg (A B be : ℝ) : m10 A B (-be) = m10 A B be := by
  unfold m10; rw [abs_neg, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

theorem mtp_neg (A B al be : ℝ) : mtp A B (-al) (-be) = mt A B al be := by
  unfold mtp mt
  have e : A - -al + -be - B = -(be + B - A - al) := by ring
  rw [e, abs_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem mt_neg (A B al be : ℝ) : mt A B (-al) (-be) = mtp A B al be := by
  unfold mtp mt
  have e : -be + B - A - -al = -(A - al + be - B) := by ring
  rw [e, abs_neg, sub_neg_eq_add, sub_neg_eq_add]

theorem mtp_swap (A B al be : ℝ) : mtp B A be al = mtp A B al be := by
  unfold mtp
  have e : B - be + al - A = -(A - al + be - B) := by ring
  rw [e, abs_neg, min_comm]

theorem mt_swap (A B al be : ℝ) : mt B A be al = mt A B al be := by
  unfold mt
  have e : al + A - B - be = -(be + B - A - al) := by ring
  rw [e, abs_neg, min_comm]

theorem octB_neg (A B al be : ℝ) : octB A B (-al) (-be) = octB A B al be := by
  rw [octB_split, octB_split, m10_neg, m10_neg, mtp_neg, mt_neg]
  ring

theorem octB_swap (A B al be : ℝ) : octB B A be al = octB A B al be := by
  rw [octB_split, octB_split, mtp_swap, mt_swap]
  ring

theorem inPi_neg {A B al be : ℝ} (h : inPi A B al be) : inPi A B (-al) (-be) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, by rwa [abs_neg], by rwa [abs_neg]⟩

theorem inPi_swap {A B al be : ℝ} (h : inPi A B al be) : inPi B A be al := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h1, by linarith, h5, h4⟩

/-! ## From a checked statement to the bound -/

theorem bound_core (st : Stmt) (Lo Hi : ℝ) (ℓ : ℝ → ℝ)
    (hroot : ∀ L A sa sb, Lo ≤ L → L ≤ Hi → Lo / 2 ≤ A → A ≤ 2 → 0 ≤ sa → sa ≤ 1 → -1 ≤ sb → sb ≤ 1 →
      InBox st rootBox L A sa sb)
    (hG : Good st (fun L A sa sb => ℓ L * DX L A sa sb) rootBox)
    (A B al be : ℝ) (h : inPi A B al be) (hlo : Lo ≤ A + B) (hhi : A + B ≤ Hi) (hBA : B ≤ A) (hal : 0 ≤ al) :
    octB A B al be < ℓ (A + B) := by
  obtain ⟨hA, hB, hAB, hD⟩ := inPi_facts h
  obtain ⟨hA2, hB2, _, h4, h5⟩ := h
  set sa : ℝ := if A < 2 then al / (2 - A) else 0 with hsa
  set sb : ℝ := if B < 2 then be / (2 - B) else 0 with hsb
  have esa : (2 - A) * sa = al := by
    rw [hsa]; split_ifs with hlt
    · field_simp
    · have : A = 2 := by linarith
      rw [this] at h4; have : |al| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      simp [abs_eq_zero.mp this]
  have esb : (2 - B) * sb = be := by
    rw [hsb]; split_ifs with hlt
    · field_simp
    · have : B = 2 := by linarith
      rw [this] at h5; have : |be| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      simp [abs_eq_zero.mp this]
  have hsa0 : 0 ≤ sa := by
    rw [hsa]; split_ifs with hlt
    · exact div_nonneg hal (by linarith)
    · exact le_rfl
  have hsa1 : sa ≤ 1 := by
    rw [hsa]; split_ifs with hlt
    · rw [div_le_one (by linarith)]; linarith [le_abs_self al]
    · norm_num
  have hsb1 : |sb| ≤ 1 := by
    rw [hsb]; split_ifs with hlt
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 - B), div_le_one (by linarith)]; exact h5
    · simp
  have hin := hroot (A + B) A sa sb hlo hhi (by linarith) hA2 hsa0 hsa1 (by linarith [neg_abs_le sb])
    (by linarith [le_abs_self sb])
  have hgood := hG (A + B) A sa sb hin ⟨by linarith, by linarith, hA2, hsa0⟩
  have eB : A + B - A = B := by ring
  simp only [eB, esa, esb, DX] at hgood
  rw [octB_eq ⟨hA2, hB2, by assumption, h4, h5⟩, div_lt_iff₀ hD]
  exact hgood

theorem bound_of_good (st : Stmt) (Lo Hi : ℝ) (ℓ : ℝ → ℝ)
    (hroot : ∀ L A sa sb, Lo ≤ L → L ≤ Hi → Lo / 2 ≤ A → A ≤ 2 → 0 ≤ sa → sa ≤ 1 → -1 ≤ sb → sb ≤ 1 →
      InBox st rootBox L A sa sb)
    (hG : Good st (fun L A sa sb => ℓ L * DX L A sa sb) rootBox)
    (A B al be : ℝ) (h : inPi A B al be) (hlo : Lo ≤ A + B) (hhi : A + B ≤ Hi) :
    octB A B al be < ℓ (A + B) := by
  rcases le_total B A with hBA | hAB
  · rcases le_total 0 al with hal | hal
    · exact bound_core st Lo Hi ℓ hroot hG A B al be h hlo hhi hBA hal
    · rw [← octB_neg]
      exact bound_core st Lo Hi ℓ hroot hG A B (-al) (-be) (inPi_neg h) hlo hhi hBA (by linarith)
  · rw [← octB_swap, add_comm A B]
    have h' := inPi_swap h
    rw [add_comm A B] at hlo hhi
    rcases le_total 0 be with hbe | hbe
    · exact bound_core st Lo Hi ℓ hroot hG B A be al h' hlo hhi hAB hbe
    · rw [← octB_neg]
      exact bound_core st Lo Hi ℓ hroot hG B A (-be) (-al) (inPi_neg h') hlo hhi hAB (by linarith)

/-! ## A statement of the standard form -/

/-- The search box `[p/Q, (p+s)/Q] × [p/(2Q), 2] × [0, 1] × [-1, 1]`. -/
def stdStmt (p s : ℤ) (Q : ℕ) : Stmt := ⟨⟨p, s, Q⟩, ⟨p, 4 * Q - p, 2 * Q⟩, ⟨0, 1, 1⟩, ⟨-1, 2, 1⟩⟩

theorem stdStmt_ok (p s : ℤ) (Q : ℕ) (hs : 0 < s) (hQ : 0 < Q) (hp : p < 4 * Q) : (stdStmt p s Q).Ok :=
  ⟨hs, hQ, by simp [stdStmt]; omega, by simp [stdStmt]; omega, by simp [stdStmt], by simp [stdStmt],
    by simp [stdStmt], by simp [stdStmt], by simp [stdStmt]⟩

theorem stdStmt_root (p s : ℤ) (Q : ℕ) (hQ : 0 < Q) (L A sa sb : ℝ) (h1 : (p : ℝ) / Q ≤ L)
    (h2 : L ≤ ((p : ℝ) + s) / Q) (h3 : (p : ℝ) / Q / 2 ≤ A) (h4 : A ≤ 2) (h5 : 0 ≤ sa) (h6 : sa ≤ 1)
    (h7 : -1 ≤ sb) (h8 : sb ≤ 1) : InBox (stdStmt p s Q) rootBox L A sa sb := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e1 : (Llo (stdStmt p s Q) rootBox).toR = p / Q := by simp [Llo, sideLo_toR, stdStmt, rootBox]
  have e2 : (Lhi (stdStmt p s Q) rootBox).toR = (p + s) / Q := by simp [Lhi, sideHi_toR, stdStmt, rootBox]
  have e3 : (Alo (stdStmt p s Q) rootBox).toR = p / Q / 2 := by
    simp [Alo, sideLo_toR, stdStmt, rootBox]; field_simp
  have e4 : (Ahi (stdStmt p s Q) rootBox).toR = 2 := by
    simp [Ahi, sideHi_toR, stdStmt, rootBox]; field_simp; ring
  have e5 : (salo (stdStmt p s Q) rootBox).toR = 0 := by simp [salo, sideLo_toR, stdStmt, rootBox]
  have e6 : (sahi (stdStmt p s Q) rootBox).toR = 1 := by simp [sahi, sideHi_toR, stdStmt, rootBox]
  have e7 : (sblo (stdStmt p s Q) rootBox).toR = -1 := by simp [sblo, sideLo_toR, stdStmt, rootBox]
  have e8 : (sbhi (stdStmt p s Q) rootBox).toR = 1 := by simp [sbhi, sideHi_toR, stdStmt, rootBox]; norm_num
  exact ⟨e1 ▸ h1, e2 ▸ h2, e3 ▸ h3, e4 ▸ h4, e5 ▸ h5, e6 ▸ h6, e7 ▸ h7, e8 ▸ h8⟩

/-- The whole chain for a statement in standard form with the LHS `(c1 L + c0) / cN`. -/
theorem std_bound (p s : ℤ) (Q : ℕ) (hs : 0 < s) (hQ : 0 < Q) (hp : p < 4 * Q)
    (c1 c0 cN : ℤ) (hcN : 0 < cN) (pcs : List T4) (hpcs : pcs = mkPieces base c1 c0 cN)
    (hsh : pcs.all shapeOk = true) (skel : List ℕ) (E : List (DBox × List ℕ))
    (h1 : checkTop (stdStmt p s Q) pcs rootBox skel (E.map Prod.fst) = true)
    (h2 : E.all (fun e => checkAt (stdStmt p s Q) pcs e.1 e.2) = true)
    (A B al be : ℝ) (h : inPi A B al be) (hlo : (p : ℝ) / Q ≤ A + B) (hhi : A + B ≤ ((p : ℝ) + s) / Q) :
    octB A B al be < (c1 * (A + B) + c0) / cN := by
  have hG := stmt_sound (stdStmt_ok p s Q hs hQ hp) (by positivity : (0 : ℝ) < 4 * cN)
    (piecesOk_of c1 c0 cN hcN pcs hpcs hsh) skel E h1 h2
  exact bound_of_good (stdStmt p s Q) (p / Q) ((p + s) / Q) (fun L => (c1 * L + c0) / cN)
    (fun L A sa sb a1 a2 a3 a4 a5 a6 a7 a8 => stdStmt_root p s Q hQ L A sa sb a1 a2 a3 a4 a5 a6 a7 a8) hG
    A B al be h hlo hhi

end FreezeTag.PropG
