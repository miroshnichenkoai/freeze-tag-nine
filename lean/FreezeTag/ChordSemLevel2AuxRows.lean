import FreezeTag.ChordSem

/-!
# Level 2, rows: Mon, flat-midpoint and quadrilateral rows along a sorted order

`fullOrderRows_hold`: if `ord` lists the 18 points `±p_i` strictly by an angle `ψ` in a window of length `2π`,
then every row of `fullOrderRows P ord` holds at `chordX`. The angle of position `t` lifted to all of `ℕ` is `Ψ t`;
the central symmetry checked by `fullOrderRows` gives `Ψ (k + 9) = Ψ k + π`, so each point and the next (previous)
eight points with its antipode lie in order on a half, where Fact Mon and Lemma FM apply.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin

namespace L2

theorem evalF_add (a b : Form) (x : ℕ → ℝ) : evalF (a.add b) x = evalF a x + evalF b x := by
  simp only [evalF, Form.add, dot_addScaled]
  push_cast
  ring

theorem evalF_sub (a b : Form) (x : ℕ → ℝ) : evalF (a.sub b) x = evalF a x - evalF b x := by
  simp only [evalF, Form.sub, dot_addScaled]
  push_cast
  ring

theorem evalF_smul (s : ℤ) (a : Form) (x : ℕ → ℝ) : evalF (Form.smul s a) x = s * evalF a x := by
  simp only [evalF, Form.smul, dot_addScaled_nil]
  push_cast
  ring

theorem evalF_cnst (c : ℤ) (x : ℕ → ℝ) : evalF (Form.cnst c) x = c := by
  simp [evalF, Form.cnst, dot]

theorem holds_ge (a b : Form) (x : ℕ → ℝ) : (ge a b false).Holds x ↔ evalF b x ≤ evalF a x := by
  unfold Row.Holds
  simp only [ge, Bool.false_eq_true, ↓reduceIte]
  change 0 ≤ evalF (a.sub b) x ↔ _
  rw [evalF_sub]
  constructor <;> intro h <;> linarith

theorem mem_pairs' {m : ℕ} {ij : ℕ × ℕ} (h : ij ∈ pairs m) : ij.1 < ij.2 ∧ ij.2 < m := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨a, _, b, hb, hq⟩ := h
  split_ifs at hq with hab
  simp only [Option.some.injEq] at hq
  subst hq
  exact ⟨hab, hb⟩

theorem mem_quads' {m : ℕ} {q : ℕ × ℕ × ℕ × ℕ} (h : q ∈ quads m) :
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < m := by
  simp only [quads, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨a, _, b, _, c, _, d, hd, hq⟩ := h
  split_ifs at hq with habc
  simp only [Option.some.injEq] at hq
  subst hq
  exact ⟨habc.1, habc.2.1, habc.2.2, hd⟩

/-- The antipode of one of the 18 points. -/
theorem pt_anti (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {r : ℕ} (hr : r < 18) :
    pt e θ 9 ((r + 9) % 18) = -pt e θ 9 r := by
  unfold pt
  by_cases h : r < 9
  · have h1 : (r + 9) % 18 = r + 9 := by omega
    have h2 : ¬ (r + 9 < 9) := by omega
    simp only [h1, h2, h, ↓reduceIte, Nat.add_sub_cancel]
  · have h1 : (r + 9) % 18 = r - 9 := by omega
    have h2 : r - 9 < 9 := by omega
    simp only [h1, h2, h, ↓reduceIte, neg_neg]

/-- Fact Mon on the clockwise half. -/
theorem norm_sub_mono_cw (e : V ≃ₗ[ℝ] ℂ) {a s t : ℝ} (hts : t ≤ s) (hsa : s ≤ a) (hat : a ≤ t + π) :
    ‖circlePt e s - circlePt e a‖ ≤ ‖circlePt e t - circlePt e a‖ := by
  have := norm_sub_mono (e.trans conjL) (a := -a) (s := -s) (t := -t) (by linarith) (by linarith)
    (by linarith)
  simpa only [circlePt_conj, neg_neg] using this

/-- Lemma FM on the clockwise half. -/
theorem flat_midpoint_cw (e : V ≃ₗ[ℝ] ℂ) {a s t : ℝ} (hts : t ≤ s) (hsa : s ≤ a) (hat : a ≤ t + π) :
    ‖circlePt e s - circlePt e a‖ + ‖circlePt e t - circlePt e s‖ - ‖circlePt e t - circlePt e a‖ ≤
      2 * (2 - ‖circlePt e a + circlePt e t‖) := by
  have := flat_midpoint e hts hsa hat
  rw [norm_sub_rev (circlePt e s) (circlePt e t), norm_sub_rev (circlePt e a) (circlePt e s),
    norm_sub_rev (circlePt e a) (circlePt e t), add_comm (circlePt e t)] at this
  linarith

/-- The rows of `chainRows` hold when the chain is monotone in distance from `u` and satisfies Lemma FM. -/
theorem chainRows_hold (P : Params) (hn : P.n = 9) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (u : ℕ) (hu : u < 18)
    (chain : List ℕ) (hc : ∀ v ∈ chain, v < 18)
    (hmon : ∀ i (hi : i + 1 < chain.length),
      ‖pt e θ 9 chain[i] - pt e θ 9 u‖ ≤ ‖pt e θ 9 chain[i + 1] - pt e θ 9 u‖)
    (hfm : ∀ i j (hij : i < j) (hj : j < chain.length),
      ‖pt e θ 9 (chain[i]'(by omega)) - pt e θ 9 u‖ + ‖pt e θ 9 chain[j] - pt e θ 9 (chain[i]'(by omega))‖ -
        ‖pt e θ 9 chain[j] - pt e θ 9 u‖ ≤ 2 * (2 - ‖pt e θ 9 u + pt e θ 9 chain[j]‖)) :
    AllHold (chainRows P u chain) (chordX P e θ) := by
  have hd : ∀ a b, a < 18 → b < 18 →
      evalF (dist P a b) (chordX P e θ) = 10000 * ‖pt e θ 9 b - pt e θ 9 a‖ := by
    intro a b ha hb
    have := dist_eval P e θ (by omega) (a := a) (b := b) (by omega) (by omega)
    rw [hn] at this
    exact this
  intro r hr
  unfold chainRows at hr
  simp only [hn] at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨vw, hvw, hr⟩ := List.mem_flatMap.mp hr
    split_ifs at hr
    · rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvw
      have hi' : i + 1 < chain.length := by
        simp only [List.length_zip, List.length_tail] at hi
        omega
      rw [List.getElem_zip, List.getElem_tail]
      rw [holds_ge, hd _ _ hu (hc _ (List.getElem_mem _)), hd _ _ hu (hc _ (List.getElem_mem _))]
      have := hmon i hi'
      linarith
    · simp at hr
  · obtain ⟨⟨i, j⟩, hij, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h1, h2⟩ := mem_pairs' hij
    simp only at h1 h2
    split_ifs at hr
    · rw [List.mem_singleton] at hr
      subst hr
      simp only
      rw [List.getD_eq_getElem _ _ (show i < chain.length by omega), List.getD_eq_getElem _ _ h2]
      have hci := hc _ (List.getElem_mem (show i < chain.length by omega))
      have hcj := hc _ (List.getElem_mem h2)
      rw [holds_ge, evalF_add, evalF_add, evalF_add, evalF_smul, evalF_cnst, hd _ _ hu hci, hd _ _ hci hcj,
        hd _ _ hu hcj, hd _ _ hu (by omega), show 2 * 9 = 18 by norm_num, pt_anti e θ hcj]
      have := hfm i j h1 h2
      have e1 : ‖-pt e θ 9 chain[j] - pt e θ 9 u‖ = ‖pt e θ 9 u + pt e θ 9 chain[j]‖ := by
        rw [← norm_neg]
        congr 1
        abel
      rw [e1]
      simp only [D]
      push_cast
      linarith
    · simp at hr

/-- The level-2 rows hold along an order of the 18 points strictly sorted by angle in a window of length `2π`. -/
theorem fullOrderRows_hold (P : Params) (hn : P.n = 9) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (ord : List ℕ)
    (hlen : ord.length = 18) (hlt : ∀ x ∈ ord, x < 18) (ψ : ℕ → ℝ) (c : ℝ)
    (hsort : ord.Pairwise (fun x y => ψ x < ψ y))
    (hψ : ∀ u < 18, c ≤ ψ u ∧ ψ u < c + 2 * π ∧ pt e θ 9 u = circlePt e (ψ u))
    {rows : List Row} (h : fullOrderRows P ord = some rows) : AllHold rows (chordX P e θ) := by
  have hd : ∀ a b, a < 18 → b < 18 →
      evalF (dist P a b) (chordX P e θ) = 10000 * ‖pt e θ 9 b - pt e θ 9 a‖ := by
    intro a b ha hb
    have := dist_eval P e θ (by omega) (a := a) (b := b) (by omega) (by omega)
    rw [hn] at this
    exact this
  -- every point occurs in `ord`
  have hnd : ord.Nodup := hsort.imp (fun {x y} hxy hxy' => by subst hxy'; exact lt_irrefl _ hxy)
  have hmem : ∀ u < 18, u ∈ ord := by
    have hsub : ord.toFinset ⊆ Finset.range 18 := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr (hlt x hx)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_range])
    intro u hu
    rw [← List.mem_toFinset, heq]
    exact Finset.mem_range.mpr hu
  have hgetD : ∀ i (hi : i < 18), ord.getD i 0 = ord[i]'(by omega) := fun i hi => List.getD_eq_getElem _ _ _
  have hsorted : ∀ i j (hi : i < 18) (hj : j < 18), i < j → ψ (ord[i]'(by omega)) < ψ (ord[j]'(by omega)) :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hsort i j (by omega) (by omega) hij
  have hmemt : ∀ t, ord.getD (t % 18) 0 ∈ ord := fun t => by
    rw [hgetD _ (Nat.mod_lt _ (by norm_num))]
    exact List.getElem_mem _
  have hmem0 : ord.getD 0 0 ∈ ord := by
    rw [hgetD 0 (by norm_num)]
    exact List.getElem_mem _
  -- the lifted angle of position `t`
  set Ψ : ℕ → ℝ := fun t => ψ (ord.getD (t % 18) 0) + ((t / 18 : ℕ) : ℝ) * (2 * π) with hΨ
  have hΨmono : StrictMono Ψ := by
    apply strictMono_nat_of_lt_succ
    intro t
    simp only [hΨ]
    rcases Nat.lt_or_ge (t % 18) 17 with h1 | h1
    · have e1 : (t + 1) % 18 = t % 18 + 1 := by omega
      have e2 : (t + 1) / 18 = t / 18 := by omega
      rw [e1, e2, hgetD _ (by omega), hgetD _ (by omega)]
      have := hsorted (t % 18) (t % 18 + 1) (by omega) (by omega) (by omega)
      linarith
    · have e1 : (t + 1) % 18 = 0 := by omega
      have e2 : (t + 1) / 18 = t / 18 + 1 := by omega
      rw [e1, e2]
      have h3 := (hψ _ (hlt _ (hmemt t))).2.1
      have h4 := (hψ _ (hlt _ hmem0)).1
      push_cast
      linarith
  have hΨper : ∀ t, Ψ (t + 18) = Ψ t + 2 * π := by
    intro t
    simp only [hΨ]
    rw [show (t + 18) % 18 = t % 18 by omega, show (t + 18) / 18 = t / 18 + 1 by omega]
    push_cast
    ring
  have hΨpt : ∀ t, pt e θ 9 (ord.getD (t % 18) 0) = circlePt e (Ψ t) := by
    intro t
    rw [(hψ _ (hlt _ (hmemt t))).2.2]
    simp only [hΨ]
    exact (Function.Periodic.nat_mul (circlePt_add_two_pi e) (t / 18) _).symm
  have hΨpt' : ∀ t < 18, pt e θ 9 (ord.getD t 0) = circlePt e (Ψ t) := by
    intro t ht
    have := hΨpt t
    rwa [Nat.mod_eq_of_lt ht] at this
  -- positions of the points
  have hpos : ∀ u < 18, ∃ k, k < 18 ∧ (ord.findIdx? (· == u)).getD 0 = k ∧ ord.getD k 0 = u := by
    intro u hu
    obtain ⟨k, hk⟩ : ∃ k, ord.findIdx? (· == u) = some k := by
      rw [← Option.isSome_iff_exists, List.findIdx?_isSome, List.any_eq_true]
      exact ⟨u, hmem u hu, by simp⟩
    obtain ⟨hk1, hk2, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
    refine ⟨k, by omega, by rw [hk]; rfl, ?_⟩
    rw [hgetD k (by omega)]
    simpa using hk2
  unfold fullOrderRows at h
  simp only [hn] at h
  split_ifs at h with hsym
  obtain rfl := Option.some.inj h
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hsym
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨u, hu, hr⟩ := List.mem_flatMap.mp hr
    rw [List.mem_range] at hu
    obtain ⟨k, hk, hkpos, hku⟩ := hpos u hu
    have hsk := hsym u (List.mem_range.mpr hu)
    simp only [beq_iff_eq] at hsk
    rw [hkpos] at hsk hr
    have hpu : pt e θ 9 u = circlePt e (Ψ k) := by rw [← hku, hΨpt' k hk]
    have h9 : Ψ (k + 9) = Ψ k + π := by
      have hA : circlePt e (Ψ (k + 9)) = circlePt e (Ψ k + π) := by
        rw [← hΨpt (k + 9), hsk, pt_anti e θ hu, hpu, circlePt_add_pi]
      have h1 := hΨmono (show k < k + 9 by omega)
      have h2 := hΨmono (show k + 9 < k + 18 by omega)
      rw [hΨper] at h2
      exact circlePt_injOn e (Ψ k) ⟨h1.le, h2⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hA
    rcases List.mem_append.mp hr with hr | hr
    · have hch : (List.range 8).map (fun q => ord.getD ((k + q + 1) % 18) 0) ++ [(u + 9) % 18] =
          (List.range 9).map (fun q => ord.getD ((k + q + 1) % 18) 0) := by
        rw [show List.range 9 = List.range 8 ++ [8] from List.range_succ, List.map_append, List.map_singleton,
          show k + 8 + 1 = k + 9 by omega, hsk]
      rw [hch] at hr
      refine chainRows_hold P hn e θ u hu _ ?_ ?_ ?_ r hr
      · intro v hv
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
        exact hlt _ (hmemt _)
      · intro i hi
        simp only [List.getElem_map, List.getElem_range]
        rw [hΨpt, hΨpt, hpu]
        simp only [List.length_map, List.length_range] at hi
        refine norm_sub_mono e (hΨmono.monotone (by omega)) (hΨmono.monotone (by omega)) ?_
        rw [← h9]
        exact hΨmono.monotone (by omega)
      · intro i j hij hj
        simp only [List.getElem_map, List.getElem_range]
        rw [hΨpt, hΨpt, hpu]
        simp only [List.length_map, List.length_range] at hj
        refine flat_midpoint e (hΨmono.monotone (by omega)) (hΨmono.monotone (by omega)) ?_
        rw [← h9]
        exact hΨmono.monotone (by omega)
    · have hch : (List.range 8).map (fun q => ord.getD ((k + 18 - (q + 1)) % 18) 0) ++ [(u + 9) % 18] =
          (List.range 9).map (fun q => ord.getD ((k + 18 - (q + 1)) % 18) 0) := by
        rw [show List.range 9 = List.range 8 ++ [8] from List.range_succ, List.map_append, List.map_singleton,
          show k + 18 - (8 + 1) = k + 9 by omega, hsk]
      rw [hch] at hr
      have hpu' : pt e θ 9 u = circlePt e (Ψ (k + 18)) := by
        rw [← hΨpt (k + 18), show (k + 18) % 18 = k by omega, hku]
      have h9' : Ψ (k + 9) = Ψ (k + 18) - π := by rw [hΨper, h9]; ring
      refine chainRows_hold P hn e θ u hu _ ?_ ?_ ?_ r hr
      · intro v hv
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
        exact hlt _ (hmemt _)
      · intro i hi
        simp only [List.getElem_map, List.getElem_range]
        rw [hΨpt, hΨpt, hpu']
        simp only [List.length_map, List.length_range] at hi
        refine norm_sub_mono_cw e (hΨmono.monotone (by omega)) (hΨmono.monotone (by omega)) ?_
        have : Ψ (k + 9) ≤ Ψ (k + 18 - (i + 1 + 1)) := hΨmono.monotone (by omega)
        linarith
      · intro i j hij hj
        simp only [List.getElem_map, List.getElem_range]
        rw [hΨpt, hΨpt, hpu']
        simp only [List.length_map, List.length_range] at hj
        refine flat_midpoint_cw e (hΨmono.monotone (by omega)) (hΨmono.monotone (by omega)) ?_
        have : Ψ (k + 9) ≤ Ψ (k + 18 - (j + 1)) := hΨmono.monotone (by omega)
        linarith
  · obtain ⟨⟨a, b, c', d⟩, hq, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h1, h2, h3, h4⟩ := mem_quads' hq
    simp only at h1 h2 h3 h4
    obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hr
    split_ifs at hxr
    obtain rfl := Option.some.inj hxr
    have hA := hlt _ (show ord.getD a 0 ∈ ord by rw [hgetD a (by omega)]; exact List.getElem_mem _)
    have hB := hlt _ (show ord.getD b 0 ∈ ord by rw [hgetD b (by omega)]; exact List.getElem_mem _)
    have hC := hlt _ (show ord.getD c' 0 ∈ ord by rw [hgetD c' (by omega)]; exact List.getElem_mem _)
    have hD := hlt _ (show ord.getD d 0 ∈ ord by rw [hgetD d (by omega)]; exact List.getElem_mem _)
    have hda : Ψ d ≤ Ψ a + 2 * π := by
      rw [← hΨper]
      exact hΨmono.monotone (by omega)
    obtain ⟨q1, q2⟩ := quadrilateral e (hΨmono.monotone (show a ≤ b by omega))
      (hΨmono.monotone (show b ≤ c' by omega)) (hΨmono.monotone (show c' ≤ d by omega)) hda
    rw [← hΨpt' a (by omega), ← hΨpt' b (by omega), ← hΨpt' c' (by omega), ← hΨpt' d (by omega)] at q1 q2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [holds_ge]
    rcases hx with rfl | rfl
    · rw [evalF_add, evalF_add, hd _ _ hA hB, hd _ _ hC hD, hd _ _ hA hC, hd _ _ hB hD]
      linarith
    · rw [evalF_add, evalF_add, hd _ _ hA hD, hd _ _ hB hC, hd _ _ hA hC, hd _ _ hB hD]
      linarith

end L2

end Chord

end FreezeTag
