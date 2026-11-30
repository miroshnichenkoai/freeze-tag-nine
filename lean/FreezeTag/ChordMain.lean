import FreezeTag.ChordSemBase
import FreezeTag.ChordSemStruct
import FreezeTag.ChordSemPattern
import FreezeTag.ChordSemLevel2
import FreezeTag.ChordTabEq0
import FreezeTag.ChordTabEq1
import FreezeTag.ChordTabEq2
import FreezeTag.ChordTabEq3
import FreezeTag.ChordTabEq4
import FreezeTag.ChordTabEq5
import FreezeTag.ChordTabEq6
import FreezeTag.ChordTabEq7
import FreezeTag.ChordTabEq8
import FreezeTag.ChordTabEqBase
import FreezeTag.ChordMainAux
import FreezeTag.LinSparseCheck
import FreezeTag.PropGGeom

/-!
# Nine points, nondegenerate case

For a nondegenerate configuration of nine points (gap 0 a largest gap, `g_1 ≥ g_8`), some point has both sides
served in the sense of Lemma W4. Otherwise every point has an unserved side; its true structure, walker index and
splits are canonical choices, the paths of the search tree that follow them are "good", every row on a good path
holds at `chordX`, and an accepted plan (`refute_planHS`) is a contradiction.

`nine_of_plan` takes the plan as hypotheses (entries accepted by the kernel, and their cover), so that it does not
depend on the data files; `C9Main.lean` provides them.
-/

open Real Set

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin MainAux

namespace NineAux

/-- A list with two different members has at least two elements. -/
theorem two_le_length {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [c], ha, hb =>
    simp only [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

/-- A bad side has at least two window points. -/
theorem two_le_of_bad (es : V ≃ₗ[ℝ] ℂ) {n : ℕ} {φ0 : ℝ} {φ : ℕ → ℝ}
    (hmono : ∀ s t, 1 ≤ s → s < t → t ≤ n - 1 → φ s < φ t) (hlo : ∀ s, 1 ≤ s → s ≤ n - 1 → φ0 < φ s)
    (closed : Bool) {d : ℝ}
    (hb : Arc.BadSide n (fun s => arcLen es φ0 (φ s)) d (bigLambda V) (perimeter es / 2) closed) :
    2 ≤ (sideC es φ0 φ n closed).length := by
  classical
  obtain ⟨a, b, ha, hab, hbn, -, h2, h3, -, -, -⟩ := hb
  have hab' : arcLen es φ0 (φ a) ≤ arcLen es φ0 (φ b) :=
    arcLen_mono es (hlo a (by omega) (by omega)).le (hmono a b (by omega) hab hbn).le
  unfold sideC
  rw [List.length_map]
  refine two_le_length (a := a) (b := b) ?_ ?_ (by omega)
  · refine List.mem_filter.mpr ⟨mem_map_succ_range (by omega) (by omega), decide_eq_true ⟨h2, ?_⟩⟩
    exact window_mono hab' h3
  · refine List.mem_filter.mpr ⟨mem_map_succ_range (by omega) hbn, decide_eq_true ⟨lt_of_lt_of_le h2 hab', h3⟩⟩

/-- An unserved side has at least two window points (a side with at most one is not bad, hence served). -/
theorem two_le_trueM (e : V ≃ₗ[ℝ] ℂ) {θ : ℕ → ℝ} (hc : Config e 9 θ)
    (hg1 : 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V) {i : ℕ} (hi : i < 9) {σ : ℕ} (hσ : σ < 2)
    (hns : ¬ SideServed (bigLambda V) (circlePt e (θ i)) (sideAof e θ 9 i σ) (sideCof e θ 9 i σ)) :
    2 ≤ trueM e θ 9 i σ := by
  rcases (by omega : σ = 0 ∨ σ = 1) with rfl | rfl
  · rw [trueM, ite_eq_left rfl]
    by_contra hlt
    apply hns
    rw [sideAof, sideCof, ite_eq_left rfl, ite_eq_left rfl]
    have hmono : ∀ s t, 1 ≤ s → s < t → t ≤ 9 - 1 → θ (i + s) < θ (i + t) :=
      fun s t _ hst _ => hc.mono (by omega)
    have hlo : ∀ s, 1 ≤ s → s ≤ 9 - 1 → θ i < θ (i + s) := fun s hs _ => hc.mono (by omega)
    exact sideServed_of_not_bad e (n := 9) (φ0 := θ i) (φ := fun s => θ (i + s)) hmono hlo
      (fun s _ hs => by rw [← hc.per i]; exact hc.mono (by omega)) true hg1
      (fun hb => hlt (two_le_of_bad e hmono hlo true hb))
  · rw [trueM, ite_eq_right one_ne_zero]
    by_contra hlt
    apply hns
    rw [sideAof, sideCof, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
    have hmono : ∀ s t, 1 ≤ s → s < t → t ≤ 9 - 1 → 2 * π - θ (i + 9 - s) < 2 * π - θ (i + 9 - t) := by
      intro s t _ hst ht
      have := hc.mono (show i + 9 - t < i + 9 - s by omega)
      linarith
    have hlo : ∀ s, 1 ≤ s → s ≤ 9 - 1 → -θ i < 2 * π - θ (i + 9 - s) := by
      intro s hs _
      have := hc.mono (show i + 9 - s < i + 9 by omega)
      rw [hc.per i] at this
      linarith
    have hhi : ∀ s, 1 ≤ s → s ≤ 9 - 1 → 2 * π - θ (i + 9 - s) < -θ i + 2 * π := by
      intro s _ hs
      have := hc.mono (show i < i + 9 - s by omega)
      linarith
    have hg1' : 2 + (perimeter (e.trans conjL) / 2 - bigLambda V) ≤ bigLambda V := by
      rw [perimeter_conj]; exact hg1
    have h := sideServed_of_not_bad (e.trans conjL) (n := 9) (φ0 := -θ i)
      (φ := fun s => 2 * π - θ (i + 9 - s)) hmono hlo hhi false hg1'
      (fun hb => hlt (two_le_of_bad (e.trans conjL) hmono hlo false hb))
    rwa [circlePt_conj, neg_neg] at h

/-- `β ≤ 0.747` from Lemma B, for `Λ ∈ [2.8284, 4]`. -/
theorem beta_le (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (hJames : √2 ≤ jamesConst V) (e : V ≃ₗ[ℝ] ℂ)
    (hlo : 28284 / 10000 ≤ bigLambda V) (hhi : bigLambda V ≤ 4) :
    perimeter e / 2 - bigLambda V ≤ 747 / 1000 := by
  have row : ∀ lo hi b : ℚ, (lo, hi, b) ∈ PropG.lemmaBRows → (lo : ℝ) ≤ bigLambda V → bigLambda V ≤ hi →
      (b : ℝ) ≤ 747 / 1000 → perimeter e / 2 - bigLambda V ≤ 747 / 1000 := by
    intro lo hi b hrow h1 h2 hb
    exact (lemmaB hdim hF hJames e hrow h1 h2).le.trans hb
  rcases le_total (bigLambda V) (284 / 100) with h1 | h1
  · exact row (28284 / 10000) (284 / 100) (747 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (286 / 100) with h2 | h2
  · exact row (284 / 100) (286 / 100) (733 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (288 / 100) with h3 | h3
  · exact row (286 / 100) (288 / 100) (708 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (29 / 10) with h4 | h4
  · exact row (288 / 100) (29 / 10) (683 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (295 / 100) with h5 | h5
  · exact row (29 / 10) (295 / 100) (658 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) 3 with h6 | h6
  · exact row (295 / 100) 3 (601 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (31 / 10) with h7 | h7
  · exact row 3 (31 / 10) (55 / 100) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (32 / 10) with h8 | h8
  · exact row (31 / 10) (32 / 10) (44 / 100) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (34 / 10) with h9 | h9
  · exact row (32 / 10) (34 / 10) (35 / 100) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (36 / 10) with h10 | h10
  · exact row (34 / 10) (36 / 10) (20 / 100) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  rcases le_total (bigLambda V) (38 / 10) with h11 | h11
  · exact row (36 / 10) (38 / 10) (95 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)
  · exact row (38 / 10) 4 (35 / 1000) (by simp [PropG.lemmaBRows]) (by push_cast; linarith)
      (by push_cast; linarith) (by norm_num)

end NineAux

open NineAux

/-- The nondegenerate nine-point case, given an accepted plan for `chordOptsT2 P9 tabs9`. -/
theorem nine_of_plan (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V) (hF : Fact1 V)
    (E : List (List (ℕ × ℕ) × List HTok)) (hint : List (ℕ × ℕ) → ℕ)
    (hE : entriesOkHS (chordOptsT2 T9.P9 T9.tabs9) (ub T9.P9) 120 T9.tabs9.base E = true)
    (hcov : coversHS (chordOptsT2 T9.P9 T9.tabs9) (E.map Prod.fst) hint 120 [] = true)
    (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e 9 θ) (hnd : Nondegenerate e 9 θ)
    (hrot : ∀ k < 9, arcLen e (θ k) (θ (k + 1)) ≤ arcLen e (θ 0) (θ 1))
    (hrefl : arcLen e (θ 8) (θ 9) ≤ arcLen e (θ 1) (θ 2)) :
    ∃ i < 9, SideServed (bigLambda V) (circlePt e (θ i)) (sideAof e θ 9 i 0) (sideCof e θ 9 i 0) ∧
      SideServed (bigLambda V) (circlePt e (θ i)) (sideAof e θ 9 i 1) (sideCof e θ 9 i 1) := by
  set x := chordX T9.P9 e θ with hx
  -- the bounds of the bin
  have hG := hGolab e
  have hΛL : bigLambda V ≤ perimeter e / 2 := bigLambda_le_half_perimeter e
  have hΛs : 2 * √2 ≤ bigLambda V := two_sqrt_two_le_bigLambda hdim hJames
  have hΛ4 : bigLambda V ≤ 4 := bigLambda_le_four
  have hsqrt : (14142 / 10000 : ℝ) ≤ √2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 := Real.sqrt_nonneg 2
    nlinarith
  have hΛlo : 28284 / 10000 ≤ bigLambda V := by linarith
  have hg1 := propG hdim hF hJames e (9 / 100) (Or.inr rfl)
  have hβ := beta_le hdim hF hJames e hΛlo hΛ4
  have hg1' : 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V := by linarith
  -- the base rows and the box
  obtain ⟨hbase0, hbox⟩ := base_holds T9.P9 rfl e θ hc ⟨by linarith [hG.1], by linarith [hG.2]⟩ hΛL
    ⟨by show ((28284 : ℤ) : ℝ) / 10000 ≤ _; push_cast; linarith,
      by show _ ≤ ((40000 : ℤ) : ℝ) / 10000; push_cast; linarith⟩
    (by show _ ≤ ((7470 : ℤ) : ℝ) / 10000; push_cast; linarith)
    (by show ((900 : ℤ) : ℝ) / 10000 ≤ _; push_cast; linarith) hrot
  have hrefl' : (ge (Form.var 1) (Form.var 8) false).Holds x := by
    rw [BaseAux.holds_ge_false, DistEvalAux.evalF_var, DistEvalAux.evalF_var, hx,
      BaseAux.chordX_gap T9.P9 e θ (show 1 < T9.P9.n by decide),
      BaseAux.chordX_gap T9.P9 e θ (show 8 < T9.P9.n by decide)]
    linarith
  have hbase : AllHoldS T9.tabs9.base x := by
    rw [tabs9_base, allHoldS_map_toSparse]
    exact BaseAux.allHold_append hbase0 (BaseAux.allHold_cons hrefl' (BaseAux.allHold_nil _))
  -- otherwise every point has an unserved side
  by_contra hno
  push Not at hno
  have hside : ∀ i < 9, ∃ σ < 2,
      ¬ SideServed (bigLambda V) (circlePt e (θ i)) (sideAof e θ 9 i σ) (sideCof e θ 9 i σ) := by
    intro i hi
    by_cases h0 : SideServed (bigLambda V) (circlePt e (θ i)) (sideAof e θ 9 i 0) (sideCof e θ 9 i 0)
    · exact ⟨1, by omega, hno i hi h0⟩
    · exact ⟨0, by omega, h0⟩
  -- canonical choices for each point
  have hpt : ∀ i < 9, ∃ sv tv : ℕ, ∃ kf : ℕ → ℕ, PtCanon T9.P9 x i sv tv kf ∧ ∃ σ, σ < 2 ∧
      (stOf T9.P9 i sv).side = σ ∧ (stOf T9.P9 i sv).r = trueR e θ 9 i σ ∧
      (stOf T9.P9 i sv).m = trueM e θ 9 i σ := by
    intro i hi
    obtain ⟨σ, hσ, hns⟩ := hside i hi
    have hm2 := two_le_trueM e hc hg1' hi hσ hns
    obtain ⟨j, hj, hjs, hjr, hjm, hjrows⟩ := struct_holds T9.P9 rfl e θ hc hnd hΛL hi hσ hm2
    have hSt : stOf T9.P9 i j = (structures T9.P9 i)[j] := stOf_eq T9.P9 hj
    obtain ⟨J, hJmem, hJw, hJk⟩ := unserved_pattern T9.P9 rfl e θ hc hnd hΛL hi hσ (List.getElem_mem hj) hjs hjr
      hjm (hjm ▸ hm2) hns
    obtain ⟨tv, htv, hJt⟩ := List.mem_iff_getElem.mp hJmem
    have hJd : (jList (structures T9.P9 i)[j]).getD tv 0 = J := by rw [List.getD_eq_getElem _ _ htv, hJt]
    have hk : ∀ q, ∃ kq : ℕ, q < (jwList (structures T9.P9 i)[j] J).length →
        kq < (k0List (structures T9.P9 i)[j] ((jwList (structures T9.P9 i)[j] J).getD q 0)).length ∧
        AllHold (serverLate T9.P9 i (structures T9.P9 i)[j].A (structures T9.P9 i)[j].W
          (walkerTA T9.P9 i (structures T9.P9 i)[j].A) ((jwList (structures T9.P9 i)[j] J).getD q 0)
          ((k0List (structures T9.P9 i)[j] ((jwList (structures T9.P9 i)[j] J).getD q 0)).getD kq 0)) x := by
      intro q
      by_cases hq : q < (jwList (structures T9.P9 i)[j] J).length
      · obtain ⟨k0, hk0, hsrv⟩ := hJk _ (List.getD_eq_getElem _ 0 hq ▸ List.getElem_mem hq)
        obtain ⟨kq, hkq, hk0q⟩ := List.mem_iff_getElem.mp hk0
        exact ⟨kq, fun _ => ⟨hkq, by rw [List.getD_eq_getElem _ _ hkq, hk0q]; exact hsrv⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose kf hkf using hk
    refine ⟨j, tv, kf, ⟨hj, ?_, ?_, ?_, ?_, ?_⟩, σ, hσ, by rw [hSt]; exact hjs, by rw [hSt]; exact hjr,
      by rw [hSt]; exact hjm⟩
    · rw [hSt]; exact hjrows
    · rw [hSt]; exact htv
    · simp only [jOf, hSt, hJd]; exact hJw
    · intro q hq
      simp only [jwOf, jOf, hSt, hJd] at hq ⊢
      exact (hkf q hq).1
    · intro q hq
      simp only [jwOf, jOf, hSt, hJd] at hq ⊢
      exact (hkf q hq).2
  choose! s t k hcan σ hσ using hpt
  -- the level-2 rows of the chosen sides
  have hl2 := level2_holds T9.P9 rfl e θ hc hnd hΛL σ (fun i hi => (hσ i hi).1)
  have hlist : (List.range T9.P9.n).map (fun i =>
      ((stOf T9.P9 i (s i)).side, (stOf T9.P9 i (s i)).r, (stOf T9.P9 i (s i)).m)) =
      (List.range T9.P9.n).map (fun i => (σ i, trueR e θ T9.P9.n i (σ i), trueM e θ T9.P9.n i (σ i))) := by
    apply List.map_congr_left
    intro i hi
    have hi' : i < 9 := List.mem_range.mp hi
    obtain ⟨-, h1, h2, h3⟩ := hσ i hi'
    rw [h1, h2, h3]
    rfl
  exact refute_of_canon E hint hE hcov hbox hbase (s := s) (t := t) (k := k)
    ⟨fun i hi => hcan i hi, by rw [hlist]; exact hl2⟩

end Chord

end FreezeTag
