import FreezeTag.ChordSem

/-!
# Values of the chord forms at a configuration (helpers for `base_holds`)
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin DistEvalAux

namespace BaseAux

/-! ## Forms -/

theorem evalF_add (a b : Form) (x : ℕ → ℝ) : evalF (a.add b) x = evalF a x + evalF b x := by
  simp only [evalF, Form.add, dot_addScaled]
  push_cast
  ring

theorem evalF_sub (a b : Form) (x : ℕ → ℝ) : evalF (a.sub b) x = evalF a x - evalF b x := by
  simp only [evalF, Form.sub, dot_addScaled]
  push_cast
  ring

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

theorem dot_replicate (n : ℕ) (c : ℤ) (x : ℕ → ℝ) :
    dot (List.replicate n c) x = c * ∑ k ∈ Finset.range n, x k := by
  induction n generalizing x with
  | zero => simp [dot]
  | succ n ih =>
    simp only [List.replicate_succ, dot, ih, Finset.sum_range_succ']
    ring

theorem evalF_formL (P : Params) (x : ℕ → ℝ) :
    evalF (formL P) x = 5000 * ∑ k ∈ Finset.range P.n, x k := by
  have hD : D / 2 = 5000 := by decide
  simp only [evalF, formL, dot_replicate, hD]
  push_cast
  ring

theorem evalF_ccw_foldr (P : Params) (x : ℕ → ℝ) (i : ℕ) (l : List ℕ) :
    evalF (l.foldr (fun q f => (Form.var ((i + q) % P.n)).add f) Form.zero) x =
      10000 * (l.map (fun q => x ((i + q) % P.n))).sum := by
  induction l with
  | nil => simp [evalF_zero]
  | cons q l ih =>
    simp only [List.foldr_cons, evalF_add, evalF_var, ih, List.map_cons, List.sum_cons]
    ring

theorem evalF_ccw (P : Params) (x : ℕ → ℝ) (i s : ℕ) : evalF (ccw P i s) x = 10000 * Arc.offCcw P.n x i s := by
  rw [ccw, evalF_ccw_foldr, Arc.list_sum_map_range]
  rfl

/-! ## The point of a configuration -/

theorem chordX_gap (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {k : ℕ} (hk : k < P.n) :
    chordX P e θ k = arcLen e (θ k) (θ (k + 1)) := by
  simp [chordX, hk]

theorem chordX_beta (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) :
    chordX P e θ P.n = perimeter e / 2 - bigLambda V := by
  simp [chordX]

theorem offCcw_chordX (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hn : 1 ≤ P.n) (i s : ℕ) :
    Arc.offCcw P.n (chordX P e θ) i s = Arc.offCcw P.n (fun k => arcLen e (θ k) (θ (k + 1))) i s := by
  unfold Arc.offCcw
  exact Finset.sum_congr rfl (fun l _ => chordX_gap P e θ (Nat.mod_lt _ (by omega)))

theorem arc_eval (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ) (hn : 1 ≤ P.n) {i : ℕ}
    (hi : i < P.n) (s : ℕ) : evalF (ccw P i s) (chordX P e θ) = 10000 * arcLen e (θ i) (θ (i + s)) := by
  rw [evalF_ccw, offCcw_chordX P e θ hn, ← arcLen_eq_offCcw e hn hc.mono hc.per hi s]

theorem sum_chordX (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ) (hn : 1 ≤ P.n) :
    ∑ k ∈ Finset.range P.n, chordX P e θ k = perimeter e := by
  have h := arcLen_eq_offCcw e hn hc.mono hc.per (i := 0) (by omega) P.n
  rw [hc.per 0, arcLen_full] at h
  rw [h, ← offCcw_chordX P e θ hn]
  unfold Arc.offCcw
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [zero_add, Nat.mod_eq_of_lt (Finset.mem_range.mp hl)]

theorem pt_lt (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {n a : ℕ} (ha : a < n) : pt e θ n a = circlePt e (θ a) := by
  simp [pt, ha]

theorem pt_add (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n j : ℕ) : pt e θ n (n + j) = -circlePt e (θ j) := by
  simp [pt]

theorem norm_pt (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n a : ℕ) : ‖pt e θ n a‖ = 1 := by
  unfold pt
  split_ifs <;> simp [norm_circlePt]

/-! ## Lists of rows -/

theorem allHold_append {l1 l2 : List Row} {x : ℕ → ℝ} (h1 : AllHold l1 x) (h2 : AllHold l2 x) :
    AllHold (l1 ++ l2) x := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  exacts [h1 r h, h2 r h]

theorem allHold_flatMap {α : Type*} {l : List α} {f : α → List Row} {x : ℕ → ℝ}
    (h : ∀ a ∈ l, AllHold (f a) x) : AllHold (l.flatMap f) x := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
  exact h a ha r hr

theorem allHold_map {α : Type*} {l : List α} {f : α → Row} {x : ℕ → ℝ} (h : ∀ a ∈ l, (f a).Holds x) :
    AllHold (l.map f) x := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact h a ha

theorem allHold_cons {r : Row} {l : List Row} {x : ℕ → ℝ} (h1 : r.Holds x) (h2 : AllHold l x) :
    AllHold (r :: l) x := by
  intro r' hr
  rcases List.mem_cons.mp hr with rfl | h
  exacts [h1, h2 r' h]

theorem allHold_nil (x : ℕ → ℝ) : AllHold [] x := fun _ h => absurd h List.not_mem_nil

theorem mem_triples {m : ℕ} {t : ℕ × ℕ × ℕ} (h : t ∈ triples m) : t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := h
  split_ifs at h
  cases h
  exact ⟨ha, hb, hc⟩

theorem mem_quads {m : ℕ} {q : ℕ × ℕ × ℕ × ℕ} (h : q ∈ quads m) :
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < m := by
  simp only [quads, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
  obtain ⟨a, _, b, _, c, _, d, hd, h⟩ := h
  split_ifs at h with habc
  cases h
  exact ⟨habc.1, habc.2.1, habc.2.2, hd⟩

theorem getD_range {n a : ℕ} (h : a < n) : (List.range n).getD a 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range h, Option.getD_some]

/-! ## The blocks of the base system -/

variable (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ)

theorem triangle_holds (hn : 2 ≤ P.n) {a b c : ℕ} (ha : a < 2 * P.n) (hb : b < 2 * P.n) (hc : c < 2 * P.n) :
    AllHold (triangleRows P a b c) (chordX P e θ) := by
  unfold triangleRows
  dsimp only
  split_ifs
  · refine allHold_cons ?_ (allHold_nil _)
    rw [holds_ge_false, evalF_add, dist_eval P e θ hn ha hb, dist_eval P e θ hn ha hc,
      dist_eval P e θ hn hc hb]
    have := norm_sub_le_norm_sub_add_norm_sub (pt e θ P.n b) (pt e θ P.n c) (pt e θ P.n a)
    linarith
  · exact allHold_nil _

theorem quad_holds (hn : 2 ≤ P.n) (hcf : Config e P.n θ) {a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < P.n) :
    AllHold (quadRows P (List.range P.n) a b c d) (chordX P e θ) := by
  unfold quadRows
  dsimp only
  rw [getD_range (by omega : a < P.n), getD_range (by omega : b < P.n), getD_range (by omega : c < P.n),
    getD_range hd]
  have h2 : ∀ u < P.n, u < 2 * P.n := fun u hu => by omega
  have hda : θ d ≤ θ a + 2 * π := by
    rw [← hcf.per a]
    exact hcf.mono.monotone (by omega)
  obtain ⟨q1, q2⟩ := quadrilateral e (hcf.mono.monotone hab.le) (hcf.mono.monotone hbc.le)
    (hcf.mono.monotone hcd.le) hda
  rw [← pt_lt e θ (by omega : a < P.n), ← pt_lt e θ (by omega : b < P.n), ← pt_lt e θ (by omega : c < P.n),
    ← pt_lt e θ hd] at q1 q2
  refine allHold_cons ?_ (allHold_cons ?_ (allHold_nil _))
  · rw [holds_ge_false, evalF_add, evalF_add, dist_eval P e θ hn (h2 a (by omega)) (h2 b (by omega)),
      dist_eval P e θ hn (h2 c (by omega)) (h2 d hd), dist_eval P e θ hn (h2 a (by omega)) (h2 c (by omega)),
      dist_eval P e θ hn (h2 b (by omega)) (h2 d hd)]
    linarith
  · rw [holds_ge_false, evalF_add, evalF_add, dist_eval P e θ hn (h2 a (by omega)) (h2 d hd),
      dist_eval P e θ hn (h2 b (by omega)) (h2 c (by omega)),
      dist_eval P e θ hn (h2 a (by omega)) (h2 c (by omega)), dist_eval P e θ hn (h2 b (by omega)) (h2 d hd)]
    linarith

theorem pair_holds (hn : 2 ≤ P.n) (hcf : Config e P.n θ) {i j : ℕ} (hij : i < j) (hj : j < P.n)
    (hLx : evalF (formL P) (chordX P e θ) = 10000 * (perimeter e / 2))
    (hLam : evalF (formLam P) (chordX P e θ) = 10000 * bigLambda V) :
    AllHold [ge (ccw P i (j - i)) (dist P i j) false,
      ge (((formL P).add (formL P)).sub (ccw P i (j - i))) (dist P i j) false,
      ge (formLam P) ((dist P i j).add (dist P i (P.n + j))) false] (chordX P e θ) := by
  have hi : i < P.n := by omega
  have harc : evalF (ccw P i (j - i)) (chordX P e θ) = 10000 * arcLen e (θ i) (θ j) := by
    rw [arc_eval P e θ hcf (by omega) hi, Nat.add_sub_cancel' hij.le]
  have hdij : evalF (dist P i j) (chordX P e θ) = 10000 * ‖circlePt e (θ j) - circlePt e (θ i)‖ := by
    rw [dist_eval P e θ hn (by omega) (by omega), pt_lt e θ hj, pt_lt e θ hi]
  have hdie : evalF (dist P i (P.n + j)) (chordX P e θ) = 10000 * ‖circlePt e (θ j) + circlePt e (θ i)‖ := by
    rw [dist_eval P e θ hn (by omega) (by omega), pt_add, pt_lt e θ hi,
      show -circlePt e (θ j) - circlePt e (θ i) = -(circlePt e (θ j) + circlePt e (θ i)) by abel, norm_neg]
  have hθij : θ i ≤ θ j := hcf.mono.monotone hij.le
  have hθji : θ j ≤ θ i + 2 * π := by
    rw [← hcf.per i]
    exact hcf.mono.monotone (by omega)
  refine allHold_cons ?_ (allHold_cons ?_ (allHold_cons ?_ (allHold_nil _)))
  · rw [holds_ge_false, harc, hdij]
    have := dist_le_arcLen e hθij
    linarith
  · rw [holds_ge_false, evalF_sub, evalF_add, hLx, harc, hdij]
    have hsplit := arcLen_add e hθij hθji
    rw [arcLen_full] at hsplit
    have := dist_le_arcLen e hθji
    rw [circlePt_add_two_pi, norm_sub_rev] at this
    linarith
  · rw [holds_ge_false, evalF_add, hLam, hdij, hdie]
    have := le_bigLambda (u := circlePt e (θ j)) (v := circlePt e (θ i)) (norm_circlePt e _).le
      (norm_circlePt e _).le
    linarith

theorem chordX_le_two {k : ℕ} (hk : P.n < k) : 0 ≤ chordX P e θ k ∧ chordX P e θ k ≤ 2 := by
  have h1 : ¬ k < P.n := by omega
  have h2 : k ≠ P.n := by omega
  have hu := norm_circlePt e
  rcases hp : pairOf P k with _ | ⟨i, j, _ | _⟩
  · simp only [chordX, h1, h2, hp, ↓reduceIte]
    norm_num
  · simp only [chordX, h1, h2, hp, ↓reduceIte]
    refine ⟨norm_nonneg _, ?_⟩
    have := norm_sub_le (circlePt e (θ j)) (circlePt e (θ i))
    rw [hu, hu] at this
    linarith
  · simp only [chordX, h1, h2, hp, ↓reduceIte]
    refine ⟨norm_nonneg _, ?_⟩
    have := norm_add_le (circlePt e (θ i)) (circlePt e (θ j))
    rw [hu, hu] at this
    linarith

theorem inBox (hn : 2 ≤ P.n) (hcf : Config e P.n θ) (hL4 : perimeter e / 2 ≤ 4)
    (hlam0 : bigLambda V ≤ perimeter e / 2) (hlam1 : 0 ≤ bigLambda V) : InBox (ub P) (chordX P e θ) := by
  intro k hk
  rcases lt_trichotomy k P.n with hkn | rfl | hkn
  · have hub : (ub P)[k] = 8 := by simp [ub, hkn]
    rw [hub, chordX_gap P e θ hkn]
    have hle : chordX P e θ k ≤ ∑ j ∈ Finset.range P.n, chordX P e θ j :=
      Finset.single_le_sum (fun j hj => by
        rw [chordX_gap P e θ (Finset.mem_range.mp hj)]; exact arcLen_nonneg e _ _)
        (Finset.mem_range.mpr hkn)
    rw [sum_chordX P e θ hcf (by omega), chordX_gap P e θ hkn] at hle
    push_cast
    exact ⟨arcLen_nonneg e _ _, by linarith⟩
  · have hub : (ub P)[P.n] = 4 := by simp [ub]
    rw [hub, chordX_beta]
    push_cast
    constructor <;> linarith
  · obtain ⟨t, rfl⟩ : ∃ t, k = P.n + (t + 1) := ⟨k - P.n - 1, by omega⟩
    have hub : (ub P)[P.n + (t + 1)] = 2 := by simp [ub]
    rw [hub]
    push_cast
    exact chordX_le_two P e θ hkn

end BaseAux

end Chord

end FreezeTag
