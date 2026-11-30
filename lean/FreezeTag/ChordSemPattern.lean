import FreezeTag.ChordSem

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin

/-! Meaning of the chord systems: Lemma W4 failure pattern.

The proof works with the point map `Q = pt` of the indices. The generator's lists `A` and `W` of a structure
with the true `(side, r, m)` are the indices of `sideAof` and `sideCof` (`side_data`, `struct_fields`). The
walker and server forms are walks along these points (`foldA_eval`, `foldW_eval`, `fwdWalk_eval`,
`backWalk_eval`). Non-service with `Cw = C` makes the walker late at the end of the window; `J` is the first
late walker index. For `jw < J` the walker is on time, so every split of the rest is late for the server; the
server time plus the back walk does not decrease along the window (triangle inequality), and `k0` is the last
split at which it is within `Λ`. Every server `a_l` arrives no earlier than `a_1` (triangle inequality).
-/

namespace PatternAux

/-! ### Values of forms -/

theorem evalF_zero (x : ℕ → ℝ) : evalF Form.zero x = 0 := by simp [evalF, Form.zero, dot]

theorem evalF_cnst (c : ℤ) (x : ℕ → ℝ) : evalF (Form.cnst c) x = c := by simp [evalF, Form.cnst, dot]

theorem evalF_add (a b : Form) (x : ℕ → ℝ) : evalF (a.add b) x = evalF a x + evalF b x := by
  simp only [evalF, Form.add, dot_addScaled]
  push_cast
  ring

theorem evalF_sub (a b : Form) (x : ℕ → ℝ) : evalF (a.sub b) x = evalF a x - evalF b x := by
  simp only [evalF, Form.sub, dot_addScaled]
  push_cast
  ring

theorem holds_ge_true (a b : Form) (x : ℕ → ℝ) : (ge a b true).Holds x ↔ evalF b x < evalF a x := by
  have hv : (ge a b true).val x = evalF a x - evalF b x := by
    simp only [Row.val, ge, Form.sub, evalF, dot_addScaled]
    push_cast
    ring
  have hs : (ge a b true).strict = true := rfl
  simp only [Row.Holds, hs, ↓reduceIte, hv, sub_pos]

theorem dot_replicate (n : ℕ) (c : ℤ) (x : ℕ → ℝ) :
    dot (List.replicate n c) x = c * ∑ k ∈ Finset.range n, x k := by
  induction n generalizing x with
  | zero => simp [dot]
  | succ n ih =>
    simp only [List.replicate_succ, dot, ih, Finset.sum_range_succ']
    ring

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

theorem sum_gaps (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hθ : Monotone θ) (s : ℕ) :
    ∑ k ∈ Finset.range s, arcLen e (θ k) (θ (k + 1)) = arcLen e (θ 0) (θ s) := by
  induction s with
  | zero => simp [arcLen_self]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, arcLen_add e (hθ (Nat.zero_le s)) (hθ (Nat.le_succ s))]

/-- The form `K = 1 + Λ` at a configuration. -/
theorem evalF_formK (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ) :
    evalF (formK P) (chordX P e θ) = 10000 * (1 + bigLambda V) := by
  have hsum : ∑ k ∈ Finset.range P.n, chordX P e θ k = perimeter e := by
    rw [Finset.sum_congr rfl (fun k hk => (show chordX P e θ k = arcLen e (θ k) (θ (k + 1)) by
      simp [chordX, Finset.mem_range.mp hk]))]
    have h9 : θ P.n = θ 0 + 2 * π := by simpa using hc.per 0
    rw [sum_gaps e θ hc.mono.monotone, h9, arcLen_full]
  have hb : chordX P e θ P.n = perimeter e / 2 - bigLambda V := by simp [chordX]
  have hD : D / 2 = 5000 := by decide
  have hL : evalF (formL P) (chordX P e θ) = 5000 * perimeter e := by
    simp only [evalF, formL, dot_replicate, hD, hsum]
    push_cast
    ring
  simp only [formK, formLam, formB, evalF_add, evalF_sub, evalF_cnst, evalF_var, hb, hL]
  simp only [D]
  push_cast
  ring

/-! ### Walks -/

theorem walk_fwd (y : ℕ → V) (c len : ℕ) :
    walkLen (y c) ((List.range len).map (fun t => y (c + t + 1))) =
      ((List.range len).map (fun t => ‖y (c + t + 1) - y (c + t)‖)).sum := by
  induction len generalizing c with
  | zero => simp [walkLen]
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map, walkLen,
      List.sum_cons]
    have h1 : ((fun t => y (c + t + 1)) ∘ Nat.succ) = (fun t => y (c + 1 + t + 1)) := by
      funext t
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      omega
    have h2 : ((fun t => ‖y (c + t + 1) - y (c + t)‖) ∘ Nat.succ) =
        (fun t => ‖y (c + 1 + t + 1) - y (c + 1 + t)‖) := by
      funext t
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show c + (t + 1) + 1 = c + 1 + t + 1 by omega, show c + (t + 1) = c + 1 + t by omega]
    rw [h1, h2, ih (c + 1)]
    simp

theorem walk_back (y : ℕ → V) (K len : ℕ) :
    walkLen (y K) ((List.range len).map (fun t => y (K - t - 1))) =
      ((List.range len).map (fun t => ‖y (K - t - 1) - y (K - t)‖)).sum := by
  induction len generalizing K with
  | zero => simp [walkLen]
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map, walkLen,
      List.sum_cons]
    have h1 : ((fun t => y (K - t - 1)) ∘ Nat.succ) = (fun t => y (K - 1 - t - 1)) := by
      funext t
      simp only [Function.comp, Nat.succ_eq_add_one]
      congr 1
      omega
    have h2 : ((fun t => ‖y (K - t - 1) - y (K - t)‖) ∘ Nat.succ) =
        (fun t => ‖y (K - 1 - t - 1) - y (K - 1 - t)‖) := by
      funext t
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show K - (t + 1) - 1 = K - 1 - t - 1 by omega, show K - (t + 1) = K - 1 - t by omega]
    rw [h1, h2]
    simp only [Nat.sub_zero]
    rw [ih (K - 1)]

theorem norm_le_walkLen_take : ∀ (L : List V) (p : V) (l : ℕ) (hl : l < L.length),
    ‖L[l] - p‖ ≤ walkLen p (L.take (l + 1))
  | [], _, _, hl => absurd hl (by simp)
  | a :: L, p, 0, _ => by simp [walkLen]
  | a :: L, p, l + 1, hl => by
    have hl' : l < L.length := by simpa using hl
    have ih := norm_le_walkLen_take L a l hl'
    simp only [List.getElem_cons_succ, List.take_succ_cons, walkLen]
    linarith [norm_sub_le_norm_sub_add_norm_sub L[l] a p]

theorem walkLen_take_ge (a : V) (L : List V) (p : V) (l : ℕ) (hl : l < L.length + 1) :
    ‖a - p‖ + ‖(a :: L)[l]'(by simpa using hl) - a‖ ≤ walkLen p ((a :: L).take (l + 1)) := by
  rcases l with _ | l
  · simp [walkLen]
  · simp only [List.getElem_cons_succ, List.take_succ_cons, walkLen]
    have := norm_le_walkLen_take L a l (by simpa using hl)
    linarith

theorem rev_map_range (g : ℕ → V) (n : ℕ) :
    ((List.range n).map g).reverse = (List.range n).map (fun t => g (n - 1 - t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (List.range (n + 1)).map g = (List.range n).map g ++ [g n] := by simp [List.range_succ]
    rw [h1, List.reverse_append, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1
    omega

theorem map_range_add (g : ℕ → V) (a b : ℕ) :
    (List.range (a + b)).map g = (List.range a).map g ++ (List.range b).map (fun t => g (a + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem map_range_split (g : ℕ → V) (b c : ℕ) :
    (List.range (b + 1 + c)).map g = (List.range b).map g ++ g b :: (List.range c).map (fun t => g (b + 1 + t)) := by
  rw [map_range_add, map_range_add]
  simp

/-! ### The folds of the generator -/

/-- One step of the walk through `A` (the end of `A`). -/
def stepA (P : Params) (acc : Form × ℕ) (a : ℕ) : Form × ℕ := (acc.1.add (dist P acc.2 a), a)

/-- One step of the walk that records the time at every point. -/
def stepW (P : Params) (acc : List Form × Form × ℕ) (a : ℕ) : List Form × Form × ℕ :=
  (acc.1 ++ [acc.2.1.add (dist P acc.2.2 a)], acc.2.1.add (dist P acc.2.2 a), a)

theorem walkerT_eq (P : Params) (i : ℕ) (A W : List ℕ) :
    walkerT P i A W = (W.foldl (stepW P) ([(A.foldl (stepA P) (Form.cnst D, i)).1],
      (A.foldl (stepA P) (Form.cnst D, i)).1, (A.foldl (stepA P) (Form.cnst D, i)).2)).1 := rfl

theorem walkerTA_eq (P : Params) (i : ℕ) (A : List ℕ) :
    walkerTA P i A = (A.foldl (stepW P) ([], Form.cnst D, i)).1 := rfl

theorem foldA_eval (P : Params) (x : ℕ → ℝ) (Q : ℕ → V)
    (hdist : ∀ a b, a < P.n → b < P.n → evalF (dist P a b) x = 10000 * ‖Q b - Q a‖) :
    ∀ (L : List ℕ) (c0 : Form) (j0 : ℕ), j0 < P.n → (∀ a ∈ L, a < P.n) →
      evalF (L.foldl (stepA P) (c0, j0)).1 x = evalF c0 x + 10000 * walkLen (Q j0) (L.map Q) ∧
      (L.foldl (stepA P) (c0, j0)).2 < P.n ∧
      Q (L.foldl (stepA P) (c0, j0)).2 = (Q j0 :: L.map Q).getLast (List.cons_ne_nil _ _)
  | [], c0, j0, hj0, _ => by simp [walkLen, hj0]
  | a :: L, c0, j0, hj0, hL => by
    have ha : a < P.n := hL a (by simp)
    obtain ⟨h1, h2, h3⟩ := foldA_eval P x Q hdist L (c0.add (dist P j0 a)) a ha
      (fun b hb => hL b (by simp [hb]))
    have e : stepA P (c0, j0) a = (c0.add (dist P j0 a), a) := rfl
    rw [List.foldl_cons, e]
    refine ⟨?_, h2, ?_⟩
    · rw [h1, evalF_add, hdist j0 a hj0 ha, List.map_cons, walkLen]
      ring
    · rw [h3, List.map_cons, List.getLast_cons_cons]

theorem foldW_eval (P : Params) (x : ℕ → ℝ) (Q : ℕ → V)
    (hdist : ∀ a b, a < P.n → b < P.n → evalF (dist P a b) x = 10000 * ‖Q b - Q a‖) :
    ∀ (L : List ℕ) (L0 : List Form) (c0 : Form) (j0 : ℕ), j0 < P.n → (∀ a ∈ L, a < P.n) →
      ∃ R : List Form, (L.foldl (stepW P) (L0, c0, j0)).1 = L0 ++ R ∧ R.length = L.length ∧
        ∀ t, t < L.length → evalF (R.getD t Form.zero) x =
          evalF c0 x + 10000 * walkLen (Q j0) ((L.take (t + 1)).map Q)
  | [], L0, c0, j0, _, _ => ⟨[], by simp, rfl, fun t ht => absurd ht (by simp)⟩
  | a :: L, L0, c0, j0, hj0, hL => by
    have ha : a < P.n := hL a (by simp)
    obtain ⟨R, hR1, hR2, hR3⟩ := foldW_eval P x Q hdist L (L0 ++ [c0.add (dist P j0 a)])
      (c0.add (dist P j0 a)) a ha (fun b hb => hL b (by simp [hb]))
    have e : stepW P (L0, c0, j0) a = (L0 ++ [c0.add (dist P j0 a)], c0.add (dist P j0 a), a) := rfl
    refine ⟨c0.add (dist P j0 a) :: R, ?_, by simp [hR2], ?_⟩
    · rw [List.foldl_cons, e, hR1]
      simp
    · intro t ht
      rcases t with _ | t
      · simp [evalF_add, hdist j0 a hj0 ha, walkLen]
      · rw [List.getD_cons_succ, hR3 t (by simpa using ht), evalF_add, hdist j0 a hj0 ha]
        simp only [List.take_succ_cons, List.map_cons, walkLen]
        ring

theorem foldl_add_eval (G : ℕ → Form) (x : ℕ → ℝ) :
    ∀ (L : List ℕ) (f0 : Form), evalF (L.foldl (fun f q => f.add (G q)) f0) x =
      evalF f0 x + (L.map (fun q => evalF (G q) x)).sum
  | [], f0 => by simp
  | q :: L, f0 => by
    rw [List.foldl_cons, foldl_add_eval G x L, evalF_add, List.map_cons, List.sum_cons]
    ring

theorem fwdWalk_eval (P : Params) (x : ℕ → ℝ) (Q : ℕ → V)
    (hdist : ∀ a b, a < P.n → b < P.n → evalF (dist P a b) x = 10000 * ‖Q b - Q a‖)
    (W : List ℕ) (hW : ∀ q, W.getD q 0 < P.n) (k : ℕ) :
    evalF (fwdWalk P W k) x = 10000 * walkLen (Q (W.getD k 0))
      ((List.range (W.length - 1 - k)).map (fun t => Q (W.getD (k + t + 1) 0))) := by
  have hw : walkLen (Q (W.getD k 0))
      ((List.range (W.length - 1 - k)).map (fun t => Q (W.getD (k + t + 1) 0))) =
      ((List.range (W.length - 1 - k)).map
        (fun t => ‖Q (W.getD (k + t + 1) 0) - Q (W.getD (k + t) 0)‖)).sum :=
    walk_fwd (fun q => Q (W.getD q 0)) k (W.length - 1 - k)
  rw [hw, fwdWalk, foldl_add_eval (fun q => dist P (W.getD q 0) (W.getD (q + 1) 0)), evalF_zero,
    zero_add, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp]
  rw [hdist _ _ (hW _) (hW _)]

theorem backWalk_eval (P : Params) (x : ℕ → ℝ) (Q : ℕ → V)
    (hdist : ∀ a b, a < P.n → b < P.n → evalF (dist P a b) x = 10000 * ‖Q b - Q a‖)
    (W : List ℕ) (hW : ∀ q, W.getD q 0 < P.n) (jw k : ℕ) :
    evalF (backWalk P W jw k) x = 10000 * walkLen (Q (W.getD k 0))
      ((List.range (k - jw)).map (fun t => Q (W.getD (k - t - 1) 0))) := by
  have hw : walkLen (Q (W.getD k 0))
      ((List.range (k - jw)).map (fun t => Q (W.getD (k - t - 1) 0))) =
      ((List.range (k - jw)).map
        (fun t => ‖Q (W.getD (k - t - 1) 0) - Q (W.getD (k - t) 0)‖)).sum :=
    walk_back (fun q => Q (W.getD q 0)) k (k - jw)
  rw [hw, backWalk, foldl_add_eval (fun q => dist P (W.getD q 0) (W.getD (q - 1) 0)), evalF_zero,
    zero_add, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp]
  rw [hdist _ _ (hW _) (hW _)]

/-! ### The pattern from a side that is not served -/

theorem not_served_split {lam : ℝ} {p : V} {A C : List V} (hns : ¬ SideServed lam p A C)
    (hA : walkLen p A ≤ lam) {Cw Cs : List V} (hC : C = Cw ++ Cs) (hAe : A = [] → Cw = [] ∨ Cs = [])
    (hw : walkLen p (A ++ Cw) ≤ lam) :
    Cs ≠ [] ∧ ∀ B xk F, Cs = B ++ xk :: F →
      lam < (serverStart p A).2 + ‖xk - (serverStart p A).1‖ +
        max (walkLen xk B.reverse) (walkLen xk F) := by
  refine ⟨fun h => hns ⟨hA, Cw, Cs, hC, hAe, hw, Or.inl h⟩, fun B xk F hCs => ?_⟩
  by_contra hle
  exact hns ⟨hA, Cw, Cs, hC, hAe, hw, Or.inr ⟨B, xk, F, hCs, not_lt.mp hle⟩⟩

/-- The arrival of a later server of `A` is not earlier than that of the first one. -/
theorem arr_ge (L : List ℕ) (Q : ℕ → V) (p z : V) (l : ℕ) (hl : l < L.length) (a0 : ℕ)
    (As : List ℕ) (hL : L = a0 :: As) :
    ‖Q a0 - p‖ + ‖z - Q a0‖ ≤ walkLen p ((L.map Q).take (l + 1)) + ‖Q L[l] - z‖ := by
  subst hL
  rcases l with _ | l
  · simp only [List.map_cons, List.take_succ_cons, List.take_zero, walkLen, List.getElem_cons_zero]
    rw [norm_sub_rev z]
    linarith
  · have hl' : l < As.length := by simpa using hl
    simp only [List.map_cons, List.take_succ_cons, walkLen, List.getElem_cons_succ]
    have h1 := norm_le_walkLen_take (As.map Q) (Q a0) l (by simpa using hl')
    rw [List.getElem_map] at h1
    linarith [norm_sub_le_norm_sub_add_norm_sub z (Q As[l]) (Q a0), norm_sub_rev z (Q As[l])]

/-- The pattern in terms of the point map `Q` of the indices: walker row for some `J`, server rows for
some split `k0` for every `jw`. -/
theorem core (P : Params) (x : ℕ → ℝ) (Q : ℕ → V)
    (hdist : ∀ a b, a < P.n → b < P.n → evalF (dist P a b) x = 10000 * ‖Q b - Q a‖)
    (lam : ℝ) (hK : evalF (formK P) x = 10000 * (1 + lam)) {i : ℕ} (hi : i < P.n) (s : Struct)
    (hAlt : ∀ a ∈ s.A, a < P.n) (hWlt : ∀ a ∈ s.W, a < P.n) (hm : 1 ≤ s.m)
    (hWlen : s.W.length = s.m) (hwalkA : walkLen (Q i) (s.A.map Q) ≤ lam)
    (hns : ¬ SideServed lam (Q i) (s.A.map Q) ((List.range s.m).map (fun q => Q (s.W.getD q 0)))) :
    ∃ J ∈ jList s, AllHold [ge ((walkerT P i s.A s.W).getD J Form.zero) (formK P) true] x ∧
      ∀ jw ∈ jwList s J, ∃ k0 ∈ k0List s jw,
        AllHold (serverLate P i s.A s.W (walkerTA P i s.A) jw k0) x := by
  classical
  have hn0 : 0 < P.n := by omega
  have hWg : ∀ q, s.W.getD q 0 < P.n := by
    intro q
    rw [List.getD_eq_getElem?_getD]
    cases h : s.W[q]? with
    | none => simpa using hn0
    | some a => simpa using hWlt a (List.mem_of_getElem? h)
  obtain ⟨y, hy⟩ : ∃ y : ℕ → V, y = fun q => Q (s.W.getD q 0) := ⟨_, rfl⟩
  have hyq : ∀ q, Q (s.W.getD q 0) = y q := fun q => by rw [hy]
  rw [← hy] at hns
  -- walker times
  have hT : ∀ J, 1 ≤ J → J ≤ s.m → evalF ((walkerT P i s.A s.W).getD J Form.zero) x =
      10000 * (1 + walkLen (Q i) (s.A.map Q ++ (List.range J).map y)) := by
    intro J hJ1 hJm
    obtain ⟨h1, h2, h3⟩ := foldA_eval P x Q hdist s.A (Form.cnst D) i hi hAlt
    obtain ⟨R, hR1, hR2, hR3⟩ := foldW_eval P x Q hdist s.W [(s.A.foldl (stepA P) (Form.cnst D, i)).1]
      (s.A.foldl (stepA P) (Form.cnst D, i)).1 (s.A.foldl (stepA P) (Form.cnst D, i)).2 h2 hWlt
    obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have hWt : (s.W.take (J' + 1)).map Q = (List.range (J' + 1)).map y := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_take, List.length_range]
        omega
      · intro t ht1 ht2
        simp only [List.getElem_map, List.getElem_take, List.getElem_range, ← hyq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at ht1; omega)]
        rfl
    rw [walkerT_eq, hR1, List.singleton_append, List.getD_cons_succ, hR3 J' (by omega), h1, h3,
      evalF_cnst, walkLen_append, hWt]
    simp only [D]
    push_cast
    ring
  -- times of the points of A
  have hta : ∀ l, l < s.A.length → evalF ((walkerTA P i s.A).getD l Form.zero) x =
      10000 * (1 + walkLen (Q i) ((s.A.map Q).take (l + 1))) := by
    intro l hl
    obtain ⟨R, hR1, hR2, hR3⟩ := foldW_eval P x Q hdist s.A [] (Form.cnst D) i hi hAlt
    rw [walkerTA_eq, hR1, List.nil_append, hR3 l hl, evalF_cnst, List.map_take]
    simp only [D]
    push_cast
    ring
  -- the server of the side
  obtain ⟨srv, hsrv⟩ : ∃ srv : V → ℝ, srv = fun z => (serverStart (Q i) (s.A.map Q)).2 +
      ‖z - (serverStart (Q i) (s.A.map Q)).1‖ := ⟨_, rfl⟩
  -- non-service at every split
  have hsplit : ∀ jw, jw < s.m → walkLen (Q i) (s.A.map Q ++ (List.range jw).map y) ≤ lam →
      (s.A = [] → jw = 0) → ∀ k, jw ≤ k → k < s.m →
        lam < srv (y k) + max (walkLen (y k) ((List.range (k - jw)).map (fun t => y (k - t - 1))))
          (walkLen (y k) ((List.range (s.m - 1 - k)).map (fun t => y (k + t + 1)))) := by
    intro jw hjw hw hA0 k hjk hkm
    have hC : (List.range s.m).map y =
        (List.range jw).map y ++ (List.range (s.m - jw)).map (fun t => y (jw + t)) := by
      rw [← map_range_add y jw (s.m - jw), Nat.add_sub_cancel' hjw.le]
    have hAe : s.A.map Q = [] → (List.range jw).map y = [] ∨
        (List.range (s.m - jw)).map (fun t => y (jw + t)) = [] := by
      intro h
      left
      rw [hA0 (List.map_eq_nil_iff.mp h)]
      rfl
    obtain ⟨-, hall⟩ := not_served_split hns hwalkA hC hAe hw
    have hCs : (List.range (s.m - jw)).map (fun t => y (jw + t)) =
        (List.range (k - jw)).map (fun t => y (jw + t)) ++
          y k :: (List.range (s.m - 1 - k)).map (fun t => y (k + t + 1)) := by
      rw [show s.m - jw = (k - jw) + 1 + (s.m - 1 - k) by omega, map_range_split]
      have e1 : y (jw + (k - jw)) = y k := by rw [show jw + (k - jw) = k by omega]
      have e2 : (List.range (s.m - 1 - k)).map (fun t => y (jw + (k - jw + 1 + t))) =
          (List.range (s.m - 1 - k)).map (fun t => y (k + t + 1)) := by
        apply List.map_congr_left
        intro t _
        rw [show jw + (k - jw + 1 + t) = k + t + 1 by omega]
      rw [e1, e2]
    have h := hall _ _ _ hCs
    simp only [rev_map_range] at h
    have hrev : (List.range (k - jw)).map (fun t => y (jw + (k - jw - 1 - t))) =
        (List.range (k - jw)).map (fun t => y (k - t - 1)) := by
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      rw [show jw + (k - jw - 1 - t) = k - t - 1 by omega]
    rw [hrev] at h
    rw [hsrv]
    exact h
  -- the walker is late at the end of the window
  have hAll : lam < walkLen (Q i) (s.A.map Q ++ (List.range s.m).map y) := by
    by_contra h
    push Not at h
    exact hns ⟨hwalkA, (List.range s.m).map y, [], by simp, fun _ => Or.inr rfl, h, Or.inl rfl⟩
  -- the split `k0` for a given `jw`
  have hk0 : ∀ jw, jw < s.m → walkLen (Q i) (s.A.map Q ++ (List.range jw).map y) ≤ lam →
      (s.A = [] → jw = 0) →
        ∃ k0 ∈ k0List s jw, AllHold (serverLate P i s.A s.W (walkerTA P i s.A) jw k0) x := by
    intro jw hjw hw hA0
    have hs := hsplit jw hjw hw hA0
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k => srv (y k) +
        walkLen (y k) ((List.range (k - jw)).map (fun t => y (k - t - 1))) := ⟨_, rfl⟩
    have hstep : ∀ k, jw ≤ k → g k ≤ g (k + 1) := by
      intro k hjk
      have hl : (List.range (k + 1 - jw)).map (fun t => y (k + 1 - t - 1)) =
          y k :: (List.range (k - jw)).map (fun t => y (k - t - 1)) := by
        rw [show k + 1 - jw = (k - jw) + 1 by omega, List.range_succ_eq_map, List.map_cons,
          List.map_map]
        congr 1
        apply List.map_congr_left
        intro t _
        simp only [Function.comp, Nat.succ_eq_add_one]
        congr 1
        omega
      rw [hg]
      simp only [hl, walkLen, hsrv]
      linarith [norm_sub_le_norm_sub_add_norm_sub (y k) (y (k + 1)) (serverStart (Q i) (s.A.map Q)).1,
        norm_sub_rev (y k) (y (k + 1))]
    have hmono : ∀ a b, jw ≤ a → a ≤ b → g a ≤ g b := by
      intro a b ha hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hab ih => exact ih.trans (hstep b (ha.trans hab))
    have hex : ∃ k, jw ≤ k ∧ (s.m ≤ k ∨ lam < g k) := ⟨s.m, hjw.le, Or.inl le_rfl⟩
    obtain ⟨hk1a, hk1b⟩ := Nat.find_spec hex
    have hk1m : Nat.find hex ≤ s.m := Nat.find_min' hex ⟨hjw.le, Or.inl le_rfl⟩
    refine ⟨(Nat.find hex : ℤ) - 1, ?_, ?_⟩
    · simp only [k0List, List.mem_map, List.mem_range]
      exact ⟨Nat.find hex - jw, by omega, by simp only [Int.ofNat_eq_natCast]; omega⟩
    · intro row hrow
      simp only [serverLate, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        decide_eq_true_eq, Int.ofNat_eq_natCast] at hrow
      obtain ⟨k, ⟨hkW, hjk⟩, af, haf, rfl⟩ := hrow
      rw [hWlen] at hkW
      have harr : 10000 * (1 + srv (y k)) ≤ evalF af x := by
        by_cases hA0' : s.A = []
        · simp only [hA0', ↓reduceIte, List.mem_singleton] at haf
          subst haf
          rw [evalF_add, evalF_cnst, hdist _ _ (hWg k) hi, hyq, hsrv, hA0']
          simp only [List.map_nil, serverStart, D]
          rw [norm_sub_rev (y k)]
          push_cast
          linarith
        · simp only [hA0', ↓reduceIte] at haf
          obtain ⟨⟨a, l⟩, hal, rfl⟩ := List.mem_map.mp haf
          obtain ⟨hl, ha⟩ := List.mem_zipIdx' hal
          have ha' : a = s.A[l]'hl := ha
          subst ha'
          obtain ⟨a0, As, hAs⟩ := List.exists_cons_of_ne_nil hA0'
          have hss : serverStart (Q i) (s.A.map Q) = (Q a0, ‖Q a0 - Q i‖) := by
            rw [hAs]
            rfl
          rw [evalF_add, hta l hl, hdist _ _ (hWg k) (hAlt _ (List.getElem_mem hl)), hyq, hsrv]
          simp only [hss]
          have := arr_ge s.A Q (Q i) (y k) l hl a0 As hAs
          linarith
      rw [holds_ge_true, hK, evalF_add]
      split_ifs with hkk
      · -- the forward walk is late
        rw [fwdWalk_eval P x Q hdist s.W hWg k, hWlen]
        simp only [hyq]
        have hlt : k < Nat.find hex := by omega
        have hnot := Nat.find_min hex hlt
        have hgk : g k ≤ lam := by
          by_contra hc
          exact hnot ⟨hjk, Or.inr (not_le.mp hc)⟩
        rw [hg] at hgk
        have h := hs k hjk hkW
        have h' : lam < srv (y k) +
            walkLen (y k) ((List.range (s.m - 1 - k)).map (fun t => y (k + t + 1))) := by
          rcases le_total (walkLen (y k) ((List.range (k - jw)).map (fun t => y (k - t - 1))))
            (walkLen (y k) ((List.range (s.m - 1 - k)).map (fun t => y (k + t + 1)))) with hb | hb
          · rwa [max_eq_right hb] at h
          · rw [max_eq_left hb] at h
            simp only at hgk
            linarith
        linarith
      · -- the back walk is late
        rw [backWalk_eval P x Q hdist s.W hWg jw k]
        simp only [hyq]
        have hk1lt : Nat.find hex < s.m := by omega
        have hgk1 : lam < g (Nat.find hex) := hk1b.resolve_left (by omega)
        have hgk := hmono _ _ hk1a (by omega : Nat.find hex ≤ k)
        have hgk' : g k = srv (y k) +
            walkLen (y k) ((List.range (k - jw)).map (fun t => y (k - t - 1))) := by rw [hg]
        linarith
  -- the walker index
  by_cases hA0 : s.A = []
  · refine ⟨s.m, by simp [jList, hA0], ?_, ?_⟩
    · intro row hrow
      rw [List.mem_singleton] at hrow
      subst hrow
      rw [holds_ge_true, hK, hT s.m hm le_rfl]
      linarith
    · intro jw hjw
      simp only [jwList, hA0, ↓reduceIte, List.mem_singleton] at hjw
      subst hjw
      exact hk0 0 (by omega) (by simpa using hwalkA) (fun _ => rfl)
  · have hex : ∃ j, 1 ≤ j ∧ lam < walkLen (Q i) (s.A.map Q ++ (List.range j).map y) := ⟨s.m, hm, hAll⟩
    obtain ⟨hJ1, hJlate⟩ := Nat.find_spec hex
    have hJm : Nat.find hex ≤ s.m := Nat.find_min' hex ⟨hm, hAll⟩
    refine ⟨Nat.find hex, ?_, ?_, ?_⟩
    · simp only [jList, hA0, ↓reduceIte, List.mem_filter, List.mem_range, decide_eq_true_eq]
      omega
    · intro row hrow
      rw [List.mem_singleton] at hrow
      subst hrow
      rw [holds_ge_true, hK, hT _ hJ1 hJm]
      linarith
    · intro jw hjw
      simp only [jwList, hA0, ↓reduceIte, List.mem_range] at hjw
      apply hk0 jw (by omega) _ (fun h => absurd h hA0)
      rcases Nat.eq_zero_or_pos jw with h0 | h0
      · subst h0
        simpa using hwalkA
      · have := Nat.find_min hex hjw
        push Not at this
        exact this h0

/-! ### The true sides and the generator's structures -/

theorem circlePt_theta_mod (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * π)
    (a : ℕ) : circlePt e (θ (a % n)) = circlePt e (θ a) := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  generalize a / n = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a % n + n * (q + 1) = (a % n + n * q) + n by ring, hper, circlePt_add_two_pi, ih]

theorem pt_mod (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (hn : 0 < n) {θ : ℕ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * π)
    (a : ℕ) : pt e θ n (a % n) = circlePt e (θ a) := by
  simp only [pt, Nat.mod_lt a hn, ↓reduceIte, circlePt_theta_mod e hper]

/-- A side as lists: `sideA` is the first `r` points, `sideC` the next `m`, and the walk through `sideA` is
within `Λ`. -/
theorem side_shape (e' : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ) (φ : ℕ → ℝ) (n : ℕ) (closed : Bool)
    (hlo : ∀ s, 1 ≤ s → s ≤ n - 1 → φ0 ≤ φ s)
    (hmono : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n - 1 → φ s ≤ φ t) :
    (sideA e' φ0 φ n).length + (sideC e' φ0 φ n closed).length ≤ n - 1 ∧
    sideA e' φ0 φ n = (List.range (sideA e' φ0 φ n).length).map (fun t => circlePt e' (φ (t + 1))) ∧
    sideC e' φ0 φ n closed = (List.range (sideC e' φ0 φ n closed).length).map
      (fun q => circlePt e' (φ ((sideA e' φ0 φ n).length + q + 1))) ∧
    walkLen (circlePt e' φ0) (sideA e' φ0 φ n) ≤ bigLambda V := by
  classical
  set Λ := bigLambda V with hΛ
  set L := perimeter e' / 2 with hL
  set o : ℕ → ℝ := fun s => arcLen e' φ0 (φ s) with ho
  have hΛ0 : 0 ≤ Λ := by
    have := le_bigLambda (V := V) (u := 0) (v := 0) (by simp) (by simp)
    simpa using this
  have homono : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n - 1 → o s ≤ o t := fun s t h1 h2 h3 =>
    arcLen_mono e' (hlo s h1 (by omega)) (hmono s t h1 h2 h3)
  obtain ⟨r, hrn, hAin, hAout⟩ : ∃ r, r ≤ n - 1 ∧ (∀ s, 1 ≤ s → s ≤ r → o s ≤ Λ) ∧
      (∀ s, r < s → s ≤ n - 1 → ¬ o s ≤ Λ) := by
    refine ⟨Nat.findGreatest (fun s => o s ≤ Λ) (n - 1), Nat.findGreatest_le _, ?_,
      fun s h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
    intro s hs1 hsr
    have hP := Nat.findGreatest_of_ne_zero rfl
      (by omega : Nat.findGreatest (fun s => o s ≤ Λ) (n - 1) ≠ 0)
    exact (homono s _ hs1 hsr (Nat.findGreatest_le _)).trans hP
  obtain ⟨b, hbn, hrb, hCin, hCout⟩ : ∃ b, b ≤ n - 1 ∧ r ≤ b ∧
      (∀ s, r < s → s ≤ b → (if closed then o s ≤ L else o s < L)) ∧
      (∀ s, b < s → s ≤ n - 1 → ¬ (if closed then o s ≤ L else o s < L)) := by
    refine ⟨Nat.findGreatest (fun s => s ≤ r ∨ (if closed then o s ≤ L else o s < L)) (n - 1),
      Nat.findGreatest_le _, Nat.le_findGreatest hrn (Or.inl le_rfl), ?_,
      fun s h1 h2 h => Nat.findGreatest_is_greatest h1 h2 (Or.inr h)⟩
    intro s h1 h2
    rcases Nat.findGreatest_spec (P := fun s => s ≤ r ∨ (if closed then o s ≤ L else o s < L)) hrn
      (Or.inl le_rfl) with h | h
    · omega
    · exact window_mono (homono s _ (by omega) h2 (Nat.findGreatest_le _)) h
  have hsideA : sideA e' φ0 φ n = (List.range' 1 r).map (fun s => circlePt e' (φ s)) := by
    unfold sideA
    rw [map_succ_range_eq, show n - 1 = 0 + r + (n - 1 - r) by omega,
      filter_range'_eq _ 1 0 r (n - 1 - r)]
    · intro s h1 h2; omega
    · intro s h1 h2; exact decide_eq_true (hAin s (by omega) (by omega))
    · intro s h1 h2; exact decide_eq_false (hAout s (by omega) (by omega))
  have hsideC : sideC e' φ0 φ n closed =
      (List.range' (r + 1) (b - r)).map (fun s => circlePt e' (φ s)) := by
    unfold sideC
    rw [map_succ_range_eq, show n - 1 = r + (b - r) + (n - 1 - b) by omega,
      filter_range'_eq _ 1 r (b - r) (n - 1 - b), Nat.add_comm 1 r]
    · intro s h1 h2
      exact decide_eq_false (fun h => absurd h.1 (not_lt.mpr (hAin s (by omega) (by omega))))
    · intro s h1 h2
      exact decide_eq_true ⟨not_le.mp (hAout s (by omega) (by omega)), hCin s (by omega) (by omega)⟩
    · intro s h1 h2
      exact decide_eq_false (fun h => hCout s (by omega) (by omega) h.2)
  have hlA : (sideA e' φ0 φ n).length = r := by rw [hsideA]; simp
  have hlC : (sideC e' φ0 φ n closed).length = b - r := by rw [hsideC]; simp
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hlA, hsideA, List.range'_eq_map_range, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp]
    rw [Nat.add_comm 1 t]
  · rw [hlA, hlC, hsideC, List.range'_eq_map_range, List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp]
    rw [show r + 1 + t = r + t + 1 by omega]
  · rw [hsideA]
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      simpa [walkLen] using hΛ0
    · calc _ ≤ arcLen e' φ0 (φ r) := walkLen_range'_le e' φ (φ r) r 1 φ0 (hlo r h0 hrn)
            (fun s h1 h2 => ⟨hlo s h1 (by omega), hmono s r h1 (by omega) hrn⟩)
            (fun s t h1 h2 h3 => hmono s t h1 h2 (by omega))
        _ ≤ Λ := hAin r h0 le_rfl

/-- The two true sides of point `i` in terms of the indices of the points. -/
theorem side_data (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (hn : 0 < n) {θ : ℕ → ℝ} (hc : Config e n θ) {i : ℕ}
    {side : ℕ} (hside : side < 2) :
    trueR e θ n i side + trueM e θ n i side ≤ n - 1 ∧
    sideAof e θ n i side = (List.range (trueR e θ n i side)).map
      (fun t => pt e θ n (if side = 0 then (i + (t + 1)) % n else (i + n - (t + 1)) % n)) ∧
    sideCof e θ n i side = (List.range (trueM e θ n i side)).map
      (fun q => pt e θ n (if side = 0 then (i + (trueR e θ n i side + q + 1)) % n
        else (i + n - (trueR e θ n i side + q + 1)) % n)) ∧
    walkLen (circlePt e (θ i)) (sideAof e θ n i side) ≤ bigLambda V := by
  rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl
  · simp only [sideAof, sideCof, trueR, trueM, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := side_shape e (θ i) (fun s => θ (i + s)) n true
      (fun s _ _ => hc.mono.monotone (by omega)) (fun s t _ hst _ => hc.mono.monotone (by omega))
    refine ⟨h1, ?_, ?_, h4⟩
    · conv_lhs => rw [h2]
      apply List.map_congr_left
      intro t _
      rw [pt_mod e hn hc.per]
    · conv_lhs => rw [h3]
      apply List.map_congr_left
      intro t _
      rw [pt_mod e hn hc.per]
  · simp only [sideAof, sideCof, trueR, trueM, one_ne_zero, ↓reduceIte]
    have hpt : ∀ a, circlePt (e.trans conjL) (2 * π - θ a) = circlePt e (θ a) := by
      intro a
      have h := circlePt_add_two_pi e (θ a - 2 * π)
      rw [sub_add_cancel] at h
      rw [circlePt_conj, show -(2 * π - θ a) = θ a - 2 * π by ring, h]
    obtain ⟨h1, h2, h3, h4⟩ := side_shape (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n false
      (fun s _ _ => by
        have h1 := hc.mono.monotone (show i + n - s ≤ i + n by omega)
        have h2 := hc.per i
        linarith)
      (fun s t _ hst _ => by
        have h1 := hc.mono.monotone (show i + n - t ≤ i + n - s by omega)
        linarith)
    refine ⟨h1, ?_, ?_, ?_⟩
    · conv_lhs => rw [h2]
      apply List.map_congr_left
      intro t _
      rw [pt_mod e hn hc.per, hpt]
    · conv_lhs => rw [h3]
      apply List.map_congr_left
      intro t _
      rw [pt_mod e hn hc.per, hpt]
    · rw [circlePt_conj, neg_neg] at h4
      exact h4

/-- The fields of a generated structure. -/
theorem struct_fields (P : Params) (i : ℕ) (s : Struct) (hs : s ∈ structures P i) :
    s.r + s.m ≤ P.n - 1 ∧
    s.A = (List.range s.r).map
      (fun k => if s.side = 0 then (i + (k + 1)) % P.n else (i + P.n - (k + 1)) % P.n) ∧
    s.W = (List.range s.m).map (fun q => if s.side = 0 then (i + (s.r + q + 1)) % P.n
      else (i + P.n - (s.r + q + 1)) % P.n) := by
  simp only [structures, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hs
  obtain ⟨side, -, r, hr, m, ⟨hmn, hm2, hmr⟩, rfl⟩ := hs
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · rw [← List.map_take, List.take_range, min_eq_left (by omega)]
  · apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
      omega
    · intro q h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

end PatternAux

set_option linter.unusedVariables false in
/-- Lemma W4 failure pattern: a side with at least two window points that is not served makes some walker index
`J` late, and for every `jw` some split `k0` makes the server late at every remaining window point. The rows are
those of the generator for the structure with the true `(side, r, m)`. -/
theorem unserved_pattern (P : Params) (hn : P.n = 9) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ)
    (hnd : Nondegenerate e P.n θ) (hlam0 : bigLambda V ≤ perimeter e / 2) {i : ℕ} (hi : i < P.n)
    {side : ℕ} (hside : side < 2) {s : Struct} (hs : s ∈ structures P i) (hss : s.side = side)
    (hsr : s.r = trueR e θ P.n i side) (hsm : s.m = trueM e θ P.n i side) (hm : 2 ≤ s.m)
    (hns : ¬ SideServed (bigLambda V) (circlePt e (θ i)) (sideAof e θ P.n i side) (sideCof e θ P.n i side)) :
    ∃ J ∈ jList s, AllHold [ge ((walkerT P i s.A s.W).getD J Form.zero) (formK P) true] (chordX P e θ) ∧
      ∀ jw ∈ jwList s J, ∃ k0 ∈ k0List s jw,
        AllHold (serverLate P i s.A s.W (walkerTA P i s.A) jw k0) (chordX P e θ) := by
  have hn2 : 2 ≤ P.n := by omega
  obtain ⟨-, hsA, hsW⟩ := PatternAux.struct_fields P i s hs
  obtain ⟨-, hdA, hdC, hdw⟩ := PatternAux.side_data (V := V) e (by omega) hc (i := i) hside
  have hpi : pt e θ P.n i = circlePt e (θ i) := by simp [pt, hi]
  have hAQ : s.A.map (pt e θ P.n) = sideAof e θ P.n i side := by
    rw [hdA, hsA, List.map_map, hss, hsr]
    rfl
  have hWQ : (List.range s.m).map (fun q => pt e θ P.n (s.W.getD q 0)) = sideCof e θ P.n i side := by
    rw [hdC, ← hsm, ← hsr]
    apply List.map_congr_left
    intro q hq
    rw [List.mem_range] at hq
    rw [hsW, hss]
    simp [List.getD_eq_getElem?_getD, hq]
  refine PatternAux.core P (chordX P e θ) (pt e θ P.n)
    (fun a b ha hb => dist_eval P e θ hn2 (by omega) (by omega)) (bigLambda V)
    (PatternAux.evalF_formK P e θ hc) hi s ?_ ?_ (by omega) ?_ ?_ ?_
  · intro a ha
    rw [hsA] at ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> exact Nat.mod_lt _ (by omega)
  · intro a ha
    rw [hsW] at ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> exact Nat.mod_lt _ (by omega)
  · rw [hsW]
    simp
  · rw [hAQ, hpi]
    exact hdw
  · rw [hAQ, hWQ, hpi]
    exact hns

end Chord

end FreezeTag
