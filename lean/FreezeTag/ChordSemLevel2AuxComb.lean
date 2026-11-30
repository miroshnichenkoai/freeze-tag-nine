import Mathlib
import FreezeTag.ChordGen

/-!
# Level 2, combinatorial part: `combOrder` lists the points by angle

For nine points `θ 0 < ... < θ 8` (`θ (k + 9) = θ k + 2π`) and the counts `B j` of points after `j` at angle
below `θ j + π`, the antipode of point `j` lies strictly inside the gap after the lifted index `cc B j = j + B j`.
`psi` is the angle of each of the 18 points in the window `[θ 0, θ 0 + 2π)`; `combOrder_good`: the output of
`combOrder` has 18 entries, all below 18, strictly increasing in `psi`.
-/

open Real

namespace FreezeTag.Chord.L2

/-- The lifted index of the last point before the antipode of point `j`. -/
def cc (B : ℕ → ℕ) (j : ℕ) : ℕ := j + B (j % 9)

/-- The angle of each of the 18 points (`u < 9`: `p_u`, `9 + j`: `-p_j`) in the window `[θ 0, θ 0 + 2π)`. -/
noncomputable def psi (θ : ℕ → ℝ) (B : ℕ → ℕ) (u : ℕ) : ℝ :=
  if u < 9 then θ u else θ (u - 9) + π - ((cc B (u - 9) / 9 : ℕ) : ℝ) * (2 * π)

theorem theta_add_mul {θ : ℕ → ℝ} (hper : ∀ k, θ (k + 9) = θ k + 2 * π) (k t : ℕ) :
    θ (k + 9 * t) = θ k + (t : ℝ) * (2 * π) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show k + 9 * (t + 1) = (k + 9 * t) + 9 by ring, hper, ih]
    push_cast
    ring

theorem theta_mod {θ : ℕ → ℝ} (hper : ∀ k, θ (k + 9) = θ k + 2 * π) (j : ℕ) :
    θ j = θ (j % 9) + ((j / 9 : ℕ) : ℝ) * (2 * π) := by
  conv_lhs => rw [← Nat.mod_add_div j 9]
  exact theta_add_mul hper _ _

theorem cc_eq (B : ℕ → ℕ) (j : ℕ) : cc B j = (j % 9 + B (j % 9)) + 9 * (j / 9) := by
  unfold cc
  have := Nat.mod_add_div j 9
  omega

theorem cc_lt9 (B : ℕ → ℕ) {j : ℕ} (hj : j < 9) : cc B j = j + B j := by
  unfold cc
  rw [Nat.mod_eq_of_lt hj]

theorem cc_add9 (B : ℕ → ℕ) (j : ℕ) : cc B (j + 9) = cc B j + 9 := by
  unfold cc
  rw [Nat.add_mod_right]
  ring

theorem cc_mod (B : ℕ → ℕ) (j : ℕ) : cc B j % 9 = cc B (j % 9) % 9 := by
  rw [cc_eq, cc_lt9 B (Nat.mod_lt _ (by norm_num))]
  omega

section

variable {θ : ℕ → ℝ} {B : ℕ → ℕ}

theorem cc_spec (hper : ∀ k, θ (k + 9) = θ k + 2 * π)
    (hB : ∀ j < 9, B j ≤ 8 ∧ θ (j + B j) < θ j + π ∧ θ j + π < θ (j + B j + 1)) (j : ℕ) :
    θ (cc B j) < θ j + π ∧ θ j + π < θ (cc B j + 1) := by
  have hr := Nat.mod_lt j (show 0 < 9 by norm_num)
  obtain ⟨_, h1, h2⟩ := hB (j % 9) hr
  have e1 : θ (cc B j) = θ (j % 9 + B (j % 9)) + ((j / 9 : ℕ) : ℝ) * (2 * π) := by
    rw [cc_eq, theta_add_mul hper]
  have e2 : θ (cc B j + 1) = θ (j % 9 + B (j % 9) + 1) + ((j / 9 : ℕ) : ℝ) * (2 * π) := by
    rw [cc_eq, show j % 9 + B (j % 9) + 9 * (j / 9) + 1 = (j % 9 + B (j % 9) + 1) + 9 * (j / 9) by ring,
      theta_add_mul hper]
  have e3 := theta_mod hper j
  constructor <;> linarith

theorem cc_le (hB : ∀ j < 9, B j ≤ 8 ∧ θ (j + B j) < θ j + π ∧ θ j + π < θ (j + B j + 1)) (j : ℕ) :
    cc B j ≤ j + 8 := by
  have := (hB (j % 9) (Nat.mod_lt _ (by norm_num))).1
  unfold cc
  omega

theorem cc_mono (hθ : StrictMono θ) (hper : ∀ k, θ (k + 9) = θ k + 2 * π)
    (hB : ∀ j < 9, B j ≤ 8 ∧ θ (j + B j) < θ j + π ∧ θ j + π < θ (j + B j + 1)) {j j' : ℕ} (h : j ≤ j') :
    cc B j ≤ cc B j' := by
  have h1 := (cc_spec hper hB j).1
  have h2 := (cc_spec hper hB j').2
  have h3 : θ j ≤ θ j' := hθ.monotone h
  have h4 : θ (cc B j) < θ (cc B j' + 1) := by linarith
  have := hθ.lt_iff_lt.mp h4
  omega

theorem psi_anti (hper : ∀ k, θ (k + 9) = θ k + 2 * π) (j : ℕ) :
    psi θ B (9 + j % 9) = θ j + π - ((cc B j / 9 : ℕ) : ℝ) * (2 * π) := by
  have hlt : j % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have hc : cc B j / 9 = cc B (j % 9) / 9 + j / 9 := by
    have h1 := cc_eq B j
    have h2 := cc_lt9 B hlt
    omega
  unfold psi
  have h9 : ¬ (9 + j % 9 < 9) := by omega
  simp only [h9, ↓reduceIte]
  rw [show 9 + j % 9 - 9 = j % 9 by omega, hc, theta_mod hper j]
  push_cast
  ring

theorem psi_pt (j : ℕ) (hj : j < 9) : psi θ B j = θ j := by
  unfold psi
  simp only [hj, ite_true]

theorem psi_range (hθ : StrictMono θ) (hper : ∀ k, θ (k + 9) = θ k + 2 * π)
    (hB : ∀ j < 9, B j ≤ 8 ∧ θ (j + B j) < θ j + π ∧ θ j + π < θ (j + B j + 1)) (u : ℕ) (hu : u < 18) :
    θ 0 ≤ psi θ B u ∧ psi θ B u < θ 0 + 2 * π := by
  have h9 : θ 9 = θ 0 + 2 * π := by simpa using hper 0
  by_cases h : u < 9
  · rw [psi_pt u h]
    exact ⟨hθ.monotone (Nat.zero_le u), by rw [← h9]; exact hθ (by omega)⟩
  · have hu' : u = 9 + (u - 9) % 9 := by omega
    rw [hu', psi_anti hper]
    set j := u - 9
    set T := cc B j
    obtain ⟨h1, h2⟩ := cc_spec hper hB j
    have e1 : θ T = θ (T % 9) + ((T / 9 : ℕ) : ℝ) * (2 * π) := theta_mod hper T
    have e2 : θ (T + 1) = θ (T % 9 + 1) + ((T / 9 : ℕ) : ℝ) * (2 * π) := by
      rw [show T + 1 = (T % 9 + 1) + 9 * (T / 9) by omega, theta_add_mul hper]
    have e3 : θ 0 ≤ θ (T % 9) := hθ.monotone (Nat.zero_le _)
    have e4 : θ (T % 9 + 1) ≤ θ 9 := hθ.monotone (by omega)
    constructor <;> linarith

/-- A block of consecutive antipodes whose lifted indices all equal `T`: they lie in the gap `T % 9`, in order. -/
theorem block_good (hθ : StrictMono θ) (hper : ∀ k, θ (k + 9) = θ k + 2 * π)
    (hB : ∀ j < 9, B j ≤ 8 ∧ θ (j + B j) < θ j + π ∧ θ j + π < θ (j + B j + 1)) {a st len T : ℕ}
    (hT : T % 9 = a) (hq : ∀ q < len, cc B (st + q) = T) :
    (∀ x ∈ (List.range len).map (fun q => 9 + (st + q) % 9),
      9 ≤ x ∧ x < 18 ∧ θ a < psi θ B x ∧ psi θ B x < θ (a + 1)) ∧
    ((List.range len).map (fun q => 9 + (st + q) % 9)).Pairwise (fun x y => psi θ B x < psi θ B y) := by
  have key : ∀ q < len, psi θ B (9 + (st + q) % 9) = θ (st + q) + π - ((T / 9 : ℕ) : ℝ) * (2 * π) := by
    intro q hq'
    rw [psi_anti hper, hq q hq']
  have hTa : θ T = θ a + ((T / 9 : ℕ) : ℝ) * (2 * π) := by rw [theta_mod hper T, hT]
  have hTa1 : θ (T + 1) = θ (a + 1) + ((T / 9 : ℕ) : ℝ) * (2 * π) := by
    rw [show T + 1 = (a + 1) + 9 * (T / 9) by omega, theta_add_mul hper]
  constructor
  · intro x hx
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hq'
    have hs := cc_spec hper hB (st + q)
    rw [hq q hq'] at hs
    rw [key q hq']
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> linarith [hs.1, hs.2]
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro q q' hq1 hq2 hlt
    rw [List.mem_range] at hq1 hq2
    rw [key q hq1, key q' hq2]
    have := hθ (show st + q < st + q' by omega)
    linarith

end

theorem perm_rot (st : ℕ) (h : st < 9) :
    ((List.range 9).map (fun q => (st + q) % 9)).Perm (List.range 9) := by
  interval_cases st <;> decide

theorem countP_range_le (p : ℕ → Bool) (q : ℕ) (hall : ∀ q', q ≤ q' → p q' = false) :
    ∀ m, (List.range m).countP p ≤ q := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : q ≤ m
    · rw [List.range_succ, List.countP_append, List.countP_singleton, hall m hm]
      simpa using ih
    · have := @List.countP_le_length _ p (List.range (m + 1))
      rw [List.length_range] at this
      omega

/-- For a predicate closed downwards, the count over `range m` bounds the true indices. -/
theorem of_lt_countP (p : ℕ → Bool) (hp : ∀ q q', q ≤ q' → p q' = true → p q = true) (m q : ℕ)
    (hq : q < (List.range m).countP p) : p q = true := by
  by_contra hne
  have hall : ∀ q', q ≤ q' → p q' = false := fun q' hq' => by
    cases h : p q' with
    | false => rfl
    | true => exact absurd (hp q q' hq' h) hne
  have := countP_range_le p q hall m
  omega

theorem lt_countP_of (p : ℕ → Bool) (hp : ∀ q q', q ≤ q' → p q' = true → p q = true) (m q : ℕ)
    (hqm : q < m) (hq : p q = true) : q < (List.range m).countP p := by
  have h1 : (List.range (q + 1)).countP p = q + 1 := by
    rw [List.countP_eq_length.mpr, List.length_range]
    intro x hx
    rw [List.mem_range] at hx
    exact hp x q (by omega) hq
  have h2 := (List.range_sublist.mpr (show q + 1 ≤ m by omega)).countP_le (p := p)
  omega

theorem sum_ite_eq_one (v : ℕ) (hv : v < 9) :
    ((List.range 9).map (fun a => if v = a then 1 else 0)).sum = 1 := by
  interval_cases v <;> decide

theorem sum_filter_len (h : ℕ → ℕ) (hh : ∀ j, h j < 9) (l : List ℕ) :
    ((List.range 9).map (fun a => (l.filter (fun j => h j == a)).length)).sum = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have e : (fun a => ((x :: l).filter (fun j => h j == a)).length) =
        (fun a => (l.filter (fun j => h j == a)).length + (if h x = a then 1 else 0)) := by
      funext a
      rw [List.filter_cons]
      by_cases hx : h x = a
      · simp [hx]
      · simp [hx]
    rw [e, List.sum_map_add, ih, sum_ite_eq_one (h x) (hh x), List.length_cons]

theorem foldl_none (f : Option (List ℕ) → ℕ → Option (List ℕ)) (hnone : ∀ a, f none a = none) :
    ∀ l : List ℕ, l.foldl f none = none := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, hnone, ih]

/-- A fold that only appends `a :: X` at each element `a`. -/
theorem foldl_blocks (f : Option (List ℕ) → ℕ → Option (List ℕ)) (Good : ℕ → List ℕ → Prop)
    (hnone : ∀ a, f none a = none) (l : List ℕ) (hl : l.Nodup)
    (hsome : ∀ a ∈ l, ∀ ord ord', f (some ord) a = some ord' → ∃ X, ord' = ord ++ a :: X ∧ Good a X) :
    ∀ acc ord, l.foldl f (some acc) = some ord →
      ∃ F : ℕ → List ℕ, (∀ a ∈ l, Good a (F a)) ∧ ord = acc ++ l.flatMap (fun a => a :: F a) := by
  induction l with
  | nil =>
    intro acc ord h
    simp only [List.foldl_nil, Option.some.injEq] at h
    exact ⟨fun _ => [], by simp, by simp [h]⟩
  | cons a l ih =>
    intro acc ord h
    rw [List.foldl_cons] at h
    have hl' := List.nodup_cons.mp hl
    cases hfa : f (some acc) a with
    | none =>
      rw [hfa, foldl_none f hnone] at h
      exact absurd h (by simp)
    | some ord1 =>
      rw [hfa] at h
      obtain ⟨X, hX1, hX2⟩ := hsome a (by simp) acc ord1 hfa
      obtain ⟨F', hF'1, hF'2⟩ := ih hl'.2 (fun b hb => hsome b (by simp [hb])) ord1 ord h
      refine ⟨fun b => if b = a then X else F' b, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simpa using hX2
        · have : b ≠ a := fun h => hl'.1 (h ▸ hb)
          simpa [this] using hF'1 b hb
      · have : l.flatMap (fun b => b :: (if b = a then X else F' b)) = l.flatMap (fun b => b :: F' b) := by
          apply List.flatMap_congr
          intro b hb
          have : b ≠ a := fun h => hl'.1 (h ▸ hb)
          simp [this]
        rw [hF'2, hX1, List.flatMap_cons, this]
        simp

/-- The groups of `combOrder`: the points whose antipode lies in gap `a`. -/
def grp (bl : List ℕ) (a : ℕ) : List ℕ := (List.range 9).filter (fun j => (j + bl.getD j 0) % 9 == a)

/-- What the step of `combOrder` appends after point `a`. -/
def BlockGood (θ : ℕ → ℝ) (bl : List ℕ) (a : ℕ) (X : List ℕ) : Prop :=
  X.length = (grp bl a).length ∧
    (∀ x ∈ X, 9 ≤ x ∧ x < 18 ∧ θ a < psi θ (fun j => bl.getD j 0) x ∧ psi θ (fun j => bl.getD j 0) x < θ (a + 1)) ∧
    X.Pairwise (fun x y => psi θ (fun j => bl.getD j 0) x < psi θ (fun j => bl.getD j 0) y)

/-- The output of `combOrder` for counts with the angle property: 18 points, strictly increasing in `psi`. -/
theorem combOrder_good (P : Params) (hn : P.n = 9) (chosen : List (ℕ × ℕ × ℕ)) {θ : ℕ → ℝ}
    (hθ : StrictMono θ) (hper : ∀ k, θ (k + 9) = θ k + 2 * π) {bl : List ℕ}
    (hbl : chosen.map (belowCount P) = bl)
    (hB : ∀ j < 9, bl.getD j 0 ≤ 8 ∧ θ (j + bl.getD j 0) < θ j + π ∧ θ j + π < θ (j + bl.getD j 0 + 1))
    {ord : List ℕ} (hord : combOrder P chosen = some ord) :
    ord.length = 18 ∧ (∀ x ∈ ord, x < 18) ∧
      ord.Pairwise (fun x y => psi θ (fun j => bl.getD j 0) x < psi θ (fun j => bl.getD j 0) y) := by
  unfold combOrder at hord
  simp only [hn] at hord
  rw [hbl] at hord
  split_ifs at hord with hcons
  set B : ℕ → ℕ := fun j => bl.getD j 0 with hBdef
  have hB' : ∀ j < 9, B j ≤ 8 ∧ θ (j + B j) < θ j + π ∧ θ j + π < θ (j + B j + 1) := hB
  have hccg : ∀ j < 9, cc B j = j + bl.getD j 0 := fun j hj => cc_lt9 B hj
  obtain ⟨F, hF, hordF⟩ := foldl_blocks _ (BlockGood θ bl) (fun a => rfl) (List.range 9) List.nodup_range
    (by
      intro a ha ord ord' h
      rw [List.mem_range] at ha
      simp only at h
      split_ifs at h with h1 h2
      · -- all antipodes in gap `a`
        have hall : ∀ j < 9, cc B j % 9 = a := by
          intro j hj
          have := List.length_filter_eq_length_iff.mp (by rw [List.length_range]; exact h1) j
            (List.mem_range.mpr hj)
          rw [beq_iff_eq] at this
          rw [hccg j hj]
          exact this
        have hca : cc B a = a := by
          have h3 := hall a ha
          have h4 := cc_le hB' a
          have h5 : a ≤ cc B a := by unfold cc; omega
          omega
        have hca1 : cc B (a + 1) = a + 9 := by
          have h3 := hall ((a + 1) % 9) (Nat.mod_lt _ (by norm_num))
          rw [← cc_mod] at h3
          have h4 : a + 1 ≤ cc B (a + 1) := by unfold cc; omega
          have h5 : cc B (a + 1) ≤ cc B (a + 9) := cc_mono hθ hper hB' (by omega)
          rw [cc_add9, hca] at h5
          omega
        refine ⟨(List.range 9).map (fun q => 9 + (a + 1 + q) % 9), ?_, ?_, ?_⟩
        · rw [← Option.some.inj h]
          simp
        · simp only [grp, List.length_map, List.length_range]
          exact h1.symm
        · apply block_good hθ hper hB' (T := a + 9) (by omega)
          intro q hq
          have h5 : cc B (a + 1) ≤ cc B (a + 1 + q) := cc_mono hθ hper hB' (by omega)
          have h6 : cc B (a + 1 + q) ≤ cc B (a + 9) := cc_mono hθ hper hB' (by omega)
          rw [cc_add9, hca] at h6
          omega
      · -- no antipode in gap `a`
        refine ⟨[], ?_, ?_, ?_, ?_⟩
        · exact (Option.some.inj h).symm
        · unfold grp
          rw [h2]
        · simp
        · simp
      · -- the antipodes of the cyclic interval starting at `st`
        split at h
        · rename_i st hst
          have hmem : st ∈ List.filter (fun j => !(List.filter (fun j => (j + bl.getD j 0) % 9 == a)
              (List.range 9)).contains ((j + 9 - 1) % 9)) (List.filter (fun j => (j + bl.getD j 0) % 9 == a)
              (List.range 9)) := by
            rw [hst]
            simp
          rw [List.mem_filter, List.mem_filter, List.mem_range, beq_iff_eq] at hmem
          obtain ⟨⟨hst9, hsta⟩, hprev⟩ := hmem
          have hprev' : cc B (st + 8) % 9 ≠ a := by
            intro hc
            rw [cc_mod, hccg _ (Nat.mod_lt _ (by norm_num))] at hc
            have : (st + 9 - 1) % 9 ∈ List.filter (fun j => (j + bl.getD j 0) % 9 == a) (List.range 9) := by
              rw [List.mem_filter, List.mem_range, beq_iff_eq]
              refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
              rw [show st + 9 - 1 = st + 8 by omega]
              exact hc
            rw [List.contains_iff_mem.mpr this] at hprev
            simp at hprev
          set T := cc B st with hT
          have hTa : T % 9 = a := by rw [hT, hccg st hst9]; exact hsta
          have hbnd : ∀ q ≤ 8, T ≤ cc B (st + q) ∧ cc B (st + q) < T + 9 := by
            intro q hq
            have h5 : T ≤ cc B (st + q) := cc_mono hθ hper hB' (by omega)
            have h6 : cc B (st + q) ≤ cc B (st + 8) := cc_mono hθ hper hB' (by omega)
            have h7 : cc B (st + 8) ≤ cc B (st + 9) := cc_mono hθ hper hB' (by omega)
            rw [cc_add9] at h7
            have h8 : cc B (st + 8) ≠ T + 9 := by
              intro h8; apply hprev'; rw [h8]; omega
            omega
          have hlen : (List.filter (fun j => (j + bl.getD j 0) % 9 == a) (List.range 9)).length =
              (List.range 9).countP (fun q => decide (cc B (st + q) = T)) := by
            rw [← List.countP_eq_length_filter, ← (perm_rot st hst9).countP_eq, List.countP_map]
            apply List.countP_congr
            intro q hq
            rw [List.mem_range] at hq
            have hb := hbnd q (by omega)
            simp only [Function.comp, beq_iff_eq, decide_eq_true_eq]
            rw [← hccg _ (Nat.mod_lt _ (by norm_num)), ← cc_mod]
            omega
          have hq : ∀ q < (List.filter (fun j => (j + bl.getD j 0) % 9 == a) (List.range 9)).length,
              cc B (st + q) = T := by
            intro q hq
            rw [hlen] at hq
            have := of_lt_countP (fun q => decide (cc B (st + q) = T)) (by
              intro q1 q2 h12 h2
              simp only [decide_eq_true_eq] at h2 ⊢
              have := cc_mono hθ hper hB' (show st + q1 ≤ st + q2 by omega) (B := B)
              have := cc_mono hθ hper hB' (show st ≤ st + q1 by omega) (B := B)
              omega) 9 q hq
            simpa using this
          refine ⟨(List.range (List.filter (fun j => (j + bl.getD j 0) % 9 == a) (List.range 9)).length).map
            (fun q => 9 + (st + q) % 9), ?_, ?_, ?_⟩
          · rw [← Option.some.inj h]
            simp
          · simp only [grp, List.length_map, List.length_range]
          · exact block_good hθ hper hB' hTa hq
        · exact absurd h (by simp))
    [] ord hord
  rw [List.nil_append] at hordF
  subst hordF
  have hblk : ∀ a < 9, ∀ x ∈ a :: F a, θ a ≤ psi θ B x ∧ psi θ B x < θ (a + 1) := by
    intro a ha x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [psi_pt x ha]
      exact ⟨le_rfl, hθ (by omega)⟩
    · obtain ⟨_, _, h1, h2⟩ := (hF a (List.mem_range.mpr ha)).2.1 x hx
      exact ⟨h1.le, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_flatMap]
    have e : (List.range 9).map (fun a => (a :: F a).length) =
        (List.range 9).map (fun a => (grp bl a).length + 1) := by
      apply List.map_congr_left
      intro a ha
      rw [List.length_cons, (hF a ha).1]
    rw [e, List.sum_map_add]
    unfold grp
    rw [sum_filter_len (fun j => (j + bl.getD j 0) % 9) (fun j => Nat.mod_lt _ (by norm_num))]
    simp
  · intro x hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    rw [List.mem_range] at ha
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ((hF a (List.mem_range.mpr ha)).2.1 x hx).2.1
  · rw [List.pairwise_flatMap]
    constructor
    · intro a ha
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, (hF a ha).2.2⟩
      rw [List.mem_range] at ha
      rw [psi_pt a ha]
      exact ((hF a (List.mem_range.mpr ha)).2.1 y hy).2.2.1
    · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro a₁ a₂ h1 h2 hlt x hx y hy
      rw [List.mem_range] at h1 h2
      have hx' := hblk a₁ h1 x hx
      have hy' := hblk a₂ h2 y hy
      have : θ (a₁ + 1) ≤ θ a₂ := hθ.monotone (by omega)
      linarith

end FreezeTag.Chord.L2
