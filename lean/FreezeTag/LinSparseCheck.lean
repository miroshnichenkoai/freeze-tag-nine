import FreezeTag.LinCheckH
import FreezeTag.LinSparse

/-!
# Soundness of the sparse-row checker

`sdot cs x` is `Σ c * x k` over the pairs `(k, c)` of `cs`. A sparse row holds at `x` exactly when the dense row
it came from holds (`toSparse_holds`), and `checkCertS`, `runHS` and the plan checks are sound in the same form as
their dense versions in `FreezeTag/LinCheck.lean` and `FreezeTag/LinCheckH.lean`.
-/

namespace FreezeTag.Lin

/-- `Σ c * x k` over the pairs `(k, c)`. -/
noncomputable def sdot : List (ℕ × ℤ) → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | kc :: cs, x => (kc.2 : ℝ) * x kc.1 + sdot cs x

noncomputable def SRow.val (r : SRow) (x : ℕ → ℝ) : ℝ := sdot r.coef x + r.const

/-- The constraint holds at `x`. -/
def SRow.Holds (r : SRow) (x : ℕ → ℝ) : Prop := if r.strict then 0 < r.val x else 0 ≤ r.val x

/-- All constraints of a list hold at `x`. -/
def AllHoldS (rs : List SRow) (x : ℕ → ℝ) : Prop := ∀ r ∈ rs, r.Holds x

theorem sdot_zipIdx (l : List ℤ) (n : ℕ) (x : ℕ → ℝ) :
    sdot (((l.zipIdx n).filter (fun p => p.1 != 0)).map (fun p => (p.2, p.1))) x = dot l (fun k => x (k + n)) := by
  induction l generalizing n with
  | nil => simp [sdot, dot]
  | cons a as ih =>
    have hshift : (fun k => x (k + 1 + n)) = (fun k => x (k + (n + 1))) := by
      funext k; congr 1; omega
    simp only [List.zipIdx_cons, dot, Nat.zero_add, hshift, ← ih (n + 1)]
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha, sdot]

theorem toSparse_val (r : Row) (x : ℕ → ℝ) : (toSparse r).val x = r.val x := by
  have h := sdot_zipIdx r.coef 0 x
  simp only [Nat.add_zero] at h
  simp only [SRow.val, Row.val, toSparse]
  rw [h]

theorem toSparse_holds (r : Row) (x : ℕ → ℝ) : (toSparse r).Holds x ↔ r.Holds x := by
  have hs : (toSparse r).strict = r.strict := rfl
  simp only [SRow.Holds, Row.Holds, toSparse_val, hs]

theorem allHoldS_map_toSparse (rs : List Row) (x : ℕ → ℝ) : AllHoldS (rs.map toSparse) x ↔ AllHold rs x := by
  simp [AllHoldS, AllHold, toSparse_holds]

theorem dot_addAt (m : ℤ) (acc : List ℤ) (k : ℕ) (c : ℤ) (x : ℕ → ℝ) :
    dot (addAt m acc k c) x = dot acc x + (m : ℝ) * c * x k := by
  induction k generalizing acc x with
  | zero =>
    cases acc with
    | nil => simp only [addAt, dot]; push_cast; ring
    | cons a as => simp only [addAt, dot]; push_cast; ring
  | succ k ih =>
    cases acc with
    | nil => simp only [addAt, dot, ih]; push_cast; ring
    | cons a as => simp only [addAt, dot, ih]; ring

theorem dot_addSparse (m : ℤ) (acc : List ℤ) (cs : List (ℕ × ℤ)) (x : ℕ → ℝ) :
    dot (addSparse m acc cs) x = dot acc x + (m : ℝ) * sdot cs x := by
  induction cs generalizing acc with
  | nil => simp [addSparse, sdot]
  | cons kc cs ih =>
    have h : addSparse m acc (kc :: cs) = addSparse m (addAt m acc kc.1 kc.2) cs := rfl
    rw [h, ih, dot_addAt]
    simp only [sdot]
    ring

theorem combineS_sound {rows : List SRow} {x : ℕ → ℝ} (hrows : AllHoldS rows x) :
    ∀ {cert : List (ℕ × ℕ)} {c : List ℤ} {k : ℤ} {s : Bool}, combineS rows cert = some (c, k, s) →
      0 ≤ dot c x + k ∧ (s = true → 0 < dot c x + k) := by
  intro cert
  induction cert with
  | nil =>
    intro c k s h
    simp only [combineS, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [dot]
  | cons im rest ih =>
    obtain ⟨i, m⟩ := im
    intro c k s h
    simp only [combineS] at h
    cases hr : rows[i]? with
    | none => simp [hr] at h
    | some r =>
      cases hcomb : combineS rows rest with
      | none => simp [hr, hcomb] at h
      | some val =>
        obtain ⟨c', k', s'⟩ := val
        simp only [hr, hcomb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h0, h1⟩ := ih hcomb
        have hmem : r ∈ rows := List.mem_of_getElem? hr
        have hval := hrows r hmem
        have key : dot (addSparse (m : ℤ) c' r.coef) x + ((k' + (m : ℤ) * r.const : ℤ) : ℝ) =
            (dot c' x + k') + (m : ℝ) * r.val x := by
          rw [dot_addSparse]; simp only [SRow.val]; push_cast; ring
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [key]
        unfold SRow.Holds at hval
        constructor
        · split_ifs at hval
          · nlinarith
          · nlinarith
        · intro hs
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
          rcases hs with hs | ⟨hst, hmpos⟩
          · split_ifs at hval
            · nlinarith [h1 hs]
            · nlinarith [h1 hs]
          · simp only [hst, ↓reduceIte] at hval
            have : (0 : ℝ) < m := by exact_mod_cast hmpos
            nlinarith

theorem checkCertS_sound {rows : List SRow} {ub : List ℤ} {cert : List (ℕ × ℕ)} {x : ℕ → ℝ}
    (hc : checkCertS rows ub cert = true) (hrows : AllHoldS rows x) (hbox : InBox ub x) : False := by
  unfold checkCertS at hc
  split at hc
  · rename_i c k hcomb
    split at hc
    · rename_i t hbm
      have h1 := (combineS_sound hrows hcomb).2 rfl
      have h2 := boxMax_sound hbm hbox
      have h3 : (k : ℝ) + t ≤ 0 := by exact_mod_cast (decide_eq_true_eq.mp hc)
      linarith
    · simp at hc
  · simp at hc

theorem runOptsHS_some {f : ℕ → List SRow → List HTok → Option (List HTok)} :
    ∀ {j0 : ℕ} {os : List (List SRow)} {toks rest : List HTok}, runOptsHS f j0 os toks = some rest →
      ∀ j (hj : j < os.length), ∃ toks' rest', f (j0 + j) os[j] toks' = some rest' := by
  intro j0 os
  induction os generalizing j0 with
  | nil => intro _ _ _ j hj; simp at hj
  | cons o os ih =>
    intro toks rest h j hj
    simp only [runOptsHS] at h
    cases hf : f j0 o toks with
    | none => simp [hf] at h
    | some r =>
      rw [hf] at h
      cases j with
      | zero => exact ⟨toks, r, by simpa using hf⟩
      | succ j =>
        obtain ⟨t', r', h'⟩ := ih h j (by simpa using hj)
        exact ⟨t', r', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'⟩

theorem runHS_sound (opts : List (ℕ × ℕ) → ℕ → Option (List (List SRow))) (ub : List ℤ) (x : ℕ → ℝ)
    (hbox : InBox ub x) (G : List (ℕ × ℕ) → Prop)
    (hG : ∀ path h os, G path → opts path h = some os →
      ∃ j, ∃ hj : j < os.length, AllHoldS os[j] x ∧ G (path ++ [(h, j)])) :
    ∀ (fuel : ℕ) (path : List (ℕ × ℕ)) (cons : List SRow) (toks rest : List HTok),
      runHS opts ub fuel path cons toks = some rest → G path → AllHoldS cons x → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro path cons toks rest h _ hcons
    rcases toks with _ | ⟨t, toks⟩
    · simp [runHS] at h
    · cases t with
      | cert c =>
        simp only [runHS] at h
        split_ifs at h with hc
        exact checkCertS_sound hc hcons hbox
      | branch _ => simp [runHS] at h
  | succ f ih =>
    intro path cons toks rest h hgood hcons
    rcases toks with _ | ⟨t, toks⟩
    · simp [runHS] at h
    · cases t with
      | cert c =>
        simp only [runHS] at h
        split_ifs at h with hc
        exact checkCertS_sound hc hcons hbox
      | branch hint =>
        simp only [runHS] at h
        cases hos : opts path hint with
        | none => simp [hos] at h
        | some os =>
          rw [hos] at h
          obtain ⟨j, hj, hox, hgood'⟩ := hG path hint os hgood hos
          obtain ⟨toks', rest', h'⟩ := runOptsHS_some h j hj
          simp only [Nat.zero_add] at h'
          refine ih (path ++ [(hint, j)]) (cons ++ os[j]) toks' rest' h' hgood' ?_
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hcons r hr
          · exact hox r hr

theorem nodeConsHS_snoc (opts : List (ℕ × ℕ) → ℕ → Option (List (List SRow))) (base : List SRow)
    (path : List (ℕ × ℕ)) (h j : ℕ) :
    nodeConsHS opts base (path ++ [(h, j)]) = nodeConsHS opts base path ++ ((opts path h).getD []).getD j [] := by
  have hpre : ∀ t ∈ List.range path.length,
      (fun t => ((opts ((path ++ [(h, j)]).take t) ((path ++ [(h, j)]).getD t (0, 0)).1).getD []).getD
        ((path ++ [(h, j)]).getD t (0, 0)).2 []) t =
      (fun t => ((opts (path.take t) (path.getD t (0, 0)).1).getD []).getD (path.getD t (0, 0)).2 []) t := by
    intro t ht
    have ht' : t < path.length := List.mem_range.mp ht
    simp only [List.take_append_of_le_length (Nat.le_of_lt ht'), List.getD_append _ _ _ _ ht']
  simp only [nodeConsHS, List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.append_assoc]
  congr 1
  rw [List.flatMap_congr hpre]
  congr 1
  simp

theorem refute_planHS (opts : List (ℕ × ℕ) → ℕ → Option (List (List SRow))) (ub : List ℤ) (fuel : ℕ)
    (base : List SRow) (entries : List (List (ℕ × ℕ) × List HTok)) (hint : List (ℕ × ℕ) → ℕ)
    (hent : entriesOkHS opts ub fuel base entries = true) (cfuel : ℕ)
    (hcov : coversHS opts (entries.map Prod.fst) hint cfuel [] = true)
    (x : ℕ → ℝ) (hbox : InBox ub x) (hbase : AllHoldS base x) (G : List (ℕ × ℕ) → Prop) (hG0 : G [])
    (hG : ∀ path h os, G path → opts path h = some os →
      ∃ j, ∃ hj : j < os.length, AllHoldS os[j] x ∧ G (path ++ [(h, j)])) : False := by
  have entry : ∀ path, (entries.map Prod.fst).contains path = true → G path →
      AllHoldS (nodeConsHS opts base path) x → False := by
    intro path hc hgood hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have hrun := List.all_eq_true.mp hent e he
    simp only [beq_iff_eq] at hrun
    exact runHS_sound opts ub x hbox G hG fuel _ _ _ _ hrun hgood hx
  have key : ∀ (f : ℕ) (path : List (ℕ × ℕ)), coversHS opts (entries.map Prod.fst) hint f path = true →
      G path → AllHoldS (nodeConsHS opts base path) x → False := by
    intro f
    induction f with
    | zero =>
      intro path hc hgood hx
      simp only [coversHS, Bool.or_false] at hc
      exact entry path hc hgood hx
    | succ f ih =>
      intro path hc hgood hx
      simp only [coversHS, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact entry path hc hgood hx
      · cases hos : opts path (hint path) with
        | none => simp [hos] at hc
        | some os =>
          simp only [hos, List.all_eq_true, List.mem_range] at hc
          obtain ⟨j, hj, hox, hgood'⟩ := hG path (hint path) os hgood hos
          refine ih (path ++ [(hint path, j)]) (hc j hj) hgood' ?_
          rw [nodeConsHS_snoc, hos]
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hx r hr
          · simp only [Option.getD_some, List.getD_eq_getElem _ _ hj] at hr
            exact hox r hr
  exact key cfuel [] hcov hG0 (by intro r hr; simp [nodeConsHS] at hr; exact hbase r hr)

end FreezeTag.Lin
