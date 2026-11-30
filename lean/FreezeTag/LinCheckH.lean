import FreezeTag.LinCheck
import FreezeTag.LinCoreH

/-!
# Soundness of the path-dependent checker

`G` is a set of "good" paths containing the root, such that at every good node and every hint with options, some
option holds at `x` and leads to a good child. For a counterexample `x` one takes the paths that follow its true
choices. Then an accepted stream (`runH_sound`) or an accepted plan (`refute_planH`) is a contradiction.
-/

namespace FreezeTag.Lin

theorem runOptsH_some {f : ℕ → List Row → List HTok → Option (List HTok)} :
    ∀ {j0 : ℕ} {os : List (List Row)} {toks rest : List HTok}, runOptsH f j0 os toks = some rest →
      ∀ j (hj : j < os.length), ∃ toks' rest', f (j0 + j) os[j] toks' = some rest' := by
  intro j0 os
  induction os generalizing j0 with
  | nil => intro _ _ _ j hj; simp at hj
  | cons o os ih =>
    intro toks rest h j hj
    simp only [runOptsH] at h
    cases hf : f j0 o toks with
    | none => simp [hf] at h
    | some r =>
      rw [hf] at h
      cases j with
      | zero => exact ⟨toks, r, by simpa using hf⟩
      | succ j =>
        obtain ⟨t', r', h'⟩ := ih h j (by simpa using hj)
        exact ⟨t', r', by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'⟩

theorem runH_sound (opts : List (ℕ × ℕ) → ℕ → Option (List (List Row))) (ub : List ℤ) (x : ℕ → ℝ)
    (hbox : InBox ub x) (G : List (ℕ × ℕ) → Prop)
    (hG : ∀ path h os, G path → opts path h = some os →
      ∃ j, ∃ hj : j < os.length, AllHold os[j] x ∧ G (path ++ [(h, j)])) :
    ∀ (fuel : ℕ) (path : List (ℕ × ℕ)) (cons : List Row) (toks rest : List HTok),
      runH opts ub fuel path cons toks = some rest → G path → AllHold cons x → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro path cons toks rest h _ hcons
    rcases toks with _ | ⟨t, toks⟩
    · simp [runH] at h
    · cases t with
      | cert c =>
        simp only [runH] at h
        split_ifs at h with hc
        exact checkCert_sound hc hcons hbox
      | branch _ => simp [runH] at h
  | succ f ih =>
    intro path cons toks rest h hgood hcons
    rcases toks with _ | ⟨t, toks⟩
    · simp [runH] at h
    · cases t with
      | cert c =>
        simp only [runH] at h
        split_ifs at h with hc
        exact checkCert_sound hc hcons hbox
      | branch hint =>
        simp only [runH] at h
        cases hos : opts path hint with
        | none => simp [hos] at h
        | some os =>
          rw [hos] at h
          obtain ⟨j, hj, hox, hgood'⟩ := hG path hint os hgood hos
          obtain ⟨toks', rest', h'⟩ := runOptsH_some h j hj
          simp only [Nat.zero_add] at h'
          refine ih (path ++ [(hint, j)]) (cons ++ os[j]) toks' rest' h' hgood' ?_
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hcons r hr
          · exact hox r hr

theorem nodeConsH_snoc (opts : List (ℕ × ℕ) → ℕ → Option (List (List Row))) (base : List Row)
    (path : List (ℕ × ℕ)) (h j : ℕ) :
    nodeConsH opts base (path ++ [(h, j)]) = nodeConsH opts base path ++ ((opts path h).getD []).getD j [] := by
  have hpre : ∀ t ∈ List.range path.length,
      (fun t => ((opts ((path ++ [(h, j)]).take t) ((path ++ [(h, j)]).getD t (0, 0)).1).getD []).getD
        ((path ++ [(h, j)]).getD t (0, 0)).2 []) t =
      (fun t => ((opts (path.take t) (path.getD t (0, 0)).1).getD []).getD (path.getD t (0, 0)).2 []) t := by
    intro t ht
    have ht' : t < path.length := List.mem_range.mp ht
    simp only [List.take_append_of_le_length (Nat.le_of_lt ht'), List.getD_append _ _ _ _ ht']
  simp only [nodeConsH, List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.append_assoc]
  congr 1
  rw [List.flatMap_congr hpre]
  congr 1
  simp

theorem refute_planH (opts : List (ℕ × ℕ) → ℕ → Option (List (List Row))) (ub : List ℤ) (fuel : ℕ)
    (base : List Row) (entries : List (List (ℕ × ℕ) × List HTok)) (hint : List (ℕ × ℕ) → ℕ)
    (hent : entriesOkH opts ub fuel base entries = true) (cfuel : ℕ)
    (hcov : coversH opts (entries.map Prod.fst) hint cfuel [] = true)
    (x : ℕ → ℝ) (hbox : InBox ub x) (hbase : AllHold base x) (G : List (ℕ × ℕ) → Prop) (hG0 : G [])
    (hG : ∀ path h os, G path → opts path h = some os →
      ∃ j, ∃ hj : j < os.length, AllHold os[j] x ∧ G (path ++ [(h, j)])) : False := by
  have entry : ∀ path, (entries.map Prod.fst).contains path = true → G path →
      AllHold (nodeConsH opts base path) x → False := by
    intro path hc hgood hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have hrun := List.all_eq_true.mp hent e he
    simp only [beq_iff_eq] at hrun
    exact runH_sound opts ub x hbox G hG fuel _ _ _ _ hrun hgood hx
  have key : ∀ (f : ℕ) (path : List (ℕ × ℕ)), coversH opts (entries.map Prod.fst) hint f path = true →
      G path → AllHold (nodeConsH opts base path) x → False := by
    intro f
    induction f with
    | zero =>
      intro path hc hgood hx
      simp only [coversH, Bool.or_false] at hc
      exact entry path hc hgood hx
    | succ f ih =>
      intro path hc hgood hx
      simp only [coversH, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact entry path hc hgood hx
      · cases hos : opts path (hint path) with
        | none => simp [hos] at hc
        | some os =>
          simp only [hos, List.all_eq_true, List.mem_range] at hc
          obtain ⟨j, hj, hox, hgood'⟩ := hG path (hint path) os hgood hos
          refine ih (path ++ [(hint path, j)]) (hc j hj) hgood' ?_
          rw [nodeConsH_snoc, hos]
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hx r hr
          · simp only [Option.getD_some, List.getD_eq_getElem _ _ hj] at hr
            exact hox r hr
  exact key cfuel [] hcov hG0 (by intro r hr; simp [nodeConsH] at hr; exact hbase r hr)

end FreezeTag.Lin
