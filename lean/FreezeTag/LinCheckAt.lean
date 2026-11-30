import FreezeTag.LinCheck

/-! Refutation from an inner node of the search tree, so that a big plan can be checked branch by branch. -/

namespace FreezeTag.Lin

theorem refute_at (opts : ℕ → List (List Row)) (ub : List ℤ) (n : ℕ) (base : List Row)
    (entries : List (List ℕ × List Tok)) (hent : entriesOk opts ub n base entries = true)
    (x : ℕ → ℝ) (hbox : InBox ub x) :
    ∀ (f : ℕ) (path : List ℕ), covers opts (entries.map Prod.fst) n f path = true →
      AllHold (nodeCons opts base path) x → path.length ≤ n →
      (∀ j, path.length ≤ j → j < n → ∃ o ∈ opts j, AllHold o x) → False := by
  intro f
  induction f with
  | zero =>
    intro path hc hx _ hlev
    simp only [covers, Bool.or_false] at hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have hrun := List.all_eq_true.mp hent e he
    simp only [beq_iff_eq] at hrun
    exact run_sound opts ub x hbox _ _ _ _ _ hrun hx (fun j h1 h2 => hlev j h1 (by omega))
  | succ f ih =>
    intro path hc hx hlen hlev
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hc
    rcases hc with hc | ⟨hlt, hall⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      have hrun := List.all_eq_true.mp hent e he
      simp only [beq_iff_eq] at hrun
      exact run_sound opts ub x hbox _ _ _ _ _ hrun hx (fun j h1 h2 => hlev j h1 (by omega))
    · obtain ⟨o, ho, hox⟩ := hlev path.length le_rfl hlt
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
      refine ih (path ++ [j]) (hall j hj) ?_ (by simp; omega)
        (fun j' h1 h2 => hlev j' (by simp at h1; omega) h2)
      have hsub : nodeCons opts base (path ++ [j]) = nodeCons opts base path ++ (opts path.length)[j] := by
        simp [nodeCons, List.zipIdx_append, List.getElem?_eq_getElem hj]
      intro r hr
      rw [hsub, List.mem_append] at hr
      rcases hr with hr | hr
      · exact hx r hr
      · exact hox r hr

theorem nodeCons_single (opts : ℕ → List (List Row)) (base : List Row) {j : ℕ} (hj : j < (opts 0).length) :
    nodeCons opts base [j] = base ++ (opts 0)[j] := by
  simp [nodeCons, List.getElem?_eq_getElem hj]

theorem entriesOk_filter (opts : ℕ → List (List Row)) (ub : List ℤ) (n : ℕ) (base : List Row)
    (E : List (List ℕ × List Tok)) (p : List ℕ × List Tok → Bool) (h : entriesOk opts ub n base E = true) :
    entriesOk opts ub n base (E.filter p) = true := by
  unfold entriesOk at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro e he
  exact h e (List.mem_filter.mp he).1

end FreezeTag.Lin
