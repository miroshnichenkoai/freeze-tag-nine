import Mathlib
import FreezeTag.LinCore

/-!
# Kernel-checkable refutations of disjunctions of linear systems

A `Row` is a linear constraint `Σ coef_k x_k + const ≥ 0` (`> 0` if `strict`) with integer data, on a point
`x : ℕ → ℝ`. A certificate is a list of pairs (row index, multiplier); `checkCert` accepts it when the combination
of the rows has a positive multiplier on some strict row and its maximum over the box `0 ≤ x_k ≤ ub_k` is `≤ 0`.
Then no point of the box satisfies all rows (`checkCert_sound`).

`run` checks a search tree written as a token stream: at a node with constraints `cons` at level `i`, the token
`cert c` refutes `cons`, and `split` is followed by one subtree for every system `o` of `opts i`, whose node has
constraints `cons ++ o` at level `i + 1`. `run_sound`: if `run` accepts the stream, no point of the box satisfies
the base system together with one system of `opts i` for every level `i`.

Everything here is computable, so that `run ... = some []` can be proved by `decide +kernel`.
-/

namespace FreezeTag.Lin

/-- `Σ_k c_k x_k` over the length of `c`. -/
noncomputable def dot : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) * x 0 + dot cs (fun k => x (k + 1))

noncomputable def Row.val (r : Row) (x : ℕ → ℝ) : ℝ := dot r.coef x + r.const

/-- The constraint holds at `x`. -/
def Row.Holds (r : Row) (x : ℕ → ℝ) : Prop := if r.strict then 0 < r.val x else 0 ≤ r.val x

/-- All constraints of a list hold at `x`. -/
def AllHold (rs : List Row) (x : ℕ → ℝ) : Prop := ∀ r ∈ rs, r.Holds x

/-- `x` lies in the box `0 ≤ x_k ≤ ub_k`, `k < ub.length`. -/
def InBox (ub : List ℤ) (x : ℕ → ℝ) : Prop := ∀ k (h : k < ub.length), 0 ≤ x k ∧ x k ≤ ub[k]

theorem dot_addScaled_nil (m : ℤ) (b : List ℤ) (x : ℕ → ℝ) :
    dot (addScaled m [] b) x = (m : ℝ) * dot b x := by
  induction b generalizing x with
  | nil => simp [addScaled, dot]
  | cons c cs ih => simp only [addScaled, dot, ih]; push_cast; ring

theorem dot_addScaled (m : ℤ) (a b : List ℤ) (x : ℕ → ℝ) :
    dot (addScaled m a b) x = dot a x + (m : ℝ) * dot b x := by
  induction a generalizing b x with
  | nil => simp [dot_addScaled_nil, dot]
  | cons c cs ih =>
    cases b with
    | nil => simp [addScaled, dot]
    | cons d ds => simp only [addScaled, dot, ih]; push_cast; ring

theorem combine_sound {rows : List Row} {x : ℕ → ℝ} (hrows : AllHold rows x) :
    ∀ {cert : List (ℕ × ℕ)} {c : List ℤ} {k : ℤ} {s : Bool}, combine rows cert = some (c, k, s) →
      0 ≤ dot c x + k ∧ (s = true → 0 < dot c x + k) := by
  intro cert
  induction cert with
  | nil => intro c k s h; simp only [combine, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [dot]
  | cons im rest ih =>
    obtain ⟨i, m⟩ := im
    intro c k s h
    simp only [combine] at h
    cases hr : rows[i]? with
    | none => simp [hr] at h
    | some r =>
      cases hcomb : combine rows rest with
      | none => simp [hr, hcomb] at h
      | some val =>
        obtain ⟨c', k', s'⟩ := val
        simp only [hr, hcomb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h0, h1⟩ := ih hcomb
        have hmem : r ∈ rows := List.mem_of_getElem? hr
        have hval := hrows r hmem
        have key : dot (addScaled (m : ℤ) c' r.coef) x + ((k' + (m : ℤ) * r.const : ℤ) : ℝ) =
            (dot c' x + k') + (m : ℝ) * r.val x := by
          rw [dot_addScaled]; simp only [Row.val]; push_cast; ring
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [key]
        unfold Row.Holds at hval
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

theorem boxMax_sound {x : ℕ → ℝ} : ∀ {c ub : List ℤ} {t : ℤ}, boxMax c ub = some t → InBox ub x → dot c x ≤ t := by
  intro c
  induction c generalizing x with
  | nil => intro ub t h _; simp only [boxMax, Option.some.injEq] at h; subst h; simp [dot]
  | cons c cs ih =>
    intro ub t h hbox
    cases ub with
    | nil => simp [boxMax] at h
    | cons u us =>
      simp only [boxMax, Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      have hb0 := hbox 0 (by simp)
      have hshift : InBox us (fun k => x (k + 1)) := fun k hk => by
        have := hbox (k + 1) (by simp; omega); simpa using this
      have := ih ht' hshift
      simp only [dot]
      push_cast
      simp only [List.getElem_cons_zero] at hb0
      have hmax : (c : ℝ) * x 0 ≤ (max c 0 : ℤ) * (u : ℝ) := by
        push_cast
        have hx0 := hb0.1; have hxu := hb0.2
        rcases le_total c 0 with hc | hc
        · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast hc
          rw [max_eq_right hc']; nlinarith
        · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
          rw [max_eq_left hc']; nlinarith
      push_cast at hmax
      linarith

theorem checkCert_sound {rows : List Row} {ub : List ℤ} {cert : List (ℕ × ℕ)} {x : ℕ → ℝ}
    (hc : checkCert rows ub cert = true) (hrows : AllHold rows x) (hbox : InBox ub x) : False := by
  unfold checkCert at hc
  split at hc
  · rename_i c k hcomb
    split at hc
    · rename_i t hbm
      have h1 := (combine_sound hrows hcomb).2 rfl
      have h2 := boxMax_sound hbm hbox
      have h3 : (k : ℝ) + t ≤ 0 := by exact_mod_cast (decide_eq_true_eq.mp hc)
      linarith
    · simp at hc
  · simp at hc

theorem runOpts_some {f : List Row → List Tok → Option (List Tok)} {cons : List Row} :
    ∀ {os : List (List Row)} {toks rest : List Tok}, runOpts f cons os toks = some rest →
      ∀ o ∈ os, ∃ toks' rest', f (cons ++ o) toks' = some rest' := by
  intro os
  induction os with
  | nil => intro _ _ _ o ho; simp at ho
  | cons o' os ih =>
    intro toks rest h o ho
    simp only [runOpts] at h
    cases hf : f (cons ++ o') toks with
    | none => simp [hf] at h
    | some r =>
      rw [hf] at h
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨toks, r, hf⟩
      · exact ih h o ho

theorem run_sound (opts : ℕ → List (List Row)) (ub : List ℤ) (x : ℕ → ℝ) (hbox : InBox ub x) :
    ∀ (k i : ℕ) (cons : List Row) (toks rest : List Tok), run opts ub k i cons toks = some rest →
      AllHold cons x → (∀ j, i ≤ j → j < i + k → ∃ o ∈ opts j, AllHold o x) → False := by
  intro k
  induction k with
  | zero =>
    intro i cons toks rest h hcons _
    rcases toks with _ | ⟨t, toks⟩
    · simp [run] at h
    · cases t with
      | cert c =>
        simp only [run] at h
        split_ifs at h with hc
        exact checkCert_sound hc hcons hbox
      | split => simp [run] at h
  | succ k ih =>
    intro i cons toks rest h hcons hopts
    rcases toks with _ | ⟨t, toks⟩
    · simp [run] at h
    · cases t with
      | cert c =>
        simp only [run] at h
        split_ifs at h with hc
        exact checkCert_sound hc hcons hbox
      | split =>
        simp only [run] at h
        obtain ⟨o, ho, hox⟩ := hopts i le_rfl (by omega)
        obtain ⟨toks', rest', h'⟩ := runOpts_some h o ho
        refine ih (i + 1) (cons ++ o) toks' rest' h' ?_ ?_
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hcons r hr
          · exact hox r hr
        · intro j hj1 hj2
          exact hopts j (by omega) (by omega)

/-- The form used for a whole problem: `n` levels, base system `base`. -/
theorem refute (opts : ℕ → List (List Row)) (ub : List ℤ) (n : ℕ) (base : List Row) (toks : List Tok)
    (h : run opts ub n 0 base toks = some []) (x : ℕ → ℝ) (hbox : InBox ub x) (hbase : AllHold base x)
    (hopts : ∀ j < n, ∃ o ∈ opts j, AllHold o x) : False :=
  run_sound opts ub x hbox n 0 base toks [] h hbase (fun j _ hj => hopts j (by omega))

/-! ## Splitting a search tree into separately checked pieces

A node of the tree is named by its path: the indices of the chosen systems at levels `0, 1, ...`. A plan is a
list of entries `(path, toks)`, each checked by `run` at its node; `covers` checks that the entries' paths cut
every branch of the full tree. Then `refute_plan` gives the same conclusion as `refute`. -/

theorem refute_plan (opts : ℕ → List (List Row)) (ub : List ℤ) (n : ℕ) (base : List Row)
    (entries : List (List ℕ × List Tok)) (hent : entriesOk opts ub n base entries = true)
    (hcov : covers opts (entries.map Prod.fst) n n [] = true)
    (x : ℕ → ℝ) (hbox : InBox ub x) (hbase : AllHold base x)
    (hopts : ∀ j < n, ∃ o ∈ opts j, AllHold o x) : False := by
  have key : ∀ (f : ℕ) (path : List ℕ), covers opts (entries.map Prod.fst) n f path = true →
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
        refine ih (path ++ [j]) (hall j hj) ?_ (by simp; omega) (fun j' h1 h2 => hlev j' (by simp at h1; omega) h2)
        have hsub : nodeCons opts base (path ++ [j]) = nodeCons opts base path ++ (opts path.length)[j] := by
          simp [nodeCons, List.zipIdx_append, List.getElem?_eq_getElem hj]
        intro r hr
        rw [hsub, List.mem_append] at hr
        rcases hr with hr | hr
        · exact hx r hr
        · exact hox r hr
  exact key n [] hcov (by intro r hr; simp only [nodeCons, List.zipIdx_nil, List.flatMap_nil, List.append_nil] at hr; exact hbase r hr)
    (by simp) (fun j _ hj => hopts j hj)

end FreezeTag.Lin
