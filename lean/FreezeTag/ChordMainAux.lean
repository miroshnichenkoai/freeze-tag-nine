import FreezeTag.ChordTabGen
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
import FreezeTag.LinSparseCheck

/-!
# Good paths of the chord search with a free order of case splits

Fix for every point `i` a structure index `s i`, a `J` index `t i` and split indices `k i q` whose rows hold at `x`
(`Canon`). A path is good when every point's decoded state agrees with these choices where it is set (`GoodPts`).
At a good node every option list has an entry that holds at `x` and keeps the path good (`good_step`), as
`refute_planHS` needs. The tables only enter through `TabsGen` (they equal the generator's); `tabsGen_tabs9` is that
for `tabs9`.
-/

namespace FreezeTag.Chord

open FreezeTag.Lin

namespace MainAux

/-- Structure `sv` of point `i`, with the default of `genGroups` out of range. -/
def stOf (P : Params) (i sv : ℕ) : Struct := (structures P i).getD sv ⟨0, 0, 0, [], [], []⟩

/-- The `J` of index `tv`. -/
def jOf (P : Params) (i sv tv : ℕ) : ℕ := (jList (stOf P i sv)).getD tv 0

/-- The `q`-th `jw` for that `J`. -/
def jwOf (P : Params) (i sv tv q : ℕ) : ℕ := (jwList (stOf P i sv) (jOf P i sv tv)).getD q 0

/-- Canonical choices for one point: the rows of structure `sv`, the walker row of the `J` of index `tv` and, for
each `jw`, the server rows of the split of index `kf q` hold at `x`. -/
structure PtCanon (P : Params) (x : ℕ → ℝ) (i sv tv : ℕ) (kf : ℕ → ℕ) : Prop where
  hs : sv < (structures P i).length
  rows : AllHold (stOf P i sv).rows x
  ht : tv < (jList (stOf P i sv)).length
  walker : AllHold [ge ((walkerT P i (stOf P i sv).A (stOf P i sv).W).getD (jOf P i sv tv) Form.zero)
    (formK P) true] x
  hk : ∀ q < (jwList (stOf P i sv) (jOf P i sv tv)).length,
    kf q < (k0List (stOf P i sv) (jwOf P i sv tv q)).length
  server : ∀ q < (jwList (stOf P i sv) (jOf P i sv tv)).length,
    AllHold (serverLate P i (stOf P i sv).A (stOf P i sv).W (walkerTA P i (stOf P i sv).A) (jwOf P i sv tv q)
      ((k0List (stOf P i sv) (jwOf P i sv tv q)).getD (kf q) 0)) x

/-- Canonical choices for all points, and the level-2 rows of the chosen sides. -/
structure Canon (P : Params) (x : ℕ → ℝ) (s t : ℕ → ℕ) (k : ℕ → ℕ → ℕ) : Prop where
  pt : ∀ i < P.n, PtCanon P x i (s i) (t i) (k i)
  level2 : AllHold (((combOrder P ((List.range P.n).map (fun i =>
    ((stOf P i (s i)).side, (stOf P i (s i)).r, (stOf P i (s i)).m)))).bind (fullOrderRows P)).getD []) x

/-- The state of point `i` agrees with the canonical choices where it is set. -/
def PtGood (P : Params) (s t : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (i : ℕ) (p : PSt) : Prop :=
  (∀ bv, p.b = some bv → bv = bOfS P (stOf P i (s i))) ∧
  (∀ sv, p.s = some sv → sv = s i) ∧
  (∀ tv, p.tJ = some tv → tv = t i ∧ p.ks.length = (jwList (stOf P i (s i)) (jOf P i (s i) (t i))).length) ∧
  (∀ q kv, p.ks.getD q none = some kv → kv = k i q)

/-- All points of a decoded state agree with the canonical choices. -/
def GoodPts (P : Params) (s t : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (pts : List PSt) : Prop :=
  pts.length = P.n ∧ ∀ i < P.n, PtGood P s t k i (pts.getD i PSt.empty)

/-- The tables of `T` are the generator's. -/
structure TabsGen (P : Params) (T : Tables2) : Prop where
  info : ∀ i < P.n, T.info.getD i [] = genInfo P i
  srows : ∀ i < P.n, T.srows.getD i [] = genSrows P i
  jrows : ∀ i < P.n, T.jrows.getD i [] = genJrows P i
  srv : ∀ i < P.n, T.srv.getD i [] = genSrv P i
  groups : ∀ i < P.n, T.groups.getD i [] = genGroups P i
  grows : ∀ i < P.n, T.grows.getD i [] = genGrows P i

/-! ### Generated structures -/

theorem struct_facts (P : Params) {i : ℕ} {s : Struct} (hs : s ∈ structures P i) :
    2 ≤ s.m ∧ s.r + s.m < P.n ∧ (s.A = [] ↔ s.r = 0) := by
  unfold structures at hs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hs
  obtain ⟨side, -, r, hr, m, ⟨-, hm2, hm⟩, rfl⟩ := hs
  dsimp only
  refine ⟨hm2, by omega, ?_⟩
  simp only [List.take_eq_nil_iff, List.map_eq_nil_iff, List.range_eq_nil]
  constructor
  · rintro (h | h) <;> omega
  · intro h
    exact Or.inl h

theorem stOf_mem (P : Params) {i sv : ℕ} (hs : sv < (structures P i).length) : stOf P i sv ∈ structures P i := by
  unfold stOf
  rw [List.getD_eq_getElem _ _ hs]
  exact List.getElem_mem hs

theorem stOf_eq (P : Params) {i sv : ℕ} (hs : sv < (structures P i).length) :
    stOf P i sv = (structures P i)[sv] := by
  unfold stOf
  rw [List.getD_eq_getElem _ _ hs]

theorem jListM_eq (P : Params) {i : ℕ} {s : Struct} (hs : s ∈ structures P i) : jListM (s.r, s.m) = jList s := by
  obtain ⟨-, -, hA⟩ := struct_facts P hs
  unfold jListM jList
  by_cases hr : s.r = 0
  · simp [hr, hA.mpr hr]
  · have : s.A ≠ [] := fun h => hr (hA.mp h)
    simp [hr, this]

theorem jwListM_eq (P : Params) {i : ℕ} {s : Struct} (hs : s ∈ structures P i) (J : ℕ) :
    jwListM (s.r, s.m) J = jwList s J := by
  obtain ⟨-, -, hA⟩ := struct_facts P hs
  unfold jwListM jwList
  by_cases hr : s.r = 0
  · simp [hr, hA.mpr hr]
  · have : s.A ≠ [] := fun h => hr (hA.mp h)
    simp [hr, this]

theorem jw_lt (P : Params) {i : ℕ} {s : Struct} (hs : s ∈ structures P i) {tv q : ℕ}
    (ht : tv < (jList s).length) (hq : q < (jwList s ((jList s).getD tv 0)).length) :
    (jwList s ((jList s).getD tv 0)).getD q 0 < s.m := by
  obtain ⟨hm2, -, -⟩ := struct_facts P hs
  rw [List.getD_eq_getElem _ _ hq]
  have hJ := List.getElem_mem ht
  rw [← List.getD_eq_getElem _ 0 ht] at hJ
  revert hq hJ
  generalize (jList s).getD tv 0 = J
  intro hq hJ
  unfold jwList jList at *
  by_cases hA : s.A = []
  · simp only [hA, ↓reduceIte, List.mem_singleton, List.length_singleton] at hq hJ ⊢
    have hq0 : q = 0 := by omega
    subst hq0
    simp only [List.getElem_singleton]
    omega
  · simp only [hA, ↓reduceIte, List.mem_filter, List.mem_range, List.length_range,
      List.getElem_range] at hq hJ ⊢
    omega

theorem k0List_length (s : Struct) (jw : ℕ) : (k0List s jw).length = k0Count s.m jw := by
  simp [k0List, k0Count]

/-! ### Reading the tables -/

theorem metaAt_eq (P : Params) (T : Tables2) (hT : TabsGen P T) {i sv : ℕ} (hi : i < P.n)
    (hs : sv < (structures P i).length) :
    T.toTables.metaAt i sv = some ((stOf P i sv).side, (stOf P i sv).r, (stOf P i sv).m) := by
  unfold Tables.metaAt
  rw [hT.info i hi, genInfo, List.getElem?_map, List.getElem?_eq_getElem hs, stOf_eq P hs]
  rfl

theorem srows_eq (P : Params) (T : Tables2) (hT : TabsGen P T) {i sv : ℕ} (hi : i < P.n)
    (hs : sv < (structures P i).length) :
    (T.srows.getD i []).getD sv [] = (stOf P i sv).rows.map toSparse := by
  rw [hT.srows i hi, genSrows, List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, stOf_eq P hs]

theorem jrows_eq (P : Params) (T : Tables2) (hT : TabsGen P T) {i sv : ℕ} (hi : i < P.n)
    (hs : sv < (structures P i).length) :
    (T.jrows.getD i []).getD sv [] = (jList (stOf P i sv)).map (fun J =>
      [toSparse (ge ((walkerT P i (stOf P i sv).A (stOf P i sv).W).getD J Form.zero) (formK P) true)]) := by
  rw [hT.jrows i hi, genJrows, List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, stOf_eq P hs]

theorem srv_eq (P : Params) (T : Tables2) (hT : TabsGen P T) {i sv jw : ℕ} (hi : i < P.n)
    (hs : sv < (structures P i).length) (hjw : jw < (stOf P i sv).m) :
    ((T.srv.getD i []).getD sv []).getD jw [] = (k0List (stOf P i sv) jw).map (fun k0 =>
      (serverLate P i (stOf P i sv).A (stOf P i sv).W (walkerTA P i (stOf P i sv).A) jw k0).map toSparse) := by
  rw [hT.srv i hi, stOf_eq P hs]
  rw [stOf_eq P hs] at hjw
  simp only [genSrv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hs, Option.map_some,
    Option.getD_some, List.getElem?_range, hjw]

theorem genGroups_getD (P : Params) {i b : ℕ} (hb : b < P.n) :
    (genGroups P i).getD b [] = (List.range (structures P i).length).filter (fun t =>
      bOfS P ((structures P i).getD t ⟨0, 0, 0, [], [], []⟩) == b) := by
  rw [genGroups, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map, List.getElem_range]

theorem mem_genGroups (P : Params) {i sv : ℕ} (hs : sv < (structures P i).length)
    (hb : bOfS P (stOf P i sv) < P.n) :
    sv ∈ (genGroups P i).getD (bOfS P (stOf P i sv)) [] := by
  rw [genGroups_getD P hb, List.mem_filter, List.mem_range]
  exact ⟨hs, by simp [stOf]⟩

theorem bOfS_lt (P : Params) {i : ℕ} {s : Struct} (hs : s ∈ structures P i) : bOfS P s < P.n := by
  obtain ⟨-, h, -⟩ := struct_facts P hs
  unfold bOfS
  split_ifs <;> omega

theorem genGrows_length (P : Params) (i : ℕ) : (genGrows P i).length = P.n := by
  simp [genGrows, genGroups]

/-- A row common to a group of structures is a row of each of them. -/
theorem genGrows_holds (P : Params) {i b sv : ℕ} (hb : b < P.n) (hsv : sv ∈ (genGroups P i).getD b [])
    {x : ℕ → ℝ} (h : AllHold (stOf P i sv).rows x) :
    AllHoldS ((genGrows P i).getD b []) x := by
  have hrows : AllHoldS ((stOf P i sv).rows.map toSparse) x := (allHoldS_map_toSparse _ _).mpr h
  have hlen : b < (genGroups P i).length := by simpa [genGroups] using hb
  rw [genGrows, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map]
  rw [List.getD_eq_getElem _ _ hlen] at hsv
  revert hsv
  generalize (genGroups P i)[b] = g
  intro hsv
  cases g with
  | nil => simp at hsv
  | cons t0 rest =>
    intro r hr
    simp only [List.mem_filter, List.all_eq_true] at hr
    obtain ⟨hr0, hall⟩ := hr
    rcases List.mem_cons.mp hsv with rfl | hsr
    · exact hrows r hr0
    · exact hrows r (List.contains_iff_mem.mp (hall sv hsr))

/-! ### Good states -/

variable {P : Params} {s t : ℕ → ℕ} {k : ℕ → ℕ → ℕ}

theorem goodPts_set {pts : List PSt} (hg : GoodPts P s t k pts) {i : ℕ} {p' : PSt}
    (hp : PtGood P s t k i p') : GoodPts P s t k (setAt pts i p') := by
  obtain ⟨hlen, hpt⟩ := hg
  refine ⟨by simp [setAt, hlen], fun i' hi' => ?_⟩
  unfold setAt
  by_cases he : i' = i
  · subst he
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hi']), List.getElem_set_self]
    exact hp
  · have := hpt i' hi'
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hi']), List.getElem_set_ne (Ne.symm he)]
    rwa [List.getD_eq_getElem _ _ (by simp [hlen, hi'])] at this

theorem goodPts_init : GoodPts P s t k (StT2.init P.n).pts := by
  refine ⟨by simp [StT2.init], fun i hi => ?_⟩
  simp only [StT2.init]
  rw [List.getD_replicate _ hi]
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩ <;> simp [PSt.empty] at h

/-! ### One step from a good state -/

section Step

variable (T : Tables2) (hT : TabsGen P T) {x : ℕ → ℝ} (hc : Canon P x s t k)
include hT hc

theorem step_code0 {st : StT2} (hg : GoodPts P s t k st.pts) (hbad : st.bad = false) (hfin : st.fin = false)
    (hcomp : st.allComplete = false) {h : ℕ} (hi : h / 16 < P.n) (h0 : h % 16 = 0)
    (hb : (st.pts.getD (h / 16) PSt.empty).b = none) (hs : (st.pts.getD (h / 16) PSt.empty).s = none) :
    ∃ j, ∃ hj : j < (T.grows.getD (h / 16) []).length, AllHoldS (T.grows.getD (h / 16) [])[j] x ∧
      GoodPts P s t k (stepT2 P T st (h, j)).pts := by
  have hci := hc.pt _ hi
  have hS := stOf_mem P hci.hs
  have hbl := bOfS_lt P hS
  have hlen : bOfS P (stOf P (h / 16) (s (h / 16))) < (T.grows.getD (h / 16) []).length := by
    rw [hT.grows _ hi, genGrows_length]; exact hbl
  refine ⟨_, hlen, ?_, ?_⟩
  · rw [← List.getD_eq_getElem _ [] hlen, hT.grows _ hi]
    exact genGrows_holds P hbl (mem_genGroups P hci.hs hbl) hci.rows
  · have hstep : stepT2 P T st (h, bOfS P (stOf P (h / 16) (s (h / 16)))) =
        { st with pts := (setAt st.pts (h / 16)
          { st.pts.getD (h / 16) PSt.empty with b := some (bOfS P (stOf P (h / 16) (s (h / 16)))) }) } := by
      rw [List.getD_eq_getElem?_getD] at hb hs
      simp [stepT2, hbad, hfin, hcomp, hi, h0, hb, hs, hbl]
    rw [hstep]
    obtain ⟨-, hps, hpt, hpk⟩ := hg.2 _ hi
    exact goodPts_set hg ⟨fun bv h => (Option.some.inj h).symm, hps, hpt, hpk⟩

theorem step_code1 {st : StT2} (hg : GoodPts P s t k st.pts) (hbad : st.bad = false) (hfin : st.fin = false)
    (hcomp : st.allComplete = false) {h : ℕ} (hi : h / 16 < P.n) (h1 : h % 16 = 1) {bv : ℕ}
    (hb : (st.pts.getD (h / 16) PSt.empty).b = some bv) (hs : (st.pts.getD (h / 16) PSt.empty).s = none) :
    ∃ j, ∃ hj : j < (((T.groups.getD (h / 16) []).getD bv []).map
        (fun sv => (T.srows.getD (h / 16) []).getD sv [])).length,
      AllHoldS (((T.groups.getD (h / 16) []).getD bv []).map (fun sv => (T.srows.getD (h / 16) []).getD sv []))[j] x ∧
      GoodPts P s t k (stepT2 P T st (h, j)).pts := by
  have hci := hc.pt _ hi
  have hS := stOf_mem P hci.hs
  have hbl := bOfS_lt P hS
  obtain ⟨hpb, hps, hpt, hpk⟩ := hg.2 _ hi
  have hbv := hpb bv hb
  subst hbv
  have hmem := mem_genGroups P hci.hs hbl
  obtain ⟨g, hgdef⟩ : ∃ g, g = (genGroups P (h / 16)).getD (bOfS P (stOf P (h / 16) (s (h / 16)))) [] := ⟨_, rfl⟩
  rw [← hgdef] at hmem
  have hj := List.idxOf_lt_length_of_mem hmem
  have hgj : g[g.idxOf (s (h / 16))] = s (h / 16) := List.getElem_idxOf hj
  have hTg : (T.groups.getD (h / 16) []).getD (bOfS P (stOf P (h / 16) (s (h / 16)))) [] = g := by
    rw [hT.groups _ hi, hgdef]
  rw [hTg]
  refine ⟨g.idxOf (s (h / 16)), by simpa using hj, ?_, ?_⟩
  · rw [List.getElem_map, hgj, srows_eq P T hT hi hci.hs]
    exact (allHoldS_map_toSparse _ _).mpr hci.rows
  · have hstep : stepT2 P T st (h, g.idxOf (s (h / 16))) =
        { st with pts := (setAt st.pts (h / 16) { st.pts.getD (h / 16) PSt.empty with s := some (s (h / 16)) }) } := by
      have hgj' : (((T.groups.getD (h / 16) []).getD (bOfS P (stOf P (h / 16) (s (h / 16)))) [])[
          g.idxOf (s (h / 16))]?) = some (s (h / 16)) := by
        rw [hTg, List.getElem?_eq_getElem hj, hgj]
      simp only [List.getD_eq_getElem?_getD] at hb hs hgj'
      simp [stepT2, hbad, hfin, hcomp, hi, h1, hb, hs, hgj']
    rw [hstep]
    exact goodPts_set hg ⟨hpb, fun sv h => (Option.some.inj h).symm, hpt, hpk⟩

theorem step_code2 {st : StT2} (hg : GoodPts P s t k st.pts) (hbad : st.bad = false) (hfin : st.fin = false)
    (hcomp : st.allComplete = false) {h : ℕ} (hi : h / 16 < P.n) (h2 : h % 16 = 2)
    (hs : (st.pts.getD (h / 16) PSt.empty).s = some (s (h / 16)))
    (htj : (st.pts.getD (h / 16) PSt.empty).tJ = none) :
    ∃ j, ∃ hj : j < ((T.jrows.getD (h / 16) []).getD (s (h / 16)) []).length,
      AllHoldS ((T.jrows.getD (h / 16) []).getD (s (h / 16)) [])[j] x ∧
      GoodPts P s t k (stepT2 P T st (h, j)).pts := by
  have hci := hc.pt _ hi
  have hS := stOf_mem P hci.hs
  obtain ⟨hpb, hps, hpt, hpk⟩ := hg.2 _ hi
  rw [jrows_eq P T hT hi hci.hs]
  refine ⟨t (h / 16), by simpa using hci.ht, ?_, ?_⟩
  · rw [List.getElem_map]
    have hJ : (jList (stOf P (h / 16) (s (h / 16))))[t (h / 16)]'hci.ht = jOf P (h / 16) (s (h / 16)) (t (h / 16)) := by
      rw [jOf, List.getD_eq_getElem _ _ hci.ht]
    rw [hJ]
    exact (allHoldS_map_toSparse [_] x).mpr hci.walker
  · have hstep : stepT2 P T st (h, t (h / 16)) =
        { st with pts := (setAt st.pts (h / 16) ⟨(st.pts.getD (h / 16) PSt.empty).b,
          (st.pts.getD (h / 16) PSt.empty).s, some (t (h / 16)), List.replicate (jwList (stOf P (h / 16) (s (h / 16)))
            (jOf P (h / 16) (s (h / 16)) (t (h / 16)))).length none⟩) } := by
      have hm := metaAt_eq P T hT hi hci.hs
      simp only [List.getD_eq_getElem?_getD] at hs htj
      simp [stepT2, hbad, hfin, hcomp, hi, h2, hs, htj, hm, jListM_eq P hS, jwListM_eq P hS, hci.ht, jOf]
    rw [hstep]
    refine goodPts_set hg ⟨hpb, hps, fun tv htv => ⟨(Option.some.inj htv).symm, by simp⟩, fun q kv hkv => ?_⟩
    simp at hkv

theorem step_code3 {st : StT2} (hg : GoodPts P s t k st.pts) (hbad : st.bad = false) (hfin : st.fin = false)
    (hcomp : st.allComplete = false) {h : ℕ} (hi : h / 16 < P.n) (h0 : h % 16 ≠ 0) (h1 : h % 16 ≠ 1)
    (h2 : h % 16 ≠ 2)
    (hs : (st.pts.getD (h / 16) PSt.empty).s = some (s (h / 16)))
    (htj : (st.pts.getD (h / 16) PSt.empty).tJ = some (t (h / 16)))
    (hq : h % 16 - 3 < (st.pts.getD (h / 16) PSt.empty).ks.length)
    (hqn : (st.pts.getD (h / 16) PSt.empty).ks.getD (h % 16 - 3) none = none) :
    ∃ j, ∃ hj : j < ((((T.srv.getD (h / 16) []).getD (s (h / 16)) []).getD
        (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3)) []).take
        (k0Count (stOf P (h / 16) (s (h / 16))).m (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3)))).length,
      AllHoldS ((((T.srv.getD (h / 16) []).getD (s (h / 16)) []).getD
        (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3)) []).take
        (k0Count (stOf P (h / 16) (s (h / 16))).m (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3))))[j] x ∧
      GoodPts P s t k (stepT2 P T st (h, j)).pts := by
  have hci := hc.pt _ hi
  have hS := stOf_mem P hci.hs
  obtain ⟨hpb, hps, hpt, hpk⟩ := hg.2 _ hi
  obtain ⟨-, hkslen⟩ := hpt _ htj
  have hq' : h % 16 - 3 <
      (jwList (stOf P (h / 16) (s (h / 16))) (jOf P (h / 16) (s (h / 16)) (t (h / 16)))).length := by
    rw [← hkslen]; exact hq
  have hjw := jw_lt P hS hci.ht hq'
  rw [← jOf, ← jwOf] at hjw
  have hk := hci.hk _ hq'
  have hlist : (((T.srv.getD (h / 16) []).getD (s (h / 16)) []).getD
        (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3)) []).take
        (k0Count (stOf P (h / 16) (s (h / 16))).m (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3))) =
      (k0List (stOf P (h / 16) (s (h / 16))) (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3))).map
        (fun k0 => (serverLate P (h / 16) (stOf P (h / 16) (s (h / 16))).A (stOf P (h / 16) (s (h / 16))).W
          (walkerTA P (h / 16) (stOf P (h / 16) (s (h / 16))).A)
          (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3)) k0).map toSparse) := by
    rw [srv_eq P T hT hi hci.hs hjw, List.take_of_length_le (by simp [k0List_length])]
  rw [hlist]
  refine ⟨k (h / 16) (h % 16 - 3), by simpa using hk, ?_, ?_⟩
  · rw [List.getElem_map, ← List.getD_eq_getElem _ 0 hk]
    exact (allHoldS_map_toSparse _ _).mpr (hci.server _ hq')
  · have hstep : stepT2 P T st (h, k (h / 16) (h % 16 - 3)) =
        { st with pts := (setAt st.pts (h / 16) { st.pts.getD (h / 16) PSt.empty with
          ks := (st.pts.getD (h / 16) PSt.empty).ks.set (h % 16 - 3) (some (k (h / 16) (h % 16 - 3))) }) } := by
      have hm := metaAt_eq P T hT hi hci.hs
      have hk' : k (h / 16) (h % 16 - 3) < k0Count (stOf P (h / 16) (s (h / 16))).m
          (jwOf P (h / 16) (s (h / 16)) (t (h / 16)) (h % 16 - 3)) := by
        rw [← k0List_length]; exact hk
      simp only [jwOf, jOf] at hk'
      simp only [List.getD_eq_getElem?_getD] at hs htj hq hqn hk'
      have hqn' : (st.pts[h / 16]?.getD PSt.empty).ks[h % 16 - 3]'hq = none := by
        rw [← List.getD_eq_getElem _ none hq]
        rwa [List.getD_eq_getElem?_getD]
      simp [stepT2, hbad, hfin, hcomp, hi, h0, h1, h2, hs, htj, hm, jListM_eq P hS, jwListM_eq P hS, hq, hk', hqn']
    rw [hstep]
    refine goodPts_set hg ⟨hpb, hps, fun tv htv => ⟨(hpt tv htv).1, by simpa using (hpt tv htv).2⟩,
      fun q kv hkv => ?_⟩
    simp only [List.getD_eq_getElem?_getD] at hq
    by_cases hqq : q = h % 16 - 3
    · subst hqq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hq, Option.getD_some, Option.some.injEq] at hkv
      exact hkv.symm
    · apply hpk q kv
      simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hqq)] using hkv

theorem chosen_eq {st : StT2} (hg : GoodPts P s t k st.pts) (hcomp : st.allComplete = true) :
    chosenT2 P T st = (List.range P.n).map (fun i =>
      ((stOf P i (s i)).side, (stOf P i (s i)).r, (stOf P i (s i)).m)) := by
  unfold chosenT2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hmem : st.pts.getD i PSt.empty ∈ st.pts := by
    rw [List.getD_eq_getElem _ _ (by rw [hg.1]; exact hi)]
    exact List.getElem_mem _
  unfold StT2.allComplete at hcomp
  have hcp := List.all_eq_true.mp hcomp _ hmem
  simp only [PSt.complete, Bool.and_eq_true] at hcp
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp hcp.1.1
  have := (hg.2 i hi).2.1 sv hsv
  subst this
  rw [hsv, Option.getD_some, metaAt_eq P T hT hi (hc.pt i hi).hs, Option.getD_some]

/-- At a good node every option list has an entry that holds at `x` and keeps the path good. -/
theorem good_step (path : List (ℕ × ℕ)) (h : ℕ) (os : List (List SRow))
    (hg : GoodPts P s t k (decodeT2 P T path).pts) (hos : chordOptsT2 P T path h = some os) :
    ∃ j, ∃ hj : j < os.length, AllHoldS os[j] x ∧ GoodPts P s t k (decodeT2 P T (path ++ [(h, j)])).pts := by
  have hdec : ∀ j, decodeT2 P T (path ++ [(h, j)]) = stepT2 P T (decodeT2 P T path) (h, j) := by
    intro j
    simp only [decodeT2, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [hdec]
  simp only [chordOptsT2] at hos
  generalize decodeT2 P T path = st at hg hos ⊢
  cases hbad : st.bad
  swap
  · simp [hbad] at hos
  cases hfin : st.fin
  swap
  · simp [hbad, hfin] at hos
  simp only [hbad, hfin, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hos
  cases hcomp : st.allComplete
  swap
  · simp only [hcomp, ↓reduceIte, Option.some.injEq] at hos
    subst hos
    refine ⟨0, by simp, ?_, ?_⟩
    · simp only [List.getElem_cons_zero]
      rw [allHoldS_map_toSparse, chosen_eq T hT hc hg hcomp]
      exact hc.level2
    · have hstep : stepT2 P T st (h, 0) = { st with fin := true } := by
        simp [stepT2, hbad, hfin, hcomp]
      rw [hstep]
      exact hg
  simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hos
  by_cases hi : h / 16 < P.n
  swap
  · simp [hi] at hos
  simp only [hi, ↓reduceIte] at hos
  have hci := hc.pt _ hi
  have hS := stOf_mem P hci.hs
  obtain ⟨hpb, hps, hpt, hpk⟩ := hg.2 _ hi
  by_cases h0 : h % 16 = 0
  · simp only [h0, ↓reduceIte] at hos
    split_ifs at hos with hbs
    · simp only [Option.some.injEq] at hos
      subst hos
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hbs
      exact step_code0 T hT hc hg hbad hfin hcomp hi h0 hbs.1 hbs.2
  rw [ite_eq_right h0] at hos
  by_cases h1 : h % 16 = 1
  · rw [ite_eq_left h1] at hos
    rcases hb : (st.pts.getD (h / 16) PSt.empty).b with _ | bv
    · simp only [hb, reduceCtorEq] at hos
    rcases hs : (st.pts.getD (h / 16) PSt.empty).s with _ | sv
    · simp only [hb, hs, Option.some.injEq] at hos
      subst hos
      exact step_code1 T hT hc hg hbad hfin hcomp hi h1 hb hs
    · simp only [hb, hs, reduceCtorEq] at hos
  rw [ite_eq_right h1] at hos
  by_cases h2 : h % 16 = 2
  · rw [ite_eq_left h2] at hos
    rcases hs : (st.pts.getD (h / 16) PSt.empty).s with _ | sv
    · simp only [hs, reduceCtorEq] at hos
    rcases htj : (st.pts.getD (h / 16) PSt.empty).tJ with _ | tv
    · simp only [hs, htj, Option.some.injEq] at hos
      subst hos
      have := hps sv hs
      subst this
      exact step_code2 T hT hc hg hbad hfin hcomp hi h2 hs htj
    · simp only [hs, htj, reduceCtorEq] at hos
  rw [ite_eq_right h2] at hos
  rcases hs : (st.pts.getD (h / 16) PSt.empty).s with _ | sv
  · simp only [hs, reduceCtorEq] at hos
  rcases htj : (st.pts.getD (h / 16) PSt.empty).tJ with _ | tv
  · simp only [hs, htj, reduceCtorEq] at hos
  have := hps sv hs
  subst this
  have := (hpt tv htj).1
  subst this
  simp only [hs, htj, Option.getD_some, metaAt_eq P T hT hi hci.hs, jListM_eq P hS, jwListM_eq P hS] at hos
  split_ifs at hos with hq
  · simp only [Option.some.injEq] at hos
    subst hos
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hq
    exact step_code3 T hT hc hg hbad hfin hcomp hi h0 h1 h2 hs htj hq.1 hq.2

end Step

/-! ### The nine-point tables -/

theorem tabs9_info : T9.tabs9.info = (List.range 9).map (genInfo T9.P9) := by
  rw [show T9.tabs9.info = [T9.info0, T9.info1, T9.info2, T9.info3, T9.info4, T9.info5, T9.info6, T9.info7,
    T9.info8] from rfl, T9.info0_eq, T9.info1_eq, T9.info2_eq, T9.info3_eq, T9.info4_eq, T9.info5_eq, T9.info6_eq,
    T9.info7_eq, T9.info8_eq]
  rfl

theorem tabs9_srows : T9.tabs9.srows = (List.range 9).map (genSrows T9.P9) := by
  rw [show T9.tabs9.srows = [T9.srows0, T9.srows1, T9.srows2, T9.srows3, T9.srows4, T9.srows5, T9.srows6,
    T9.srows7, T9.srows8] from rfl, T9.srows0_eq, T9.srows1_eq, T9.srows2_eq, T9.srows3_eq, T9.srows4_eq,
    T9.srows5_eq, T9.srows6_eq, T9.srows7_eq, T9.srows8_eq]
  rfl

theorem tabs9_jrows : T9.tabs9.jrows = (List.range 9).map (genJrows T9.P9) := by
  rw [show T9.tabs9.jrows = [T9.jrows0, T9.jrows1, T9.jrows2, T9.jrows3, T9.jrows4, T9.jrows5, T9.jrows6,
    T9.jrows7, T9.jrows8] from rfl, T9.jrows0_eq, T9.jrows1_eq, T9.jrows2_eq, T9.jrows3_eq, T9.jrows4_eq,
    T9.jrows5_eq, T9.jrows6_eq, T9.jrows7_eq, T9.jrows8_eq]
  rfl

theorem tabs9_srv : T9.tabs9.srv = (List.range 9).map (genSrv T9.P9) := by
  rw [show T9.tabs9.srv = [T9.srv0, T9.srv1, T9.srv2, T9.srv3, T9.srv4, T9.srv5, T9.srv6, T9.srv7, T9.srv8]
    from rfl, T9.srv0_eq, T9.srv1_eq, T9.srv2_eq, T9.srv3_eq, T9.srv4_eq, T9.srv5_eq, T9.srv6_eq, T9.srv7_eq,
    T9.srv8_eq]
  rfl

theorem tabs9_groups : T9.tabs9.groups = (List.range 9).map (genGroups T9.P9) := by
  rw [show T9.tabs9.groups = [T9.groups0, T9.groups1, T9.groups2, T9.groups3, T9.groups4, T9.groups5,
    T9.groups6, T9.groups7, T9.groups8] from rfl, T9.groups0_eq, T9.groups1_eq, T9.groups2_eq, T9.groups3_eq,
    T9.groups4_eq, T9.groups5_eq, T9.groups6_eq, T9.groups7_eq, T9.groups8_eq]
  rfl

theorem tabs9_grows : T9.tabs9.grows = (List.range 9).map (genGrows T9.P9) := by
  rw [show T9.tabs9.grows = [T9.grows0, T9.grows1, T9.grows2, T9.grows3, T9.grows4, T9.grows5, T9.grows6,
    T9.grows7, T9.grows8] from rfl, T9.grows0_eq, T9.grows1_eq, T9.grows2_eq, T9.grows3_eq, T9.grows4_eq,
    T9.grows5_eq, T9.grows6_eq, T9.grows7_eq, T9.grows8_eq]
  rfl

theorem getD_map_range9 {α : Type} (f : ℕ → List α) {i : ℕ} (hi : i < T9.P9.n) :
    ((List.range 9).map f).getD i [] = f i := by
  have hi' : i < 9 := hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]

theorem tabsGen_tabs9 : TabsGen T9.P9 T9.tabs9 where
  info i hi := by rw [tabs9_info, getD_map_range9 _ hi]
  srows i hi := by rw [tabs9_srows, getD_map_range9 _ hi]
  jrows i hi := by rw [tabs9_jrows, getD_map_range9 _ hi]
  srv i hi := by rw [tabs9_srv, getD_map_range9 _ hi]
  groups i hi := by rw [tabs9_groups, getD_map_range9 _ hi]
  grows i hi := by rw [tabs9_grows, getD_map_range9 _ hi]

theorem tabs9_base : T9.tabs9.base = (base T9.P9 ++ [ge (Form.var 1) (Form.var 8) false]).map toSparse := by
  rw [show T9.tabs9.base = T9.baseAll from rfl, T9.baseAll_eq]

/-- An accepted plan of the nine-point search refutes every point `x` of the box at which the base rows hold and
for which canonical choices exist. -/
theorem refute_of_canon (E : List (List (ℕ × ℕ) × List HTok)) (hint : List (ℕ × ℕ) → ℕ)
    (hE : entriesOkHS (chordOptsT2 T9.P9 T9.tabs9) (ub T9.P9) 120 T9.tabs9.base E = true)
    (hcov : coversHS (chordOptsT2 T9.P9 T9.tabs9) (E.map Prod.fst) hint 120 [] = true)
    {x : ℕ → ℝ} (hbox : InBox (ub T9.P9) x) (hbase : AllHoldS T9.tabs9.base x)
    {s t : ℕ → ℕ} {k : ℕ → ℕ → ℕ} (hc : Canon T9.P9 x s t k) : False :=
  refute_planHS (chordOptsT2 T9.P9 T9.tabs9) (ub T9.P9) 120 T9.tabs9.base E hint hE 120 hcov x hbox hbase
    (fun path => GoodPts T9.P9 s t k (decodeT2 T9.P9 T9.tabs9 path).pts) goodPts_init
    (fun path h os hg hos => good_step T9.tabs9 tabsGen_tabs9 hc path h os hg hos)

end MainAux

end FreezeTag.Chord
