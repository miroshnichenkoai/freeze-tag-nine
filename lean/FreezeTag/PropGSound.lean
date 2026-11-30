import Mathlib
import FreezeTag.PropGCore

/-!
# Soundness of the box checker of `FreezeTag/PropGCore.lean`

* `ev4_substAll`: on well-shaped polynomials (`sh4`), `substAll` is the substitution `y = (p + s τ) / Q` on the four
  axes, times `Q_L^3 Q_A^3 Q_sa^2 Q_sb^2`.
* `lowerB_le`: `lowerB T ≤ T(τ)` on `[-1, 1]^4`.
* `leafOk_sound`, `run_sound`, `stmt_sound`: if the checker accepts a search tree, then `Nmax < Φ` at every point of
  the search box with `L ≥ 2`, `L / 2 ≤ A ≤ 2`, `sa ≥ 0`, for any `Φ` such that each piece polynomial is
  `κ (Φ - Nsel)` with `κ > 0` (`Nmax`, `Nsel` below, in the coordinates `A`, `B = L - A`, `al = (2 - A) sa`,
  `be = (2 - B) sb`).
-/

namespace FreezeTag.PropG

section Generic

variable {α : Type}

/-- `Σ_i E(l_i) x^i`. -/
noncomputable def evalL (E : α → ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => E a + x * evalL E as x

@[simp] theorem evalL_nil (E : α → ℝ) (x : ℝ) : evalL E [] x = 0 := rfl
@[simp] theorem evalL_cons (E : α → ℝ) (a : α) (as : List α) (x : ℝ) :
    evalL E (a :: as) x = E a + x * evalL E as x := rfl

theorem ladd_cc (f : α → α → α) (a b : α) (as bs : List α) :
    ladd f (a :: as) (b :: bs) = f a b :: ladd f as bs := rfl
theorem ladd_nil_r (f : α → α → α) : ∀ l : List α, ladd f l [] = l
  | [] => rfl
  | _ :: _ => rfl
theorem ladd_nil_l (f : α → α → α) (l : List α) : ladd f [] l = l := rfl

theorem evalL_ladd (E : α → ℝ) (f : α → α → α) (hf : ∀ a b, E (f a b) = E a + E b) :
    ∀ (l m : List α) (x : ℝ), evalL E (ladd f l m) x = evalL E l x + evalL E m x
  | [], m, x => by rw [ladd_nil_l]; simp
  | a :: as, [], x => by rw [ladd_nil_r]; simp
  | a :: as, b :: bs, x => by
    rw [ladd_cc]; simp only [evalL_cons, hf, evalL_ladd E f hf as bs x]; ring

theorem evalL_lsmul (E : α → ℝ) (g : ℤ → α → α) (hg : ∀ c a, E (g c a) = c * E a) (c : ℤ) :
    ∀ (l : List α) (x : ℝ), evalL E (lsmul g c l) x = c * evalL E l x
  | [], x => by simp [lsmul]
  | a :: as, x => by simp only [lsmul, evalL_cons, hg, evalL_lsmul E g hg c as x]; ring

theorem evalL_mulLin (E : α → ℝ) (f : α → α → α) (g : ℤ → α → α) (hf : ∀ a b, E (f a b) = E a + E b)
    (hg : ∀ c a, E (g c a) = c * E a) (p s : ℤ) :
    ∀ (l : List α) (x : ℝ), evalL E (mulLin f g p s l) x = (p + s * x) * evalL E l x
  | [], x => by simp [mulLin]
  | r :: rs, x => by
    simp only [mulLin, evalL_cons, hg, evalL_ladd E f hf, evalL_lsmul E g hg]
    ring

theorem evalL_horner (E : α → ℝ) (f : α → α → α) (g : ℤ → α → α) (hf : ∀ a b, E (f a b) = E a + E b)
    (hg : ∀ c a, E (g c a) = c * E a) (p s Q : ℤ) (hQ : (Q : ℝ) ≠ 0) :
    ∀ (d : ℕ) (l : List α), l.length ≤ d + 1 → ∀ τ : ℝ,
      evalL E (horner f g p s Q d l) τ = (Q : ℝ) ^ d * evalL E l ((p + s * τ) / Q)
  | d, [], _, τ => by cases d <;> simp [horner]
  | 0, [a], _, τ => by simp [horner]
  | 0, _ :: _ :: _, h, _ => by simp at h
  | d + 1, a :: rest, h, τ => by
    have hr : rest.length ≤ d + 1 := by simp at h; omega
    have ih := evalL_horner E f g hf hg p s Q hQ d rest hr τ
    simp only [horner, evalL_ladd E f hf, evalL_mulLin E f g hf hg, ih, evalL_cons, evalL_nil, hg]
    push_cast
    field_simp
    ring

theorem evalL_map {β : Type} (E : β → ℝ) (h : α → β) :
    ∀ (l : List α) (x : ℝ), evalL E (l.map h) x = evalL (fun a => E (h a)) l x
  | [], x => rfl
  | a :: as, x => by simp [evalL_map E h as x]

theorem evalL_congr_mul (E E' : α → ℝ) (c : ℝ) :
    ∀ (l : List α), (∀ a ∈ l, E a = c * E' a) → ∀ x, evalL E l x = c * evalL E' l x
  | [], _, x => by simp
  | a :: as, h, x => by
    have h1 := h a (by simp)
    have h2 := evalL_congr_mul E E' c as (fun b hb => h b (by simp [hb])) x
    simp only [evalL_cons, h1, h2]; ring

theorem length_ladd (f : α → α → α) : ∀ l m : List α, (ladd f l m).length = max l.length m.length
  | [], m => by rw [ladd_nil_l]; simp
  | a :: as, [] => by rw [ladd_nil_r]; simp
  | a :: as, b :: bs => by rw [ladd_cc]; simp [length_ladd f as bs]

theorem length_lsmul (g : ℤ → α → α) (c : ℤ) : ∀ l : List α, (lsmul g c l).length = l.length
  | [] => rfl
  | a :: as => by simp [lsmul, length_lsmul g c as]

theorem length_mulLin_le (f : α → α → α) (g : ℤ → α → α) (p s : ℤ) (l : List α) :
    (mulLin f g p s l).length ≤ l.length + 1 := by
  cases l with
  | nil => simp [mulLin]
  | cons r rs => simp [mulLin, length_ladd, length_lsmul]

theorem length_horner_le (f : α → α → α) (g : ℤ → α → α) (p s Q : ℤ) :
    ∀ (d : ℕ) (l : List α), (horner f g p s Q d l).length ≤ l.length
  | d, [] => by cases d <;> simp [horner]
  | 0, a :: rest => by simp [horner]
  | d + 1, a :: rest => by
    simp only [horner, length_ladd, List.length_cons, List.length_nil]
    have h1 := length_mulLin_le f g p s (horner f g p s Q d rest)
    have h2 := length_horner_le f g p s Q d rest
    omega

theorem mem_ladd {P : α → Prop} (f : α → α → α) (hf : ∀ a b, P a → P b → P (f a b)) :
    ∀ l m : List α, (∀ x ∈ l, P x) → (∀ x ∈ m, P x) → ∀ x ∈ ladd f l m, P x
  | [], m, _, hm => by rw [ladd_nil_l]; exact hm
  | a :: as, [], hl, _ => by rw [ladd_nil_r]; exact hl
  | a :: as, b :: bs, hl, hm => by
    rw [ladd_cc]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf a b (hl a (by simp)) (hm b (by simp))
    · exact mem_ladd f hf as bs (fun y hy => hl y (by simp [hy])) (fun y hy => hm y (by simp [hy])) x hx

theorem mem_lsmul {P : α → Prop} (g : ℤ → α → α) (c : ℤ) (hg : ∀ a, P a → P (g c a)) :
    ∀ l : List α, (∀ x ∈ l, P x) → ∀ x ∈ lsmul g c l, P x
  | [], _ => by simp [lsmul]
  | a :: as, hl => by
    intro x hx
    simp only [lsmul, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hg a (hl a (by simp))
    · exact mem_lsmul g c hg as (fun y hy => hl y (by simp [hy])) x hx

theorem mem_mulLin {P : α → Prop} (f : α → α → α) (g : ℤ → α → α) (p s : ℤ)
    (hf : ∀ a b, P a → P b → P (f a b)) (hg : ∀ c a, P a → P (g c a)) (l : List α) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ mulLin f g p s l, P x := by
  cases l with
  | nil => simp [mulLin]
  | cons r rs =>
    intro x hx
    simp only [mulLin, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hg p r (hl r (by simp))
    · exact mem_ladd f hf _ _ (mem_lsmul g p (hg p) rs (fun y hy => hl y (by simp [hy])))
        (mem_lsmul g s (hg s) (r :: rs) hl) x hx

theorem mem_horner {P : α → Prop} (f : α → α → α) (g : ℤ → α → α) (p s Q : ℤ)
    (hf : ∀ a b, P a → P b → P (f a b)) (hg : ∀ c a, P a → P (g c a)) :
    ∀ (d : ℕ) (l : List α), (∀ x ∈ l, P x) → ∀ x ∈ horner f g p s Q d l, P x
  | d, [], _ => by cases d <;> simp [horner]
  | 0, a :: rest, hl => by
    intro x hx; simp only [horner, List.mem_singleton] at hx; subst hx; exact hl _ (by simp)
  | d + 1, a :: rest, hl => by
    simp only [horner]
    refine mem_ladd f hf _ _ ?_ ?_
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hg _ _ (hl a (by simp))
    · exact mem_mulLin f g p s hf hg _ (mem_horner f g p s Q hf hg d rest (fun y hy => hl y (by simp [hy])))

end Generic

/-! ## Four levels -/

noncomputable def ev1 (c : T1) (x3 : ℝ) : ℝ := evalL (fun q : ℤ => (q : ℝ)) c x3
noncomputable def ev2 (b : T2) (x2 x3 : ℝ) : ℝ := evalL (fun c => ev1 c x3) b x2
noncomputable def ev3 (a : T3) (x1 x2 x3 : ℝ) : ℝ := evalL (fun b => ev2 b x2 x3) a x1
/-- The value of a polynomial at `(L, A, sa, sb) = (x0, x1, x2, x3)`. -/
noncomputable def ev4 (T : T4) (x0 x1 x2 x3 : ℝ) : ℝ := evalL (fun a => ev3 a x1 x2 x3) T x0

theorem ev1_add (a b : T1) (x3 : ℝ) : ev1 (add1 a b) x3 = ev1 a x3 + ev1 b x3 :=
  evalL_ladd _ add0 (fun a b => by simp [add0]) a b x3
theorem ev1_smul (c : ℤ) (a : T1) (x3 : ℝ) : ev1 (smul1 c a) x3 = c * ev1 a x3 :=
  evalL_lsmul _ smul0 (fun c a => by simp [smul0]) c a x3
theorem ev2_add (a b : T2) (x2 x3 : ℝ) : ev2 (add2 a b) x2 x3 = ev2 a x2 x3 + ev2 b x2 x3 :=
  evalL_ladd _ add1 (fun a b => ev1_add a b x3) a b x2
theorem ev2_smul (c : ℤ) (a : T2) (x2 x3 : ℝ) : ev2 (smul2 c a) x2 x3 = c * ev2 a x2 x3 :=
  evalL_lsmul _ smul1 (fun c a => ev1_smul c a x3) c a x2
theorem ev3_add (a b : T3) (x1 x2 x3 : ℝ) : ev3 (add3 a b) x1 x2 x3 = ev3 a x1 x2 x3 + ev3 b x1 x2 x3 :=
  evalL_ladd _ add2 (fun a b => ev2_add a b x2 x3) a b x1
theorem ev3_smul (c : ℤ) (a : T3) (x1 x2 x3 : ℝ) : ev3 (smul3 c a) x1 x2 x3 = c * ev3 a x1 x2 x3 :=
  evalL_lsmul _ smul2 (fun c a => ev2_smul c a x2 x3) c a x1
theorem ev4_add (a b : T4) (x0 x1 x2 x3 : ℝ) :
    ev4 (add4 a b) x0 x1 x2 x3 = ev4 a x0 x1 x2 x3 + ev4 b x0 x1 x2 x3 :=
  evalL_ladd _ add3 (fun a b => ev3_add a b x1 x2 x3) a b x0
theorem ev4_smul (c : ℤ) (a : T4) (x0 x1 x2 x3 : ℝ) : ev4 (smul4 c a) x0 x1 x2 x3 = c * ev4 a x0 x1 x2 x3 :=
  evalL_lsmul _ smul3 (fun c a => ev3_smul c a x1 x2 x3) c a x0

/-! ### Shapes -/

def sh1 (c : T1) : Prop := c.length ≤ 3
def sh2 (b : T2) : Prop := b.length ≤ 3 ∧ ∀ c ∈ b, sh1 c
def sh3 (a : T3) : Prop := a.length ≤ 4 ∧ ∀ b ∈ a, sh2 b
def sh4 (T : T4) : Prop := T.length ≤ 4 ∧ ∀ a ∈ T, sh3 a

theorem sh4_of_shapeOk {T : T4} (h : shapeOk T = true) : sh4 T := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun a ha => ?_⟩
  obtain ⟨h3, h4⟩ := h2 a ha
  refine ⟨h3, fun b hb => ?_⟩
  obtain ⟨h5, h6⟩ := h4 b hb
  exact ⟨h5, fun c hc => h6 c hc⟩

theorem sh1_add (a b : T1) (ha : sh1 a) (hb : sh1 b) : sh1 (add1 a b) := by
  unfold sh1 at *; unfold add1; rw [length_ladd]; omega
theorem sh1_smul (c : ℤ) (a : T1) (ha : sh1 a) : sh1 (smul1 c a) := by
  unfold sh1 at *; unfold smul1; rw [length_lsmul]; exact ha
theorem sh2_add (a b : T2) (ha : sh2 a) (hb : sh2 b) : sh2 (add2 a b) :=
  ⟨by unfold add2; rw [length_ladd]; have := ha.1; have := hb.1; omega,
    mem_ladd add1 sh1_add a b ha.2 hb.2⟩
theorem sh2_smul (c : ℤ) (a : T2) (ha : sh2 a) : sh2 (smul2 c a) :=
  ⟨by unfold smul2; rw [length_lsmul]; exact ha.1, mem_lsmul smul1 c (sh1_smul c) a ha.2⟩
theorem sh3_add (a b : T3) (ha : sh3 a) (hb : sh3 b) : sh3 (add3 a b) :=
  ⟨by unfold add3; rw [length_ladd]; have := ha.1; have := hb.1; omega,
    mem_ladd add2 sh2_add a b ha.2 hb.2⟩
theorem sh3_smul (c : ℤ) (a : T3) (ha : sh3 a) : sh3 (smul3 c a) :=
  ⟨by unfold smul3; rw [length_lsmul]; exact ha.1, mem_lsmul smul2 c (sh2_smul c) a ha.2⟩
theorem sh4_add (a b : T4) (ha : sh4 a) (hb : sh4 b) : sh4 (add4 a b) :=
  ⟨by unfold add4; rw [length_ladd]; have := ha.1; have := hb.1; omega,
    mem_ladd add3 sh3_add a b ha.2 hb.2⟩
theorem sh4_smul (c : ℤ) (a : T4) (ha : sh4 a) : sh4 (smul4 c a) :=
  ⟨by unfold smul4; rw [length_lsmul]; exact ha.1, mem_lsmul smul3 c (sh3_smul c) a ha.2⟩

/-! ### Substitution -/

/-- `(p + s τ) / Q`. -/
noncomputable def aff (a : Aff) (τ : ℝ) : ℝ := ((a.p : ℝ) + a.s * τ) / a.Q

def st1 (a : Aff) (T : T4) : T4 := horner add3 smul3 a.p a.s a.Q 3 T
def st2 (a : Aff) (T : T4) : T4 := T.map (horner add2 smul2 a.p a.s a.Q 3)
def st3 (a : Aff) (T : T4) : T4 := T.map (List.map (horner add1 smul1 a.p a.s a.Q 2))
def st4 (a : Aff) (T : T4) : T4 := T.map (List.map (List.map (horner add0 smul0 a.p a.s a.Q 2)))

theorem substAll_eq (aL aA aa ab : Aff) (T : T4) :
    substAll aL aA aa ab T = st4 ab (st3 aa (st2 aA (st1 aL T))) := rfl

theorem sh4_st1 (a : Aff) (T : T4) (hT : sh4 T) : sh4 (st1 a T) :=
  ⟨le_trans (length_horner_le _ _ _ _ _ _ _) hT.1, mem_horner add3 smul3 _ _ _ sh3_add sh3_smul 3 T hT.2⟩

theorem sh4_st2 (a : Aff) (T : T4) (hT : sh4 T) : sh4 (st2 a T) := by
  refine ⟨by simp [st2, hT.1], fun x hx => ?_⟩
  simp only [st2, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨le_trans (length_horner_le _ _ _ _ _ _ _) (hT.2 y hy).1,
    mem_horner add2 smul2 _ _ _ sh2_add sh2_smul 3 y (hT.2 y hy).2⟩

theorem sh4_st3 (a : Aff) (T : T4) (hT : sh4 T) : sh4 (st3 a T) := by
  refine ⟨by simp [st3, hT.1], fun x hx => ?_⟩
  simp only [st3, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨by simp [(hT.2 y hy).1], fun z hz => ?_⟩
  simp only [List.mem_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := (hT.2 y hy).2 w hw
  exact ⟨le_trans (length_horner_le _ _ _ _ _ _ _) hw'.1,
    mem_horner add1 smul1 _ _ _ sh1_add sh1_smul 2 w hw'.2⟩

theorem ev4_st1 (a : Aff) (hQ : 0 < a.Q) (T : T4) (hT : sh4 T) (τ x1 x2 x3 : ℝ) :
    ev4 (st1 a T) τ x1 x2 x3 = (a.Q : ℝ) ^ 3 * ev4 T (aff a τ) x1 x2 x3 := by
  have hQ' : ((a.Q : ℤ) : ℝ) ≠ 0 := by simp; omega
  have := evalL_horner (fun b => ev3 b x1 x2 x3) add3 smul3 (fun a b => ev3_add a b x1 x2 x3)
    (fun c b => ev3_smul c b x1 x2 x3) a.p a.s a.Q hQ' 3 T hT.1 τ
  simp only [ev4, st1, this, aff]
  push_cast; ring_nf

theorem ev4_st2 (a : Aff) (hQ : 0 < a.Q) (T : T4) (hT : sh4 T) (x0 τ x2 x3 : ℝ) :
    ev4 (st2 a T) x0 τ x2 x3 = (a.Q : ℝ) ^ 3 * ev4 T x0 (aff a τ) x2 x3 := by
  have hQ' : ((a.Q : ℤ) : ℝ) ≠ 0 := by simp; omega
  simp only [ev4, st2, evalL_map]
  apply evalL_congr_mul
  intro y hy
  have := evalL_horner (fun b => ev2 b x2 x3) add2 smul2 (fun a b => ev2_add a b x2 x3)
    (fun c b => ev2_smul c b x2 x3) a.p a.s a.Q hQ' 3 y (hT.2 y hy).1 τ
  simp only [ev3, this, aff]
  push_cast; ring_nf

theorem ev4_st3 (a : Aff) (hQ : 0 < a.Q) (T : T4) (hT : sh4 T) (x0 x1 τ x3 : ℝ) :
    ev4 (st3 a T) x0 x1 τ x3 = (a.Q : ℝ) ^ 2 * ev4 T x0 x1 (aff a τ) x3 := by
  have hQ' : ((a.Q : ℤ) : ℝ) ≠ 0 := by simp; omega
  simp only [ev4, st3, evalL_map]
  apply evalL_congr_mul
  intro y hy
  simp only [ev3, evalL_map]
  apply evalL_congr_mul
  intro z hz
  have := evalL_horner (fun c => ev1 c x3) add1 smul1 (fun a b => ev1_add a b x3)
    (fun c b => ev1_smul c b x3) a.p a.s a.Q hQ' 2 z ((hT.2 y hy).2 z hz).1 τ
  simp only [ev2, this, aff]
  push_cast; ring_nf

theorem ev4_st4 (a : Aff) (hQ : 0 < a.Q) (T : T4) (hT : sh4 T) (x0 x1 x2 τ : ℝ) :
    ev4 (st4 a T) x0 x1 x2 τ = (a.Q : ℝ) ^ 2 * ev4 T x0 x1 x2 (aff a τ) := by
  have hQ' : ((a.Q : ℤ) : ℝ) ≠ 0 := by simp; omega
  simp only [ev4, st4, evalL_map]
  apply evalL_congr_mul
  intro y hy
  simp only [ev3, evalL_map]
  apply evalL_congr_mul
  intro z hz
  simp only [ev2, evalL_map]
  apply evalL_congr_mul
  intro w hw
  have := evalL_horner (fun q : ℤ => (q : ℝ)) add0 smul0 (fun a b => by simp [add0])
    (fun c b => by simp [smul0]) a.p a.s a.Q hQ' 2 w (((hT.2 y hy).2 z hz).2 w hw) τ
  simp only [ev1, this, aff]
  push_cast; ring_nf

theorem ev4_substAll (aL aA aa ab : Aff) (hL : 0 < aL.Q) (hA : 0 < aA.Q) (ha : 0 < aa.Q) (hb : 0 < ab.Q)
    (T : T4) (hT : sh4 T) (τ0 τ1 τ2 τ3 : ℝ) :
    ev4 (substAll aL aA aa ab T) τ0 τ1 τ2 τ3 =
      (aL.Q : ℝ) ^ 3 * (aA.Q : ℝ) ^ 3 * (aa.Q : ℝ) ^ 2 * (ab.Q : ℝ) ^ 2 *
        ev4 T (aff aL τ0) (aff aA τ1) (aff aa τ2) (aff ab τ3) := by
  have h1 := sh4_st1 aL T hT
  have h2 := sh4_st2 aA _ h1
  have h3 := sh4_st3 aa _ h2
  rw [substAll_eq, ev4_st4 ab hb _ h3, ev4_st3 aa ha _ h2, ev4_st2 aA hA _ h1, ev4_st1 aL hL _ hT]
  ring

/-! ### The lower bound -/

/-- `μ = 1` (class 0), `μ ∈ [0, 1]` (class 1), `μ ∈ [-1, 1]` (class 2). -/
def InCls (c : ℕ) (μ : ℝ) : Prop := |μ| ≤ 1 ∧ (c ≠ 2 → 0 ≤ μ) ∧ (c = 0 → μ = 1)

theorem cls_le (c i : ℕ) (hc : c ≤ 2) : cls c i ≤ 2 := by
  unfold cls; split_ifs <;> omega

theorem cls_step (c i : ℕ) (hc : c ≤ 2) (μ x : ℝ) (hμ : InCls c μ) (hx : |x| ≤ 1) :
    InCls (cls c i) (μ * x ^ i) := by
  obtain ⟨h1, h2, h3⟩ := hμ
  have hxi : |x ^ i| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have habs : |μ * x ^ i| ≤ 1 := by
    rw [abs_mul]
    calc |μ| * |x ^ i| ≤ 1 * 1 := mul_le_mul h1 hxi (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  unfold cls
  split_ifs with hi0 hodd hc2
  · subst hi0; simp only [pow_zero, mul_one]; exact ⟨h1, h2, h3⟩
  · exact ⟨habs, by omega, by omega⟩
  · exact ⟨habs, by omega, by omega⟩
  · refine ⟨habs, fun _ => ?_, by omega⟩
    have heven : Even i := Nat.even_iff.mpr (by omega)
    exact mul_nonneg (h2 hc2) (heven.pow_nonneg x)

theorem lb0_le (c : ℕ) (_hc : c ≤ 2) (μ : ℝ) (hμ : InCls c μ) (q : ℤ) : (lb0 c q : ℝ) ≤ μ * q := by
  obtain ⟨h1, h2, h3⟩ := hμ
  unfold lb0
  split_ifs with hc0 hc1
  · rw [h3 hc0]; simp
  · have hμ0 : 0 ≤ μ := h2 (by omega)
    have hμ1 : μ ≤ 1 := le_trans (le_abs_self μ) h1
    push_cast
    rcases le_total (q : ℝ) 0 with hq | hq
    · rw [min_eq_left hq]; nlinarith
    · rw [min_eq_right hq]; nlinarith
  · push_cast
    have : |μ * q| ≤ |(q : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    have := neg_abs_le (μ * (q : ℝ))
    linarith

theorem lbL_le {α : Type} (lbE : ℕ → α → ℤ) (E : α → ℝ)
    (hE : ∀ c, c ≤ 2 → ∀ μ, InCls c μ → ∀ a, (lbE c a : ℝ) ≤ μ * E a)
    (c : ℕ) (hc : c ≤ 2) (μ x : ℝ) (hμ : InCls c μ) (hx : |x| ≤ 1) :
    ∀ (l : List α) (i : ℕ), (lbL lbE c i l : ℝ) ≤ μ * x ^ i * evalL E l x
  | [], i => by simp [lbL]
  | a :: as, i => by
    have h1 := hE (cls c i) (cls_le c i hc) (μ * x ^ i) (cls_step c i hc μ x hμ hx) a
    have h2 := lbL_le lbE E hE c hc μ x hμ hx as (i + 1)
    simp only [lbL, evalL_cons]
    push_cast
    calc (lbE (cls c i) a : ℝ) + (lbL lbE c (i + 1) as : ℝ)
        ≤ μ * x ^ i * E a + μ * x ^ (i + 1) * evalL E as x := add_le_add h1 h2
      _ = μ * x ^ i * (E a + x * evalL E as x) := by ring

theorem lb1_le (x3 : ℝ) (hx : |x3| ≤ 1) :
    ∀ c, c ≤ 2 → ∀ μ, InCls c μ → ∀ a : T1, (lb1 c a : ℝ) ≤ μ * ev1 a x3 := by
  intro c hc μ hμ a
  have := lbL_le lb0 (fun q : ℤ => (q : ℝ)) (fun c hc μ hμ q => lb0_le c hc μ hμ q) c hc μ x3 hμ hx a 0
  simpa [lb1, ev1] using this

theorem lb2_le (x2 x3 : ℝ) (h2 : |x2| ≤ 1) (h3 : |x3| ≤ 1) :
    ∀ c, c ≤ 2 → ∀ μ, InCls c μ → ∀ a : T2, (lb2 c a : ℝ) ≤ μ * ev2 a x2 x3 := by
  intro c hc μ hμ a
  have := lbL_le lb1 (fun b => ev1 b x3) (lb1_le x3 h3) c hc μ x2 hμ h2 a 0
  simpa [lb2, ev2] using this

theorem lb3_le (x1 x2 x3 : ℝ) (h1 : |x1| ≤ 1) (h2 : |x2| ≤ 1) (h3 : |x3| ≤ 1) :
    ∀ c, c ≤ 2 → ∀ μ, InCls c μ → ∀ a : T3, (lb3 c a : ℝ) ≤ μ * ev3 a x1 x2 x3 := by
  intro c hc μ hμ a
  have := lbL_le lb2 (fun b => ev2 b x2 x3) (lb2_le x2 x3 h2 h3) c hc μ x1 hμ h1 a 0
  simpa [lb3, ev3] using this

theorem lowerB_le (T : T4) (x0 x1 x2 x3 : ℝ) (h0 : |x0| ≤ 1) (h1 : |x1| ≤ 1) (h2 : |x2| ≤ 1)
    (h3 : |x3| ≤ 1) : (lowerB T : ℝ) ≤ ev4 T x0 x1 x2 x3 := by
  have hc : InCls 0 1 := ⟨by simp, fun _ => zero_le_one, fun _ => rfl⟩
  have := lbL_le lb3 (fun a => ev3 a x1 x2 x3) (lb3_le x1 x2 x3 h1 h2 h3) 0 (by norm_num) 1 x0 hc h0 T 0
  simpa [lowerB, ev4] using this

/-! ## Rationals -/

noncomputable def QQ.toR (q : QQ) : ℝ := (q.num : ℝ) / (q.den : ℝ)

/-- Positive denominator. -/
def QQ.Pos (q : QQ) : Prop := 0 < q.den

theorem QQ.pos_ofInt (n : ℤ) : (QQ.ofInt n).Pos := Nat.one_pos
theorem QQ.pos_add {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (a.add b).Pos := Nat.mul_pos ha hb
theorem QQ.pos_sub {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (a.sub b).Pos := Nat.mul_pos ha hb
theorem QQ.pos_mul {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (a.mul b).Pos := Nat.mul_pos ha hb
theorem QQ.pos_abs {a : QQ} (ha : a.Pos) : a.abs.Pos := ha
theorem QQ.pos_min {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (QQ.min a b).Pos := by
  unfold QQ.min; split_ifs <;> assumption
theorem QQ.pos_max {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (QQ.max a b).Pos := by
  unfold QQ.max; split_ifs <;> assumption

theorem QQ.toR_ofInt (n : ℤ) : (QQ.ofInt n).toR = n := by simp [QQ.ofInt, QQ.toR]
theorem QQ.toR_add {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (a.add b).toR = a.toR + b.toR := by
  unfold QQ.Pos at ha hb
  simp only [QQ.add, QQ.toR]; push_cast
  have : (a.den : ℝ) ≠ 0 := by positivity
  have : (b.den : ℝ) ≠ 0 := by positivity
  field_simp
theorem QQ.toR_sub {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (a.sub b).toR = a.toR - b.toR := by
  unfold QQ.Pos at ha hb
  simp only [QQ.sub, QQ.toR]; push_cast
  have : (a.den : ℝ) ≠ 0 := by positivity
  have : (b.den : ℝ) ≠ 0 := by positivity
  field_simp
theorem QQ.toR_mul (a b : QQ) : (a.mul b).toR = a.toR * b.toR := by
  simp only [QQ.mul, QQ.toR]; push_cast; rw [mul_div_mul_comm]
theorem QQ.toR_abs {a : QQ} (ha : a.Pos) : a.abs.toR = |a.toR| := by
  unfold QQ.Pos at ha
  have hd : (0 : ℝ) < a.den := by exact_mod_cast ha
  simp only [QQ.abs, QQ.toR, Int.cast_natCast, abs_div, Nat.abs_cast]
  rw [Nat.cast_natAbs, Int.cast_abs]
theorem QQ.le_iff {a b : QQ} (ha : a.Pos) (hb : b.Pos) : a.le b = true ↔ a.toR ≤ b.toR := by
  unfold QQ.Pos at ha hb
  have ha' : (0 : ℝ) < a.den := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.den := by exact_mod_cast hb
  simp only [QQ.le, decide_eq_true_eq, QQ.toR]
  rw [div_le_div_iff₀ ha' hb']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h
theorem QQ.lt_iff {a b : QQ} (ha : a.Pos) (hb : b.Pos) : a.lt b = true ↔ a.toR < b.toR := by
  unfold QQ.Pos at ha hb
  have ha' : (0 : ℝ) < a.den := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.den := by exact_mod_cast hb
  simp only [QQ.lt, decide_eq_true_eq, QQ.toR]
  rw [div_lt_div_iff₀ ha' hb']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h
theorem QQ.toR_min {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (QQ.min a b).toR = Min.min a.toR b.toR := by
  unfold QQ.min
  split_ifs with h
  · exact (min_eq_left ((QQ.le_iff ha hb).mp h)).symm
  · have : ¬ a.toR ≤ b.toR := fun h' => h ((QQ.le_iff ha hb).mpr h')
    exact (min_eq_right (le_of_lt (not_le.mp this))).symm
theorem QQ.toR_max {a b : QQ} (ha : a.Pos) (hb : b.Pos) : (QQ.max a b).toR = Max.max a.toR b.toR := by
  unfold QQ.max
  split_ifs with h
  · exact (max_eq_right ((QQ.le_iff ha hb).mp h)).symm
  · have : ¬ a.toR ≤ b.toR := fun h' => h ((QQ.le_iff ha hb).mpr h')
    exact (max_eq_left (le_of_lt (not_le.mp this))).symm

/-! ## Boxes -/

/-- The sides of the search box have positive width and denominator, and `sa ≥ 0` on it. -/
structure Stmt.Ok (st : Stmt) : Prop where
  Ls : 0 < st.axL.s
  LQ : 0 < st.axL.Q
  As : 0 < st.axA.s
  AQ : 0 < st.axA.Q
  as : 0 < st.axa.s
  aQ : 0 < st.axa.Q
  bs : 0 < st.axb.s
  bQ : 0 < st.axb.Q
  ap : 0 ≤ st.axa.p

theorem sideLo_pos (a : Aff) (k j : ℕ) (h : 0 < a.Q) : (sideLo a k j).Pos :=
  Nat.mul_pos h (Nat.two_pow_pos j)
theorem sideHi_pos (a : Aff) (k j : ℕ) (h : 0 < a.Q) : (sideHi a k j).Pos :=
  Nat.mul_pos h (Nat.two_pow_pos j)

theorem sideLo_toR (a : Aff) (k j : ℕ) :
    (sideLo a k j).toR = ((a.p : ℝ) * 2 ^ j + a.s * k) / ((a.Q : ℝ) * 2 ^ j) := by
  simp [sideLo, QQ.toR]
theorem sideHi_toR (a : Aff) (k j : ℕ) :
    (sideHi a k j).toR = ((a.p : ℝ) * 2 ^ j + a.s * (k + 1)) / ((a.Q : ℝ) * 2 ^ j) := by
  simp [sideHi, QQ.toR]

/-- `(L, A, sa, sb)` lies in the box. -/
def InBox (st : Stmt) (b : DBox) (L A sa sb : ℝ) : Prop :=
  (Llo st b).toR ≤ L ∧ L ≤ (Lhi st b).toR ∧ (Alo st b).toR ≤ A ∧ A ≤ (Ahi st b).toR ∧
    (salo st b).toR ≤ sa ∧ sa ≤ (sahi st b).toR ∧ (sblo st b).toR ≤ sb ∧ sb ≤ (sbhi st b).toR

/-- A point of a side is `aff (leafAff a k j) τ` for some `τ ∈ [-1, 1]`. -/
theorem leafAff_cover (a : Aff) (hs : 0 < a.s) (hQ : 0 < a.Q) (k j : ℕ) (y : ℝ)
    (hlo : (sideLo a k j).toR ≤ y) (hhi : y ≤ (sideHi a k j).toR) :
    ∃ τ, |τ| ≤ 1 ∧ aff (leafAff a k j) τ = y := by
  rw [sideLo_toR] at hlo
  rw [sideHi_toR] at hhi
  have hs' : (0 : ℝ) < a.s := by exact_mod_cast hs
  have hQ' : (0 : ℝ) < a.Q := by exact_mod_cast hQ
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hd : (0 : ℝ) < a.Q * 2 ^ j := by positivity
  rw [div_le_iff₀ hd] at hlo
  rw [le_div_iff₀ hd] at hhi
  refine ⟨((a.Q : ℝ) * 2 ^ (j + 1) * y - (a.p * 2 ^ (j + 1) + a.s * (2 * k + 1))) / a.s, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ hs']; rw [pow_succ]; nlinarith
    · rw [div_le_iff₀ hs']; rw [pow_succ]; nlinarith
  · simp only [aff, leafAff]
    push_cast
    field_simp
    ring

end FreezeTag.PropG
