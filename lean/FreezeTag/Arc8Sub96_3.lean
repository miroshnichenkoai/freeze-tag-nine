import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk224

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_24 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 24])

theorem Arc8Q96_24_cover : covers (badSides Arc8P) (Arc8Q96_24.map Prod.fst) 8 6 [96, 24] = true := by
  decide +kernel

theorem Arc8Q96_24_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_24 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_24 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 24]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_24_ok x hbox 6 [96, 24] Arc8Q96_24_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_25 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 25])

theorem Arc8Q96_25_cover : covers (badSides Arc8P) (Arc8Q96_25.map Prod.fst) 8 6 [96, 25] = true := by
  decide +kernel

theorem Arc8Q96_25_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_25 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_25 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 25]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_25_ok x hbox 6 [96, 25] Arc8Q96_25_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_26 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 26])

theorem Arc8Q96_26_cover : covers (badSides Arc8P) (Arc8Q96_26.map Prod.fst) 8 6 [96, 26] = true := by
  decide +kernel

theorem Arc8Q96_26_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_26 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_26 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 26]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_26_ok x hbox 6 [96, 26] Arc8Q96_26_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_27 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 27])

theorem Arc8Q96_27_cover : covers (badSides Arc8P) (Arc8Q96_27.map Prod.fst) 8 6 [96, 27] = true := by
  decide +kernel

theorem Arc8Q96_27_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_27 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_27 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 27]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_27_ok x hbox 6 [96, 27] Arc8Q96_27_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_28 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 28])

theorem Arc8Q96_28_cover : covers (badSides Arc8P) (Arc8Q96_28.map Prod.fst) 8 6 [96, 28] = true := by
  decide +kernel

theorem Arc8Q96_28_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_28 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_28 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 28]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_28_ok x hbox 6 [96, 28] Arc8Q96_28_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_29 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 29])

theorem Arc8Q96_29_cover : covers (badSides Arc8P) (Arc8Q96_29.map Prod.fst) 8 6 [96, 29] = true := by
  decide +kernel

theorem Arc8Q96_29_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_29 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_29 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 29]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_29_ok x hbox 6 [96, 29] Arc8Q96_29_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_30 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 30])

theorem Arc8Q96_30_cover : covers (badSides Arc8P) (Arc8Q96_30.map Prod.fst) 8 6 [96, 30] = true := by
  decide +kernel

theorem Arc8Q96_30_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_30 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_30 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 30]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_30_ok x hbox 6 [96, 30] Arc8Q96_30_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_31 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 31])

theorem Arc8Q96_31_cover : covers (badSides Arc8P) (Arc8Q96_31.map Prod.fst) 8 6 [96, 31] = true := by
  decide +kernel

theorem Arc8Q96_31_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_31 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_31 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 31]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_31_ok x hbox 6 [96, 31] Arc8Q96_31_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
