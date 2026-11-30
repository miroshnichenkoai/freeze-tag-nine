import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk224
import FreezeTag.Arc8Chunk225

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_32 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 32])

theorem Arc8Q96_32_cover : covers (badSides Arc8P) (Arc8Q96_32.map Prod.fst) 8 6 [96, 32] = true := by
  decide +kernel

theorem Arc8Q96_32_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_32 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_32 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 32]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_32_ok x hbox 6 [96, 32] Arc8Q96_32_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_33 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 33])

theorem Arc8Q96_33_cover : covers (badSides Arc8P) (Arc8Q96_33.map Prod.fst) 8 6 [96, 33] = true := by
  decide +kernel

theorem Arc8Q96_33_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_33 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_33 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 33]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_33_ok x hbox 6 [96, 33] Arc8Q96_33_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_34 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 34])

theorem Arc8Q96_34_cover : covers (badSides Arc8P) (Arc8Q96_34.map Prod.fst) 8 6 [96, 34] = true := by
  decide +kernel

theorem Arc8Q96_34_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_34 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_34 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 34]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_34_ok x hbox 6 [96, 34] Arc8Q96_34_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_35 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 35])

theorem Arc8Q96_35_cover : covers (badSides Arc8P) (Arc8Q96_35.map Prod.fst) 8 6 [96, 35] = true := by
  decide +kernel

theorem Arc8Q96_35_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_35 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_35 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 35]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_35_ok x hbox 6 [96, 35] Arc8Q96_35_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_36 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 36])

theorem Arc8Q96_36_cover : covers (badSides Arc8P) (Arc8Q96_36.map Prod.fst) 8 6 [96, 36] = true := by
  decide +kernel

theorem Arc8Q96_36_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_36 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_36 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 36]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_36_ok x hbox 6 [96, 36] Arc8Q96_36_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_37 : List (List Nat × List Tok) := (Arc8E224).filter (fun e => e.1.take 2 == [96, 37])

theorem Arc8Q96_37_cover : covers (badSides Arc8P) (Arc8Q96_37.map Prod.fst) 8 6 [96, 37] = true := by
  decide +kernel

theorem Arc8Q96_37_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_37 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E224_ok, Bool.and_self])

theorem Arc8Part96_37 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 37]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_37_ok x hbox 6 [96, 37] Arc8Q96_37_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_38 : List (List Nat × List Tok) := (Arc8E225).filter (fun e => e.1.take 2 == [96, 38])

theorem Arc8Q96_38_cover : covers (badSides Arc8P) (Arc8Q96_38.map Prod.fst) 8 6 [96, 38] = true := by
  decide +kernel

theorem Arc8Q96_38_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_38 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E225_ok, Bool.and_self])

theorem Arc8Part96_38 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 38]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_38_ok x hbox 6 [96, 38] Arc8Q96_38_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_39 : List (List Nat × List Tok) := (Arc8E225).filter (fun e => e.1.take 2 == [96, 39])

theorem Arc8Q96_39_cover : covers (badSides Arc8P) (Arc8Q96_39.map Prod.fst) 8 6 [96, 39] = true := by
  decide +kernel

theorem Arc8Q96_39_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_39 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E225_ok, Bool.and_self])

theorem Arc8Part96_39 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 39]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_39_ok x hbox 6 [96, 39] Arc8Q96_39_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
