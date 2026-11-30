import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk168

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_24 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 24])

theorem Arc8Q95_24_cover : covers (badSides Arc8P) (Arc8Q95_24.map Prod.fst) 8 6 [95, 24] = true := by
  decide +kernel

theorem Arc8Q95_24_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_24 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_24 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 24]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_24_ok x hbox 6 [95, 24] Arc8Q95_24_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_25 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 25])

theorem Arc8Q95_25_cover : covers (badSides Arc8P) (Arc8Q95_25.map Prod.fst) 8 6 [95, 25] = true := by
  decide +kernel

theorem Arc8Q95_25_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_25 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_25 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 25]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_25_ok x hbox 6 [95, 25] Arc8Q95_25_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_26 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 26])

theorem Arc8Q95_26_cover : covers (badSides Arc8P) (Arc8Q95_26.map Prod.fst) 8 6 [95, 26] = true := by
  decide +kernel

theorem Arc8Q95_26_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_26 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_26 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 26]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_26_ok x hbox 6 [95, 26] Arc8Q95_26_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_27 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 27])

theorem Arc8Q95_27_cover : covers (badSides Arc8P) (Arc8Q95_27.map Prod.fst) 8 6 [95, 27] = true := by
  decide +kernel

theorem Arc8Q95_27_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_27 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_27 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 27]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_27_ok x hbox 6 [95, 27] Arc8Q95_27_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_28 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 28])

theorem Arc8Q95_28_cover : covers (badSides Arc8P) (Arc8Q95_28.map Prod.fst) 8 6 [95, 28] = true := by
  decide +kernel

theorem Arc8Q95_28_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_28 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_28 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 28]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_28_ok x hbox 6 [95, 28] Arc8Q95_28_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_29 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 29])

theorem Arc8Q95_29_cover : covers (badSides Arc8P) (Arc8Q95_29.map Prod.fst) 8 6 [95, 29] = true := by
  decide +kernel

theorem Arc8Q95_29_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_29 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_29 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 29]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_29_ok x hbox 6 [95, 29] Arc8Q95_29_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_30 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 30])

theorem Arc8Q95_30_cover : covers (badSides Arc8P) (Arc8Q95_30.map Prod.fst) 8 6 [95, 30] = true := by
  decide +kernel

theorem Arc8Q95_30_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_30 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_30 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 30]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_30_ok x hbox 6 [95, 30] Arc8Q95_30_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_31 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 31])

theorem Arc8Q95_31_cover : covers (badSides Arc8P) (Arc8Q95_31.map Prod.fst) 8 6 [95, 31] = true := by
  decide +kernel

theorem Arc8Q95_31_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_31 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_31 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 31]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_31_ok x hbox 6 [95, 31] Arc8Q95_31_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
