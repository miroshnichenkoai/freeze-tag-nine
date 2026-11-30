import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk249

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_24 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 24])

theorem Arc8Q99_24_cover : covers (badSides Arc8P) (Arc8Q99_24.map Prod.fst) 8 6 [99, 24] = true := by
  decide +kernel

theorem Arc8Q99_24_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_24 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_24 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 24]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_24_ok x hbox 6 [99, 24] Arc8Q99_24_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_25 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 25])

theorem Arc8Q99_25_cover : covers (badSides Arc8P) (Arc8Q99_25.map Prod.fst) 8 6 [99, 25] = true := by
  decide +kernel

theorem Arc8Q99_25_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_25 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_25 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 25]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_25_ok x hbox 6 [99, 25] Arc8Q99_25_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_26 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 26])

theorem Arc8Q99_26_cover : covers (badSides Arc8P) (Arc8Q99_26.map Prod.fst) 8 6 [99, 26] = true := by
  decide +kernel

theorem Arc8Q99_26_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_26 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_26 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 26]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_26_ok x hbox 6 [99, 26] Arc8Q99_26_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_27 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 27])

theorem Arc8Q99_27_cover : covers (badSides Arc8P) (Arc8Q99_27.map Prod.fst) 8 6 [99, 27] = true := by
  decide +kernel

theorem Arc8Q99_27_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_27 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_27 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 27]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_27_ok x hbox 6 [99, 27] Arc8Q99_27_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_28 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 28])

theorem Arc8Q99_28_cover : covers (badSides Arc8P) (Arc8Q99_28.map Prod.fst) 8 6 [99, 28] = true := by
  decide +kernel

theorem Arc8Q99_28_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_28 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_28 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 28]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_28_ok x hbox 6 [99, 28] Arc8Q99_28_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_29 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 29])

theorem Arc8Q99_29_cover : covers (badSides Arc8P) (Arc8Q99_29.map Prod.fst) 8 6 [99, 29] = true := by
  decide +kernel

theorem Arc8Q99_29_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_29 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_29 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 29]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_29_ok x hbox 6 [99, 29] Arc8Q99_29_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_30 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 30])

theorem Arc8Q99_30_cover : covers (badSides Arc8P) (Arc8Q99_30.map Prod.fst) 8 6 [99, 30] = true := by
  decide +kernel

theorem Arc8Q99_30_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_30 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_30 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 30]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_30_ok x hbox 6 [99, 30] Arc8Q99_30_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_31 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 31])

theorem Arc8Q99_31_cover : covers (badSides Arc8P) (Arc8Q99_31.map Prod.fst) 8 6 [99, 31] = true := by
  decide +kernel

theorem Arc8Q99_31_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_31 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_31 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 31]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_31_ok x hbox 6 [99, 31] Arc8Q99_31_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
