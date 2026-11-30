import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk249

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_8 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 8])

theorem Arc8Q99_8_cover : covers (badSides Arc8P) (Arc8Q99_8.map Prod.fst) 8 6 [99, 8] = true := by
  decide +kernel

theorem Arc8Q99_8_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_8 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_8 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 8]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_8_ok x hbox 6 [99, 8] Arc8Q99_8_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_9 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 9])

theorem Arc8Q99_9_cover : covers (badSides Arc8P) (Arc8Q99_9.map Prod.fst) 8 6 [99, 9] = true := by
  decide +kernel

theorem Arc8Q99_9_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_9 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_9 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 9]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_9_ok x hbox 6 [99, 9] Arc8Q99_9_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_10 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 10])

theorem Arc8Q99_10_cover : covers (badSides Arc8P) (Arc8Q99_10.map Prod.fst) 8 6 [99, 10] = true := by
  decide +kernel

theorem Arc8Q99_10_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_10 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_10 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 10]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_10_ok x hbox 6 [99, 10] Arc8Q99_10_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_11 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 11])

theorem Arc8Q99_11_cover : covers (badSides Arc8P) (Arc8Q99_11.map Prod.fst) 8 6 [99, 11] = true := by
  decide +kernel

theorem Arc8Q99_11_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_11 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_11 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 11]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_11_ok x hbox 6 [99, 11] Arc8Q99_11_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_12 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 12])

theorem Arc8Q99_12_cover : covers (badSides Arc8P) (Arc8Q99_12.map Prod.fst) 8 6 [99, 12] = true := by
  decide +kernel

theorem Arc8Q99_12_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_12 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_12 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 12]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_12_ok x hbox 6 [99, 12] Arc8Q99_12_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_13 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 13])

theorem Arc8Q99_13_cover : covers (badSides Arc8P) (Arc8Q99_13.map Prod.fst) 8 6 [99, 13] = true := by
  decide +kernel

theorem Arc8Q99_13_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_13 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_13 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 13]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_13_ok x hbox 6 [99, 13] Arc8Q99_13_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_14 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 14])

theorem Arc8Q99_14_cover : covers (badSides Arc8P) (Arc8Q99_14.map Prod.fst) 8 6 [99, 14] = true := by
  decide +kernel

theorem Arc8Q99_14_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_14 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_14 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 14]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_14_ok x hbox 6 [99, 14] Arc8Q99_14_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_15 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 15])

theorem Arc8Q99_15_cover : covers (badSides Arc8P) (Arc8Q99_15.map Prod.fst) 8 6 [99, 15] = true := by
  decide +kernel

theorem Arc8Q99_15_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_15 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_15 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 15]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_15_ok x hbox 6 [99, 15] Arc8Q99_15_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
