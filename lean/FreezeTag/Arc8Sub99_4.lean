import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk249
import FreezeTag.Arc8Chunk250
import FreezeTag.Arc8Chunk251

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_32 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 32])

theorem Arc8Q99_32_cover : covers (badSides Arc8P) (Arc8Q99_32.map Prod.fst) 8 6 [99, 32] = true := by
  decide +kernel

theorem Arc8Q99_32_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_32 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_32 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 32]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_32_ok x hbox 6 [99, 32] Arc8Q99_32_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_33 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 33])

theorem Arc8Q99_33_cover : covers (badSides Arc8P) (Arc8Q99_33.map Prod.fst) 8 6 [99, 33] = true := by
  decide +kernel

theorem Arc8Q99_33_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_33 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_33 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 33]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_33_ok x hbox 6 [99, 33] Arc8Q99_33_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_34 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 34])

theorem Arc8Q99_34_cover : covers (badSides Arc8P) (Arc8Q99_34.map Prod.fst) 8 6 [99, 34] = true := by
  decide +kernel

theorem Arc8Q99_34_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_34 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_34 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 34]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_34_ok x hbox 6 [99, 34] Arc8Q99_34_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_35 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 35])

theorem Arc8Q99_35_cover : covers (badSides Arc8P) (Arc8Q99_35.map Prod.fst) 8 6 [99, 35] = true := by
  decide +kernel

theorem Arc8Q99_35_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_35 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_35 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 35]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_35_ok x hbox 6 [99, 35] Arc8Q99_35_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_36 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 36])

theorem Arc8Q99_36_cover : covers (badSides Arc8P) (Arc8Q99_36.map Prod.fst) 8 6 [99, 36] = true := by
  decide +kernel

theorem Arc8Q99_36_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_36 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_36 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 36]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_36_ok x hbox 6 [99, 36] Arc8Q99_36_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_37 : List (List Nat × List Tok) := (Arc8E250).filter (fun e => e.1.take 2 == [99, 37])

theorem Arc8Q99_37_cover : covers (badSides Arc8P) (Arc8Q99_37.map Prod.fst) 8 6 [99, 37] = true := by
  decide +kernel

theorem Arc8Q99_37_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_37 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E250_ok, Bool.and_self])

theorem Arc8Part99_37 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 37]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_37_ok x hbox 6 [99, 37] Arc8Q99_37_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_38 : List (List Nat × List Tok) := (Arc8E250).filter (fun e => e.1.take 2 == [99, 38])

theorem Arc8Q99_38_cover : covers (badSides Arc8P) (Arc8Q99_38.map Prod.fst) 8 6 [99, 38] = true := by
  decide +kernel

theorem Arc8Q99_38_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_38 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E250_ok, Bool.and_self])

theorem Arc8Part99_38 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 38]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_38_ok x hbox 6 [99, 38] Arc8Q99_38_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_39 : List (List Nat × List Tok) := (Arc8E251).filter (fun e => e.1.take 2 == [99, 39])

theorem Arc8Q99_39_cover : covers (badSides Arc8P) (Arc8Q99_39.map Prod.fst) 8 6 [99, 39] = true := by
  decide +kernel

theorem Arc8Q99_39_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_39 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E251_ok, Bool.and_self])

theorem Arc8Part99_39 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 39]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_39_ok x hbox 6 [99, 39] Arc8Q99_39_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
