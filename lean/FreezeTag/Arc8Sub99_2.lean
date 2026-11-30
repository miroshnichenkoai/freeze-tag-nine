import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk249

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_16 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 16])

theorem Arc8Q99_16_cover : covers (badSides Arc8P) (Arc8Q99_16.map Prod.fst) 8 6 [99, 16] = true := by
  decide +kernel

theorem Arc8Q99_16_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_16 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_16 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 16]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_16_ok x hbox 6 [99, 16] Arc8Q99_16_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_17 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 17])

theorem Arc8Q99_17_cover : covers (badSides Arc8P) (Arc8Q99_17.map Prod.fst) 8 6 [99, 17] = true := by
  decide +kernel

theorem Arc8Q99_17_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_17 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_17 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 17]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_17_ok x hbox 6 [99, 17] Arc8Q99_17_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_18 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 18])

theorem Arc8Q99_18_cover : covers (badSides Arc8P) (Arc8Q99_18.map Prod.fst) 8 6 [99, 18] = true := by
  decide +kernel

theorem Arc8Q99_18_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_18 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_18 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 18]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_18_ok x hbox 6 [99, 18] Arc8Q99_18_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_19 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 19])

theorem Arc8Q99_19_cover : covers (badSides Arc8P) (Arc8Q99_19.map Prod.fst) 8 6 [99, 19] = true := by
  decide +kernel

theorem Arc8Q99_19_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_19 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_19 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 19]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_19_ok x hbox 6 [99, 19] Arc8Q99_19_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_20 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 20])

theorem Arc8Q99_20_cover : covers (badSides Arc8P) (Arc8Q99_20.map Prod.fst) 8 6 [99, 20] = true := by
  decide +kernel

theorem Arc8Q99_20_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_20 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_20 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 20]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_20_ok x hbox 6 [99, 20] Arc8Q99_20_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_21 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 21])

theorem Arc8Q99_21_cover : covers (badSides Arc8P) (Arc8Q99_21.map Prod.fst) 8 6 [99, 21] = true := by
  decide +kernel

theorem Arc8Q99_21_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_21 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_21 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 21]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_21_ok x hbox 6 [99, 21] Arc8Q99_21_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_22 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 22])

theorem Arc8Q99_22_cover : covers (badSides Arc8P) (Arc8Q99_22.map Prod.fst) 8 6 [99, 22] = true := by
  decide +kernel

theorem Arc8Q99_22_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_22 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_22 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 22]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_22_ok x hbox 6 [99, 22] Arc8Q99_22_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_23 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 23])

theorem Arc8Q99_23_cover : covers (badSides Arc8P) (Arc8Q99_23.map Prod.fst) 8 6 [99, 23] = true := by
  decide +kernel

theorem Arc8Q99_23_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_23 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_23 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 23]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_23_ok x hbox 6 [99, 23] Arc8Q99_23_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
