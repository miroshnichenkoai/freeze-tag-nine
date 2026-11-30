import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk249

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_0 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 0])

theorem Arc8Q99_0_cover : covers (badSides Arc8P) (Arc8Q99_0.map Prod.fst) 8 6 [99, 0] = true := by
  decide +kernel

theorem Arc8Q99_0_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_0 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_0 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 0]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_0_ok x hbox 6 [99, 0] Arc8Q99_0_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_1 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 1])

theorem Arc8Q99_1_cover : covers (badSides Arc8P) (Arc8Q99_1.map Prod.fst) 8 6 [99, 1] = true := by
  decide +kernel

theorem Arc8Q99_1_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_1 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_1 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 1]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_1_ok x hbox 6 [99, 1] Arc8Q99_1_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_2 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 2])

theorem Arc8Q99_2_cover : covers (badSides Arc8P) (Arc8Q99_2.map Prod.fst) 8 6 [99, 2] = true := by
  decide +kernel

theorem Arc8Q99_2_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_2 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_2 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 2]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_2_ok x hbox 6 [99, 2] Arc8Q99_2_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_3 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 3])

theorem Arc8Q99_3_cover : covers (badSides Arc8P) (Arc8Q99_3.map Prod.fst) 8 6 [99, 3] = true := by
  decide +kernel

theorem Arc8Q99_3_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_3 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_3 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 3]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_3_ok x hbox 6 [99, 3] Arc8Q99_3_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_4 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 4])

theorem Arc8Q99_4_cover : covers (badSides Arc8P) (Arc8Q99_4.map Prod.fst) 8 6 [99, 4] = true := by
  decide +kernel

theorem Arc8Q99_4_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_4 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_4 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 4]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_4_ok x hbox 6 [99, 4] Arc8Q99_4_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_5 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 5])

theorem Arc8Q99_5_cover : covers (badSides Arc8P) (Arc8Q99_5.map Prod.fst) 8 6 [99, 5] = true := by
  decide +kernel

theorem Arc8Q99_5_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_5 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_5 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 5]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_5_ok x hbox 6 [99, 5] Arc8Q99_5_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_6 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 6])

theorem Arc8Q99_6_cover : covers (badSides Arc8P) (Arc8Q99_6.map Prod.fst) 8 6 [99, 6] = true := by
  decide +kernel

theorem Arc8Q99_6_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_6 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_6 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 6]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_6_ok x hbox 6 [99, 6] Arc8Q99_6_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_7 : List (List Nat × List Tok) := (Arc8E249).filter (fun e => e.1.take 2 == [99, 7])

theorem Arc8Q99_7_cover : covers (badSides Arc8P) (Arc8Q99_7.map Prod.fst) 8 6 [99, 7] = true := by
  decide +kernel

theorem Arc8Q99_7_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_7 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E249_ok, Bool.and_self])

theorem Arc8Part99_7 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 7]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_7_ok x hbox 6 [99, 7] Arc8Q99_7_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
