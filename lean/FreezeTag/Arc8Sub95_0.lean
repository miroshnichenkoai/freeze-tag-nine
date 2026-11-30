import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk140
import FreezeTag.Arc8Chunk141
import FreezeTag.Arc8Chunk142
import FreezeTag.Arc8Chunk143

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_0 : List (List Nat × List Tok) := (Arc8E140 ++ Arc8E141).filter (fun e => e.1.take 2 == [95, 0])

theorem Arc8Q95_0_cover : covers (badSides Arc8P) (Arc8Q95_0.map Prod.fst) 8 6 [95, 0] = true := by
  decide +kernel

theorem Arc8Q95_0_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_0 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Arc8E141_ok, Bool.and_self])

theorem Arc8Part95_0 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 0]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_0_ok x hbox 6 [95, 0] Arc8Q95_0_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_1 : List (List Nat × List Tok) := (Arc8E141 ++ Arc8E142).filter (fun e => e.1.take 2 == [95, 1])

theorem Arc8Q95_1_cover : covers (badSides Arc8P) (Arc8Q95_1.map Prod.fst) 8 6 [95, 1] = true := by
  decide +kernel

theorem Arc8Q95_1_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_1 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E141_ok, Arc8E142_ok, Bool.and_self])

theorem Arc8Part95_1 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 1]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_1_ok x hbox 6 [95, 1] Arc8Q95_1_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_2 : List (List Nat × List Tok) := (Arc8E142 ++ Arc8E143).filter (fun e => e.1.take 2 == [95, 2])

theorem Arc8Q95_2_cover : covers (badSides Arc8P) (Arc8Q95_2.map Prod.fst) 8 6 [95, 2] = true := by
  decide +kernel

theorem Arc8Q95_2_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_2 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E142_ok, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_2 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 2]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_2_ok x hbox 6 [95, 2] Arc8Q95_2_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_3 : List (List Nat × List Tok) := (Arc8E143).filter (fun e => e.1.take 2 == [95, 3])

theorem Arc8Q95_3_cover : covers (badSides Arc8P) (Arc8Q95_3.map Prod.fst) 8 6 [95, 3] = true := by
  decide +kernel

theorem Arc8Q95_3_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_3 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_3 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 3]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_3_ok x hbox 6 [95, 3] Arc8Q95_3_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_4 : List (List Nat × List Tok) := (Arc8E143).filter (fun e => e.1.take 2 == [95, 4])

theorem Arc8Q95_4_cover : covers (badSides Arc8P) (Arc8Q95_4.map Prod.fst) 8 6 [95, 4] = true := by
  decide +kernel

theorem Arc8Q95_4_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_4 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_4 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 4]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_4_ok x hbox 6 [95, 4] Arc8Q95_4_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_5 : List (List Nat × List Tok) := (Arc8E143).filter (fun e => e.1.take 2 == [95, 5])

theorem Arc8Q95_5_cover : covers (badSides Arc8P) (Arc8Q95_5.map Prod.fst) 8 6 [95, 5] = true := by
  decide +kernel

theorem Arc8Q95_5_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_5 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_5 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 5]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_5_ok x hbox 6 [95, 5] Arc8Q95_5_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_6 : List (List Nat × List Tok) := (Arc8E143).filter (fun e => e.1.take 2 == [95, 6])

theorem Arc8Q95_6_cover : covers (badSides Arc8P) (Arc8Q95_6.map Prod.fst) 8 6 [95, 6] = true := by
  decide +kernel

theorem Arc8Q95_6_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_6 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_6 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 6]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_6_ok x hbox 6 [95, 6] Arc8Q95_6_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_7 : List (List Nat × List Tok) := (Arc8E143).filter (fun e => e.1.take 2 == [95, 7])

theorem Arc8Q95_7_cover : covers (badSides Arc8P) (Arc8Q95_7.map Prod.fst) 8 6 [95, 7] = true := by
  decide +kernel

theorem Arc8Q95_7_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_7 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_7 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 7]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_7_ok x hbox 6 [95, 7] Arc8Q95_7_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
