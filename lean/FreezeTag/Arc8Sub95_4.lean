import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk168
import FreezeTag.Arc8Chunk169
import FreezeTag.Arc8Chunk170

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_32 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 32])

theorem Arc8Q95_32_cover : covers (badSides Arc8P) (Arc8Q95_32.map Prod.fst) 8 6 [95, 32] = true := by
  decide +kernel

theorem Arc8Q95_32_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_32 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_32 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 32]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_32_ok x hbox 6 [95, 32] Arc8Q95_32_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_33 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 33])

theorem Arc8Q95_33_cover : covers (badSides Arc8P) (Arc8Q95_33.map Prod.fst) 8 6 [95, 33] = true := by
  decide +kernel

theorem Arc8Q95_33_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_33 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_33 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 33]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_33_ok x hbox 6 [95, 33] Arc8Q95_33_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_34 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 34])

theorem Arc8Q95_34_cover : covers (badSides Arc8P) (Arc8Q95_34.map Prod.fst) 8 6 [95, 34] = true := by
  decide +kernel

theorem Arc8Q95_34_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_34 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_34 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 34]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_34_ok x hbox 6 [95, 34] Arc8Q95_34_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_35 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 35])

theorem Arc8Q95_35_cover : covers (badSides Arc8P) (Arc8Q95_35.map Prod.fst) 8 6 [95, 35] = true := by
  decide +kernel

theorem Arc8Q95_35_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_35 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_35 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 35]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_35_ok x hbox 6 [95, 35] Arc8Q95_35_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_36 : List (List Nat × List Tok) := (Arc8E169).filter (fun e => e.1.take 2 == [95, 36])

theorem Arc8Q95_36_cover : covers (badSides Arc8P) (Arc8Q95_36.map Prod.fst) 8 6 [95, 36] = true := by
  decide +kernel

theorem Arc8Q95_36_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_36 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E169_ok, Bool.and_self])

theorem Arc8Part95_36 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 36]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_36_ok x hbox 6 [95, 36] Arc8Q95_36_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_37 : List (List Nat × List Tok) := (Arc8E169 ++ Arc8E170).filter (fun e => e.1.take 2 == [95, 37])

theorem Arc8Q95_37_cover : covers (badSides Arc8P) (Arc8Q95_37.map Prod.fst) 8 6 [95, 37] = true := by
  decide +kernel

theorem Arc8Q95_37_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_37 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E169_ok, Arc8E170_ok, Bool.and_self])

theorem Arc8Part95_37 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 37]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_37_ok x hbox 6 [95, 37] Arc8Q95_37_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_38 : List (List Nat × List Tok) := (Arc8E170).filter (fun e => e.1.take 2 == [95, 38])

theorem Arc8Q95_38_cover : covers (badSides Arc8P) (Arc8Q95_38.map Prod.fst) 8 6 [95, 38] = true := by
  decide +kernel

theorem Arc8Q95_38_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_38 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E170_ok, Bool.and_self])

theorem Arc8Part95_38 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 38]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_38_ok x hbox 6 [95, 38] Arc8Q95_38_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_39 : List (List Nat × List Tok) := (Arc8E170).filter (fun e => e.1.take 2 == [95, 39])

theorem Arc8Q95_39_cover : covers (badSides Arc8P) (Arc8Q95_39.map Prod.fst) 8 6 [95, 39] = true := by
  decide +kernel

theorem Arc8Q95_39_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_39 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E170_ok, Bool.and_self])

theorem Arc8Part95_39 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 39]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_39_ok x hbox 6 [95, 39] Arc8Q95_39_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
