import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk126
import FreezeTag.Arc8Chunk127

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_32 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 32])

theorem Arc8Q94_32_cover : covers (badSides Arc8P) (Arc8Q94_32.map Prod.fst) 8 6 [94, 32] = true := by
  decide +kernel

theorem Arc8Q94_32_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_32 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_32 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 32]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_32_ok x hbox 6 [94, 32] Arc8Q94_32_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_33 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 33])

theorem Arc8Q94_33_cover : covers (badSides Arc8P) (Arc8Q94_33.map Prod.fst) 8 6 [94, 33] = true := by
  decide +kernel

theorem Arc8Q94_33_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_33 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_33 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 33]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_33_ok x hbox 6 [94, 33] Arc8Q94_33_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_34 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 34])

theorem Arc8Q94_34_cover : covers (badSides Arc8P) (Arc8Q94_34.map Prod.fst) 8 6 [94, 34] = true := by
  decide +kernel

theorem Arc8Q94_34_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_34 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_34 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 34]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_34_ok x hbox 6 [94, 34] Arc8Q94_34_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_35 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 35])

theorem Arc8Q94_35_cover : covers (badSides Arc8P) (Arc8Q94_35.map Prod.fst) 8 6 [94, 35] = true := by
  decide +kernel

theorem Arc8Q94_35_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_35 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_35 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 35]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_35_ok x hbox 6 [94, 35] Arc8Q94_35_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_36 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 36])

theorem Arc8Q94_36_cover : covers (badSides Arc8P) (Arc8Q94_36.map Prod.fst) 8 6 [94, 36] = true := by
  decide +kernel

theorem Arc8Q94_36_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_36 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_36 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 36]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_36_ok x hbox 6 [94, 36] Arc8Q94_36_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_37 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 37])

theorem Arc8Q94_37_cover : covers (badSides Arc8P) (Arc8Q94_37.map Prod.fst) 8 6 [94, 37] = true := by
  decide +kernel

theorem Arc8Q94_37_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_37 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_37 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 37]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_37_ok x hbox 6 [94, 37] Arc8Q94_37_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_38 : List (List Nat × List Tok) := (Arc8E127).filter (fun e => e.1.take 2 == [94, 38])

theorem Arc8Q94_38_cover : covers (badSides Arc8P) (Arc8Q94_38.map Prod.fst) 8 6 [94, 38] = true := by
  decide +kernel

theorem Arc8Q94_38_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_38 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E127_ok, Bool.and_self])

theorem Arc8Part94_38 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 38]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_38_ok x hbox 6 [94, 38] Arc8Q94_38_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_39 : List (List Nat × List Tok) := (Arc8E127).filter (fun e => e.1.take 2 == [94, 39])

theorem Arc8Q94_39_cover : covers (badSides Arc8P) (Arc8Q94_39.map Prod.fst) 8 6 [94, 39] = true := by
  decide +kernel

theorem Arc8Q94_39_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_39 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E127_ok, Bool.and_self])

theorem Arc8Part94_39 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 39]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_39_ok x hbox 6 [94, 39] Arc8Q94_39_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
