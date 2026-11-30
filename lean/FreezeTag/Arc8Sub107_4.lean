import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk279
import FreezeTag.Arc8Chunk280
import FreezeTag.Arc8Chunk281

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_32 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 32])

theorem Arc8Q107_32_cover : covers (badSides Arc8P) (Arc8Q107_32.map Prod.fst) 8 6 [107, 32] = true := by
  decide +kernel

theorem Arc8Q107_32_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_32 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_32 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 32]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_32_ok x hbox 6 [107, 32] Arc8Q107_32_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_33 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 33])

theorem Arc8Q107_33_cover : covers (badSides Arc8P) (Arc8Q107_33.map Prod.fst) 8 6 [107, 33] = true := by
  decide +kernel

theorem Arc8Q107_33_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_33 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_33 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 33]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_33_ok x hbox 6 [107, 33] Arc8Q107_33_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_34 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 34])

theorem Arc8Q107_34_cover : covers (badSides Arc8P) (Arc8Q107_34.map Prod.fst) 8 6 [107, 34] = true := by
  decide +kernel

theorem Arc8Q107_34_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_34 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_34 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 34]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_34_ok x hbox 6 [107, 34] Arc8Q107_34_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_35 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 35])

theorem Arc8Q107_35_cover : covers (badSides Arc8P) (Arc8Q107_35.map Prod.fst) 8 6 [107, 35] = true := by
  decide +kernel

theorem Arc8Q107_35_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_35 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_35 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 35]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_35_ok x hbox 6 [107, 35] Arc8Q107_35_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_36 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 36])

theorem Arc8Q107_36_cover : covers (badSides Arc8P) (Arc8Q107_36.map Prod.fst) 8 6 [107, 36] = true := by
  decide +kernel

theorem Arc8Q107_36_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_36 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_36 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 36]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_36_ok x hbox 6 [107, 36] Arc8Q107_36_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_37 : List (List Nat × List Tok) := (Arc8E280).filter (fun e => e.1.take 2 == [107, 37])

theorem Arc8Q107_37_cover : covers (badSides Arc8P) (Arc8Q107_37.map Prod.fst) 8 6 [107, 37] = true := by
  decide +kernel

theorem Arc8Q107_37_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_37 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E280_ok, Bool.and_self])

theorem Arc8Part107_37 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 37]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_37_ok x hbox 6 [107, 37] Arc8Q107_37_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_38 : List (List Nat × List Tok) := (Arc8E280).filter (fun e => e.1.take 2 == [107, 38])

theorem Arc8Q107_38_cover : covers (badSides Arc8P) (Arc8Q107_38.map Prod.fst) 8 6 [107, 38] = true := by
  decide +kernel

theorem Arc8Q107_38_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_38 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E280_ok, Bool.and_self])

theorem Arc8Part107_38 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 38]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_38_ok x hbox 6 [107, 38] Arc8Q107_38_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_39 : List (List Nat × List Tok) := (Arc8E281).filter (fun e => e.1.take 2 == [107, 39])

theorem Arc8Q107_39_cover : covers (badSides Arc8P) (Arc8Q107_39.map Prod.fst) 8 6 [107, 39] = true := by
  decide +kernel

theorem Arc8Q107_39_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_39 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E281_ok, Bool.and_self])

theorem Arc8Part107_39 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 39]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_39_ok x hbox 6 [107, 39] Arc8Q107_39_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
