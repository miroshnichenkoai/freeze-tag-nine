import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk272

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_8 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 8])

theorem Arc8Q107_8_cover : covers (badSides Arc8P) (Arc8Q107_8.map Prod.fst) 8 6 [107, 8] = true := by
  decide +kernel

theorem Arc8Q107_8_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_8 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_8 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 8]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_8_ok x hbox 6 [107, 8] Arc8Q107_8_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_9 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 9])

theorem Arc8Q107_9_cover : covers (badSides Arc8P) (Arc8Q107_9.map Prod.fst) 8 6 [107, 9] = true := by
  decide +kernel

theorem Arc8Q107_9_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_9 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_9 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 9]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_9_ok x hbox 6 [107, 9] Arc8Q107_9_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_10 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 10])

theorem Arc8Q107_10_cover : covers (badSides Arc8P) (Arc8Q107_10.map Prod.fst) 8 6 [107, 10] = true := by
  decide +kernel

theorem Arc8Q107_10_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_10 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_10 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 10]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_10_ok x hbox 6 [107, 10] Arc8Q107_10_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_11 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 11])

theorem Arc8Q107_11_cover : covers (badSides Arc8P) (Arc8Q107_11.map Prod.fst) 8 6 [107, 11] = true := by
  decide +kernel

theorem Arc8Q107_11_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_11 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_11 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 11]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_11_ok x hbox 6 [107, 11] Arc8Q107_11_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_12 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 12])

theorem Arc8Q107_12_cover : covers (badSides Arc8P) (Arc8Q107_12.map Prod.fst) 8 6 [107, 12] = true := by
  decide +kernel

theorem Arc8Q107_12_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_12 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_12 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 12]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_12_ok x hbox 6 [107, 12] Arc8Q107_12_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_13 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 13])

theorem Arc8Q107_13_cover : covers (badSides Arc8P) (Arc8Q107_13.map Prod.fst) 8 6 [107, 13] = true := by
  decide +kernel

theorem Arc8Q107_13_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_13 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_13 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 13]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_13_ok x hbox 6 [107, 13] Arc8Q107_13_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_14 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 14])

theorem Arc8Q107_14_cover : covers (badSides Arc8P) (Arc8Q107_14.map Prod.fst) 8 6 [107, 14] = true := by
  decide +kernel

theorem Arc8Q107_14_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_14 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_14 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 14]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_14_ok x hbox 6 [107, 14] Arc8Q107_14_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_15 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 15])

theorem Arc8Q107_15_cover : covers (badSides Arc8P) (Arc8Q107_15.map Prod.fst) 8 6 [107, 15] = true := by
  decide +kernel

theorem Arc8Q107_15_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_15 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_15 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 15]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_15_ok x hbox 6 [107, 15] Arc8Q107_15_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
