import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk276
import FreezeTag.Arc8Chunk277
import FreezeTag.Arc8Chunk278
import FreezeTag.Arc8Chunk279

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_24 : List (List Nat × List Tok) := (Arc8E276).filter (fun e => e.1.take 2 == [107, 24])

theorem Arc8Q107_24_cover : covers (badSides Arc8P) (Arc8Q107_24.map Prod.fst) 8 6 [107, 24] = true := by
  decide +kernel

theorem Arc8Q107_24_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_24 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E276_ok, Bool.and_self])

theorem Arc8Part107_24 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 24]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_24_ok x hbox 6 [107, 24] Arc8Q107_24_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_25 : List (List Nat × List Tok) := (Arc8E277).filter (fun e => e.1.take 2 == [107, 25])

theorem Arc8Q107_25_cover : covers (badSides Arc8P) (Arc8Q107_25.map Prod.fst) 8 6 [107, 25] = true := by
  decide +kernel

theorem Arc8Q107_25_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_25 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E277_ok, Bool.and_self])

theorem Arc8Part107_25 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 25]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_25_ok x hbox 6 [107, 25] Arc8Q107_25_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_26 : List (List Nat × List Tok) := (Arc8E277 ++ Arc8E278).filter (fun e => e.1.take 2 == [107, 26])

theorem Arc8Q107_26_cover : covers (badSides Arc8P) (Arc8Q107_26.map Prod.fst) 8 6 [107, 26] = true := by
  decide +kernel

theorem Arc8Q107_26_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_26 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E277_ok, Arc8E278_ok, Bool.and_self])

theorem Arc8Part107_26 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 26]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_26_ok x hbox 6 [107, 26] Arc8Q107_26_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_27 : List (List Nat × List Tok) := (Arc8E278).filter (fun e => e.1.take 2 == [107, 27])

theorem Arc8Q107_27_cover : covers (badSides Arc8P) (Arc8Q107_27.map Prod.fst) 8 6 [107, 27] = true := by
  decide +kernel

theorem Arc8Q107_27_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_27 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E278_ok, Bool.and_self])

theorem Arc8Part107_27 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 27]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_27_ok x hbox 6 [107, 27] Arc8Q107_27_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_28 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 28])

theorem Arc8Q107_28_cover : covers (badSides Arc8P) (Arc8Q107_28.map Prod.fst) 8 6 [107, 28] = true := by
  decide +kernel

theorem Arc8Q107_28_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_28 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_28 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 28]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_28_ok x hbox 6 [107, 28] Arc8Q107_28_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_29 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 29])

theorem Arc8Q107_29_cover : covers (badSides Arc8P) (Arc8Q107_29.map Prod.fst) 8 6 [107, 29] = true := by
  decide +kernel

theorem Arc8Q107_29_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_29 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_29 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 29]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_29_ok x hbox 6 [107, 29] Arc8Q107_29_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_30 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 30])

theorem Arc8Q107_30_cover : covers (badSides Arc8P) (Arc8Q107_30.map Prod.fst) 8 6 [107, 30] = true := by
  decide +kernel

theorem Arc8Q107_30_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_30 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_30 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 30]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_30_ok x hbox 6 [107, 30] Arc8Q107_30_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_31 : List (List Nat × List Tok) := (Arc8E279).filter (fun e => e.1.take 2 == [107, 31])

theorem Arc8Q107_31_cover : covers (badSides Arc8P) (Arc8Q107_31.map Prod.fst) 8 6 [107, 31] = true := by
  decide +kernel

theorem Arc8Q107_31_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_31 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E279_ok, Bool.and_self])

theorem Arc8Part107_31 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 31]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_31_ok x hbox 6 [107, 31] Arc8Q107_31_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
