import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk126

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_24 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 24])

theorem Arc8Q94_24_cover : covers (badSides Arc8P) (Arc8Q94_24.map Prod.fst) 8 6 [94, 24] = true := by
  decide +kernel

theorem Arc8Q94_24_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_24 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_24 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 24]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_24_ok x hbox 6 [94, 24] Arc8Q94_24_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_25 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 25])

theorem Arc8Q94_25_cover : covers (badSides Arc8P) (Arc8Q94_25.map Prod.fst) 8 6 [94, 25] = true := by
  decide +kernel

theorem Arc8Q94_25_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_25 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_25 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 25]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_25_ok x hbox 6 [94, 25] Arc8Q94_25_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_26 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 26])

theorem Arc8Q94_26_cover : covers (badSides Arc8P) (Arc8Q94_26.map Prod.fst) 8 6 [94, 26] = true := by
  decide +kernel

theorem Arc8Q94_26_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_26 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_26 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 26]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_26_ok x hbox 6 [94, 26] Arc8Q94_26_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_27 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 27])

theorem Arc8Q94_27_cover : covers (badSides Arc8P) (Arc8Q94_27.map Prod.fst) 8 6 [94, 27] = true := by
  decide +kernel

theorem Arc8Q94_27_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_27 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_27 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 27]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_27_ok x hbox 6 [94, 27] Arc8Q94_27_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_28 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 28])

theorem Arc8Q94_28_cover : covers (badSides Arc8P) (Arc8Q94_28.map Prod.fst) 8 6 [94, 28] = true := by
  decide +kernel

theorem Arc8Q94_28_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_28 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_28 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 28]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_28_ok x hbox 6 [94, 28] Arc8Q94_28_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_29 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 29])

theorem Arc8Q94_29_cover : covers (badSides Arc8P) (Arc8Q94_29.map Prod.fst) 8 6 [94, 29] = true := by
  decide +kernel

theorem Arc8Q94_29_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_29 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_29 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 29]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_29_ok x hbox 6 [94, 29] Arc8Q94_29_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_30 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 30])

theorem Arc8Q94_30_cover : covers (badSides Arc8P) (Arc8Q94_30.map Prod.fst) 8 6 [94, 30] = true := by
  decide +kernel

theorem Arc8Q94_30_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_30 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_30 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 30]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_30_ok x hbox 6 [94, 30] Arc8Q94_30_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_31 : List (List Nat × List Tok) := (Arc8E126).filter (fun e => e.1.take 2 == [94, 31])

theorem Arc8Q94_31_cover : covers (badSides Arc8P) (Arc8Q94_31.map Prod.fst) 8 6 [94, 31] = true := by
  decide +kernel

theorem Arc8Q94_31_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_31 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E126_ok, Bool.and_self])

theorem Arc8Part94_31 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 31]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_31_ok x hbox 6 [94, 31] Arc8Q94_31_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
