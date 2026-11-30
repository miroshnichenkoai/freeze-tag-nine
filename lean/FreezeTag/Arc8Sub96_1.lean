import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk217

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_8 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 8])

theorem Arc8Q96_8_cover : covers (badSides Arc8P) (Arc8Q96_8.map Prod.fst) 8 6 [96, 8] = true := by
  decide +kernel

theorem Arc8Q96_8_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_8 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_8 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 8]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_8_ok x hbox 6 [96, 8] Arc8Q96_8_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_9 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 9])

theorem Arc8Q96_9_cover : covers (badSides Arc8P) (Arc8Q96_9.map Prod.fst) 8 6 [96, 9] = true := by
  decide +kernel

theorem Arc8Q96_9_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_9 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_9 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 9]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_9_ok x hbox 6 [96, 9] Arc8Q96_9_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_10 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 10])

theorem Arc8Q96_10_cover : covers (badSides Arc8P) (Arc8Q96_10.map Prod.fst) 8 6 [96, 10] = true := by
  decide +kernel

theorem Arc8Q96_10_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_10 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_10 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 10]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_10_ok x hbox 6 [96, 10] Arc8Q96_10_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_11 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 11])

theorem Arc8Q96_11_cover : covers (badSides Arc8P) (Arc8Q96_11.map Prod.fst) 8 6 [96, 11] = true := by
  decide +kernel

theorem Arc8Q96_11_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_11 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_11 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 11]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_11_ok x hbox 6 [96, 11] Arc8Q96_11_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_12 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 12])

theorem Arc8Q96_12_cover : covers (badSides Arc8P) (Arc8Q96_12.map Prod.fst) 8 6 [96, 12] = true := by
  decide +kernel

theorem Arc8Q96_12_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_12 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_12 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 12]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_12_ok x hbox 6 [96, 12] Arc8Q96_12_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_13 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 13])

theorem Arc8Q96_13_cover : covers (badSides Arc8P) (Arc8Q96_13.map Prod.fst) 8 6 [96, 13] = true := by
  decide +kernel

theorem Arc8Q96_13_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_13 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_13 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 13]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_13_ok x hbox 6 [96, 13] Arc8Q96_13_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_14 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 14])

theorem Arc8Q96_14_cover : covers (badSides Arc8P) (Arc8Q96_14.map Prod.fst) 8 6 [96, 14] = true := by
  decide +kernel

theorem Arc8Q96_14_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_14 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_14 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 14]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_14_ok x hbox 6 [96, 14] Arc8Q96_14_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_15 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 15])

theorem Arc8Q96_15_cover : covers (badSides Arc8P) (Arc8Q96_15.map Prod.fst) 8 6 [96, 15] = true := by
  decide +kernel

theorem Arc8Q96_15_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_15 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_15 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 15]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_15_ok x hbox 6 [96, 15] Arc8Q96_15_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
