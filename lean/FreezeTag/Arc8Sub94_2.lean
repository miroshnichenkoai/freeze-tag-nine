import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk119
import FreezeTag.Arc8Chunk120
import FreezeTag.Arc8Chunk121
import FreezeTag.Arc8Chunk122
import FreezeTag.Arc8Chunk123
import FreezeTag.Arc8Chunk124
import FreezeTag.Arc8Chunk125

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_16 : List (List Nat × List Tok) := (Arc8E119).filter (fun e => e.1.take 2 == [94, 16])

theorem Arc8Q94_16_cover : covers (badSides Arc8P) (Arc8Q94_16.map Prod.fst) 8 6 [94, 16] = true := by
  decide +kernel

theorem Arc8Q94_16_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_16 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E119_ok, Bool.and_self])

theorem Arc8Part94_16 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 16]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_16_ok x hbox 6 [94, 16] Arc8Q94_16_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_17 : List (List Nat × List Tok) := (Arc8E119).filter (fun e => e.1.take 2 == [94, 17])

theorem Arc8Q94_17_cover : covers (badSides Arc8P) (Arc8Q94_17.map Prod.fst) 8 6 [94, 17] = true := by
  decide +kernel

theorem Arc8Q94_17_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_17 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E119_ok, Bool.and_self])

theorem Arc8Part94_17 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 17]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_17_ok x hbox 6 [94, 17] Arc8Q94_17_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_18 : List (List Nat × List Tok) := (Arc8E119 ++ Arc8E120).filter (fun e => e.1.take 2 == [94, 18])

theorem Arc8Q94_18_cover : covers (badSides Arc8P) (Arc8Q94_18.map Prod.fst) 8 6 [94, 18] = true := by
  decide +kernel

theorem Arc8Q94_18_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_18 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E119_ok, Arc8E120_ok, Bool.and_self])

theorem Arc8Part94_18 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 18]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_18_ok x hbox 6 [94, 18] Arc8Q94_18_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_19 : List (List Nat × List Tok) := (Arc8E120 ++ Arc8E121 ++ Arc8E122).filter (fun e => e.1.take 2 == [94, 19])

theorem Arc8Q94_19_cover : covers (badSides Arc8P) (Arc8Q94_19.map Prod.fst) 8 6 [94, 19] = true := by
  decide +kernel

theorem Arc8Q94_19_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_19 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E120_ok, Arc8E121_ok, Arc8E122_ok, Bool.and_self])

theorem Arc8Part94_19 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 19]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_19_ok x hbox 6 [94, 19] Arc8Q94_19_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_20 : List (List Nat × List Tok) := (Arc8E122 ++ Arc8E123).filter (fun e => e.1.take 2 == [94, 20])

theorem Arc8Q94_20_cover : covers (badSides Arc8P) (Arc8Q94_20.map Prod.fst) 8 6 [94, 20] = true := by
  decide +kernel

theorem Arc8Q94_20_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_20 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E122_ok, Arc8E123_ok, Bool.and_self])

theorem Arc8Part94_20 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 20]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_20_ok x hbox 6 [94, 20] Arc8Q94_20_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_21 : List (List Nat × List Tok) := (Arc8E123).filter (fun e => e.1.take 2 == [94, 21])

theorem Arc8Q94_21_cover : covers (badSides Arc8P) (Arc8Q94_21.map Prod.fst) 8 6 [94, 21] = true := by
  decide +kernel

theorem Arc8Q94_21_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_21 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E123_ok, Bool.and_self])

theorem Arc8Part94_21 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 21]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_21_ok x hbox 6 [94, 21] Arc8Q94_21_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_22 : List (List Nat × List Tok) := (Arc8E123 ++ Arc8E124 ++ Arc8E125).filter (fun e => e.1.take 2 == [94, 22])

theorem Arc8Q94_22_cover : covers (badSides Arc8P) (Arc8Q94_22.map Prod.fst) 8 6 [94, 22] = true := by
  decide +kernel

theorem Arc8Q94_22_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_22 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E123_ok, Arc8E124_ok, Arc8E125_ok, Bool.and_self])

theorem Arc8Part94_22 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 22]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_22_ok x hbox 6 [94, 22] Arc8Q94_22_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_23 : List (List Nat × List Tok) := (Arc8E125).filter (fun e => e.1.take 2 == [94, 23])

theorem Arc8Q94_23_cover : covers (badSides Arc8P) (Arc8Q94_23.map Prod.fst) 8 6 [94, 23] = true := by
  decide +kernel

theorem Arc8Q94_23_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_23 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E125_ok, Bool.and_self])

theorem Arc8Part94_23 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 23]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_23_ok x hbox 6 [94, 23] Arc8Q94_23_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
