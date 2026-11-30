import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk272
import FreezeTag.Arc8Chunk273
import FreezeTag.Arc8Chunk274
import FreezeTag.Arc8Chunk275
import FreezeTag.Arc8Chunk276

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_16 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 16])

theorem Arc8Q107_16_cover : covers (badSides Arc8P) (Arc8Q107_16.map Prod.fst) 8 6 [107, 16] = true := by
  decide +kernel

theorem Arc8Q107_16_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_16 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_16 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 16]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_16_ok x hbox 6 [107, 16] Arc8Q107_16_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_17 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 17])

theorem Arc8Q107_17_cover : covers (badSides Arc8P) (Arc8Q107_17.map Prod.fst) 8 6 [107, 17] = true := by
  decide +kernel

theorem Arc8Q107_17_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_17 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_17 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 17]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_17_ok x hbox 6 [107, 17] Arc8Q107_17_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_18 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 18])

theorem Arc8Q107_18_cover : covers (badSides Arc8P) (Arc8Q107_18.map Prod.fst) 8 6 [107, 18] = true := by
  decide +kernel

theorem Arc8Q107_18_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_18 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_18 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 18]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_18_ok x hbox 6 [107, 18] Arc8Q107_18_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_19 : List (List Nat × List Tok) := (Arc8E272 ++ Arc8E273).filter (fun e => e.1.take 2 == [107, 19])

theorem Arc8Q107_19_cover : covers (badSides Arc8P) (Arc8Q107_19.map Prod.fst) 8 6 [107, 19] = true := by
  decide +kernel

theorem Arc8Q107_19_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_19 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Arc8E273_ok, Bool.and_self])

theorem Arc8Part107_19 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 19]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_19_ok x hbox 6 [107, 19] Arc8Q107_19_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_20 : List (List Nat × List Tok) := (Arc8E274).filter (fun e => e.1.take 2 == [107, 20])

theorem Arc8Q107_20_cover : covers (badSides Arc8P) (Arc8Q107_20.map Prod.fst) 8 6 [107, 20] = true := by
  decide +kernel

theorem Arc8Q107_20_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_20 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E274_ok, Bool.and_self])

theorem Arc8Part107_20 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 20]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_20_ok x hbox 6 [107, 20] Arc8Q107_20_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_21 : List (List Nat × List Tok) := (Arc8E274).filter (fun e => e.1.take 2 == [107, 21])

theorem Arc8Q107_21_cover : covers (badSides Arc8P) (Arc8Q107_21.map Prod.fst) 8 6 [107, 21] = true := by
  decide +kernel

theorem Arc8Q107_21_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_21 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E274_ok, Bool.and_self])

theorem Arc8Part107_21 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 21]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_21_ok x hbox 6 [107, 21] Arc8Q107_21_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_22 : List (List Nat × List Tok) := (Arc8E274 ++ Arc8E275).filter (fun e => e.1.take 2 == [107, 22])

theorem Arc8Q107_22_cover : covers (badSides Arc8P) (Arc8Q107_22.map Prod.fst) 8 6 [107, 22] = true := by
  decide +kernel

theorem Arc8Q107_22_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_22 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E274_ok, Arc8E275_ok, Bool.and_self])

theorem Arc8Part107_22 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 22]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_22_ok x hbox 6 [107, 22] Arc8Q107_22_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_23 : List (List Nat × List Tok) := (Arc8E276).filter (fun e => e.1.take 2 == [107, 23])

theorem Arc8Q107_23_cover : covers (badSides Arc8P) (Arc8Q107_23.map Prod.fst) 8 6 [107, 23] = true := by
  decide +kernel

theorem Arc8Q107_23_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_23 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E276_ok, Bool.and_self])

theorem Arc8Part107_23 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 23]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_23_ok x hbox 6 [107, 23] Arc8Q107_23_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
