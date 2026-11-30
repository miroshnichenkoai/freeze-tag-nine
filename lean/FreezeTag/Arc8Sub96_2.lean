import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk217
import FreezeTag.Arc8Chunk218
import FreezeTag.Arc8Chunk219
import FreezeTag.Arc8Chunk220
import FreezeTag.Arc8Chunk221
import FreezeTag.Arc8Chunk222
import FreezeTag.Arc8Chunk223

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_16 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 16])

theorem Arc8Q96_16_cover : covers (badSides Arc8P) (Arc8Q96_16.map Prod.fst) 8 6 [96, 16] = true := by
  decide +kernel

theorem Arc8Q96_16_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_16 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_16 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 16]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_16_ok x hbox 6 [96, 16] Arc8Q96_16_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_17 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 17])

theorem Arc8Q96_17_cover : covers (badSides Arc8P) (Arc8Q96_17.map Prod.fst) 8 6 [96, 17] = true := by
  decide +kernel

theorem Arc8Q96_17_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_17 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_17 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 17]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_17_ok x hbox 6 [96, 17] Arc8Q96_17_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_18 : List (List Nat × List Tok) := (Arc8E217 ++ Arc8E218).filter (fun e => e.1.take 2 == [96, 18])

theorem Arc8Q96_18_cover : covers (badSides Arc8P) (Arc8Q96_18.map Prod.fst) 8 6 [96, 18] = true := by
  decide +kernel

theorem Arc8Q96_18_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_18 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Arc8E218_ok, Bool.and_self])

theorem Arc8Part96_18 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 18]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_18_ok x hbox 6 [96, 18] Arc8Q96_18_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_19 : List (List Nat × List Tok) := (Arc8E218 ++ Arc8E219 ++ Arc8E220).filter (fun e => e.1.take 2 == [96, 19])

theorem Arc8Q96_19_cover : covers (badSides Arc8P) (Arc8Q96_19.map Prod.fst) 8 6 [96, 19] = true := by
  decide +kernel

theorem Arc8Q96_19_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_19 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E218_ok, Arc8E219_ok, Arc8E220_ok, Bool.and_self])

theorem Arc8Part96_19 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 19]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_19_ok x hbox 6 [96, 19] Arc8Q96_19_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_20 : List (List Nat × List Tok) := (Arc8E220 ++ Arc8E221).filter (fun e => e.1.take 2 == [96, 20])

theorem Arc8Q96_20_cover : covers (badSides Arc8P) (Arc8Q96_20.map Prod.fst) 8 6 [96, 20] = true := by
  decide +kernel

theorem Arc8Q96_20_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_20 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E220_ok, Arc8E221_ok, Bool.and_self])

theorem Arc8Part96_20 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 20]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_20_ok x hbox 6 [96, 20] Arc8Q96_20_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_21 : List (List Nat × List Tok) := (Arc8E221).filter (fun e => e.1.take 2 == [96, 21])

theorem Arc8Q96_21_cover : covers (badSides Arc8P) (Arc8Q96_21.map Prod.fst) 8 6 [96, 21] = true := by
  decide +kernel

theorem Arc8Q96_21_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_21 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E221_ok, Bool.and_self])

theorem Arc8Part96_21 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 21]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_21_ok x hbox 6 [96, 21] Arc8Q96_21_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_22 : List (List Nat × List Tok) := (Arc8E221 ++ Arc8E222 ++ Arc8E223).filter (fun e => e.1.take 2 == [96, 22])

theorem Arc8Q96_22_cover : covers (badSides Arc8P) (Arc8Q96_22.map Prod.fst) 8 6 [96, 22] = true := by
  decide +kernel

theorem Arc8Q96_22_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_22 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E221_ok, Arc8E222_ok, Arc8E223_ok, Bool.and_self])

theorem Arc8Part96_22 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 22]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_22_ok x hbox 6 [96, 22] Arc8Q96_22_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_23 : List (List Nat × List Tok) := (Arc8E223).filter (fun e => e.1.take 2 == [96, 23])

theorem Arc8Q96_23_cover : covers (badSides Arc8P) (Arc8Q96_23.map Prod.fst) 8 6 [96, 23] = true := by
  decide +kernel

theorem Arc8Q96_23_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_23 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E223_ok, Bool.and_self])

theorem Arc8Part96_23 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 23]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_23_ok x hbox 6 [96, 23] Arc8Q96_23_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
