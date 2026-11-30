import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk214
import FreezeTag.Arc8Chunk215
import FreezeTag.Arc8Chunk216
import FreezeTag.Arc8Chunk217

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_0 : List (List Nat × List Tok) := (Arc8E214).filter (fun e => e.1.take 2 == [96, 0])

theorem Arc8Q96_0_cover : covers (badSides Arc8P) (Arc8Q96_0.map Prod.fst) 8 6 [96, 0] = true := by
  decide +kernel

theorem Arc8Q96_0_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_0 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E214_ok, Bool.and_self])

theorem Arc8Part96_0 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 0]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_0_ok x hbox 6 [96, 0] Arc8Q96_0_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_1 : List (List Nat × List Tok) := (Arc8E215).filter (fun e => e.1.take 2 == [96, 1])

theorem Arc8Q96_1_cover : covers (badSides Arc8P) (Arc8Q96_1.map Prod.fst) 8 6 [96, 1] = true := by
  decide +kernel

theorem Arc8Q96_1_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_1 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E215_ok, Bool.and_self])

theorem Arc8Part96_1 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 1]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_1_ok x hbox 6 [96, 1] Arc8Q96_1_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_2 : List (List Nat × List Tok) := (Arc8E216).filter (fun e => e.1.take 2 == [96, 2])

theorem Arc8Q96_2_cover : covers (badSides Arc8P) (Arc8Q96_2.map Prod.fst) 8 6 [96, 2] = true := by
  decide +kernel

theorem Arc8Q96_2_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_2 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E216_ok, Bool.and_self])

theorem Arc8Part96_2 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 2]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_2_ok x hbox 6 [96, 2] Arc8Q96_2_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_3 : List (List Nat × List Tok) := (Arc8E216).filter (fun e => e.1.take 2 == [96, 3])

theorem Arc8Q96_3_cover : covers (badSides Arc8P) (Arc8Q96_3.map Prod.fst) 8 6 [96, 3] = true := by
  decide +kernel

theorem Arc8Q96_3_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_3 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E216_ok, Bool.and_self])

theorem Arc8Part96_3 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 3]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_3_ok x hbox 6 [96, 3] Arc8Q96_3_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_4 : List (List Nat × List Tok) := (Arc8E216).filter (fun e => e.1.take 2 == [96, 4])

theorem Arc8Q96_4_cover : covers (badSides Arc8P) (Arc8Q96_4.map Prod.fst) 8 6 [96, 4] = true := by
  decide +kernel

theorem Arc8Q96_4_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_4 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E216_ok, Bool.and_self])

theorem Arc8Part96_4 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 4]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_4_ok x hbox 6 [96, 4] Arc8Q96_4_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_5 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 5])

theorem Arc8Q96_5_cover : covers (badSides Arc8P) (Arc8Q96_5.map Prod.fst) 8 6 [96, 5] = true := by
  decide +kernel

theorem Arc8Q96_5_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_5 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_5 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 5]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_5_ok x hbox 6 [96, 5] Arc8Q96_5_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_6 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 6])

theorem Arc8Q96_6_cover : covers (badSides Arc8P) (Arc8Q96_6.map Prod.fst) 8 6 [96, 6] = true := by
  decide +kernel

theorem Arc8Q96_6_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_6 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_6 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 6]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_6_ok x hbox 6 [96, 6] Arc8Q96_6_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_7 : List (List Nat × List Tok) := (Arc8E217).filter (fun e => e.1.take 2 == [96, 7])

theorem Arc8Q96_7_cover : covers (badSides Arc8P) (Arc8Q96_7.map Prod.fst) 8 6 [96, 7] = true := by
  decide +kernel

theorem Arc8Q96_7_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_7 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E217_ok, Bool.and_self])

theorem Arc8Part96_7 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 7]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_7_ok x hbox 6 [96, 7] Arc8Q96_7_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
