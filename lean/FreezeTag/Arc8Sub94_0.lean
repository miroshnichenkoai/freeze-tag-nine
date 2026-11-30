import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk116
import FreezeTag.Arc8Chunk117
import FreezeTag.Arc8Chunk118
import FreezeTag.Arc8Chunk119

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_0 : List (List Nat × List Tok) := (Arc8E116).filter (fun e => e.1.take 2 == [94, 0])

theorem Arc8Q94_0_cover : covers (badSides Arc8P) (Arc8Q94_0.map Prod.fst) 8 6 [94, 0] = true := by
  decide +kernel

theorem Arc8Q94_0_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_0 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E116_ok, Bool.and_self])

theorem Arc8Part94_0 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 0]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_0_ok x hbox 6 [94, 0] Arc8Q94_0_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_1 : List (List Nat × List Tok) := (Arc8E117).filter (fun e => e.1.take 2 == [94, 1])

theorem Arc8Q94_1_cover : covers (badSides Arc8P) (Arc8Q94_1.map Prod.fst) 8 6 [94, 1] = true := by
  decide +kernel

theorem Arc8Q94_1_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_1 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E117_ok, Bool.and_self])

theorem Arc8Part94_1 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 1]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_1_ok x hbox 6 [94, 1] Arc8Q94_1_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_2 : List (List Nat × List Tok) := (Arc8E118).filter (fun e => e.1.take 2 == [94, 2])

theorem Arc8Q94_2_cover : covers (badSides Arc8P) (Arc8Q94_2.map Prod.fst) 8 6 [94, 2] = true := by
  decide +kernel

theorem Arc8Q94_2_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_2 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E118_ok, Bool.and_self])

theorem Arc8Part94_2 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 2]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_2_ok x hbox 6 [94, 2] Arc8Q94_2_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_3 : List (List Nat × List Tok) := (Arc8E118).filter (fun e => e.1.take 2 == [94, 3])

theorem Arc8Q94_3_cover : covers (badSides Arc8P) (Arc8Q94_3.map Prod.fst) 8 6 [94, 3] = true := by
  decide +kernel

theorem Arc8Q94_3_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_3 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E118_ok, Bool.and_self])

theorem Arc8Part94_3 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 3]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_3_ok x hbox 6 [94, 3] Arc8Q94_3_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_4 : List (List Nat × List Tok) := (Arc8E118).filter (fun e => e.1.take 2 == [94, 4])

theorem Arc8Q94_4_cover : covers (badSides Arc8P) (Arc8Q94_4.map Prod.fst) 8 6 [94, 4] = true := by
  decide +kernel

theorem Arc8Q94_4_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_4 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E118_ok, Bool.and_self])

theorem Arc8Part94_4 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 4]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_4_ok x hbox 6 [94, 4] Arc8Q94_4_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_5 : List (List Nat × List Tok) := (Arc8E119).filter (fun e => e.1.take 2 == [94, 5])

theorem Arc8Q94_5_cover : covers (badSides Arc8P) (Arc8Q94_5.map Prod.fst) 8 6 [94, 5] = true := by
  decide +kernel

theorem Arc8Q94_5_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_5 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E119_ok, Bool.and_self])

theorem Arc8Part94_5 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 5]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_5_ok x hbox 6 [94, 5] Arc8Q94_5_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_6 : List (List Nat × List Tok) := (Arc8E119).filter (fun e => e.1.take 2 == [94, 6])

theorem Arc8Q94_6_cover : covers (badSides Arc8P) (Arc8Q94_6.map Prod.fst) 8 6 [94, 6] = true := by
  decide +kernel

theorem Arc8Q94_6_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_6 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E119_ok, Bool.and_self])

theorem Arc8Part94_6 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 6]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_6_ok x hbox 6 [94, 6] Arc8Q94_6_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_7 : List (List Nat × List Tok) := (Arc8E119).filter (fun e => e.1.take 2 == [94, 7])

theorem Arc8Q94_7_cover : covers (badSides Arc8P) (Arc8Q94_7.map Prod.fst) 8 6 [94, 7] = true := by
  decide +kernel

theorem Arc8Q94_7_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_7 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E119_ok, Bool.and_self])

theorem Arc8Part94_7 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 7]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_7_ok x hbox 6 [94, 7] Arc8Q94_7_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
