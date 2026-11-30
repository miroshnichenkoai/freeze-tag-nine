import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk260

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_104 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 104])

theorem Arc8Q99_104_cover : covers (badSides Arc8P) (Arc8Q99_104.map Prod.fst) 8 6 [99, 104] = true := by
  decide +kernel

theorem Arc8Q99_104_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_104 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_104 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 104]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_104_ok x hbox 6 [99, 104] Arc8Q99_104_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_105 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 105])

theorem Arc8Q99_105_cover : covers (badSides Arc8P) (Arc8Q99_105.map Prod.fst) 8 6 [99, 105] = true := by
  decide +kernel

theorem Arc8Q99_105_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_105 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_105 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 105]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_105_ok x hbox 6 [99, 105] Arc8Q99_105_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_106 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 106])

theorem Arc8Q99_106_cover : covers (badSides Arc8P) (Arc8Q99_106.map Prod.fst) 8 6 [99, 106] = true := by
  decide +kernel

theorem Arc8Q99_106_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_106 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_106 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 106]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_106_ok x hbox 6 [99, 106] Arc8Q99_106_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_107 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 107])

theorem Arc8Q99_107_cover : covers (badSides Arc8P) (Arc8Q99_107.map Prod.fst) 8 6 [99, 107] = true := by
  decide +kernel

theorem Arc8Q99_107_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_107 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_107 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 107]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_107_ok x hbox 6 [99, 107] Arc8Q99_107_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_108 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 108])

theorem Arc8Q99_108_cover : covers (badSides Arc8P) (Arc8Q99_108.map Prod.fst) 8 6 [99, 108] = true := by
  decide +kernel

theorem Arc8Q99_108_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_108 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_108 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 108]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_108_ok x hbox 6 [99, 108] Arc8Q99_108_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_109 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 109])

theorem Arc8Q99_109_cover : covers (badSides Arc8P) (Arc8Q99_109.map Prod.fst) 8 6 [99, 109] = true := by
  decide +kernel

theorem Arc8Q99_109_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_109 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_109 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 109]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_109_ok x hbox 6 [99, 109] Arc8Q99_109_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_110 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 110])

theorem Arc8Q99_110_cover : covers (badSides Arc8P) (Arc8Q99_110.map Prod.fst) 8 6 [99, 110] = true := by
  decide +kernel

theorem Arc8Q99_110_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_110 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_110 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 110]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_110_ok x hbox 6 [99, 110] Arc8Q99_110_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_111 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 111])

theorem Arc8Q99_111_cover : covers (badSides Arc8P) (Arc8Q99_111.map Prod.fst) 8 6 [99, 111] = true := by
  decide +kernel

theorem Arc8Q99_111_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_111 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_111 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 111]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_111_ok x hbox 6 [99, 111] Arc8Q99_111_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
