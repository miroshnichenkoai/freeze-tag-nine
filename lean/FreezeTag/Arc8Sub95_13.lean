import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk213

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_104 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 104])

theorem Arc8Q95_104_cover : covers (badSides Arc8P) (Arc8Q95_104.map Prod.fst) 8 6 [95, 104] = true := by
  decide +kernel

theorem Arc8Q95_104_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_104 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_104 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 104]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_104_ok x hbox 6 [95, 104] Arc8Q95_104_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_105 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 105])

theorem Arc8Q95_105_cover : covers (badSides Arc8P) (Arc8Q95_105.map Prod.fst) 8 6 [95, 105] = true := by
  decide +kernel

theorem Arc8Q95_105_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_105 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_105 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 105]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_105_ok x hbox 6 [95, 105] Arc8Q95_105_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_106 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 106])

theorem Arc8Q95_106_cover : covers (badSides Arc8P) (Arc8Q95_106.map Prod.fst) 8 6 [95, 106] = true := by
  decide +kernel

theorem Arc8Q95_106_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_106 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_106 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 106]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_106_ok x hbox 6 [95, 106] Arc8Q95_106_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_107 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 107])

theorem Arc8Q95_107_cover : covers (badSides Arc8P) (Arc8Q95_107.map Prod.fst) 8 6 [95, 107] = true := by
  decide +kernel

theorem Arc8Q95_107_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_107 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_107 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 107]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_107_ok x hbox 6 [95, 107] Arc8Q95_107_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_108 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 108])

theorem Arc8Q95_108_cover : covers (badSides Arc8P) (Arc8Q95_108.map Prod.fst) 8 6 [95, 108] = true := by
  decide +kernel

theorem Arc8Q95_108_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_108 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_108 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 108]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_108_ok x hbox 6 [95, 108] Arc8Q95_108_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_109 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 109])

theorem Arc8Q95_109_cover : covers (badSides Arc8P) (Arc8Q95_109.map Prod.fst) 8 6 [95, 109] = true := by
  decide +kernel

theorem Arc8Q95_109_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_109 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_109 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 109]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_109_ok x hbox 6 [95, 109] Arc8Q95_109_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_110 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 110])

theorem Arc8Q95_110_cover : covers (badSides Arc8P) (Arc8Q95_110.map Prod.fst) 8 6 [95, 110] = true := by
  decide +kernel

theorem Arc8Q95_110_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_110 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_110 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 110]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_110_ok x hbox 6 [95, 110] Arc8Q95_110_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_111 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 111])

theorem Arc8Q95_111_cover : covers (badSides Arc8P) (Arc8Q95_111.map Prod.fst) 8 6 [95, 111] = true := by
  decide +kernel

theorem Arc8Q95_111_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_111 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_111 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 111]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_111_ok x hbox 6 [95, 111] Arc8Q95_111_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
