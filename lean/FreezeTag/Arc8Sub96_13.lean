import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk238

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_104 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 104])

theorem Arc8Q96_104_cover : covers (badSides Arc8P) (Arc8Q96_104.map Prod.fst) 8 6 [96, 104] = true := by
  decide +kernel

theorem Arc8Q96_104_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_104 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_104 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 104]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_104_ok x hbox 6 [96, 104] Arc8Q96_104_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_105 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 105])

theorem Arc8Q96_105_cover : covers (badSides Arc8P) (Arc8Q96_105.map Prod.fst) 8 6 [96, 105] = true := by
  decide +kernel

theorem Arc8Q96_105_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_105 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_105 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 105]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_105_ok x hbox 6 [96, 105] Arc8Q96_105_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_106 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 106])

theorem Arc8Q96_106_cover : covers (badSides Arc8P) (Arc8Q96_106.map Prod.fst) 8 6 [96, 106] = true := by
  decide +kernel

theorem Arc8Q96_106_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_106 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_106 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 106]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_106_ok x hbox 6 [96, 106] Arc8Q96_106_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_107 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 107])

theorem Arc8Q96_107_cover : covers (badSides Arc8P) (Arc8Q96_107.map Prod.fst) 8 6 [96, 107] = true := by
  decide +kernel

theorem Arc8Q96_107_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_107 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_107 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 107]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_107_ok x hbox 6 [96, 107] Arc8Q96_107_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_108 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 108])

theorem Arc8Q96_108_cover : covers (badSides Arc8P) (Arc8Q96_108.map Prod.fst) 8 6 [96, 108] = true := by
  decide +kernel

theorem Arc8Q96_108_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_108 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_108 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 108]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_108_ok x hbox 6 [96, 108] Arc8Q96_108_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_109 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 109])

theorem Arc8Q96_109_cover : covers (badSides Arc8P) (Arc8Q96_109.map Prod.fst) 8 6 [96, 109] = true := by
  decide +kernel

theorem Arc8Q96_109_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_109 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_109 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 109]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_109_ok x hbox 6 [96, 109] Arc8Q96_109_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_110 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 110])

theorem Arc8Q96_110_cover : covers (badSides Arc8P) (Arc8Q96_110.map Prod.fst) 8 6 [96, 110] = true := by
  decide +kernel

theorem Arc8Q96_110_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_110 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_110 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 110]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_110_ok x hbox 6 [96, 110] Arc8Q96_110_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_111 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 111])

theorem Arc8Q96_111_cover : covers (badSides Arc8P) (Arc8Q96_111.map Prod.fst) 8 6 [96, 111] = true := by
  decide +kernel

theorem Arc8Q96_111_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_111 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_111 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 111]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_111_ok x hbox 6 [96, 111] Arc8Q96_111_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
