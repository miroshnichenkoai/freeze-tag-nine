import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk140

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_104 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 104])

theorem Arc8Q94_104_cover : covers (badSides Arc8P) (Arc8Q94_104.map Prod.fst) 8 6 [94, 104] = true := by
  decide +kernel

theorem Arc8Q94_104_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_104 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_104 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 104]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_104_ok x hbox 6 [94, 104] Arc8Q94_104_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_105 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 105])

theorem Arc8Q94_105_cover : covers (badSides Arc8P) (Arc8Q94_105.map Prod.fst) 8 6 [94, 105] = true := by
  decide +kernel

theorem Arc8Q94_105_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_105 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_105 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 105]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_105_ok x hbox 6 [94, 105] Arc8Q94_105_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_106 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 106])

theorem Arc8Q94_106_cover : covers (badSides Arc8P) (Arc8Q94_106.map Prod.fst) 8 6 [94, 106] = true := by
  decide +kernel

theorem Arc8Q94_106_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_106 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_106 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 106]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_106_ok x hbox 6 [94, 106] Arc8Q94_106_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_107 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 107])

theorem Arc8Q94_107_cover : covers (badSides Arc8P) (Arc8Q94_107.map Prod.fst) 8 6 [94, 107] = true := by
  decide +kernel

theorem Arc8Q94_107_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_107 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_107 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 107]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_107_ok x hbox 6 [94, 107] Arc8Q94_107_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_108 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 108])

theorem Arc8Q94_108_cover : covers (badSides Arc8P) (Arc8Q94_108.map Prod.fst) 8 6 [94, 108] = true := by
  decide +kernel

theorem Arc8Q94_108_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_108 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_108 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 108]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_108_ok x hbox 6 [94, 108] Arc8Q94_108_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_109 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 109])

theorem Arc8Q94_109_cover : covers (badSides Arc8P) (Arc8Q94_109.map Prod.fst) 8 6 [94, 109] = true := by
  decide +kernel

theorem Arc8Q94_109_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_109 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_109 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 109]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_109_ok x hbox 6 [94, 109] Arc8Q94_109_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_110 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 110])

theorem Arc8Q94_110_cover : covers (badSides Arc8P) (Arc8Q94_110.map Prod.fst) 8 6 [94, 110] = true := by
  decide +kernel

theorem Arc8Q94_110_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_110 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_110 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 110]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_110_ok x hbox 6 [94, 110] Arc8Q94_110_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_111 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 111])

theorem Arc8Q94_111_cover : covers (badSides Arc8P) (Arc8Q94_111.map Prod.fst) 8 6 [94, 111] = true := by
  decide +kernel

theorem Arc8Q94_111_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_111 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_111 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 111]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_111_ok x hbox 6 [94, 111] Arc8Q94_111_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
