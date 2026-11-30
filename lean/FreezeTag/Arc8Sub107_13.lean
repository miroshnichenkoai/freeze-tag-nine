import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk306

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_104 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 104])

theorem Arc8Q107_104_cover : covers (badSides Arc8P) (Arc8Q107_104.map Prod.fst) 8 6 [107, 104] = true := by
  decide +kernel

theorem Arc8Q107_104_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_104 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_104 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 104]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_104_ok x hbox 6 [107, 104] Arc8Q107_104_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_105 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 105])

theorem Arc8Q107_105_cover : covers (badSides Arc8P) (Arc8Q107_105.map Prod.fst) 8 6 [107, 105] = true := by
  decide +kernel

theorem Arc8Q107_105_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_105 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_105 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 105]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_105_ok x hbox 6 [107, 105] Arc8Q107_105_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_106 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 106])

theorem Arc8Q107_106_cover : covers (badSides Arc8P) (Arc8Q107_106.map Prod.fst) 8 6 [107, 106] = true := by
  decide +kernel

theorem Arc8Q107_106_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_106 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_106 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 106]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_106_ok x hbox 6 [107, 106] Arc8Q107_106_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_107 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 107])

theorem Arc8Q107_107_cover : covers (badSides Arc8P) (Arc8Q107_107.map Prod.fst) 8 6 [107, 107] = true := by
  decide +kernel

theorem Arc8Q107_107_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_107 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_107 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 107]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_107_ok x hbox 6 [107, 107] Arc8Q107_107_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_108 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 108])

theorem Arc8Q107_108_cover : covers (badSides Arc8P) (Arc8Q107_108.map Prod.fst) 8 6 [107, 108] = true := by
  decide +kernel

theorem Arc8Q107_108_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_108 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_108 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 108]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_108_ok x hbox 6 [107, 108] Arc8Q107_108_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_109 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 109])

theorem Arc8Q107_109_cover : covers (badSides Arc8P) (Arc8Q107_109.map Prod.fst) 8 6 [107, 109] = true := by
  decide +kernel

theorem Arc8Q107_109_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_109 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_109 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 109]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_109_ok x hbox 6 [107, 109] Arc8Q107_109_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_110 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 110])

theorem Arc8Q107_110_cover : covers (badSides Arc8P) (Arc8Q107_110.map Prod.fst) 8 6 [107, 110] = true := by
  decide +kernel

theorem Arc8Q107_110_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_110 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_110 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 110]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_110_ok x hbox 6 [107, 110] Arc8Q107_110_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_111 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 111])

theorem Arc8Q107_111_cover : covers (badSides Arc8P) (Arc8Q107_111.map Prod.fst) 8 6 [107, 111] = true := by
  decide +kernel

theorem Arc8Q107_111_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_111 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_111 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 111]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_111_ok x hbox 6 [107, 111] Arc8Q107_111_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
