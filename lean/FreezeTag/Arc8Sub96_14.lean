import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk238

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_112 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 112])

theorem Arc8Q96_112_cover : covers (badSides Arc8P) (Arc8Q96_112.map Prod.fst) 8 6 [96, 112] = true := by
  decide +kernel

theorem Arc8Q96_112_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_112 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_112 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 112]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_112_ok x hbox 6 [96, 112] Arc8Q96_112_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_113 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 113])

theorem Arc8Q96_113_cover : covers (badSides Arc8P) (Arc8Q96_113.map Prod.fst) 8 6 [96, 113] = true := by
  decide +kernel

theorem Arc8Q96_113_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_113 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_113 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 113]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_113_ok x hbox 6 [96, 113] Arc8Q96_113_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_114 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 114])

theorem Arc8Q96_114_cover : covers (badSides Arc8P) (Arc8Q96_114.map Prod.fst) 8 6 [96, 114] = true := by
  decide +kernel

theorem Arc8Q96_114_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_114 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_114 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 114]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_114_ok x hbox 6 [96, 114] Arc8Q96_114_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_115 : List (List Nat × List Tok) := (Arc8E238).filter (fun e => e.1.take 2 == [96, 115])

theorem Arc8Q96_115_cover : covers (badSides Arc8P) (Arc8Q96_115.map Prod.fst) 8 6 [96, 115] = true := by
  decide +kernel

theorem Arc8Q96_115_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_115 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Bool.and_self])

theorem Arc8Part96_115 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 115]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_115_ok x hbox 6 [96, 115] Arc8Q96_115_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
