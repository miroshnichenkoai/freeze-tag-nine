import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk213

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_112 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 112])

theorem Arc8Q95_112_cover : covers (badSides Arc8P) (Arc8Q95_112.map Prod.fst) 8 6 [95, 112] = true := by
  decide +kernel

theorem Arc8Q95_112_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_112 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_112 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 112]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_112_ok x hbox 6 [95, 112] Arc8Q95_112_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_113 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 113])

theorem Arc8Q95_113_cover : covers (badSides Arc8P) (Arc8Q95_113.map Prod.fst) 8 6 [95, 113] = true := by
  decide +kernel

theorem Arc8Q95_113_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_113 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_113 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 113]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_113_ok x hbox 6 [95, 113] Arc8Q95_113_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_114 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 114])

theorem Arc8Q95_114_cover : covers (badSides Arc8P) (Arc8Q95_114.map Prod.fst) 8 6 [95, 114] = true := by
  decide +kernel

theorem Arc8Q95_114_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_114 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_114 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 114]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_114_ok x hbox 6 [95, 114] Arc8Q95_114_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_115 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 115])

theorem Arc8Q95_115_cover : covers (badSides Arc8P) (Arc8Q95_115.map Prod.fst) 8 6 [95, 115] = true := by
  decide +kernel

theorem Arc8Q95_115_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_115 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_115 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 115]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_115_ok x hbox 6 [95, 115] Arc8Q95_115_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
