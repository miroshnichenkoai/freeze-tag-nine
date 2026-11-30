import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk306

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_112 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 112])

theorem Arc8Q107_112_cover : covers (badSides Arc8P) (Arc8Q107_112.map Prod.fst) 8 6 [107, 112] = true := by
  decide +kernel

theorem Arc8Q107_112_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_112 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_112 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 112]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_112_ok x hbox 6 [107, 112] Arc8Q107_112_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_113 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 113])

theorem Arc8Q107_113_cover : covers (badSides Arc8P) (Arc8Q107_113.map Prod.fst) 8 6 [107, 113] = true := by
  decide +kernel

theorem Arc8Q107_113_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_113 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_113 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 113]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_113_ok x hbox 6 [107, 113] Arc8Q107_113_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_114 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 114])

theorem Arc8Q107_114_cover : covers (badSides Arc8P) (Arc8Q107_114.map Prod.fst) 8 6 [107, 114] = true := by
  decide +kernel

theorem Arc8Q107_114_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_114 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_114 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 114]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_114_ok x hbox 6 [107, 114] Arc8Q107_114_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_115 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 115])

theorem Arc8Q107_115_cover : covers (badSides Arc8P) (Arc8Q107_115.map Prod.fst) 8 6 [107, 115] = true := by
  decide +kernel

theorem Arc8Q107_115_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_115 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_115 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 115]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_115_ok x hbox 6 [107, 115] Arc8Q107_115_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
