import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk140

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_112 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 112])

theorem Arc8Q94_112_cover : covers (badSides Arc8P) (Arc8Q94_112.map Prod.fst) 8 6 [94, 112] = true := by
  decide +kernel

theorem Arc8Q94_112_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_112 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_112 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 112]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_112_ok x hbox 6 [94, 112] Arc8Q94_112_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_113 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 113])

theorem Arc8Q94_113_cover : covers (badSides Arc8P) (Arc8Q94_113.map Prod.fst) 8 6 [94, 113] = true := by
  decide +kernel

theorem Arc8Q94_113_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_113 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_113 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 113]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_113_ok x hbox 6 [94, 113] Arc8Q94_113_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_114 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 114])

theorem Arc8Q94_114_cover : covers (badSides Arc8P) (Arc8Q94_114.map Prod.fst) 8 6 [94, 114] = true := by
  decide +kernel

theorem Arc8Q94_114_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_114 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_114 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 114]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_114_ok x hbox 6 [94, 114] Arc8Q94_114_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_115 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 115])

theorem Arc8Q94_115_cover : covers (badSides Arc8P) (Arc8Q94_115.map Prod.fst) 8 6 [94, 115] = true := by
  decide +kernel

theorem Arc8Q94_115_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_115 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_115 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 115]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_115_ok x hbox 6 [94, 115] Arc8Q94_115_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
