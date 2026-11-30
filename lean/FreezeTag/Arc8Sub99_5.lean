import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk251
import FreezeTag.Arc8Chunk252

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_40 : List (List Nat × List Tok) := (Arc8E251).filter (fun e => e.1.take 2 == [99, 40])

theorem Arc8Q99_40_cover : covers (badSides Arc8P) (Arc8Q99_40.map Prod.fst) 8 6 [99, 40] = true := by
  decide +kernel

theorem Arc8Q99_40_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_40 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E251_ok, Bool.and_self])

theorem Arc8Part99_40 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 40]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_40_ok x hbox 6 [99, 40] Arc8Q99_40_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_41 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 41])

theorem Arc8Q99_41_cover : covers (badSides Arc8P) (Arc8Q99_41.map Prod.fst) 8 6 [99, 41] = true := by
  decide +kernel

theorem Arc8Q99_41_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_41 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_41 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 41]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_41_ok x hbox 6 [99, 41] Arc8Q99_41_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_42 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 42])

theorem Arc8Q99_42_cover : covers (badSides Arc8P) (Arc8Q99_42.map Prod.fst) 8 6 [99, 42] = true := by
  decide +kernel

theorem Arc8Q99_42_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_42 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_42 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 42]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_42_ok x hbox 6 [99, 42] Arc8Q99_42_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_43 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 43])

theorem Arc8Q99_43_cover : covers (badSides Arc8P) (Arc8Q99_43.map Prod.fst) 8 6 [99, 43] = true := by
  decide +kernel

theorem Arc8Q99_43_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_43 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_43 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 43]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_43_ok x hbox 6 [99, 43] Arc8Q99_43_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_44 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 44])

theorem Arc8Q99_44_cover : covers (badSides Arc8P) (Arc8Q99_44.map Prod.fst) 8 6 [99, 44] = true := by
  decide +kernel

theorem Arc8Q99_44_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_44 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_44 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 44]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_44_ok x hbox 6 [99, 44] Arc8Q99_44_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_45 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 45])

theorem Arc8Q99_45_cover : covers (badSides Arc8P) (Arc8Q99_45.map Prod.fst) 8 6 [99, 45] = true := by
  decide +kernel

theorem Arc8Q99_45_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_45 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_45 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 45]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_45_ok x hbox 6 [99, 45] Arc8Q99_45_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_46 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 46])

theorem Arc8Q99_46_cover : covers (badSides Arc8P) (Arc8Q99_46.map Prod.fst) 8 6 [99, 46] = true := by
  decide +kernel

theorem Arc8Q99_46_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_46 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_46 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 46]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_46_ok x hbox 6 [99, 46] Arc8Q99_46_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_47 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 47])

theorem Arc8Q99_47_cover : covers (badSides Arc8P) (Arc8Q99_47.map Prod.fst) 8 6 [99, 47] = true := by
  decide +kernel

theorem Arc8Q99_47_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_47 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_47 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 47]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_47_ok x hbox 6 [99, 47] Arc8Q99_47_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
