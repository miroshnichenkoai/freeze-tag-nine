import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk252
import FreezeTag.Arc8Chunk253

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_48 : List (List Nat × List Tok) := (Arc8E252).filter (fun e => e.1.take 2 == [99, 48])

theorem Arc8Q99_48_cover : covers (badSides Arc8P) (Arc8Q99_48.map Prod.fst) 8 6 [99, 48] = true := by
  decide +kernel

theorem Arc8Q99_48_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_48 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E252_ok, Bool.and_self])

theorem Arc8Part99_48 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 48]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_48_ok x hbox 6 [99, 48] Arc8Q99_48_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_49 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 49])

theorem Arc8Q99_49_cover : covers (badSides Arc8P) (Arc8Q99_49.map Prod.fst) 8 6 [99, 49] = true := by
  decide +kernel

theorem Arc8Q99_49_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_49 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_49 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 49]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_49_ok x hbox 6 [99, 49] Arc8Q99_49_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_50 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 50])

theorem Arc8Q99_50_cover : covers (badSides Arc8P) (Arc8Q99_50.map Prod.fst) 8 6 [99, 50] = true := by
  decide +kernel

theorem Arc8Q99_50_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_50 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_50 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 50]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_50_ok x hbox 6 [99, 50] Arc8Q99_50_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_51 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 51])

theorem Arc8Q99_51_cover : covers (badSides Arc8P) (Arc8Q99_51.map Prod.fst) 8 6 [99, 51] = true := by
  decide +kernel

theorem Arc8Q99_51_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_51 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_51 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 51]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_51_ok x hbox 6 [99, 51] Arc8Q99_51_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_52 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 52])

theorem Arc8Q99_52_cover : covers (badSides Arc8P) (Arc8Q99_52.map Prod.fst) 8 6 [99, 52] = true := by
  decide +kernel

theorem Arc8Q99_52_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_52 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_52 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 52]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_52_ok x hbox 6 [99, 52] Arc8Q99_52_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_53 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 53])

theorem Arc8Q99_53_cover : covers (badSides Arc8P) (Arc8Q99_53.map Prod.fst) 8 6 [99, 53] = true := by
  decide +kernel

theorem Arc8Q99_53_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_53 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_53 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 53]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_53_ok x hbox 6 [99, 53] Arc8Q99_53_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_54 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 54])

theorem Arc8Q99_54_cover : covers (badSides Arc8P) (Arc8Q99_54.map Prod.fst) 8 6 [99, 54] = true := by
  decide +kernel

theorem Arc8Q99_54_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_54 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_54 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 54]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_54_ok x hbox 6 [99, 54] Arc8Q99_54_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_55 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 55])

theorem Arc8Q99_55_cover : covers (badSides Arc8P) (Arc8Q99_55.map Prod.fst) 8 6 [99, 55] = true := by
  decide +kernel

theorem Arc8Q99_55_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_55 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_55 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 55]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_55_ok x hbox 6 [99, 55] Arc8Q99_55_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
