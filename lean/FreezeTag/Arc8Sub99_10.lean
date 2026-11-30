import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk260

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_80 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 80])

theorem Arc8Q99_80_cover : covers (badSides Arc8P) (Arc8Q99_80.map Prod.fst) 8 6 [99, 80] = true := by
  decide +kernel

theorem Arc8Q99_80_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_80 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_80 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 80]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_80_ok x hbox 6 [99, 80] Arc8Q99_80_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_81 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 81])

theorem Arc8Q99_81_cover : covers (badSides Arc8P) (Arc8Q99_81.map Prod.fst) 8 6 [99, 81] = true := by
  decide +kernel

theorem Arc8Q99_81_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_81 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_81 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 81]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_81_ok x hbox 6 [99, 81] Arc8Q99_81_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_82 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 82])

theorem Arc8Q99_82_cover : covers (badSides Arc8P) (Arc8Q99_82.map Prod.fst) 8 6 [99, 82] = true := by
  decide +kernel

theorem Arc8Q99_82_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_82 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_82 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 82]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_82_ok x hbox 6 [99, 82] Arc8Q99_82_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_83 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 83])

theorem Arc8Q99_83_cover : covers (badSides Arc8P) (Arc8Q99_83.map Prod.fst) 8 6 [99, 83] = true := by
  decide +kernel

theorem Arc8Q99_83_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_83 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_83 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 83]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_83_ok x hbox 6 [99, 83] Arc8Q99_83_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_84 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 84])

theorem Arc8Q99_84_cover : covers (badSides Arc8P) (Arc8Q99_84.map Prod.fst) 8 6 [99, 84] = true := by
  decide +kernel

theorem Arc8Q99_84_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_84 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_84 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 84]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_84_ok x hbox 6 [99, 84] Arc8Q99_84_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_85 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 85])

theorem Arc8Q99_85_cover : covers (badSides Arc8P) (Arc8Q99_85.map Prod.fst) 8 6 [99, 85] = true := by
  decide +kernel

theorem Arc8Q99_85_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_85 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_85 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 85]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_85_ok x hbox 6 [99, 85] Arc8Q99_85_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_86 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 86])

theorem Arc8Q99_86_cover : covers (badSides Arc8P) (Arc8Q99_86.map Prod.fst) 8 6 [99, 86] = true := by
  decide +kernel

theorem Arc8Q99_86_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_86 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_86 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 86]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_86_ok x hbox 6 [99, 86] Arc8Q99_86_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_87 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 87])

theorem Arc8Q99_87_cover : covers (badSides Arc8P) (Arc8Q99_87.map Prod.fst) 8 6 [99, 87] = true := by
  decide +kernel

theorem Arc8Q99_87_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_87 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_87 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 87]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_87_ok x hbox 6 [99, 87] Arc8Q99_87_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
