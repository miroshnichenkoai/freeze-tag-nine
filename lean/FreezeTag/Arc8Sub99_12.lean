import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk260

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_96 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 96])

theorem Arc8Q99_96_cover : covers (badSides Arc8P) (Arc8Q99_96.map Prod.fst) 8 6 [99, 96] = true := by
  decide +kernel

theorem Arc8Q99_96_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_96 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_96 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 96]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_96_ok x hbox 6 [99, 96] Arc8Q99_96_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_97 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 97])

theorem Arc8Q99_97_cover : covers (badSides Arc8P) (Arc8Q99_97.map Prod.fst) 8 6 [99, 97] = true := by
  decide +kernel

theorem Arc8Q99_97_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_97 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_97 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 97]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_97_ok x hbox 6 [99, 97] Arc8Q99_97_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_98 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 98])

theorem Arc8Q99_98_cover : covers (badSides Arc8P) (Arc8Q99_98.map Prod.fst) 8 6 [99, 98] = true := by
  decide +kernel

theorem Arc8Q99_98_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_98 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_98 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 98]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_98_ok x hbox 6 [99, 98] Arc8Q99_98_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_99 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 99])

theorem Arc8Q99_99_cover : covers (badSides Arc8P) (Arc8Q99_99.map Prod.fst) 8 6 [99, 99] = true := by
  decide +kernel

theorem Arc8Q99_99_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_99 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_99 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 99]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_99_ok x hbox 6 [99, 99] Arc8Q99_99_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_100 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 100])

theorem Arc8Q99_100_cover : covers (badSides Arc8P) (Arc8Q99_100.map Prod.fst) 8 6 [99, 100] = true := by
  decide +kernel

theorem Arc8Q99_100_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_100 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_100 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 100]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_100_ok x hbox 6 [99, 100] Arc8Q99_100_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_101 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 101])

theorem Arc8Q99_101_cover : covers (badSides Arc8P) (Arc8Q99_101.map Prod.fst) 8 6 [99, 101] = true := by
  decide +kernel

theorem Arc8Q99_101_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_101 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_101 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 101]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_101_ok x hbox 6 [99, 101] Arc8Q99_101_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_102 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 102])

theorem Arc8Q99_102_cover : covers (badSides Arc8P) (Arc8Q99_102.map Prod.fst) 8 6 [99, 102] = true := by
  decide +kernel

theorem Arc8Q99_102_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_102 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_102 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 102]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_102_ok x hbox 6 [99, 102] Arc8Q99_102_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_103 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 103])

theorem Arc8Q99_103_cover : covers (badSides Arc8P) (Arc8Q99_103.map Prod.fst) 8 6 [99, 103] = true := by
  decide +kernel

theorem Arc8Q99_103_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_103 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_103 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 103]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_103_ok x hbox 6 [99, 103] Arc8Q99_103_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
