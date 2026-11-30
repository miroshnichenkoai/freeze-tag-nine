import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk260

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_88 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 88])

theorem Arc8Q99_88_cover : covers (badSides Arc8P) (Arc8Q99_88.map Prod.fst) 8 6 [99, 88] = true := by
  decide +kernel

theorem Arc8Q99_88_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_88 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_88 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 88]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_88_ok x hbox 6 [99, 88] Arc8Q99_88_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_89 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 89])

theorem Arc8Q99_89_cover : covers (badSides Arc8P) (Arc8Q99_89.map Prod.fst) 8 6 [99, 89] = true := by
  decide +kernel

theorem Arc8Q99_89_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_89 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_89 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 89]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_89_ok x hbox 6 [99, 89] Arc8Q99_89_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_90 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 90])

theorem Arc8Q99_90_cover : covers (badSides Arc8P) (Arc8Q99_90.map Prod.fst) 8 6 [99, 90] = true := by
  decide +kernel

theorem Arc8Q99_90_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_90 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_90 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 90]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_90_ok x hbox 6 [99, 90] Arc8Q99_90_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_91 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 91])

theorem Arc8Q99_91_cover : covers (badSides Arc8P) (Arc8Q99_91.map Prod.fst) 8 6 [99, 91] = true := by
  decide +kernel

theorem Arc8Q99_91_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_91 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_91 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 91]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_91_ok x hbox 6 [99, 91] Arc8Q99_91_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_92 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 92])

theorem Arc8Q99_92_cover : covers (badSides Arc8P) (Arc8Q99_92.map Prod.fst) 8 6 [99, 92] = true := by
  decide +kernel

theorem Arc8Q99_92_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_92 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_92 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 92]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_92_ok x hbox 6 [99, 92] Arc8Q99_92_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_93 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 93])

theorem Arc8Q99_93_cover : covers (badSides Arc8P) (Arc8Q99_93.map Prod.fst) 8 6 [99, 93] = true := by
  decide +kernel

theorem Arc8Q99_93_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_93 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_93 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 93]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_93_ok x hbox 6 [99, 93] Arc8Q99_93_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_94 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 94])

theorem Arc8Q99_94_cover : covers (badSides Arc8P) (Arc8Q99_94.map Prod.fst) 8 6 [99, 94] = true := by
  decide +kernel

theorem Arc8Q99_94_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_94 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_94 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 94]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_94_ok x hbox 6 [99, 94] Arc8Q99_94_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_95 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 95])

theorem Arc8Q99_95_cover : covers (badSides Arc8P) (Arc8Q99_95.map Prod.fst) 8 6 [99, 95] = true := by
  decide +kernel

theorem Arc8Q99_95_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_95 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_95 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 95]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_95_ok x hbox 6 [99, 95] Arc8Q99_95_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
