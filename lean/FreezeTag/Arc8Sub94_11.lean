import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk139

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_88 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 88])

theorem Arc8Q94_88_cover : covers (badSides Arc8P) (Arc8Q94_88.map Prod.fst) 8 6 [94, 88] = true := by
  decide +kernel

theorem Arc8Q94_88_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_88 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_88 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 88]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_88_ok x hbox 6 [94, 88] Arc8Q94_88_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_89 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 89])

theorem Arc8Q94_89_cover : covers (badSides Arc8P) (Arc8Q94_89.map Prod.fst) 8 6 [94, 89] = true := by
  decide +kernel

theorem Arc8Q94_89_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_89 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_89 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 89]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_89_ok x hbox 6 [94, 89] Arc8Q94_89_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_90 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 90])

theorem Arc8Q94_90_cover : covers (badSides Arc8P) (Arc8Q94_90.map Prod.fst) 8 6 [94, 90] = true := by
  decide +kernel

theorem Arc8Q94_90_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_90 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_90 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 90]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_90_ok x hbox 6 [94, 90] Arc8Q94_90_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_91 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 91])

theorem Arc8Q94_91_cover : covers (badSides Arc8P) (Arc8Q94_91.map Prod.fst) 8 6 [94, 91] = true := by
  decide +kernel

theorem Arc8Q94_91_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_91 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_91 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 91]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_91_ok x hbox 6 [94, 91] Arc8Q94_91_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_92 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 92])

theorem Arc8Q94_92_cover : covers (badSides Arc8P) (Arc8Q94_92.map Prod.fst) 8 6 [94, 92] = true := by
  decide +kernel

theorem Arc8Q94_92_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_92 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_92 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 92]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_92_ok x hbox 6 [94, 92] Arc8Q94_92_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_93 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 93])

theorem Arc8Q94_93_cover : covers (badSides Arc8P) (Arc8Q94_93.map Prod.fst) 8 6 [94, 93] = true := by
  decide +kernel

theorem Arc8Q94_93_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_93 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_93 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 93]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_93_ok x hbox 6 [94, 93] Arc8Q94_93_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_94 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 94])

theorem Arc8Q94_94_cover : covers (badSides Arc8P) (Arc8Q94_94.map Prod.fst) 8 6 [94, 94] = true := by
  decide +kernel

theorem Arc8Q94_94_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_94 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_94 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 94]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_94_ok x hbox 6 [94, 94] Arc8Q94_94_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_95 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 95])

theorem Arc8Q94_95_cover : covers (badSides Arc8P) (Arc8Q94_95.map Prod.fst) 8 6 [94, 95] = true := by
  decide +kernel

theorem Arc8Q94_95_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_95 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_95 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 95]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_95_ok x hbox 6 [94, 95] Arc8Q94_95_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
