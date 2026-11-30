import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk213

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_88 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 88])

theorem Arc8Q95_88_cover : covers (badSides Arc8P) (Arc8Q95_88.map Prod.fst) 8 6 [95, 88] = true := by
  decide +kernel

theorem Arc8Q95_88_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_88 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_88 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 88]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_88_ok x hbox 6 [95, 88] Arc8Q95_88_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_89 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 89])

theorem Arc8Q95_89_cover : covers (badSides Arc8P) (Arc8Q95_89.map Prod.fst) 8 6 [95, 89] = true := by
  decide +kernel

theorem Arc8Q95_89_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_89 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_89 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 89]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_89_ok x hbox 6 [95, 89] Arc8Q95_89_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_90 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 90])

theorem Arc8Q95_90_cover : covers (badSides Arc8P) (Arc8Q95_90.map Prod.fst) 8 6 [95, 90] = true := by
  decide +kernel

theorem Arc8Q95_90_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_90 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_90 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 90]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_90_ok x hbox 6 [95, 90] Arc8Q95_90_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_91 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 91])

theorem Arc8Q95_91_cover : covers (badSides Arc8P) (Arc8Q95_91.map Prod.fst) 8 6 [95, 91] = true := by
  decide +kernel

theorem Arc8Q95_91_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_91 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_91 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 91]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_91_ok x hbox 6 [95, 91] Arc8Q95_91_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_92 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 92])

theorem Arc8Q95_92_cover : covers (badSides Arc8P) (Arc8Q95_92.map Prod.fst) 8 6 [95, 92] = true := by
  decide +kernel

theorem Arc8Q95_92_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_92 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_92 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 92]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_92_ok x hbox 6 [95, 92] Arc8Q95_92_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_93 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 93])

theorem Arc8Q95_93_cover : covers (badSides Arc8P) (Arc8Q95_93.map Prod.fst) 8 6 [95, 93] = true := by
  decide +kernel

theorem Arc8Q95_93_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_93 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_93 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 93]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_93_ok x hbox 6 [95, 93] Arc8Q95_93_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_94 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 94])

theorem Arc8Q95_94_cover : covers (badSides Arc8P) (Arc8Q95_94.map Prod.fst) 8 6 [95, 94] = true := by
  decide +kernel

theorem Arc8Q95_94_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_94 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_94 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 94]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_94_ok x hbox 6 [95, 94] Arc8Q95_94_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_95 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 95])

theorem Arc8Q95_95_cover : covers (badSides Arc8P) (Arc8Q95_95.map Prod.fst) 8 6 [95, 95] = true := by
  decide +kernel

theorem Arc8Q95_95_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_95 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_95 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 95]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_95_ok x hbox 6 [95, 95] Arc8Q95_95_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
