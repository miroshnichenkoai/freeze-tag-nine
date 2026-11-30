import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk237

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_88 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 88])

theorem Arc8Q96_88_cover : covers (badSides Arc8P) (Arc8Q96_88.map Prod.fst) 8 6 [96, 88] = true := by
  decide +kernel

theorem Arc8Q96_88_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_88 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_88 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 88]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_88_ok x hbox 6 [96, 88] Arc8Q96_88_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_89 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 89])

theorem Arc8Q96_89_cover : covers (badSides Arc8P) (Arc8Q96_89.map Prod.fst) 8 6 [96, 89] = true := by
  decide +kernel

theorem Arc8Q96_89_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_89 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_89 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 89]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_89_ok x hbox 6 [96, 89] Arc8Q96_89_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_90 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 90])

theorem Arc8Q96_90_cover : covers (badSides Arc8P) (Arc8Q96_90.map Prod.fst) 8 6 [96, 90] = true := by
  decide +kernel

theorem Arc8Q96_90_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_90 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_90 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 90]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_90_ok x hbox 6 [96, 90] Arc8Q96_90_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_91 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 91])

theorem Arc8Q96_91_cover : covers (badSides Arc8P) (Arc8Q96_91.map Prod.fst) 8 6 [96, 91] = true := by
  decide +kernel

theorem Arc8Q96_91_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_91 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_91 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 91]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_91_ok x hbox 6 [96, 91] Arc8Q96_91_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_92 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 92])

theorem Arc8Q96_92_cover : covers (badSides Arc8P) (Arc8Q96_92.map Prod.fst) 8 6 [96, 92] = true := by
  decide +kernel

theorem Arc8Q96_92_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_92 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_92 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 92]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_92_ok x hbox 6 [96, 92] Arc8Q96_92_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_93 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 93])

theorem Arc8Q96_93_cover : covers (badSides Arc8P) (Arc8Q96_93.map Prod.fst) 8 6 [96, 93] = true := by
  decide +kernel

theorem Arc8Q96_93_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_93 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_93 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 93]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_93_ok x hbox 6 [96, 93] Arc8Q96_93_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_94 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 94])

theorem Arc8Q96_94_cover : covers (badSides Arc8P) (Arc8Q96_94.map Prod.fst) 8 6 [96, 94] = true := by
  decide +kernel

theorem Arc8Q96_94_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_94 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_94 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 94]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_94_ok x hbox 6 [96, 94] Arc8Q96_94_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_95 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 95])

theorem Arc8Q96_95_cover : covers (badSides Arc8P) (Arc8Q96_95.map Prod.fst) 8 6 [96, 95] = true := by
  decide +kernel

theorem Arc8Q96_95_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_95 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_95 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 95]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_95_ok x hbox 6 [96, 95] Arc8Q96_95_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
