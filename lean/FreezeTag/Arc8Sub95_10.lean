import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk213

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_80 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 80])

theorem Arc8Q95_80_cover : covers (badSides Arc8P) (Arc8Q95_80.map Prod.fst) 8 6 [95, 80] = true := by
  decide +kernel

theorem Arc8Q95_80_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_80 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_80 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 80]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_80_ok x hbox 6 [95, 80] Arc8Q95_80_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_81 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 81])

theorem Arc8Q95_81_cover : covers (badSides Arc8P) (Arc8Q95_81.map Prod.fst) 8 6 [95, 81] = true := by
  decide +kernel

theorem Arc8Q95_81_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_81 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_81 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 81]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_81_ok x hbox 6 [95, 81] Arc8Q95_81_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_82 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 82])

theorem Arc8Q95_82_cover : covers (badSides Arc8P) (Arc8Q95_82.map Prod.fst) 8 6 [95, 82] = true := by
  decide +kernel

theorem Arc8Q95_82_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_82 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_82 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 82]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_82_ok x hbox 6 [95, 82] Arc8Q95_82_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_83 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 83])

theorem Arc8Q95_83_cover : covers (badSides Arc8P) (Arc8Q95_83.map Prod.fst) 8 6 [95, 83] = true := by
  decide +kernel

theorem Arc8Q95_83_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_83 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_83 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 83]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_83_ok x hbox 6 [95, 83] Arc8Q95_83_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_84 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 84])

theorem Arc8Q95_84_cover : covers (badSides Arc8P) (Arc8Q95_84.map Prod.fst) 8 6 [95, 84] = true := by
  decide +kernel

theorem Arc8Q95_84_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_84 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_84 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 84]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_84_ok x hbox 6 [95, 84] Arc8Q95_84_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_85 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 85])

theorem Arc8Q95_85_cover : covers (badSides Arc8P) (Arc8Q95_85.map Prod.fst) 8 6 [95, 85] = true := by
  decide +kernel

theorem Arc8Q95_85_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_85 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_85 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 85]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_85_ok x hbox 6 [95, 85] Arc8Q95_85_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_86 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 86])

theorem Arc8Q95_86_cover : covers (badSides Arc8P) (Arc8Q95_86.map Prod.fst) 8 6 [95, 86] = true := by
  decide +kernel

theorem Arc8Q95_86_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_86 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_86 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 86]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_86_ok x hbox 6 [95, 86] Arc8Q95_86_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_87 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 87])

theorem Arc8Q95_87_cover : covers (badSides Arc8P) (Arc8Q95_87.map Prod.fst) 8 6 [95, 87] = true := by
  decide +kernel

theorem Arc8Q95_87_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_87 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_87 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 87]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_87_ok x hbox 6 [95, 87] Arc8Q95_87_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
