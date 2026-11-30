import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk237

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_80 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 80])

theorem Arc8Q96_80_cover : covers (badSides Arc8P) (Arc8Q96_80.map Prod.fst) 8 6 [96, 80] = true := by
  decide +kernel

theorem Arc8Q96_80_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_80 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_80 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 80]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_80_ok x hbox 6 [96, 80] Arc8Q96_80_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_81 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 81])

theorem Arc8Q96_81_cover : covers (badSides Arc8P) (Arc8Q96_81.map Prod.fst) 8 6 [96, 81] = true := by
  decide +kernel

theorem Arc8Q96_81_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_81 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_81 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 81]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_81_ok x hbox 6 [96, 81] Arc8Q96_81_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_82 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 82])

theorem Arc8Q96_82_cover : covers (badSides Arc8P) (Arc8Q96_82.map Prod.fst) 8 6 [96, 82] = true := by
  decide +kernel

theorem Arc8Q96_82_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_82 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_82 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 82]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_82_ok x hbox 6 [96, 82] Arc8Q96_82_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_83 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 83])

theorem Arc8Q96_83_cover : covers (badSides Arc8P) (Arc8Q96_83.map Prod.fst) 8 6 [96, 83] = true := by
  decide +kernel

theorem Arc8Q96_83_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_83 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_83 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 83]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_83_ok x hbox 6 [96, 83] Arc8Q96_83_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_84 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 84])

theorem Arc8Q96_84_cover : covers (badSides Arc8P) (Arc8Q96_84.map Prod.fst) 8 6 [96, 84] = true := by
  decide +kernel

theorem Arc8Q96_84_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_84 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_84 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 84]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_84_ok x hbox 6 [96, 84] Arc8Q96_84_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_85 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 85])

theorem Arc8Q96_85_cover : covers (badSides Arc8P) (Arc8Q96_85.map Prod.fst) 8 6 [96, 85] = true := by
  decide +kernel

theorem Arc8Q96_85_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_85 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_85 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 85]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_85_ok x hbox 6 [96, 85] Arc8Q96_85_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_86 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 86])

theorem Arc8Q96_86_cover : covers (badSides Arc8P) (Arc8Q96_86.map Prod.fst) 8 6 [96, 86] = true := by
  decide +kernel

theorem Arc8Q96_86_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_86 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_86 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 86]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_86_ok x hbox 6 [96, 86] Arc8Q96_86_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_87 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 87])

theorem Arc8Q96_87_cover : covers (badSides Arc8P) (Arc8Q96_87.map Prod.fst) 8 6 [96, 87] = true := by
  decide +kernel

theorem Arc8Q96_87_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_87 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_87 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 87]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_87_ok x hbox 6 [96, 87] Arc8Q96_87_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
