import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk139

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_80 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 80])

theorem Arc8Q94_80_cover : covers (badSides Arc8P) (Arc8Q94_80.map Prod.fst) 8 6 [94, 80] = true := by
  decide +kernel

theorem Arc8Q94_80_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_80 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_80 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 80]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_80_ok x hbox 6 [94, 80] Arc8Q94_80_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_81 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 81])

theorem Arc8Q94_81_cover : covers (badSides Arc8P) (Arc8Q94_81.map Prod.fst) 8 6 [94, 81] = true := by
  decide +kernel

theorem Arc8Q94_81_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_81 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_81 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 81]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_81_ok x hbox 6 [94, 81] Arc8Q94_81_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_82 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 82])

theorem Arc8Q94_82_cover : covers (badSides Arc8P) (Arc8Q94_82.map Prod.fst) 8 6 [94, 82] = true := by
  decide +kernel

theorem Arc8Q94_82_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_82 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_82 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 82]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_82_ok x hbox 6 [94, 82] Arc8Q94_82_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_83 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 83])

theorem Arc8Q94_83_cover : covers (badSides Arc8P) (Arc8Q94_83.map Prod.fst) 8 6 [94, 83] = true := by
  decide +kernel

theorem Arc8Q94_83_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_83 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_83 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 83]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_83_ok x hbox 6 [94, 83] Arc8Q94_83_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_84 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 84])

theorem Arc8Q94_84_cover : covers (badSides Arc8P) (Arc8Q94_84.map Prod.fst) 8 6 [94, 84] = true := by
  decide +kernel

theorem Arc8Q94_84_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_84 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_84 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 84]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_84_ok x hbox 6 [94, 84] Arc8Q94_84_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_85 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 85])

theorem Arc8Q94_85_cover : covers (badSides Arc8P) (Arc8Q94_85.map Prod.fst) 8 6 [94, 85] = true := by
  decide +kernel

theorem Arc8Q94_85_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_85 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_85 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 85]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_85_ok x hbox 6 [94, 85] Arc8Q94_85_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_86 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 86])

theorem Arc8Q94_86_cover : covers (badSides Arc8P) (Arc8Q94_86.map Prod.fst) 8 6 [94, 86] = true := by
  decide +kernel

theorem Arc8Q94_86_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_86 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_86 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 86]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_86_ok x hbox 6 [94, 86] Arc8Q94_86_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_87 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 87])

theorem Arc8Q94_87_cover : covers (badSides Arc8P) (Arc8Q94_87.map Prod.fst) 8 6 [94, 87] = true := by
  decide +kernel

theorem Arc8Q94_87_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_87 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_87 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 87]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_87_ok x hbox 6 [94, 87] Arc8Q94_87_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
