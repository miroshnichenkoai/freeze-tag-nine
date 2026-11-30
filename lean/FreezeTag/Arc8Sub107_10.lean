import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk297
import FreezeTag.Arc8Chunk298
import FreezeTag.Arc8Chunk299
import FreezeTag.Arc8Chunk300
import FreezeTag.Arc8Chunk301

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_80 : List (List Nat × List Tok) := (Arc8E297 ++ Arc8E298).filter (fun e => e.1.take 2 == [107, 80])

theorem Arc8Q107_80_cover : covers (badSides Arc8P) (Arc8Q107_80.map Prod.fst) 8 6 [107, 80] = true := by
  decide +kernel

theorem Arc8Q107_80_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_80 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E297_ok, Arc8E298_ok, Bool.and_self])

theorem Arc8Part107_80 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 80]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_80_ok x hbox 6 [107, 80] Arc8Q107_80_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_81 : List (List Nat × List Tok) := (Arc8E298 ++ Arc8E299 ++ Arc8E300).filter (fun e => e.1.take 2 == [107, 81])

theorem Arc8Q107_81_cover : covers (badSides Arc8P) (Arc8Q107_81.map Prod.fst) 8 6 [107, 81] = true := by
  decide +kernel

theorem Arc8Q107_81_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_81 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E298_ok, Arc8E299_ok, Arc8E300_ok, Bool.and_self])

theorem Arc8Part107_81 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 81]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_81_ok x hbox 6 [107, 81] Arc8Q107_81_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_82 : List (List Nat × List Tok) := (Arc8E300 ++ Arc8E301).filter (fun e => e.1.take 2 == [107, 82])

theorem Arc8Q107_82_cover : covers (badSides Arc8P) (Arc8Q107_82.map Prod.fst) 8 6 [107, 82] = true := by
  decide +kernel

theorem Arc8Q107_82_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_82 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E300_ok, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_82 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 82]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_82_ok x hbox 6 [107, 82] Arc8Q107_82_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_83 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 83])

theorem Arc8Q107_83_cover : covers (badSides Arc8P) (Arc8Q107_83.map Prod.fst) 8 6 [107, 83] = true := by
  decide +kernel

theorem Arc8Q107_83_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_83 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_83 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 83]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_83_ok x hbox 6 [107, 83] Arc8Q107_83_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_84 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 84])

theorem Arc8Q107_84_cover : covers (badSides Arc8P) (Arc8Q107_84.map Prod.fst) 8 6 [107, 84] = true := by
  decide +kernel

theorem Arc8Q107_84_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_84 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_84 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 84]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_84_ok x hbox 6 [107, 84] Arc8Q107_84_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_85 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 85])

theorem Arc8Q107_85_cover : covers (badSides Arc8P) (Arc8Q107_85.map Prod.fst) 8 6 [107, 85] = true := by
  decide +kernel

theorem Arc8Q107_85_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_85 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_85 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 85]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_85_ok x hbox 6 [107, 85] Arc8Q107_85_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_86 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 86])

theorem Arc8Q107_86_cover : covers (badSides Arc8P) (Arc8Q107_86.map Prod.fst) 8 6 [107, 86] = true := by
  decide +kernel

theorem Arc8Q107_86_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_86 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_86 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 86]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_86_ok x hbox 6 [107, 86] Arc8Q107_86_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_87 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 87])

theorem Arc8Q107_87_cover : covers (badSides Arc8P) (Arc8Q107_87.map Prod.fst) 8 6 [107, 87] = true := by
  decide +kernel

theorem Arc8Q107_87_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_87 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_87 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 87]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_87_ok x hbox 6 [107, 87] Arc8Q107_87_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
