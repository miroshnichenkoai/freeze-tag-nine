import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk225
import FreezeTag.Arc8Chunk226

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_40 : List (List Nat × List Tok) := (Arc8E225).filter (fun e => e.1.take 2 == [96, 40])

theorem Arc8Q96_40_cover : covers (badSides Arc8P) (Arc8Q96_40.map Prod.fst) 8 6 [96, 40] = true := by
  decide +kernel

theorem Arc8Q96_40_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_40 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E225_ok, Bool.and_self])

theorem Arc8Part96_40 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 40]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_40_ok x hbox 6 [96, 40] Arc8Q96_40_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_41 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 41])

theorem Arc8Q96_41_cover : covers (badSides Arc8P) (Arc8Q96_41.map Prod.fst) 8 6 [96, 41] = true := by
  decide +kernel

theorem Arc8Q96_41_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_41 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_41 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 41]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_41_ok x hbox 6 [96, 41] Arc8Q96_41_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_42 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 42])

theorem Arc8Q96_42_cover : covers (badSides Arc8P) (Arc8Q96_42.map Prod.fst) 8 6 [96, 42] = true := by
  decide +kernel

theorem Arc8Q96_42_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_42 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_42 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 42]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_42_ok x hbox 6 [96, 42] Arc8Q96_42_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_43 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 43])

theorem Arc8Q96_43_cover : covers (badSides Arc8P) (Arc8Q96_43.map Prod.fst) 8 6 [96, 43] = true := by
  decide +kernel

theorem Arc8Q96_43_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_43 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_43 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 43]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_43_ok x hbox 6 [96, 43] Arc8Q96_43_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_44 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 44])

theorem Arc8Q96_44_cover : covers (badSides Arc8P) (Arc8Q96_44.map Prod.fst) 8 6 [96, 44] = true := by
  decide +kernel

theorem Arc8Q96_44_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_44 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_44 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 44]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_44_ok x hbox 6 [96, 44] Arc8Q96_44_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_45 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 45])

theorem Arc8Q96_45_cover : covers (badSides Arc8P) (Arc8Q96_45.map Prod.fst) 8 6 [96, 45] = true := by
  decide +kernel

theorem Arc8Q96_45_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_45 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_45 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 45]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_45_ok x hbox 6 [96, 45] Arc8Q96_45_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_46 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 46])

theorem Arc8Q96_46_cover : covers (badSides Arc8P) (Arc8Q96_46.map Prod.fst) 8 6 [96, 46] = true := by
  decide +kernel

theorem Arc8Q96_46_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_46 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_46 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 46]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_46_ok x hbox 6 [96, 46] Arc8Q96_46_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_47 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 47])

theorem Arc8Q96_47_cover : covers (badSides Arc8P) (Arc8Q96_47.map Prod.fst) 8 6 [96, 47] = true := by
  decide +kernel

theorem Arc8Q96_47_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_47 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_47 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 47]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_47_ok x hbox 6 [96, 47] Arc8Q96_47_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
