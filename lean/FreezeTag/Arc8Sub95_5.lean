import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk171
import FreezeTag.Arc8Chunk172

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_40 : List (List Nat × List Tok) := (Arc8E171).filter (fun e => e.1.take 2 == [95, 40])

theorem Arc8Q95_40_cover : covers (badSides Arc8P) (Arc8Q95_40.map Prod.fst) 8 6 [95, 40] = true := by
  decide +kernel

theorem Arc8Q95_40_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_40 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E171_ok, Bool.and_self])

theorem Arc8Part95_40 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 40]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_40_ok x hbox 6 [95, 40] Arc8Q95_40_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_41 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 41])

theorem Arc8Q95_41_cover : covers (badSides Arc8P) (Arc8Q95_41.map Prod.fst) 8 6 [95, 41] = true := by
  decide +kernel

theorem Arc8Q95_41_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_41 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_41 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 41]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_41_ok x hbox 6 [95, 41] Arc8Q95_41_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_42 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 42])

theorem Arc8Q95_42_cover : covers (badSides Arc8P) (Arc8Q95_42.map Prod.fst) 8 6 [95, 42] = true := by
  decide +kernel

theorem Arc8Q95_42_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_42 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_42 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 42]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_42_ok x hbox 6 [95, 42] Arc8Q95_42_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_43 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 43])

theorem Arc8Q95_43_cover : covers (badSides Arc8P) (Arc8Q95_43.map Prod.fst) 8 6 [95, 43] = true := by
  decide +kernel

theorem Arc8Q95_43_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_43 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_43 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 43]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_43_ok x hbox 6 [95, 43] Arc8Q95_43_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_44 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 44])

theorem Arc8Q95_44_cover : covers (badSides Arc8P) (Arc8Q95_44.map Prod.fst) 8 6 [95, 44] = true := by
  decide +kernel

theorem Arc8Q95_44_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_44 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_44 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 44]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_44_ok x hbox 6 [95, 44] Arc8Q95_44_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_45 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 45])

theorem Arc8Q95_45_cover : covers (badSides Arc8P) (Arc8Q95_45.map Prod.fst) 8 6 [95, 45] = true := by
  decide +kernel

theorem Arc8Q95_45_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_45 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_45 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 45]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_45_ok x hbox 6 [95, 45] Arc8Q95_45_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_46 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 46])

theorem Arc8Q95_46_cover : covers (badSides Arc8P) (Arc8Q95_46.map Prod.fst) 8 6 [95, 46] = true := by
  decide +kernel

theorem Arc8Q95_46_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_46 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_46 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 46]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_46_ok x hbox 6 [95, 46] Arc8Q95_46_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_47 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 47])

theorem Arc8Q95_47_cover : covers (badSides Arc8P) (Arc8Q95_47.map Prod.fst) 8 6 [95, 47] = true := by
  decide +kernel

theorem Arc8Q95_47_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_47 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_47 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 47]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_47_ok x hbox 6 [95, 47] Arc8Q95_47_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
