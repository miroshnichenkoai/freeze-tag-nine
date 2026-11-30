import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk281
import FreezeTag.Arc8Chunk282

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_40 : List (List Nat × List Tok) := (Arc8E281).filter (fun e => e.1.take 2 == [107, 40])

theorem Arc8Q107_40_cover : covers (badSides Arc8P) (Arc8Q107_40.map Prod.fst) 8 6 [107, 40] = true := by
  decide +kernel

theorem Arc8Q107_40_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_40 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E281_ok, Bool.and_self])

theorem Arc8Part107_40 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 40]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_40_ok x hbox 6 [107, 40] Arc8Q107_40_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_41 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 41])

theorem Arc8Q107_41_cover : covers (badSides Arc8P) (Arc8Q107_41.map Prod.fst) 8 6 [107, 41] = true := by
  decide +kernel

theorem Arc8Q107_41_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_41 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_41 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 41]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_41_ok x hbox 6 [107, 41] Arc8Q107_41_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_42 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 42])

theorem Arc8Q107_42_cover : covers (badSides Arc8P) (Arc8Q107_42.map Prod.fst) 8 6 [107, 42] = true := by
  decide +kernel

theorem Arc8Q107_42_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_42 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_42 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 42]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_42_ok x hbox 6 [107, 42] Arc8Q107_42_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_43 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 43])

theorem Arc8Q107_43_cover : covers (badSides Arc8P) (Arc8Q107_43.map Prod.fst) 8 6 [107, 43] = true := by
  decide +kernel

theorem Arc8Q107_43_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_43 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_43 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 43]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_43_ok x hbox 6 [107, 43] Arc8Q107_43_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_44 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 44])

theorem Arc8Q107_44_cover : covers (badSides Arc8P) (Arc8Q107_44.map Prod.fst) 8 6 [107, 44] = true := by
  decide +kernel

theorem Arc8Q107_44_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_44 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_44 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 44]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_44_ok x hbox 6 [107, 44] Arc8Q107_44_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_45 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 45])

theorem Arc8Q107_45_cover : covers (badSides Arc8P) (Arc8Q107_45.map Prod.fst) 8 6 [107, 45] = true := by
  decide +kernel

theorem Arc8Q107_45_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_45 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_45 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 45]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_45_ok x hbox 6 [107, 45] Arc8Q107_45_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_46 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 46])

theorem Arc8Q107_46_cover : covers (badSides Arc8P) (Arc8Q107_46.map Prod.fst) 8 6 [107, 46] = true := by
  decide +kernel

theorem Arc8Q107_46_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_46 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_46 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 46]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_46_ok x hbox 6 [107, 46] Arc8Q107_46_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_47 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 47])

theorem Arc8Q107_47_cover : covers (badSides Arc8P) (Arc8Q107_47.map Prod.fst) 8 6 [107, 47] = true := by
  decide +kernel

theorem Arc8Q107_47_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_47 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_47 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 47]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_47_ok x hbox 6 [107, 47] Arc8Q107_47_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
