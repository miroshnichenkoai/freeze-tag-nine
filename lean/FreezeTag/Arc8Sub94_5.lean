import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk127
import FreezeTag.Arc8Chunk128

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_40 : List (List Nat × List Tok) := (Arc8E127).filter (fun e => e.1.take 2 == [94, 40])

theorem Arc8Q94_40_cover : covers (badSides Arc8P) (Arc8Q94_40.map Prod.fst) 8 6 [94, 40] = true := by
  decide +kernel

theorem Arc8Q94_40_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_40 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E127_ok, Bool.and_self])

theorem Arc8Part94_40 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 40]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_40_ok x hbox 6 [94, 40] Arc8Q94_40_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_41 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 41])

theorem Arc8Q94_41_cover : covers (badSides Arc8P) (Arc8Q94_41.map Prod.fst) 8 6 [94, 41] = true := by
  decide +kernel

theorem Arc8Q94_41_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_41 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_41 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 41]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_41_ok x hbox 6 [94, 41] Arc8Q94_41_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_42 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 42])

theorem Arc8Q94_42_cover : covers (badSides Arc8P) (Arc8Q94_42.map Prod.fst) 8 6 [94, 42] = true := by
  decide +kernel

theorem Arc8Q94_42_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_42 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_42 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 42]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_42_ok x hbox 6 [94, 42] Arc8Q94_42_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_43 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 43])

theorem Arc8Q94_43_cover : covers (badSides Arc8P) (Arc8Q94_43.map Prod.fst) 8 6 [94, 43] = true := by
  decide +kernel

theorem Arc8Q94_43_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_43 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_43 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 43]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_43_ok x hbox 6 [94, 43] Arc8Q94_43_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_44 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 44])

theorem Arc8Q94_44_cover : covers (badSides Arc8P) (Arc8Q94_44.map Prod.fst) 8 6 [94, 44] = true := by
  decide +kernel

theorem Arc8Q94_44_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_44 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_44 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 44]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_44_ok x hbox 6 [94, 44] Arc8Q94_44_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_45 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 45])

theorem Arc8Q94_45_cover : covers (badSides Arc8P) (Arc8Q94_45.map Prod.fst) 8 6 [94, 45] = true := by
  decide +kernel

theorem Arc8Q94_45_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_45 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_45 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 45]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_45_ok x hbox 6 [94, 45] Arc8Q94_45_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_46 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 46])

theorem Arc8Q94_46_cover : covers (badSides Arc8P) (Arc8Q94_46.map Prod.fst) 8 6 [94, 46] = true := by
  decide +kernel

theorem Arc8Q94_46_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_46 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_46 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 46]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_46_ok x hbox 6 [94, 46] Arc8Q94_46_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_47 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 47])

theorem Arc8Q94_47_cover : covers (badSides Arc8P) (Arc8Q94_47.map Prod.fst) 8 6 [94, 47] = true := by
  decide +kernel

theorem Arc8Q94_47_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_47 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_47 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 47]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_47_ok x hbox 6 [94, 47] Arc8Q94_47_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
