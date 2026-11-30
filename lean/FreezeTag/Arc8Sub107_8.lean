import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk291
import FreezeTag.Arc8Chunk292

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_64 : List (List Nat × List Tok) := (Arc8E291 ++ Arc8E292).filter (fun e => e.1.take 2 == [107, 64])

theorem Arc8Q107_64_cover : covers (badSides Arc8P) (Arc8Q107_64.map Prod.fst) 8 6 [107, 64] = true := by
  decide +kernel

theorem Arc8Q107_64_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_64 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E291_ok, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_64 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 64]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_64_ok x hbox 6 [107, 64] Arc8Q107_64_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_65 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 65])

theorem Arc8Q107_65_cover : covers (badSides Arc8P) (Arc8Q107_65.map Prod.fst) 8 6 [107, 65] = true := by
  decide +kernel

theorem Arc8Q107_65_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_65 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_65 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 65]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_65_ok x hbox 6 [107, 65] Arc8Q107_65_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_66 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 66])

theorem Arc8Q107_66_cover : covers (badSides Arc8P) (Arc8Q107_66.map Prod.fst) 8 6 [107, 66] = true := by
  decide +kernel

theorem Arc8Q107_66_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_66 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_66 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 66]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_66_ok x hbox 6 [107, 66] Arc8Q107_66_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_67 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 67])

theorem Arc8Q107_67_cover : covers (badSides Arc8P) (Arc8Q107_67.map Prod.fst) 8 6 [107, 67] = true := by
  decide +kernel

theorem Arc8Q107_67_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_67 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_67 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 67]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_67_ok x hbox 6 [107, 67] Arc8Q107_67_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_68 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 68])

theorem Arc8Q107_68_cover : covers (badSides Arc8P) (Arc8Q107_68.map Prod.fst) 8 6 [107, 68] = true := by
  decide +kernel

theorem Arc8Q107_68_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_68 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_68 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 68]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_68_ok x hbox 6 [107, 68] Arc8Q107_68_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_69 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 69])

theorem Arc8Q107_69_cover : covers (badSides Arc8P) (Arc8Q107_69.map Prod.fst) 8 6 [107, 69] = true := by
  decide +kernel

theorem Arc8Q107_69_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_69 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_69 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 69]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_69_ok x hbox 6 [107, 69] Arc8Q107_69_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_70 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 70])

theorem Arc8Q107_70_cover : covers (badSides Arc8P) (Arc8Q107_70.map Prod.fst) 8 6 [107, 70] = true := by
  decide +kernel

theorem Arc8Q107_70_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_70 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_70 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 70]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_70_ok x hbox 6 [107, 70] Arc8Q107_70_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_71 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 71])

theorem Arc8Q107_71_cover : covers (badSides Arc8P) (Arc8Q107_71.map Prod.fst) 8 6 [107, 71] = true := by
  decide +kernel

theorem Arc8Q107_71_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_71 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_71 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 71]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_71_ok x hbox 6 [107, 71] Arc8Q107_71_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
