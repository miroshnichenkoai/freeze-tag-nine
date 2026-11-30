import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk186

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_64 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 64])

theorem Arc8Q95_64_cover : covers (badSides Arc8P) (Arc8Q95_64.map Prod.fst) 8 6 [95, 64] = true := by
  decide +kernel

theorem Arc8Q95_64_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_64 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_64 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 64]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_64_ok x hbox 6 [95, 64] Arc8Q95_64_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_65 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 65])

theorem Arc8Q95_65_cover : covers (badSides Arc8P) (Arc8Q95_65.map Prod.fst) 8 6 [95, 65] = true := by
  decide +kernel

theorem Arc8Q95_65_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_65 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_65 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 65]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_65_ok x hbox 6 [95, 65] Arc8Q95_65_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_66 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 66])

theorem Arc8Q95_66_cover : covers (badSides Arc8P) (Arc8Q95_66.map Prod.fst) 8 6 [95, 66] = true := by
  decide +kernel

theorem Arc8Q95_66_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_66 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_66 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 66]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_66_ok x hbox 6 [95, 66] Arc8Q95_66_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_67 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 67])

theorem Arc8Q95_67_cover : covers (badSides Arc8P) (Arc8Q95_67.map Prod.fst) 8 6 [95, 67] = true := by
  decide +kernel

theorem Arc8Q95_67_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_67 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_67 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 67]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_67_ok x hbox 6 [95, 67] Arc8Q95_67_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_68 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 68])

theorem Arc8Q95_68_cover : covers (badSides Arc8P) (Arc8Q95_68.map Prod.fst) 8 6 [95, 68] = true := by
  decide +kernel

theorem Arc8Q95_68_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_68 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_68 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 68]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_68_ok x hbox 6 [95, 68] Arc8Q95_68_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_69 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 69])

theorem Arc8Q95_69_cover : covers (badSides Arc8P) (Arc8Q95_69.map Prod.fst) 8 6 [95, 69] = true := by
  decide +kernel

theorem Arc8Q95_69_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_69 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_69 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 69]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_69_ok x hbox 6 [95, 69] Arc8Q95_69_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_70 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 70])

theorem Arc8Q95_70_cover : covers (badSides Arc8P) (Arc8Q95_70.map Prod.fst) 8 6 [95, 70] = true := by
  decide +kernel

theorem Arc8Q95_70_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_70 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_70 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 70]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_70_ok x hbox 6 [95, 70] Arc8Q95_70_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_71 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 71])

theorem Arc8Q95_71_cover : covers (badSides Arc8P) (Arc8Q95_71.map Prod.fst) 8 6 [95, 71] = true := by
  decide +kernel

theorem Arc8Q95_71_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_71 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_71 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 71]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_71_ok x hbox 6 [95, 71] Arc8Q95_71_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
