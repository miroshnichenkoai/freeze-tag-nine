import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk256

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_64 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 64])

theorem Arc8Q99_64_cover : covers (badSides Arc8P) (Arc8Q99_64.map Prod.fst) 8 6 [99, 64] = true := by
  decide +kernel

theorem Arc8Q99_64_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_64 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_64 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 64]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_64_ok x hbox 6 [99, 64] Arc8Q99_64_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_65 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 65])

theorem Arc8Q99_65_cover : covers (badSides Arc8P) (Arc8Q99_65.map Prod.fst) 8 6 [99, 65] = true := by
  decide +kernel

theorem Arc8Q99_65_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_65 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_65 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 65]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_65_ok x hbox 6 [99, 65] Arc8Q99_65_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_66 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 66])

theorem Arc8Q99_66_cover : covers (badSides Arc8P) (Arc8Q99_66.map Prod.fst) 8 6 [99, 66] = true := by
  decide +kernel

theorem Arc8Q99_66_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_66 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_66 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 66]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_66_ok x hbox 6 [99, 66] Arc8Q99_66_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_67 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 67])

theorem Arc8Q99_67_cover : covers (badSides Arc8P) (Arc8Q99_67.map Prod.fst) 8 6 [99, 67] = true := by
  decide +kernel

theorem Arc8Q99_67_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_67 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_67 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 67]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_67_ok x hbox 6 [99, 67] Arc8Q99_67_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_68 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 68])

theorem Arc8Q99_68_cover : covers (badSides Arc8P) (Arc8Q99_68.map Prod.fst) 8 6 [99, 68] = true := by
  decide +kernel

theorem Arc8Q99_68_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_68 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_68 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 68]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_68_ok x hbox 6 [99, 68] Arc8Q99_68_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_69 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 69])

theorem Arc8Q99_69_cover : covers (badSides Arc8P) (Arc8Q99_69.map Prod.fst) 8 6 [99, 69] = true := by
  decide +kernel

theorem Arc8Q99_69_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_69 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_69 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 69]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_69_ok x hbox 6 [99, 69] Arc8Q99_69_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_70 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 70])

theorem Arc8Q99_70_cover : covers (badSides Arc8P) (Arc8Q99_70.map Prod.fst) 8 6 [99, 70] = true := by
  decide +kernel

theorem Arc8Q99_70_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_70 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_70 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 70]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_70_ok x hbox 6 [99, 70] Arc8Q99_70_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_71 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 71])

theorem Arc8Q99_71_cover : covers (badSides Arc8P) (Arc8Q99_71.map Prod.fst) 8 6 [99, 71] = true := by
  decide +kernel

theorem Arc8Q99_71_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_71 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_71 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 71]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_71_ok x hbox 6 [99, 71] Arc8Q99_71_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
