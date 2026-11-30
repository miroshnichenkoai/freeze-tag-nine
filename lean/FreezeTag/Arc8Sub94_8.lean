import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk133

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_64 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 64])

theorem Arc8Q94_64_cover : covers (badSides Arc8P) (Arc8Q94_64.map Prod.fst) 8 6 [94, 64] = true := by
  decide +kernel

theorem Arc8Q94_64_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_64 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_64 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 64]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_64_ok x hbox 6 [94, 64] Arc8Q94_64_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_65 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 65])

theorem Arc8Q94_65_cover : covers (badSides Arc8P) (Arc8Q94_65.map Prod.fst) 8 6 [94, 65] = true := by
  decide +kernel

theorem Arc8Q94_65_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_65 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_65 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 65]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_65_ok x hbox 6 [94, 65] Arc8Q94_65_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_66 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 66])

theorem Arc8Q94_66_cover : covers (badSides Arc8P) (Arc8Q94_66.map Prod.fst) 8 6 [94, 66] = true := by
  decide +kernel

theorem Arc8Q94_66_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_66 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_66 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 66]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_66_ok x hbox 6 [94, 66] Arc8Q94_66_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_67 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 67])

theorem Arc8Q94_67_cover : covers (badSides Arc8P) (Arc8Q94_67.map Prod.fst) 8 6 [94, 67] = true := by
  decide +kernel

theorem Arc8Q94_67_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_67 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_67 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 67]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_67_ok x hbox 6 [94, 67] Arc8Q94_67_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_68 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 68])

theorem Arc8Q94_68_cover : covers (badSides Arc8P) (Arc8Q94_68.map Prod.fst) 8 6 [94, 68] = true := by
  decide +kernel

theorem Arc8Q94_68_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_68 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_68 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 68]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_68_ok x hbox 6 [94, 68] Arc8Q94_68_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_69 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 69])

theorem Arc8Q94_69_cover : covers (badSides Arc8P) (Arc8Q94_69.map Prod.fst) 8 6 [94, 69] = true := by
  decide +kernel

theorem Arc8Q94_69_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_69 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_69 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 69]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_69_ok x hbox 6 [94, 69] Arc8Q94_69_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_70 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 70])

theorem Arc8Q94_70_cover : covers (badSides Arc8P) (Arc8Q94_70.map Prod.fst) 8 6 [94, 70] = true := by
  decide +kernel

theorem Arc8Q94_70_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_70 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_70 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 70]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_70_ok x hbox 6 [94, 70] Arc8Q94_70_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_71 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 71])

theorem Arc8Q94_71_cover : covers (badSides Arc8P) (Arc8Q94_71.map Prod.fst) 8 6 [94, 71] = true := by
  decide +kernel

theorem Arc8Q94_71_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_71 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_71 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 71]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_71_ok x hbox 6 [94, 71] Arc8Q94_71_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
