import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk231

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_64 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 64])

theorem Arc8Q96_64_cover : covers (badSides Arc8P) (Arc8Q96_64.map Prod.fst) 8 6 [96, 64] = true := by
  decide +kernel

theorem Arc8Q96_64_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_64 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_64 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 64]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_64_ok x hbox 6 [96, 64] Arc8Q96_64_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_65 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 65])

theorem Arc8Q96_65_cover : covers (badSides Arc8P) (Arc8Q96_65.map Prod.fst) 8 6 [96, 65] = true := by
  decide +kernel

theorem Arc8Q96_65_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_65 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_65 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 65]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_65_ok x hbox 6 [96, 65] Arc8Q96_65_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_66 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 66])

theorem Arc8Q96_66_cover : covers (badSides Arc8P) (Arc8Q96_66.map Prod.fst) 8 6 [96, 66] = true := by
  decide +kernel

theorem Arc8Q96_66_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_66 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_66 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 66]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_66_ok x hbox 6 [96, 66] Arc8Q96_66_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_67 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 67])

theorem Arc8Q96_67_cover : covers (badSides Arc8P) (Arc8Q96_67.map Prod.fst) 8 6 [96, 67] = true := by
  decide +kernel

theorem Arc8Q96_67_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_67 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_67 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 67]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_67_ok x hbox 6 [96, 67] Arc8Q96_67_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_68 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 68])

theorem Arc8Q96_68_cover : covers (badSides Arc8P) (Arc8Q96_68.map Prod.fst) 8 6 [96, 68] = true := by
  decide +kernel

theorem Arc8Q96_68_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_68 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_68 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 68]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_68_ok x hbox 6 [96, 68] Arc8Q96_68_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_69 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 69])

theorem Arc8Q96_69_cover : covers (badSides Arc8P) (Arc8Q96_69.map Prod.fst) 8 6 [96, 69] = true := by
  decide +kernel

theorem Arc8Q96_69_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_69 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_69 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 69]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_69_ok x hbox 6 [96, 69] Arc8Q96_69_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_70 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 70])

theorem Arc8Q96_70_cover : covers (badSides Arc8P) (Arc8Q96_70.map Prod.fst) 8 6 [96, 70] = true := by
  decide +kernel

theorem Arc8Q96_70_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_70 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_70 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 70]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_70_ok x hbox 6 [96, 70] Arc8Q96_70_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_71 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 71])

theorem Arc8Q96_71_cover : covers (badSides Arc8P) (Arc8Q96_71.map Prod.fst) 8 6 [96, 71] = true := by
  decide +kernel

theorem Arc8Q96_71_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_71 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_71 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 71]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_71_ok x hbox 6 [96, 71] Arc8Q96_71_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
