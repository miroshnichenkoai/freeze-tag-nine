import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk282
import FreezeTag.Arc8Chunk283

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_48 : List (List Nat × List Tok) := (Arc8E282).filter (fun e => e.1.take 2 == [107, 48])

theorem Arc8Q107_48_cover : covers (badSides Arc8P) (Arc8Q107_48.map Prod.fst) 8 6 [107, 48] = true := by
  decide +kernel

theorem Arc8Q107_48_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_48 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E282_ok, Bool.and_self])

theorem Arc8Part107_48 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 48]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_48_ok x hbox 6 [107, 48] Arc8Q107_48_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_49 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 49])

theorem Arc8Q107_49_cover : covers (badSides Arc8P) (Arc8Q107_49.map Prod.fst) 8 6 [107, 49] = true := by
  decide +kernel

theorem Arc8Q107_49_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_49 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_49 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 49]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_49_ok x hbox 6 [107, 49] Arc8Q107_49_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_50 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 50])

theorem Arc8Q107_50_cover : covers (badSides Arc8P) (Arc8Q107_50.map Prod.fst) 8 6 [107, 50] = true := by
  decide +kernel

theorem Arc8Q107_50_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_50 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_50 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 50]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_50_ok x hbox 6 [107, 50] Arc8Q107_50_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_51 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 51])

theorem Arc8Q107_51_cover : covers (badSides Arc8P) (Arc8Q107_51.map Prod.fst) 8 6 [107, 51] = true := by
  decide +kernel

theorem Arc8Q107_51_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_51 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_51 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 51]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_51_ok x hbox 6 [107, 51] Arc8Q107_51_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_52 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 52])

theorem Arc8Q107_52_cover : covers (badSides Arc8P) (Arc8Q107_52.map Prod.fst) 8 6 [107, 52] = true := by
  decide +kernel

theorem Arc8Q107_52_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_52 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_52 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 52]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_52_ok x hbox 6 [107, 52] Arc8Q107_52_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_53 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 53])

theorem Arc8Q107_53_cover : covers (badSides Arc8P) (Arc8Q107_53.map Prod.fst) 8 6 [107, 53] = true := by
  decide +kernel

theorem Arc8Q107_53_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_53 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_53 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 53]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_53_ok x hbox 6 [107, 53] Arc8Q107_53_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_54 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 54])

theorem Arc8Q107_54_cover : covers (badSides Arc8P) (Arc8Q107_54.map Prod.fst) 8 6 [107, 54] = true := by
  decide +kernel

theorem Arc8Q107_54_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_54 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_54 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 54]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_54_ok x hbox 6 [107, 54] Arc8Q107_54_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_55 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 55])

theorem Arc8Q107_55_cover : covers (badSides Arc8P) (Arc8Q107_55.map Prod.fst) 8 6 [107, 55] = true := by
  decide +kernel

theorem Arc8Q107_55_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_55 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_55 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 55]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_55_ok x hbox 6 [107, 55] Arc8Q107_55_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
