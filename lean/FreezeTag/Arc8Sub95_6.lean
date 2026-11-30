import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk172
import FreezeTag.Arc8Chunk173

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_48 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 48])

theorem Arc8Q95_48_cover : covers (badSides Arc8P) (Arc8Q95_48.map Prod.fst) 8 6 [95, 48] = true := by
  decide +kernel

theorem Arc8Q95_48_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_48 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_48 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 48]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_48_ok x hbox 6 [95, 48] Arc8Q95_48_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_49 : List (List Nat × List Tok) := (Arc8E172).filter (fun e => e.1.take 2 == [95, 49])

theorem Arc8Q95_49_cover : covers (badSides Arc8P) (Arc8Q95_49.map Prod.fst) 8 6 [95, 49] = true := by
  decide +kernel

theorem Arc8Q95_49_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_49 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E172_ok, Bool.and_self])

theorem Arc8Part95_49 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 49]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_49_ok x hbox 6 [95, 49] Arc8Q95_49_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_50 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 50])

theorem Arc8Q95_50_cover : covers (badSides Arc8P) (Arc8Q95_50.map Prod.fst) 8 6 [95, 50] = true := by
  decide +kernel

theorem Arc8Q95_50_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_50 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_50 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 50]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_50_ok x hbox 6 [95, 50] Arc8Q95_50_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_51 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 51])

theorem Arc8Q95_51_cover : covers (badSides Arc8P) (Arc8Q95_51.map Prod.fst) 8 6 [95, 51] = true := by
  decide +kernel

theorem Arc8Q95_51_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_51 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_51 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 51]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_51_ok x hbox 6 [95, 51] Arc8Q95_51_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_52 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 52])

theorem Arc8Q95_52_cover : covers (badSides Arc8P) (Arc8Q95_52.map Prod.fst) 8 6 [95, 52] = true := by
  decide +kernel

theorem Arc8Q95_52_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_52 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_52 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 52]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_52_ok x hbox 6 [95, 52] Arc8Q95_52_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_53 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 53])

theorem Arc8Q95_53_cover : covers (badSides Arc8P) (Arc8Q95_53.map Prod.fst) 8 6 [95, 53] = true := by
  decide +kernel

theorem Arc8Q95_53_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_53 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_53 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 53]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_53_ok x hbox 6 [95, 53] Arc8Q95_53_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_54 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 54])

theorem Arc8Q95_54_cover : covers (badSides Arc8P) (Arc8Q95_54.map Prod.fst) 8 6 [95, 54] = true := by
  decide +kernel

theorem Arc8Q95_54_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_54 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_54 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 54]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_54_ok x hbox 6 [95, 54] Arc8Q95_54_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_55 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 55])

theorem Arc8Q95_55_cover : covers (badSides Arc8P) (Arc8Q95_55.map Prod.fst) 8 6 [95, 55] = true := by
  decide +kernel

theorem Arc8Q95_55_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_55 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_55 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 55]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_55_ok x hbox 6 [95, 55] Arc8Q95_55_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
