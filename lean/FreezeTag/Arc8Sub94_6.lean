import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk128

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_48 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 48])

theorem Arc8Q94_48_cover : covers (badSides Arc8P) (Arc8Q94_48.map Prod.fst) 8 6 [94, 48] = true := by
  decide +kernel

theorem Arc8Q94_48_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_48 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_48 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 48]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_48_ok x hbox 6 [94, 48] Arc8Q94_48_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_49 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 49])

theorem Arc8Q94_49_cover : covers (badSides Arc8P) (Arc8Q94_49.map Prod.fst) 8 6 [94, 49] = true := by
  decide +kernel

theorem Arc8Q94_49_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_49 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_49 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 49]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_49_ok x hbox 6 [94, 49] Arc8Q94_49_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_50 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 50])

theorem Arc8Q94_50_cover : covers (badSides Arc8P) (Arc8Q94_50.map Prod.fst) 8 6 [94, 50] = true := by
  decide +kernel

theorem Arc8Q94_50_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_50 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_50 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 50]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_50_ok x hbox 6 [94, 50] Arc8Q94_50_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_51 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 51])

theorem Arc8Q94_51_cover : covers (badSides Arc8P) (Arc8Q94_51.map Prod.fst) 8 6 [94, 51] = true := by
  decide +kernel

theorem Arc8Q94_51_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_51 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_51 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 51]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_51_ok x hbox 6 [94, 51] Arc8Q94_51_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_52 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 52])

theorem Arc8Q94_52_cover : covers (badSides Arc8P) (Arc8Q94_52.map Prod.fst) 8 6 [94, 52] = true := by
  decide +kernel

theorem Arc8Q94_52_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_52 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_52 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 52]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_52_ok x hbox 6 [94, 52] Arc8Q94_52_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_53 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 53])

theorem Arc8Q94_53_cover : covers (badSides Arc8P) (Arc8Q94_53.map Prod.fst) 8 6 [94, 53] = true := by
  decide +kernel

theorem Arc8Q94_53_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_53 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_53 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 53]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_53_ok x hbox 6 [94, 53] Arc8Q94_53_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_54 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 54])

theorem Arc8Q94_54_cover : covers (badSides Arc8P) (Arc8Q94_54.map Prod.fst) 8 6 [94, 54] = true := by
  decide +kernel

theorem Arc8Q94_54_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_54 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_54 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 54]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_54_ok x hbox 6 [94, 54] Arc8Q94_54_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_55 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 55])

theorem Arc8Q94_55_cover : covers (badSides Arc8P) (Arc8Q94_55.map Prod.fst) 8 6 [94, 55] = true := by
  decide +kernel

theorem Arc8Q94_55_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_55 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_55 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 55]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_55_ok x hbox 6 [94, 55] Arc8Q94_55_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
