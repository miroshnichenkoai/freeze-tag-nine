import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk226

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_48 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 48])

theorem Arc8Q96_48_cover : covers (badSides Arc8P) (Arc8Q96_48.map Prod.fst) 8 6 [96, 48] = true := by
  decide +kernel

theorem Arc8Q96_48_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_48 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_48 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 48]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_48_ok x hbox 6 [96, 48] Arc8Q96_48_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_49 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 49])

theorem Arc8Q96_49_cover : covers (badSides Arc8P) (Arc8Q96_49.map Prod.fst) 8 6 [96, 49] = true := by
  decide +kernel

theorem Arc8Q96_49_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_49 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_49 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 49]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_49_ok x hbox 6 [96, 49] Arc8Q96_49_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_50 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 50])

theorem Arc8Q96_50_cover : covers (badSides Arc8P) (Arc8Q96_50.map Prod.fst) 8 6 [96, 50] = true := by
  decide +kernel

theorem Arc8Q96_50_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_50 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_50 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 50]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_50_ok x hbox 6 [96, 50] Arc8Q96_50_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_51 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 51])

theorem Arc8Q96_51_cover : covers (badSides Arc8P) (Arc8Q96_51.map Prod.fst) 8 6 [96, 51] = true := by
  decide +kernel

theorem Arc8Q96_51_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_51 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_51 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 51]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_51_ok x hbox 6 [96, 51] Arc8Q96_51_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_52 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 52])

theorem Arc8Q96_52_cover : covers (badSides Arc8P) (Arc8Q96_52.map Prod.fst) 8 6 [96, 52] = true := by
  decide +kernel

theorem Arc8Q96_52_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_52 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_52 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 52]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_52_ok x hbox 6 [96, 52] Arc8Q96_52_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_53 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 53])

theorem Arc8Q96_53_cover : covers (badSides Arc8P) (Arc8Q96_53.map Prod.fst) 8 6 [96, 53] = true := by
  decide +kernel

theorem Arc8Q96_53_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_53 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_53 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 53]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_53_ok x hbox 6 [96, 53] Arc8Q96_53_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_54 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 54])

theorem Arc8Q96_54_cover : covers (badSides Arc8P) (Arc8Q96_54.map Prod.fst) 8 6 [96, 54] = true := by
  decide +kernel

theorem Arc8Q96_54_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_54 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_54 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 54]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_54_ok x hbox 6 [96, 54] Arc8Q96_54_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_55 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 55])

theorem Arc8Q96_55_cover : covers (badSides Arc8P) (Arc8Q96_55.map Prod.fst) 8 6 [96, 55] = true := by
  decide +kernel

theorem Arc8Q96_55_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_55 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_55 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 55]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_55_ok x hbox 6 [96, 55] Arc8Q96_55_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
