import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk253
import FreezeTag.Arc8Chunk254
import FreezeTag.Arc8Chunk255
import FreezeTag.Arc8Chunk256

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_56 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 56])

theorem Arc8Q99_56_cover : covers (badSides Arc8P) (Arc8Q99_56.map Prod.fst) 8 6 [99, 56] = true := by
  decide +kernel

theorem Arc8Q99_56_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_56 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_56 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 56]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_56_ok x hbox 6 [99, 56] Arc8Q99_56_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_57 : List (List Nat × List Tok) := (Arc8E253).filter (fun e => e.1.take 2 == [99, 57])

theorem Arc8Q99_57_cover : covers (badSides Arc8P) (Arc8Q99_57.map Prod.fst) 8 6 [99, 57] = true := by
  decide +kernel

theorem Arc8Q99_57_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_57 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Bool.and_self])

theorem Arc8Part99_57 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 57]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_57_ok x hbox 6 [99, 57] Arc8Q99_57_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_58 : List (List Nat × List Tok) := (Arc8E253 ++ Arc8E254).filter (fun e => e.1.take 2 == [99, 58])

theorem Arc8Q99_58_cover : covers (badSides Arc8P) (Arc8Q99_58.map Prod.fst) 8 6 [99, 58] = true := by
  decide +kernel

theorem Arc8Q99_58_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_58 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E253_ok, Arc8E254_ok, Bool.and_self])

theorem Arc8Part99_58 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 58]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_58_ok x hbox 6 [99, 58] Arc8Q99_58_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_59 : List (List Nat × List Tok) := (Arc8E254 ++ Arc8E255).filter (fun e => e.1.take 2 == [99, 59])

theorem Arc8Q99_59_cover : covers (badSides Arc8P) (Arc8Q99_59.map Prod.fst) 8 6 [99, 59] = true := by
  decide +kernel

theorem Arc8Q99_59_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_59 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E254_ok, Arc8E255_ok, Bool.and_self])

theorem Arc8Part99_59 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 59]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_59_ok x hbox 6 [99, 59] Arc8Q99_59_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_60 : List (List Nat × List Tok) := (Arc8E255 ++ Arc8E256).filter (fun e => e.1.take 2 == [99, 60])

theorem Arc8Q99_60_cover : covers (badSides Arc8P) (Arc8Q99_60.map Prod.fst) 8 6 [99, 60] = true := by
  decide +kernel

theorem Arc8Q99_60_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_60 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E255_ok, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_60 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 60]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_60_ok x hbox 6 [99, 60] Arc8Q99_60_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_61 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 61])

theorem Arc8Q99_61_cover : covers (badSides Arc8P) (Arc8Q99_61.map Prod.fst) 8 6 [99, 61] = true := by
  decide +kernel

theorem Arc8Q99_61_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_61 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_61 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 61]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_61_ok x hbox 6 [99, 61] Arc8Q99_61_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_62 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 62])

theorem Arc8Q99_62_cover : covers (badSides Arc8P) (Arc8Q99_62.map Prod.fst) 8 6 [99, 62] = true := by
  decide +kernel

theorem Arc8Q99_62_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_62 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_62 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 62]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_62_ok x hbox 6 [99, 62] Arc8Q99_62_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_63 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 63])

theorem Arc8Q99_63_cover : covers (badSides Arc8P) (Arc8Q99_63.map Prod.fst) 8 6 [99, 63] = true := by
  decide +kernel

theorem Arc8Q99_63_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_63 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_63 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 63]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_63_ok x hbox 6 [99, 63] Arc8Q99_63_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
