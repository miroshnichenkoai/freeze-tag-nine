import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk256
import FreezeTag.Arc8Chunk257
import FreezeTag.Arc8Chunk258
import FreezeTag.Arc8Chunk259
import FreezeTag.Arc8Chunk260

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q99_72 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 72])

theorem Arc8Q99_72_cover : covers (badSides Arc8P) (Arc8Q99_72.map Prod.fst) 8 6 [99, 72] = true := by
  decide +kernel

theorem Arc8Q99_72_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_72 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_72 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 72]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_72_ok x hbox 6 [99, 72] Arc8Q99_72_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_73 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 73])

theorem Arc8Q99_73_cover : covers (badSides Arc8P) (Arc8Q99_73.map Prod.fst) 8 6 [99, 73] = true := by
  decide +kernel

theorem Arc8Q99_73_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_73 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_73 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 73]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_73_ok x hbox 6 [99, 73] Arc8Q99_73_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_74 : List (List Nat × List Tok) := (Arc8E256).filter (fun e => e.1.take 2 == [99, 74])

theorem Arc8Q99_74_cover : covers (badSides Arc8P) (Arc8Q99_74.map Prod.fst) 8 6 [99, 74] = true := by
  decide +kernel

theorem Arc8Q99_74_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_74 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E256_ok, Bool.and_self])

theorem Arc8Part99_74 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 74]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_74_ok x hbox 6 [99, 74] Arc8Q99_74_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_75 : List (List Nat × List Tok) := (Arc8E257).filter (fun e => e.1.take 2 == [99, 75])

theorem Arc8Q99_75_cover : covers (badSides Arc8P) (Arc8Q99_75.map Prod.fst) 8 6 [99, 75] = true := by
  decide +kernel

theorem Arc8Q99_75_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_75 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E257_ok, Bool.and_self])

theorem Arc8Part99_75 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 75]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_75_ok x hbox 6 [99, 75] Arc8Q99_75_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_76 : List (List Nat × List Tok) := (Arc8E257 ++ Arc8E258).filter (fun e => e.1.take 2 == [99, 76])

theorem Arc8Q99_76_cover : covers (badSides Arc8P) (Arc8Q99_76.map Prod.fst) 8 6 [99, 76] = true := by
  decide +kernel

theorem Arc8Q99_76_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_76 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E257_ok, Arc8E258_ok, Bool.and_self])

theorem Arc8Part99_76 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 76]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_76_ok x hbox 6 [99, 76] Arc8Q99_76_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_77 : List (List Nat × List Tok) := (Arc8E258 ++ Arc8E259).filter (fun e => e.1.take 2 == [99, 77])

theorem Arc8Q99_77_cover : covers (badSides Arc8P) (Arc8Q99_77.map Prod.fst) 8 6 [99, 77] = true := by
  decide +kernel

theorem Arc8Q99_77_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_77 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E258_ok, Arc8E259_ok, Bool.and_self])

theorem Arc8Part99_77 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 77]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_77_ok x hbox 6 [99, 77] Arc8Q99_77_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_78 : List (List Nat × List Tok) := (Arc8E259 ++ Arc8E260).filter (fun e => e.1.take 2 == [99, 78])

theorem Arc8Q99_78_cover : covers (badSides Arc8P) (Arc8Q99_78.map Prod.fst) 8 6 [99, 78] = true := by
  decide +kernel

theorem Arc8Q99_78_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_78 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E259_ok, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_78 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 78]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_78_ok x hbox 6 [99, 78] Arc8Q99_78_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q99_79 : List (List Nat × List Tok) := (Arc8E260).filter (fun e => e.1.take 2 == [99, 79])

theorem Arc8Q99_79_cover : covers (badSides Arc8P) (Arc8Q99_79.map Prod.fst) 8 6 [99, 79] = true := by
  decide +kernel

theorem Arc8Q99_79_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q99_79 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Bool.and_self])

theorem Arc8Part99_79 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [99, 79]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q99_79_ok x hbox 6 [99, 79] Arc8Q99_79_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
