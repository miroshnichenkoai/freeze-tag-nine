import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk128
import FreezeTag.Arc8Chunk129
import FreezeTag.Arc8Chunk130
import FreezeTag.Arc8Chunk131
import FreezeTag.Arc8Chunk132
import FreezeTag.Arc8Chunk133

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_56 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 56])

theorem Arc8Q94_56_cover : covers (badSides Arc8P) (Arc8Q94_56.map Prod.fst) 8 6 [94, 56] = true := by
  decide +kernel

theorem Arc8Q94_56_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_56 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_56 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 56]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_56_ok x hbox 6 [94, 56] Arc8Q94_56_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_57 : List (List Nat × List Tok) := (Arc8E128).filter (fun e => e.1.take 2 == [94, 57])

theorem Arc8Q94_57_cover : covers (badSides Arc8P) (Arc8Q94_57.map Prod.fst) 8 6 [94, 57] = true := by
  decide +kernel

theorem Arc8Q94_57_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_57 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Bool.and_self])

theorem Arc8Part94_57 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 57]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_57_ok x hbox 6 [94, 57] Arc8Q94_57_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_58 : List (List Nat × List Tok) := (Arc8E128 ++ Arc8E129 ++ Arc8E130).filter (fun e => e.1.take 2 == [94, 58])

theorem Arc8Q94_58_cover : covers (badSides Arc8P) (Arc8Q94_58.map Prod.fst) 8 6 [94, 58] = true := by
  decide +kernel

theorem Arc8Q94_58_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_58 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E128_ok, Arc8E129_ok, Arc8E130_ok, Bool.and_self])

theorem Arc8Part94_58 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 58]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_58_ok x hbox 6 [94, 58] Arc8Q94_58_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_59 : List (List Nat × List Tok) := (Arc8E130 ++ Arc8E131 ++ Arc8E132).filter (fun e => e.1.take 2 == [94, 59])

theorem Arc8Q94_59_cover : covers (badSides Arc8P) (Arc8Q94_59.map Prod.fst) 8 6 [94, 59] = true := by
  decide +kernel

theorem Arc8Q94_59_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_59 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E130_ok, Arc8E131_ok, Arc8E132_ok, Bool.and_self])

theorem Arc8Part94_59 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 59]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_59_ok x hbox 6 [94, 59] Arc8Q94_59_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_60 : List (List Nat × List Tok) := (Arc8E132 ++ Arc8E133).filter (fun e => e.1.take 2 == [94, 60])

theorem Arc8Q94_60_cover : covers (badSides Arc8P) (Arc8Q94_60.map Prod.fst) 8 6 [94, 60] = true := by
  decide +kernel

theorem Arc8Q94_60_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_60 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E132_ok, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_60 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 60]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_60_ok x hbox 6 [94, 60] Arc8Q94_60_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_61 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 61])

theorem Arc8Q94_61_cover : covers (badSides Arc8P) (Arc8Q94_61.map Prod.fst) 8 6 [94, 61] = true := by
  decide +kernel

theorem Arc8Q94_61_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_61 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_61 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 61]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_61_ok x hbox 6 [94, 61] Arc8Q94_61_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_62 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 62])

theorem Arc8Q94_62_cover : covers (badSides Arc8P) (Arc8Q94_62.map Prod.fst) 8 6 [94, 62] = true := by
  decide +kernel

theorem Arc8Q94_62_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_62 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_62 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 62]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_62_ok x hbox 6 [94, 62] Arc8Q94_62_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_63 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 63])

theorem Arc8Q94_63_cover : covers (badSides Arc8P) (Arc8Q94_63.map Prod.fst) 8 6 [94, 63] = true := by
  decide +kernel

theorem Arc8Q94_63_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_63 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_63 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 63]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_63_ok x hbox 6 [94, 63] Arc8Q94_63_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
