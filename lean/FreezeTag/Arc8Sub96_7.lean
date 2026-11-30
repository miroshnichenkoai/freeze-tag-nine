import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk226
import FreezeTag.Arc8Chunk227
import FreezeTag.Arc8Chunk228
import FreezeTag.Arc8Chunk229
import FreezeTag.Arc8Chunk230
import FreezeTag.Arc8Chunk231

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_56 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 56])

theorem Arc8Q96_56_cover : covers (badSides Arc8P) (Arc8Q96_56.map Prod.fst) 8 6 [96, 56] = true := by
  decide +kernel

theorem Arc8Q96_56_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_56 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_56 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 56]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_56_ok x hbox 6 [96, 56] Arc8Q96_56_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_57 : List (List Nat × List Tok) := (Arc8E226).filter (fun e => e.1.take 2 == [96, 57])

theorem Arc8Q96_57_cover : covers (badSides Arc8P) (Arc8Q96_57.map Prod.fst) 8 6 [96, 57] = true := by
  decide +kernel

theorem Arc8Q96_57_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_57 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Bool.and_self])

theorem Arc8Part96_57 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 57]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_57_ok x hbox 6 [96, 57] Arc8Q96_57_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_58 : List (List Nat × List Tok) := (Arc8E226 ++ Arc8E227 ++ Arc8E228).filter (fun e => e.1.take 2 == [96, 58])

theorem Arc8Q96_58_cover : covers (badSides Arc8P) (Arc8Q96_58.map Prod.fst) 8 6 [96, 58] = true := by
  decide +kernel

theorem Arc8Q96_58_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_58 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E226_ok, Arc8E227_ok, Arc8E228_ok, Bool.and_self])

theorem Arc8Part96_58 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 58]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_58_ok x hbox 6 [96, 58] Arc8Q96_58_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_59 : List (List Nat × List Tok) := (Arc8E228 ++ Arc8E229 ++ Arc8E230).filter (fun e => e.1.take 2 == [96, 59])

theorem Arc8Q96_59_cover : covers (badSides Arc8P) (Arc8Q96_59.map Prod.fst) 8 6 [96, 59] = true := by
  decide +kernel

theorem Arc8Q96_59_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_59 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E228_ok, Arc8E229_ok, Arc8E230_ok, Bool.and_self])

theorem Arc8Part96_59 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 59]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_59_ok x hbox 6 [96, 59] Arc8Q96_59_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_60 : List (List Nat × List Tok) := (Arc8E230 ++ Arc8E231).filter (fun e => e.1.take 2 == [96, 60])

theorem Arc8Q96_60_cover : covers (badSides Arc8P) (Arc8Q96_60.map Prod.fst) 8 6 [96, 60] = true := by
  decide +kernel

theorem Arc8Q96_60_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_60 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E230_ok, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_60 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 60]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_60_ok x hbox 6 [96, 60] Arc8Q96_60_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_61 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 61])

theorem Arc8Q96_61_cover : covers (badSides Arc8P) (Arc8Q96_61.map Prod.fst) 8 6 [96, 61] = true := by
  decide +kernel

theorem Arc8Q96_61_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_61 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_61 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 61]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_61_ok x hbox 6 [96, 61] Arc8Q96_61_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_62 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 62])

theorem Arc8Q96_62_cover : covers (badSides Arc8P) (Arc8Q96_62.map Prod.fst) 8 6 [96, 62] = true := by
  decide +kernel

theorem Arc8Q96_62_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_62 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_62 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 62]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_62_ok x hbox 6 [96, 62] Arc8Q96_62_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_63 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 63])

theorem Arc8Q96_63_cover : covers (badSides Arc8P) (Arc8Q96_63.map Prod.fst) 8 6 [96, 63] = true := by
  decide +kernel

theorem Arc8Q96_63_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_63 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_63 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 63]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_63_ok x hbox 6 [96, 63] Arc8Q96_63_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
