import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk283
import FreezeTag.Arc8Chunk284
import FreezeTag.Arc8Chunk285
import FreezeTag.Arc8Chunk286
import FreezeTag.Arc8Chunk287
import FreezeTag.Arc8Chunk288
import FreezeTag.Arc8Chunk289
import FreezeTag.Arc8Chunk290
import FreezeTag.Arc8Chunk291

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_56 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 56])

theorem Arc8Q107_56_cover : covers (badSides Arc8P) (Arc8Q107_56.map Prod.fst) 8 6 [107, 56] = true := by
  decide +kernel

theorem Arc8Q107_56_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_56 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_56 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 56]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_56_ok x hbox 6 [107, 56] Arc8Q107_56_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_57 : List (List Nat × List Tok) := (Arc8E283).filter (fun e => e.1.take 2 == [107, 57])

theorem Arc8Q107_57_cover : covers (badSides Arc8P) (Arc8Q107_57.map Prod.fst) 8 6 [107, 57] = true := by
  decide +kernel

theorem Arc8Q107_57_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_57 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Bool.and_self])

theorem Arc8Part107_57 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 57]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_57_ok x hbox 6 [107, 57] Arc8Q107_57_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_58 : List (List Nat × List Tok) := (Arc8E283 ++ Arc8E284).filter (fun e => e.1.take 2 == [107, 58])

theorem Arc8Q107_58_cover : covers (badSides Arc8P) (Arc8Q107_58.map Prod.fst) 8 6 [107, 58] = true := by
  decide +kernel

theorem Arc8Q107_58_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_58 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E283_ok, Arc8E284_ok, Bool.and_self])

theorem Arc8Part107_58 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 58]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_58_ok x hbox 6 [107, 58] Arc8Q107_58_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_59 : List (List Nat × List Tok) := (Arc8E284 ++ Arc8E285).filter (fun e => e.1.take 2 == [107, 59])

theorem Arc8Q107_59_cover : covers (badSides Arc8P) (Arc8Q107_59.map Prod.fst) 8 6 [107, 59] = true := by
  decide +kernel

theorem Arc8Q107_59_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_59 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E284_ok, Arc8E285_ok, Bool.and_self])

theorem Arc8Part107_59 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 59]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_59_ok x hbox 6 [107, 59] Arc8Q107_59_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_60 : List (List Nat × List Tok) := (Arc8E285 ++ Arc8E286).filter (fun e => e.1.take 2 == [107, 60])

theorem Arc8Q107_60_cover : covers (badSides Arc8P) (Arc8Q107_60.map Prod.fst) 8 6 [107, 60] = true := by
  decide +kernel

theorem Arc8Q107_60_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_60 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E285_ok, Arc8E286_ok, Bool.and_self])

theorem Arc8Part107_60 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 60]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_60_ok x hbox 6 [107, 60] Arc8Q107_60_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_61 : List (List Nat × List Tok) := (Arc8E286 ++ Arc8E287 ++ Arc8E288).filter (fun e => e.1.take 2 == [107, 61])

theorem Arc8Q107_61_cover : covers (badSides Arc8P) (Arc8Q107_61.map Prod.fst) 8 6 [107, 61] = true := by
  decide +kernel

theorem Arc8Q107_61_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_61 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E286_ok, Arc8E287_ok, Arc8E288_ok, Bool.and_self])

theorem Arc8Part107_61 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 61]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_61_ok x hbox 6 [107, 61] Arc8Q107_61_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_62 : List (List Nat × List Tok) := (Arc8E288 ++ Arc8E289).filter (fun e => e.1.take 2 == [107, 62])

theorem Arc8Q107_62_cover : covers (badSides Arc8P) (Arc8Q107_62.map Prod.fst) 8 6 [107, 62] = true := by
  decide +kernel

theorem Arc8Q107_62_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_62 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E288_ok, Arc8E289_ok, Bool.and_self])

theorem Arc8Part107_62 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 62]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_62_ok x hbox 6 [107, 62] Arc8Q107_62_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_63 : List (List Nat × List Tok) := (Arc8E289 ++ Arc8E290 ++ Arc8E291).filter (fun e => e.1.take 2 == [107, 63])

theorem Arc8Q107_63_cover : covers (badSides Arc8P) (Arc8Q107_63.map Prod.fst) 8 6 [107, 63] = true := by
  decide +kernel

theorem Arc8Q107_63_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_63 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E289_ok, Arc8E290_ok, Arc8E291_ok, Bool.and_self])

theorem Arc8Part107_63 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 63]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_63_ok x hbox 6 [107, 63] Arc8Q107_63_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
