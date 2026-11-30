import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk292
import FreezeTag.Arc8Chunk293
import FreezeTag.Arc8Chunk294
import FreezeTag.Arc8Chunk295
import FreezeTag.Arc8Chunk296
import FreezeTag.Arc8Chunk297

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_72 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 72])

theorem Arc8Q107_72_cover : covers (badSides Arc8P) (Arc8Q107_72.map Prod.fst) 8 6 [107, 72] = true := by
  decide +kernel

theorem Arc8Q107_72_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_72 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_72 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 72]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_72_ok x hbox 6 [107, 72] Arc8Q107_72_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_73 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 73])

theorem Arc8Q107_73_cover : covers (badSides Arc8P) (Arc8Q107_73.map Prod.fst) 8 6 [107, 73] = true := by
  decide +kernel

theorem Arc8Q107_73_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_73 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_73 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 73]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_73_ok x hbox 6 [107, 73] Arc8Q107_73_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_74 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 74])

theorem Arc8Q107_74_cover : covers (badSides Arc8P) (Arc8Q107_74.map Prod.fst) 8 6 [107, 74] = true := by
  decide +kernel

theorem Arc8Q107_74_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_74 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_74 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 74]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_74_ok x hbox 6 [107, 74] Arc8Q107_74_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_75 : List (List Nat × List Tok) := (Arc8E292).filter (fun e => e.1.take 2 == [107, 75])

theorem Arc8Q107_75_cover : covers (badSides Arc8P) (Arc8Q107_75.map Prod.fst) 8 6 [107, 75] = true := by
  decide +kernel

theorem Arc8Q107_75_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_75 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Bool.and_self])

theorem Arc8Part107_75 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 75]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_75_ok x hbox 6 [107, 75] Arc8Q107_75_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_76 : List (List Nat × List Tok) := (Arc8E292 ++ Arc8E293).filter (fun e => e.1.take 2 == [107, 76])

theorem Arc8Q107_76_cover : covers (badSides Arc8P) (Arc8Q107_76.map Prod.fst) 8 6 [107, 76] = true := by
  decide +kernel

theorem Arc8Q107_76_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_76 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E292_ok, Arc8E293_ok, Bool.and_self])

theorem Arc8Part107_76 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 76]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_76_ok x hbox 6 [107, 76] Arc8Q107_76_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_77 : List (List Nat × List Tok) := (Arc8E293 ++ Arc8E294 ++ Arc8E295).filter (fun e => e.1.take 2 == [107, 77])

theorem Arc8Q107_77_cover : covers (badSides Arc8P) (Arc8Q107_77.map Prod.fst) 8 6 [107, 77] = true := by
  decide +kernel

theorem Arc8Q107_77_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_77 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E293_ok, Arc8E294_ok, Arc8E295_ok, Bool.and_self])

theorem Arc8Part107_77 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 77]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_77_ok x hbox 6 [107, 77] Arc8Q107_77_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_78 : List (List Nat × List Tok) := (Arc8E295 ++ Arc8E296).filter (fun e => e.1.take 2 == [107, 78])

theorem Arc8Q107_78_cover : covers (badSides Arc8P) (Arc8Q107_78.map Prod.fst) 8 6 [107, 78] = true := by
  decide +kernel

theorem Arc8Q107_78_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_78 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E295_ok, Arc8E296_ok, Bool.and_self])

theorem Arc8Part107_78 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 78]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_78_ok x hbox 6 [107, 78] Arc8Q107_78_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_79 : List (List Nat × List Tok) := (Arc8E296 ++ Arc8E297).filter (fun e => e.1.take 2 == [107, 79])

theorem Arc8Q107_79_cover : covers (badSides Arc8P) (Arc8Q107_79.map Prod.fst) 8 6 [107, 79] = true := by
  decide +kernel

theorem Arc8Q107_79_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_79 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E296_ok, Arc8E297_ok, Bool.and_self])

theorem Arc8Part107_79 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 79]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_79_ok x hbox 6 [107, 79] Arc8Q107_79_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
