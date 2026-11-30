import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk301
import FreezeTag.Arc8Chunk302
import FreezeTag.Arc8Chunk303
import FreezeTag.Arc8Chunk304

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_88 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 88])

theorem Arc8Q107_88_cover : covers (badSides Arc8P) (Arc8Q107_88.map Prod.fst) 8 6 [107, 88] = true := by
  decide +kernel

theorem Arc8Q107_88_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_88 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_88 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 88]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_88_ok x hbox 6 [107, 88] Arc8Q107_88_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_89 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 89])

theorem Arc8Q107_89_cover : covers (badSides Arc8P) (Arc8Q107_89.map Prod.fst) 8 6 [107, 89] = true := by
  decide +kernel

theorem Arc8Q107_89_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_89 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_89 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 89]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_89_ok x hbox 6 [107, 89] Arc8Q107_89_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_90 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 90])

theorem Arc8Q107_90_cover : covers (badSides Arc8P) (Arc8Q107_90.map Prod.fst) 8 6 [107, 90] = true := by
  decide +kernel

theorem Arc8Q107_90_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_90 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_90 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 90]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_90_ok x hbox 6 [107, 90] Arc8Q107_90_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_91 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 91])

theorem Arc8Q107_91_cover : covers (badSides Arc8P) (Arc8Q107_91.map Prod.fst) 8 6 [107, 91] = true := by
  decide +kernel

theorem Arc8Q107_91_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_91 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_91 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 91]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_91_ok x hbox 6 [107, 91] Arc8Q107_91_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_92 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 92])

theorem Arc8Q107_92_cover : covers (badSides Arc8P) (Arc8Q107_92.map Prod.fst) 8 6 [107, 92] = true := by
  decide +kernel

theorem Arc8Q107_92_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_92 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_92 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 92]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_92_ok x hbox 6 [107, 92] Arc8Q107_92_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_93 : List (List Nat × List Tok) := (Arc8E301).filter (fun e => e.1.take 2 == [107, 93])

theorem Arc8Q107_93_cover : covers (badSides Arc8P) (Arc8Q107_93.map Prod.fst) 8 6 [107, 93] = true := by
  decide +kernel

theorem Arc8Q107_93_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_93 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Bool.and_self])

theorem Arc8Part107_93 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 93]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_93_ok x hbox 6 [107, 93] Arc8Q107_93_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_94 : List (List Nat × List Tok) := (Arc8E301 ++ Arc8E302 ++ Arc8E303).filter (fun e => e.1.take 2 == [107, 94])

theorem Arc8Q107_94_cover : covers (badSides Arc8P) (Arc8Q107_94.map Prod.fst) 8 6 [107, 94] = true := by
  decide +kernel

theorem Arc8Q107_94_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_94 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E301_ok, Arc8E302_ok, Arc8E303_ok, Bool.and_self])

theorem Arc8Part107_94 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 94]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_94_ok x hbox 6 [107, 94] Arc8Q107_94_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_95 : List (List Nat × List Tok) := (Arc8E303 ++ Arc8E304).filter (fun e => e.1.take 2 == [107, 95])

theorem Arc8Q107_95_cover : covers (badSides Arc8P) (Arc8Q107_95.map Prod.fst) 8 6 [107, 95] = true := by
  decide +kernel

theorem Arc8Q107_95_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_95 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E303_ok, Arc8E304_ok, Bool.and_self])

theorem Arc8Part107_95 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 95]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_95_ok x hbox 6 [107, 95] Arc8Q107_95_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
