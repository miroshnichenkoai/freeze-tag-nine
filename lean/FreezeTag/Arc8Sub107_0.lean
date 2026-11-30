import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk272

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_0 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 0])

theorem Arc8Q107_0_cover : covers (badSides Arc8P) (Arc8Q107_0.map Prod.fst) 8 6 [107, 0] = true := by
  decide +kernel

theorem Arc8Q107_0_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_0 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_0 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 0]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_0_ok x hbox 6 [107, 0] Arc8Q107_0_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_1 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 1])

theorem Arc8Q107_1_cover : covers (badSides Arc8P) (Arc8Q107_1.map Prod.fst) 8 6 [107, 1] = true := by
  decide +kernel

theorem Arc8Q107_1_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_1 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_1 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 1]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_1_ok x hbox 6 [107, 1] Arc8Q107_1_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_2 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 2])

theorem Arc8Q107_2_cover : covers (badSides Arc8P) (Arc8Q107_2.map Prod.fst) 8 6 [107, 2] = true := by
  decide +kernel

theorem Arc8Q107_2_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_2 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_2 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 2]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_2_ok x hbox 6 [107, 2] Arc8Q107_2_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_3 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 3])

theorem Arc8Q107_3_cover : covers (badSides Arc8P) (Arc8Q107_3.map Prod.fst) 8 6 [107, 3] = true := by
  decide +kernel

theorem Arc8Q107_3_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_3 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_3 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 3]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_3_ok x hbox 6 [107, 3] Arc8Q107_3_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_4 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 4])

theorem Arc8Q107_4_cover : covers (badSides Arc8P) (Arc8Q107_4.map Prod.fst) 8 6 [107, 4] = true := by
  decide +kernel

theorem Arc8Q107_4_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_4 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_4 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 4]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_4_ok x hbox 6 [107, 4] Arc8Q107_4_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_5 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 5])

theorem Arc8Q107_5_cover : covers (badSides Arc8P) (Arc8Q107_5.map Prod.fst) 8 6 [107, 5] = true := by
  decide +kernel

theorem Arc8Q107_5_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_5 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_5 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 5]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_5_ok x hbox 6 [107, 5] Arc8Q107_5_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_6 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 6])

theorem Arc8Q107_6_cover : covers (badSides Arc8P) (Arc8Q107_6.map Prod.fst) 8 6 [107, 6] = true := by
  decide +kernel

theorem Arc8Q107_6_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_6 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_6 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 6]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_6_ok x hbox 6 [107, 6] Arc8Q107_6_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_7 : List (List Nat × List Tok) := (Arc8E272).filter (fun e => e.1.take 2 == [107, 7])

theorem Arc8Q107_7_cover : covers (badSides Arc8P) (Arc8Q107_7.map Prod.fst) 8 6 [107, 7] = true := by
  decide +kernel

theorem Arc8Q107_7_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_7 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E272_ok, Bool.and_self])

theorem Arc8Part107_7 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 7]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_7_ok x hbox 6 [107, 7] Arc8Q107_7_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
