import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk304
import FreezeTag.Arc8Chunk305
import FreezeTag.Arc8Chunk306

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q107_96 : List (List Nat × List Tok) := (Arc8E304 ++ Arc8E305 ++ Arc8E306).filter (fun e => e.1.take 2 == [107, 96])

theorem Arc8Q107_96_cover : covers (badSides Arc8P) (Arc8Q107_96.map Prod.fst) 8 6 [107, 96] = true := by
  decide +kernel

theorem Arc8Q107_96_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_96 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E304_ok, Arc8E305_ok, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_96 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 96]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_96_ok x hbox 6 [107, 96] Arc8Q107_96_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_97 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 97])

theorem Arc8Q107_97_cover : covers (badSides Arc8P) (Arc8Q107_97.map Prod.fst) 8 6 [107, 97] = true := by
  decide +kernel

theorem Arc8Q107_97_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_97 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_97 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 97]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_97_ok x hbox 6 [107, 97] Arc8Q107_97_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_98 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 98])

theorem Arc8Q107_98_cover : covers (badSides Arc8P) (Arc8Q107_98.map Prod.fst) 8 6 [107, 98] = true := by
  decide +kernel

theorem Arc8Q107_98_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_98 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_98 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 98]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_98_ok x hbox 6 [107, 98] Arc8Q107_98_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_99 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 99])

theorem Arc8Q107_99_cover : covers (badSides Arc8P) (Arc8Q107_99.map Prod.fst) 8 6 [107, 99] = true := by
  decide +kernel

theorem Arc8Q107_99_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_99 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_99 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 99]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_99_ok x hbox 6 [107, 99] Arc8Q107_99_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_100 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 100])

theorem Arc8Q107_100_cover : covers (badSides Arc8P) (Arc8Q107_100.map Prod.fst) 8 6 [107, 100] = true := by
  decide +kernel

theorem Arc8Q107_100_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_100 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_100 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 100]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_100_ok x hbox 6 [107, 100] Arc8Q107_100_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_101 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 101])

theorem Arc8Q107_101_cover : covers (badSides Arc8P) (Arc8Q107_101.map Prod.fst) 8 6 [107, 101] = true := by
  decide +kernel

theorem Arc8Q107_101_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_101 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_101 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 101]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_101_ok x hbox 6 [107, 101] Arc8Q107_101_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_102 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 102])

theorem Arc8Q107_102_cover : covers (badSides Arc8P) (Arc8Q107_102.map Prod.fst) 8 6 [107, 102] = true := by
  decide +kernel

theorem Arc8Q107_102_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_102 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_102 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 102]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_102_ok x hbox 6 [107, 102] Arc8Q107_102_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q107_103 : List (List Nat × List Tok) := (Arc8E306).filter (fun e => e.1.take 2 == [107, 103])

theorem Arc8Q107_103_cover : covers (badSides Arc8P) (Arc8Q107_103.map Prod.fst) 8 6 [107, 103] = true := by
  decide +kernel

theorem Arc8Q107_103_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q107_103 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Bool.and_self])

theorem Arc8Part107_103 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [107, 103]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q107_103_ok x hbox 6 [107, 103] Arc8Q107_103_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
