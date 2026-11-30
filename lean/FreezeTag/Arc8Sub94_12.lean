import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk139
import FreezeTag.Arc8Chunk140

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_96 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 96])

theorem Arc8Q94_96_cover : covers (badSides Arc8P) (Arc8Q94_96.map Prod.fst) 8 6 [94, 96] = true := by
  decide +kernel

theorem Arc8Q94_96_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_96 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_96 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 96]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_96_ok x hbox 6 [94, 96] Arc8Q94_96_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_97 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 97])

theorem Arc8Q94_97_cover : covers (badSides Arc8P) (Arc8Q94_97.map Prod.fst) 8 6 [94, 97] = true := by
  decide +kernel

theorem Arc8Q94_97_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_97 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_97 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 97]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_97_ok x hbox 6 [94, 97] Arc8Q94_97_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_98 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 98])

theorem Arc8Q94_98_cover : covers (badSides Arc8P) (Arc8Q94_98.map Prod.fst) 8 6 [94, 98] = true := by
  decide +kernel

theorem Arc8Q94_98_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_98 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_98 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 98]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_98_ok x hbox 6 [94, 98] Arc8Q94_98_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_99 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 99])

theorem Arc8Q94_99_cover : covers (badSides Arc8P) (Arc8Q94_99.map Prod.fst) 8 6 [94, 99] = true := by
  decide +kernel

theorem Arc8Q94_99_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_99 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_99 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 99]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_99_ok x hbox 6 [94, 99] Arc8Q94_99_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_100 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 100])

theorem Arc8Q94_100_cover : covers (badSides Arc8P) (Arc8Q94_100.map Prod.fst) 8 6 [94, 100] = true := by
  decide +kernel

theorem Arc8Q94_100_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_100 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_100 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 100]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_100_ok x hbox 6 [94, 100] Arc8Q94_100_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_101 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 101])

theorem Arc8Q94_101_cover : covers (badSides Arc8P) (Arc8Q94_101.map Prod.fst) 8 6 [94, 101] = true := by
  decide +kernel

theorem Arc8Q94_101_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_101 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_101 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 101]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_101_ok x hbox 6 [94, 101] Arc8Q94_101_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_102 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 102])

theorem Arc8Q94_102_cover : covers (badSides Arc8P) (Arc8Q94_102.map Prod.fst) 8 6 [94, 102] = true := by
  decide +kernel

theorem Arc8Q94_102_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_102 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_102 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 102]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_102_ok x hbox 6 [94, 102] Arc8Q94_102_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_103 : List (List Nat × List Tok) := (Arc8E140).filter (fun e => e.1.take 2 == [94, 103])

theorem Arc8Q94_103_cover : covers (badSides Arc8P) (Arc8Q94_103.map Prod.fst) 8 6 [94, 103] = true := by
  decide +kernel

theorem Arc8Q94_103_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_103 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E140_ok, Bool.and_self])

theorem Arc8Part94_103 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 103]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_103_ok x hbox 6 [94, 103] Arc8Q94_103_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
