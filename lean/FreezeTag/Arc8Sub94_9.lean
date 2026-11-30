import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk133
import FreezeTag.Arc8Chunk134
import FreezeTag.Arc8Chunk135
import FreezeTag.Arc8Chunk136
import FreezeTag.Arc8Chunk137
import FreezeTag.Arc8Chunk138
import FreezeTag.Arc8Chunk139

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q94_72 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 72])

theorem Arc8Q94_72_cover : covers (badSides Arc8P) (Arc8Q94_72.map Prod.fst) 8 6 [94, 72] = true := by
  decide +kernel

theorem Arc8Q94_72_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_72 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_72 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 72]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_72_ok x hbox 6 [94, 72] Arc8Q94_72_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_73 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 73])

theorem Arc8Q94_73_cover : covers (badSides Arc8P) (Arc8Q94_73.map Prod.fst) 8 6 [94, 73] = true := by
  decide +kernel

theorem Arc8Q94_73_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_73 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_73 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 73]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_73_ok x hbox 6 [94, 73] Arc8Q94_73_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_74 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 74])

theorem Arc8Q94_74_cover : covers (badSides Arc8P) (Arc8Q94_74.map Prod.fst) 8 6 [94, 74] = true := by
  decide +kernel

theorem Arc8Q94_74_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_74 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_74 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 74]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_74_ok x hbox 6 [94, 74] Arc8Q94_74_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_75 : List (List Nat × List Tok) := (Arc8E133).filter (fun e => e.1.take 2 == [94, 75])

theorem Arc8Q94_75_cover : covers (badSides Arc8P) (Arc8Q94_75.map Prod.fst) 8 6 [94, 75] = true := by
  decide +kernel

theorem Arc8Q94_75_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_75 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Bool.and_self])

theorem Arc8Part94_75 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 75]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_75_ok x hbox 6 [94, 75] Arc8Q94_75_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_76 : List (List Nat × List Tok) := (Arc8E133 ++ Arc8E134 ++ Arc8E135).filter (fun e => e.1.take 2 == [94, 76])

theorem Arc8Q94_76_cover : covers (badSides Arc8P) (Arc8Q94_76.map Prod.fst) 8 6 [94, 76] = true := by
  decide +kernel

theorem Arc8Q94_76_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_76 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E133_ok, Arc8E134_ok, Arc8E135_ok, Bool.and_self])

theorem Arc8Part94_76 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 76]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_76_ok x hbox 6 [94, 76] Arc8Q94_76_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_77 : List (List Nat × List Tok) := (Arc8E135 ++ Arc8E136 ++ Arc8E137).filter (fun e => e.1.take 2 == [94, 77])

theorem Arc8Q94_77_cover : covers (badSides Arc8P) (Arc8Q94_77.map Prod.fst) 8 6 [94, 77] = true := by
  decide +kernel

theorem Arc8Q94_77_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_77 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E135_ok, Arc8E136_ok, Arc8E137_ok, Bool.and_self])

theorem Arc8Part94_77 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 77]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_77_ok x hbox 6 [94, 77] Arc8Q94_77_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_78 : List (List Nat × List Tok) := (Arc8E137 ++ Arc8E138 ++ Arc8E139).filter (fun e => e.1.take 2 == [94, 78])

theorem Arc8Q94_78_cover : covers (badSides Arc8P) (Arc8Q94_78.map Prod.fst) 8 6 [94, 78] = true := by
  decide +kernel

theorem Arc8Q94_78_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_78 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E137_ok, Arc8E138_ok, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_78 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 78]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_78_ok x hbox 6 [94, 78] Arc8Q94_78_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q94_79 : List (List Nat × List Tok) := (Arc8E139).filter (fun e => e.1.take 2 == [94, 79])

theorem Arc8Q94_79_cover : covers (badSides Arc8P) (Arc8Q94_79.map Prod.fst) 8 6 [94, 79] = true := by
  decide +kernel

theorem Arc8Q94_79_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q94_79 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E139_ok, Bool.and_self])

theorem Arc8Part94_79 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [94, 79]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q94_79_ok x hbox 6 [94, 79] Arc8Q94_79_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
