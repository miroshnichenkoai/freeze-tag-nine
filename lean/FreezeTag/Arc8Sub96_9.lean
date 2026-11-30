import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk231
import FreezeTag.Arc8Chunk232
import FreezeTag.Arc8Chunk233
import FreezeTag.Arc8Chunk234
import FreezeTag.Arc8Chunk235
import FreezeTag.Arc8Chunk236
import FreezeTag.Arc8Chunk237

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q96_72 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 72])

theorem Arc8Q96_72_cover : covers (badSides Arc8P) (Arc8Q96_72.map Prod.fst) 8 6 [96, 72] = true := by
  decide +kernel

theorem Arc8Q96_72_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_72 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_72 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 72]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_72_ok x hbox 6 [96, 72] Arc8Q96_72_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_73 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 73])

theorem Arc8Q96_73_cover : covers (badSides Arc8P) (Arc8Q96_73.map Prod.fst) 8 6 [96, 73] = true := by
  decide +kernel

theorem Arc8Q96_73_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_73 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_73 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 73]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_73_ok x hbox 6 [96, 73] Arc8Q96_73_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_74 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 74])

theorem Arc8Q96_74_cover : covers (badSides Arc8P) (Arc8Q96_74.map Prod.fst) 8 6 [96, 74] = true := by
  decide +kernel

theorem Arc8Q96_74_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_74 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_74 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 74]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_74_ok x hbox 6 [96, 74] Arc8Q96_74_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_75 : List (List Nat × List Tok) := (Arc8E231).filter (fun e => e.1.take 2 == [96, 75])

theorem Arc8Q96_75_cover : covers (badSides Arc8P) (Arc8Q96_75.map Prod.fst) 8 6 [96, 75] = true := by
  decide +kernel

theorem Arc8Q96_75_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_75 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Bool.and_self])

theorem Arc8Part96_75 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 75]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_75_ok x hbox 6 [96, 75] Arc8Q96_75_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_76 : List (List Nat × List Tok) := (Arc8E231 ++ Arc8E232 ++ Arc8E233).filter (fun e => e.1.take 2 == [96, 76])

theorem Arc8Q96_76_cover : covers (badSides Arc8P) (Arc8Q96_76.map Prod.fst) 8 6 [96, 76] = true := by
  decide +kernel

theorem Arc8Q96_76_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_76 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E231_ok, Arc8E232_ok, Arc8E233_ok, Bool.and_self])

theorem Arc8Part96_76 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 76]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_76_ok x hbox 6 [96, 76] Arc8Q96_76_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_77 : List (List Nat × List Tok) := (Arc8E233 ++ Arc8E234 ++ Arc8E235).filter (fun e => e.1.take 2 == [96, 77])

theorem Arc8Q96_77_cover : covers (badSides Arc8P) (Arc8Q96_77.map Prod.fst) 8 6 [96, 77] = true := by
  decide +kernel

theorem Arc8Q96_77_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_77 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E233_ok, Arc8E234_ok, Arc8E235_ok, Bool.and_self])

theorem Arc8Part96_77 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 77]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_77_ok x hbox 6 [96, 77] Arc8Q96_77_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_78 : List (List Nat × List Tok) := (Arc8E235 ++ Arc8E236 ++ Arc8E237).filter (fun e => e.1.take 2 == [96, 78])

theorem Arc8Q96_78_cover : covers (badSides Arc8P) (Arc8Q96_78.map Prod.fst) 8 6 [96, 78] = true := by
  decide +kernel

theorem Arc8Q96_78_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_78 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E235_ok, Arc8E236_ok, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_78 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 78]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_78_ok x hbox 6 [96, 78] Arc8Q96_78_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q96_79 : List (List Nat × List Tok) := (Arc8E237).filter (fun e => e.1.take 2 == [96, 79])

theorem Arc8Q96_79_cover : covers (badSides Arc8P) (Arc8Q96_79.map Prod.fst) 8 6 [96, 79] = true := by
  decide +kernel

theorem Arc8Q96_79_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q96_79 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E237_ok, Bool.and_self])

theorem Arc8Part96_79 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [96, 79]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q96_79_ok x hbox 6 [96, 79] Arc8Q96_79_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
