import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk186
import FreezeTag.Arc8Chunk187
import FreezeTag.Arc8Chunk188
import FreezeTag.Arc8Chunk189
import FreezeTag.Arc8Chunk190
import FreezeTag.Arc8Chunk191
import FreezeTag.Arc8Chunk192
import FreezeTag.Arc8Chunk193
import FreezeTag.Arc8Chunk194
import FreezeTag.Arc8Chunk195
import FreezeTag.Arc8Chunk196
import FreezeTag.Arc8Chunk197
import FreezeTag.Arc8Chunk198
import FreezeTag.Arc8Chunk199
import FreezeTag.Arc8Chunk200
import FreezeTag.Arc8Chunk201
import FreezeTag.Arc8Chunk202
import FreezeTag.Arc8Chunk203
import FreezeTag.Arc8Chunk204
import FreezeTag.Arc8Chunk205
import FreezeTag.Arc8Chunk206
import FreezeTag.Arc8Chunk207
import FreezeTag.Arc8Chunk208
import FreezeTag.Arc8Chunk209
import FreezeTag.Arc8Chunk210
import FreezeTag.Arc8Chunk211
import FreezeTag.Arc8Chunk212
import FreezeTag.Arc8Chunk213

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_72 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 72])

theorem Arc8Q95_72_cover : covers (badSides Arc8P) (Arc8Q95_72.map Prod.fst) 8 6 [95, 72] = true := by
  decide +kernel

theorem Arc8Q95_72_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_72 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_72 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 72]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_72_ok x hbox 6 [95, 72] Arc8Q95_72_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_73 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 73])

theorem Arc8Q95_73_cover : covers (badSides Arc8P) (Arc8Q95_73.map Prod.fst) 8 6 [95, 73] = true := by
  decide +kernel

theorem Arc8Q95_73_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_73 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_73 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 73]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_73_ok x hbox 6 [95, 73] Arc8Q95_73_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_74 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 74])

theorem Arc8Q95_74_cover : covers (badSides Arc8P) (Arc8Q95_74.map Prod.fst) 8 6 [95, 74] = true := by
  decide +kernel

theorem Arc8Q95_74_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_74 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_74 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 74]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_74_ok x hbox 6 [95, 74] Arc8Q95_74_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_75 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 75])

theorem Arc8Q95_75_cover : covers (badSides Arc8P) (Arc8Q95_75.map Prod.fst) 8 6 [95, 75] = true := by
  decide +kernel

theorem Arc8Q95_75_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_75 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_75 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 75]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_75_ok x hbox 6 [95, 75] Arc8Q95_75_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_76 : List (List Nat × List Tok) := (Arc8E186 ++ Arc8E187 ++ Arc8E188 ++ Arc8E189 ++ Arc8E190 ++ Arc8E191 ++ Arc8E192 ++ Arc8E193 ++ Arc8E194 ++ Arc8E195).filter (fun e => e.1.take 2 == [95, 76])

theorem Arc8Q95_76_cover : covers (badSides Arc8P) (Arc8Q95_76.map Prod.fst) 8 6 [95, 76] = true := by
  decide +kernel

theorem Arc8Q95_76_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_76 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Arc8E187_ok, Arc8E188_ok, Arc8E189_ok, Arc8E190_ok, Arc8E191_ok, Arc8E192_ok, Arc8E193_ok, Arc8E194_ok, Arc8E195_ok, Bool.and_self])

theorem Arc8Part95_76 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 76]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_76_ok x hbox 6 [95, 76] Arc8Q95_76_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_77 : List (List Nat × List Tok) := (Arc8E195 ++ Arc8E196 ++ Arc8E197 ++ Arc8E198 ++ Arc8E199 ++ Arc8E200 ++ Arc8E201 ++ Arc8E202 ++ Arc8E203 ++ Arc8E204).filter (fun e => e.1.take 2 == [95, 77])

theorem Arc8Q95_77_cover : covers (badSides Arc8P) (Arc8Q95_77.map Prod.fst) 8 6 [95, 77] = true := by
  decide +kernel

theorem Arc8Q95_77_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_77 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E195_ok, Arc8E196_ok, Arc8E197_ok, Arc8E198_ok, Arc8E199_ok, Arc8E200_ok, Arc8E201_ok, Arc8E202_ok, Arc8E203_ok, Arc8E204_ok, Bool.and_self])

theorem Arc8Part95_77 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 77]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_77_ok x hbox 6 [95, 77] Arc8Q95_77_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_78 : List (List Nat × List Tok) := (Arc8E204 ++ Arc8E205 ++ Arc8E206 ++ Arc8E207 ++ Arc8E208 ++ Arc8E209 ++ Arc8E210 ++ Arc8E211 ++ Arc8E212 ++ Arc8E213).filter (fun e => e.1.take 2 == [95, 78])

theorem Arc8Q95_78_cover : covers (badSides Arc8P) (Arc8Q95_78.map Prod.fst) 8 6 [95, 78] = true := by
  decide +kernel

theorem Arc8Q95_78_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_78 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E204_ok, Arc8E205_ok, Arc8E206_ok, Arc8E207_ok, Arc8E208_ok, Arc8E209_ok, Arc8E210_ok, Arc8E211_ok, Arc8E212_ok, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_78 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 78]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_78_ok x hbox 6 [95, 78] Arc8Q95_78_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_79 : List (List Nat × List Tok) := (Arc8E213).filter (fun e => e.1.take 2 == [95, 79])

theorem Arc8Q95_79_cover : covers (badSides Arc8P) (Arc8Q95_79.map Prod.fst) 8 6 [95, 79] = true := by
  decide +kernel

theorem Arc8Q95_79_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_79 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E213_ok, Bool.and_self])

theorem Arc8Part95_79 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 79]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_79_ok x hbox 6 [95, 79] Arc8Q95_79_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
