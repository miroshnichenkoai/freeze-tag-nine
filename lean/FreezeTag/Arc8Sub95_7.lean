import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk173
import FreezeTag.Arc8Chunk174
import FreezeTag.Arc8Chunk175
import FreezeTag.Arc8Chunk176
import FreezeTag.Arc8Chunk177
import FreezeTag.Arc8Chunk178
import FreezeTag.Arc8Chunk179
import FreezeTag.Arc8Chunk180
import FreezeTag.Arc8Chunk181
import FreezeTag.Arc8Chunk182
import FreezeTag.Arc8Chunk183
import FreezeTag.Arc8Chunk184
import FreezeTag.Arc8Chunk185
import FreezeTag.Arc8Chunk186

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_56 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 56])

theorem Arc8Q95_56_cover : covers (badSides Arc8P) (Arc8Q95_56.map Prod.fst) 8 6 [95, 56] = true := by
  decide +kernel

theorem Arc8Q95_56_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_56 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_56 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 56]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_56_ok x hbox 6 [95, 56] Arc8Q95_56_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_57 : List (List Nat × List Tok) := (Arc8E173).filter (fun e => e.1.take 2 == [95, 57])

theorem Arc8Q95_57_cover : covers (badSides Arc8P) (Arc8Q95_57.map Prod.fst) 8 6 [95, 57] = true := by
  decide +kernel

theorem Arc8Q95_57_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_57 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Bool.and_self])

theorem Arc8Part95_57 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 57]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_57_ok x hbox 6 [95, 57] Arc8Q95_57_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_58 : List (List Nat × List Tok) := (Arc8E173 ++ Arc8E174 ++ Arc8E175 ++ Arc8E176 ++ Arc8E177).filter (fun e => e.1.take 2 == [95, 58])

theorem Arc8Q95_58_cover : covers (badSides Arc8P) (Arc8Q95_58.map Prod.fst) 8 6 [95, 58] = true := by
  decide +kernel

theorem Arc8Q95_58_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_58 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E173_ok, Arc8E174_ok, Arc8E175_ok, Arc8E176_ok, Arc8E177_ok, Bool.and_self])

theorem Arc8Part95_58 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 58]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_58_ok x hbox 6 [95, 58] Arc8Q95_58_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_59 : List (List Nat × List Tok) := (Arc8E177 ++ Arc8E178 ++ Arc8E179 ++ Arc8E180 ++ Arc8E181 ++ Arc8E182).filter (fun e => e.1.take 2 == [95, 59])

theorem Arc8Q95_59_cover : covers (badSides Arc8P) (Arc8Q95_59.map Prod.fst) 8 6 [95, 59] = true := by
  decide +kernel

theorem Arc8Q95_59_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_59 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E177_ok, Arc8E178_ok, Arc8E179_ok, Arc8E180_ok, Arc8E181_ok, Arc8E182_ok, Bool.and_self])

theorem Arc8Part95_59 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 59]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_59_ok x hbox 6 [95, 59] Arc8Q95_59_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_60 : List (List Nat × List Tok) := (Arc8E182 ++ Arc8E183 ++ Arc8E184 ++ Arc8E185 ++ Arc8E186).filter (fun e => e.1.take 2 == [95, 60])

theorem Arc8Q95_60_cover : covers (badSides Arc8P) (Arc8Q95_60.map Prod.fst) 8 6 [95, 60] = true := by
  decide +kernel

theorem Arc8Q95_60_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_60 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E182_ok, Arc8E183_ok, Arc8E184_ok, Arc8E185_ok, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_60 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 60]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_60_ok x hbox 6 [95, 60] Arc8Q95_60_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_61 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 61])

theorem Arc8Q95_61_cover : covers (badSides Arc8P) (Arc8Q95_61.map Prod.fst) 8 6 [95, 61] = true := by
  decide +kernel

theorem Arc8Q95_61_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_61 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_61 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 61]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_61_ok x hbox 6 [95, 61] Arc8Q95_61_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_62 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 62])

theorem Arc8Q95_62_cover : covers (badSides Arc8P) (Arc8Q95_62.map Prod.fst) 8 6 [95, 62] = true := by
  decide +kernel

theorem Arc8Q95_62_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_62 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_62 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 62]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_62_ok x hbox 6 [95, 62] Arc8Q95_62_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_63 : List (List Nat × List Tok) := (Arc8E186).filter (fun e => e.1.take 2 == [95, 63])

theorem Arc8Q95_63_cover : covers (badSides Arc8P) (Arc8Q95_63.map Prod.fst) 8 6 [95, 63] = true := by
  decide +kernel

theorem Arc8Q95_63_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_63 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E186_ok, Bool.and_self])

theorem Arc8Part95_63 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 63]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_63_ok x hbox 6 [95, 63] Arc8Q95_63_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
