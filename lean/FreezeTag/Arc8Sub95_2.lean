import FreezeTag.LinCheckAt2
import FreezeTag.Arc8Chunk143
import FreezeTag.Arc8Chunk144
import FreezeTag.Arc8Chunk145
import FreezeTag.Arc8Chunk146
import FreezeTag.Arc8Chunk147
import FreezeTag.Arc8Chunk148
import FreezeTag.Arc8Chunk149
import FreezeTag.Arc8Chunk150
import FreezeTag.Arc8Chunk151
import FreezeTag.Arc8Chunk152
import FreezeTag.Arc8Chunk153
import FreezeTag.Arc8Chunk154
import FreezeTag.Arc8Chunk155
import FreezeTag.Arc8Chunk156
import FreezeTag.Arc8Chunk157
import FreezeTag.Arc8Chunk158
import FreezeTag.Arc8Chunk159
import FreezeTag.Arc8Chunk160
import FreezeTag.Arc8Chunk161
import FreezeTag.Arc8Chunk162
import FreezeTag.Arc8Chunk163
import FreezeTag.Arc8Chunk164
import FreezeTag.Arc8Chunk165
import FreezeTag.Arc8Chunk166
import FreezeTag.Arc8Chunk167
import FreezeTag.Arc8Chunk168

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q95_16 : List (List Nat × List Tok) := (Arc8E143).filter (fun e => e.1.take 2 == [95, 16])

theorem Arc8Q95_16_cover : covers (badSides Arc8P) (Arc8Q95_16.map Prod.fst) 8 6 [95, 16] = true := by
  decide +kernel

theorem Arc8Q95_16_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_16 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_16 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 16]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_16_ok x hbox 6 [95, 16] Arc8Q95_16_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_17 : List (List Nat × List Tok) := (Arc8E143).filter (fun e => e.1.take 2 == [95, 17])

theorem Arc8Q95_17_cover : covers (badSides Arc8P) (Arc8Q95_17.map Prod.fst) 8 6 [95, 17] = true := by
  decide +kernel

theorem Arc8Q95_17_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_17 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Bool.and_self])

theorem Arc8Part95_17 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 17]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_17_ok x hbox 6 [95, 17] Arc8Q95_17_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_18 : List (List Nat × List Tok) := (Arc8E143 ++ Arc8E144 ++ Arc8E145 ++ Arc8E146 ++ Arc8E147 ++ Arc8E148 ++ Arc8E149 ++ Arc8E150).filter (fun e => e.1.take 2 == [95, 18])

theorem Arc8Q95_18_cover : covers (badSides Arc8P) (Arc8Q95_18.map Prod.fst) 8 6 [95, 18] = true := by
  decide +kernel

theorem Arc8Q95_18_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_18 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E143_ok, Arc8E144_ok, Arc8E145_ok, Arc8E146_ok, Arc8E147_ok, Arc8E148_ok, Arc8E149_ok, Arc8E150_ok, Bool.and_self])

theorem Arc8Part95_18 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 18]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_18_ok x hbox 6 [95, 18] Arc8Q95_18_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_19 : List (List Nat × List Tok) := (Arc8E150 ++ Arc8E151 ++ Arc8E152 ++ Arc8E153 ++ Arc8E154 ++ Arc8E155 ++ Arc8E156 ++ Arc8E157 ++ Arc8E158).filter (fun e => e.1.take 2 == [95, 19])

theorem Arc8Q95_19_cover : covers (badSides Arc8P) (Arc8Q95_19.map Prod.fst) 8 6 [95, 19] = true := by
  decide +kernel

theorem Arc8Q95_19_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_19 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E150_ok, Arc8E151_ok, Arc8E152_ok, Arc8E153_ok, Arc8E154_ok, Arc8E155_ok, Arc8E156_ok, Arc8E157_ok, Arc8E158_ok, Bool.and_self])

theorem Arc8Part95_19 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 19]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_19_ok x hbox 6 [95, 19] Arc8Q95_19_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_20 : List (List Nat × List Tok) := (Arc8E158 ++ Arc8E159 ++ Arc8E160 ++ Arc8E161 ++ Arc8E162 ++ Arc8E163 ++ Arc8E164 ++ Arc8E165).filter (fun e => e.1.take 2 == [95, 20])

theorem Arc8Q95_20_cover : covers (badSides Arc8P) (Arc8Q95_20.map Prod.fst) 8 6 [95, 20] = true := by
  decide +kernel

theorem Arc8Q95_20_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_20 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E158_ok, Arc8E159_ok, Arc8E160_ok, Arc8E161_ok, Arc8E162_ok, Arc8E163_ok, Arc8E164_ok, Arc8E165_ok, Bool.and_self])

theorem Arc8Part95_20 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 20]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_20_ok x hbox 6 [95, 20] Arc8Q95_20_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_21 : List (List Nat × List Tok) := (Arc8E165).filter (fun e => e.1.take 2 == [95, 21])

theorem Arc8Q95_21_cover : covers (badSides Arc8P) (Arc8Q95_21.map Prod.fst) 8 6 [95, 21] = true := by
  decide +kernel

theorem Arc8Q95_21_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_21 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E165_ok, Bool.and_self])

theorem Arc8Part95_21 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 21]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_21_ok x hbox 6 [95, 21] Arc8Q95_21_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_22 : List (List Nat × List Tok) := (Arc8E165 ++ Arc8E166 ++ Arc8E167 ++ Arc8E168).filter (fun e => e.1.take 2 == [95, 22])

theorem Arc8Q95_22_cover : covers (badSides Arc8P) (Arc8Q95_22.map Prod.fst) 8 6 [95, 22] = true := by
  decide +kernel

theorem Arc8Q95_22_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_22 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E165_ok, Arc8E166_ok, Arc8E167_ok, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_22 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 22]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_22_ok x hbox 6 [95, 22] Arc8Q95_22_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

def Arc8Q95_23 : List (List Nat × List Tok) := (Arc8E168).filter (fun e => e.1.take 2 == [95, 23])

theorem Arc8Q95_23_cover : covers (badSides Arc8P) (Arc8Q95_23.map Prod.fst) 8 6 [95, 23] = true := by
  decide +kernel

theorem Arc8Q95_23_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q95_23 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E168_ok, Bool.and_self])

theorem Arc8Part95_23 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [95, 23]) x)
    (hlev : ∀ l, 2 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q95_23_ok x hbox 6 [95, 23] Arc8Q95_23_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
