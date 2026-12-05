module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2312_09999.ExtremalBlocks

/-!
# Definition and Connectivity of the Extremal Cactus-Block Graph

This module defines the $n$-vertex extremal block-gluing graph
`Papers.arxiv_2312_09999.extremalCycleModFourGraph` ($G_n$) for `n ≥ 1` by decomposing `n - 1`
into `extQ1 n` copies of `l13Graph` ($L_{13}$, block increment $12$), `extQ2 n` copies of
`l8Graph` ($L_8$, block increment $7$), `extQ3 n` triangles $K_3$ (block increment $2$), and
`extR3 n` bridges $K_2$ (block increment $1$) glued at the single root vertex `0`. It establishes
the block-embedding homomorphisms and proves that `extremalCycleModFourGraph n` is connected.

## Main declarations

* `Papers.arxiv_2312_09999.extQ1`, `Papers.arxiv_2312_09999.extR1`,
  `Papers.arxiv_2312_09999.extQ2`, `Papers.arxiv_2312_09999.extR2`,
  `Papers.arxiv_2312_09999.extQ3`, `Papers.arxiv_2312_09999.extR3`: Euclidean decomposition of
  `n - 1` into block counts.
* `Papers.arxiv_2312_09999.blockOfIdx`, `Papers.arxiv_2312_09999.blockKind`,
  `Papers.arxiv_2312_09999.l13Local`, `Papers.arxiv_2312_09999.l8Local`,
  `Papers.arxiv_2312_09999.extAdjB`: block assignment, local coordinates, and Boolean adjacency
  predicate for $G_n$.
* `Papers.arxiv_2312_09999.extremalCycleModFourGraph`,
  `Papers.arxiv_2312_09999.extremalCycleModFourGraph_def`,
  `Papers.arxiv_2312_09999.extremalCycleModFourGraph_adj`,
  `Papers.arxiv_2312_09999.instDecidableRelExtremalCycleModFourGraphAdj`: the $n$-vertex
  extremal graph $G_n$ for $n \ge 1$.
* `Papers.arxiv_2312_09999.connected_extremalCycleModFourGraph`: `extremalCycleModFourGraph n`
  is connected for $n \ge 1$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 4 (`\label{extremal}`, lines 635–644):
  `extremalCycleModFourGraph` and `connected_extremalCycleModFourGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-- Number of $L_{13}$ blocks ($12$-vertex increments) in `extremalCycleModFourGraph n`. -/
def extQ1 (n : ℕ) : ℕ := (n - 1) / 12

/-- Remainder of `n - 1` modulo $12$ used for smaller extremal blocks. -/
def extR1 (n : ℕ) : ℕ := (n - 1) % 12

/-- Number of $L_8$ blocks ($7$-vertex increments, $0$ or $1$) in `extremalCycleModFourGraph n`. -/
def extQ2 (n : ℕ) : ℕ := extR1 n / 7

/-- Remainder of `extR1 n` modulo $7$ used for triangles and bridges. -/
def extR2 (n : ℕ) : ℕ := extR1 n % 7

/-- Number of triangle $K_3$ blocks ($2$-vertex increments) in `extremalCycleModFourGraph n`. -/
def extQ3 (n : ℕ) : ℕ := extR2 n / 2

/-- Number of bridge $K_2$ blocks ($1$-vertex increments, $0$ or $1$) in
`extremalCycleModFourGraph n`. -/
def extR3 (n : ℕ) : ℕ := extR2 n % 2

/-- Arithmetic decomposition of `n ≥ 1` into block counts `extQ1`, `extQ2`, `extQ3`, `extR3`. -/
lemma ext_decomp (n : ℕ) (hn : 1 ≤ n) :
    12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n + extR3 n + 1 = n ∧
      extQ2 n ≤ 1 ∧ extQ3 n ≤ 3 ∧ extR3 n ≤ 1 := by
  have h1 : 12 * extQ1 n + extR1 n = n - 1 := Nat.div_add_mod (n - 1) 12
  have h2 : 7 * extQ2 n + extR2 n = extR1 n := Nat.div_add_mod (extR1 n) 7
  have h3 : 2 * extQ3 n + extR3 n = extR2 n := Nat.div_add_mod (extR2 n) 2
  have hr1 : extR1 n < 12 := Nat.mod_lt _ (by decide)
  have hr2 : extR2 n < 7 := Nat.mod_lt _ (by decide)
  have hr3 : extR3 n < 2 := Nat.mod_lt _ (by decide)
  have hq2 : extQ2 n ≤ 1 := by omega
  have hq3 : extQ3 n ≤ 3 := by omega
  omega

/-- Block index ($0$ for the root vertex, $1 \dots q_1 + q_2 + q_3 + r_3$ for non-root
vertices) in `extremalCycleModFourGraph n`. -/
def blockOfIdx (n : ℕ) (x : Fin n) : ℕ :=
  if x.val = 0 then 0
  else
    let k := x.val - 1
    let a1 := 12 * extQ1 n
    let a2 := a1 + 7 * extQ2 n
    let a3 := a2 + 2 * extQ3 n
    if k < a1 then 1 + k / 12
    else if k < a2 then 1 + extQ1 n
    else if k < a3 then 1 + extQ1 n + extQ2 n + (k - a2) / 2
    else 1 + extQ1 n + extQ2 n + extQ3 n

/-- Kind code of block `b` in `extremalCycleModFourGraph n`: `0` root, `1` for $L_{13}$, `2` for
$L_8$, `3` for $K_3$, and `4` for $K_2$. -/
def blockKind (n b : ℕ) : ℕ :=
  if b = 0 then 0
  else if b ≤ extQ1 n then 1
  else if b ≤ extQ1 n + extQ2 n then 2
  else if b ≤ extQ1 n + extQ2 n + extQ3 n then 3
  else 4

/-- Vertex embedding of the `i`-th $L_{13}$ block into `ℕ`, sending `0` to the root `0`. -/
def l13Embed (i : ℕ) (v : Fin 13) : ℕ :=
  if v.val = 0 then 0 else 1 + 12 * i + (v.val - 1)

/-- Vertex embedding of the $L_8$ block into `ℕ`, sending `0` to the root `0`. -/
def l8Embed (n : ℕ) (v : Fin 8) : ℕ :=
  if v.val = 0 then 0 else 1 + 12 * extQ1 n + (v.val - 1)

/-- Vertex embedding of the `j`-th triangle $K_3$ block into `ℕ`, sending `0` to the root `0`. -/
def k3Embed (n j : ℕ) (v : Fin 3) : ℕ :=
  if v.val = 0 then 0 else 1 + 12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1)

/-- Vertex embedding of the bridge $K_2$ block into `ℕ`, sending `0` to the root `0`. -/
def k2Embed (n : ℕ) (v : Fin 2) : ℕ :=
  if v.val = 0 then 0 else 1 + 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n

lemma l13Embed_zero (i : ℕ) : l13Embed i 0 = 0 := by simp [l13Embed]
lemma l8Embed_zero (n : ℕ) : l8Embed n 0 = 0 := by simp [l8Embed]
lemma k3Embed_zero (n j : ℕ) : k3Embed n j 0 = 0 := by simp [k3Embed]

lemma l13Embed_eq_zero_iff (i : ℕ) (v : Fin 13) : l13Embed i v = 0 ↔ v.val = 0 := by
  unfold l13Embed
  split_ifs with hv <;> omega

lemma l8Embed_eq_zero_iff (n : ℕ) (v : Fin 8) : l8Embed n v = 0 ↔ v.val = 0 := by
  unfold l8Embed
  split_ifs with hv <;> omega

lemma k3Embed_eq_zero_iff (n j : ℕ) (v : Fin 3) : k3Embed n j v = 0 ↔ v.val = 0 := by
  unfold k3Embed
  split_ifs with hv <;> omega

lemma k2Embed_one_ne_zero (n : ℕ) : k2Embed n 1 ≠ 0 := by
  unfold k2Embed
  simp

lemma l13Embed_lt {n i : ℕ} (hi : i < extQ1 n) (hn : 1 ≤ n) (v : Fin 13) :
    l13Embed i v < n := by
  have hd := (ext_decomp n hn).1
  unfold l13Embed
  split_ifs with hv
  · omega
  · have hv12 : v.val ≤ 12 := by omega
    omega

lemma l8Embed_lt {n : ℕ} (hq2 : extQ2 n = 1) (hn : 1 ≤ n) (v : Fin 8) :
    l8Embed n v < n := by
  have hd := (ext_decomp n hn).1
  unfold l8Embed
  split_ifs with hv
  · omega
  · have hv7 : v.val ≤ 7 := by omega
    omega

lemma k3Embed_lt {n j : ℕ} (hj : j < extQ3 n) (hn : 1 ≤ n) (v : Fin 3) :
    k3Embed n j v < n := by
  have hd := (ext_decomp n hn).1
  unfold k3Embed
  split_ifs with hv
  · omega
  · have hv2 : v.val ≤ 2 := by omega
    omega

lemma k2Embed_lt {n : ℕ} (hr3 : extR3 n = 1) (hn : 1 ≤ n) (v : Fin 2) :
    k2Embed n v < n := by
  have hd := (ext_decomp n hn).1
  unfold k2Embed
  split_ifs with hv <;> omega

lemma l13Embed_inj (i : ℕ) : Function.Injective (l13Embed i) := by
  intro a b h
  unfold l13Embed at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (ha.trans hb.symm)
  · omega
  · omega
  · exact Fin.ext (by omega)

lemma l8Embed_inj (n : ℕ) : Function.Injective (l8Embed n) := by
  intro a b h
  unfold l8Embed at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (ha.trans hb.symm)
  · omega
  · omega
  · exact Fin.ext (by omega)

lemma k3Embed_inj (n j : ℕ) : Function.Injective (k3Embed n j) := by
  intro a b h
  unfold k3Embed at h
  split_ifs at h with ha hb hb
  · exact Fin.ext (ha.trans hb.symm)
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- Local vertex coordinate inside an $L_{13}$ block for `v : Fin n`. -/
def l13Local {n : ℕ} (v : Fin n) : Fin 13 :=
  ⟨1 + (v.val - 1) % 12, by omega⟩

/-- Local vertex coordinate inside an $L_8$ block for `v : Fin n`. -/
def l8Local (n : ℕ) (v : Fin n) : Fin 8 :=
  ⟨1 + (v.val - 1 - 12 * extQ1 n) % 7, by omega⟩

/-- Boolean adjacency predicate defining `extremalCycleModFourGraph n`. -/
def extAdjB (n : ℕ) (u v : Fin n) : Bool :=
  if u.val = v.val then false
  else
    let bu := blockOfIdx n u
    let bv := blockOfIdx n v
    if u.val = 0 then
      match blockKind n bv with
      | 1 => decide (l13Graph.Adj 0 (l13Local v))
      | 2 => decide (l8Graph.Adj 0 (l8Local n v))
      | 3 => true
      | 4 => true
      | _ => false
    else if v.val = 0 then
      match blockKind n bu with
      | 1 => decide (l13Graph.Adj (l13Local u) 0)
      | 2 => decide (l8Graph.Adj (l8Local n u) 0)
      | 3 => true
      | 4 => true
      | _ => false
    else if bu != bv then false
    else
      match blockKind n bu with
      | 1 => decide (l13Graph.Adj (l13Local u) (l13Local v))
      | 2 => decide (l8Graph.Adj (l8Local n u) (l8Local n v))
      | 3 => true
      | _ => false

lemma blockOfIdx_pos {n : ℕ} {x : Fin n} (hx : x.val ≠ 0) :
    1 ≤ blockOfIdx n x := by
  unfold blockOfIdx
  simp only [hx, ↓reduceIte]
  split_ifs <;> omega

lemma blockOfIdx_eq_zero_iff {n : ℕ} {x : Fin n} :
    blockOfIdx n x = 0 ↔ x.val = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [blockOfIdx, h]⟩
  by_contra hx
  have := blockOfIdx_pos hx
  omega

private lemma blockOfIdx_le_total {n : ℕ} (hn : 1 ≤ n) (x : Fin n) :
    blockOfIdx n x ≤ extQ1 n + extQ2 n + extQ3 n + extR3 n := by
  have hd := (ext_decomp n hn).1
  have hq2 := (ext_decomp n hn).2.1
  have hq3 := (ext_decomp n hn).2.2.1
  have hr3 := (ext_decomp n hn).2.2.2
  unfold blockOfIdx
  by_cases hx : x.val = 0
  · simp [hx]
  simp only [hx, ↓reduceIte]
  by_cases h1 : x.val - 1 < 12 * extQ1 n
  · simp only [h1, ↓reduceIte]
    have : (x.val - 1) / 12 < extQ1 n := Nat.div_lt_of_lt_mul h1
    omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : x.val - 1 < 12 * extQ1 n + 7 * extQ2 n
  · simp only [h2, ↓reduceIte]
    have : extQ2 n = 1 := by
      by_contra h
      have : extQ2 n = 0 := by omega
      rw [this] at h2; omega
    omega
  simp only [h2, ↓reduceIte]
  by_cases h3 : x.val - 1 < 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n
  · simp only [h3, ↓reduceIte]
    have hlt : (x.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) / 2 < extQ3 n :=
      Nat.div_lt_of_lt_mul (by omega)
    omega
  simp only [h3, ↓reduceIte]
  have : extR3 n = 1 := by
    by_contra h
    have : extR3 n = 0 := by omega
    omega
  omega

lemma blockOfIdx_l13Embed {n i : ℕ} (hi : i < extQ1 n) (hn : 1 ≤ n) (v : Fin 13)
    (hv : v.val ≠ 0) :
    blockOfIdx n ⟨l13Embed i v, l13Embed_lt hi hn v⟩ = 1 + i := by
  unfold l13Embed blockOfIdx
  simp only [hv, ↓reduceIte]
  have hv12 : v.val - 1 < 12 := by omega
  have hne0 : 1 + 12 * i + (v.val - 1) ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hk : 1 + 12 * i + (v.val - 1) - 1 = 12 * i + (v.val - 1) := by omega
  have hlt : 12 * i + (v.val - 1) < 12 * extQ1 n := by omega
  simp only [hk, hlt, ↓reduceIte]
  have hdiv : (12 * i + (v.val - 1)) / 12 = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hv12]
    omega
  rw [hdiv]

lemma blockOfIdx_l8Embed {n : ℕ} (hq2 : extQ2 n = 1) (hn : 1 ≤ n) (v : Fin 8)
    (hv : v.val ≠ 0) :
    blockOfIdx n ⟨l8Embed n v, l8Embed_lt hq2 hn v⟩ = 1 + extQ1 n := by
  unfold l8Embed blockOfIdx
  simp only [hv, ↓reduceIte]
  have hne0 : 1 + 12 * extQ1 n + (v.val - 1) ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hk : 1 + 12 * extQ1 n + (v.val - 1) - 1 = 12 * extQ1 n + (v.val - 1) := by omega
  have hge : ¬ (12 * extQ1 n + (v.val - 1) < 12 * extQ1 n) := by omega
  have hlt : 12 * extQ1 n + (v.val - 1) < 12 * extQ1 n + 7 * extQ2 n := by rw [hq2]; omega
  simp only [hk, hge, hlt, ↓reduceIte]

lemma blockOfIdx_k3Embed {n j : ℕ} (hj : j < extQ3 n) (hn : 1 ≤ n) (v : Fin 3)
    (hv : v.val ≠ 0) :
    blockOfIdx n ⟨k3Embed n j v, k3Embed_lt hj hn v⟩ = 1 + extQ1 n + extQ2 n + j := by
  unfold k3Embed blockOfIdx
  simp only [hv, ↓reduceIte]
  have hv2 : v.val - 1 < 2 := by omega
  have hne0 : 1 + 12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1) ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hk : 1 + 12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1) - 1 =
      12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1) := by omega
  have h1 : ¬ (12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1) < 12 * extQ1 n) := by omega
  have h2 : ¬ (12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1) < 12 * extQ1 n + 7 * extQ2 n) := by
    omega
  have h3 : 12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1) <
      12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n := by omega
  simp only [hk, h1, h2, h3, ↓reduceIte]
  have hsub : 12 * extQ1 n + 7 * extQ2 n + 2 * j + (v.val - 1) -
      (12 * extQ1 n + 7 * extQ2 n) = 2 * j + (v.val - 1) := by omega
  have hdiv : (2 * j + (v.val - 1)) / 2 = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hv2]
    omega
  rw [hsub, hdiv]

lemma blockOfIdx_k2Embed {n : ℕ} (hr3 : extR3 n = 1) (hn : 1 ≤ n) :
    blockOfIdx n ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩ = 1 + extQ1 n + extQ2 n + extQ3 n := by
  unfold k2Embed blockOfIdx
  have hv : (1 : Fin 2).val ≠ 0 := by decide
  simp only [hv, ↓reduceIte]
  have hne0 : 1 + 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hk : 1 + 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n - 1 =
      12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n := by omega
  have h1 : ¬ (12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n < 12 * extQ1 n) := by omega
  have h2 : ¬ (12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n < 12 * extQ1 n + 7 * extQ2 n) := by omega
  have h3 : ¬ (12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n <
      12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n) := by omega
  simp only [hk, h1, h2, h3, ↓reduceIte]

private lemma extAdjB_symm (n : ℕ) (u v : Fin n) : extAdjB n u v = extAdjB n v u := by
  unfold extAdjB
  by_cases huv : u.val = v.val
  · simp [huv]
  have hvu : v.val ≠ u.val := Ne.symm huv
  simp only [huv, hvu, ↓reduceIte]
  by_cases hu0 : u.val = 0
  · have hv0 : v.val ≠ 0 := fun h ↦ huv (hu0.trans h.symm)
    simp only [hu0, hv0, ↓reduceIte]
    cases blockKind n (blockOfIdx n v) <;> simp [adj_comm]
  · simp only [hu0, ↓reduceIte]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
      cases blockKind n (blockOfIdx n u) <;> simp [adj_comm]
    · simp only [hv0, ↓reduceIte]
      by_cases hbuv : blockOfIdx n u = blockOfIdx n v
      · simp only [hbuv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hbuv]
        rcases hbk : blockKind n (blockOfIdx n u) with _ | _ | _ | _ | _
        · rfl
        · simp [adj_comm]
        · simp [adj_comm]
        · rfl
        · rfl
      · have h1 : (blockOfIdx n u != blockOfIdx n v) = true := by simp [hbuv]
        have h2 : (blockOfIdx n v != blockOfIdx n u) = true := by simp [Ne.symm hbuv]
        simp only [h1, h2, ↓reduceIte]

private lemma extAdjB_irrefl (n : ℕ) (u : Fin n) : extAdjB n u u = false := by
  simp [extAdjB]

/-- The $n$-vertex extremal graph $G_n$ avoiding cycles of length divisible by $4$ (gluing $q_1$
copies of $L_{13}$, $q_2$ copies of $L_8$, $q_3$ triangles $K_3$, and $r_3$ bridges $K_2$ at the
root vertex $0$). -/
def extremalCycleModFourGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := extAdjB n u v = true
  symm := ⟨fun _ _ h ↦ by rwa [extAdjB_symm]⟩
  loopless := ⟨fun _ h ↦ by simp [extAdjB_irrefl] at h⟩

lemma extremalCycleModFourGraph_def (n : ℕ) :
    extremalCycleModFourGraph n =
      { Adj := fun u v ↦ extAdjB n u v = true
        symm := ⟨fun _ _ h ↦ by rwa [extAdjB_symm]⟩
        loopless := ⟨fun _ h ↦ by simp [extAdjB_irrefl] at h⟩ } :=
  rfl

@[simp, grind =]
lemma extremalCycleModFourGraph_adj (n : ℕ) (u v : Fin n) :
    (extremalCycleModFourGraph n).Adj u v ↔ extAdjB n u v = true :=
  Iff.rfl

/-- Decidability of adjacency in `extremalCycleModFourGraph n`. -/
instance instDecidableRelExtremalCycleModFourGraphAdj (n : ℕ) :
    DecidableRel (extremalCycleModFourGraph n).Adj := fun u v ↦
  decidable_of_iff' _ (extremalCycleModFourGraph_adj n u v)

/-! ### 1. Block Membership and Adjacency Transport -/

private lemma blockKind_l13 {n i : ℕ} (hi : i < extQ1 n) :
    blockKind n (1 + i) = 1 := by
  unfold blockKind
  have h1 : 1 + i ≠ 0 := by omega
  have h2 : 1 + i ≤ extQ1 n := by omega
  simp only [h1, h2, ↓reduceIte]

private lemma blockKind_l8 {n : ℕ} (hq2 : extQ2 n = 1) :
    blockKind n (1 + extQ1 n) = 2 := by
  unfold blockKind
  have h1 : 1 + extQ1 n ≠ 0 := by omega
  have h2 : ¬ (1 + extQ1 n ≤ extQ1 n) := by omega
  have h3 : 1 + extQ1 n ≤ extQ1 n + extQ2 n := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private lemma blockKind_k3 {n j : ℕ} (hj : j < extQ3 n) :
    blockKind n (1 + extQ1 n + extQ2 n + j) = 3 := by
  unfold blockKind
  have h1 : 1 + extQ1 n + extQ2 n + j ≠ 0 := by omega
  have h2 : ¬ (1 + extQ1 n + extQ2 n + j ≤ extQ1 n) := by omega
  have h3 : ¬ (1 + extQ1 n + extQ2 n + j ≤ extQ1 n + extQ2 n) := by omega
  have h4 : 1 + extQ1 n + extQ2 n + j ≤ extQ1 n + extQ2 n + extQ3 n := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

private lemma blockKind_k2 {n : ℕ} :
    blockKind n (1 + extQ1 n + extQ2 n + extQ3 n) = 4 := by
  unfold blockKind
  have h1 : 1 + extQ1 n + extQ2 n + extQ3 n ≠ 0 := by omega
  have h2 : ¬ (1 + extQ1 n + extQ2 n + extQ3 n ≤ extQ1 n) := by omega
  have h3 : ¬ (1 + extQ1 n + extQ2 n + extQ3 n ≤ extQ1 n + extQ2 n) := by omega
  have h4 : ¬ (1 + extQ1 n + extQ2 n + extQ3 n ≤ extQ1 n + extQ2 n + extQ3 n) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

private lemma l13Local_l13Embed {n i : ℕ} (hi : i < extQ1 n) (hn : 1 ≤ n) (v : Fin 13)
    (hv : v.val ≠ 0) :
    l13Local ⟨l13Embed i v, l13Embed_lt hi hn v⟩ = v := by
  apply Fin.ext
  unfold l13Local l13Embed
  simp only [hv, ↓reduceIte]
  have h1 : 1 + 12 * i + (v.val - 1) - 1 = (v.val - 1) + i * 12 := by omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma l8Local_l8Embed {n : ℕ} (hq2 : extQ2 n = 1) (hn : 1 ≤ n) (v : Fin 8)
    (hv : v.val ≠ 0) :
    l8Local n ⟨l8Embed n v, l8Embed_lt hq2 hn v⟩ = v := by
  apply Fin.ext
  unfold l8Local l8Embed
  simp only [hv, ↓reduceIte]
  have h1 : 1 + 12 * extQ1 n + (v.val - 1) - 1 - 12 * extQ1 n = v.val - 1 := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

lemma l13Embed_adj {n i : ℕ} (hi : i < extQ1 n) (hn : 1 ≤ n) (a b : Fin 13) :
    (extremalCycleModFourGraph n).Adj ⟨l13Embed i a, l13Embed_lt hi hn a⟩
      ⟨l13Embed i b, l13Embed_lt hi hn b⟩ ↔ l13Graph.Adj a b := by
  rw [extremalCycleModFourGraph_adj]
  unfold extAdjB
  by_cases hab : a = b
  · subst hab; simp
  have hne : l13Embed i a ≠ l13Embed i b := fun h ↦ hab (l13Embed_inj i h)
  simp only [hne, ↓reduceIte]
  by_cases ha0 : a.val = 0
  · have ha' : a = 0 := Fin.ext ha0
    subst ha'
    have hb0 : b.val ≠ 0 := fun h ↦ hab (Fin.ext h).symm
    simp only [l13Embed_zero i, ↓reduceIte]
    have hbk := blockOfIdx_l13Embed hi hn b hb0
    rw [hbk, blockKind_l13 hi, l13Local_l13Embed hi hn b hb0]
    simp
  · have hEa0 : l13Embed i a ≠ 0 := by unfold l13Embed; simp only [ha0, ↓reduceIte]; omega
    simp only [hEa0, ↓reduceIte]
    by_cases hb0 : b.val = 0
    · have hb' : b = 0 := Fin.ext hb0
      subst hb'
      simp only [l13Embed_zero i, ↓reduceIte]
      have hbk := blockOfIdx_l13Embed hi hn a ha0
      rw [hbk, blockKind_l13 hi, l13Local_l13Embed hi hn a ha0]
      simp
    · have hEb0 : l13Embed i b ≠ 0 := by unfold l13Embed; simp only [hb0, ↓reduceIte]; omega
      simp only [hEb0, ↓reduceIte]
      have hbka := blockOfIdx_l13Embed hi hn a ha0
      have hbkb := blockOfIdx_l13Embed hi hn b hb0
      rw [hbka, hbkb]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, blockKind_l13 hi,
        l13Local_l13Embed hi hn a ha0, l13Local_l13Embed hi hn b hb0, decide_eq_true_eq]

lemma l8Embed_adj {n : ℕ} (hq2 : extQ2 n = 1) (hn : 1 ≤ n) (a b : Fin 8) :
    (extremalCycleModFourGraph n).Adj ⟨l8Embed n a, l8Embed_lt hq2 hn a⟩
      ⟨l8Embed n b, l8Embed_lt hq2 hn b⟩ ↔ l8Graph.Adj a b := by
  rw [extremalCycleModFourGraph_adj]
  unfold extAdjB
  by_cases hab : a = b
  · subst hab; simp
  have hne : l8Embed n a ≠ l8Embed n b := fun h ↦ hab (l8Embed_inj n h)
  simp only [hne, ↓reduceIte]
  by_cases ha0 : a.val = 0
  · have ha' : a = 0 := Fin.ext ha0
    subst ha'
    have hb0 : b.val ≠ 0 := fun h ↦ hab (Fin.ext h).symm
    simp only [l8Embed_zero n, ↓reduceIte]
    have hbk := blockOfIdx_l8Embed hq2 hn b hb0
    rw [hbk, blockKind_l8 hq2, l8Local_l8Embed hq2 hn b hb0]
    simp
  · have hEa0 : l8Embed n a ≠ 0 := by unfold l8Embed; simp only [ha0, ↓reduceIte]; omega
    simp only [hEa0, ↓reduceIte]
    by_cases hb0 : b.val = 0
    · have hb' : b = 0 := Fin.ext hb0
      subst hb'
      simp only [l8Embed_zero n, ↓reduceIte]
      have hbk := blockOfIdx_l8Embed hq2 hn a ha0
      rw [hbk, blockKind_l8 hq2, l8Local_l8Embed hq2 hn a ha0]
      simp
    · have hEb0 : l8Embed n b ≠ 0 := by unfold l8Embed; simp only [hb0, ↓reduceIte]; omega
      simp only [hEb0, ↓reduceIte]
      have hbka := blockOfIdx_l8Embed hq2 hn a ha0
      have hbkb := blockOfIdx_l8Embed hq2 hn b hb0
      rw [hbka, hbkb]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, blockKind_l8 hq2,
        l8Local_l8Embed hq2 hn a ha0, l8Local_l8Embed hq2 hn b hb0, decide_eq_true_eq]

lemma k3Embed_adj {n j : ℕ} (hj : j < extQ3 n) (hn : 1 ≤ n) (a b : Fin 3) :
    (extremalCycleModFourGraph n).Adj ⟨k3Embed n j a, k3Embed_lt hj hn a⟩
      ⟨k3Embed n j b, k3Embed_lt hj hn b⟩ ↔ a ≠ b := by
  rw [extremalCycleModFourGraph_adj]
  unfold extAdjB
  by_cases hab : a = b
  · subst hab; simp
  have hne : k3Embed n j a ≠ k3Embed n j b := fun h ↦ hab (k3Embed_inj n j h)
  simp only [hne, ↓reduceIte, iff_true_intro hab, iff_true]
  by_cases ha0 : a.val = 0
  · have ha' : a = 0 := Fin.ext ha0
    subst ha'
    have hb0 : b.val ≠ 0 := fun h ↦ hab (Fin.ext h).symm
    simp only [k3Embed_zero n j, ↓reduceIte]
    have hbk := blockOfIdx_k3Embed hj hn b hb0
    rw [hbk, blockKind_k3 hj]
    rfl
  · have hEa0 : k3Embed n j a ≠ 0 := by unfold k3Embed; simp only [ha0, ↓reduceIte]; omega
    simp only [hEa0, ↓reduceIte]
    by_cases hb0 : b.val = 0
    · have hb' : b = 0 := Fin.ext hb0
      subst hb'
      simp only [k3Embed_zero n j, ↓reduceIte]
      have hbk := blockOfIdx_k3Embed hj hn a ha0
      rw [hbk, blockKind_k3 hj]
      rfl
    · have hEb0 : k3Embed n j b ≠ 0 := by unfold k3Embed; simp only [hb0, ↓reduceIte]; omega
      simp only [hEb0, ↓reduceIte]
      have hbka := blockOfIdx_k3Embed hj hn a ha0
      have hbkb := blockOfIdx_k3Embed hj hn b hb0
      rw [hbka, hbkb]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, blockKind_k3 hj]

lemma k2Embed_adj_01 {n : ℕ} (hr3 : extR3 n = 1) (hn : 1 ≤ n) :
    (extremalCycleModFourGraph n).Adj ⟨0, hn⟩ ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩ := by
  rw [extremalCycleModFourGraph_adj]
  unfold extAdjB
  have hne : (0 : ℕ) ≠ k2Embed n 1 := by unfold k2Embed; simp; omega
  simp only [hne, ↓reduceIte]
  have hbk := blockOfIdx_k2Embed hr3 hn
  rw [hbk, blockKind_k2]
  rfl

lemma adj_same_block_or_zero {n : ℕ} {u v : Fin n}
    (hadj : (extremalCycleModFourGraph n).Adj u v) (hu0 : u.val ≠ 0) (hv0 : v.val ≠ 0) :
    blockOfIdx n u = blockOfIdx n v := by
  have huv : u.val ≠ v.val := fun h ↦
    (extremalCycleModFourGraph n).ne_of_adj hadj (Fin.ext h)
  rw [extremalCycleModFourGraph_adj] at hadj
  unfold extAdjB at hadj
  simp only [huv, hu0, hv0, ↓reduceIte] at hadj
  by_contra hne
  have hbeq : (blockOfIdx n u != blockOfIdx n v) = true := by simp [hne]
  simp only [hbeq, ↓reduceIte, Bool.false_eq_true] at hadj

lemma blockOfIdx_mem_l13 {n : ℕ} {u : Fin n} (hu0 : u.val ≠ 0)
    (hbu : 1 ≤ blockOfIdx n u) (hbu1 : blockOfIdx n u ≤ extQ1 n) :
    ∃ v : Fin 13, v.val ≠ 0 ∧ l13Embed (blockOfIdx n u - 1) v = u.val := by
  unfold blockOfIdx at hbu hbu1 ⊢
  simp only [hu0, ↓reduceIte] at hbu hbu1 ⊢
  by_cases h1 : u.val - 1 < 12 * extQ1 n
  · simp only [h1, ↓reduceIte] at hbu hbu1 ⊢
    have hmod_lt : (u.val - 1) % 12 < 12 := Nat.mod_lt _ (by decide)
    refine ⟨⟨1 + (u.val - 1) % 12, by omega⟩, by dsimp; omega, ?_⟩
    unfold l13Embed
    simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte]
    have hdm : 12 * ((u.val - 1) / 12) + (u.val - 1) % 12 = u.val - 1 :=
      Nat.div_add_mod (u.val - 1) 12
    have hdiv_lt : (u.val - 1) / 12 < extQ1 n := Nat.div_lt_of_lt_mul h1
    have hsub : 1 + (u.val - 1) / 12 - 1 = (u.val - 1) / 12 := by omega
    rw [hsub]
    have hge1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
    omega
  · simp only [h1, ↓reduceIte] at hbu1
    by_cases h2 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n
    · simp only [h2, ↓reduceIte] at hbu1; omega
    · simp only [h2, ↓reduceIte] at hbu1
      by_cases h3 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n
      · simp only [h3, ↓reduceIte] at hbu1; omega
      · simp only [h3, ↓reduceIte] at hbu1; omega

lemma blockOfIdx_mem_l8 {n : ℕ} (hn : 1 ≤ n) {u : Fin n} (hu0 : u.val ≠ 0)
    (hgt : extQ1 n < blockOfIdx n u) (hle : blockOfIdx n u ≤ extQ1 n + extQ2 n) :
    extQ2 n = 1 ∧ ∃ v : Fin 8, v.val ≠ 0 ∧ l8Embed n v = u.val := by
  have hq2_le := (ext_decomp n hn).2.1
  have hq2 : extQ2 n = 1 := by omega
  refine ⟨hq2, ?_⟩
  unfold blockOfIdx at hgt hle
  simp only [hu0, ↓reduceIte] at hgt hle
  by_cases h1 : u.val - 1 < 12 * extQ1 n
  · simp only [h1, ↓reduceIte] at hgt
    have : (u.val - 1) / 12 < extQ1 n := Nat.div_lt_of_lt_mul h1
    omega
  simp only [h1, ↓reduceIte] at hgt hle
  by_cases h2 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n
  · have hge : 12 * extQ1 n ≤ u.val - 1 := by omega
    have hlt8 : 1 + (u.val - 1 - 12 * extQ1 n) < 8 := by rw [hq2] at h2; omega
    refine ⟨⟨1 + (u.val - 1 - 12 * extQ1 n), hlt8⟩, by dsimp; omega, ?_⟩
    unfold l8Embed
    simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte]
    have hge1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
    omega
  · simp only [h2, ↓reduceIte] at hle
    by_cases h3 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n
    · simp only [h3, ↓reduceIte] at hle
      have hdiv_ge : 1 + extQ1 n + extQ2 n + (u.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) / 2 ≤
          extQ1 n + extQ2 n := hle
      omega
    · simp only [h3, ↓reduceIte] at hle
      have : 1 + extQ1 n + extQ2 n + extQ3 n ≤ extQ1 n + extQ2 n := hle
      omega

lemma blockOfIdx_mem_k3 {n : ℕ} {u : Fin n} (hu0 : u.val ≠ 0)
    (hgt : extQ1 n + extQ2 n < blockOfIdx n u)
    (hle : blockOfIdx n u ≤ extQ1 n + extQ2 n + extQ3 n) :
    ∃ j < extQ3 n, ∃ v : Fin 3,
      blockOfIdx n u = 1 + extQ1 n + extQ2 n + j ∧ v.val ≠ 0 ∧ k3Embed n j v = u.val := by
  unfold blockOfIdx at hgt hle ⊢
  simp only [hu0, ↓reduceIte] at hgt hle ⊢
  by_cases h1 : u.val - 1 < 12 * extQ1 n
  · simp only [h1, ↓reduceIte] at hgt
    have : (u.val - 1) / 12 < extQ1 n := Nat.div_lt_of_lt_mul h1
    omega
  simp only [h1, ↓reduceIte] at hgt hle ⊢
  by_cases h2 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n
  · simp only [h2, ↓reduceIte] at hgt
    omega
  simp only [h2, ↓reduceIte] at hgt hle ⊢
  by_cases h3 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n
  · simp only [h3, ↓reduceIte] at hgt hle ⊢
    have hge2 : 12 * extQ1 n + 7 * extQ2 n ≤ u.val - 1 := by omega
    have hsub_lt : u.val - 1 - (12 * extQ1 n + 7 * extQ2 n) < 2 * extQ3 n := by omega
    have hdiv_lt : (u.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) / 2 < extQ3 n :=
      Nat.div_lt_of_lt_mul hsub_lt
    have hmod_lt : (u.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) % 2 < 2 :=
      Nat.mod_lt _ (by decide)
    have hdm := Nat.div_add_mod (u.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) 2
    have hge1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
    refine ⟨(u.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) / 2, hdiv_lt,
      ⟨1 + (u.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) % 2, by omega⟩, rfl,
      by dsimp; omega, ?_⟩
    unfold k3Embed
    simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte]
    omega
  · simp only [h3, ↓reduceIte] at hle
    omega

lemma blockOfIdx_mem_k2 {n : ℕ} (hn : 1 ≤ n) {u : Fin n} (hu0 : u.val ≠ 0)
    (hgt : extQ1 n + extQ2 n + extQ3 n < blockOfIdx n u) :
    extR3 n = 1 ∧ blockOfIdx n u = 1 + extQ1 n + extQ2 n + extQ3 n ∧ u.val = k2Embed n 1 := by
  have hr3_le := (ext_decomp n hn).2.2.2
  have hle := blockOfIdx_le_total hn u
  have hr3 : extR3 n = 1 := by omega
  refine ⟨hr3, by omega, ?_⟩
  have hd := (ext_decomp n hn).1
  unfold blockOfIdx at hgt
  simp only [hu0, ↓reduceIte] at hgt
  by_cases h1 : u.val - 1 < 12 * extQ1 n
  · simp only [h1, ↓reduceIte] at hgt
    have : (u.val - 1) / 12 < extQ1 n := Nat.div_lt_of_lt_mul h1
    omega
  simp only [h1, ↓reduceIte] at hgt
  by_cases h2 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n
  · simp only [h2, ↓reduceIte] at hgt
    omega
  simp only [h2, ↓reduceIte] at hgt
  by_cases h3 : u.val - 1 < 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n
  · simp only [h3, ↓reduceIte] at hgt
    have : (u.val - 1 - (12 * extQ1 n + 7 * extQ2 n)) / 2 < extQ3 n :=
      Nat.div_lt_of_lt_mul (by omega)
    omega
  unfold k2Embed
  simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
  have hge3 : 12 * extQ1 n + 7 * extQ2 n + 2 * extQ3 n ≤ u.val - 1 := by omega
  have hge1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
  omega

/-! ### 2. Connectivity of `extremalCycleModFourGraph` -/

/-- Graph homomorphism embedding the `i`-th $L_{13}$ block into `extremalCycleModFourGraph n`. -/
def l13Hom (n i : ℕ) (hi : i < extQ1 n) (hn : 1 ≤ n) :
    l13Graph →g extremalCycleModFourGraph n where
  toFun v := ⟨l13Embed i v, l13Embed_lt hi hn v⟩
  map_rel' h := (l13Embed_adj hi hn _ _).mpr h

@[simp]
lemma l13Hom_apply (n i : ℕ) (hi : i < extQ1 n) (hn : 1 ≤ n) (v : Fin 13) :
    l13Hom n i hi hn v = ⟨l13Embed i v, l13Embed_lt hi hn v⟩ :=
  rfl

/-- Graph homomorphism embedding the $L_8$ block into `extremalCycleModFourGraph n`. -/
def l8Hom (n : ℕ) (hq2 : extQ2 n = 1) (hn : 1 ≤ n) :
    l8Graph →g extremalCycleModFourGraph n where
  toFun v := ⟨l8Embed n v, l8Embed_lt hq2 hn v⟩
  map_rel' h := (l8Embed_adj hq2 hn _ _).mpr h

@[simp]
lemma l8Hom_apply (n : ℕ) (hq2 : extQ2 n = 1) (hn : 1 ≤ n) (v : Fin 8) :
    l8Hom n hq2 hn v = ⟨l8Embed n v, l8Embed_lt hq2 hn v⟩ :=
  rfl

/-- Graph homomorphism embedding the `j`-th triangle $K_3$ into `extremalCycleModFourGraph n`. -/
def k3Hom (n j : ℕ) (hj : j < extQ3 n) (hn : 1 ≤ n) :
    completeGraph (Fin 3) →g extremalCycleModFourGraph n where
  toFun v := ⟨k3Embed n j v, k3Embed_lt hj hn v⟩
  map_rel' h := (k3Embed_adj hj hn _ _).mpr h

@[simp]
lemma k3Hom_apply (n j : ℕ) (hj : j < extQ3 n) (hn : 1 ≤ n) (v : Fin 3) :
    k3Hom n j hj hn v = ⟨k3Embed n j v, k3Embed_lt hj hn v⟩ :=
  rfl

/-- For `n ≥ 1`, `extremalCycleModFourGraph n` is connected. -/
theorem connected_extremalCycleModFourGraph (n : ℕ) (hn : 1 ≤ n) :
    (extremalCycleModFourGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  suffices h0 : ∀ w : Fin n, (extremalCycleModFourGraph n).Reachable ⟨0, hn⟩ w from
    (h0 u).symm.trans (h0 v)
  intro w
  by_cases hw0 : w.val = 0
  · exact (Fin.ext hw0 : w = ⟨0, hn⟩) ▸ Reachable.rfl
  have hbw_ge := blockOfIdx_pos hw0
  by_cases h1 : blockOfIdx n w ≤ extQ1 n
  · obtain ⟨x, _, hwx⟩ := blockOfIdx_mem_l13 hw0 hbw_ge h1
    have hi : blockOfIdx n w - 1 < extQ1 n := by omega
    have hr := (connected_l13Graph 0 x).map (l13Hom n (blockOfIdx n w - 1) hi hn)
    rwa [show (l13Hom n (blockOfIdx n w - 1) hi hn) 0 = ⟨0, hn⟩ from Fin.ext (l13Embed_zero _),
      show (l13Hom n (blockOfIdx n w - 1) hi hn) x = w from Fin.ext hwx] at hr
  · by_cases h2 : blockOfIdx n w ≤ extQ1 n + extQ2 n
    · obtain ⟨hq2, x, _, hwx⟩ := blockOfIdx_mem_l8 hn hw0 (by omega) h2
      have hr := (connected_l8Graph 0 x).map (l8Hom n hq2 hn)
      rwa [show (l8Hom n hq2 hn) 0 = ⟨0, hn⟩ from Fin.ext (l8Embed_zero n),
        show (l8Hom n hq2 hn) x = w from Fin.ext hwx] at hr
    · by_cases h3 : blockOfIdx n w ≤ extQ1 n + extQ2 n + extQ3 n
      · obtain ⟨j, hj, x, _, _, hwx⟩ := blockOfIdx_mem_k3 hw0 (by omega) h3
        have hr := (connected_top (V := Fin 3) 0 x).map (k3Hom n j hj hn)
        rwa [show (k3Hom n j hj hn) 0 = ⟨0, hn⟩ from Fin.ext (k3Embed_zero n j),
          show (k3Hom n j hj hn) x = w from Fin.ext hwx] at hr
      · obtain ⟨hr3, _, hwk⟩ := blockOfIdx_mem_k2 hn hw0 (by omega)
        rw [show w = ⟨k2Embed n 1, k2Embed_lt hr3 hn 1⟩ from Fin.ext hwk]
        exact (k2Embed_adj_01 hr3 hn).reachable

end Papers.arxiv_2312_09999
