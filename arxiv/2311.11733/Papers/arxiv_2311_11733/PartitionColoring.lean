module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", arXiv:2311.11733 (v1),
https://arxiv.org/abs/2311.11733 (CC-BY-4.0). Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2311_11733.RandomGraph

import Mathlib.Data.Fintype.BigOperators

/-!
# Vertex-Partition Construction for `r`-Unique Colourings in `G(n, p)`

Section 2 vertex-partition regime (`con_col24.tex:434-445`) for
Ghurumuruhan Ganesan, "Linearity Property of Unique Colourings in Random Graphs",
`arXiv:2311.11733v1`:

1. **Deterministic block colouring (`partitionBlock`, `partitionColoring`)**: partitioning `t * s`
   vertices of `Fin n` into `t` disjoint blocks of size `s = ⌊1 / p⌋₊`, colouring block `j` with
   colour `j` and remaining vertices with colour `t`, and proving that every block not containing
   `u` with **exactly one** `G`-neighbour of `u` contributes a distinct unique colour to
   `closedNeighborSet G u` (`uniqueColorCount_partitionColoring_ge`).
2. **Probabilistic singleton-row concentration (`prob_partitionColoring_rUnique_ge`)**: uniform
lower bound `s * p * (1 - p) ^ (s - 1) ≥ 1 / 20` across all
   `p ∈ (0, 1]`, mutual independence of row singleton indicators via `MeasurableEquiv.curry`, and
   Chernoff concentration showing `ℙ(χ_{U,r}(G) ≤ D₁ max(r, log n)) ≥ 1 - 1 / (2 n ^ γ)` whenever
   `1 ≤ r ≤ n p / 160`.

## Main declarations

- `Papers.arxiv_2311_11733.blockVertex`
- `Papers.arxiv_2311_11733.partitionBlock`
- `Papers.arxiv_2311_11733.partitionColoring`
- `Papers.arxiv_2311_11733.uniqueColorCount_partitionColoring_ge`
- `Papers.arxiv_2311_11733.prob_partitionColoring_rUnique_ge`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11733

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset SimpleGraph

/-- The `k`-th vertex inside block `j` of a `(t, s)`-partition of `Fin n` (`t * s ≤ n`). -/
def blockVertex {n t s : ℕ} (hts : t * s ≤ n) (j : Fin t) (k : Fin s) : Fin n :=
  ⟨j.1 * s + k.1, by
    have hj1 : (j.1 + 1) * s ≤ t * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt j.2)
    have hk : k.1 < s := k.2
    linarith⟩

private lemma blockVertex_injective {n t s : ℕ} (hts : t * s ≤ n) {p₁ p₂ : Fin t × Fin s}
    (h : blockVertex hts p₁.1 p₁.2 = blockVertex hts p₂.1 p₂.2) :
    p₁ = p₂ := by
  rcases p₁ with ⟨j₁, k₁⟩
  rcases p₂ with ⟨j₂, k₂⟩
  have hval : j₁.1 * s + k₁.1 = j₂.1 * s + k₂.1 := congrArg Fin.val h
  have hs : 0 < s := Nat.zero_lt_of_lt k₁.2
  have hj_eq : j₁.1 = j₂.1 := by
    have hd1 : (j₁.1 * s + k₁.1) / s = j₁.1 := by
      rw [mul_comm j₁.1 s, Nat.mul_add_div hs, Nat.div_eq_zero_iff.mpr (Or.inr k₁.2), add_zero]
    have hd2 : (j₂.1 * s + k₂.1) / s = j₂.1 := by
      rw [mul_comm j₂.1 s, Nat.mul_add_div hs, Nat.div_eq_zero_iff.mpr (Or.inr k₂.2), add_zero]
    rw [← hd1, ← hd2, hval]
  have hk_eq : k₁.1 = k₂.1 := by
    rw [hj_eq] at hval
    omega
  exact Prod.ext (Fin.ext hj_eq) (Fin.ext hk_eq)

/-- The `j`-th contiguous vertex block of size `s` in `Fin n` (`t * s ≤ n`). -/
def partitionBlock {n t s : ℕ} (hts : t * s ≤ n) (j : Fin t) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin s)).map
    ⟨fun k ↦ blockVertex hts j k,
      fun k₁ k₂ h ↦ by
        have hp := blockVertex_injective hts (p₁ := (j, k₁)) (p₂ := (j, k₂)) h
        exact (Prod.mk.inj hp).2⟩

@[simp]
theorem card_partitionBlock {n t s : ℕ} (hts : t * s ≤ n) (j : Fin t) :
    #(partitionBlock hts j) = s := by
  simp [partitionBlock]

private lemma mem_partitionBlock_iff_div {n t s : ℕ} (hts : t * s ≤ n) (hs : 0 < s)
    (j : Fin t) (v : Fin n) :
    v ∈ partitionBlock hts j ↔ v.1 < t * s ∧ v.1 / s = j.1 := by
  simp only [partitionBlock, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and, blockVertex]
  constructor
  · rintro ⟨k, rfl⟩
    have hj1 : (j.1 + 1) * s ≤ t * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt j.2)
    have hlt : j.1 * s + k.1 < t * s := by
      have hk : k.1 < s := k.2
      linarith
    refine ⟨hlt, ?_⟩
    change (j.1 * s + k.1) / s = j.1
    rw [mul_comm j.1 s, Nat.mul_add_div hs, Nat.div_eq_zero_iff.mpr (Or.inr k.2), add_zero]
  · rintro ⟨hlt, hdiv⟩
    refine ⟨⟨v.1 % s, Nat.mod_lt v.1 hs⟩, Fin.ext ?_⟩
    change j.1 * s + v.1 % s = v.1
    rw [← hdiv, mul_comm]
    exact Nat.div_add_mod v.1 s

/-- Deterministic `(t + 1)`-colouring assigning colour `j` (`0 ≤ j < t`) to block `j` and colour
`t` to all remaining vertices of `Fin n` (`con_col24.tex:436`). -/
def partitionColoring (n t s : ℕ) (v : Fin n) : Fin (t + 1) :=
  if h : 0 < s ∧ v.1 < t * s then
    ⟨v.1 / s, Nat.lt_succ_of_lt ((Nat.div_lt_iff_lt_mul h.1).mpr h.2)⟩
  else
    ⟨t, Nat.lt_succ_self t⟩

private lemma partitionColoring_eq_block_iff {n t s : ℕ} (hts : t * s ≤ n) (hs : 0 < s)
    (j : Fin t) (v : Fin n) :
    partitionColoring n t s v = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ↔ v ∈ partitionBlock hts j := by
  rw [mem_partitionBlock_iff_div hts hs j v]
  unfold partitionColoring
  split_ifs with h
  · simp [Fin.ext_iff, h.2]
  · have hnlt : ¬ v.1 < t * s := fun hv ↦ h ⟨hs, hv⟩
    simp [Fin.ext_iff, hnlt, j.2.ne']

/-- Deterministic block-uniqueness bound (`con_col24.tex:436-443`): for any vertex `u`, every block
`V_j` not containing `u` that contains **exactly one** neighbour of `u` contributes a distinct
unique colour in `closedNeighborSet G u` under `partitionColoring n t s`. -/
theorem uniqueColorCount_partitionColoring_ge {n t s : ℕ} (hts : t * s ≤ n) (hs : 0 < s)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    #((Finset.univ : Finset (Fin t)).filter fun j ↦
      u ∉ partitionBlock hts j ∧
        #((partitionBlock hts j).filter fun w ↦ G.Adj u w) = 1) ≤
      uniqueColorCount (closedNeighborSet G u) (partitionColoring n t s) := by
  classical
  let goodJ : Finset (Fin t) :=
    Finset.univ.filter fun j ↦
      u ∉ partitionBlock hts j ∧
        #((partitionBlock hts j).filter fun w ↦ G.Adj u w) = 1
  have hex_w : ∀ j : {j : Fin t // j ∈ goodJ},
      ∃ w : Fin n, (partitionBlock hts j.1).filter (fun x ↦ G.Adj u x) = {w} := by
    intro j
    exact Finset.card_eq_one.mp (Finset.mem_filter.mp j.2).2.2
  choose wOf hwOf using hex_w
  have hw_uniq : ∀ j : {j : Fin t // j ∈ goodJ},
      wOf j ∈ uniqueVertexSet (closedNeighborSet G u) (partitionColoring n t s) := by
    intro j
    have hj_not : u ∉ partitionBlock hts j.1 := (Finset.mem_filter.mp j.2).2.1
    have hw_mem : wOf j ∈ (partitionBlock hts j.1).filter (fun x ↦ G.Adj u x) := by
      rw [hwOf j]
      exact Finset.mem_singleton_self _
    obtain ⟨hw_blk, hw_adj⟩ := Finset.mem_filter.mp hw_mem
    have hw_col : partitionColoring n t s (wOf j) = ⟨j.1.1, Nat.lt_succ_of_lt j.1.2⟩ :=
      (partitionColoring_eq_block_iff hts hs j.1 (wOf j)).mpr hw_blk
    refine ⟨Or.inr hw_adj, fun z hz hne hcol ↦ hne ?_⟩
    have hz_col : partitionColoring n t s z = ⟨j.1.1, Nat.lt_succ_of_lt j.1.2⟩ :=
      hcol.symm.trans hw_col
    have hz_blk : z ∈ partitionBlock hts j.1 :=
      (partitionColoring_eq_block_iff hts hs j.1 z).mp hz_col
    rcases hz with rfl | hz_adj
    · exact absurd hz_blk hj_not
    · have hz_filt : z ∈ (partitionBlock hts j.1).filter (fun x ↦ G.Adj u x) :=
        Finset.mem_filter.mpr ⟨hz_blk, hz_adj⟩
      rw [hwOf j, Finset.mem_singleton] at hz_filt
      exact hz_filt
  have hw_inj : Injective wOf := by
    intro j₁ j₂ hweq
    have hw1 : wOf j₁ ∈ partitionBlock hts j₁.1 := by
      have hm : wOf j₁ ∈ (partitionBlock hts j₁.1).filter (fun x ↦ G.Adj u x) := by
        rw [hwOf j₁]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hm).1
    have hw2 : wOf j₁ ∈ partitionBlock hts j₂.1 := by
      rw [hweq]
      have hm : wOf j₂ ∈ (partitionBlock hts j₂.1).filter (fun x ↦ G.Adj u x) := by
        rw [hwOf j₂]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hm).1
    have hd1 := (mem_partitionBlock_iff_div hts hs j₁.1 (wOf j₁)).mp hw1
    have hd2 := (mem_partitionBlock_iff_div hts hs j₂.1 (wOf j₁)).mp hw2
    exact Subtype.ext (Fin.ext (hd1.2.symm.trans hd2.2))
  calc
    #goodJ = Fintype.card {j : Fin t // j ∈ goodJ} := (Fintype.card_coe goodJ).symm
    _ = (Set.range wOf).ncard := by
      rw [Set.ncard_range_of_injective hw_inj, Nat.card_eq_fintype_card]
    _ ≤ (uniqueVertexSet (closedNeighborSet G u) (partitionColoring n t s)).ncard :=
      Set.ncard_le_ncard
        (fun _ ⟨j, hj⟩ ↦ hj ▸ hw_uniq j)
        (Set.toFinite _)
    _ = uniqueColorCount (closedNeighborSet G u) (partitionColoring n t s) := rfl

private lemma card_blocks_not_containing_ge {n t s : ℕ} (hts : t * s ≤ n) (hs : 0 < s)
    (u : Fin n) :
    t - 1 ≤ #((Finset.univ : Finset (Fin t)).filter fun j ↦ u ∉ partitionBlock hts j) := by
  classical
  have hle1 : #((Finset.univ : Finset (Fin t)).filter fun j ↦ u ∈ partitionBlock hts j) ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    have hd1 := (mem_partitionBlock_iff_div hts hs j₁ u).mp (Finset.mem_filter.mp hj₁).2
    have hd2 := (mem_partitionBlock_iff_div hts hs j₂ u).mp (Finset.mem_filter.mp hj₂).2
    exact Fin.ext (hd1.2.symm.trans hd2.2)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin t)))
    (p := fun j : Fin t ↦ u ∈ partitionBlock hts j)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  omega

private lemma row_singleton_true_prob (s : ℕ) (p : unitInterval) :
    (edgeBernoulliProd (Fin s) p).real
      {σ : Fin s → Bool | #(Finset.univ.filter fun k : Fin s ↦ σ k = true) = 1} =
      (s : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (s - 1) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hempty : {σ : Fin 0 → Bool |
        #(Finset.univ.filter fun k : Fin 0 ↦ σ k = true) = 1} = ∅ := by
      ext σ
      simp
    rw [hempty]
    simp
  · let singleAt : Fin s → (Fin s → Bool) := fun k₀ k ↦ decide (k = k₀)
    have hinj : Injective singleAt := by
      intro k₁ k₂ h
      have h1 : singleAt k₁ k₁ = true := by simp [singleAt]
      rw [h] at h1
      simpa [singleAt] using h1.symm
    have hset : {σ : Fin s → Bool | #(Finset.univ.filter fun k : Fin s ↦ σ k = true) = 1} =
        ⋃ k₀ ∈ (Finset.univ : Finset (Fin s)), ({singleAt k₀} : Set (Fin s → Bool)) := by
      ext σ
      simp only [Set.mem_ofPred_eq, Finset.card_eq_one, Set.mem_iUnion, Finset.mem_univ,
        exists_prop, true_and, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k₀, hk₀⟩
        refine ⟨k₀, funext fun k ↦ ?_⟩
        have hiff : σ k = true ↔ k = k₀ := by
          have hmem :
              k ∈ Finset.univ.filter (fun i : Fin s ↦ σ i = true) ↔
                k ∈ ({k₀} : Finset (Fin s)) := by
            rw [hk₀]
          simpa using hmem
        exact Bool.eq_iff_iff.mpr (by simpa [singleAt] using hiff)
      · rintro ⟨k₀, rfl⟩
        refine ⟨k₀, ?_⟩
        ext k
        simp [singleAt]
    have hmass : ∀ k₀ : Fin s,
        (edgeBernoulliProd (Fin s) p).real {singleAt k₀} =
          (p : ℝ) * (1 - (p : ℝ)) ^ (s - 1) := by
      intro k₀
      rw [measureReal_def, edgeBernoulliProd_def, Measure.infinitePi_singleton_of_fintype,
        ENNReal.toReal_prod]
      have hfac : ∀ k : Fin s,
          (bernoulliMeasure true false p {singleAt k₀ k}).toReal =
            if k = k₀ then (p : ℝ) else 1 - (p : ℝ) := by
        intro k
        by_cases hk : k = k₀
        · simp [singleAt, hk]
        · simp [singleAt, hk]
      simp_rw [hfac]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      simp only [↓reduceIte]
      have herase : ∏ x ∈ Finset.univ.erase k₀,
          (if x = k₀ then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (s - 1) := by
        calc
          _ = ∏ _x ∈ Finset.univ.erase k₀, (1 - (p : ℝ)) :=
            Finset.prod_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
          _ = (1 - (p : ℝ)) ^ #(Finset.univ.erase k₀) := Finset.prod_const _
          _ = (1 - (p : ℝ)) ^ (s - 1) := by simp
      rw [herase]
    rw [hset, measureReal_biUnion_finset
      (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne))
      (fun k₀ _ ↦ measurableSet_singleton _)]
    simp_rw [hmass]
    simp [mul_assoc]

private lemma block_alpha_ge_one_twentieth {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    let s : ℕ := ⌊1 / (p : ℝ)⌋₊
    1 ≤ s ∧ (s : ℝ) * (p : ℝ) ≤ 1 ∧
      (1 / 20 : ℝ) ≤ (s : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (s - 1) := by
  dsimp only
  set s : ℕ := ⌊1 / (p : ℝ)⌋₊
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have h1p_ge1 : 1 ≤ 1 / (p : ℝ) := (one_le_div hp0).mpr hp1
  have hs_pos : 1 ≤ s := Nat.floor_pos.mpr h1p_ge1
  have hs_le : (s : ℝ) ≤ 1 / (p : ℝ) := Nat.floor_le (by positivity)
  have hsp_le1 : (s : ℝ) * (p : ℝ) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hs_le hp0.le
    rwa [one_div_mul_cancel hp0.ne'] at hm
  refine ⟨hs_pos, hsp_le1, ?_⟩
  by_cases hhalf : (1 / 2 : ℝ) < (p : ℝ)
  · have h1p_lt2 : 1 / (p : ℝ) < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
    have hs_eq1 : s = 1 := by
      have hlt2 : s < 2 := (Nat.floor_lt (by positivity)).mpr h1p_lt2
      omega
    rw [hs_eq1]
    norm_num
    linarith
  · push Not at hhalf
    have hsp_gt : 1 - (p : ℝ) < (s : ℝ) * (p : ℝ) := by
      have hlt : 1 / (p : ℝ) - 1 < (s : ℝ) := Nat.sub_one_lt_floor (1 / (p : ℝ))
      have hm := mul_lt_mul_of_pos_right hlt hp0
      rwa [sub_mul, one_div_mul_cancel hp0.ne', one_mul] at hm
    have hsp_half : (1 / 2 : ℝ) ≤ (s : ℝ) * (p : ℝ) := by linarith
    have hexp_le_one_sub : Real.exp (-2 * (p : ℝ)) ≤ 1 - (p : ℝ) := by
      have h1 : 1 + 2 * (p : ℝ) ≤ Real.exp (2 * (p : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * (p : ℝ))]
      have h2 : 1 ≤ (1 - (p : ℝ)) * (1 + 2 * (p : ℝ)) := by
        nlinarith
      have h3 : 1 ≤ (1 - (p : ℝ)) * Real.exp (2 * (p : ℝ)) :=
        h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-2 * (p : ℝ))).le
      have hcancel : Real.exp (2 * (p : ℝ)) * Real.exp (-2 * (p : ℝ)) = 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [one_mul, mul_assoc, hcancel, mul_one] at hmul
      exact hmul
    have hpow_ge : Real.exp (-2 : ℝ) ≤ (1 - (p : ℝ)) ^ (s - 1) := by
      calc
        Real.exp (-2 : ℝ) ≤ Real.exp (-2 * (((s - 1 : ℕ) : ℝ) * (p : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hsub_le : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
          have hm : ((s - 1 : ℕ) : ℝ) * (p : ℝ) ≤ 1 :=
            (mul_le_mul_of_nonneg_right hsub_le hp0.le).trans hsp_le1
          linarith
        _ = (Real.exp (-2 * (p : ℝ))) ^ (s - 1) := by
          rw [← Real.exp_nat_mul]
          ring_nf
        _ ≤ (1 - (p : ℝ)) ^ (s - 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_le_one_sub (s - 1)
    have hexp_neg2 : (1 / 10 : ℝ) ≤ Real.exp (-2 : ℝ) := by
      have hq : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h8 : (3 / 4 : ℝ) ^ 8 ≤ Real.exp (-2 : ℝ) := by
        calc
          (3 / 4 : ℝ) ^ 8 ≤ Real.exp (-1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hq 8
          _ = Real.exp (8 * (-1 / 4 : ℝ)) := (Real.exp_nat_mul (-1 / 4 : ℝ) 8).symm
          _ = Real.exp (-2 : ℝ) := by ring_nf
      linarith [show (1 / 10 : ℝ) ≤ (3 / 4 : ℝ) ^ 8 by norm_num]
    nlinarith

private lemma measurePreserving_curry_edgeBernoulliProd (α β : Type*) [Fintype α] [Finite β]
    (p : unitInterval) :
    MeasurePreserving (MeasurableEquiv.curry α β Bool)
      (edgeBernoulliProd (α × β) p)
      (Measure.pi fun _ : α ↦ edgeBernoulliProd β p) := by
  classical
  cases nonempty_fintype β
  have hm : Measurable (MeasurableEquiv.curry α β Bool) :=
    (MeasurableEquiv.curry α β Bool).measurable
  refine ⟨hm, ?_⟩
  have hsingle : ∀ τ : α → β → Bool,
      (edgeBernoulliProd (α × β) p).map (MeasurableEquiv.curry α β Bool) {τ} =
        (Measure.pi fun _ : α ↦ edgeBernoulliProd β p) {τ} := by
    intro τ
    rw [Measure.map_apply hm (measurableSet_singleton τ), Measure.pi_singleton]
    have hpre : (MeasurableEquiv.curry α β Bool) ⁻¹' ({τ} : Set (α → β → Bool)) =
        {Function.uncurry τ} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ h.symm ▸ rfl⟩
    rw [hpre, edgeBernoulliProd_def, Measure.infinitePi_singleton_of_fintype]
    simp_rw [edgeBernoulliProd_def, Measure.infinitePi_singleton_of_fintype]
    rw [← Fintype.prod_prod_type']
    rfl
  ext A _
  let sA : Finset (α → β → Bool) := A.toFinite.toFinset
  have hU : A = ⋃ g ∈ sA, ({g} : Set (α → β → Bool)) := by
    ext g
    simp [sA]
  rw [hU, measure_biUnion_finset (fun g _ g' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun g _ ↦ measurableSet_singleton g),
    measure_biUnion_finset (fun g _ g' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun g _ ↦ measurableSet_singleton g)]
  exact Finset.sum_congr rfl fun g _ ↦ hsingle g

/-- Vertex-partition regime (`\label{cherru}`, `con_col24.tex:434-445`): for every `γ > 0`, there
exist constants `M₁ > 0` and `D₁ > 0` such that whenever `n ≥ 2`, `p : unitInterval` satisfies
`p ≥ M₁ * log n / n`, and `1 ≤ r ≤ n * p / 160`, `partitionColoring` witnesses
`ℙ(χ_{U,r}(G) ≤ D₁ max(r, log n)) ≥ 1 - 1 / (2 * n ^ γ)`. -/
theorem prob_partitionColoring_rUnique_ge {γ : ℝ} (hγ : 0 < γ) :
    ∃ M₁ > 0, ∃ D₁ > 0, ∀ (n : ℕ), 2 ≤ n → ∀ (p : unitInterval) (r : ℝ),
      M₁ * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) →
      1 ≤ r → r ≤ (n : ℝ) * (p : ℝ) / 160 →
      1 - 1 / (2 * (n : ℝ) ^ γ) ≤
        G(Fin n, p).real
          {G | (rUniqueChromaticNumber G r : ℝ) ≤ D₁ * max r (Real.log (n : ℝ))} := by
  let K : ℝ := 16 * (γ + 2)
  have hK_pos : 0 < K := by positivity
  let M₁ : ℝ := 160 * K + 16
  have hM₁_pos : 0 < M₁ := by positivity
  let D₁ : ℝ := 80 * K + 120
  have hD₁_pos : 0 < D₁ := by positivity
  refine ⟨M₁, hM₁_pos, D₁, hD₁_pos, fun n hn p r hp hr1 hr_up ↦ ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnp_ge : M₁ * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hp hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hm
  have hp0 : 0 < (p : ℝ) := by
    have hpos_lhs : 0 < M₁ * Real.log (n : ℝ) := mul_pos hM₁_pos hlog_pos
    nlinarith [unitInterval.nonneg p]
  set s : ℕ := ⌊1 / (p : ℝ)⌋₊
  obtain ⟨hs_pos, hsp_le1, halpha_ge⟩ := block_alpha_ge_one_twentieth hp0
  set B : ℝ := max r (K * Real.log (n : ℝ))
  have hB_ge1 : 1 ≤ B := hr1.trans (le_max_left _ _)
  set t : ℕ := ⌈40 * B⌉₊ + 1
  have ht_sub1_ge : 40 * B ≤ ((t - 1 : ℕ) : ℝ) := by
    have htsub : t - 1 = ⌈40 * B⌉₊ := by omega
    rw [htsub]
    exact Nat.le_ceil _
  have ht_le_np : (t : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    have hB_le_np : B ≤ (n : ℝ) * (p : ℝ) / 160 := by
      dsimp only [B]
      rw [max_le_iff]
      refine ⟨hr_up, ?_⟩
      have hKM : 160 * K ≤ M₁ := by
        dsimp only [M₁]
        linarith
      have h1 : 160 * (K * Real.log (n : ℝ)) ≤ M₁ * Real.log (n : ℝ) := by nlinarith
      linarith
    have h40B : 40 * B ≤ (n : ℝ) * (p : ℝ) / 4 := by linarith
    have hceil_lt : (⌈40 * B⌉₊ : ℝ) < 40 * B + 1 := Nat.ceil_lt_add_one (by positivity)
    have hnp_ge8 : 8 ≤ (n : ℝ) * (p : ℝ) := by
      have hlog_half : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
        have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
          have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
            linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
          have hsq : (9 / 16 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
            calc
              (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
              _ ≤ Real.exp (-1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
              _ = Real.exp (2 * (-1 / 4 : ℝ)) := (Real.exp_nat_mul (-1 / 4 : ℝ) 2).symm
              _ = Real.exp (-1 / 2 : ℝ) := by ring_nf
          have hprod := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (1 / 2 : ℝ)).le
          rw [← Real.exp_add] at hprod
          norm_num at hprod
          linarith
        exact Real.exp_lt_exp.mp (by
          rw [Real.exp_log hn_pos]
          exact hexp.trans_le h2le)
      have hM16 : 16 ≤ M₁ := by
        dsimp only [M₁]
        linarith
      nlinarith
    push_cast [t]
    linarith
  have hts : t * s ≤ n := by
    have hreal : ((t * s : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hm := mul_le_mul ht_le_np (Nat.floor_le (by positivity) : (s : ℝ) ≤ 1 / (p : ℝ))
        (Nat.cast_nonneg s) (by positivity)
      have hrhs : ((n : ℝ) * (p : ℝ)) * (1 / (p : ℝ)) = (n : ℝ) := by field_simp [hp0.ne']
      linarith
    exact_mod_cast hreal
  have hcol_le : ((t + 1 : ℕ) : ℝ) ≤ D₁ * max r (Real.log (n : ℝ)) := by
    have hB_le : B ≤ max (1 : ℝ) K * max r (Real.log (n : ℝ)) := by
      dsimp only [B]
      have hK1 : 1 ≤ K := by
        dsimp only [K]
        linarith
      rw [max_eq_right hK1]
      rcases le_total r (Real.log (n : ℝ)) with hrl | hlr
      · rw [max_eq_right hrl]
        exact max_le (hrl.trans (le_mul_of_one_le_left hlog_pos.le hK1)) le_rfl
      · rw [max_eq_left hlr]
        exact max_le (le_mul_of_one_le_left (by linarith) hK1)
          (mul_le_mul_of_nonneg_left hlr hK_pos.le)
    have hK1 : 1 ≤ K := by
      dsimp only [K]
      linarith
    rw [max_eq_right hK1] at hB_le
    have hmax_ge1 : 1 ≤ max r (Real.log (n : ℝ)) := hr1.trans (le_max_left _ _)
    have hceil_lt : (⌈40 * B⌉₊ : ℝ) ≤ 40 * B + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have ht1_cast : ((t + 1 : ℕ) : ℝ) = (⌈40 * B⌉₊ : ℝ) + 2 := by
      dsimp only [t]
      push_cast
      ring
    rw [ht1_cast]
    dsimp only [D₁]
    nlinarith
  have hbad_vertex : ∀ u : Fin n,
      G(Fin n, p).real {G | (uniqueColorCount (closedNeighborSet G u)
        (partitionColoring n t s) : ℝ) < r} ≤
        Real.exp (-(γ + 2) * Real.log (n : ℝ)) := by
    intro u
    let Jset : Finset (Fin t) := Finset.univ.filter fun j ↦ u ∉ partitionBlock hts j
    let Ju : Type := {j : Fin t // j ∈ Jset}
    have hJu_card : t - 1 ≤ Fintype.card Ju := by
      rw [Fintype.card_coe]
      exact card_blocks_not_containing_ge hts hs_pos u
    let pairEmb : Ju × Fin s ↪ NonDiagPair (Fin n) :=
      ⟨fun ⟨j, k⟩ ↦ ⟨s(u, blockVertex hts j.1 k), by
          rw [Sym2.mk_isDiag_iff]
          intro heq
          have hmem : u ∈ partitionBlock hts j.1 := by
            rw [heq]
            exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
          exact (Finset.mem_filter.mp j.2).2 hmem⟩,
        fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h ↦ by
          have hs_eq : (s(u, blockVertex hts j₁.1 k₁) : Sym2 (Fin n)) =
              s(u, blockVertex hts j₂.1 k₂) := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hs_eq with ⟨_, hbw⟩ | ⟨huw, _⟩
          · have hp := blockVertex_injective hts (p₁ := (j₁.1, k₁)) (p₂ := (j₂.1, k₂)) hbw
            exact Prod.ext (Subtype.ext (Prod.mk.inj hp).1) (Prod.mk.inj hp).2
          · exfalso
            have hmem : u ∈ partitionBlock hts j₂.1 := by
              rw [huw]
              exact Finset.mem_map.mpr ⟨k₂, Finset.mem_univ k₂, rfl⟩
            exact (Finset.mem_filter.mp j₂.2).2 hmem⟩
    let S_edges : Set (NonDiagPair (Fin n)) := Set.range pairEmb
    let eqv_edges : (Ju × Fin s) ≃ S_edges := Equiv.ofInjective pairEmb pairEmb.injective
    let projRows : SimpleGraph (Fin n) → (Ju → Fin s → Bool) :=
      (MeasurableEquiv.curry Ju (Fin s) Bool) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Ju × Fin s ↦ Bool) eqv_edges.symm) ∘
        S_edges.domRestrict ∘ (edgeConfigMeasurableEquiv (Fin n)).symm
    have hmp_rows : MeasurePreserving projRows G(Fin n, p)
        (Measure.pi fun _ : Ju ↦ edgeBernoulliProd (Fin s) p) := by
      have hm_dom : Measurable (S_edges.domRestrict :
          (NonDiagPair (Fin n) → Bool) → (S_edges → Bool)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      have hmp1 := measurePreserving_edgeConfigEquiv_symm (Fin n) p
      have hmp2 : MeasurePreserving S_edges.domRestrict
          (edgeBernoulliProd (NonDiagPair (Fin n)) p) (edgeBernoulliProd S_edges p) :=
        ⟨hm_dom, by
          rw [edgeBernoulliProd_def, edgeBernoulliProd_def]
          exact Measure.infinitePi_map_restrict' _⟩
      have hmp3 : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : Ju × Fin s ↦ Bool) eqv_edges.symm)
          (edgeBernoulliProd S_edges p) (edgeBernoulliProd (Ju × Fin s) p) :=
        ⟨(MeasurableEquiv.piCongrLeft _ _).measurable, by
          rw [edgeBernoulliProd_def, edgeBernoulliProd_def]
          exact Measure.infinitePi_map_piCongrLeft
            (fun _ : Ju × Fin s ↦ bernoulliMeasure true false p) eqv_edges.symm⟩
      have hmp4 := measurePreserving_curry_edgeBernoulliProd Ju (Fin s) p
      exact hmp4.comp (hmp3.comp (hmp2.comp hmp1))
    let rowFn : (Fin s → Bool) → ℝ := fun σ ↦
      if #(Finset.univ.filter fun k : Fin s ↦ σ k = true) = 1 then 1 else 0
    let Y : Ju → (Ju → Fin s → Bool) → ℝ := fun j τ ↦ rowFn (τ j)
    let P_u : Measure (Ju → Fin s → Bool) := Measure.pi fun _ : Ju ↦ edgeBernoulliProd (Fin s) p
    have hY_indep : iIndepFun Y P_u :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ rowFn)
        (fun _ ↦ measurable_of_countable _)
    have hY_meas : ∀ j : Ju, AEMeasurable (Y j) P_u :=
      fun j ↦ ((measurable_of_countable rowFn).comp (measurable_pi_apply j)).aemeasurable
    have hY_01 : ∀ j ∈ (Finset.univ : Finset Ju),
        ∀ᵐ τ ∂P_u, Y j τ ∈ Set.Icc (0 : ℝ) 1 := by
      intro j _
      refine Filter.Eventually.of_forall fun τ ↦ ?_
      dsimp only [Y, rowFn]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hY_exp : ∀ j : Ju, P_u[Y j] = (s : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (s - 1) := by
      intro j
      have hmp_eval : MeasurePreserving (fun τ : Ju → Fin s → Bool ↦ τ j) P_u
          (edgeBernoulliProd (Fin s) p) := measurePreserving_eval _ j
      have hind_row : rowFn =
          {σ : Fin s → Bool | #(Finset.univ.filter fun k : Fin s ↦ σ k = true) = 1}.indicator
            (fun _ ↦ (1 : ℝ)) := by
        funext σ
        by_cases hc : #(Finset.univ.filter fun k : Fin s ↦ σ k = true) = 1
        · simp [rowFn, hc]
        · simp [rowFn, hc]
      have hpre_eq : Y j =
          ((fun τ : Ju → Fin s → Bool ↦ τ j) ⁻¹'
            {σ : Fin s → Bool |
              #(Finset.univ.filter fun k : Fin s ↦ σ k = true) = 1}).indicator
            (fun _ ↦ (1 : ℝ)) := by
        funext τ
        change rowFn (τ j) = _
        rw [hind_row]
        rfl
      have hmeas_row : MeasurableSet
          {σ : Fin s → Bool | #(Finset.univ.filter fun k : Fin s ↦ σ k = true) = 1} :=
        (Set.toFinite _).measurableSet
      rw [hpre_eq, integral_indicator_const _ (hmp_eval.measurable hmeas_row),
        smul_eq_mul, mul_one, measureReal_def,
        ← Measure.map_apply hmp_eval.measurable hmeas_row, hmp_eval.map_eq,
        ← measureReal_def, row_singleton_true_prob]
    have hsum_le_uniq : ∀ G : SimpleGraph (Fin n),
        ∑ j : Ju, Y j (projRows G) ≤
          (uniqueColorCount (closedNeighborSet G u) (partitionColoring n t s) : ℝ) := by
      intro G
      have hmatch : ∀ j : Ju,
          (#(Finset.univ.filter fun k : Fin s ↦ projRows G j k = true) = 1) ↔
            #((partitionBlock hts j.1).filter fun w ↦ G.Adj u w) = 1 := by
        intro j
        have hval : ∀ k : Fin s, projRows G j k = true ↔ G.Adj u (blockVertex hts j.1 k) := by
          intro k
          have heval : projRows G j k = (edgeConfigEquiv (Fin n)).symm G (pairEmb (j, k)) := by
            dsimp only [projRows, Function.comp_apply]
            change ((MeasurableEquiv.piCongrLeft (fun _ : Ju × Fin s ↦ Bool) eqv_edges.symm)
              (S_edges.domRestrict ((edgeConfigEquiv (Fin n)).symm G))) (j, k) = _
            have happ := Equiv.piCongrLeft_apply_apply
              (fun _ : Ju × Fin s ↦ Bool) eqv_edges.symm
              (S_edges.domRestrict ((edgeConfigEquiv (Fin n)).symm G)) (eqv_edges (j, k))
            rw [Equiv.symm_apply_apply] at happ
            exact happ
          rw [heval, edgeConfigEquiv_symm_apply_eq_true]
          change s(u, blockVertex hts j.1 k) ∈ G.edgeSet ↔ G.Adj u (blockVertex hts j.1 k)
          exact G.mem_edgeSet
        let blkEmb : Fin s ↪ Fin n :=
          ⟨fun k ↦ blockVertex hts j.1 k,
            fun k₁ k₂ h ↦
              (Prod.mk.inj (blockVertex_injective hts (p₁ := (j.1, k₁)) (p₂ := (j.1, k₂)) h)).2⟩
        have hmap_filt : ((partitionBlock hts j.1).filter fun w ↦ G.Adj u w) =
            (Finset.univ.filter fun k : Fin s ↦ projRows G j k = true).map blkEmb := by
          ext w
          simp only [partitionBlock, blkEmb, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
            true_and, hval]
          constructor
          · rintro ⟨⟨k, rfl⟩, hadj⟩
            exact ⟨k, hadj, rfl⟩
          · rintro ⟨k, hadj, rfl⟩
            exact ⟨⟨k, rfl⟩, hadj⟩
        rw [hmap_filt, Finset.card_map]
      have hsum_boole : ∑ j : Ju, Y j (projRows G) =
          (#(Finset.univ.filter fun j : Ju ↦
            #((partitionBlock hts j.1).filter fun w ↦ G.Adj u w) = 1) : ℝ) := by
        dsimp only [Y, rowFn]
        simp_rw [hmatch]
        rw [Finset.sum_boole]
      have hcard_le : #(Finset.univ.filter fun j : Ju ↦
            #((partitionBlock hts j.1).filter fun w ↦ G.Adj u w) = 1) ≤
          #((Finset.univ : Finset (Fin t)).filter fun j ↦
            u ∉ partitionBlock hts j ∧
              #((partitionBlock hts j).filter fun w ↦ G.Adj u w) = 1) := by
        let embJ : Ju ↪ Fin t := ⟨Subtype.val, Subtype.val_injective⟩
        rw [← Finset.card_map embJ]
        refine Finset.card_le_card fun j hj ↦ ?_
        rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp j'.2).2, (Finset.mem_filter.mp hj').2⟩
      rw [hsum_boole]
      exact_mod_cast hcard_le.trans (uniqueColorCount_partitionColoring_ge hts hs_pos G u)
    set μu : ℝ := ∑ j ∈ (Finset.univ : Finset Ju), P_u[Y j]
    have hμu_ge : 2 * B ≤ μu := by
      have hsum_eq : μu = (Fintype.card Ju : ℝ) *
          ((s : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (s - 1)) := by
        dsimp only [μu]
        simp_rw [hY_exp]
        simp
      have hcard_ge : 40 * B ≤ (Fintype.card Ju : ℝ) :=
        ht_sub1_ge.trans (by exact_mod_cast hJu_card)
      rw [hsum_eq]
      nlinarith [halpha_ge]
    have hpre_sub : {G : SimpleGraph (Fin n) |
        (uniqueColorCount (closedNeighborSet G u) (partitionColoring n t s) : ℝ) < r} ⊆
        projRows ⁻¹' {τ : Ju → Fin s → Bool |
          ∑ j ∈ Finset.univ, Y j τ ≤ (1 - (1 / 2 : ℝ)) * μu} := by
      intro G hG
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hG ⊢
      have hrB : r ≤ B := le_max_left _ _
      have hle := hsum_le_uniq G
      linarith
    have hmeas_ev : MeasurableSet {τ : Ju → Fin s → Bool |
        ∑ j ∈ Finset.univ, Y j τ ≤ (1 - (1 / 2 : ℝ)) * μu} :=
      (Set.toFinite _).measurableSet
    have hlo := indep_unit_sum_lower_tail hY_indep hY_meas hY_01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μu) ≤
        Real.exp (-(γ + 2) * Real.log (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hKB : K * Real.log (n : ℝ) ≤ B := le_max_right _ _
      dsimp only [K] at hKB
      linarith
    calc
      G(Fin n, p).real {G | (uniqueColorCount (closedNeighborSet G u)
          (partitionColoring n t s) : ℝ) < r}
        ≤ G(Fin n, p).real (projRows ⁻¹' {τ |
            ∑ j ∈ Finset.univ, Y j τ ≤ (1 - (1 / 2 : ℝ)) * μu}) := measureReal_mono hpre_sub
      _ = P_u.real {τ | ∑ j ∈ Finset.univ, Y j τ ≤ (1 - (1 / 2 : ℝ)) * μu} := by
        rw [measureReal_def, ← Measure.map_apply hmp_rows.measurable hmeas_ev,
          hmp_rows.map_eq, ← measureReal_def]
      _ ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μu) := hlo
      _ ≤ Real.exp (-(γ + 2) * Real.log (n : ℝ)) := hexp_le
  let goodG : Set (SimpleGraph (Fin n)) :=
    {G | ∀ u : Fin n, r ≤ (uniqueColorCount (closedNeighborSet G u)
      (partitionColoring n t s) : ℝ)}
  have hsub_target : goodG ⊆ {G | (rUniqueChromaticNumber G r : ℝ) ≤
      D₁ * max r (Real.log (n : ℝ))} := by
    intro G hG
    have hr_col : IsRUniqueColoring G r (partitionColoring n t s) := fun u ↦
      (min_le_left _ _).trans (hG u)
    have hnat_le : rUniqueChromaticNumber G r ≤ t + 1 :=
      rUniqueChromaticNumber_le_of_coloring (by omega) hr_col
    exact (Nat.cast_le.mpr hnat_le).trans hcol_le
  have hcompl_sub : goodGᶜ ⊆ ⋃ u : Fin n,
      {G : SimpleGraph (Fin n) | (uniqueColorCount (closedNeighborSet G u)
        (partitionColoring n t s) : ℝ) < r} := by
    intro G hG
    simp only [goodG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
      Set.mem_iUnion] at hG ⊢
    exact hG
  have hrpow : Real.exp (-(γ + 2) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(γ + 2)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    ring_nf
  have h2le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (n : ℝ) * (n : ℝ) ^ (-(γ + 2)) ≤ 1 / (2 * (n : ℝ) ^ γ) := by
    have hsplit : (n : ℝ) * (n : ℝ) ^ (-(γ + 2)) = (n : ℝ) ^ (-γ) * (n : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_one_add' hn_pos.le (by linarith), ← Real.rpow_add hn_pos]
      congr 1
      ring
    have hinv : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, inv_le_comm₀ hn_pos (by norm_num)]
      linarith
    have hrpow_neg : 1 / (2 * (n : ℝ) ^ γ) = (n : ℝ) ^ (-γ) * (1 / 2) := by
      rw [Real.rpow_neg hn_pos.le]
      field_simp
    rw [hsplit, hrpow_neg]
    exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hn_pos.le _)
  have hunion : G(Fin n, p).real goodGᶜ ≤ 1 / (2 * (n : ℝ) ^ γ) := by
    calc
      G(Fin n, p).real goodGᶜ
        ≤ G(Fin n, p).real (⋃ u : Fin n, _) := measureReal_mono hcompl_sub
      _ ≤ ∑ u : Fin n, G(Fin n, p).real _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _u : Fin n, Real.exp (-(γ + 2) * Real.log (n : ℝ)) :=
        Finset.sum_le_sum fun u _ ↦ hbad_vertex u
      _ = (n : ℝ) * (n : ℝ) ^ (-(γ + 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrpow]
      _ ≤ 1 / (2 * (n : ℝ) ^ γ) := hprod
  have hprob_compl := probReal_compl_eq_one_sub
    (μ := G(Fin n, p)) (Set.toFinite goodG).measurableSet
  have hgood_ge : 1 - 1 / (2 * (n : ℝ) ^ γ) ≤ G(Fin n, p).real goodG := by linarith
  exact hgood_ge.trans (measureReal_mono hsub_target)

end Papers.arxiv_2311_11733
