module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Renaud Lambiotte, "SHEEP:
   Signed Hamiltonian Eigenvector Embedding for Proximity", arXiv:2302.07129 (v1),
   https://arxiv.org/abs/2302.07129. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07129.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications: Kendall's Tau, Threshold Graphs, Node Extremism, and Factor-of-2 Verification

This module formalizes the mathematical properties supporting Section VI of Babul and Lambiotte
(`arXiv:2302.07129v1`) on canonical `Mathlib` and `PaperLib` carriers, together with the
explicit two-node witness for the ordered-pair factor of 2 in
`README.md#formalization-notes`.

## Main declarations

* **Kendall's $\tau$ properties (Section VI.A)**: `kendallTau_symm`, `kendallTau_neg_left`,
  `abs_kendallTau_neg_left`, `abs_kendallTau_le_one`, `kendallTau_eq_one_of_strictMono`, and
  `kendallTau_eq_kendallTauB_of_injective`.
* **Threshold signed graphs (Section VI.A.1)**: `isCompleteSignedGraph_thresholdSignedGraph` and
  `adjMatrix_thresholdSignedGraph_of_ne`.
* **Node extremism and net degree (Section VI.B)**: `netDegree_eq_neg_repellingLaplacian_diag`,
  `sum_sq_nodeExtremism_eq`, and `nodeExtremism_completeNeg_eq`.
* **Factor-of-2 verification (`README.md#formalization-notes`)**:
  `errata_two_node_quad_form_factor_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.07129v1`):
* Section VI.A (Kendall's $\tau$ and sign-flip invariance): `kendallTau_symm`,
  `kendallTau_neg_left`, `abs_kendallTau_neg_left`, `abs_kendallTau_le_one`,
  `kendallTau_eq_one_of_strictMono`, `kendallTau_eq_kendallTauB_of_injective`.
* Section VI.A.1 (Threshold signed graphs): `isCompleteSignedGraph_thresholdSignedGraph`,
  `adjMatrix_thresholdSignedGraph_of_ne`.
* Section VI.B (Node extremism and net degree): `netDegree_eq_neg_repellingLaplacian_diag`,
  `sum_sq_nodeExtremism_eq`, `nodeExtremism_completeNeg_eq`.
* `errata_two_node_quad_form_factor_two` verifies on the two-node negative complete graph
  `K_2⁻` with `x = ![1, 0]` that `x ⬝ᵥ (L_r *ᵥ x) = -1` while the ordered-pair sum
  `H(x) = ∑_{i,j} A⁺_{ij} (x_i - x_j)² + ∑_{i,j} A⁻_{ij} (x_i - x_j)² = -2`, confirming
  the ordered-pair factor of 2 in Eqs. (5)–(6) and Eqs. (22)–(29)
  (see `README.md#formalization-notes`).
-/

public section

open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2302_07129

/-! ### 1. Kendall's Tau Correlation Properties (Section VI.A) -/

section KendallTauProps

variable {V : Type*} [Fintype V]

/-- Kendall's `τ` is symmetric in its two vector arguments: `kendallTau x y = kendallTau y x`. -/
theorem kendallTau_symm (x y : V → ℝ) : kendallTau x y = kendallTau y x := by
  simp only [kendallTau_def, ProbabilityTheory.kendallConcordanceDiff_def]
  have hterm : ∀ i j : V,
      Real.sign (x i - x j) * Real.sign (y i - y j) =
        Real.sign (y i - y j) * Real.sign (x i - x j) :=
    fun i j ↦ mul_comm _ _
  have hsum : ∑ i : V, ∑ j : V, Real.sign (x i - x j) * Real.sign (y i - y j) =
      ∑ i : V, ∑ j : V, Real.sign (y i - y j) * Real.sign (x i - x j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum]

/-- Negating the first vector negates Kendall's `τ`: `kendallTau (-x) y = -kendallTau x y`. -/
theorem kendallTau_neg_left (x y : V → ℝ) : kendallTau (-x) y = -kendallTau x y := by
  simp only [kendallTau_def, ProbabilityTheory.kendallConcordanceDiff_def, Pi.neg_apply]
  have hterm : ∀ i j : V,
      Real.sign (-x i - -x j) * Real.sign (y i - y j) =
        -(Real.sign (x i - x j) * Real.sign (y i - y j)) := by
    intro i j
    rw [show -x i - -x j = -(x i - x j) by ring, Real.sign_neg, neg_mul]
  have hsum : ∑ i : V, ∑ j : V, Real.sign (-x i - -x j) * Real.sign (y i - y j) =
      -∑ i : V, ∑ j : V, Real.sign (x i - x j) * Real.sign (y i - y j) := by
    simp_rw [hterm, Finset.sum_neg_distrib]
  rw [hsum, neg_div]

/-- Absolute Kendall's `τ` is invariant under negating the eigenvector (Section VI.A, line 388). -/
theorem abs_kendallTau_neg_left (x y : V → ℝ) : |kendallTau (-x) y| = |kendallTau x y| := by
  rw [kendallTau_neg_left, abs_neg]

private lemma abs_real_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

/-- For `n ≥ 2`, Kendall's `τ` is bounded in absolute value by `1`. -/
theorem abs_kendallTau_le_one (hcard : 2 ≤ Fintype.card V) (x y : V → ℝ) :
    |kendallTau x y| ≤ 1 := by
  classical
  rw [kendallTau_def, ProbabilityTheory.kendallConcordanceDiff_def]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
    mul_pos hn_pos hn1_pos
  rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  have hdiag0 : ∀ i : V, Real.sign (x i - x i) * Real.sign (y i - y i) = 0 := by
    intro i
    simp [Real.sign_zero]
  have hsplit : ∑ i : V, ∑ j : V, Real.sign (x i - x j) * Real.sign (y i - y j) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, Real.sign (x i - x j) * Real.sign (y i - y j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag0 i, zero_add]
  rw [hsplit]
  calc |∑ i : V, ∑ j ∈ Finset.univ.erase i, Real.sign (x i - x j) * Real.sign (y i - y j)|
      ≤ ∑ i : V, |∑ j ∈ Finset.univ.erase i, Real.sign (x i - x j) * Real.sign (y i - y j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : V, ∑ j ∈ Finset.univ.erase i, |Real.sign (x i - x j) * Real.sign (y i - y j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : V, ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        calc |Real.sign (x i - x j)| * |Real.sign (y i - y j)|
            ≤ 1 * 1 :=
              mul_le_mul (abs_real_sign_le_one _) (abs_real_sign_le_one _)
                (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
        have hinner : ∀ i : V, ∑ j ∈ Finset.univ.erase i, (1 : ℝ) = (Fintype.card V : ℝ) - 1 := by
          intro i
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- When two strictly monotone functions agree on the linear order of `V` (`n ≥ 2`), their
Kendall's `τ` correlation equals `1`. -/
theorem kendallTau_eq_one_of_strictMono [LinearOrder V] (hcard : 2 ≤ Fintype.card V)
    {x y : V → ℝ} (hx : StrictMono x) (hy : StrictMono y) : kendallTau x y = 1 := by
  rw [kendallTau_def, ProbabilityTheory.kendallConcordanceDiff_def]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hden_ne : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 :=
    (mul_pos hn_pos hn1_pos).ne'
  have hpair : ∀ i j : V,
      Real.sign (x i - x j) * Real.sign (y i - y j) = if i = j then 0 else 1 := by
    intro i j
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hxlt : x i - x j < 0 := sub_neg.mpr (hx hlt)
      have hylt : y i - y j < 0 := sub_neg.mpr (hy hlt)
      have hne : i ≠ j := ne_of_lt hlt
      rw [ite_eq_right hne, Real.sign_of_neg hxlt, Real.sign_of_neg hylt]
      norm_num
    · subst heq
      simp [Real.sign_zero]
    · have hxgt : 0 < x i - x j := sub_pos.mpr (hx hgt)
      have hygt : 0 < y i - y j := sub_pos.mpr (hy hgt)
      have hne : i ≠ j := ne_of_gt hgt
      rw [ite_eq_right hne, Real.sign_of_pos hxgt, Real.sign_of_pos hygt, mul_one]
  have hsum : ∑ i : V, ∑ j : V, Real.sign (x i - x j) * Real.sign (y i - y j) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    simp_rw [hpair]
    have hinner : ∀ i : V, ∑ j : V, (if i = j then (0 : ℝ) else 1) = (Fintype.card V : ℝ) - 1 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
      have her : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else (1 : ℝ)) =
          ∑ j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm
      rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, div_self hden_ne]

private lemma kendallPairNonTies_eq_of_injective {x : V → ℝ} (hx : Function.Injective x) :
    ProbabilityTheory.kendallPairNonTies x =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [ProbabilityTheory.kendallPairNonTies_def]
  have hpair : ∀ i j : V, Real.sign (x i - x j) ^ 2 = if i = j then 0 else 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [Real.sign_zero]
    · rw [ite_eq_right hij]
      have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hx h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
  simp_rw [hpair]
  have hinner : ∀ i : V, ∑ j : V, (if i = j then (0 : ℝ) else (1 : ℝ)) =
      (Fintype.card V : ℝ) - 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
    have her : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else (1 : ℝ)) =
        ∑ j ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · exact False.elim (Nat.not_lt_zero _ (h0 ▸ Fintype.card_pos_iff.mpr ⟨i⟩))
    · rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For tie-free rankings (`Function.Injective x`, `Function.Injective y`, `n ≥ 2`), Kendall's `τ`
agrees identically with `ProbabilityTheory.kendallTauB x y` (Section VI.A). -/
theorem kendallTau_eq_kendallTauB_of_injective (hcard : 2 ≤ Fintype.card V)
    {x y : V → ℝ} (hx : Function.Injective x) (hy : Function.Injective y) :
    kendallTau x y = ProbabilityTheory.kendallTauB x y := by
  rw [kendallTau_def, ProbabilityTheory.kendallTauB_def,
    kendallPairNonTies_eq_of_injective hx, kendallPairNonTies_eq_of_injective hy]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hden_nonneg : 0 ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
    (mul_pos hn_pos hn1_pos).le
  rw [← sq, Real.sqrt_sq hden_nonneg]

end KendallTauProps

/-! ### 2. Threshold Signed Graph Properties (Section VI.A.1) -/

section ThresholdGraphProps

variable {V : Type*}

/-- Every threshold signed graph `thresholdSignedGraph s θ` is a complete signed graph (loopless
with all pairs of distinct vertices adjacent). -/
theorem isCompleteSignedGraph_thresholdSignedGraph (s : V → ℝ) (θ : ℝ) :
    IsCompleteSignedGraph (thresholdSignedGraph s θ) := by
  classical
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [thresholdSignedGraph_def]
    simp [SimpleGraph.LoopedSignedGraph.loopWeight_ofSimpleGraph]
  · rw [thresholdSignedGraph_def]
    simp [SimpleGraph.LoopedSignedGraph.toSimpleGraph_ofSimpleGraph]

/-- Off-diagonal entries of `adjMatrix (thresholdSignedGraph s θ)` are `1` when `|s_i - s_j| < θ`
and `-1` otherwise (Section VI.A.1). -/
theorem adjMatrix_thresholdSignedGraph_of_ne (s : V → ℝ) (θ : ℝ) {i j : V} (hij : i ≠ j) :
    adjMatrix (thresholdSignedGraph s θ) i j = if |s i - s j| < θ then 1 else -1 := by
  classical
  rw [adjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
    thresholdSignedGraph_def]
  rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ (by simp [hij]),
    SimpleGraph.LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem (by simp [hij])]
  simp only [Sym2.lift_mk]
  by_cases hlt : |s i - s j| < θ
  · simp [hlt]
  · simp [hlt]

end ThresholdGraphProps

/-! ### 3. Node Extremism and Net Degree Properties (Section VI.B) -/

section NodeExtremismProps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a loopless signed graph, node net degree equals the negated diagonal entry of the repelling
Laplacian: `deg⁻_i - deg⁺_i = -(L_r)_{ii}` (Section VI.B). -/
theorem netDegree_eq_neg_repellingLaplacian_diag {G : SimpleGraph.LoopedSignedGraph V}
    (hloop : IsLoopless G) (i : V) :
    netDegree G i = -repellingLaplacian G i i := by
  rw [repellingLaplacian_diag_of_isLoopless hloop i, neg_neg]

/-- Across all vertices, the squared node extremism norms in the `k`-dimensional SHEEP embedding
sum to `k` (`∑_i ‖x_i‖² = k`). -/
theorem sum_sq_nodeExtremism_eq (G : SimpleGraph.LoopedSignedGraph V) (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    ∑ i : V, nodeExtremism G k hk i ^ 2 = (k : ℝ) := by
  simp only [nodeExtremism_def, EuclideanSpace.norm_sq_eq, sheepEmbedding_ofLp_apply,
    Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  have hr1 : ∀ r : Fin k, ∑ i : V, (ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i ^ 2 =
      1 := by
    intro r
    have hn := (ascEigenbasis G).orthonormal.1 ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩
    rw [EuclideanSpace.norm_eq] at hn
    have hsq : Real.sqrt (∑ i : V,
        ‖(ascEigenbasis G ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).ofLp i‖ ^ 2) ^ 2 = 1 ^ 2 := by
      rw [hn]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  simp_rw [hr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- On the `n`-complete negative signed graph (`n ≥ 2`), every node has the same squared
extremism `‖x_i‖² = (n - 1) / n` in `k = n - 1` dimensions (Section V.A / VI.B). -/
theorem nodeExtremism_completeNeg_eq (hcard : 2 ≤ Fintype.card V)
    (hk : Fintype.card V - 1 ≤ Fintype.card V) (i : V) :
    let G_neg := SimpleGraph.LoopedSignedGraph.ofSimpleGraph (⊤ : SimpleGraph V)
      (fun _ ↦ -1) (fun _ ↦ none)
    nodeExtremism G_neg (Fintype.card V - 1) hk i ^ 2 =
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  intro G_neg
  classical
  have : Nonempty V := ⟨i⟩
  have hloop : IsLoopless G_neg := fun v ↦ by
    simp [G_neg, SimpleGraph.LoopedSignedGraph.loopWeight_ofSimpleGraph]
  have hwt_ne : ∀ u v : V, u ≠ v → G_neg.matrixWeight u v = -1 := by
    intro u v huv
    rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _
        (by dsimp only [G_neg]; simp [huv]),
      SimpleGraph.LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem (by simp [huv])]
    norm_num
  have hdiag : ∀ u : V, (repellingLaplacian G_neg) u u = -((Fintype.card V : ℝ) - 1) := by
    intro u
    have hpos : posDegree G_neg u = 0 := by
      rw [posDegree_def]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [posAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]
      by_cases huv : u = v
      · subst huv
        have hl : G_neg.matrixWeight u u = 0 := hloop u
        simp [hl]
      · simp [hwt_ne u v huv]
    have hneg : negDegree G_neg u = (Fintype.card V : ℝ) - 1 := by
      rw [negDegree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hself : negAdjMatrix G_neg u u = 0 := by
        rw [negAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]
        have hl : G_neg.matrixWeight u u = 0 := hloop u
        simp [hl]
      have hoth : ∀ v ∈ Finset.univ.erase u, negAdjMatrix G_neg u v = -1 := by
        intro v hv
        have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        rw [negAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply,
          hwt_ne u v huv]
        simp
      rw [hself, zero_add, Finset.sum_congr rfl hoth, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, nsmul_eq_mul, mul_neg_one,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    rw [repellingLaplacian_diag_of_isLoopless hloop u, netDegree_def, hpos, hneg]
    ring
  have hentry : ∀ u j : V, repellingLaplacian G_neg u j =
      if u = j then -((Fintype.card V : ℝ) - 1) else 1 := by
    intro u j
    by_cases huj : u = j
    · subst huj; simp [hdiag u]
    · rw [repellingLaplacian_apply, ite_eq_right huj, zero_sub, adjMatrix_apply,
        SimpleGraph.LoopedSignedGraph.interactionMatrix_apply, hwt_ne u j huj]
      simp [huj]
  have hmul_entry : ∀ u : V, ∀ v : V → ℝ, (repellingLaplacian G_neg *ᵥ v) u =
      (∑ j : V, v j) - (Fintype.card V : ℝ) * v u := by
    intro u v
    simp only [Matrix.mulVec, dotProduct]
    have hsum1 : ∑ j : V, repellingLaplacian G_neg u j * v j =
        ∑ j : V, (v j - (if u = j then (Fintype.card V : ℝ) * v j else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hentry u j]
      split_ifs <;> ring
    rw [hsum1, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
  -- Decompose `1 = ∑_{r < n-1} w_r(i)^2 + w_{n-1}(i)^2` where `w_{n-1}` is constant `±1/√n`.
  have hfull : ∑ r : Fin (Fintype.card V), (ascEigenbasis G_neg r).ofLp i ^ 2 = 1 := by
    have hp := (ascEigenbasis G_neg).sum_inner_mul_inner
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul, PiLp.ofLp_single, Pi.single_apply, ite_true] at hp
    rw [← hp]
    exact Finset.sum_congr rfl fun r _ ↦ sq _
  have hlast_eig : (isHermitian_repellingLaplacian G_neg).eigenvaluesInc
      ⟨Fintype.card V - 1, by omega⟩ = 0 := by
    have hdich : ∀ r : Fin (Fintype.card V),
        ((isHermitian_repellingLaplacian G_neg).eigenvaluesInc r = -(Fintype.card V : ℝ) ∧
          ∑ u : V, (ascEigenbasis G_neg r).ofLp u = 0) ∨
        ((isHermitian_repellingLaplacian G_neg).eigenvaluesInc r = 0 ∧
          ∀ u : V, (ascEigenbasis G_neg r).ofLp u = (ascEigenbasis G_neg r).ofLp i) := by
      intro r
      set lam := (isHermitian_repellingLaplacian G_neg).eigenvaluesInc r
      set w := (ascEigenbasis G_neg r).ofLp
      have hw : ∀ u : V, (∑ j : V, w j) - (Fintype.card V : ℝ) * w u = lam * w u := by
        intro u
        have heig := congrFun (repellingLaplacian_mulVec_ascEigenbasis G_neg r) u
        rw [hmul_entry u] at heig
        simpa [w, lam] using heig
      have hsum_eq : (lam + (Fintype.card V : ℝ)) * (∑ u : V, w u) =
          (Fintype.card V : ℝ) * ∑ j : V, w j := by
        have h1 : ∑ u : V, ((∑ j : V, w j) - (Fintype.card V : ℝ) * w u) = ∑ u : V, lam * w u :=
          Finset.sum_congr rfl fun u _ ↦ hw u
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum] at h1
        linarith
      by_cases hlam0 : lam = 0
      · right
        refine ⟨hlam0, fun u ↦ ?_⟩
        have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hu := hw u
        have hi' := hw i
        rw [hlam0, zero_mul] at hu hi'
        exact mul_left_cancel₀ hn_ne (by linarith)
      · left
        have hsum0 : ∑ u : V, w u = 0 := by
          have : lam * (∑ u : V, w u) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hlam0
        refine ⟨?_, hsum0⟩
        have hne0 : ∃ u : V, w u ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 : ascEigenbasis G_neg r = 0 := PiLp.ext fun u ↦ hall u
          have hn := (ascEigenbasis G_neg).orthonormal.1 r
          rw [h0, norm_zero] at hn
          norm_num at hn
        obtain ⟨u₀, hu₀⟩ := hne0
        have hu := hw u₀
        rw [hsum0, zero_sub] at hu
        have : (lam + (Fintype.card V : ℝ)) * w u₀ = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hu₀]
    have hex0 : ∃ r₀ : Fin (Fintype.card V),
        (isHermitian_repellingLaplacian G_neg).eigenvaluesInc r₀ = 0 := by
      by_contra hnone
      push Not at hnone
      set u₀ : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
      have hcoeff : ∀ r : Fin (Fintype.card V), (ascEigenbasis G_neg).repr u₀ r = 0 := by
        intro r
        rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, u₀, one_mul]
        rcases hdich r with ⟨_, hs0⟩ | ⟨hz, _⟩
        · exact hs0
        · exact False.elim (hnone r hz)
      have hu0 : u₀ = 0 := (ascEigenbasis G_neg).repr.injective (by ext r; simp [hcoeff r])
      have hi0 : u₀.ofLp i = (0 : ℝ) := congrFun (congrArg WithLp.ofLp hu0) i
      simp [u₀] at hi0
    obtain ⟨r₀, hr₀⟩ := hex0
    have huniq : ∀ r₁ r₂ : Fin (Fintype.card V),
        (isHermitian_repellingLaplacian G_neg).eigenvaluesInc r₁ = 0 →
        (isHermitian_repellingLaplacian G_neg).eigenvaluesInc r₂ = 0 → r₁ = r₂ := by
      intro r₁ r₂ h1 h2
      by_contra hne
      have hc1 : ∀ u : V, (ascEigenbasis G_neg r₁).ofLp u = (ascEigenbasis G_neg r₁).ofLp i := by
        rcases hdich r₁ with ⟨hneg, _⟩ | ⟨_, hc⟩
        · have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith
        · exact hc
      have hc2 : ∀ u : V, (ascEigenbasis G_neg r₂).ofLp u = (ascEigenbasis G_neg r₂).ofLp i := by
        rcases hdich r₂ with ⟨hneg, _⟩ | ⟨_, hc⟩
        · have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith
        · exact hc
      have horth : inner ℝ (ascEigenbasis G_neg r₁) (ascEigenbasis G_neg r₂) = 0 :=
        (ascEigenbasis G_neg).orthonormal.2 hne
      rw [PiLp.inner_apply] at horth
      simp_rw [RCLike.inner_apply, conj_trivial, hc1, hc2, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at horth
      have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp0 := (mul_eq_zero.mp horth).resolve_left hn_ne
      rcases mul_eq_zero.mp hp0 with h0 | h0
      · have hz : ascEigenbasis G_neg r₂ = 0 := PiLp.ext fun u ↦ by rw [hc2 u, h0]; rfl
        have hn := (ascEigenbasis G_neg).orthonormal.1 r₂
        rw [hz, norm_zero] at hn
        norm_num at hn
      · have hz : ascEigenbasis G_neg r₁ = 0 := PiLp.ext fun u ↦ by rw [hc1 u, h0]; rfl
        have hn := (ascEigenbasis G_neg).orthonormal.1 r₁
        rw [hz, norm_zero] at hn
        norm_num at hn
    have hmono := (isHermitian_repellingLaplacian G_neg).eigenvaluesInc_mono
    have hr₀_eq : r₀ = ⟨Fintype.card V - 1, by omega⟩ := by
      have hval : r₀.1 = Fintype.card V - 1 := by
        by_contra hne
        have hlt : r₀ < ⟨Fintype.card V - 1, by omega⟩ := by
          rw [Fin.lt_def]; change r₀.1 < Fintype.card V - 1; omega
        have hle := hmono hlt.le
        rcases hdich ⟨Fintype.card V - 1, by omega⟩ with ⟨hneg, _⟩ | ⟨h0, _⟩
        · have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
          linarith
        · exact hne (congrArg Fin.val (huniq r₀ _ hr₀ h0))
      exact Fin.ext hval
    rwa [← hr₀_eq]
  have hlast_sq : (ascEigenbasis G_neg ⟨Fintype.card V - 1, by omega⟩).ofLp i ^ 2 =
      1 / (Fintype.card V : ℝ) := by
    set r_last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have hconst : ∀ u : V, (ascEigenbasis G_neg r_last).ofLp u =
        (ascEigenbasis G_neg r_last).ofLp i := by
      intro u
      have hw := congrFun (repellingLaplacian_mulVec_ascEigenbasis G_neg r_last) u
      have hiw := congrFun (repellingLaplacian_mulVec_ascEigenbasis G_neg r_last) i
      rw [hmul_entry u] at hw
      rw [hmul_entry i] at hiw
      rw [hlast_eig, zero_smul, Pi.zero_apply] at hw hiw
      have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_left_cancel₀ hn_ne (by linarith)
    have hnorm : ‖ascEigenbasis G_neg r_last‖ ^ 2 = 1 := by
      rw [(ascEigenbasis G_neg).orthonormal.1 r_last, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp_rw [Real.norm_eq_abs, sq_abs, hconst, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hnorm
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact eq_div_of_mul_eq hn_ne (by linarith)
  have hcard_eq : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel (by omega)
  rw [← Fin.sum_congr' _ hcard_eq, Fin.sum_univ_castSucc] at hfull
  have hlast_idx : (⟨Fintype.card V - 1, by omega⟩ : Fin (Fintype.card V)) =
      Fin.cast hcard_eq (Fin.last (Fintype.card V - 1)) := by ext; simp
  rw [hlast_idx] at hlast_sq
  have hcast : ∀ r : Fin (Fintype.card V - 1),
      (⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩ : Fin (Fintype.card V)) =
        Fin.cast hcard_eq r.castSucc := fun r ↦ by ext; rfl
  simp only [nodeExtremism_def, EuclideanSpace.norm_sq_eq, sheepEmbedding_ofLp_apply,
    Real.norm_eq_abs, sq_abs]
  simp_rw [hcast]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : ∑ r : Fin (Fintype.card V - 1),
      (ascEigenbasis G_neg (Fin.cast hcard_eq r.castSucc)).ofLp i ^ 2 =
      1 - 1 / (Fintype.card V : ℝ) := by linarith
  rw [hsum_eq, sub_div, div_self hn_ne]

end NodeExtremismProps

/-! ### 4. Factor-of-2 Verification Witness (`README.md#formalization-notes`) -/

section ErrataWitness

/-- Explicit counterexample verifying the factor-of-2 discrepancy documented in
`README.md#formalization-notes`
(Eqs. (5)–(6) and Eqs. (22)–(29)): on the two-node complete negative graph `K_2⁻` (`V = Fin 2`)
and normalized vector `x = ![1, 0]`, `x ⬝ᵥ (L_r *ᵥ x) = -1` whereas the ordered-pair Hamiltonian
sum equals `-2 = 2 * (x ⬝ᵥ (L_r *ᵥ x))`. -/
theorem errata_two_node_quad_form_factor_two :
    let G_neg : SimpleGraph.LoopedSignedGraph (Fin 2) :=
      SimpleGraph.LoopedSignedGraph.ofSimpleGraph ⊤ (fun _ ↦ -1) (fun _ ↦ none)
    let x : Fin 2 → ℝ := ![1, 0]
    x ⬝ᵥ (repellingLaplacian G_neg *ᵥ x) = -1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, posAdjMatrix G_neg i j * (x i - x j) ^ 2 +
        ∑ i : Fin 2, ∑ j : Fin 2, negAdjMatrix G_neg i j * (x i - x j) ^ 2) = -2 := by
  intro G_neg x
  have hloop : ∀ i : Fin 2, G_neg.matrixWeight i i = 0 := fun i ↦ by
    have h0 : G_neg.loopWeight i = 0 := by
      simp [G_neg, SimpleGraph.LoopedSignedGraph.loopWeight_ofSimpleGraph]
    simpa [SimpleGraph.LoopedSignedGraph.loopWeight_def] using h0
  have hwt_ne : ∀ i j : Fin 2, i ≠ j → G_neg.matrixWeight i j = -1 := by
    intro i j hij
    rw [SimpleGraph.LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _
        (by dsimp only [G_neg]; simp [hij]),
      SimpleGraph.LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem (by simp [hij])]
    norm_num
  have hpos : ∀ i j : Fin 2, posAdjMatrix G_neg i j = 0 := by
    intro i j
    rw [posAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [hloop i]
    · simp [hwt_ne i j hij]
  have hneg : ∀ i j : Fin 2, negAdjMatrix G_neg i j = if i = j then 0 else -1 := by
    intro i j
    rw [negAdjMatrix_apply, SimpleGraph.LoopedSignedGraph.interactionMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [hloop i]
    · simp [hwt_ne i j hij, hij]
  have hpos_deg : ∀ i : Fin 2, posDegree G_neg i = 0 := fun i ↦ by
    rw [posDegree_def, Fin.sum_univ_two, hpos i 0, hpos i 1, add_zero]
  have hneg_deg : ∀ i : Fin 2, negDegree G_neg i = 1 := fun i ↦ by
    rw [negDegree_def, Fin.sum_univ_two, hneg i 0, hneg i 1]
    fin_cases i <;> norm_num
  have hL : ∀ i j : Fin 2, repellingLaplacian G_neg i j = if i = j then -1 else 1 := by
    intro i j
    rw [repellingLaplacian_apply, hpos_deg i, hneg_deg i,
      adjMatrix_eq_posAdjMatrix_add_negAdjMatrix, Matrix.add_apply, hpos i j, hneg i j]
    fin_cases i <;> fin_cases j <;> norm_num
  constructor
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hL, x]
  · simp_rw [Fin.sum_univ_two, hpos, hneg]
    simp [x]
    norm_num

end ErrataWitness

end Papers.arxiv_2302_07129
