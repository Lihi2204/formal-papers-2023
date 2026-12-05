module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.ResolutionScheme

import Mathlib.Tactic.FinCases

/-!
# Errata: Formal Refutations and Non-Vacuity Witnesses for `resolution.tex`

This module formalizes standard-Lean-axiom refutations and non-vacuity witnesses for the two
repairable statement discrepancies in `resolution.tex`:

1. **Missing $\log_2$ in Corollary `\label{cor:comm_alpha_res}` (`resolution.tex:144`)**: the source
   literally writes $C(P_U, Q) = v\alpha/k$, omitting $\log_2$. On the `(4, 2)` 1-resolution witness
   `(v, k, α) = (4, 2, 1)`, all hypotheses of the corollary hold and $C(P_U, Q) = 1 \ne 2 = 4 \cdot
   1 / 2$, refuting the literal equality and witnessing the repaired formula $\log_2(v\alpha/k)$.
2. **Off-by-one complement index $\{u, 6 - u\}$ in Example `\label{ex:res_block}`
   (`resolution.tex:56, 81`)**: for $u \in [1:3]$, $\{u, 6-u\}$ collapses to singleton $\{3\}$ at
   $u = 3$, omits column $6$, fails to partition $\{1,\dots,6\}$ or `Ex42Block`, produces
   non-constant row sums, and fails `IsResolutionClass` for every $u$. The repaired pair
   $\{u, 7-u\}$ (0-based `{u, 5 - u}`) partitions $\{1,\dots,6\}$ and `Ex42Block` into a valid
   `1`-resolution.

## Main declarations

- `Papers.arxiv_2307_03962.ex42_comm_alpha_res_literal_ne`,
  `Papers.arxiv_2307_03962.not_cor_comm_alpha_res_literal`,
  `Papers.arxiv_2307_03962.nonvacuity_cor_comm_alpha_res`: counterexample, negation of the
  literal formula $v\alpha/k$, and joint non-vacuity witness for `\label{cor:comm_alpha_res}`.
- `Papers.arxiv_2307_03962.ex42ResLitIdx`, `Papers.arxiv_2307_03962.ex42ResLitPart`,
  `Papers.arxiv_2307_03962.ex42_lit_card_at_three`,
  `Papers.arxiv_2307_03962.ex42_lit_misses_six`,
  `Papers.arxiv_2307_03962.ex42_lit_not_partition`,
  `Papers.arxiv_2307_03962.ex42_lit_not_resolutionClass`,
  `Papers.arxiv_2307_03962.ex42_lit_row_sums_not_const`,
  `Papers.arxiv_2307_03962.ex42_repaired_idx_partition`: refutations of $\{u, 6-u\}$ and
  verification of the repaired $\{u, 7-u\}$ partition for `\label{ex:res_block}`.

## Source correspondence

- `resolution.tex:142-149`.
- `resolution.tex:52-83`.

## Formalization Notes

All declarations in this module document repairable statement discrepancies in `resolution.tex`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_03962

open InformationTheory ProbabilityTheory Configuration

/-! ### Erratum 1: Missing `log₂` in `cor:comm_alpha_res` (`resolution.tex:144`) -/

section CorollaryCommAlphaResErratum

/-- Concrete counterexample to the literal `v * α / k` communication-cost formula: on the `(4, 2)`
1-resolution `ex42Resolution` with `v = 4, k = 2, α = 1`, all hypotheses hold for every `ε > 0`,
yet `commCost = 1 ≠ 2 = 4 * 1 / 2`. -/
theorem ex42_comm_alpha_res_literal_ne {ε : ℝ} (hε : 0 < ε) :
    IsAlphaResolution (Fin 4) ex42Resolution 1 ∧
      IsMechanismDecomposition (blockResPrior ex42Resolution)
        (blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε)
        (blockDesignMech (Fin 4) Ex42Block 3 ε) ε ∧
      commCost (blockResPrior ex42Resolution)
        (blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε) = 1 ∧
      commCost (blockResPrior ex42Resolution)
        (blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε) ≠
          (4 : ℝ) * (1 : ℝ) / (2 : ℝ) := by
  have hres : IsAlphaResolution (Fin 4) ex42Resolution 1 := isAlphaResolution_ex42Resolution
  have hdec : IsMechanismDecomposition (blockResPrior ex42Resolution)
      (blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε)
      (blockDesignMech (Fin 4) Ex42Block 3 ε) ε :=
    isMechanismDecomposition_blockResMech (k := 2) (fun _ hC ↦ hres.isResolutionClass hC) hε
  have hcomm : commCost (blockResPrior ex42Resolution)
      (blockResMech (Fin 4) Ex42Block ex42Resolution (fun _ ↦ 1) ε) = 1 := by
    have heq := commCost_blockResMech_fin_of_isAlphaResolution (v := 4) (k := 2) (α := 1) hres hε.le
    have h42 : ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [heq, h42, Real.logb_self_eq_one (by norm_num)]
  refine ⟨hres, hdec, hcomm, ?_⟩
  rw [hcomm]
  norm_num

/-- Disproof on the explicit `(4, 2)` decomposition `(ex42ResPrior, ex42ResMech ε)`: its
communication cost is `1 ≠ 4 * 1 / 2`. -/
theorem ex42ResMech_commCost_ne_literal {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition ex42ResPrior (ex42ResMech ε)
      (fun x j ↦ ex42StochasticMatrix ε x j) ε ∧
      commCost ex42ResPrior (ex42ResMech ε) ≠ (4 : ℝ) * (1 : ℝ) / (2 : ℝ) := by
  refine ⟨isMechanismDecomposition_ex42ResMech hε, ?_⟩
  rw [(commCost_ex42ResMech hε.le).1]
  norm_num

/-- Formal negation of the literal universal claim `C(P_U, Q) = v * α / k` for $\alpha$-resolutions,
disproved using only standard Lean axioms via the `(4, 2)` 1-resolution witness. -/
theorem not_cor_comm_alpha_res_literal :
    ¬ (∀ (v k α r m : ℕ) (L : Type) [Fintype L] [DecidableEq L] [Membership (Fin v) L]
        [Nonempty L] [IsTactical (Fin v) L r k] [IsPairwiseBalanced (Fin v) L m]
        (_hk : 0 < k) (_hkv : k < v) (R : Finpartition (Finset.univ : Finset L)),
        IsAlphaResolution (Fin v) R α → ∀ ε : ℝ, 0 < ε →
          commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ α) ε) =
            (v : ℝ) * (α : ℝ) / (k : ℝ)) := by
  intro hall
  have h := hall 4 2 1 3 1 Ex42Block (by decide) (by decide) ex42Resolution
    isAlphaResolution_ex42Resolution 1 one_pos
  exact (ex42_comm_alpha_res_literal_ne one_pos).2.2.2 (by simpa using h)

/-- Non-vacuity witness for the repaired $\alpha$-resolution communication-cost formula: exhibits
concrete `(n, v, k, α, r, m, L, R, ε)` jointly satisfying all tactical, block-design,
$\alpha$-resolution, LDP, decomposition, unbiasedness, and risk hypotheses together with
`commCost = Real.logb 2 (v * α / k)`. -/
theorem nonvacuity_cor_comm_alpha_res :
    ∃ (n v k α r m : ℕ) (L : Type) (_ : Fintype L) (_ : DecidableEq L)
      (_ : Membership (Fin v) L) (_ : Nonempty L) (_ : IsTactical (Fin v) L r k)
      (_ : IsPairwiseBalanced (Fin v) L m) (R : Finpartition (Finset.univ : Finset L)) (ε : ℝ),
      0 < n ∧ 0 < k ∧ k < v ∧ 0 < ε ∧
      IsAlphaResolution (Fin v) R α ∧
      IsMechanismDecomposition (blockResPrior R)
        (blockResMech (Fin v) L R (fun _ ↦ α) ε)
        (blockDesignMech (Fin v) L r ε) ε ∧
      IsUnbiasedShared (blockResPrior R)
        (blockResMech (Fin v) L R (fun _ ↦ α) ε)
        (blockResEstimator n v k L R ε) ∧
      schemeLoss (blockResPrior R)
        (blockResMech (Fin v) L R (fun _ ↦ α) ε)
        (blockResEstimator n v k L R ε) = blockDesignRisk n v k ε ∧
      commCost (blockResPrior R) (blockResMech (Fin v) L R (fun _ ↦ α) ε) =
        Real.logb 2 ((v : ℝ) * (α : ℝ) / (k : ℝ)) := by
  have hR : ∀ C ∈ ex42Resolution.parts, IsResolutionClass (Fin 4) C 1 :=
    fun _ hC ↦ isAlphaResolution_ex42Resolution.isResolutionClass hC
  refine ⟨1, 4, 2, 1, 3, 1, Ex42Block, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ex42Resolution, 1, Nat.zero_lt_one, by decide, by decide,
    one_pos, isAlphaResolution_ex42Resolution,
    isMechanismDecomposition_blockResMech (k := 2) hR one_pos,
    isUnbiasedShared_blockResMech (r := 3) (k := 2) (m := 1)
      Nat.zero_lt_one (by decide) (by decide) hR one_pos,
    schemeLoss_blockResMech (r := 3) (k := 2) (m := 1)
      Nat.zero_lt_one (by decide) (by decide) hR one_pos,
    commCost_blockResMech_fin_of_isAlphaResolution isAlphaResolution_ex42Resolution zero_le_one⟩

end CorollaryCommAlphaResErratum

/-! ### Erratum 2: Literal `{u, 6 - u}` vs. repaired `{u, 7 - u}` in `ex:res_block` -/

section ExampleFourTwoLitErratum

/-- Literal 1-based subset formula `{u, 6 - u}`. -/
@[expose] def ex42ResLitIdx (u : ℕ) : Finset ℕ := {u, 6 - u}

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResLitIdx`. -/
lemma ex42ResLitIdx_def (u : ℕ) : ex42ResLitIdx u = {u, 6 - u} := by rfl

/-- Repaired 1-based subset formula `{u, 7 - u}` (`{1, 6}, {2, 5}, {3, 4}`). -/
@[expose] def ex42ResRepIdx (u : ℕ) : Finset ℕ := {u, 7 - u}

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResRepIdx`. -/
lemma ex42ResRepIdx_def (u : ℕ) : ex42ResRepIdx u = {u, 7 - u} := by rfl

/-- Literal 0-based `Ex42Block` pair corresponding to `{M^u, M^{6 - u}}` for `u ∈ {1, 2, 3}`
(`0`-based `{u, 4 - u}`). -/
@[expose] def ex42ResLitPart (u : Fin 3) : Finset Ex42Block :=
  {⟨⟨u.1, by omega⟩⟩, ⟨⟨4 - u.1, by omega⟩⟩}

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42ResLitPart`. -/
lemma ex42ResLitPart_def (u : Fin 3) :
    ex42ResLitPart u = {⟨⟨u.1, by omega⟩⟩, ⟨⟨4 - u.1, by omega⟩⟩} := by rfl

/-- At `u = 3` (0-based `u = 2`), the literal `{u, 6 - u}` collapses to a singleton of cardinality
`1`, not a pair of cardinality `2`. -/
theorem ex42_lit_card_at_three :
    (ex42ResLitIdx 3).card = 1 ∧ (ex42ResLitPart 2).card = 1 := by
  refine ⟨by decide, ?_⟩
  rw [ex42ResLitPart_def]
  have heq : (⟨⟨(2 : Fin 3).1, by omega⟩⟩ : Ex42Block) =
      ⟨⟨4 - (2 : Fin 3).1, by omega⟩⟩ := rfl
  rw [heq, Finset.pair_eq_singleton, Finset.card_singleton]

/-- The literal family `{u, 6 - u}` for `u ∈ {1, 2, 3}` omits index `6` (and `ex42ResLitPart`
omits column `⟨5⟩` of `ex42Matrix`), so its union fails to cover `[1:6]` or `Ex42Block`. -/
theorem ex42_lit_misses_six :
    (∀ u ∈ ({1, 2, 3} : Finset ℕ), 6 ∉ ex42ResLitIdx u) ∧
      (({1, 2, 3} : Finset ℕ).biUnion ex42ResLitIdx ≠ Finset.Icc 1 6) ∧
      (∀ u : Fin 3, (⟨5⟩ : Ex42Block) ∉ ex42ResLitPart u) ∧
      (Finset.univ.biUnion ex42ResLitPart ≠ Finset.univ) := by
  have hmiss : ∀ u : Fin 3, (⟨5⟩ : Ex42Block) ∉ ex42ResLitPart u := by
    intro u hmem
    simp only [ex42ResLitPart_def, Finset.mem_insert, Finset.mem_singleton,
      Ex42Block.ext_iff, Fin.ext_iff] at hmem
    dsimp at hmem
    have := u.2
    omega
  refine ⟨by decide, by decide, hmiss, fun heq ↦ ?_⟩
  have h5 : (⟨5⟩ : Ex42Block) ∈ Finset.univ.biUnion ex42ResLitPart :=
    heq ▸ Finset.mem_univ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h5
  obtain ⟨u, hu⟩ := h5
  exact hmiss u hu

/-- No `Finpartition` of `Finset.univ : Finset Ex42Block` has parts
`{ex42ResLitPart u | u : Fin 3}`. -/
theorem ex42_lit_not_partition :
    ¬ ∃ R : Finpartition (Finset.univ : Finset Ex42Block),
        R.parts = Finset.univ.image ex42ResLitPart := by
  rintro ⟨R, hR⟩
  have hcov : (Finset.univ.image ex42ResLitPart).biUnion id = Finset.univ := by
    rw [← hR, ← Finset.sup_eq_biUnion, R.sup_parts]
  have h5 : (⟨5⟩ : Ex42Block) ∈ (Finset.univ.image ex42ResLitPart).biUnion id := by
    rw [hcov]; exact Finset.mem_univ _
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq] at h5
  rcases h5 with ⟨_, ⟨u, rfl⟩, hmem⟩
  exact ex42_lit_misses_six.2.2.1 u hmem

/-- For every `u : Fin 3`, the literal block set `ex42ResLitPart u` fails to be an
`α`-resolution class of `(Fin 4, Ex42Block)` for any `α : ℕ`. -/
theorem ex42_lit_not_resolutionClass (u : Fin 3) :
    ¬ ∃ α : ℕ, IsResolutionClass (Fin 4) (ex42ResLitPart u) α := by
  classical
  rintro ⟨α, hC⟩
  rw [isResolutionClass_iff_filter] at hC
  rcases hC with ⟨_, _, hα⟩
  have hsum_pair : ∀ u' : Fin 3, u'.1 < 2 → ∀ x : Fin 4,
      ((ex42ResLitPart u').filter (fun b : Ex42Block ↦ x ∈ b)).card =
        (if ex42Matrix x ⟨u'.1, by omega⟩ = 1 then 1 else 0) +
          (if ex42Matrix x ⟨4 - u'.1, by omega⟩ = 1 then 1 else 0) := by
    intro u' hu' x
    have hnot : (⟨⟨u'.1, by omega⟩⟩ : Ex42Block) ∉
        ({⟨⟨4 - u'.1, by omega⟩⟩} : Finset Ex42Block) := by
      simp only [Finset.mem_singleton, Ex42Block.ext_iff, Fin.ext_iff]
      omega
    rw [Finset.card_filter, ex42ResLitPart_def, Finset.sum_insert hnot,
      Finset.sum_singleton, mem_ex42Block_iff, mem_ex42Block_iff]
  fin_cases u
  · have h1 := hα 1
    have h3 := hα 3
    dsimp only at h1 h3
    change ((ex42ResLitPart 0).filter (fun b : Ex42Block ↦ (1 : Fin 4) ∈ b)).card = α at h1
    change ((ex42ResLitPart 0).filter (fun b : Ex42Block ↦ (3 : Fin 4) ∈ b)).card = α at h3
    rw [hsum_pair 0 (by omega) 1] at h1
    rw [hsum_pair 0 (by omega) 3] at h3
    simp [ex42Matrix_def] at h1 h3
    omega
  · have h2 := hα 2
    have h3 := hα 3
    dsimp only at h2 h3
    change ((ex42ResLitPart 1).filter (fun b : Ex42Block ↦ (2 : Fin 4) ∈ b)).card = α at h2
    change ((ex42ResLitPart 1).filter (fun b : Ex42Block ↦ (3 : Fin 4) ∈ b)).card = α at h3
    rw [hsum_pair 1 (by omega) 2] at h2
    rw [hsum_pair 1 (by omega) 3] at h3
    simp [ex42Matrix_def] at h2 h3
    omega
  · have h0 := hα 0
    have h1 := hα 1
    dsimp only at h0 h1
    change ((ex42ResLitPart 2).filter (fun b : Ex42Block ↦ (0 : Fin 4) ∈ b)).card = α at h0
    change ((ex42ResLitPart 2).filter (fun b : Ex42Block ↦ (1 : Fin 4) ∈ b)).card = α at h1
    have h2' : ex42ResLitPart 2 = {⟨2⟩} := by
      rw [ex42ResLitPart_def]
      have heq1 : (⟨⟨(2 : Fin 3).1, by omega⟩⟩ : Ex42Block) = ⟨2⟩ := rfl
      have heq2 : (⟨⟨4 - (2 : Fin 3).1, by omega⟩⟩ : Ex42Block) = ⟨2⟩ := rfl
      rw [heq1, heq2, Finset.pair_eq_singleton]
    rw [h2', Finset.card_filter, Finset.sum_singleton, mem_ex42Block_iff] at h0 h1
    simp [ex42Matrix_def] at h0 h1
    omega

/-- For every `u ∈ {1, 2, 3}` (0-based `u : Fin 3`), the submatrix `(M^u, M^{6-u})` of
`ex42Matrix` fails to have constant row sums. -/
theorem ex42_lit_row_sums_not_const (u : Fin 3) :
    ∃ x₁ x₂ : Fin 4,
      ex42Matrix x₁ ⟨u.1, by omega⟩ + ex42Matrix x₁ ⟨4 - u.1, by omega⟩ ≠
        ex42Matrix x₂ ⟨u.1, by omega⟩ + ex42Matrix x₂ ⟨4 - u.1, by omega⟩ := by
  fin_cases u
  · refine ⟨1, 2, ?_⟩; norm_num [ex42Matrix_def]
  · refine ⟨2, 3, ?_⟩; norm_num [ex42Matrix_def]
  · refine ⟨0, 1, ?_⟩; norm_num [ex42Matrix_def]

/-- Non-vacuity and repair verification for the `(4, 2)` resolution partition: the repaired pairs
`{u, 7 - u}` (`u ∈ {1, 2, 3}`) all have cardinality `2` and partition `[1:6]`, matching
`ex42Resolution` as a `1`-resolution of `(Fin 4, Ex42Block)` with constant row sums `1` and `1`-bit
communication cost. -/
theorem ex42_repaired_idx_partition :
    (∀ u ∈ ({1, 2, 3} : Finset ℕ), (ex42ResRepIdx u).card = 2) ∧
      (({1, 2, 3} : Finset ℕ).biUnion ex42ResRepIdx = Finset.Icc 1 6) ∧
      (∀ u : Fin 3, ∀ x : Fin 4,
        ex42Matrix x ⟨u.1, by omega⟩ + ex42Matrix x ⟨5 - u.1, by omega⟩ = 1) ∧
      IsAlphaResolution (Fin 4) ex42Resolution 1 ∧
      commCost ex42ResPrior (ex42ResMech 1) = 1 := by
  refine ⟨by decide, by decide, fun u x ↦ ?_, isAlphaResolution_ex42Resolution,
    (commCost_ex42ResMech zero_le_one).1⟩
  fin_cases u <;> fin_cases x <;> norm_num [ex42Matrix_def]

end ExampleFourTwoLitErratum

end Papers.arxiv_2307_03962
