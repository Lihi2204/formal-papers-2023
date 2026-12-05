module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Patra, Jyoti Rani, Sanjay Kumar
   Mahto, "Spectral properties of the Rhaly operator on weighted null sequence spaces and
   associated operator ideals", arXiv:2305.04624, https://arxiv.org/abs/2305.04624. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04624.PointSpectrum
public import Papers.arxiv_2305_04624.ResolventBound

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fine Spectrum Summary and Vanishing-Infimum Witness for the Rhaly Operator on $c_0(s)$

This module completes the Section 4 fine-spectrum partition of the Rhaly operator `rhalyOp` on
weighted null sequence spaces `SequenceSpace.WeightedC0 s hs ℂ` from Patra, Rani, and Mahto
(`arXiv:2305.04624` / `arXiv:2305.04624v1`) under standard Lean axioms, and constructs an explicit
strictly decreasing weight with $\inf_n s_n = 0$ on which every spectral subdivision in the summary
theorem is simultaneously inhabited.

## Main declarations

* **Residual and continuous spectrum formulas**: `rhalyDualPointSpecSet_union_sdiff_eq`,
  `residualSpectrum_rhalyOp_eq`, `residualSpectrum_rhalyOp_eq_union`,
  `zero_mem_continuousSpectrum_rhalyOp`, `singleton_zero_subset_continuousSpectrum_rhalyOp`,
  `continuousSpectrum_rhalyOp_subset`.
* **Combined fine-spectrum summary theorems**: `main_spectrum_bounded`,
  `main_spectrum_antitone`.
* **Intended-domain $\inf_n s_n = 0$ witness**: `telescopicRhalySeq`, `invSqrtWeight`,
  `iInf_invSqrtWeight`, `telescopicRhaly_invSqrt_memMatrixClass`,
  `telescopicRhalySeq_zero_mem_pointSpectrum`,
  `telescopicRhalySeq_three_mem_diag_sdiff_pointSpec`,
  `telescopicRhalySeq_three_mem_residualSpectrum`,
  `quarter_add_quarter_I_mem_dualPointSpecSet`,
  `quarter_add_quarter_I_mem_residualSpectrum`,
  `zero_mem_continuousSpectrum_telescopicRhaly`,
  `exists_vanishingInf_fineSpectrum_witness`.

## Source correspondence

* Theorem 4.9 (`Manuscript.tex:745-766`):
  - Parts (i) and (ii) are `pointSpectrum_rhalyOp_eq` and `pointSpectrum_precomp_rhalyOp_eq` in
    `Papers.arxiv_2305_04624.PointSpectrum`.
  - Part (iii): `rhalyDualPointSpecSet_union_sdiff_eq`, `residualSpectrum_rhalyOp_eq`,
    `residualSpectrum_rhalyOp_eq_union`.
  - Part (iv): `spectrum_rhalyOp_subset` in `Papers.arxiv_2305_04624.ResolventBound`.
  - Part (v): `zero_mem_continuousSpectrum_rhalyOp`,
    `singleton_zero_subset_continuousSpectrum_rhalyOp`, `continuousSpectrum_rhalyOp_subset`.
  - Combined statements: `main_spectrum_bounded` (parts (i)–(iii) for bounded positive weights)
    and `main_spectrum_antitone` (parts (i)–(v) for antitone positive weights).
* `Manuscript.tex:103` ($\inf_k s_k = 0$ domain motivation):
  `exists_vanishingInf_fineSpectrum_witness`.

Power-weight characterizations in parts (i)–(iii) and the upper set-difference bound in part (v)
inherit the bounded partial-sum hypothesis `hpsum` on $\sum_{k < n} (a_k - \chi / (k + 1))$ from
`Papers.arxiv_2305_04624.SpectralAsymptotics` and `Papers.arxiv_2305_04624.PointSpectrum`. By
contrast, `zero_mem_continuousSpectrum_rhalyOp` (the first inclusion $\{0\} \subseteq \sigma_c(R_a)$
in part (v)) holds unconditionally for every strictly positive weight $s$ without `hpsum`,
$\chi \neq 0$, or monotonicity of $s$.
-/

namespace Papers.arxiv_2305_04624

public section

open Filter Topology SequenceSpace
open scoped BigOperators

/-! ### Section 1: Residual Spectrum, Continuous Spectrum, and Combined Summary -/

section FineSpectrumSummary

private lemma memLInftySeq_of_antitone_pos {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs_anti : Antitone s) : MemLInftySeq s := by
  rw [memLInftySeq_def]
  refine ⟨s 0, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (hs n).le]
  exact hs_anti (Nat.zero_le n)

/-- Set-algebraic decomposition `(A₂ ∪ S) \ A₁ = A₂ ∪ (S \ A₁)` for the Rhaly spectral sets,
using `A₂ ∩ S = ∅` and `A₁ ⊆ S`. -/
theorem rhalyDualPointSpecSet_union_sdiff_eq (a s : ℕ → ℝ) (χ : ℝ) :
    (rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a) \ rhalyPointSpecSet a s χ =
      rhalyDualPointSpecSet a s χ ∪ (rhalyDiagSet a \ rhalyPointSpecSet a s χ) := by
  rw [Set.union_sdiff_distrib,
    ((disjoint_rhalyDualPointSpecSet_rhalyDiagSet a s χ).mono_right
      (rhalyPointSpecSet_subset_rhalyDiagSet a s χ)).sdiff_eq_left]

/-- Exact set-difference formula `(A₂ ∪ S) \ A₁` for the residual spectrum of `rhalyOp` on
`WeightedC0 s hs ℂ` under `(n + 1) * a n → χ`, bounded partial sums `hpsum`, and bounded
positive weight `s`. -/
theorem residualSpectrum_rhalyOp_eq {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA) =
      (rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a) \ rhalyPointSpecSet a s χ := by
  rw [ContinuousLinearMap.residualSpectrum_eq_pointSpectrum_precomp_sdiff,
    pointSpectrum_precomp_rhalyOp_eq ha_pos ha_lim hpsum hs hs_bdd hA,
    pointSpectrum_rhalyOp_eq ha_pos ha_lim hpsum hs hA]

/-- Disjoint-union form `A₂ ∪ (S \ A₁)` for the residual spectrum of `rhalyOp` on
`WeightedC0 s hs ℂ`. -/
theorem residualSpectrum_rhalyOp_eq_union {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA) =
      rhalyDualPointSpecSet a s χ ∪ (rhalyDiagSet a \ rhalyPointSpecSet a s χ) := by
  rw [residualSpectrum_rhalyOp_eq ha_pos ha_lim hpsum hs hs_bdd hA,
    rhalyDualPointSpecSet_union_sdiff_eq]

/-- Unconditional membership `0 ∈ continuousSpectrum ℂ (rhalyOp s s hs hs hA)` for any strictly
positive real sequence `a` with `(n + 1) * a n → χ` and any strictly positive weight `s` on which
`R_a` is bounded; requires neither `χ ≠ 0`, nor `hpsum`, nor monotonicity/boundedness of `s`. -/
theorem zero_mem_continuousSpectrum_rhalyOp {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hs : ∀ n, 0 < s n)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    (0 : ℂ) ∈ ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) := by
  have h0_cl : (0 : ℂ) ∈ closure (Set.range fun n : ℕ ↦ (a n : ℂ)) := by
    rw [← rhalyDiagSet_def, closure_rhalyDiagSet ha_lim]
    exact Set.mem_insert 0 _
  exact (ContinuousLinearMap.mem_continuousSpectrum_iff_notMem_pointSpectrum _ 0).mpr
    ⟨closure_range_subset_spectrum_rhalyOp ha_pos hs hA h0_cl,
      zero_notMem_pointSpectrum_rhalyOp ha_pos hs hA,
      zero_notMem_pointSpectrum_precomp_rhalyOp ha_pos hs hA⟩

/-- Singleton-inclusion form `{0} ⊆ continuousSpectrum ℂ (rhalyOp s s hs hs hA)` for strictly
positive `a` with `(n + 1) * a n → χ` and strictly positive weight `s`. -/
theorem singleton_zero_subset_continuousSpectrum_rhalyOp {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hs : ∀ n, 0 < s n)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ({(0 : ℂ)} : Set ℂ) ⊆ ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) :=
  Set.singleton_subset_iff.mpr (zero_mem_continuousSpectrum_rhalyOp ha_pos ha_lim hs hA)

/-- Upper enclosure for the continuous spectrum of `rhalyOp` on `WeightedC0 s hs ℂ` when `s` is
strictly positive and antitone, `(n + 1) * a n → χ ≠ 0`, and `hpsum` holds. -/
theorem continuousSpectrum_rhalyOp_subset {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hχ : χ ≠ 0) (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) ⊆
      ({lam ∈ (closure (rhalyDiagSet a))ᶜ | ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2} ∪
        closure (rhalyDiagSet a)) \
      (rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a) := by
  intro lam hmem
  obtain ⟨hspec, _, hnpre⟩ :=
    (ContinuousLinearMap.mem_continuousSpectrum_iff_notMem_pointSpectrum _ lam).mp hmem
  have hspec' := spectrum_rhalyOp_subset ha_pos ha_lim hχ hs hs_anti hA hspec
  rw [← rhalyDiagSet_def] at hspec'
  rw [pointSpectrum_precomp_rhalyOp_eq ha_pos ha_lim hpsum hs
    (memLInftySeq_of_antitone_pos hs hs_anti) hA] at hnpre
  exact ⟨hspec', hnpre⟩

/-- Combined fine-spectrum summary for bounded positive weights `s`: simultaneously characterizes
`pointSpectrum ℂ R_a`, `pointSpectrum ℂ (precomp ℂ R_a)`, and `residualSpectrum ℂ R_a`. -/
theorem main_spectrum_bounded {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) = rhalyPointSpecSet a s χ ∧
      ContinuousLinearMap.pointSpectrum ℂ
        (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
          StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) =
        rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a ∧
      ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA) =
        rhalyDualPointSpecSet a s χ ∪ (rhalyDiagSet a \ rhalyPointSpecSet a s χ) :=
  ⟨pointSpectrum_rhalyOp_eq ha_pos ha_lim hpsum hs hA,
    pointSpectrum_precomp_rhalyOp_eq ha_pos ha_lim hpsum hs hs_bdd hA,
    residualSpectrum_rhalyOp_eq_union ha_pos ha_lim hpsum hs hs_bdd hA⟩

/-- Full five-part fine-spectrum summary for strictly positive antitone weights `s`: combines the
exact point, transpose-point, and residual spectrum characterizations with the closed-disk spectrum
enclosure and lower/upper continuous spectrum bounds. -/
theorem main_spectrum_antitone {a s : ℕ → ℝ} {χ : ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ))
    (hχ : χ ≠ 0) (hpsum : MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - χ / ((k : ℝ) + 1))))
    (hs : ∀ n, 0 < s n) (hs_anti : Antitone s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) :
    ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) = rhalyPointSpecSet a s χ ∧
      ContinuousLinearMap.pointSpectrum ℂ
        (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
          StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) =
        rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a ∧
      ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA) =
        rhalyDualPointSpecSet a s χ ∪ (rhalyDiagSet a \ rhalyPointSpecSet a s χ) ∧
      spectrum ℂ (rhalyOp s s hs hs hA) ⊆
        {lam ∈ (closure (rhalyDiagSet a))ᶜ | ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2} ∪
          closure (rhalyDiagSet a) ∧
      ((0 : ℂ) ∈ ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) ∧
        ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) ⊆
          ({lam ∈ (closure (rhalyDiagSet a))ᶜ | ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2} ∪
            closure (rhalyDiagSet a)) \
          (rhalyDualPointSpecSet a s χ ∪ rhalyDiagSet a)) := by
  have hs_bdd : MemLInftySeq s := memLInftySeq_of_antitone_pos hs hs_anti
  have hspec : spectrum ℂ (rhalyOp s s hs hs hA) ⊆
      {lam ∈ (closure (rhalyDiagSet a))ᶜ | ‖lam - (χ / 2 : ℂ)‖ ≤ χ / 2} ∪
        closure (rhalyDiagSet a) := by
    simpa only [rhalyDiagSet_def] using spectrum_rhalyOp_subset ha_pos ha_lim hχ hs hs_anti hA
  exact ⟨pointSpectrum_rhalyOp_eq ha_pos ha_lim hpsum hs hA,
    pointSpectrum_precomp_rhalyOp_eq ha_pos ha_lim hpsum hs hs_bdd hA,
    residualSpectrum_rhalyOp_eq_union ha_pos ha_lim hpsum hs hs_bdd hA,
    hspec,
    zero_mem_continuousSpectrum_rhalyOp ha_pos ha_lim hs hA,
    continuousSpectrum_rhalyOp_subset ha_pos ha_lim hχ hpsum hs hs_anti hA⟩

end FineSpectrumSummary

/-! ### Section 2: Joint Vanishing-Infimum Witness Inhabiting All Spectral Subdivisions -/

section VanishingInfWitness

/-- Perturbed Cesàro sequence `a n = (n + 1)⁻¹ + ((n + 1) * (n + 2))⁻¹` satisfying `(n + 1) a n → 1`
with telescoping partial-sum remainder `∑_{k < n} (a k - 1 / (k + 1)) = 1 - (n + 1)⁻¹`. -/
noncomputable def telescopicRhalySeq (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹

/-- Definitional unfolding of `telescopicRhalySeq`. -/
theorem telescopicRhalySeq_def :
    telescopicRhalySeq = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := (rfl)

/-- Coordinate evaluation of `telescopicRhalySeq`. -/
@[simp] theorem telescopicRhalySeq_apply (n : ℕ) :
    telescopicRhalySeq n = ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := (rfl)

/-- Every entry of `telescopicRhalySeq` is strictly positive. -/
theorem telescopicRhalySeq_pos (n : ℕ) : 0 < telescopicRhalySeq n := by
  rw [telescopicRhalySeq_apply]; positivity

/-- `((n : ℝ) + 1) * telescopicRhalySeq n` converges to `1` as `n → ∞`. -/
theorem tendsto_succ_mul_telescopicRhalySeq :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * telescopicRhalySeq n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at hadd
  exact hadd.congr fun n ↦ by
    rw [telescopicRhalySeq_apply]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]

private lemma sum_telescopicRhalySeq_sub (n : ℕ) :
    ∑ k ∈ Finset.range n, (telescopicRhalySeq k - 1 / ((k : ℝ) + 1)) = 1 - ((n : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, telescopicRhalySeq_apply]
    have hdiff : ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ - 1 / ((n : ℝ) + 1) =
        ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
      field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]; ring
    rw [hdiff]; push_cast; ring

/-- The partial sums `∑_{k < n} (telescopicRhalySeq k - 1 / (k + 1))` form a bounded sequence. -/
theorem memLInftySeq_psum_telescopicRhalySeq :
    MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (telescopicRhalySeq k - 1 / ((k : ℝ) + 1))) := by
  rw [memLInftySeq_def]
  refine ⟨1, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  rw [sum_telescopicRhalySeq_sub n]
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hinv_pos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (by linarith)]; linarith

/-- Inverse square-root weight `s n = (n + 1) ^ (-1 / 2)` with `⨅ n, s n = 0`. -/
noncomputable def invSqrtWeight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `invSqrtWeight`. -/
theorem invSqrtWeight_def : invSqrtWeight = fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := (rfl)

/-- Coordinate evaluation of `invSqrtWeight`. -/
@[simp] theorem invSqrtWeight_apply (n : ℕ) :
    invSqrtWeight n = ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := (rfl)

/-- Every entry of `invSqrtWeight` is strictly positive. -/
theorem invSqrtWeight_pos (n : ℕ) : 0 < invSqrtWeight n := by
  rw [invSqrtWeight_apply]; exact Real.rpow_pos_of_pos (by positivity) _

/-- `invSqrtWeight` is strictly decreasing on `ℕ`. -/
theorem strictAnti_invSqrtWeight : StrictAnti invSqrtWeight := fun m n hmn ↦ by
  rw [invSqrtWeight_apply, invSqrtWeight_apply]
  exact Real.rpow_lt_rpow_of_neg (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hmn 1) (by norm_num)

/-- The infimum of `invSqrtWeight` over `ℕ` vanishes (`⨅ n, invSqrtWeight n = 0`). -/
theorem iInf_invSqrtWeight : (⨅ n : ℕ, invSqrtWeight n) = 0 := by
  refine le_antisymm ?_ (le_ciInf fun n ↦ (invSqrtWeight_pos n).le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have ht : Tendsto invSqrtWeight atTop (𝓝 0) := by
    rw [invSqrtWeight_def]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε))
  have hle : invSqrtWeight N < ε := hN N le_rfl
  exact (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (invSqrtWeight_pos n).le⟩ N).trans (by linarith)

/-- `rhalyMatrix` of `telescopicRhalySeq` defines a bounded operator on `c₀(invSqrtWeight)`. -/
theorem telescopicRhaly_invSqrt_memMatrixClass :
    MemMatrixClass (rhalyMatrix fun n ↦ (telescopicRhalySeq n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ invSqrtWeight_pos))
      (Set.range (weightedC0ToSeqLM ℂ invSqrtWeight_pos)) := by
  refine rhaly_bounded_of_antitone invSqrtWeight_pos strictAnti_invSqrtWeight.antitone ?_
  rw [memLInftySeq_def]
  refine ⟨2, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have hprod : ((n : ℝ) + 1) * telescopicRhalySeq n = 1 + ((n : ℝ) + 2)⁻¹ := by
    rw [telescopicRhalySeq_apply]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (n : ℝ) + 2 ≠ 0)]
  have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
    Real.norm_of_nonneg (telescopicRhalySeq_pos n).le, hprod]; linarith

/-- `(telescopicRhalySeq 0 : ℂ) = 3 / 2` belongs to the point spectrum of `rhalyOp` on
`c₀(invSqrtWeight)`. -/
theorem telescopicRhalySeq_zero_mem_pointSpectrum :
    (telescopicRhalySeq 0 : ℂ) ∈ ContinuousLinearMap.pointSpectrum ℂ
      (rhalyOp invSqrtWeight invSqrtWeight invSqrtWeight_pos invSqrtWeight_pos
        telescopicRhaly_invSqrt_memMatrixClass) := by
  refine rhalyDiagSet_gt_chi_subset_pointSpectrum telescopicRhalySeq_pos
    tendsto_succ_mul_telescopicRhalySeq one_ne_zero invSqrtWeight_pos
    (memLInftySeq_of_antitone_pos invSqrtWeight_pos strictAnti_invSqrtWeight.antitone)
    telescopicRhaly_invSqrt_memMatrixClass ⟨0, rfl, ?_⟩
  rw [telescopicRhalySeq_apply]; norm_num

/-- `(telescopicRhalySeq 3 : ℂ) = 3 / 10` lies in `rhalyDiagSet \ rhalyPointSpecSet` for
`(telescopicRhalySeq, invSqrtWeight, 1)`. -/
theorem telescopicRhalySeq_three_mem_diag_sdiff_pointSpec :
    (telescopicRhalySeq 3 : ℂ) ∈
      rhalyDiagSet telescopicRhalySeq \ rhalyPointSpecSet telescopicRhalySeq invSqrtWeight 1 := by
  refine ⟨(mem_rhalyDiagSet_iff _ _).mpr ⟨3, rfl⟩, fun hmem ↦ ?_⟩
  obtain ⟨_, htend⟩ := (mem_rhalyPointSpecSet_iff _ _ _ _).mp hmem
  have ha3 : telescopicRhalySeq 3 = 3 / 10 := by rw [telescopicRhalySeq_apply]; norm_num
  have hexp : (((telescopicRhalySeq 3 : ℂ)⁻¹).re) * 1 = 10 / 3 := by
    rw [re_inv_ofReal_eq, ha3]; norm_num
  rw [hexp] at htend
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤
      telescopicRhalySeq n * invSqrtWeight n * ((n : ℝ) + 1) ^ (10 / 3 : ℝ) := fun n ↦ by
    let x : ℝ := (n : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha_ge : x⁻¹ ≤ telescopicRhalySeq n := by
      rw [telescopicRhalySeq_apply]
      change x⁻¹ ≤ x⁻¹ + (x * ((n : ℝ) + 2))⁻¹
      linarith [inv_pos.mpr (by positivity : 0 < x * ((n : ℝ) + 2))]
    have hpow_eq : x⁻¹ * invSqrtWeight n * x ^ (10 / 3 : ℝ) = x ^ (11 / 6 : ℝ) := by
      rw [invSqrtWeight_apply, show (n : ℝ) + 1 = x from rfl, ← Real.rpow_neg_one x,
        ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1; norm_num
    calc (1 : ℝ) ≤ x ^ (11 / 6 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
      _ = x⁻¹ * invSqrtWeight n * x ^ (10 / 3 : ℝ) := hpow_eq.symm
      _ ≤ telescopicRhalySeq n * invSqrtWeight n * x ^ (10 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ha_ge (invSqrtWeight_pos n).le)
            (Real.rpow_pos_of_pos hx_pos _).le
  linarith [ge_of_tendsto htend (Eventually.of_forall hge1)]

/-- `(telescopicRhalySeq 3 : ℂ)` belongs to the residual spectrum of `rhalyOp` on
`c₀(invSqrtWeight)`. -/
theorem telescopicRhalySeq_three_mem_residualSpectrum :
    (telescopicRhalySeq 3 : ℂ) ∈ ContinuousLinearMap.residualSpectrum ℂ
      (rhalyOp invSqrtWeight invSqrtWeight invSqrtWeight_pos invSqrtWeight_pos
        telescopicRhaly_invSqrt_memMatrixClass) := by
  rw [residualSpectrum_rhalyOp_eq_union telescopicRhalySeq_pos
    tendsto_succ_mul_telescopicRhalySeq memLInftySeq_psum_telescopicRhalySeq
    invSqrtWeight_pos
    (memLInftySeq_of_antitone_pos invSqrtWeight_pos strictAnti_invSqrtWeight.antitone)
    telescopicRhaly_invSqrt_memMatrixClass]
  exact Or.inr telescopicRhalySeq_three_mem_diag_sdiff_pointSpec

/-- The off-diagonal point `(1 / 4 : ℂ) + Complex.I / 4` belongs to
`rhalyDualPointSpecSet telescopicRhalySeq invSqrtWeight 1`. -/
theorem quarter_add_quarter_I_mem_dualPointSpecSet :
    ((1 / 4 : ℂ) + Complex.I / 4) ∈
      rhalyDualPointSpecSet telescopicRhalySeq invSqrtWeight 1 := by
  let μ : ℂ := (1 / 4 : ℂ) + Complex.I / 4
  have hμ_im : μ.im = 1 / 4 := by dsimp [μ]; norm_num
  rw [mem_rhalyDualPointSpecSet_iff, mem_rhalyDiagSet_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · have him := congrArg Complex.im hn; rw [Complex.ofReal_im, hμ_im] at him; norm_num at him
  · have him := congrArg Complex.im h0; rw [Complex.zero_im, hμ_im] at him; norm_num at him
  · have hμ_re_inv : (μ⁻¹).re * 1 = 2 := by
      have hre : μ.re = 1 / 4 := by dsimp [μ]; norm_num
      rw [mul_one, Complex.inv_re, Complex.normSq_apply, hre, hμ_im]; norm_num
    rw [hμ_re_inv]
    have hbase : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))
    refine hbase.congr fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [invSqrtWeight_apply, ← Real.rpow_add hn_pos]; push_cast; congr 2; norm_num

/-- `(1 / 4 : ℂ) + Complex.I / 4` belongs to the residual spectrum of `rhalyOp` on
`c₀(invSqrtWeight)`. -/
theorem quarter_add_quarter_I_mem_residualSpectrum :
    ((1 / 4 : ℂ) + Complex.I / 4) ∈ ContinuousLinearMap.residualSpectrum ℂ
      (rhalyOp invSqrtWeight invSqrtWeight invSqrtWeight_pos invSqrtWeight_pos
        telescopicRhaly_invSqrt_memMatrixClass) := by
  rw [residualSpectrum_rhalyOp_eq_union telescopicRhalySeq_pos
    tendsto_succ_mul_telescopicRhalySeq memLInftySeq_psum_telescopicRhalySeq
    invSqrtWeight_pos
    (memLInftySeq_of_antitone_pos invSqrtWeight_pos strictAnti_invSqrtWeight.antitone)
    telescopicRhaly_invSqrt_memMatrixClass]
  exact Or.inl quarter_add_quarter_I_mem_dualPointSpecSet

/-- `0` belongs to the continuous spectrum of `rhalyOp` on `c₀(invSqrtWeight)`. -/
theorem zero_mem_continuousSpectrum_telescopicRhaly :
    (0 : ℂ) ∈ ContinuousLinearMap.continuousSpectrum ℂ
      (rhalyOp invSqrtWeight invSqrtWeight invSqrtWeight_pos invSqrtWeight_pos
        telescopicRhaly_invSqrt_memMatrixClass) :=
  zero_mem_continuousSpectrum_rhalyOp telescopicRhalySeq_pos
    tendsto_succ_mul_telescopicRhalySeq invSqrtWeight_pos telescopicRhaly_invSqrt_memMatrixClass

/-- Joint intended-domain non-vacuity witness on `(telescopicRhalySeq, invSqrtWeight)`:
verifies all hypotheses of the fine-spectrum summary simultaneously on a strictly decreasing weight
with `⨅ n, s n = 0`, while inhabiting `pointSpectrum`, both components `S \ A₁` and `A₂` of
`residualSpectrum`, and `continuousSpectrum`. -/
theorem exists_vanishingInf_fineSpectrum_witness :
    let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ + (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹
    let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    (∀ n, 0 < a n) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 1) ∧
      MemLInftySeq (fun n ↦ ∑ k ∈ Finset.range n, (a k - 1 / ((k : ℝ) + 1))) ∧
      ∃ (hs : ∀ n, 0 < s n)
        (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
          (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))),
        (StrictAnti s ∧ (⨅ n : ℕ, s n) = 0) ∧
          (a 0 : ℂ) ∈ ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) ∧
          ((a 3 : ℂ) ∈ rhalyDiagSet a \ rhalyPointSpecSet a s 1 ∧
            (a 3 : ℂ) ∈ ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA)) ∧
          (((1 / 4 : ℂ) + Complex.I / 4) ∈ rhalyDualPointSpecSet a s 1 ∧
            ((1 / 4 : ℂ) + Complex.I / 4) ∈
              ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA)) ∧
          (0 : ℂ) ∈ ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) :=
  ⟨telescopicRhalySeq_pos, tendsto_succ_mul_telescopicRhalySeq,
    memLInftySeq_psum_telescopicRhalySeq, invSqrtWeight_pos,
    telescopicRhaly_invSqrt_memMatrixClass,
    ⟨strictAnti_invSqrtWeight, iInf_invSqrtWeight⟩,
    telescopicRhalySeq_zero_mem_pointSpectrum,
    ⟨telescopicRhalySeq_three_mem_diag_sdiff_pointSpec,
      telescopicRhalySeq_three_mem_residualSpectrum⟩,
    ⟨quarter_add_quarter_I_mem_dualPointSpecSet, quarter_add_quarter_I_mem_residualSpectrum⟩,
    zero_mem_continuousSpectrum_telescopicRhaly⟩

end VanishingInfWitness

end

end Papers.arxiv_2305_04624
