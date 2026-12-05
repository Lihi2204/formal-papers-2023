module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio A. DiMarco, "Zygmund graphs are
   thin for doubling measures", arXiv:2306.12852 (v1), https://arxiv.org/abs/2306.12852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.NormedZygmund
public import PaperLib.Analysis.SpecialFunctions.ArctanDeriv
public import PaperLib.MeasureTheory.Covering.ThinSet

/-!
# Preliminaries on Zygmund Spaces, Affine Ball Approximation, Doubling Measures, and Porosity

Paper-specific preliminary characterizations and scale-strictness results for Claudio A. DiMarco,
*Zygmund graphs are thin for doubling measures* (`arXiv:2306.12852v1`):

1. **Two-valued sign identities**: multiplicative absolute-value identities
   `Papers.«arxiv-2306.12852».nonnegSign_mul_eq_abs` and
   `Papers.«arxiv-2306.12852».mul_nonnegSign_eq_abs` complementing `Real.nonnegSign` from
   `PaperLib.Analysis.SpecialFunctions.ArctanDeriv`.
2. **Euclidean Zygmund class characterizations and critical Weierstrass cosine series**:
   paper-exact extended-supremum
   (`Papers.«arxiv-2306.12852».memZygmundClass_euclidean_iff_iSup`) and real divided-difference
   quotient-set (`Papers.«arxiv-2306.12852».memZygmundClass_euclidean_iff_bddAbove`,
   `Papers.«arxiv-2306.12852».sSup_secondDiff_quotient_eq`) formulations of
   $\Lambda_*(\mathbb{R}^d)$, together with Hardy's critical odd-integer Weierstrass cosine series
   `Papers.«arxiv-2306.12852».weierstrassCos_nat_odd_properties`.
3. **Strict function-space scale inclusions**: the inhomogeneous global Lipschitz submodule
   `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule`, its identification with
   `TauCeti.holderSubmodule 1`, and proper inclusions
   $\Lambda_1(\mathbb{R}^{d+1}) \subsetneq \Lambda_*(\mathbb{R}^{d+1}) \subsetneq
   \Lambda_\alpha(\mathbb{R}^{d+1})$ for $0 < \alpha < 1$.
4. **Uniform ball affine approximation via `sSup`**: characterizations
   `Papers.«arxiv-2306.12852».isHomZygmund_iff_exists_affineMap_ball_sSup` and
   `Papers.«arxiv-2306.12852».memZygmundClass_iff_isBounded_and_exists_affineMap_ball_sSup` of
   Zygmund functions on $\mathbb{R}^d$ via $\sup_{x \in B(x_0, r)} |f(x) - P(x)| \le M r$.
5. **Doubling measures, uniform porosity, and thinness**: positive-constant half-radius closed-ball
   characterization
   `Papers.«arxiv-2306.12852».isDoublingMetricMeasure_iff_exists_pos_closedBall_half`, all-ball
   contained-subball characterization
   `Papers.«arxiv-2306.12852».isUniformlyPorous_iff_forall_ball_subset` (and its Euclidean
   specialization), and direct deduction of `MeasureTheory.IsThinForDoublingMeasures` via
   `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_of_forall_ball_subset`.

## Main declarations

* `Papers.«arxiv-2306.12852».nonnegSign_mul_eq_abs`,
  `Papers.«arxiv-2306.12852».mul_nonnegSign_eq_abs`
* `Papers.«arxiv-2306.12852».eZygmundSeminorm_euclidean_eq_iSup`,
  `Papers.«arxiv-2306.12852».memZygmundClass_euclidean_iff_iSup`,
  `Papers.«arxiv-2306.12852».bddAbove_secondDiff_quotient`,
  `Papers.«arxiv-2306.12852».sSup_secondDiff_quotient_eq`,
  `Papers.«arxiv-2306.12852».memZygmundClass_euclidean_iff_bddAbove`,
  `Papers.«arxiv-2306.12852».weierstrassCos_nat_odd_properties`
* `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule`,
  `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule_def`,
  `Papers.«arxiv-2306.12852».mem_boundedLipschitzSubmodule_iff`,
  `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule_eq_holderSubmodule_one`,
  `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule_le_zygmundSubmodule`,
  `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule_lt_zygmundSubmodule_euclidean`,
  `Papers.«arxiv-2306.12852».zygmundSubmodule_lt_holderSubmodule_euclidean`
* `Papers.«arxiv-2306.12852».isHomZygmund_iff_exists_affineMap_ball_sSup`,
  `Papers.«arxiv-2306.12852».memZygmundClass_iff_isBounded_and_exists_affineMap_ball_sSup`,
  `Papers.«arxiv-2306.12852».exists_affineMap_ball_sSup_and_not_memZygmundClass`
* `Papers.«arxiv-2306.12852».isDoublingMetricMeasure_iff_exists_pos_closedBall_half`,
  `Papers.«arxiv-2306.12852».isUniformlyPorous_iff_forall_ball_subset`,
  `Papers.«arxiv-2306.12852».isUniformlyPorous_euclidean_iff_forall_ball_subset`,
  `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_of_forall_ball_subset`

## Source correspondence

* `main.tex` (`arXiv:2306.12852v1`):
  * Section 1, critical odd-integer Weierstrass cosine series (lines 90–98):
    `Papers.«arxiv-2306.12852».weierstrassCos_nat_odd_properties`.
  * Section 1, `\label{zyg_class}` and `\label{sup_2nd_diff}` (lines 99–105):
    `Papers.«arxiv-2306.12852».eZygmundSeminorm_euclidean_eq_iSup`,
    `Papers.«arxiv-2306.12852».memZygmundClass_euclidean_iff_iSup`,
    `Papers.«arxiv-2306.12852».bddAbove_secondDiff_quotient`,
    `Papers.«arxiv-2306.12852».sSup_secondDiff_quotient_eq`,
    `Papers.«arxiv-2306.12852».memZygmundClass_euclidean_iff_bddAbove`.
  * Section 1, scale inclusions $\Lambda_1(\mathbb{R}^d) \subset \Lambda_*(\mathbb{R}^d) \subset
    \Lambda_\alpha(\mathbb{R}^d)$ (line 107):
    `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule`,
    `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule_eq_holderSubmodule_one`,
    `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule_le_zygmundSubmodule`,
    `Papers.«arxiv-2306.12852».boundedLipschitzSubmodule_lt_zygmundSubmodule_euclidean`,
    `Papers.«arxiv-2306.12852».zygmundSubmodule_lt_holderSubmodule_euclidean`.
  * Section 2, two-valued sign function $\mathrm{sign}(x)$ (lines 119–122):
    `Real.nonnegSign` (imported from `PaperLib.Analysis.SpecialFunctions.ArctanDeriv`),
    `Papers.«arxiv-2306.12852».nonnegSign_mul_eq_abs`,
    `Papers.«arxiv-2306.12852».mul_nonnegSign_eq_abs`.
  * Section 2, `\label{doubling_def}` and thinness definition (lines 125–131):
    `Papers.«arxiv-2306.12852».isDoublingMetricMeasure_iff_exists_pos_closedBall_half`,
    `MeasureTheory.IsThinForDoublingMeasures`.
  * Section 2, `\label{plane_approx}` and `\label{M_def}` (lines 135–141):
    `Papers.«arxiv-2306.12852».isHomZygmund_iff_exists_affineMap_ball_sSup`,
    `Papers.«arxiv-2306.12852».memZygmundClass_iff_isBounded_and_exists_affineMap_ball_sSup`,
    `Papers.«arxiv-2306.12852».exists_affineMap_ball_sSup_and_not_memZygmundClass`.
  * Section 2, `\label{porous_def}` (lines 244–247):
    `Papers.«arxiv-2306.12852».isUniformlyPorous_iff_forall_ball_subset`,
    `Papers.«arxiv-2306.12852».isUniformlyPorous_euclidean_iff_forall_ball_subset`,
    `Papers.«arxiv-2306.12852».isThinForDoublingMeasures_of_forall_ball_subset`.
-/

public section

namespace Papers.arxiv_2306_12852

open Filter Set TauCeti MeasureTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Multiplicative Identities for the Two-Valued Sign Function -/

/-- Multiplying any real number `x` on the left by `Real.nonnegSign x` yields `|x|`. -/
theorem nonnegSign_mul_eq_abs (x : ℝ) : Real.nonnegSign x * x = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [Real.nonnegSign_of_nonneg hx, one_mul, abs_of_nonneg hx]
  · rw [Real.nonnegSign_of_neg hx, neg_one_mul, abs_of_neg hx]

/-- Multiplying any real number `x` on the right by `Real.nonnegSign x` yields `|x|`. -/
theorem mul_nonnegSign_eq_abs (x : ℝ) : x * Real.nonnegSign x = |x| := by
  rw [mul_comm, nonnegSign_mul_eq_abs]

/-! ### 2. Euclidean Zygmund Characterizations and Critical Weierstrass Cosine Series -/

section EuclideanZygmund

private lemma norm_secondDiff_euclidean_eq_abs {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x h : EuclideanSpace ℝ (Fin d)) :
    ‖secondDiff f x h‖ = |f (x + h) + f (x - h) - 2 * f x| := by
  rw [secondDiff_apply, smul_eq_mul, Real.norm_eq_abs]

/-- On `EuclideanSpace ℝ (Fin d)`, `TauCeti.eZygmundSeminorm f` equals the unguarded extended
supremum of `|f (x + h) + f (x - h) - 2 * f x| / ‖h‖` over all `x, h : EuclideanSpace ℝ (Fin d)`. -/
theorem eZygmundSeminorm_euclidean_eq_iSup {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eZygmundSeminorm f =
      ⨆ (x : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)),
        ENNReal.ofReal (|f (x + h) + f (x - h) - 2 * f x| / ‖h‖) := by
  rw [← iSup_ofReal_norm_secondDiff_div_eq f]
  simp only [norm_secondDiff_euclidean_eq_abs]

/-- Extended-supremum characterization of `TauCeti.MemZygmundClass` for scalar functions on
`EuclideanSpace ℝ (Fin d)` directly in terms of symmetric second divided differences. -/
theorem memZygmundClass_euclidean_iff_iSup {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemZygmundClass f ↔
      Continuous f ∧ Bornology.IsBounded (Set.range f) ∧
        (⨆ (x : EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)),
          ENNReal.ofReal (|f (x + h) + f (x - h) - 2 * f x| / ‖h‖)) < ∞ := by
  rw [memZygmundClass_iff, eZygmundSeminorm_euclidean_eq_iSup]

/-- For every homogeneous Zygmund function `f : EuclideanSpace ℝ (Fin d) → ℝ`, the set of real
symmetric second divided difference quotients is bounded above by `(nnZygmundSeminorm f : ℝ)`. -/
theorem bddAbove_secondDiff_quotient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsHomZygmund f) :
    BddAbove {q : ℝ | ∃ x h : EuclideanSpace ℝ (Fin d),
      q = |f (x + h) + f (x - h) - 2 * f x| / ‖h‖} := by
  refine ⟨(nnZygmundSeminorm f : ℝ), ?_⟩
  rintro _ ⟨x, h, rfl⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · rw [← norm_secondDiff_euclidean_eq_abs, div_le_iff₀ (norm_pos_iff.mpr hh)]
    exact hf.isZygmundWith_nnZygmundSeminorm.norm_secondDiff_le x h

/-- For every homogeneous Zygmund function `f : EuclideanSpace ℝ (Fin d) → ℝ`, the real supremum of
all symmetric second divided difference quotients equals `(TauCeti.nnZygmundSeminorm f : ℝ)`. -/
theorem sSup_secondDiff_quotient_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsHomZygmund f) :
    sSup {q : ℝ | ∃ x h : EuclideanSpace ℝ (Fin d),
      q = |f (x + h) + f (x - h) - 2 * f x| / ‖h‖} = (nnZygmundSeminorm f : ℝ) := by
  let S : Set ℝ := {q : ℝ | ∃ x h : EuclideanSpace ℝ (Fin d),
    q = |f (x + h) + f (x - h) - 2 * f x| / ‖h‖}
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, 0, by simp⟩
  have hbdd : BddAbove S := bddAbove_secondDiff_quotient hf
  refine le_antisymm (csSup_le ⟨0, h0_mem⟩ ?_) ?_
  · rintro _ ⟨x, h, rfl⟩
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · rw [← norm_secondDiff_euclidean_eq_abs, div_le_iff₀ (norm_pos_iff.mpr hh)]
      exact hf.isZygmundWith_nnZygmundSeminorm.norm_secondDiff_le x h
  · have hs_nonneg : 0 ≤ sSup S := le_csSup hbdd h0_mem
    have hle_ofReal : eZygmundSeminorm f ≤ ENNReal.ofReal (sSup S) := by
      refine (eZygmundSeminorm_le_ofReal_iff hs_nonneg).mpr fun x h ↦ ?_
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
        rw [norm_secondDiff_euclidean_eq_abs, ← div_le_iff₀ hpos]
        exact le_csSup hbdd ⟨x, h, rfl⟩
    rw [← hf.coe_nnZygmundSeminorm_eq_eZygmundSeminorm] at hle_ofReal
    exact (ENNReal.ofReal_le_ofReal_iff hs_nonneg).mp
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hle_ofReal)

/-- Real quotient-set characterization of `TauCeti.MemZygmundClass` on `EuclideanSpace ℝ (Fin d)`:
`f` belongs to the Zygmund class if and only if `f` is continuous, bounded, and its set of symmetric
second divided difference quotients is bounded above in `ℝ`. -/
theorem memZygmundClass_euclidean_iff_bddAbove {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemZygmundClass f ↔
      Continuous f ∧ Bornology.IsBounded (Set.range f) ∧
        BddAbove {q : ℝ | ∃ x h : EuclideanSpace ℝ (Fin d),
          q = |f (x + h) + f (x - h) - 2 * f x| / ‖h‖} := by
  rw [memZygmundClass_iff]
  refine ⟨fun ⟨hcont, hbd, hfin⟩ ↦ ⟨hcont, hbd,
    bddAbove_secondDiff_quotient ⟨hcont, hfin⟩⟩, ?_⟩
  rintro ⟨hcont, hbd, M, hM⟩
  have h0_le : 0 ≤ M := by
    simpa using hM (show (0 : ℝ) ∈ _ from ⟨0, 0, by simp⟩)
  refine ⟨hcont, hbd, lt_of_le_of_lt ((eZygmundSeminorm_le_ofReal_iff h0_le).mpr fun x h ↦ ?_)
    ENNReal.ofReal_lt_top⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · rw [norm_secondDiff_euclidean_eq_abs, ← div_le_iff₀ (norm_pos_iff.mpr hh)]
    exact hM ⟨x, h, rfl⟩

/-- For every odd natural number `b ≥ 3`, Hardy's critical lacunary Weierstrass cosine series
`TauCeti.weierstrassCos (b : ℝ)` belongs to `TauCeti.MemZygmundClass` and attains its opposite
extreme values `(1 - (b : ℝ)⁻¹)⁻¹` at `0` and `-(1 - (b : ℝ)⁻¹)⁻¹` at `1`. -/
theorem weierstrassCos_nat_odd_properties {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b) :
    MemZygmundClass (weierstrassCos (b : ℝ)) ∧
      weierstrassCos (b : ℝ) 0 = (1 - (b : ℝ)⁻¹)⁻¹ ∧
      weierstrassCos (b : ℝ) 1 = -(1 - (b : ℝ)⁻¹)⁻¹ := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_nonneg : 0 ≤ (b : ℝ)⁻¹ := by positivity
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1
  refine ⟨memZygmundClass_weierstrassCos hb1, ?_, ?_⟩
  · rw [weierstrassCos_apply]
    simp only [mul_zero, Real.cos_zero, mul_one]
    exact tsum_geometric_of_lt_one hinv_nonneg hinv_lt
  · rw [weierstrassCos_apply]
    have hterm : ∀ n : ℕ,
        (b : ℝ)⁻¹ ^ n * Real.cos ((b : ℝ) ^ n * Real.pi * 1) = -((b : ℝ)⁻¹ ^ n) := fun n ↦ by
      obtain ⟨k, hk⟩ := hodd.pow (n := n)
      have harg : (b : ℝ) ^ n * Real.pi * 1 = Real.pi + (k : ℝ) * (2 * Real.pi) := by
        have hcast : ((b : ℝ) ^ n) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        rw [hcast]
        ring
      rw [harg, Real.cos_add_nat_mul_two_pi Real.pi k, Real.cos_pi, mul_neg_one]
    simp_rw [hterm]
    rw [tsum_neg, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]

end EuclideanZygmund

/-! ### 3. Bounded Lipschitz Submodule and Strict Scale Embeddings -/

section ScaleInclusions

/-- The `ℝ`-submodule of bounded continuous maps `E →ᵇ F` that are globally Lipschitz, representing
the inhomogeneous Lipschitz class $\Lambda_1(E, F)$. -/
def boundedLipschitzSubmodule (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Submodule ℝ (E →ᵇ F) where
  carrier := {f : E →ᵇ F | ∃ K : ℝ≥0, LipschitzWith K (f : E → F)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨Kf, hKf⟩ ⟨Kg, hKg⟩
    exact ⟨Kf + Kg, hKf.add hKg⟩
  smul_mem' := by
    rintro c f ⟨K, hK⟩
    exact ⟨‖c‖₊ * K, (lipschitzWith_smul c).comp hK⟩

/-- Definitional carrier characterization of `boundedLipschitzSubmodule`. -/
theorem boundedLipschitzSubmodule_def (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    (boundedLipschitzSubmodule E F : Set (E →ᵇ F)) =
      {f : E →ᵇ F | ∃ K : ℝ≥0, LipschitzWith K (f : E → F)} := by
  rfl

/-- Membership in `boundedLipschitzSubmodule` is equivalent to global Lipschitz continuity
of the underlying map. -/
@[simp, grind =]
theorem mem_boundedLipschitzSubmodule_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ᵇ F) :
    f ∈ boundedLipschitzSubmodule E F ↔ ∃ K : ℝ≥0, LipschitzWith K (f : E → F) := by
  exact Iff.rfl

/-- The bounded Lipschitz submodule `boundedLipschitzSubmodule E F` coincides with the
exponent-`1` Hölder submodule `TauCeti.holderSubmodule 1`. -/
theorem boundedLipschitzSubmodule_eq_holderSubmodule_one {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    boundedLipschitzSubmodule E F = holderSubmodule ℝ 1 := by
  ext f
  simp only [mem_boundedLipschitzSubmodule_iff, mem_holderSubmodule_iff, MemHolder, holderWith_one]

/-- Every bounded globally Lipschitz map belongs to the Zygmund submodule:
`boundedLipschitzSubmodule E F ≤ TauCeti.zygmundSubmodule E F`. -/
theorem boundedLipschitzSubmodule_le_zygmundSubmodule {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    boundedLipschitzSubmodule E F ≤ zygmundSubmodule E F := by
  rintro f ⟨K, hK⟩
  exact (mem_zygmundSubmodule_iff f).mpr (hK.memZygmundClass_of_isBounded f.isBounded_range)

/-- Strict proper inclusion $\Lambda_1(\mathbb{R}^{d+1}) \subsetneq \Lambda_*(\mathbb{R}^{d+1})$ on
every positive-dimensional Euclidean space `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem boundedLipschitzSubmodule_lt_zygmundSubmodule_euclidean (d : ℕ) :
    boundedLipschitzSubmodule (EuclideanSpace ℝ (Fin (d + 1))) ℝ <
      zygmundSubmodule (EuclideanSpace ℝ (Fin (d + 1))) ℝ := by
  refine lt_of_le_not_ge boundedLipschitzSubmodule_le_zygmundSubmodule fun hge ↦ ?_
  let hw := memZygmundClass_euclideanWeierstrassSinFour d
  let w : EuclideanSpace ℝ (Fin (d + 1)) →ᵇ ℝ := hw.toBoundedContinuousFunction
  have hw_coe : (w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) = euclideanWeierstrassSinFour d := by
    ext x
    exact hw.toBoundedContinuousFunction_apply x
  have hw_mem : w ∈ zygmundSubmodule (EuclideanSpace ℝ (Fin (d + 1))) ℝ := by
    rw [mem_zygmundSubmodule_iff, hw_coe]
    exact hw
  obtain ⟨K, hK⟩ := (mem_boundedLipschitzSubmodule_iff w).mp (hge hw_mem)
  rw [hw_coe] at hK
  exact not_exists_lipschitzWith_euclideanWeierstrassSinFour d ⟨K, hK⟩

/-- Strict proper inclusion
$\Lambda_*(\mathbb{R}^{d+1}) \subsetneq \Lambda_\alpha(\mathbb{R}^{d+1})$ for every `0 < α < 1` on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem zygmundSubmodule_lt_holderSubmodule_euclidean (d : ℕ) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) :
    zygmundSubmodule (EuclideanSpace ℝ (Fin (d + 1))) ℝ < holderSubmodule ℝ α := by
  refine lt_of_le_not_ge (zygmundSubmodule_le_holderSubmodule_of_lt_one hα1) fun hge ↦ ?_
  have hc_cont : Continuous (truncatedHolderCusp α : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
    (holderWith_truncatedHolderCusp hα1.le).continuous hα0
  have hc_bd : Bornology.IsBounded
      (Set.range (truncatedHolderCusp α : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)) :=
    isBounded_range_truncatedHolderCusp α
  let c : EuclideanSpace ℝ (Fin (d + 1)) →ᵇ ℝ :=
    ⟨⟨truncatedHolderCusp α, hc_cont⟩, Metric.isBounded_range_iff.mp hc_bd⟩
  have hc_coe : (c : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) = truncatedHolderCusp α := rfl
  have hc_mem : c ∈ holderSubmodule ℝ α := by
    rw [mem_holderSubmodule_iff, hc_coe]
    exact memHolder_truncatedHolderCusp hα1.le
  have hc_zyg : MemZygmundClass (truncatedHolderCusp α : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
    rw [← hc_coe, ← mem_zygmundSubmodule_iff]
    exact hge hc_mem
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) := inferInstance
  exact not_memZygmundClass_truncatedHolderCusp hα0 hα1 hc_zyg

end ScaleInclusions

/-! ### 4. Uniform Affine Approximation on Euclidean Balls via `sSup` -/

section BallAffineSsup

/-- Characterization of `TauCeti.IsHomZygmund` on `EuclideanSpace ℝ (Fin d)` via uniform `O(r)`
supremum bounds for affine approximations on open balls. -/
theorem isHomZygmund_iff_exists_affineMap_ball_sSup {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHomZygmund f ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
        ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
          BddAbove ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ∧
            sSup ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ≤ M * r := by
  constructor
  · intro hf
    refine ⟨((d : ℝ) ^ 2 + (3 / 2 : ℝ) * d) * (nnZygmundSeminorm f : ℝ), by positivity,
      fun x₀ {_} hr ↦ ?_⟩
    obtain ⟨P, -, hbdd, hsSup⟩ :=
      hf.isZygmundWith_nnZygmundSeminorm.exists_affineMap_ball x₀ hr
    exact ⟨P, hbdd, hsSup⟩
  · rintro ⟨M, hM, happrox⟩
    refine isHomZygmund_of_exists_affineMap_ball ⟨M, hM, fun x₀ {_} hr ↦ ?_⟩
    obtain ⟨P, hbdd, hsSup⟩ := happrox x₀ hr
    exact ⟨P, fun x hx ↦ (le_csSup hbdd ⟨x, hx, rfl⟩).trans hsSup⟩

/-- Characterization of `TauCeti.MemZygmundClass` on `EuclideanSpace ℝ (Fin d)` combining bounded
range with uniform `O(r)` supremum bounds for affine approximations on every open ball. -/
theorem memZygmundClass_iff_isBounded_and_exists_affineMap_ball_sSup {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemZygmundClass f ↔
      Bornology.IsBounded (Set.range f) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
          ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
            BddAbove ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ∧
              sSup ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ≤ M * r := by
  rw [memZygmundClass_iff_isBounded_and_isHomZygmund, isHomZygmund_iff_exists_affineMap_ball_sSup]

/-- In every positive dimension `d + 1`, the initial coordinate linear functional `x ↦ x.ofLp 0` on
`EuclideanSpace ℝ (Fin (d + 1))` satisfies uniform `O(r)` affine ball approximation (with error
`M = 0`) and belongs to `TauCeti.IsHomZygmund`, yet does not belong to the bounded Zygmund class
`TauCeti.MemZygmundClass`, showing that global boundedness cannot be omitted when characterizing
`TauCeti.MemZygmundClass`. -/
theorem exists_affineMap_ball_sSup_and_not_memZygmundClass (d : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      (∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) {r : ℝ}, 0 < r →
        ∃ P : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ,
          BddAbove ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ∧
            sSup ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ≤ M * r) ∧
      IsHomZygmund f ∧
      ¬ MemZygmundClass f := by
  let P₀ : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      linear := (EuclideanSpace.proj (0 : Fin (d + 1))).toLinearMap
      map_vadd' := fun p v ↦ by simp [vadd_eq_add, add_comm] }
  have happrox : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) {r : ℝ}, 0 < r →
      ∃ P : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ,
        BddAbove ((fun x ↦ |P₀ x - P x|) '' Metric.ball x₀ r) ∧
          sSup ((fun x ↦ |P₀ x - P x|) '' Metric.ball x₀ r) ≤ M * r := by
    refine ⟨0, le_rfl, fun x₀ {_} hr ↦ ⟨P₀, ⟨0, ?_⟩, ?_⟩⟩
    · rintro _ ⟨_, _, rfl⟩
      simp
    · rw [zero_mul]
      refine csSup_le ⟨0, x₀, Metric.mem_ball_self hr, by simp⟩ ?_
      rintro _ ⟨_, _, rfl⟩
      simp
  refine ⟨P₀, happrox, isHomZygmund_iff_exists_affineMap_ball_sSup.mpr happrox, fun hf ↦ ?_⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded_range
  let c : ℝ := max B 0 + 1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let x : EuclideanSpace ℝ (Fin (d + 1)) := c • EuclideanSpace.single 0 1
  have hPx : P₀ x = c := by simp [P₀, x]
  have hle : ‖P₀ x‖ ≤ B := hB (P₀ x) ⟨x, rfl⟩
  rw [hPx, Real.norm_of_nonneg hc_pos.le] at hle
  have hB_le : B ≤ max B 0 := le_max_left B 0
  dsimp [c] at hle
  linarith

end BallAffineSsup

/-! ### 5. Doubling Measures, Contained-Subball Uniform Porosity, and Thinness -/

/-- Positive-constant half-radius closed-ball characterization of
`MeasureTheory.IsDoublingMetricMeasure`: a measure `μ` on a pseudometric measurable space `X` is a
globally doubling metric measure if and only if there exists `C > 0` such that every positive-radius
closed ball has positive finite measure and satisfies
`μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2))`. -/
theorem isDoublingMetricMeasure_iff_exists_pos_closedBall_half {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} :
    MeasureTheory.IsDoublingMetricMeasure μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        0 < μ (Metric.closedBall x r) ∧
          μ (Metric.closedBall x r) ≤ ENNReal.ofReal C * μ (Metric.closedBall x (r / 2)) ∧
          μ (Metric.closedBall x r) < ∞ := by
  rw [MeasureTheory.isDoublingMetricMeasure_iff_closedBall_half]
  constructor
  · rintro ⟨C, hC1, h⟩
    exact ⟨C, zero_lt_one.trans_le hC1, h⟩
  · rintro ⟨C, _, h⟩
    refine ⟨max C 1, le_max_right C 1, fun x {r} hr ↦ ?_⟩
    obtain ⟨hpos, hle, hfin⟩ := h x hr
    exact ⟨hpos, hle.trans (by gcongr; exact le_max_left C 1), hfin⟩

/-- All-ball contained-subball characterization of `Metric.IsUniformlyPorous`: a subset `E` of a
pseudometric space `X` is uniformly porous if and only if there exists `a ∈ (0, 1)` such that every
open ball `Metric.ball x r` (`r > 0`, `x : X`) contains an open subball
`Metric.ball y (a * r) ⊆ Metric.ball x r` disjoint from `E`. -/
theorem isUniformlyPorous_iff_forall_ball_subset {X : Type*} [PseudoMetricSpace X] {E : Set X} :
    Metric.IsUniformlyPorous E ↔
      ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : X) {r : ℝ}, 0 < r →
        ∃ y : X, Metric.ball y (a * r) ⊆ Metric.ball x r ∧ Disjoint (Metric.ball y (a * r)) E := by
  rw [Metric.isUniformlyPorous_iff]
  constructor
  · rintro ⟨α, ⟨hα0, hα1⟩, hpor⟩
    let a : ℝ := α / 4
    have ha0 : 0 < a := by dsimp [a]; positivity
    have ha_lt_eighth : a < 1 / 8 := by dsimp [a]; linarith
    refine ⟨a, ⟨ha0, by linarith⟩, fun x {r} hr ↦ ?_⟩
    by_cases hdisj : Disjoint (Metric.ball x (r / 2)) E
    · have har_lt_half : a * r < r / 2 := by nlinarith
      exact ⟨x, Metric.ball_subset_ball (by linarith),
        hdisj.mono_left (Metric.ball_subset_ball har_lt_half.le)⟩
    · obtain ⟨x₀, hx₀_ball, hx₀E⟩ := Set.not_disjoint_iff.mp hdisj
      obtain ⟨y, hy_ball, hy_disj⟩ := hpor x₀ hx₀E (r / 4) (by positivity)
      have har_eq : a * r = α * (r / 4) := by dsimp [a]; ring
      rw [← har_eq] at hy_disj
      refine ⟨y, fun z hz ↦ ?_, hy_disj⟩
      rw [Metric.mem_ball] at hx₀_ball hy_ball hz ⊢
      have htri : dist z x ≤ dist z y + dist y x₀ + dist x₀ x :=
        (dist_triangle z y x).trans (by linarith [dist_triangle y x₀ x])
      have har_lt : a * r < (1 / 8) * r := mul_lt_mul_of_pos_right ha_lt_eighth hr
      linarith
  · rintro ⟨a, ⟨ha0, ha1⟩, hsub_por⟩
    let α : ℝ := a / 2
    refine ⟨α, ⟨by dsimp [α]; positivity, by dsimp [α]; linarith⟩, fun x _ r hr ↦ ?_⟩
    obtain ⟨y, hsub, hdisj⟩ := hsub_por x hr
    have hy_mem : y ∈ Metric.ball x r := hsub (Metric.mem_ball_self (mul_pos ha0 hr))
    have hα_le_a : α * r ≤ a * r := by dsimp [α]; nlinarith
    exact ⟨y, hy_mem, hdisj.mono_left (Metric.ball_subset_ball hα_le_a)⟩

/-- Euclidean specialization of `isUniformlyPorous_iff_forall_ball_subset` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isUniformlyPorous_euclidean_iff_forall_ball_subset {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    Metric.IsUniformlyPorous E ↔
      ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
        ∃ y : EuclideanSpace ℝ (Fin d),
          Metric.ball y (a * r) ⊆ Metric.ball x r ∧ Disjoint (Metric.ball y (a * r)) E :=
  isUniformlyPorous_iff_forall_ball_subset

/-- Every subset `E` of an opens-measurable pseudometric space `X` satisfying the all-ball
contained-subball porosity condition is thin for doubling measures. -/
theorem isThinForDoublingMeasures_of_forall_ball_subset {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {E : Set X}
    (hE : ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : X) {r : ℝ}, 0 < r →
      ∃ y : X, Metric.ball y (a * r) ⊆ Metric.ball x r ∧ Disjoint (Metric.ball y (a * r)) E) :
    MeasureTheory.IsThinForDoublingMeasures E :=
  (isUniformlyPorous_iff_forall_ball_subset.mpr hE).isThinForDoublingMeasures

end Papers.arxiv_2306_12852
