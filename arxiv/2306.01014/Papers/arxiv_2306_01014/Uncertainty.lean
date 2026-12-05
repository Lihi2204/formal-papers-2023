module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Ghobber-Jaming Uncertainty Principle", arXiv:2306.01014, https://arxiv.org/abs/2306.01014,
   DOI: https://doi.org/10.1134/S000143462411018X. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.NazarovJaming
public import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2306_01014.Basic

/-!
# Nazarov–Jaming and Functional Ghobber–Jaming Uncertainty Principles

This module formalizes the Nazarov–Jaming quantitative uncertainty principle on $L^2(\mathbb{R}^d)$
and the Banach-space Functional Ghobber–Jaming Uncertainty Principles and support-uniqueness
corollaries of K. Mahesh Krishna's *Functional Ghobber-Jaming Uncertainty Principle*
(`arXiv:2306.01014`, version `arXiv:2306.01014v1`):

* Nazarov–Jaming quantitative uncertainty principle and support uniqueness on
  $L^2(\mathbb{R}^d)$, instantiated from `MeasureTheory.nazarov_jaming_uncertainty`;
* coordinate projection operators $P_S$, subset $\ell^p$-seminorm identities, the lower bound
  $(1 - \|P_N V P_M\|)\|y\| \le \|y\|_{N^c, g}$ for vectors supported on $M$, and the Hölder
  operator-norm estimate $\|P_N V P_M\| \le o(M)^{1/q} o(N)^{1/p} \max_{j \in M, k \in N}
  |g_k(\tau_j)|$;
* the Functional Ghobber–Jaming Uncertainty Principle in global-maximum, swapped-basis,
  subset-localized, and swapped subset-localized forms, together with support-uniqueness
  corollaries.

## Main declarations

* `Papers.arxiv_2306_01014.nazarov_jaming_uncertainty_principle`,
  `Papers.arxiv_2306_01014.nazarov_jaming_eq_zero_of_ae_support`: Nazarov–Jaming uncertainty
  principle and support uniqueness on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`).
* `Papers.arxiv_2306_01014.subsetProj`, `Papers.arxiv_2306_01014.crossPairingMax`,
  `Papers.arxiv_2306_01014.one_sub_opNorm_mul_norm_le_of_support`,
  `Papers.arxiv_2306_01014.opNorm_subsetProj_interBasisIsometry_subsetProj_le`: coordinate
  projection $P_S$, maximum cross-pairing, support lower bound, and operator-norm estimate for
  $P_N V P_M$.
* `Papers.arxiv_2306_01014.functional_ghobber_jaming`,
  `Papers.arxiv_2306_01014.functional_ghobber_jaming_div`,
  `Papers.arxiv_2306_01014.eq_zero_of_support`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_div`: global-maximum Functional Ghobber–Jaming
  uncertainty principle and support uniqueness.
* `Papers.arxiv_2306_01014.functional_ghobber_jaming_swap`,
  `Papers.arxiv_2306_01014.functional_ghobber_jaming_swap_div`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_swap`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_swap_div`: swapped-basis Functional Ghobber–Jaming
  uncertainty principle and support uniqueness.
* `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset`,
  `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset_div`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_subset`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_subset_div`: subset-localized Functional
  Ghobber–Jaming uncertainty principle and support uniqueness.
* `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset_swap`,
  `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset_swap_div`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_subset_swap`,
  `Papers.arxiv_2306_01014.eq_zero_of_support_subset_swap_div`: swapped subset-localized
  Functional Ghobber–Jaming uncertainty principle and support uniqueness.

## Source correspondence

* `GHOBBER-JAMING.tex` (`arXiv:2306.01014v1`):
  * Theorem 1.1 (`\label{JN}`, lines 108--114):
    `Papers.arxiv_2306_01014.nazarov_jaming_uncertainty_principle`,
    `Papers.arxiv_2306_01014.nazarov_jaming_eq_zero_of_ae_support`.
  * Theorem 2.5 (`\label{FGJ}`, lines 187--251):
    `Papers.arxiv_2306_01014.subsetProj`,
    `Papers.arxiv_2306_01014.one_sub_opNorm_mul_norm_le_of_support`,
    `Papers.arxiv_2306_01014.opNorm_subsetProj_interBasisIsometry_subsetProj_le`,
    `Papers.arxiv_2306_01014.functional_ghobber_jaming`,
    `Papers.arxiv_2306_01014.functional_ghobber_jaming_div`,
    `Papers.arxiv_2306_01014.eq_zero_of_support`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_div`.
  * Theorem 2.7 (`\label{FGJ2}`, lines 263--274):
    `Papers.arxiv_2306_01014.functional_ghobber_jaming_swap`,
    `Papers.arxiv_2306_01014.functional_ghobber_jaming_swap_div`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_swap`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_swap_div`.
  * Theorem 2.8 (lines 280--289):
    `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset`,
    `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset_div`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_subset`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_subset_div`.
  * Theorem 2.9 (lines 291--300):
    `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset_swap`,
    `Papers.arxiv_2306_01014.functional_ghobber_jaming_subset_swap_div`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_subset_swap`,
    `Papers.arxiv_2306_01014.eq_zero_of_support_subset_swap_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01014

open MeasureTheory PaperLib
open scoped BigOperators ENNReal FourierTransform InnerProductSpace NNReal

section NazarovJamingEuclidean

/-- **Nazarov–Jaming Uncertainty Principle** on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`): there exists
a universal constant `C_d ≥ 1` (depending only on `d`) such that for any measurable subsets
`E, F : Set (EuclideanSpace ℝ (Fin d))` of finite Lebesgue measure and every
`f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume`,
`∫ x, ‖f x‖ ^ 2 ≤ C_d * exp (C_d * min (m(E)m(F), m(E)^(1/d) w(F), m(F)^(1/d) w(E))) *`
`(∫ x in Eᶜ, ‖f x‖ ^ 2 +`
`∫ ξ in Fᶜ, ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) ξ‖ ^ 2)`. -/
theorem nazarov_jaming_uncertainty_principle (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {E F : Set (EuclideanSpace ℝ (Fin d))},
        MeasurableSet E → MeasurableSet F → volume E ≠ ⊤ → volume F ≠ ⊤ →
        ∀ f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume,
          ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 ≤
            C * Real.exp (C *
              (min (volume E * volume F)
                (min (volume E ^ (1 / (d : ℝ)) * setMeanWidth F)
                  (volume F ^ (1 / (d : ℝ)) * setMeanWidth E))).toReal) *
              ((∫ x in Eᶜ, ‖f x‖ ^ 2) +
                ∫ ξ in Fᶜ,
                  ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) ξ‖ ^ 2) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨C, hC, hbound⟩ :=
    MeasureTheory.nazarov_jaming_uncertainty (E := EuclideanSpace ℝ (Fin d))
  refine ⟨C, hC, fun hE hF hE_fin hF_fin f ↦ ?_⟩
  simpa only [finrank_euclideanSpace_fin] using hbound hE hF hE_fin hF_fin f

/-- If `E, F` are measurable subsets of `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) of finite Lebesgue
measure, `f` vanishes almost everywhere outside `E`, and its unitary Plancherel–Fourier transform
vanishes almost everywhere outside `F`, then `f = 0`. -/
theorem nazarov_jaming_eq_zero_of_ae_support {d : ℕ} [NeZero d]
    {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE_fin : volume E ≠ ⊤) (hF_fin : volume F ≠ ⊤)
    {f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume}
    (hfE : ∀ᵐ x ∂volume, x ∉ E → f x = 0)
    (hfF : ∀ᵐ ξ ∂volume, ξ ∉ F →
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) ξ = 0) :
    f = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  exact MeasureTheory.nazarov_jaming_support_uniqueness hE hF hE_fin hF_fin hfE hfF

end NazarovJamingEuclidean

section Operators

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Coordinate projection `P_S x = ∑ j ∈ S, f j x • τ j` onto `S : Finset (Fin n)`. -/
def subsetProj {n : ℕ} (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) (S : Finset (Fin n)) :
    X →L[𝕜] X :=
  ∑ j ∈ S, (f j).smulRight (τ j)

/-- Definitional unfolding of `subsetProj`. -/
lemma subsetProj_def {n : ℕ} (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (S : Finset (Fin n)) :
    subsetProj f τ S = ∑ j ∈ S, (f j).smulRight (τ j) := by
  rw [subsetProj]

/-- Evaluation of `subsetProj f τ S` at `x : X`. -/
@[simp, grind =]
lemma subsetProj_apply {n : ℕ} (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (S : Finset (Fin n)) (x : X) :
    subsetProj f τ S x = ∑ j ∈ S, f j x • τ j := by
  simp [subsetProj_def]

/-- Maximum cross-pairing `max_{j ∈ M, k ∈ N} ‖g k (τ j)‖` (returning `0` if `M` or `N` is
empty). -/
def crossPairingMax {n : ℕ} (g : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (M N : Finset (Fin n)) : ℝ :=
  (((M ×ˢ N).sup fun jk : Fin n × Fin n ↦ ‖g jk.2 (τ jk.1)‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `crossPairingMax`. -/
lemma crossPairingMax_def {n : ℕ} (g : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (M N : Finset (Fin n)) :
    crossPairingMax g τ M N =
      (((M ×ˢ N).sup fun jk : Fin n × Fin n ↦ ‖g jk.2 (τ jk.1)‖₊ : ℝ≥0) : ℝ) := by
  rw [crossPairingMax]

/-- `crossPairingMax` is always nonnegative. -/
lemma crossPairingMax_nonneg {n : ℕ} (g : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (M N : Finset (Fin n)) :
    0 ≤ crossPairingMax g τ M N := by
  rw [crossPairingMax_def]
  exact NNReal.coe_nonneg _

/-- Every pairing `‖g k (τ j)‖` with `j ∈ M` and `k ∈ N` is bounded by `crossPairingMax g τ M N`. -/
lemma norm_apply_le_crossPairingMax {n : ℕ} (g : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    {M N : Finset (Fin n)} {j k : Fin n} (hj : j ∈ M) (hk : k ∈ N) :
    ‖g k (τ j)‖ ≤ crossPairingMax g τ M N := by
  rw [crossPairingMax_def]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun jk : Fin n × Fin n ↦ ‖g jk.2 (τ jk.1)‖₊) (b := (j, k))
      (Finset.mem_product.mpr ⟨hj, hk⟩))

/-- Upper-bound characterization of `crossPairingMax g τ M N` for `0 ≤ c`. -/
lemma crossPairingMax_le_iff {n : ℕ} (g : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (M N : Finset (Fin n)) {c : ℝ} (hc : 0 ≤ c) :
    crossPairingMax g τ M N ≤ c ↔ ∀ j ∈ M, ∀ k ∈ N, ‖g k (τ j)‖ ≤ c := by
  rw [crossPairingMax_def]
  lift c to ℝ≥0 using hc
  simp only [NNReal.coe_le_coe, Finset.sup_le_iff, Finset.mem_product, Prod.forall]
  exact ⟨fun h j hj k hk ↦ h j k ⟨hj, hk⟩, fun h j k ⟨hj, hk⟩ ↦ h j hj k hk⟩

/-- On a nonempty index set `Fin n` (`[NeZero n]`), the global cross-pairing maximum between two
$p$-orthonormal bases is strictly positive. -/
lemma crossPairingMax_pos_of_neZero {n : ℕ} [NeZero n] {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω) :
    0 < crossPairingMax g τ Finset.univ Finset.univ := by
  by_contra hle
  push Not at hle
  have hzero : ∀ j k : Fin n, g k (τ j) = 0 := by
    intro j k
    have hle_jk : ‖g k (τ j)‖ ≤ 0 :=
      le_trans (norm_apply_le_crossPairingMax g τ (Finset.mem_univ j) (Finset.mem_univ k)) hle
    exact norm_le_zero_iff.mp hle_jk
  let j₀ : Fin n := 0
  have hsum : τ j₀ = 0 := by
    rw [← hgω.sum_repr (τ j₀)]
    simp [hzero j₀]
  have hnorm := hfτ.norm_vec j₀
  rw [hsum, norm_zero] at hnorm
  exact zero_ne_one hnorm

end Operators

section ProjectionEstimates

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma subsetProj_add_compl {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X}
    {τ : Fin n → X} (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (S : Finset (Fin n)) (x : X) :
    subsetProj f τ S x + subsetProj f τ Sᶜ x = x := by
  rw [subsetProj_apply, subsetProj_apply, Finset.sum_add_sum_compl, hfτ.sum_repr]

private lemma norm_subsetProj {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) (S : Finset (Fin n)) (x : X) :
    ‖subsetProj f τ S x‖ = (∑ j ∈ S, ‖f j x‖ ^ p) ^ (1 / p) := by
  have hvec1 : subsetProj f τ S x = ∑ j : Fin n, if j ∈ S then f j x • τ j else 0 := by
    rw [subsetProj_apply, ← Finset.sum_filter, Finset.filter_univ_mem]
  have hvec2 : (∑ j : Fin n, if j ∈ S then f j x • τ j else 0) =
      ∑ j : Fin n, (if j ∈ S then f j x else 0) • τ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hvec1, hvec2, hfτ.norm_sum_smul]
  congr 1
  have hterm : (fun j : Fin n ↦ ‖if j ∈ S then f j x else 0‖ ^ p) =
      fun j : Fin n ↦ if j ∈ S then ‖f j x‖ ^ p else 0 := by
    ext j
    split_ifs
    · rfl
    · simp [Real.zero_rpow hfτ.pos.ne']
  rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem]

private lemma norm_subsetProj_interBasisIsometry {n : ℕ} {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (S : Finset (Fin n)) (x : X) :
    ‖subsetProj f τ S (interBasisIsometry hgω hfτ x)‖ = (∑ j ∈ S, ‖g j x‖ ^ p) ^ (1 / p) := by
  rw [norm_subsetProj hfτ S (interBasisIsometry hgω hfτ x)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [interBasisIsometry_apply, hfτ.apply_sum_smul]

private lemma norm_subsetProj_le {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) (S : Finset (Fin n)) (x : X) :
    ‖subsetProj f τ S x‖ ≤ ‖x‖ := by
  rw [norm_subsetProj hfτ S x, hfτ.norm_eq_sum_rpow x]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ by positivity) ?_
    (one_div_nonneg.mpr hfτ.pos.le)
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ Real.rpow_nonneg (norm_nonneg (f j x)) p

private lemma apply_subsetProj {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) (S : Finset (Fin n)) (x : X) (j : Fin n) :
    f j (subsetProj f τ S x) = if j ∈ S then f j x else 0 := by
  rw [subsetProj_apply, map_sum]
  have hterm : (fun k : Fin n ↦ f j (f k x • τ k)) =
      fun k : Fin n ↦ if k = j then f j x else 0 := by
    ext k
    rw [map_smul, smul_eq_mul, hfτ.apply_basis]
    by_cases hjk : k = j
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl (fun k _ ↦ congrFun hterm k), Finset.sum_ite_eq']

private lemma subsetProj_eq_self_of_support {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X}
    {τ : Fin n → X} (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    {M : Finset (Fin n)} {y : X} (hy : ∀ j ∉ M, f j y = 0) :
    subsetProj f τ M y = y := by
  have hcompl : subsetProj f τ Mᶜ y = 0 := by
    rw [subsetProj_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hy j (Finset.mem_compl.mp hj), zero_smul]
  have hadd := subsetProj_add_compl hfτ M y
  rwa [hcompl, add_zero] at hadd

private lemma crossPairingMax_le_univ {n : ℕ} (g : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (M N : Finset (Fin n)) :
    crossPairingMax g τ M N ≤ crossPairingMax g τ Finset.univ Finset.univ := by
  rw [crossPairingMax_def, crossPairingMax_def]
  exact NNReal.coe_le_coe.mpr
    (Finset.sup_mono (Finset.product_subset_product (Finset.subset_univ M) (Finset.subset_univ N)))

/-- For any vector `y : X` supported on `M` in the expansion with respect to `(f, τ)`, its
complement seminorm `(∑ k ∈ Nᶜ, ‖g k y‖ ^ p) ^ (1 / p)` is bounded below by
`(1 - ‖P_N V P_M‖) * ‖y‖`, where `V = interBasisIsometry hgω hfτ`. -/
theorem one_sub_opNorm_mul_norm_le_of_support {n : ℕ} {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (M N : Finset (Fin n)) {y : X} (hy : ∀ j ∉ M, f j y = 0) :
    (1 - ‖(subsetProj f τ N).comp
      ((interBasisIsometry hgω hfτ).toLinearIsometry.toContinuousLinearMap.comp
        (subsetProj f τ M))‖) * ‖y‖ ≤
      (∑ k ∈ Nᶜ, ‖g k y‖ ^ p) ^ (1 / p) := by
  set V := interBasisIsometry hgω hfτ
  set T : X →L[𝕜] X :=
    (subsetProj f τ N).comp (V.toLinearIsometry.toContinuousLinearMap.comp (subsetProj f τ M))
  rw [← norm_subsetProj_interBasisIsometry hfτ hgω Nᶜ y]
  have hPN : subsetProj f τ N (V y) = T y := by
    simp [T, subsetProj_eq_self_of_support hfτ hy]
  have hPN_le : ‖subsetProj f τ N (V y)‖ ≤ ‖T‖ * ‖y‖ := by
    rw [hPN]
    exact T.le_opNorm y
  have htri : ‖y‖ ≤ ‖subsetProj f τ N (V y)‖ + ‖subsetProj f τ Nᶜ (V y)‖ := by
    calc
      ‖y‖ = ‖V y‖ := (V.norm_map y).symm
      _ = ‖subsetProj f τ N (V y) + subsetProj f τ Nᶜ (V y)‖ :=
          congrArg norm (subsetProj_add_compl hfτ N (V y)).symm
      _ ≤ ‖subsetProj f τ N (V y)‖ + ‖subsetProj f τ Nᶜ (V y)‖ := norm_add_le _ _
  linarith

private lemma norm_subsetProj_interBasisIsometry_subsetProj_le {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) (M N : Finset (Fin n)) (x : X) :
    ‖subsetProj f τ N (interBasisIsometry hgω hfτ (subsetProj f τ M x))‖ ≤
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax g τ M N * ‖x‖ := by
  set V := interBasisIsometry hgω hfτ
  set μ := crossPairingMax g τ M N
  set C : ℝ := (M.card : ℝ) ^ (1 / q) * μ
  have hp_pos : 0 < p := hfτ.pos
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (crossPairingMax_nonneg g τ M N)
  have hcoord : ∀ k ∈ N, ‖f k (V (subsetProj f τ M x))‖ ≤ C * ‖x‖ := by
    intro k hk
    have hfk : f k (V (subsetProj f τ M x)) = ∑ j ∈ M, f j x * g k (τ j) := by
      rw [interBasisIsometry_apply, hfτ.apply_sum_smul]
      rw [subsetProj_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hfk]
    have htri : ‖∑ j ∈ M, f j x * g k (τ j)‖ ≤ (∑ j ∈ M, ‖f j x‖) * μ := by
      calc
        ‖∑ j ∈ M, f j x * g k (τ j)‖
          ≤ ∑ j ∈ M, ‖f j x * g k (τ j)‖ := norm_sum_le M _
        _ = ∑ j ∈ M, ‖f j x‖ * ‖g k (τ j)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
        _ ≤ ∑ j ∈ M, ‖f j x‖ * μ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact mul_le_mul_of_nonneg_left (norm_apply_le_crossPairingMax g τ hj hk)
              (norm_nonneg _)
        _ = (∑ j ∈ M, ‖f j x‖) * μ := (Finset.sum_mul M _ μ).symm
    have hholder : ∑ j ∈ M, ‖f j x‖ ≤ ‖x‖ * (M.card : ℝ) ^ (1 / q) := by
      have h1 : ∑ j ∈ M, ‖f j x‖ = ∑ j ∈ M, ‖f j x‖ * (1 : ℝ) := by simp
      rw [h1]
      have hhl := Real.inner_le_Lp_mul_Lq_of_nonneg M hpq
        (fun j _ ↦ norm_nonneg (f j x)) (fun _ _ ↦ zero_le_one)
      have hcard : (∑ _j ∈ M, (1 : ℝ) ^ q) ^ (1 / q) = (M.card : ℝ) ^ (1 / q) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hcard, ← norm_subsetProj hfτ M x] at hhl
      exact le_trans hhl (mul_le_mul_of_nonneg_right (norm_subsetProj_le hfτ M x) (by positivity))
    calc
      ‖∑ j ∈ M, f j x * g k (τ j)‖
        ≤ (∑ j ∈ M, ‖f j x‖) * μ := htri
      _ ≤ (‖x‖ * (M.card : ℝ) ^ (1 / q)) * μ :=
          mul_le_mul_of_nonneg_right hholder (crossPairingMax_nonneg g τ M N)
      _ = C * ‖x‖ := by dsimp [C]; ring
  have hCx_nonneg : 0 ≤ C * ‖x‖ := mul_nonneg hC_nonneg (norm_nonneg x)
  have hsum_pow : ∑ k ∈ N, ‖f k (V (subsetProj f τ M x))‖ ^ p ≤
      (N.card : ℝ) * (C * ‖x‖) ^ p := by
    calc
      ∑ k ∈ N, ‖f k (V (subsetProj f τ M x))‖ ^ p
        ≤ ∑ _k ∈ N, (C * ‖x‖) ^ p := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact Real.rpow_le_rpow (norm_nonneg _) (hcoord k hk) hp_pos.le
      _ = (N.card : ℝ) * (C * ‖x‖) ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [norm_subsetProj hfτ N (V (subsetProj f τ M x))]
  calc
    (∑ k ∈ N, ‖f k (V (subsetProj f τ M x))‖ ^ p) ^ (1 / p)
      ≤ ((N.card : ℝ) * (C * ‖x‖) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ by positivity) hsum_pow
            (one_div_nonneg.mpr hp_pos.le)
    _ = (N.card : ℝ) ^ (1 / p) * ((C * ‖x‖) ^ p) ^ (1 / p) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hCx_nonneg _)
    _ = (N.card : ℝ) ^ (1 / p) * (C * ‖x‖) := by
          rw [← Real.rpow_mul hCx_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * μ * ‖x‖ := by
          dsimp [C]; ring

/-- Operator-norm bound `‖P_N V P_M‖ ≤ o(M)^(1/q) * o(N)^(1/p) * max_{j ∈ M, k ∈ N} ‖g k (τ j)‖`
for two $p$-orthonormal bases `(f, τ)` and `(g, ω)` and Hölder conjugate exponents `(p, q)`. -/
theorem opNorm_subsetProj_interBasisIsometry_subsetProj_le {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) (M N : Finset (Fin n)) :
    ‖(subsetProj f τ N).comp
      ((interBasisIsometry hgω hfτ).toLinearIsometry.toContinuousLinearMap.comp
        (subsetProj f τ M))‖ ≤
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax g τ M N := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun x ↦ ?_
  · exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (crossPairingMax_nonneg g τ M N)
  · exact norm_subsetProj_interBasisIsometry_subsetProj_le hfτ hgω hpq M N x

end ProjectionEstimates

section BanachUncertainty

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Subset-localized Functional Ghobber–Jaming Uncertainty Principle (product form)**: for two
$p$-orthonormal bases `(f, τ)` and `(g, ω)` of `X`, Hölder conjugates `p, q`, and subsets
`M, N : Finset (Fin n)` with `o(M)^(1/q) * o(N)^(1/p) * crossPairingMax g τ M N < 1`, every
`x : X` satisfies the tail-norm inequality with localized pairing maximum
`crossPairingMax g τ M N`. -/
theorem functional_ghobber_jaming_subset {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax g τ M N < 1)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax g τ M N)) *
      ((∑ j ∈ Mᶜ, ‖f j x‖ ^ p) ^ (1 / p) + (∑ k ∈ Nᶜ, ‖g k x‖ ^ p) ^ (1 / p)) := by
  set V := interBasisIsometry hgω hfτ
  set T : X →L[𝕜] X :=
    (subsetProj f τ N).comp (V.toLinearIsometry.toContinuousLinearMap.comp (subsetProj f τ M))
  set α : ℝ := (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax g τ M N
  have hT_le : ‖T‖ ≤ α := opNorm_subsetProj_interBasisIsometry_subsetProj_le hfτ hgω hpq M N
  have h1α : 0 < 1 - α := sub_pos.mpr hMN
  have hsupp_PM : ∀ j ∉ M, f j (subsetProj f τ M x) = 0 := fun j hj ↦ by
    rw [apply_subsetProj hfτ M x j]
    simp [hj]
  have hinp := one_sub_opNorm_mul_norm_le_of_support hfτ hgω M N hsupp_PM
  rw [← norm_subsetProj_interBasisIsometry hfτ hgω Nᶜ (subsetProj f τ M x)] at hinp
  have hPM_sub : subsetProj f τ M x = x - subsetProj f τ Mᶜ x :=
    eq_sub_of_add_eq (subsetProj_add_compl hfτ M x)
  have hPNc : ‖subsetProj f τ Nᶜ (V (subsetProj f τ M x))‖ ≤
      ‖subsetProj f τ Nᶜ (V x)‖ + ‖subsetProj f τ Mᶜ x‖ := by
    rw [hPM_sub, map_sub, map_sub]
    calc
      ‖subsetProj f τ Nᶜ (V x) - subsetProj f τ Nᶜ (V (subsetProj f τ Mᶜ x))‖
        ≤ ‖subsetProj f τ Nᶜ (V x)‖ + ‖subsetProj f τ Nᶜ (V (subsetProj f τ Mᶜ x))‖ :=
            norm_sub_le _ _
      _ ≤ ‖subsetProj f τ Nᶜ (V x)‖ + ‖V (subsetProj f τ Mᶜ x)‖ := by
            gcongr
            exact norm_subsetProj_le hfτ Nᶜ _
      _ = ‖subsetProj f τ Nᶜ (V x)‖ + ‖subsetProj f τ Mᶜ x‖ := by rw [V.norm_map]
  have hmul : (1 - α) * ‖subsetProj f τ M x‖ ≤
      ‖subsetProj f τ Nᶜ (V x)‖ + ‖subsetProj f τ Mᶜ x‖ := by
    have hle_α : (1 - α) * ‖subsetProj f τ M x‖ ≤ (1 - ‖T‖) * ‖subsetProj f τ M x‖ :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hT_le 1) (norm_nonneg _)
    exact le_trans hle_α (le_trans hinp hPNc)
  have hPM_norm : ‖subsetProj f τ M x‖ ≤
      (1 - α)⁻¹ * (‖subsetProj f τ Nᶜ (V x)‖ + ‖subsetProj f τ Mᶜ x‖) := by
    calc
      ‖subsetProj f τ M x‖
        = (1 - α)⁻¹ * ((1 - α) * ‖subsetProj f τ M x‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ h1α.ne', one_mul]
      _ ≤ (1 - α)⁻¹ * (‖subsetProj f τ Nᶜ (V x)‖ + ‖subsetProj f τ Mᶜ x‖) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1α.le)
  have hx_le : ‖x‖ ≤
      (1 + 1 / (1 - α)) * (‖subsetProj f τ Mᶜ x‖ + ‖subsetProj f τ Nᶜ (V x)‖) := by
    have hx_split : ‖x‖ = ‖subsetProj f τ M x + subsetProj f τ Mᶜ x‖ :=
      congrArg norm (subsetProj_add_compl hfτ M x).symm
    have hB : 0 ≤ ‖subsetProj f τ Nᶜ (V x)‖ := norm_nonneg _
    rw [one_div]
    calc
      ‖x‖ = ‖subsetProj f τ M x + subsetProj f τ Mᶜ x‖ := hx_split
      _ ≤ ‖subsetProj f τ M x‖ + ‖subsetProj f τ Mᶜ x‖ := norm_add_le _ _
      _ ≤ (1 - α)⁻¹ * (‖subsetProj f τ Nᶜ (V x)‖ + ‖subsetProj f τ Mᶜ x‖) +
            ‖subsetProj f τ Mᶜ x‖ := add_le_add_left hPM_norm _
      _ ≤ (1 + (1 - α)⁻¹) * (‖subsetProj f τ Mᶜ x‖ + ‖subsetProj f τ Nᶜ (V x)‖) := by
            linarith
  rwa [norm_subsetProj hfτ Mᶜ x, norm_subsetProj_interBasisIsometry hfτ hgω Nᶜ x] at hx_le

/-- **Subset-localized Functional Ghobber–Jaming Uncertainty Principle (division form)**: assumes
`0 < crossPairingMax g τ M N` so that `1 / crossPairingMax g τ M N` is non-degenerate when
`o(M)^(1/q) * o(N)^(1/p) < 1 / crossPairingMax g τ M N`. -/
theorem functional_ghobber_jaming_subset_div {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hmax : 0 < crossPairingMax g τ M N)
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) < 1 / crossPairingMax g τ M N)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax g τ M N)) *
      ((∑ j ∈ Mᶜ, ‖f j x‖ ^ p) ^ (1 / p) + (∑ k ∈ Nᶜ, ‖g k x‖ ^ p) ^ (1 / p)) :=
  functional_ghobber_jaming_subset hfτ hgω hpq ((lt_div_iff₀ hmax).mp hMN) x

/-- Subset-localized support-uniqueness corollary (product form): if `x` is supported on `M` in
`(f, τ)` and on `N` in `(g, ω)` under `o(M)^(1/q) * o(N)^(1/p) * crossPairingMax g τ M N < 1`,
then `x = 0`. -/
theorem eq_zero_of_support_subset {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax g τ M N < 1)
    {x : X} (hxM : ∀ j ∉ M, f j x = 0) (hxN : ∀ k ∉ N, g k x = 0) :
    x = 0 := by
  have hineq := functional_ghobber_jaming_subset hfτ hgω hpq hMN x
  have hsum1 : ∑ j ∈ Mᶜ, ‖f j x‖ ^ p = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hxM j (Finset.mem_compl.mp hj), norm_zero, Real.zero_rpow hfτ.pos.ne']
  have hsum2 : ∑ k ∈ Nᶜ, ‖g k x‖ ^ p = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hxN k (Finset.mem_compl.mp hk), norm_zero, Real.zero_rpow hfτ.pos.ne']
  rw [hsum1, hsum2, Real.zero_rpow (one_div_ne_zero hfτ.pos.ne'), add_zero, mul_zero] at hineq
  exact norm_le_zero_iff.mp hineq

/-- Subset-localized support-uniqueness corollary (guarded division form). -/
theorem eq_zero_of_support_subset_div {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hmax : 0 < crossPairingMax g τ M N)
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) < 1 / crossPairingMax g τ M N)
    {x : X} (hxM : ∀ j ∉ M, f j x = 0) (hxN : ∀ k ∉ N, g k x = 0) :
    x = 0 :=
  eq_zero_of_support_subset hfτ hgω hpq ((lt_div_iff₀ hmax).mp hMN) hxM hxN

/-- **Functional Ghobber–Jaming Uncertainty Principle (product form)**: for two $p$-orthonormal
bases `(f, τ)` and `(g, ω)` of `X`, Hölder conjugates `p, q`, and subsets `M, N : Finset (Fin n)`
satisfying `o(M)^(1/q) * o(N)^(1/p) * max_{j,k} ‖g k (τ j)‖ < 1`, every `x : X` satisfies
`‖x‖ ≤ (1 + 1 / (1 - α)) *`
`((∑ j ∈ Mᶜ, ‖f j x‖ ^ p) ^ (1 / p) + (∑ k ∈ Nᶜ, ‖g k x‖ ^ p) ^ (1 / p))`. -/
theorem functional_ghobber_jaming {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
      crossPairingMax g τ Finset.univ Finset.univ < 1)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax g τ Finset.univ Finset.univ)) *
      ((∑ j ∈ Mᶜ, ‖f j x‖ ^ p) ^ (1 / p) + (∑ k ∈ Nᶜ, ‖g k x‖ ^ p) ^ (1 / p)) := by
  set α_sub : ℝ := (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax g τ M N
  set α_all : ℝ := (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
    crossPairingMax g τ Finset.univ Finset.univ
  have hle_α : α_sub ≤ α_all :=
    mul_le_mul_of_nonneg_left (crossPairingMax_le_univ g τ M N) (by positivity)
  have hsub_lt : α_sub < 1 := lt_of_le_of_lt hle_α hMN
  have hineq := functional_ghobber_jaming_subset hfτ hgω hpq hsub_lt x
  have h1all : 0 < 1 - α_all := sub_pos.mpr hMN
  have hcoeff : 1 + 1 / (1 - α_sub) ≤ 1 + 1 / (1 - α_all) := by
    gcongr
  exact le_trans hineq (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- **Functional Ghobber–Jaming Uncertainty Principle (division form)** on `Fin n` with
`[NeZero n]` under `o(M)^(1/q) * o(N)^(1/p) < 1 / max_{j,k} ‖g k (τ j)‖`. -/
theorem functional_ghobber_jaming_div {n : ℕ} [NeZero n] {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
      1 / crossPairingMax g τ Finset.univ Finset.univ)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax g τ Finset.univ Finset.univ)) *
      ((∑ j ∈ Mᶜ, ‖f j x‖ ^ p) ^ (1 / p) + (∑ k ∈ Nᶜ, ‖g k x‖ ^ p) ^ (1 / p)) :=
  functional_ghobber_jaming hfτ hgω hpq
    ((lt_div_iff₀ (crossPairingMax_pos_of_neZero hfτ hgω)).mp hMN) x

/-- Support-uniqueness corollary (product form): if `x` is supported on `M` in the expansion using
`τ` and on `N` in the expansion using `ω`, then `x = 0`. -/
theorem eq_zero_of_support {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
      crossPairingMax g τ Finset.univ Finset.univ < 1)
    {x : X} (hxM : ∀ j ∉ M, f j x = 0) (hxN : ∀ k ∉ N, g k x = 0) :
    x = 0 := by
  have hle_α :
      (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax g τ M N ≤
        (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
          crossPairingMax g τ Finset.univ Finset.univ :=
    mul_le_mul_of_nonneg_left (crossPairingMax_le_univ g τ M N) (by positivity)
  exact eq_zero_of_support_subset hfτ hgω hpq (lt_of_le_of_lt hle_α hMN) hxM hxN

/-- Support-uniqueness corollary (division form) on `Fin n` with `[NeZero n]`. -/
theorem eq_zero_of_support_div {n : ℕ} [NeZero n] {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
      1 / crossPairingMax g τ Finset.univ Finset.univ)
    {x : X} (hxM : ∀ j ∉ M, f j x = 0) (hxN : ∀ k ∉ N, g k x = 0) :
    x = 0 :=
  eq_zero_of_support hfτ hgω hpq
    ((lt_div_iff₀ (crossPairingMax_pos_of_neZero hfτ hgω)).mp hMN) hxM hxN

/-- **Swapped-basis Functional Ghobber–Jaming Uncertainty Principle (product form)**:
interchanging `(f, τ)` and `(g, ω)` yields the tail-norm bound in terms of
`max_{j,k} ‖f j (ω k)‖`. -/
theorem functional_ghobber_jaming_swap {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
      crossPairingMax f ω Finset.univ Finset.univ < 1)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax f ω Finset.univ Finset.univ)) *
      ((∑ k ∈ Mᶜ, ‖g k x‖ ^ p) ^ (1 / p) + (∑ j ∈ Nᶜ, ‖f j x‖ ^ p) ^ (1 / p)) :=
  functional_ghobber_jaming hgω hfτ hpq hMN x

/-- **Swapped-basis Functional Ghobber–Jaming Uncertainty Principle (division form)** on `Fin n`
with `[NeZero n]`. -/
theorem functional_ghobber_jaming_swap_div {n : ℕ} [NeZero n] {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
      1 / crossPairingMax f ω Finset.univ Finset.univ)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax f ω Finset.univ Finset.univ)) *
      ((∑ k ∈ Mᶜ, ‖g k x‖ ^ p) ^ (1 / p) + (∑ j ∈ Nᶜ, ‖f j x‖ ^ p) ^ (1 / p)) :=
  functional_ghobber_jaming_div hgω hfτ hpq hMN x

/-- Swapped-basis support-uniqueness corollary (product form): if `x` is supported on `M` in the
expansion using `ω` and on `N` in the expansion using `τ`, then `x = 0`. -/
theorem eq_zero_of_support_swap {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
      crossPairingMax f ω Finset.univ Finset.univ < 1)
    {x : X} (hxM : ∀ k ∉ M, g k x = 0) (hxN : ∀ j ∉ N, f j x = 0) :
    x = 0 :=
  eq_zero_of_support hgω hfτ hpq hMN hxM hxN

/-- Swapped-basis support-uniqueness corollary (division form) on `Fin n` with `[NeZero n]`. -/
theorem eq_zero_of_support_swap_div {n : ℕ} [NeZero n] {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) <
      1 / crossPairingMax f ω Finset.univ Finset.univ)
    {x : X} (hxM : ∀ k ∉ M, g k x = 0) (hxN : ∀ j ∉ N, f j x = 0) :
    x = 0 :=
  eq_zero_of_support_swap hfτ hgω hpq
    ((lt_div_iff₀ (crossPairingMax_pos_of_neZero hgω hfτ)).mp hMN) hxM hxN

/-- **Swapped subset-localized Functional Ghobber–Jaming Uncertainty Principle (product form)**:
replaces the global maximum in the swapped-basis inequality by
`crossPairingMax f ω M N = max_{k ∈ M, j ∈ N} ‖f j (ω k)‖`. -/
theorem functional_ghobber_jaming_subset_swap {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax f ω M N < 1)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax f ω M N)) *
      ((∑ k ∈ Mᶜ, ‖g k x‖ ^ p) ^ (1 / p) + (∑ j ∈ Nᶜ, ‖f j x‖ ^ p) ^ (1 / p)) :=
  functional_ghobber_jaming_subset hgω hfτ hpq hMN x

/-- **Swapped subset-localized Functional Ghobber–Jaming Uncertainty Principle (division form)**:
assumes `0 < crossPairingMax f ω M N` so that `1 / crossPairingMax f ω M N` is non-degenerate. -/
theorem functional_ghobber_jaming_subset_swap_div {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hmax : 0 < crossPairingMax f ω M N)
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) < 1 / crossPairingMax f ω M N)
    (x : X) :
    ‖x‖ ≤
      (1 + 1 / (1 - (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) *
        crossPairingMax f ω M N)) *
      ((∑ k ∈ Mᶜ, ‖g k x‖ ^ p) ^ (1 / p) + (∑ j ∈ Nᶜ, ‖f j x‖ ^ p) ^ (1 / p)) :=
  functional_ghobber_jaming_subset_div hgω hfτ hpq hmax hMN x

/-- Swapped subset-localized support-uniqueness corollary (product form). -/
theorem eq_zero_of_support_subset_swap {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) * crossPairingMax f ω M N < 1)
    {x : X} (hxM : ∀ k ∉ M, g k x = 0) (hxN : ∀ j ∉ N, f j x = 0) :
    x = 0 :=
  eq_zero_of_support_subset hgω hfτ hpq hMN hxM hxN

/-- Swapped subset-localized support-uniqueness corollary (guarded division form). -/
theorem eq_zero_of_support_subset_swap_div {n : ℕ} {p q : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    (hpq : p.HolderConjugate q) {M N : Finset (Fin n)}
    (hmax : 0 < crossPairingMax f ω M N)
    (hMN : (M.card : ℝ) ^ (1 / q) * (N.card : ℝ) ^ (1 / p) < 1 / crossPairingMax f ω M N)
    {x : X} (hxM : ∀ k ∉ M, g k x = 0) (hxN : ∀ j ∉ N, f j x = 0) :
    x = 0 :=
  eq_zero_of_support_subset_swap hfτ hgω hpq ((lt_div_iff₀ hmax).mp hMN) hxM hxN

end BanachUncertainty

end Papers.arxiv_2306_01014
