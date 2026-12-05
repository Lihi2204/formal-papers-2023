module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Tomer Galanti, Shai Dekel,
   "Exploring the Approximation Capabilities of Multiplicative Neural Networks for Smooth
   Functions", arXiv:2301.04605 (v1), https://arxiv.org/abs/2301.04605v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2301_04605.Defs

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev Embedding of $\mathcal{B}_{2r, 2}$ in $\mathcal{W}^{r, 2}(\mathbb{R}^d)$

Formalization of the multinomial identity, Plancherel/Parseval identity for weak derivatives,
Adams-type Sobolev norm bound, and bounded Banach-space embedding
$\mathcal{B}_{2r, 2} \hookrightarrow \mathcal{W}^{r, 2}(\mathbb{R}^d)$ from Appendix B
(Lemma 2, ) of `arXiv:2301.04605v1` under standard Lean axioms.
Strictness of the subspace inclusion is formalized separately in `SobolevProperSubspace.lean`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2301.04605v1`):
  * Appendix B (, lines 646–696):
    * Multinomial identity (, lines 663–668): `multiIndicesEq_eq_piAntidiag`,
      `norm_pow_two_mul_eq_sum_multinomial`, `sum_monomialProd_sq_le_norm_pow`,
      `card_multiIndicesEq_le_pow`, `norm_pow_two_mul_le_factorial_mul_sum_monomialProd_sq`.
    * Plancherel identity for weak derivatives (line 677):
      `angularFourier_weakMultiDerivLp_ae_eq`,
      `integrable_angularFourier_sq_mul_monomialProd_sq_of_hasWeakMultiDerivAtLp`,
      `exists_hasWeakMultiDerivAtLp_of_integrable`, `norm_weakMultiDerivLp_sq`.
    * Banach-space embedding half of Lemma 2 (, lines 652–696):
      `sobolevWSeminorm_sq_le`, `hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq`,
      `hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq`,
      `sum_norm_weakMultiDerivLp_sq_le`, `sobolevWNorm_le_const_mul_norm_add_seminorm`,
      `hasWeakMultiDerivLp_of_mem_sobolevTypeBall`, `sobolevWNorm_le_const_mul_sobolevBallNorm`,
      `FourierHilbertSpace`, `sobolevBallSubmodule`, `isBanachEmbedded_fourierHilbertToWkp`,
      `isBanachEmbedded_sobolevBallToWkp`.

## Formalization notes

No discrepancies in the embedding bound itself (see `SobolevProperSubspace.lean` and
`Papers/arxiv_2301_04605/README.md` (`## Formalization Notes`) for the sharp $2r \le d$
linear-span properness characterization in ).
-/

public section

namespace Papers.arxiv_2301_04605

open MeasureTheory Real Set Filter Complex TemperedDistribution TauCeti
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕃ℝ[" d ", " p "]" => Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))
local notation "𝕃ℂ[" d "]" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
local notation "𝕋[" d "]" => 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)

/-! ### 1. Multinomial identity and multi-index cardinality bounds -/

theorem multiIndicesEq_eq_piAntidiag (d r : ℕ) :
    multiIndicesEq d r = (Finset.univ : Finset (Fin d)).piAntidiag r := by
  ext α; simp [mem_multiIndicesEq, Finset.mem_piAntidiag, multiIndexOrder_def]

/-- Multinomial expansion $\|\omega\|_2^{2r} = \sum_{|\alpha|_1 = r}
\binom{r}{\alpha_1, \dots, \alpha_d} (\omega^\alpha)^2$ on $\mathbb{R}^d$. -/
theorem norm_pow_two_mul_eq_sum_multinomial {d : ℕ} (ω : 𝔼[d]) (r : ℕ) :
    ‖ω‖ ^ (2 * r) =
      ∑ α ∈ multiIndicesEq d r, (Nat.multinomial Finset.univ α : ℝ) * (monomialProd ω α) ^ 2 := by
  have hsq : ‖ω‖ ^ 2 = ∑ i : Fin d, (ω i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  rw [pow_mul, hsq, Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i : Fin d ↦ (ω i) ^ 2) r,
    ← multiIndicesEq_eq_piAntidiag]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [monomialProd_def, ← Finset.prod_pow]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ pow_right_comm (ω i) 2 (α i)

theorem sum_monomialProd_sq_le_norm_pow {d : ℕ} (ω : 𝔼[d]) (r : ℕ) :
    ∑ α ∈ multiIndicesEq d r, (monomialProd ω α) ^ 2 ≤ ‖ω‖ ^ (2 * r) := by
  rw [norm_pow_two_mul_eq_sum_multinomial ω r]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have hpos : (1 : ℝ) ≤ (Nat.multinomial (Finset.univ : Finset (Fin d)) α : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.multinomial_pos Finset.univ α))
  nlinarith [sq_nonneg (monomialProd ω α)]

theorem card_multiIndicesEq_le_pow {d r : ℕ} : (multiIndicesEq d r).card ≤ d ^ r := by
  have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin d)) (fun _ ↦ (1 : ℕ)) r
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one, ← multiIndicesEq_eq_piAntidiag] at h1
  calc (multiIndicesEq d r).card = ∑ _α ∈ multiIndicesEq d r, 1 := by simp
    _ ≤ ∑ α ∈ multiIndicesEq d r, Nat.multinomial Finset.univ α :=
      Finset.sum_le_sum fun α _ ↦ Nat.succ_le_of_lt (Nat.multinomial_pos Finset.univ α)
    _ = d ^ r := h1.symm

theorem norm_pow_two_mul_le_factorial_mul_sum_monomialProd_sq {d : ℕ} (ω : 𝔼[d]) (r : ℕ) :
    ‖ω‖ ^ (2 * r) ≤ (Nat.factorial r : ℝ) * ∑ α ∈ multiIndicesEq d r, (monomialProd ω α) ^ 2 := by
  rw [norm_pow_two_mul_eq_sum_multinomial ω r, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  have hord : ∑ i ∈ (Finset.univ : Finset (Fin d)), α i = r := by
    rwa [← multiIndexOrder_def, ← mem_multiIndicesEq]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin d)) α
  rw [hord] at hspec
  have hprod : 1 ≤ ∏ i ∈ (Finset.univ : Finset (Fin d)), Nat.factorial (α i) :=
    Finset.one_le_prod fun i _ ↦ Nat.factorial_pos (α i)
  have hle : Nat.multinomial (Finset.univ : Finset (Fin d)) α ≤ Nat.factorial r := by
    nlinarith
  have hcast : (Nat.multinomial (Finset.univ : Finset (Fin d)) α : ℝ) ≤ (Nat.factorial r : ℝ) :=
    Nat.cast_le.mpr hle
  exact mul_le_mul_of_nonneg_right hcast (sq_nonneg _)

/-! ### 2. Plancherel / Parseval identity for weak multi-index derivatives -/

private lemma lp_real_smul_eq_complex_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : ℝ) (w : Lp ℂ 2 μ) : r • w = (r : ℂ) • w := by
  apply Lp.ext_iff.mpr
  filter_upwards [Lp.coeFn_smul r w, Lp.coeFn_smul (r : ℂ) w] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

theorem angularFourierLp_add (d : ℕ) (u v : 𝕃ℝ[d, 2]) :
    angularFourierLp d (u + v) = angularFourierLp d u + angularFourierLp d v := by
  rw [angularFourierLp_def, angularFourierLp_def, angularFourierLp_def]
  have hcomp : Complex.ofRealCLM.compLp (u + v) =
      Complex.ofRealCLM.compLp u + Complex.ofRealCLM.compLp v :=
    (Complex.ofRealCLM.compLpL 2 volume).map_add u v
  rw [hcomp, map_add, smul_add]

theorem angularFourier_add_ae {d : ℕ} {f g : 𝔼[d] → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    angularFourier (f + g) =ᵐ[volume] angularFourier f + angularFourier g := by
  rw [angularFourier_eq_angularFourierLp (hf.add hg), angularFourier_eq_angularFourierLp hf,
    angularFourier_eq_angularFourierLp hg, MemLp.toLp_add, angularFourierLp_add]
  exact Lp.coeFn_add _ _

private theorem fourier_toTemperedDistribution_eq_lp {d : ℕ} (w : 𝕃ℂ[d]) :
    𝓕 (Lp.toTemperedDistribution w) =
      Lp.toTemperedDistribution (Lp.fourierTransformₗᵢ 𝔼[d] ℂ w) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) w
    (isClosed_eq
      ((FourierTransform.fourierCLM ℂ 𝕋[d]).continuous.comp
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure 𝔼[d]) 2).continuous)
      ((Lp.toTemperedDistributionCLM ℂ (volume : Measure 𝔼[d]) 2).continuous.comp
        (Lp.fourierTransformₗᵢ 𝔼[d] ℂ).continuous)) fun φ ↦ ?_
  ext ψ
  change 𝓕 (Lp.toTemperedDistribution (φ.toLp 2 volume)) ψ =
    Lp.toTemperedDistribution (Lp.fourierTransformₗᵢ 𝔼[d] ℂ (φ.toLp 2 volume)) ψ
  rw [Lp.fourier_toTemperedDistribution_apply (φ.toLp 2 volume) φ.integrable
      (φ.coeFn_toLp 2 volume) ψ,
    Lp.toTemperedDistribution_apply]
  have htoLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : 𝔼[d] → ℂ) := rfl
  rw [htoLp]
  refine integral_congr_ae ?_
  filter_upwards [φ.integrable.coeFn_fourier_toLp (φ.memLp 2 volume)] with ξ hξ
  change ψ ξ • 𝓕 (φ : 𝔼[d] → ℂ) ξ = ψ ξ • (𝓕 ((φ.memLp 2 volume).toLp (φ : 𝔼[d] → ℂ))) ξ
  rw [hξ]

private theorem fourierTransform_compLp_ae_eq_angularFourierLp {d : ℕ} (u : 𝕃ℝ[d, 2]) :
    (⇑(Lp.fourierTransformₗᵢ 𝔼[d] ℂ (Complex.ofRealCLM.compLp u)) : 𝔼[d] → ℂ) =ᵐ[volume]
      fun ξ ↦ angularFourierLp d u ((2 * Real.pi) • ξ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have heq : Lp.fourierTransformₗᵢ 𝔼[d] ℂ (Complex.ofRealCLM.compLp u) =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (2 * Real.pi) hpi.ne' (angularFourierLp d u) := by
    rw [angularFourierLp_def, lp_real_smul_eq_complex_smul ((2 * Real.pi) ^ ((d : ℝ) / 2)),
      LinearIsometryEquiv.map_smul, Lp.bochnerPlancherelEquiv_def,
      LinearIsometryEquiv.trans_apply, ← Lp.dilateLinearIsometryEquiv_symm (2 * Real.pi) hpi.ne',
      LinearIsometryEquiv.apply_symm_apply,
      lp_real_smul_eq_complex_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2)), smul_smul,
      ← Complex.ofReal_mul, ← Real.rpow_add hpi,
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul]
  rw [heq]
  filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ)
      (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (2 * Real.pi) hpi.ne' (angularFourierLp d u)),
    Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi) hpi.ne' (angularFourierLp d u)] with
    ξ hξ1 hξ2
  rw [hξ1, Pi.smul_apply, hξ2, abs_of_pos hpi, finrank_euclideanSpace_fin, smul_smul,
    ← Real.rpow_add hpi, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]

private theorem hasTemperateGrowth_monomialProd_complex {d : ℕ} (α : Fin d → ℕ) :
    (fun ξ : 𝔼[d] ↦ (monomialProd ξ α : ℂ)).HasTemperateGrowth := by
  have hfin : ∀ s : Finset (Fin d),
      (fun ξ : 𝔼[d] ↦ ∏ j ∈ s, ((ξ j : ℂ)) ^ (α j)).HasTemperateGrowth := by
    intro s; classical
    refine Finset.induction_on s (by simp) fun j t hjt ih ↦ ?_
    rw [show (fun ξ : 𝔼[d] ↦ ∏ k ∈ insert j t, ((ξ k : ℂ)) ^ (α k)) =
        (fun ξ ↦ ((ξ j : ℂ)) ^ (α j)) * (fun ξ ↦ ∏ k ∈ t, ((ξ k : ℂ)) ^ (α k)) by
      ext ξ; simp [Finset.prod_insert hjt]]
    exact ((Complex.ofRealCLM.hasTemperateGrowth.comp
      (EuclideanSpace.proj j).hasTemperateGrowth).pow (α j)).mul ih
  simpa [monomialProd_def] using hfin Finset.univ

private theorem continuous_monomialProd {d : ℕ} (α : Fin d → ℕ) :
    Continuous fun ω : 𝔼[d] ↦ monomialProd ω α := by
  simp_rw [monomialProd_def]; fun_prop

private theorem monomialProd_smul {d : ℕ} (c : ℝ) (ξ : 𝔼[d]) (α : Fin d → ℕ) :
    monomialProd (c • ξ) α = c ^ (multiIndexOrder α) * monomialProd ξ α := by
  simp only [monomialProd_def, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, multiIndexOrder_def]

private theorem monomialProd_neg {d : ℕ} (ω : 𝔼[d]) (α : Fin d → ℕ) :
    monomialProd (-ω) α = (-1 : ℝ) ^ (multiIndexOrder α) * monomialProd ω α := by
  simpa [neg_one_smul] using monomialProd_smul (-1 : ℝ) ω α

private theorem conj_bochnerPlancherelEquiv_symm_eq {d : ℕ} (W : 𝕃ℂ[d]) :
    Complex.conjCLE.toContinuousLinearMap.compLp ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm W) =
      (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm
        (Complex.conjCLE.toContinuousLinearMap.compLp
          (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num) W)) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) W
    (isClosed_eq
      ((Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume).continuous.comp
        (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm.continuous)
      ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm.continuous.comp
        ((Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume).continuous.comp
          (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num)).continuous))) fun φ ↦ ?_
  change Complex.conjCLE.toContinuousLinearMap.compLp
      ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm (φ.toLp 2 volume)) =
    (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm
      (Complex.conjCLE.toContinuousLinearMap.compLp
        (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num) (φ.toLp 2 volume)))
  let ψ : 𝔼[d] → ℂ := fun ω ↦ starRingEnd ℂ (φ (-ω))
  have hqmp : QuasiMeasurePreserving (fun ω : 𝔼[d] ↦ (-1 : ℝ) • ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have hψ_int : Integrable ψ volume := by
    have hneg : Integrable (fun ω : 𝔼[d] ↦ φ (-ω)) volume :=
      (Measure.measurePreserving_neg (volume : Measure 𝔼[d])).integrable_comp_of_integrable
        φ.integrable
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hneg
  have hψ₂ : MemLp ψ 2 volume := by
    have hneg : MemLp (fun ω : 𝔼[d] ↦ φ (-ω)) 2 volume := by
      simpa [neg_one_smul] using (φ.memLp 2 volume).unitaryDilate (c := -1) (by norm_num)
    exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' hneg
  have htoLp : Complex.conjCLE.toContinuousLinearMap.compLp
      (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num) (φ.toLp 2 volume)) =
      hψ₂.toLp ψ := by
    apply Lp.ext_iff.mpr
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
        (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num) (φ.toLp 2 volume)),
      Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (φ.toLp 2 volume),
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume), hψ₂.coeFn_toLp] with ω h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h3
    rw [neg_one_smul] at h3
    rw [h1, h2, h4]; simp [ψ, ContinuousLinearEquiv.coe_coe, h3]
  rw [htoLp]
  apply Lp.ext_iff.mpr
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
      ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm (φ.toLp 2 volume)),
    φ.integrable.coeFn_bochnerPlancherelEquiv_symm_toLp (φ.memLp 2 volume),
    hψ_int.coeFn_bochnerPlancherelEquiv_symm_toLp hψ₂] with x hx1 hx2 hx3
  have hφ_lp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : 𝔼[d] → ℂ) := rfl
  rw [hx1, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hφ_lp, hx2, hx3,
    bochnerFourierInv_apply, bochnerFourierInv_apply, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  have hchg := integral_neg_eq_self
    (fun ω : 𝔼[d] ↦ starRingEnd ℂ (Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) • φ ω)) volume
  rw [← hchg]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [ψ, smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_left]

/-- Every Hermitian-symmetric function `Ψ ∈ L^2(ℝ^d; ℂ)` (`Ψ(-ω) = conj(Ψ ω)` a.e.) is the
angular Fourier transform of a real-valued `g ∈ L^2(ℝ^d; ℝ)`. -/
theorem exists_lp_real_of_hermitian {d : ℕ} {Ψ : 𝔼[d] → ℂ} (hΨ₂ : MemLp Ψ 2 volume)
    (hherm : (fun ω ↦ Ψ (-ω)) =ᵐ[volume] fun ω ↦ starRingEnd ℂ (Ψ ω)) :
    ∃ g : 𝕃ℝ[d, 2], angularFourierLp d g = hΨ₂.toLp Ψ := by
  let W : 𝕃ℂ[d] := hΨ₂.toLp Ψ
  have hW_herm : Complex.conjCLE.toContinuousLinearMap.compLp
      (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num) W) = W := by
    apply Lp.ext_iff.mpr
    have hqmp : QuasiMeasurePreserving (fun ω : 𝔼[d] ↦ (-1 : ℝ) • ω) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
        (Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num) W),
      Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) W,
      hΨ₂.coeFn_toLp, hqmp.ae_eq_comp hΨ₂.coeFn_toLp, hherm] with ω h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h4
    rw [neg_one_smul] at h2 h4
    rw [h1, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, h2, abs_neg, abs_one,
      Real.one_rpow, one_smul, h4, h5, h3]
    exact Complex.conj_conj (Ψ ω)
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let gC : 𝕃ℂ[d] := c • (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm W
  have hgC_conj : Complex.conjCLE.toContinuousLinearMap.compLp gC = gC := by
    have hsmul : Complex.conjCLE.toContinuousLinearMap.compLp gC =
        c • Complex.conjCLE.toContinuousLinearMap.compLp
          ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm W) := by
      apply Lp.ext_iff.mpr
      filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp gC,
        Lp.coeFn_smul c ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm W),
        Lp.coeFn_smul c (Complex.conjCLE.toContinuousLinearMap.compLp
          ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm W)),
        Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
          ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm W)] with x hx1 hx2 hx3 hx4
      dsimp only [gC] at hx1
      rw [hx1, hx2, hx3, Pi.smul_apply, Pi.smul_apply, hx4]
      simp [ContinuousLinearEquiv.coe_coe, Complex.real_smul]
    rw [hsmul, conj_bochnerPlancherelEquiv_symm_eq, hW_herm]
  let g : 𝕃ℝ[d, 2] := Complex.reCLM.compLp gC
  have hofReal : Complex.ofRealCLM.compLp g = gC := by
    apply Lp.ext_iff.mpr
    filter_upwards [Complex.ofRealCLM.coeFn_compLp g, Complex.reCLM.coeFn_compLp gC,
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp gC] with x hx1 hx2 hx3
    have hcx : (Complex.conjCLE.toContinuousLinearMap.compLp gC) x = gC x := by rw [hgC_conj]
    rw [hx3, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcx
    have him : (gC x).im = 0 := Complex.conj_eq_iff_im.mp hcx
    rw [hx1, Complex.ofRealCLM_apply, hx2, Complex.reCLM_apply]
    exact Complex.ext rfl him.symm
  refine ⟨g, ?_⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [angularFourierLp_def, hofReal]
  dsimp only [gC, c]
  rw [lp_real_smul_eq_complex_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2)),
    LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply,
    lp_real_smul_eq_complex_smul ((2 * Real.pi) ^ ((d : ℝ) / 2)), smul_smul,
    ← Complex.ofReal_mul, ← Real.rpow_add hpi,
    show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul]

theorem angularFourier_weakMultiDerivLp_ae_eq {d : ℕ} {α : Fin d → ℕ} {f : 𝔼[d] → ℝ}
    {g : 𝕃ℝ[d, 2]} (hg : HasWeakMultiDerivAtLp 2 α f g) :
    (⇑(angularFourierLp d g) : 𝔼[d] → ℂ) =ᵐ[volume]
      fun ω ↦ Complex.I ^ (multiIndexOrder α) * (monomialProd ω α : ℂ) * angularFourier f ω := by
  rw [hasWeakMultiDerivAtLp_iff] at hg
  obtain ⟨hf, heq⟩ := hg
  have hf_eq := congrArg (fun T : 𝕋[d] ↦ 𝓕 T) heq
  rw [fourier_multiDerivDistr_eq, fourier_toTemperedDistribution_eq_lp,
    fourier_toTemperedDistribution_eq_lp] at hf_eq
  let F_u := Lp.fourierTransformₗᵢ 𝔼[d] ℂ (Complex.ofRealCLM.compLp (hf.toLp f))
  let F_g := Lp.fourierTransformₗᵢ 𝔼[d] ℂ (Complex.ofRealCLM.compLp g)
  let m : 𝔼[d] → ℂ := fun ξ ↦
    (2 * Real.pi * Complex.I) ^ (multiIndexOrder α) * (monomialProd ξ α : ℂ)
  have hm_cont : Continuous m :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_monomialProd α))
  have hloc : LocallyIntegrable (fun ξ ↦ m ξ * F_u ξ) volume :=
    ((Lp.memLp F_u).locallyIntegrable one_le_two).continuous_mul hm_cont
  have hF_ae : (⇑F_g : 𝔼[d] → ℂ) =ᵐ[volume] fun ξ ↦ m ξ * F_u ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq F_g hloc fun φ ↦ ?_
    have hφ := congrArg (fun T : 𝕋[d] ↦ T φ) hf_eq.symm
    rw [smul_apply,
      Lp.smulLeftCLM_toTemperedDistribution_apply (hasTemperateGrowth_monomialProd_complex α)]
      at hφ
    rw [hφ, ← integral_smul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [m]; simp only [smul_eq_mul]; ring
  have hpi : 0 < 2 * Real.pi := by positivity
  have hqmp : QuasiMeasurePreserving (fun ω : 𝔼[d] ↦ (2 * Real.pi)⁻¹ • ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hpi.ne')
  filter_upwards [hqmp.ae_eq_comp (fourierTransform_compLp_ae_eq_angularFourierLp g),
    hqmp.ae_eq_comp hF_ae,
    hqmp.ae_eq_comp (fourierTransform_compLp_ae_eq_angularFourierLp (hf.toLp f))] with
    ω hωg hωeq hωu
  dsimp only [Function.comp_apply, F_g, F_u, m] at hωg hωeq hωu
  rw [smul_smul, mul_inv_cancel₀ hpi.ne', one_smul] at hωg hωu
  rw [← hωg, hωeq, hωu, angularFourier_eq_angularFourierLp hf,
    monomialProd_smul (2 * Real.pi)⁻¹ ω α, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
  have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ multiIndexOrder α *
      ((2 * (Real.pi : ℂ))⁻¹ ^ multiIndexOrder α) = Complex.I ^ multiIndexOrder α := by
    rw [mul_comm (2 * (Real.pi : ℂ)) Complex.I, mul_pow, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hpiC, one_pow, mul_one]
  calc _
      = ((2 * (Real.pi : ℂ) * Complex.I) ^ multiIndexOrder α *
          ((2 * (Real.pi : ℂ))⁻¹ ^ multiIndexOrder α)) * ↑(monomialProd ω α) *
          (angularFourierLp d (hf.toLp f)) ω := by ring
    _ = Complex.I ^ multiIndexOrder α * ↑(monomialProd ω α) *
          (angularFourierLp d (hf.toLp f)) ω := by rw [hpow]

theorem integrable_angularFourier_sq_mul_monomialProd_sq_of_hasWeakMultiDerivAtLp {d : ℕ}
    {α : Fin d → ℕ} {f : 𝔼[d] → ℝ} {g : 𝕃ℝ[d, 2]} (hg : HasWeakMultiDerivAtLp 2 α f g) :
    Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2) volume := by
  have hint : Integrable (fun ω ↦ ‖(angularFourierLp d g) ω‖ ^ 2) volume :=
    (Lp.memLp (angularFourierLp d g)).norm.integrable_sq
  refine hint.congr ?_
  filter_upwards [angularFourier_weakMultiDerivLp_ae_eq hg] with ω hω
  rw [hω, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

theorem exists_hasWeakMultiDerivAtLp_of_integrable {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume)
    (α : Fin d → ℕ)
    (hint : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2) volume) :
    ∃ g : 𝕃ℝ[d, 2], HasWeakMultiDerivAtLp 2 α f g := by
  let Ψ : 𝔼[d] → ℂ :=
    fun ω ↦ Complex.I ^ (multiIndexOrder α) * (monomialProd ω α : ℂ) * angularFourier f ω
  have hΨ_meas : AEStronglyMeasurable Ψ volume :=
    ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_monomialProd α))).aestronglyMeasurable).mul
      (memLp_angularFourier hf).aestronglyMeasurable
  have hΨ_sq : Integrable (fun ω ↦ ‖Ψ ω‖ ^ 2) volume := by
    refine hint.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Ψ]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hΨ₂ : MemLp Ψ 2 volume := (memLp_two_iff_integrable_sq_norm hΨ_meas).mpr hΨ_sq
  have hherm : (fun ω ↦ Ψ (-ω)) =ᵐ[volume] fun ω ↦ starRingEnd ℂ (Ψ ω) := by
    filter_upwards [angularFourier_neg_ae_eq_conj hf] with ω hω
    dsimp only [Ψ]
    rw [monomialProd_neg, hω, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, map_mul, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    have hI : (-Complex.I) ^ multiIndexOrder α =
        (-1 : ℂ) ^ multiIndexOrder α * Complex.I ^ multiIndexOrder α := by
      rw [← mul_pow]; simp
    rw [hI]; ring
  obtain ⟨g, hg_lp⟩ := exists_lp_real_of_hermitian hΨ₂ hherm
  refine ⟨g, hasWeakMultiDerivAtLp_iff.mpr ⟨hf, ?_⟩⟩
  suffices hF : 𝓕 (multiDerivDistr α
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hf.toLp f)))) =
      𝓕 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g)) by
    simpa only [FourierPair.fourierInv_fourier_eq] using congrArg (fun T : 𝕋[d] ↦ 𝓕⁻ T) hF
  rw [fourier_multiDerivDistr_eq, fourier_toTemperedDistribution_eq_lp,
    fourier_toTemperedDistribution_eq_lp]
  ext φ
  rw [smul_apply,
    Lp.smulLeftCLM_toTemperedDistribution_apply (hasTemperateGrowth_monomialProd_complex α),
    Lp.toTemperedDistribution_apply, ← integral_smul]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : 𝔼[d] ↦ (2 * Real.pi) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi.ne'
  refine integral_congr_ae ?_
  filter_upwards [fourierTransform_compLp_ae_eq_angularFourierLp (hf.toLp f),
    fourierTransform_compLp_ae_eq_angularFourierLp g,
    hqmp.ae_eq_comp hΨ₂.coeFn_toLp] with ξ hξu hξg hξΨ
  dsimp only [Function.comp_apply] at hξΨ
  rw [hξu, hξg, hg_lp, hξΨ]
  dsimp only [Ψ]
  rw [angularFourier_eq_angularFourierLp hf, monomialProd_smul (2 * Real.pi) ξ α]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_pow]
  ring

/-- Parseval's identity $\|D^\alpha f\|_{L^2(\mathbb{R}^d)}^2 = (2\pi)^{-d} \int_{\mathbb{R}^d}
|\mathcal{F}f(\omega)|^2 |\omega^\alpha|^2\,\mathrm{d}\omega$ for weak derivatives in $L^2$. -/
theorem norm_weakMultiDerivLp_sq {d : ℕ} {f : 𝔼[d] → ℝ} {α : Fin d → ℕ}
    (hex : ∃ g : 𝕃ℝ[d, 2], HasWeakMultiDerivAtLp 2 α f g) :
    ‖weakMultiDerivLp 2 α f‖ ^ 2 =
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2 := by
  obtain ⟨g, hg⟩ := hex
  rw [weakMultiDerivLp_eq_of_hasWeakMultiDerivAtLp hg]
  have hL : ∫ ω, ‖(angularFourierLp d g) ω‖ ^ 2 = ‖angularFourierLp d g‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun _ ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm)
  have hcongr : ∫ ω, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2 =
      ∫ ω, ‖(angularFourierLp d g) ω‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [angularFourier_weakMultiDerivLp_ae_eq hg] with ω hω
    rw [hω, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [hcongr, hL, norm_angularFourierLp, mul_pow,
    ← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hpi.le,
    show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring, ← mul_assoc, ← Real.rpow_add hpi,
    show -(d : ℝ) + (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul]

/-! ### 3. Sobolev seminorm, Adams bound, and Banach space embedding (Lemma 2) -/

private lemma monomialProd_sq_le_one_add_norm_pow {d r : ℕ} {α : Fin d → ℕ}
    (hα : multiIndexOrder α ≤ r) (ω : 𝔼[d]) :
    (monomialProd ω α) ^ 2 ≤ 1 + ‖ω‖ ^ (2 * r) := by
  have h1 : (monomialProd ω α) ^ 2 ≤ ‖ω‖ ^ (2 * multiIndexOrder α) :=
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_multiIndicesEq.mpr rfl)).trans
      (sum_monomialProd_sq_le_norm_pow ω (multiIndexOrder α))
  refine h1.trans ?_
  by_cases hω : ‖ω‖ ≤ 1
  · have hp : ‖ω‖ ^ (2 * multiIndexOrder α) ≤ 1 := pow_le_one₀ (norm_nonneg ω) hω
    linarith [pow_nonneg (norm_nonneg ω) (2 * r)]
  · push Not at hω
    have hp : ‖ω‖ ^ (2 * multiIndexOrder α) ≤ ‖ω‖ ^ (2 * r) :=
      pow_le_pow_right₀ hω.le (by omega)
    linarith

theorem sobolevWSeminorm_sq_le {d r : ℕ} (f : 𝔼[d] → ℝ) :
    (sobolevWSeminorm d 2 r f) ^ 2 ≤
      (d : ℝ) ^ r * ∑ α ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 α f‖ ^ 2 := by
  rw [sobolevWSeminorm_def]
  have hcs : (∑ α ∈ multiIndicesEq d r, (1 : ℝ) * ‖weakMultiDerivLp 2 α f‖) ^ 2 ≤
      (∑ _α ∈ multiIndicesEq d r, (1 : ℝ) ^ 2) *
        ∑ α ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 α f‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq (multiIndicesEq d r) _ _
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact_mod_cast card_multiIndicesEq_le_pow (d := d) (r := r)

theorem hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq {d r : ℕ} {f : 𝔼[d] → ℝ}
    (hf : MemLp f 2 volume)
    (hint : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume) :
    HasWeakMultiDerivLp d 2 r f := by
  rw [hasWeakMultiDerivLp_iff]; refine ⟨hf, fun α hα ↦ ?_⟩
  refine exists_hasWeakMultiDerivAtLp_of_integrable hf α ?_
  have hsq : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2) volume :=
    (memLp_angularFourier hf).norm.integrable_sq
  have hmom : Integrable (fun ω ↦ ‖ω‖ ^ (2 * r) * ‖angularFourier f ω‖ ^ 2) volume :=
    hint.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast])
  have hdom : Integrable (fun ω ↦ (1 + ‖ω‖ ^ (2 * r)) * ‖angularFourier f ω‖ ^ 2) volume :=
    (hsq.add hmom).congr (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
  refine hdom.mono'
    (((memLp_angularFourier hf).norm.aestronglyMeasurable.pow 2).mul
      ((continuous_monomialProd α).aestronglyMeasurable.pow 2))
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (monomialProd_sq_le_one_add_norm_pow hα ω) (sq_nonneg _)

theorem hasWeakMultiDerivLp_iff_integrable_norm_pow_mul_angularFourier_sq {d r : ℕ} {f : 𝔼[d] → ℝ} :
    HasWeakMultiDerivLp d 2 r f ↔ MemLp f 2 volume ∧
      Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hint⟩ ↦
    hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq hf hint⟩
  rw [hasWeakMultiDerivLp_iff] at h
  obtain ⟨hf, hderiv⟩ := h
  refine ⟨hf, ?_⟩
  have hsum_pts : Integrable (fun ω ↦
      ∑ α ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2) volume :=
    (integrable_finsetSum' (multiIndicesEq d r) fun α hα ↦
      let ⟨g, hg⟩ := hderiv α (mem_multiIndicesEq.mp hα).le
      integrable_angularFourier_sq_mul_monomialProd_sq_of_hasWeakMultiDerivAtLp hg).congr
      (.of_forall fun ω ↦ Finset.sum_apply ω (multiIndicesEq d r) _)
  have hsum : Integrable (fun ω ↦ (Nat.factorial r : ℝ) *
      ∑ α ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2) volume :=
    hsum_pts.const_mul _
  refine hsum.mono'
    (((continuous_norm.aestronglyMeasurable.pow (2 * r)).congr (.of_forall fun ω ↦ by
      rw [Pi.pow_apply, show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast])).mul
      ((memLp_angularFourier hf).norm.aestronglyMeasurable.pow 2))
    (.of_forall fun ω ↦ ?_)
  have hpow : ‖ω‖ ^ (2 * (r : ℝ)) = ‖ω‖ ^ (2 * r) := by
    rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hpow, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ω) _) (sq_nonneg _))]
  have hfac := norm_pow_two_mul_le_factorial_mul_sum_monomialProd_sq ω r
  calc ‖ω‖ ^ (2 * r) * ‖angularFourier f ω‖ ^ 2
      ≤ ((Nat.factorial r : ℝ) * ∑ α ∈ multiIndicesEq d r, (monomialProd ω α) ^ 2) *
          ‖angularFourier f ω‖ ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    _ = (Nat.factorial r : ℝ) *
          ∑ α ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2 := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem sum_norm_weakMultiDerivLp_sq_le {d r : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume)
    (hint : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume) :
    ∑ α ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 α f‖ ^ 2 ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ^ 2 * ‖ω‖ ^ (2 * r) := by
  have hsob := hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq hf hint
  have hα_int : ∀ α ∈ multiIndicesEq d r,
      Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2) volume := fun α hα ↦ by
    obtain ⟨g, hg⟩ := (hasWeakMultiDerivLp_iff.mp hsob).2 α (mem_multiIndicesEq.mp hα).le
    exact integrable_angularFourier_sq_mul_monomialProd_sq_of_hasWeakMultiDerivAtLp hg
  have heq : ∑ α ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 α f‖ ^ 2 =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ ω, ∑ α ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2 := by
    rw [integral_finsetSum (multiIndicesEq d r) hα_int, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α hα ↦
      norm_weakMultiDerivLp_sq ((hasWeakMultiDerivLp_iff.mp hsob).2 α (mem_multiIndicesEq.mp hα).le)
  have hmom : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2 * ‖ω‖ ^ (2 * r)) volume :=
    hint.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        mul_comm])
  have hsum_pts : Integrable (fun ω ↦
      ∑ α ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2) volume :=
    (integrable_finsetSum' (multiIndicesEq d r) hα_int).congr
      (.of_forall fun ω ↦ Finset.sum_apply ω (multiIndicesEq d r) _)
  rw [heq]
  refine mul_le_mul_of_nonneg_left (integral_mono hsum_pts hmom fun ω ↦ ?_) (by positivity)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_monomialProd_sq_le_norm_pow ω r) (sq_nonneg _)

/-- Adams-type norm control $\|f\|_{\mathcal{W}^{r, 2}} \le C_1 (\|f\|_{L^2} + |f|_{r, 2})$ with
$C_1 > 0$ depending only on $d$ and $r$. -/
theorem sobolevWNorm_le_const_mul_norm_add_seminorm (d r : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : 𝔼[d] → ℝ, (hf_sob : HasWeakMultiDerivLp d 2 r f) →
      sobolevWNorm d 2 r f ≤
        C₁ * (‖(hasWeakMultiDerivLp_iff.mp hf_sob).1.toLp f‖ + sobolevWSeminorm d 2 r f) := by
  let K : ℝ := max 1 (Real.sqrt (Nat.factorial r))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hcard_pos : 0 < ((multiIndicesLe d r).card : ℝ) := by
    have h0 : (0 : Fin d → ℕ) ∈ multiIndicesLe d r := by simp
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  refine ⟨((multiIndicesLe d r).card : ℝ) * K, mul_pos hcard_pos hK_pos, fun f hf_sob ↦ ?_⟩
  obtain ⟨hf, hderiv⟩ := hasWeakMultiDerivLp_iff.mp hf_sob
  have hβ_int : ∀ β ∈ multiIndicesEq d r,
      Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2 * (monomialProd ω β) ^ 2) volume :=
    fun β hβ ↦ let ⟨g, hg⟩ := hderiv β (mem_multiIndicesEq.mp hβ).le
      integrable_angularFourier_sq_mul_monomialProd_sq_of_hasWeakMultiDerivAtLp hg
  have hF_sq : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2) volume :=
    (memLp_angularFourier hf).norm.integrable_sq
  have hnorm_u : (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    rw [integral_norm_sq_angularFourier hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
  have hsum_semi : ∑ β ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 β f‖ ^ 2 ≤
      (sobolevWSeminorm d 2 r f) ^ 2 := by
    rw [sobolevWSeminorm_def]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  have hα_bound : ∀ α ∈ multiIndicesLe d r, ‖weakMultiDerivLp 2 α f‖ ≤
      K * (‖hf.toLp f‖ + sobolevWSeminorm d 2 r f) := fun α hα ↦ by
    have hα_le : multiIndexOrder α ≤ r := mem_multiIndicesLe.mp hα
    have hsq_α := norm_weakMultiDerivLp_sq (hderiv α hα_le)
    have hα_int := let ⟨g, hg⟩ := hderiv α hα_le
      integrable_angularFourier_sq_mul_monomialProd_sq_of_hasWeakMultiDerivAtLp hg
    have hβ_sum_pts : Integrable (fun ω ↦
        ∑ β ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω β) ^ 2) volume :=
      (integrable_finsetSum' (multiIndicesEq d r) hβ_int).congr
        (.of_forall fun ω ↦ Finset.sum_apply ω (multiIndicesEq d r) _)
    have hdom_int : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2 + (Nat.factorial r : ℝ) *
        ∑ β ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω β) ^ 2) volume :=
      hF_sq.add (hβ_sum_pts.const_mul _)
    have hle1 : ‖weakMultiDerivLp 2 α f‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 + (Nat.factorial r : ℝ) *
        ∑ β ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 β f‖ ^ 2 := by
      rw [hsq_α]
      have hint_le : ∫ ω, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2 ≤
          ∫ ω, (‖angularFourier f ω‖ ^ 2 + (Nat.factorial r : ℝ) *
            ∑ β ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω β) ^ 2) := by
        refine integral_mono hα_int hdom_int fun ω ↦ ?_
        have hm1 := monomialProd_sq_le_one_add_norm_pow hα_le ω
        have hm2 := norm_pow_two_mul_le_factorial_mul_sum_monomialProd_sq ω r
        calc ‖angularFourier f ω‖ ^ 2 * (monomialProd ω α) ^ 2
            ≤ ‖angularFourier f ω‖ ^ 2 * (1 + (Nat.factorial r : ℝ) *
                ∑ β ∈ multiIndicesEq d r, (monomialProd ω β) ^ 2) :=
              mul_le_mul_of_nonneg_left (hm1.trans (by linarith)) (sq_nonneg _)
          _ = ‖angularFourier f ω‖ ^ 2 + (Nat.factorial r : ℝ) *
                ∑ β ∈ multiIndicesEq d r, ‖angularFourier f ω‖ ^ 2 * (monomialProd ω β) ^ 2 := by
              rw [mul_add, mul_one, ← mul_assoc, mul_comm (‖angularFourier f ω‖ ^ 2),
                mul_assoc, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
      rw [integral_add hF_sq (hβ_sum_pts.const_mul _), mul_add, hnorm_u,
        integral_const_mul, integral_finsetSum _ hβ_int, ← mul_assoc,
        mul_comm ((2 * Real.pi) ^ (-(d : ℝ))), mul_assoc, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun β hβ ↦
        (norm_weakMultiDerivLp_sq (hderiv β (mem_multiIndicesEq.mp hβ).le)).symm
    have hK1 : 1 ≤ K ^ 2 := by
      have : 1 ≤ K := le_max_left 1 _; nlinarith
    have hK2 : (Nat.factorial r : ℝ) ≤ K ^ 2 := by
      have : Real.sqrt (Nat.factorial r) ≤ K := le_max_right 1 _
      have hsq_fac : (Real.sqrt (Nat.factorial r)) ^ 2 = (Nat.factorial r : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith [Real.sqrt_nonneg (Nat.factorial r)]
    have hsemi_nn : 0 ≤ sobolevWSeminorm d 2 r f := by
      rw [sobolevWSeminorm_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsq_le : ‖weakMultiDerivLp 2 α f‖ ^ 2 ≤
        (K * (‖hf.toLp f‖ + sobolevWSeminorm d 2 r f)) ^ 2 := by
      have hfac_le :
          (Nat.factorial r : ℝ) * ∑ β ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 β f‖ ^ 2 ≤
          K ^ 2 * (sobolevWSeminorm d 2 r f) ^ 2 :=
        mul_le_mul hK2 hsum_semi (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg K)
      calc ‖weakMultiDerivLp 2 α f‖ ^ 2
          ≤ ‖hf.toLp f‖ ^ 2 + (Nat.factorial r : ℝ) *
              ∑ β ∈ multiIndicesEq d r, ‖weakMultiDerivLp 2 β f‖ ^ 2 := hle1
        _ ≤ K ^ 2 * ‖hf.toLp f‖ ^ 2 + K ^ 2 * (sobolevWSeminorm d 2 r f) ^ 2 :=
            add_le_add (le_mul_of_one_le_left (sq_nonneg _) hK1) hfac_le
        _ ≤ K ^ 2 * (‖hf.toLp f‖ ^ 2 + 2 * ‖hf.toLp f‖ * sobolevWSeminorm d 2 r f +
              (sobolevWSeminorm d 2 r f) ^ 2) := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left
              (by nlinarith [norm_nonneg (hf.toLp f), hsemi_nn]) (sq_nonneg K)
        _ = (K * (‖hf.toLp f‖ + sobolevWSeminorm d 2 r f)) ^ 2 := by ring
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
  rw [sobolevWNorm_def, mul_assoc]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hα_bound

theorem hasWeakMultiDerivLp_of_mem_sobolevTypeBall {d r : ℕ} {f : 𝔼[d] → ℝ}
    (hf : f ∈ SobolevTypeBall d (2 * (r : ℝ)) 2) : HasWeakMultiDerivLp d 2 r f := by
  rw [mem_sobolevTypeBall_iff] at hf
  obtain ⟨hf₂, -, hf_mom, -, -⟩ := hf
  exact hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq hf₂
    (hf_mom.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_two]))

theorem sobolevWNorm_le_const_mul_sobolevBallNorm (d r : ℕ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ f : 𝔼[d] → ℝ, MemLp f 2 volume →
      Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume →
      sobolevWNorm d 2 r f ≤ C₂ * sobolevBallNorm d (r : ℝ) f := by
  obtain ⟨C₁, hC₁, hadams⟩ := sobolevWNorm_le_const_mul_norm_add_seminorm d r
  refine ⟨C₁ * (1 + (d : ℝ) ^ ((r : ℝ) / 2)), by positivity, fun f hf hint ↦ ?_⟩
  have hf_sob := hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq hf hint
  have hF_sq : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2) volume :=
    (memLp_angularFourier hf).norm.integrable_sq
  have hcomb : Integrable (fun ω ↦ (1 + ‖ω‖ ^ (2 * (r : ℝ))) * ‖angularFourier f ω‖ ^ 2) volume :=
    (hF_sq.add hint).congr (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
  have hnorm_le : ‖hf.toLp f‖ ≤ sobolevBallNorm d (r : ℝ) f := by
    have hsq : ‖hf.toLp f‖ ^ 2 ≤ (sobolevBallNorm d (r : ℝ) f) ^ 2 := by
      have h1 : ‖hf.toLp f‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ^ 2 := by
        rw [integral_norm_sq_angularFourier hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
      rw [h1, sobolevBallNorm_def, Real.sq_sqrt (mul_nonneg (by positivity)
        (integral_nonneg fun ω ↦ by positivity))]
      refine mul_le_mul_of_nonneg_left (integral_mono hF_sq hcomb fun ω ↦ ?_) (by positivity)
      have hnn : 0 ≤ ‖ω‖ ^ (2 * (r : ℝ)) := by positivity
      nlinarith [sq_nonneg ‖angularFourier f ω‖]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (sobolevBallNorm_nonneg d r f)))
  have hsemi_le : sobolevWSeminorm d 2 r f ≤
      (d : ℝ) ^ ((r : ℝ) / 2) * sobolevBallNorm d (r : ℝ) f := by
    have hsemi_nn : 0 ≤ sobolevWSeminorm d 2 r f := by
      rw [sobolevWSeminorm_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hd_sq : ((d : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (d : ℝ) ^ r := by
      by_cases hd0 : d = 0
      · subst hd0; by_cases hr0 : r = 0
        · subst hr0; simp
        · simp [Real.zero_rpow (by positivity : (r : ℝ) / 2 ≠ 0), zero_pow hr0]
      · have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdp.le,
          show (r : ℝ) / 2 * (2 : ℕ) = (r : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hsq : (sobolevWSeminorm d 2 r f) ^ 2 ≤
        ((d : ℝ) ^ ((r : ℝ) / 2) * sobolevBallNorm d (r : ℝ) f) ^ 2 := by
      rw [mul_pow, hd_sq, sobolevBallNorm_def,
        Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun ω ↦ by positivity))]
      refine (sobolevWSeminorm_sq_le f).trans
        (mul_le_mul_of_nonneg_left ((sum_norm_weakMultiDerivLp_sq_le hf hint).trans ?_)
          (by positivity))
      refine mul_le_mul_of_nonneg_left (integral_mono
        (hint.congr (.of_forall fun ω ↦ by
          dsimp only
          rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            mul_comm]))
        hcomb fun ω ↦ ?_) (by positivity)
      have hpow : ‖ω‖ ^ (2 * r) = ‖ω‖ ^ (2 * (r : ℝ)) := by
        rw [show (2 : ℝ) * (r : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hpow]; nlinarith [sq_nonneg ‖angularFourier f ω‖]
    exact (Real.sqrt_sq hsemi_nn).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
          (sobolevBallNorm_nonneg d r f))))
  have h1 := hadams f hf_sob
  have htoLp_eq : (hasWeakMultiDerivLp_iff.mp hf_sob).1.toLp f = hf.toLp f := rfl
  rw [htoLp_eq] at h1
  calc sobolevWNorm d 2 r f
      ≤ C₁ * (‖hf.toLp f‖ + sobolevWSeminorm d 2 r f) := h1
    _ ≤ C₁ * (sobolevBallNorm d (r : ℝ) f +
          (d : ℝ) ^ ((r : ℝ) / 2) * sobolevBallNorm d (r : ℝ) f) :=
        mul_le_mul_of_nonneg_left (add_le_add hnorm_le hsemi_le) hC₁.le
    _ = C₁ * (1 + (d : ℝ) ^ ((r : ℝ) / 2)) * sobolevBallNorm d (r : ℝ) f := by ring

private lemma memLp_mulBoundedRealLp {d : ℕ} (b : 𝔼[d] → ℝ) (hb_meas : Continuous b)
    {C : ℝ} (hb_le : ∀ ω, |b ω| ≤ C) (F : 𝕃ℂ[d]) :
    MemLp (fun ω ↦ (b ω : ℂ) * F ω) 2 volume := by
  refine MemLp.of_le_mul (Lp.memLp F)
    ((Complex.continuous_ofReal.comp hb_meas).aestronglyMeasurable.mul
      (Lp.memLp F).aestronglyMeasurable) (c := C) (.of_forall fun ω ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb_le ω) (norm_nonneg _)

private noncomputable def mulBoundedRealLp {d : ℕ} (b : 𝔼[d] → ℝ) (hb_meas : Continuous b)
    {C : ℝ} (hb_le : ∀ ω, |b ω| ≤ C) (hC : 0 ≤ C) : 𝕃ℂ[d] →L[ℝ] 𝕃ℂ[d] :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ (memLp_mulBoundedRealLp b hb_meas hb_le F).toLp _
      map_add' := fun F₁ F₂ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_mulBoundedRealLp b hb_meas hb_le (F₁ + F₂)).coeFn_toLp,
          (memLp_mulBoundedRealLp b hb_meas hb_le F₁).coeFn_toLp,
          (memLp_mulBoundedRealLp b hb_meas hb_le F₂).coeFn_toLp,
          Lp.coeFn_add F₁ F₂,
          Lp.coeFn_add ((memLp_mulBoundedRealLp b hb_meas hb_le F₁).toLp _)
            ((memLp_mulBoundedRealLp b hb_meas hb_le F₂).toLp _)] with ω h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c F ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_mulBoundedRealLp b hb_meas hb_le (c • F)).coeFn_toLp,
          (memLp_mulBoundedRealLp b hb_meas hb_le F).coeFn_toLp, Lp.coeFn_smul c F,
          Lp.coeFn_smul c ((memLp_mulBoundedRealLp b hb_meas hb_le F).toLp _)] with
          ω h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, Complex.real_smul,
          Complex.real_smul]; ring }
    C fun F ↦ by
      change ‖(memLp_mulBoundedRealLp b hb_meas hb_le F).toLp _‖ ≤ C * ‖F‖
      have hsq : ‖(memLp_mulBoundedRealLp b hb_meas hb_le F).toLp _‖ ^ 2 ≤ (C * ‖F‖) ^ 2 := by
        rw [(inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, L2.inner_def,
          ← integral_re (L2.integrable_inner _ _), mul_pow,
          (inner_self_eq_norm_sq (𝕜 := ℂ) F).symm, L2.inner_def,
          ← integral_re (L2.integrable_inner _ _), ← integral_const_mul]
        refine integral_mono_ae (L2.integrable_inner _ _).re
          ((L2.integrable_inner F F).re.const_mul _) ?_
        filter_upwards [(memLp_mulBoundedRealLp b hb_meas hb_le F).coeFn_toLp] with ω hω
        change RCLike.re ⟪((memLp_mulBoundedRealLp b hb_meas hb_le F).toLp _ : 𝕃ℂ[d]) ω,
            ((memLp_mulBoundedRealLp b hb_meas hb_le F).toLp _ : 𝕃ℂ[d]) ω⟫_ℂ ≤
          C ^ 2 * RCLike.re ⟪F ω, F ω⟫_ℂ
        rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ), hω, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by rw [abs_abs]; exact (hb_le ω).trans (le_abs_self C))) (sq_nonneg _)
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hC (norm_nonneg _))))

private theorem coeFn_mulBoundedRealLp {d : ℕ} (b : 𝔼[d] → ℝ) (hb_meas : Continuous b)
    {C : ℝ} (hb_le : ∀ ω, |b ω| ≤ C) (hC : 0 ≤ C) (F : 𝕃ℂ[d]) :
    (⇑(mulBoundedRealLp b hb_meas hb_le hC F) : 𝔼[d] → ℂ) =ᵐ[volume]
      fun ω ↦ (b ω : ℂ) * F ω := by
  change (⇑((memLp_mulBoundedRealLp b hb_meas hb_le F).toLp _) : 𝔼[d] → ℂ) =ᵐ[volume] _
  exact (memLp_mulBoundedRealLp b hb_meas hb_le F).coeFn_toLp

/-- Closed graph submodule realizing the Fourier-weighted Hilbert space $H^r(\mathbb{R}^d)$ with
exact norm `sobolevBallNorm d r`. -/
noncomputable def fourierHilbertGraph (d r : ℕ) :
    Submodule ℝ (WithLp 2 (𝕃ℝ[d, 2] × 𝕃ℂ[d])) where
  carrier := {p | (p.ofLp.2 : 𝔼[d] → ℂ) =ᵐ[volume]
    fun ω ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖ω‖ ^ (r : ℝ) : ℝ) : ℂ) *
      angularFourierLp d p.ofLp.1 ω}
  zero_mem' := by
    change (⇑(0 : 𝕃ℂ[d]) : 𝔼[d] → ℂ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure 𝔼[d])] with ω hω
    rw [hω]; simp
  add_mem' := @fun p q hp hq ↦ by
    change (⇑(p.ofLp.2 + q.ofLp.2) : 𝔼[d] → ℂ) =ᵐ[volume]
      fun ω ↦ _ * angularFourierLp d (p.ofLp.1 + q.ofLp.1) ω
    rw [angularFourierLp_add]
    filter_upwards [Lp.coeFn_add p.ofLp.2 q.ofLp.2,
      Lp.coeFn_add (angularFourierLp d p.ofLp.1) (angularFourierLp d q.ofLp.1), hp, hq] with
      ω h1 h2 hpω hqω
    rw [h1, Pi.add_apply, hpω, hqω, h2, Pi.add_apply, mul_add]
  smul_mem' := fun c p hp ↦ by
    change (⇑(c • p.ofLp.2) : 𝔼[d] → ℂ) =ᵐ[volume]
      fun ω ↦ _ * angularFourierLp d (c • p.ofLp.1) ω
    rw [angularFourierLp_smul]
    filter_upwards [Lp.coeFn_smul c p.ofLp.2, Lp.coeFn_smul c (angularFourierLp d p.ofLp.1),
      hp] with ω h1 h2 hpω
    rw [h1, Pi.smul_apply, hpω, h2, Pi.smul_apply, Complex.real_smul, Complex.real_smul]; ring

/-- Complete real Banach/Hilbert space $H^r(\mathbb{R}^d)$ equipped with `sobolevBallNorm d r`. -/
abbrev FourierHilbertSpace (d r : ℕ) : Type := ↥(fourierHilbertGraph d r)

theorem isClosed_fourierHilbertGraph (d r : ℕ) :
    IsClosed (fourierHilbertGraph d r : Set (WithLp 2 (𝕃ℝ[d, 2] × 𝕃ℂ[d]))) := by
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let b : 𝔼[d] → ℝ := fun ω ↦ (1 + ‖ω‖ ^ r)⁻¹
  let b' : 𝔼[d] → ℝ := fun ω ↦ b ω * (c * ‖ω‖ ^ r)
  have hc_nn : 0 ≤ c := by positivity
  have hb_cont : Continuous b :=
    (continuous_const.add (continuous_norm.pow r)).inv₀ fun ω ↦
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (pow_nonneg (norm_nonneg ω) r))
  have hb'_cont : Continuous b' := hb_cont.mul (continuous_const.mul (continuous_norm.pow r))
  have hb_le : ∀ ω, |b ω| ≤ 1 := fun ω ↦ by
    have hge1 : 1 ≤ 1 + ‖ω‖ ^ r := le_add_of_nonneg_right (pow_nonneg (norm_nonneg ω) r)
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hge1))]
    exact inv_le_one_of_one_le₀ hge1
  have hb'_le : ∀ ω, |b' ω| ≤ c := fun ω ↦ by
    have hle : b ω * ‖ω‖ ^ r ≤ 1 := by
      dsimp only [b]; rw [inv_mul_le_iff₀ (by positivity)]
      linarith [pow_nonneg (norm_nonneg ω) r]
    rw [abs_of_nonneg (by positivity)]; dsimp only [b']
    calc b ω * (c * ‖ω‖ ^ r) = c * (b ω * ‖ω‖ ^ r) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hle hc_nn
      _ = c := mul_one c
  let L₁ := mulBoundedRealLp b hb_cont hb_le zero_le_one
  let L₂ := mulBoundedRealLp b' hb'_cont hb'_le hc_nn
  have hcontF : Continuous (angularFourierLp d) := by
    rw [show angularFourierLp d = fun u ↦ ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) •
        MeasureTheory.Lp.bochnerPlancherelEquiv 𝔼[d] ℂ (Complex.ofRealCLM.compLp u) by
      funext u; exact angularFourierLp_def d u]
    exact ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).continuous.comp
      (Complex.ofRealCLM.compLpL 2 volume).continuous).const_smul ((2 * Real.pi) ^ ((d : ℝ) / 2))
  have heq_set : (fourierHilbertGraph d r : Set (WithLp 2 (𝕃ℝ[d, 2] × 𝕃ℂ[d]))) =
      {p | L₁ p.ofLp.2 = L₂ (angularFourierLp d p.ofLp.1)} := by
    ext p; simp only [Set.mem_ofPred_eq, Lp.ext_iff]
    have h1 := coeFn_mulBoundedRealLp b hb_cont hb_le zero_le_one p.ofLp.2
    have h2 := coeFn_mulBoundedRealLp b' hb'_cont hb'_le hc_nn (angularFourierLp d p.ofLp.1)
    change ((p.ofLp.2 : 𝔼[d] → ℂ) =ᵐ[volume] _) ↔ _
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · filter_upwards [h1, h2, hp] with ω hω1 hω2 hpω
      rw [hω1, hω2, hpω, Real.rpow_natCast]
      dsimp only [b']; simp only [Complex.ofReal_mul]; ring
    · filter_upwards [h1, h2, hp] with ω hω1 hω2 hpω
      rw [hω1, hω2] at hpω
      have hne : (b ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp only [b]; positivity)
      rw [Real.rpow_natCast]
      refine mul_left_cancel₀ hne ?_
      rw [hpω]; dsimp only [b']; simp only [Complex.ofReal_mul]; ring
  rw [heq_set]
  exact isClosed_eq
    (L₁.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 𝕃ℝ[d, 2] 𝕃ℂ[d])))
    (L₂.continuous.comp
      (hcontF.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 𝕃ℝ[d, 2] 𝕃ℂ[d]))))

local instance instCompleteSpaceFourierHilbertSpace (d r : ℕ) :
    CompleteSpace (FourierHilbertSpace d r) :=
  (isClosed_fourierHilbertGraph d r).completeSpace_coe

theorem norm_fourierHilbertSpace_eq_sobolevBallNorm {d r : ℕ} (p : FourierHilbertSpace d r) :
    ‖p‖ = sobolevBallNorm d (r : ℝ) (p.1.ofLp.1 : 𝔼[d] → ℝ) := by
  let u : 𝕃ℝ[d, 2] := p.1.ofLp.1
  let G : 𝕃ℂ[d] := p.1.ofLp.2
  have hu_lp : MemLp (u : 𝔼[d] → ℝ) 2 volume := Lp.memLp u
  have htoLp : hu_lp.toLp (u : 𝔼[d] → ℝ) = u := Lp.toLp_coeFn u hu_lp
  have hnorm_u : ‖u‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) *
      ∫ ω, ‖angularFourier (u : 𝔼[d] → ℝ) ω‖ ^ 2 := by
    rw [integral_norm_sq_angularFourier hu_lp, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])
  have hG_sq : ‖G‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) *
      ∫ ω, ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier (u : 𝔼[d] → ℝ) ω‖ ^ 2 := by
    have hL : ‖G‖ ^ 2 = ∫ ω, ‖G ω‖ ^ 2 := by
      rw [(inner_self_eq_norm_sq (𝕜 := ℂ) G).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner G G)]
      exact integral_congr_ae (.of_forall fun _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [hL, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [p.2] with ω hω
    rw [hω, angularFourier_eq_angularFourierLp hu_lp, htoLp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpi.le,
      show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
      ← Real.rpow_natCast (‖ω‖ ^ (r : ℝ)) 2, ← Real.rpow_mul (norm_nonneg ω),
      show (r : ℝ) * (2 : ℕ) = 2 * (r : ℝ) by push_cast; ring, mul_assoc]
  have hF_int : Integrable (fun ω ↦ ‖angularFourier (u : 𝔼[d] → ℝ) ω‖ ^ 2) volume :=
    (memLp_angularFourier hu_lp).norm.integrable_sq
  have hG_int : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) *
      ‖angularFourier (u : 𝔼[d] → ℝ) ω‖ ^ 2) volume := by
    have h1 : Integrable (fun ω ↦ (2 * Real.pi) ^ (d : ℝ) * ‖G ω‖ ^ 2) volume :=
      (Lp.memLp G).norm.integrable_sq.const_mul _
    have hpi : 0 < 2 * Real.pi := by positivity
    refine h1.congr ?_
    filter_upwards [p.2] with ω hω
    rw [hω, angularFourier_eq_angularFourierLp hu_lp, htoLp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpi.le,
      show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
      ← mul_assoc, ← mul_assoc, ← Real.rpow_add hpi,
      show (d : ℝ) + -(d : ℝ) = 0 by ring, Real.rpow_zero, one_mul,
      ← Real.rpow_natCast (‖ω‖ ^ (r : ℝ)) 2, ← Real.rpow_mul (norm_nonneg ω),
      show (r : ℝ) * (2 : ℕ) = 2 * (r : ℝ) by push_cast; ring]
  have hsq : ‖p‖ ^ 2 = (sobolevBallNorm d (r : ℝ) (u : 𝔼[d] → ℝ)) ^ 2 := by
    change ‖p.1‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u‖ ^ 2 + ‖G‖ ^ 2 = _
    rw [hnorm_u, hG_sq, ← mul_add, ← integral_add hF_int hG_int, sobolevBallNorm_def,
      Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by simp only; ring)
  exact (Real.sqrt_sq (norm_nonneg p)).symm.trans
    ((congrArg Real.sqrt hsq).trans (Real.sqrt_sq (sobolevBallNorm_nonneg d r _)))

theorem mem_fourierHilbertGraph_of_integrable {d r : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume)
    (hint : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2) volume) :
    ∃ p : FourierHilbertSpace d r, (p.1.ofLp.1 : 𝔼[d] → ℝ) =ᵐ[volume] f := by
  let u : 𝕃ℝ[d, 2] := hf.toLp f
  let g : 𝔼[d] → ℂ := fun ω ↦
    (((2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖ω‖ ^ (r : ℝ) : ℝ) : ℂ) * angularFourierLp d u ω
  have hg_meas : AEStronglyMeasurable g volume := by
    have hc : Continuous fun ω : 𝔼[d] ↦
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖ω‖ ^ r : ℝ) : ℂ) := by fun_prop
    refine (hc.aestronglyMeasurable.congr (.of_forall fun ω ↦ ?_)).mul
      (Lp.memLp (angularFourierLp d u)).aestronglyMeasurable
    dsimp only; rw [Real.rpow_natCast]
  have hg_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) volume := by
    have h1 : Integrable (fun ω ↦ (2 * Real.pi) ^ (-(d : ℝ)) *
        (‖ω‖ ^ (2 * (r : ℝ)) * ‖angularFourier f ω‖ ^ 2)) volume := hint.const_mul _
    have hpi : 0 < 2 * Real.pi := by positivity
    refine h1.congr (.of_forall fun ω ↦ ?_)
    dsimp only [g, u]
    rw [← angularFourier_eq_angularFourierLp hf, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpi.le,
      show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
      ← Real.rpow_natCast (‖ω‖ ^ (r : ℝ)) 2, ← Real.rpow_mul (norm_nonneg ω),
      show (r : ℝ) * (2 : ℕ) = 2 * (r : ℝ) by push_cast; ring, mul_assoc]
  have hg₂ : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq
  exact ⟨⟨WithLp.toLp 2 (u, hg₂.toLp g), hg₂.coeFn_toLp⟩, hf.coeFn_toLp⟩

private theorem existsUnique_wkp_of_fourierHilbertSpace {d r : ℕ} (p : FourierHilbertSpace d r) :
    ∃! w : TauCeti.Wkp (volume : Measure 𝔼[d]) ⊤ 2 r,
      (TauCeti.Wkp.value r w : 𝔼[d] → ℝ) =ᵐ[volume] (p.1.ofLp.1 : 𝔼[d] → ℝ) := by
  let u : 𝕃ℝ[d, 2] := p.1.ofLp.1
  let G : 𝕃ℂ[d] := p.1.ofLp.2
  have hu_lp : MemLp (u : 𝔼[d] → ℝ) 2 volume := Lp.memLp u
  have htoLp : hu_lp.toLp (u : 𝔼[d] → ℝ) = u := Lp.toLp_coeFn u hu_lp
  have hint : Integrable (fun ω ↦ ‖ω‖ ^ (2 * (r : ℝ)) *
      ‖angularFourier (u : 𝔼[d] → ℝ) ω‖ ^ 2) volume := by
    have h1 : Integrable (fun ω ↦ (2 * Real.pi) ^ (d : ℝ) * ‖G ω‖ ^ 2) volume :=
      (Lp.memLp G).norm.integrable_sq.const_mul _
    have hpi : 0 < 2 * Real.pi := by positivity
    refine h1.congr ?_
    filter_upwards [p.2] with ω hω
    rw [hω, angularFourier_eq_angularFourierLp hu_lp, htoLp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpi.le,
      show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
      ← mul_assoc, ← mul_assoc, ← Real.rpow_add hpi,
      show (d : ℝ) + -(d : ℝ) = 0 by ring, Real.rpow_zero, one_mul,
      ← Real.rpow_natCast (‖ω‖ ^ (r : ℝ)) 2, ← Real.rpow_mul (norm_nonneg ω),
      show (r : ℝ) * (2 : ℕ) = 2 * (r : ℝ) by push_cast; ring]
  have hsob := hasWeakMultiDerivLp_of_integrable_norm_pow_mul_angularFourier_sq hu_lp hint
  obtain ⟨w, hw⟩ := (hasWeakMultiDerivLp_iff_exists_wkp (by norm_num : (1 : ℝ≥0∞) < 2)
    ENNReal.ofNat_ne_top r).mp hsob
  refine ⟨w, hw, fun w' hw' ↦ TauCeti.Wkp.ext r (Lp.ext_iff.mpr ?_)⟩
  exact ae_restrict_of_ae (hw'.trans hw.symm)

/-- Canonical linear embedding of `FourierHilbertSpace d r` into `TauCeti.Wkp volume ⊤ 2 r`. -/
noncomputable def fourierHilbertToWkp (d r : ℕ) :
    FourierHilbertSpace d r →ₗ[ℝ] TauCeti.Wkp (volume : Measure 𝔼[d]) ⊤ 2 r where
  toFun p := (existsUnique_wkp_of_fourierHilbertSpace p).choose
  map_add' p q := by
    have hp := (existsUnique_wkp_of_fourierHilbertSpace p).choose_spec.1
    have hq := (existsUnique_wkp_of_fourierHilbertSpace q).choose_spec.1
    have hpq := (existsUnique_wkp_of_fourierHilbertSpace (p + q)).choose_spec.1
    refine TauCeti.Wkp.ext r (Lp.ext_iff.mpr ?_)
    rw [TauCeti.Wkp.value_add]
    filter_upwards [ae_restrict_of_ae hpq,
      ae_restrict_of_ae (Lp.coeFn_add p.1.ofLp.1 q.1.ofLp.1),
      Lp.coeFn_add (TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace p).choose)
        (TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace q).choose),
      ae_restrict_of_ae hp, ae_restrict_of_ae hq] with x hx1 hx2 hx3 hxp hxq
    have hx3' : (TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace p).choose +
        TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace q).choose) x =
        TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace p).choose x +
          TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace q).choose x := hx3
    rw [hx1]; change (p.1.ofLp.1 + q.1.ofLp.1) x = _; rw [hx2, Pi.add_apply, hx3', hxp, hxq]
  map_smul' c p := by
    have hp := (existsUnique_wkp_of_fourierHilbertSpace p).choose_spec.1
    have hcp := (existsUnique_wkp_of_fourierHilbertSpace (c • p)).choose_spec.1
    refine TauCeti.Wkp.ext r (Lp.ext_iff.mpr ?_)
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    filter_upwards [ae_restrict_of_ae hcp, ae_restrict_of_ae (Lp.coeFn_smul c p.1.ofLp.1),
      Lp.coeFn_smul c (TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace p).choose),
      ae_restrict_of_ae hp] with x hx1 hx2 hx3 hxp
    have hx3' : (c • TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace p).choose) x =
        c * TauCeti.Wkp.value r (existsUnique_wkp_of_fourierHilbertSpace p).choose x := hx3
    rw [hx1]; change (c • p.1.ofLp.1) x = _; rw [hx2, Pi.smul_apply, smul_eq_mul, hx3', hxp]

theorem value_fourierHilbertToWkp_ae_eq {d r : ℕ} (p : FourierHilbertSpace d r) :
    (TauCeti.Wkp.value r (fourierHilbertToWkp d r p) : 𝔼[d] → ℝ) =ᵐ[volume]
      (p.1.ofLp.1 : 𝔼[d] → ℝ) :=
  (existsUnique_wkp_of_fourierHilbertSpace p).choose_spec.1

theorem continuous_fourierHilbertToWkp (d r : ℕ) : Continuous (fourierHilbertToWkp d r) := by
  refine LinearMap.continuous_of_seq_closed_graph (fourierHilbertToWkp d r) fun u p w hu hw ↦ ?_
  let μTop : Measure 𝔼[d] :=
    (volume : Measure 𝔼[d]).restrict ((⊤ : TopologicalSpace.Opens 𝔼[d]) : Set 𝔼[d])
  have hvol : μTop = volume := by simp [μTop]
  let castLp : Lp ℝ 2 μTop ≃ₗᵢ[ℝ] 𝕃ℝ[d, 2] :=
    @Eq.ndrec (Measure 𝔼[d]) μTop (fun ν ↦ Lp ℝ 2 μTop ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
      (LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μTop)) volume hvol
  have hcast : ∀ {ν₁ ν₂ : Measure 𝔼[d]} (h : ν₁ = ν₂) (v : Lp ℝ 2 ν₁),
      (⇑(@Eq.ndrec (Measure 𝔼[d]) ν₁ (fun ν ↦ Lp ℝ 2 ν₁ ≃ₗᵢ[ℝ] Lp ℝ 2 ν)
        (LinearIsometryEquiv.refl ℝ (Lp ℝ 2 ν₁)) ν₂ h v) : 𝔼[d] → ℝ) = (v : 𝔼[d] → ℝ) := by
    rintro ν₁ _ rfl v; rfl
  have hval_eq : ∀ n, castLp (TauCeti.Wkp.value r (fourierHilbertToWkp d r (u n))) =
      (u n).1.ofLp.1 := fun n ↦ by
    apply Lp.ext_iff.mpr
    rw [hcast hvol]
    exact value_fourierHilbertToWkp_ae_eq (u n)
  have h1 : Tendsto (fun n ↦ castLp (TauCeti.Wkp.valueL r (fourierHilbertToWkp d r (u n))))
      atTop (𝓝 (castLp (TauCeti.Wkp.valueL r w))) :=
    (castLp.continuous.comp (TauCeti.Wkp.valueL r).continuous).continuousAt.tendsto.comp hw
  have h2 : Tendsto (fun n ↦ (u n).1.ofLp.1) atTop (𝓝 p.1.ofLp.1) :=
    ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 𝕃ℝ[d, 2] 𝕃ℂ[d])).comp
      continuous_subtype_val).continuousAt.tendsto.comp hu
  simp only [TauCeti.Wkp.valueL_apply, hval_eq] at h1
  have heq : castLp (TauCeti.Wkp.value r w) = p.1.ofLp.1 := tendsto_nhds_unique h1 h2
  refine TauCeti.Wkp.ext r (Lp.ext_iff.mpr ?_)
  refine ae_restrict_of_ae ?_
  rw [← hcast hvol (TauCeti.Wkp.value r w), heq]
  exact (value_fourierHilbertToWkp_ae_eq p).symm

/-- Bounded Banach space embedding of `FourierHilbertSpace d r` (equipped with `sobolevBallNorm`)
into `TauCeti.Wkp volume ⊤ 2 r`. -/
theorem isBanachEmbedded_fourierHilbertToWkp (d r : ℕ) :
    IsBanachEmbedded (fourierHilbertToWkp d r) := by
  let L : FourierHilbertSpace d r →L[ℝ] TauCeti.Wkp (volume : Measure 𝔼[d]) ⊤ 2 r :=
    { fourierHilbertToWkp d r with cont := continuous_fourierHilbertToWkp d r }
  rw [isBanachEmbedded_iff]
  refine ⟨max 1 ‖L‖, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun p ↦ ?_⟩
  exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_right (le_max_right 1 ‖L‖) (norm_nonneg p))

/-- Linear subspace of `FourierHilbertSpace d r` consisting of elements with integrable angular
Fourier transform (corresponding to $\mathrm{span}_{\mathbb{R}}(\mathcal{B}_{2r, 2})$). -/
noncomputable def sobolevBallSubmodule (d r : ℕ) : Submodule ℝ (FourierHilbertSpace d r) where
  carrier := {p | Integrable (angularFourier (p.1.ofLp.1 : 𝔼[d] → ℝ)) volume}
  zero_mem' := by
    have hlp : MemLp ((0 : 𝕃ℝ[d, 2]) : 𝔼[d] → ℝ) 2 volume := Lp.memLp 0
    have h0 : angularFourier ((0 : 𝕃ℝ[d, 2]) : 𝔼[d] → ℝ) = (⇑(0 : 𝕃ℂ[d]) : 𝔼[d] → ℂ) := by
      rw [angularFourier_eq_angularFourierLp hlp, Lp.toLp_coeFn 0 hlp, angularFourierLp_zero]
    change Integrable (angularFourier ((0 : 𝕃ℝ[d, 2]) : 𝔼[d] → ℝ)) volume
    rw [h0]
    exact (integrable_zero _ _ _).congr (Lp.coeFn_zero ℂ 2 (volume : Measure 𝔼[d])).symm
  add_mem' := @fun p q hp hq ↦ by
    have h1 := Lp.memLp p.1.ofLp.1
    have h2 := Lp.memLp q.1.ofLp.1
    have hcongr := angularFourier_congr_ae (Lp.coeFn_add p.1.ofLp.1 q.1.ofLp.1)
    change Integrable (angularFourier (⇑(p.1.ofLp.1 + q.1.ofLp.1))) volume
    rw [hcongr]
    exact (hp.add hq).congr (angularFourier_add_ae h1 h2).symm
  smul_mem' := fun c p hp ↦ by
    have h1 := Lp.memLp p.1.ofLp.1
    have hcongr := angularFourier_congr_ae (Lp.coeFn_smul c p.1.ofLp.1)
    change Integrable (angularFourier (⇑(c • p.1.ofLp.1))) volume
    rw [hcongr]
    exact (hp.smul (c : ℂ)).congr (by
      filter_upwards [angularFourier_smul_ae h1 c] with ω hω
      change ((c : ℂ) * angularFourier _ ω) = _
      rw [hω]; simp [Complex.real_smul])

@[simp, grind =] theorem mem_sobolevBallSubmodule_iff {d r : ℕ} {p : FourierHilbertSpace d r} :
    p ∈ sobolevBallSubmodule d r ↔
      Integrable (angularFourier (p.1.ofLp.1 : 𝔼[d] → ℝ)) volume :=
  Iff.rfl

/-- Restricted linear embedding of `sobolevBallSubmodule d r` into `TauCeti.Wkp volume ⊤ 2 r`. -/
noncomputable def sobolevBallToWkp (d r : ℕ) :
    ↥(sobolevBallSubmodule d r) →ₗ[ℝ] TauCeti.Wkp (volume : Measure 𝔼[d]) ⊤ 2 r :=
  (fourierHilbertToWkp d r).comp (sobolevBallSubmodule d r).subtype

theorem sobolevBallToWkp_def (d r : ℕ) :
    sobolevBallToWkp d r = (fourierHilbertToWkp d r).comp (sobolevBallSubmodule d r).subtype := by
  rfl

@[simp, grind =] theorem sobolevBallToWkp_apply {d r : ℕ} (q : ↥(sobolevBallSubmodule d r)) :
    sobolevBallToWkp d r q = fourierHilbertToWkp d r q.1 := by
  rfl

theorem isBanachEmbedded_sobolevBallToWkp (d r : ℕ) :
    IsBanachEmbedded (sobolevBallToWkp d r) := by
  obtain ⟨C, hC, hbound⟩ := isBanachEmbedded_iff.mp (isBanachEmbedded_fourierHilbertToWkp d r)
  exact isBanachEmbedded_iff.mpr ⟨C, hC, fun q ↦ hbound q.1⟩

end Papers.arxiv_2301_04605


