module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v1), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2307_10888.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Variance

/-!
# Two-Dimensional Unknown Linear-Drift Tests (`arXiv:2307.10888v1`, Section 3.3)

Formalization under standard Lean axioms of Section 3.3 of `arXiv:2307.10888v1`:

* Variational optimality and exact Gaussian distribution of the mean-square drift estimator
  `mseDriftEst2D` on the first `nₑ` increments.
* Exact marginal Gaussian law of the second-subsample increments `estCenteredIncr2D` with
  variance `σ_l² * (1 + estLeverage2D f nₑ Δ r j l)`.
* Exact formula for the unconditional expectation of `estPairDetSq2D`, showing
  `E[estPairDetSq2D] ≥ 2 σ₁² σ₂²` (and strictly `>` whenever `σ₁, σ₂ ≠ 0` and any leverage is
  positive).
* Explicit finite-sample counterexample (`nₑ = 3, n = 1000, Δ = 1, α = 1/20, f = (1, 1), θ = 0,
  σ₁ = σ₂ = 1`) showing `P(testEst2DReject) > 1/20`.

## Main declarations

* `Papers.«arxiv-2307.10888».mseObjective1D_mseDriftEst2D_le`, `hasLaw_mseDriftEst2D`.
* `Papers.«arxiv-2307.10888».estLeverage2D_nonneg`, `hasLaw_estCenteredIncr2D`.
* `Papers.«arxiv-2307.10888».integral_estPairDetSq2D_ge`, `integral_estPairDetSq2D_gt`,
  `exists_testEst2DReject_typeI_gt_alpha`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v1`): Section 3.3 (L762–L826).

## Formalization notes

* On L797, variance inflation `1 + h_{ij,l}` increases (rather than decreases by `1 - h_{ii,l}`)
  the expectation of `estPairDetSq2D` (`integral_estPairDetSq2D_gt`).
* In `thm:2d_test_unknown drift` (L807–L824), the unadjusted threshold `thresholdEst2D` does not
  bound the finite-sample Type I error by `α` under the standing assumptions
  (`exists_testEst2DReject_typeI_gt_alpha`), whereas the Type II error bound (`L816–823`) holds
  and is proved in `TwoDimUnknownDriftPower.lean` (`measureReal_not_testEst2DReject_le_beta`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2307_10888

/-! ### Private Brownian and Gaussian linear-combination helpers -/

section Helpers

private def σCoordU (σ₁ σ₂ : ℝ) : Fin 2 → ℝ := ![σ₁, σ₂]

@[simp]
private lemma σCoordU_zero (σ₁ σ₂ : ℝ) : σCoordU σ₁ σ₂ 0 = σ₁ := rfl

@[simp]
private lemma σCoordU_one (σ₁ σ₂ : ℝ) : σCoordU σ₁ σ₂ 1 = σ₂ := rfl

private lemma isTimeDriftSDE1D_coord {Ω : Type*}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W) (l : Fin 2) :
    IsTimeDriftSDE1D (fun t ω ↦ X t ω l) (fun ω ↦ x₀ ω l) (fun s ↦ b s l)
      (σCoordU σ₁ σ₂ l) (fun t ω ↦ W t ω l) := by
  fin_cases l
  · simpa using hX.coord_zero
  · simpa using hX.coord_one

private lemma normIncr_coord_eq {Ω : Type*}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : Fin 2 → ℝ} {σ₁ σ₂ : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (N : ℕ) (k : Fin N) (l : Fin 2) (ω : Ω) :
    normIncr1D (fun t ω ↦ X t ω l) Δ k ω =
      θ l * (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l) / √(Δ : ℝ) +
        σCoordU σ₁ σ₂ l *
          TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
            (uniformGrid Δ N) ω k := by
  have h1d := isTimeDriftSDE1D_coord hX l
  have hs0 : 0 ≤ (k.1 : ℝ) * (Δ : ℝ) := by positivity
  have hst : (k.1 : ℝ) * (Δ : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
    gcongr; exact_mod_cast Nat.le_succ k.1
  have hincr := h1d.increment_eq hs0 hst ω
  have hnn_s : ((k.1 : ℝ) * (Δ : ℝ)).toNNReal = uniformGrid Δ N k.castSucc := by
    ext; rw [Real.coe_toNNReal _ hs0, uniformGrid_apply]; simp
  have hnn_t : (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)).toNNReal = uniformGrid Δ N k.succ := by
    ext; rw [Real.coe_toNNReal _ (hs0.trans hst), uniformGrid_apply]; simp
  have hdiff : (uniformGrid Δ N k.succ : ℝ) - (uniformGrid Δ N k.castSucc : ℝ) = (Δ : ℝ) := by
    simp only [uniformGrid_apply, Fin.val_succ, Fin.val_castSucc, NNReal.coe_mul,
      NNReal.coe_natCast]
    push_cast; ring
  rw [hnn_s, hnn_t] at hincr
  have hint_const : ∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
      θ l * f s l =
      θ l * ∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l :=
    intervalIntegral.integral_const_mul _ _
  rw [normIncr1D_apply, TauCeti.normalizedBrownianIncrements_apply, hdiff, hincr,
    show (fun s ↦ (WithLp.toLp 2 fun j : Fin 2 ↦ θ j * f s j) l) = fun s ↦ θ l * f s l from rfl,
    hint_const, add_div, mul_div_assoc, mul_div_assoc]

private lemma measurable_norm_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hW : IsStandardBrownianVec W P) (Δ : ℝ≥0)
    (N : ℕ) (l : Fin 2) :
    Measurable (TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
      (uniformGrid Δ N)) :=
  TauCeti.measurable_normalizedBrownianIncrements fun s ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).measurable.comp
      (hW.measurable_eval (uniformGrid Δ N s))

private lemma hasLaw_norm_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hW : IsStandardBrownianVec W P)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (N : ℕ) (l : Fin 2) (k : Fin N) :
    HasLaw (fun ω ↦ TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
      (uniformGrid Δ N) ω k) (gaussianReal 0 1) P :=
  ⟨(measurable_pi_apply k).comp (measurable_norm_coord hW Δ N l) |>.aemeasurable, by
    have hlaw := (hW.coord_preBrownian l).hasLaw_normalizedBrownianIncrements
      (uniformGrid_strictMono hΔ N)
    exact ((measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) k).comp
      (hlaw.measurePreserving (measurable_norm_coord hW Δ N l))).map_eq⟩

private lemma iIndepFun_norm_coord_and_l {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hW : IsStandardBrownianVec W P)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (N : ℕ) :
    iIndepFun (fun (p : Fin 2 × Fin N) ω ↦
      TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω p.1)
        (uniformGrid Δ N) ω p.2) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Y : Fin 2 → Fin N → Ω → ℝ := fun l k ω ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l) (uniformGrid Δ N) ω k
  have hY_meas : ∀ l k, Measurable (Y l k) := fun l k ↦
    (measurable_pi_apply k).comp (measurable_norm_coord hW Δ N l)
  let G : Fin 2 → (ℝ≥0 → ℝ) → (Fin N → ℝ) := fun _ g k ↦
    (g (uniformGrid Δ N k.succ) - g (uniformGrid Δ N k.castSucc)) /
      √((uniformGrid Δ N k.succ : ℝ) - (uniformGrid Δ N k.castSucc : ℝ))
  have hG_meas : ∀ l : Fin 2, Measurable (G l) := fun _ ↦
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply (uniformGrid Δ N k.succ)).sub
        (measurable_pi_apply (uniformGrid Δ N k.castSucc))).div_const _
  have h1 : iIndepFun (fun l ω k ↦ Y l k ω) P :=
    (hW.coord_indep.comp G hG_meas).congr fun l ↦ Filter.Eventually.of_forall fun ω ↦ by
      ext k; simp [Y, G, TauCeti.normalizedBrownianIncrements_apply]
  have h2 : ∀ l : Fin 2, iIndepFun (Y l) P := fun l ↦ by
    have hlaw : HasLaw (fun ω k ↦ Y l k ω) (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P :=
      (hW.coord_preBrownian l).hasLaw_normalizedBrownianIncrements (uniformGrid_strictMono hΔ N)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hY_meas l k).aemeasurable).mpr ?_
    rw [hlaw.map_eq]
    congr 1; funext k; exact (hasLaw_norm_coord hW hΔ N l k).map_eq.symm
  exact iIndepFun_uncurry' hY_meas h1 h2

private lemma hasLaw_linearComb_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ι → Ω → ℝ}
    (hZ_ind : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i : ι, a i * Z i ω)
      (gaussianReal 0 ⟨∑ i : ι, a i ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) P := by
  have hmeas : ∀ i : ι, AEMeasurable (fun ω ↦ a i * Z i ω) P := fun i ↦
    (hZ_law i).aemeasurable.const_mul (a i)
  have hind : iIndepFun (fun i ω ↦ a i * Z i ω) P :=
    hZ_ind.comp (fun i x ↦ a i * x) fun i ↦ measurable_const_mul (a i)
  let vᵢ : ι → ℝ≥0 := fun i ↦ ⟨a i ^ 2, sq_nonneg _⟩
  have hlaw_i : ∀ i : ι, HasLaw (fun ω ↦ a i * Z i ω) (gaussianReal 0 (vᵢ i)) P := fun i ↦ by
    have h := gaussianReal_const_mul (hZ_law i) (a i)
    rwa [mul_zero, mul_one] at h
  have hsum_aem : AEMeasurable (fun ω ↦ ∑ i : ι, a i * Z i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas i
  let v : ℝ≥0 := ⟨∑ i : ι, a i ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  refine ⟨hsum_aem, Measure.ext_of_charFun (μ := P.map (fun ω ↦ ∑ i : ι, a i * Z i ω))
    (ν := gaussianReal 0 v) (funext fun t ↦ ?_)⟩
  have hcf := congrFun (hind.charFun_map_fun_sum_eq_prod hmeas) t
  rw [hcf, Finset.prod_apply]
  have hmap_i : ∀ i : ι, P.map (fun ω ↦ a i * Z i ω) = gaussianReal 0 (vᵢ i) := fun i ↦
    (hlaw_i i).map_eq
  simp_rw [hmap_i, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hv_sum : (∑ i : ι, ((vᵢ i : ℝ≥0) : ℂ)) = ((v : ℝ≥0) : ℂ) := by
    rw [← Complex.ofReal_sum]
    congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, hv_sum]

private lemma mseDriftEst2D_sub_theta_eq {Ω : Type*}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : Fin 2 → ℝ} {σ₁ σ₂ : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (nₑ : ℕ) (l : Fin 2)
    (hD : ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
      f s l) ^ 2 ≠ 0) (N : ℕ) (hN : nₑ ≤ N) (ω : Ω) :
    mseDriftEst2D X f nₑ Δ l ω - θ l =
      (√(Δ : ℝ) * σCoordU σ₁ σ₂ l /
        ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
          f s l) ^ 2) *
      ∑ k : Fin nₑ,
        (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l) *
          TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
            (uniformGrid Δ N) ω ⟨k.1, by omega⟩ := by
  let I : Fin nₑ → ℝ := fun k ↦
    ∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l
  let Z : Fin nₑ → ℝ := fun k ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
      (uniformGrid Δ N) ω ⟨k.1, by omega⟩
  have hsqrt_pos : 0 < √(Δ : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hΔ)
  have hincr_k : ∀ k : Fin nₑ,
      X (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)) ω l - X ((k.1 : ℝ) * (Δ : ℝ)) ω l =
        θ l * I k + √(Δ : ℝ) * σCoordU σ₁ σ₂ l * Z k := fun k ↦ by
    have hn := normIncr_coord_eq hX hΔ N ⟨k.1, by omega⟩ l ω
    rw [normIncr1D_apply] at hn
    have hmul := congrArg (√(Δ : ℝ) * ·) hn
    simp only [mul_add, mul_div_cancel₀ _ hsqrt_pos.ne'] at hmul
    rw [hmul]; dsimp only [I, Z]; ring
  rw [mseDriftEst2D_apply, mseDriftEst1D_apply]
  have hnum : ∑ k : Fin nₑ,
      (X (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)) ω l - X ((k.1 : ℝ) * (Δ : ℝ)) ω l) * I k =
      θ l * (∑ k : Fin nₑ, I k ^ 2) +
        (√(Δ : ℝ) * σCoordU σ₁ σ₂ l) * ∑ k : Fin nₑ, I k * Z k := by
    simp_rw [hincr_k, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> ring
  change (∑ k : Fin nₑ,
      (X (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)) ω l - X ((k.1 : ℝ) * (Δ : ℝ)) ω l) * I k) /
      (∑ k : Fin nₑ, I k ^ 2) - θ l = _
  rw [hnum, add_div, mul_div_cancel_right₀ _ hD]
  dsimp only [I, Z]; ring

end Helpers

/-! ### Drift estimator optimality and Gaussian law (Section 3.3, L770–780) -/

section DriftEstimator2D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
  {f : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : Fin 2 → ℝ} {σ₁ σ₂ : ℝ}
  {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}

omit [MeasurableSpace Ω] in
/-- Variational optimality of `mseDriftEst2D`: for each coordinate `l : Fin 2`,
`mseDriftEst2D X f nₑ Δ l ω` minimizes the mean-square objective `mseObjective1D` whenever the
drift energy denominator is nonzero. -/
theorem mseObjective1D_mseDriftEst2D_le (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ) (l : Fin 2)
    (hD : ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * Δ)..(((k.1 + 1 : ℕ) : ℝ) * Δ), f s l) ^ 2 ≠ 0)
    (ω : Ω) (θ' : ℝ) :
    mseObjective1D (fun t ω ↦ X t ω l) (fun s ↦ f s l) nₑ Δ ω (mseDriftEst2D X f nₑ Δ l ω) ≤
      mseObjective1D (fun t ω ↦ X t ω l) (fun s ↦ f s l) nₑ Δ ω θ' := by
  let I : Fin nₑ → ℝ := fun k ↦ ∫ s in ((k.1 : ℝ) * Δ)..(((k.1 + 1 : ℕ) : ℝ) * Δ), f s l
  let Y : Fin nₑ → ℝ := fun k ↦
    X (((k.1 + 1 : ℕ) : ℝ) * Δ) ω l - X ((k.1 : ℝ) * Δ) ω l
  let θhat : ℝ := mseDriftEst2D X f nₑ Δ l ω
  have hθ : θhat * ∑ k : Fin nₑ, I k ^ 2 = ∑ k : Fin nₑ, Y k * I k := by
    simp only [θhat, mseDriftEst2D_apply, mseDriftEst1D_apply, I, Y]
    exact div_mul_cancel₀ _ hD
  have hdiff : mseObjective1D (fun t ω ↦ X t ω l) (fun s ↦ f s l) nₑ Δ ω θ' -
      mseObjective1D (fun t ω ↦ X t ω l) (fun s ↦ f s l) nₑ Δ ω θhat =
      (θ' - θhat) ^ 2 * ∑ k : Fin nₑ, I k ^ 2 := by
    simp only [mseObjective1D_apply]
    change ∑ k : Fin nₑ, (Y k - θ' * I k) ^ 2 - ∑ k : Fin nₑ, (Y k - θhat * I k) ^ 2 = _
    have hpt : ∀ k : Fin nₑ, (Y k - θ' * I k) ^ 2 - (Y k - θhat * I k) ^ 2 =
        (θ' - θhat) ^ 2 * I k ^ 2 - 2 * (θ' - θhat) * (Y k * I k - θhat * I k ^ 2) := fun k ↦ by
      ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hzero : ∑ k : Fin nₑ, (Y k * I k - θhat * I k ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
    rw [hzero, mul_zero, sub_zero]
  have hnn : 0 ≤ (θ' - θhat) ^ 2 * ∑ k : Fin nₑ, I k ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Gaussian distribution of `mseDriftEst2D` (Section 3.3, L776)**: under the linear-drift
2D SDE `b_s = (θ₀ f_{s,0}, θ₁ f_{s,1})` with nonzero first-subsample drift energy `D_l ≠ 0`,
`mseDriftEst2D X f nₑ Δ l ~ N(θ l, Δ σ_l² / D_l)`. -/
theorem hasLaw_mseDriftEst2D
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (nₑ : ℕ) (l : Fin 2)
    (hD : ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
      f s l) ^ 2 ≠ 0) :
    HasLaw (mseDriftEst2D X f nₑ Δ l)
      (gaussianReal (θ l)
        ⟨(Δ : ℝ) * (if l = 0 then σ₁ else σ₂) ^ 2 /
          ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
            f s l) ^ 2,
          div_nonneg (mul_nonneg Δ.coe_nonneg (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let I : Fin nₑ → ℝ := fun k ↦
    ∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l
  let D : ℝ := ∑ k : Fin nₑ, I k ^ 2
  let σl : ℝ := if l = 0 then σ₁ else σ₂
  have hσl : σCoordU σ₁ σ₂ l = σl := by fin_cases l <;> rfl
  let Z : Fin nₑ → Ω → ℝ := fun k ω ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l) (uniformGrid Δ nₑ) ω k
  have hZ_ind : iIndepFun Z P :=
    (iIndepFun_norm_coord_and_l hW hΔ nₑ).precomp (g := fun k : Fin nₑ ↦ (l, k))
      fun a b h ↦ (Prod.ext_iff.mp h).2
  have hZ_law : ∀ k : Fin nₑ, HasLaw (Z k) (gaussianReal 0 1) P := fun k ↦
    hasLaw_norm_coord hW hΔ nₑ l k
  let a : Fin nₑ → ℝ := fun k ↦ (√(Δ : ℝ) * σl / D) * I k
  have hcomb := hasLaw_linearComb_stdGaussian hZ_ind hZ_law a
  have hshift := gaussianReal_add_const hcomb (θ l)
  have hvar : (⟨∑ k : Fin nₑ, a k ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ : ℝ≥0) =
      ⟨(Δ : ℝ) * σl ^ 2 / D, div_nonneg (mul_nonneg Δ.coe_nonneg (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩ := by
    ext; simp only [a, mul_pow, ← Finset.mul_sum]
    change (√(Δ : ℝ) * σl / D) ^ 2 * D = (Δ : ℝ) * σl ^ 2 / D
    rw [div_pow, mul_pow, Real.sq_sqrt Δ.coe_nonneg]
    field_simp [hD]
  rw [zero_add, hvar] at hshift
  refine hshift.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsub := mseDriftEst2D_sub_theta_eq hX hΔ nₑ l hD nₑ le_rfl ω
  rw [hσl] at hsub
  simp only [a, Finset.mul_sum] at hsub ⊢
  change mseDriftEst2D X f nₑ (↑Δ) l ω = (∑ k : Fin nₑ, √(Δ : ℝ) * σl / D * I k * Z k ω) + θ l
  have hsum_eq : ∑ k : Fin nₑ, √(Δ : ℝ) * σl / D * I k * Z k ω =
      ∑ k : Fin nₑ, √(Δ : ℝ) * σl / D * (I k * Z k ω) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]; linarith

end DriftEstimator2D

/-! ### Second-subsample increment law & expectation of `estPairDetSq2D` (L788–797) -/

section SecondSubsample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
  {f : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : Fin 2 → ℝ} {σ₁ σ₂ : ℝ}
  {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}

omit [MeasurableSpace Ω] in
private lemma estCenteredIncr2D_eq_linearComb
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (nₑ r : ℕ) (j l : Fin 2)
    (hD : ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
      f s l) ^ 2 ≠ 0) (N : ℕ) (hN : nₑ + 1 + 2 * r + j.1 < N) (ω : Ω) :
    estCenteredIncr2D X f nₑ Δ r j l ω =
      σCoordU σ₁ σ₂ l *
        (TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
            (uniformGrid Δ N) ω ⟨nₑ + 1 + 2 * r + j.1, hN⟩ -
          ((∫ s in (((nₑ + 1 + 2 * r + j.1 : ℕ) : ℝ) * (Δ : ℝ))..
              ((((nₑ + 1 + 2 * r + j.1 : ℕ) + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l) /
            ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
              f s l) ^ 2) *
          ∑ k : Fin nₑ,
            (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l) *
              TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
                (uniformGrid Δ N) ω ⟨k.1, by omega⟩) := by
  have hsqrt_pos : 0 < √(Δ : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hΔ)
  have hnorm := normIncr_coord_eq hX hΔ N ⟨nₑ + 1 + 2 * r + j.1, hN⟩ l ω
  have hest := mseDriftEst2D_sub_theta_eq hX hΔ nₑ l hD N (by omega) ω
  rw [estCenteredIncr2D_apply, hnorm]
  have hθ_sub : mseDriftEst2D X f nₑ Δ l ω = θ l + (mseDriftEst2D X f nₑ Δ l ω - θ l) := by ring
  rw [hθ_sub, hest]
  field_simp [hsqrt_pos.ne']
  ring

/-- The second-subsample leverage `estLeverage2D f nₑ Δ r j l` is non-negative. -/
theorem estLeverage2D_nonneg (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ)
    (r : ℕ) (j l : Fin 2) : 0 ≤ estLeverage2D f nₑ Δ r j l := by
  rw [estLeverage2D_apply]
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Marginal Gaussian law of `estCenteredIncr2D` (Section 3.3, L788–790)**:
each second-subsample estimated increment `estCenteredIncr2D X f nₑ Δ r j l` is centered Gaussian
with variance `σ_l² * (1 + estLeverage2D f nₑ Δ r j l)`. Note that the printed equation at L785
reverses the upper/lower integration limits and L787 prints `f_{s,1}` instead of `f_{s,l}`;
the canonical definition in `Defs.lean` uses the intended forward interval and coordinate `l`. -/
theorem hasLaw_estCenteredIncr2D
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (nₑ r : ℕ) (j l : Fin 2)
    (hD : ∑ k : Fin nₑ, (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)),
      f s l) ^ 2 ≠ 0) :
    HasLaw (estCenteredIncr2D X f nₑ Δ r j l)
      (gaussianReal 0
        ⟨(if l = 0 then σ₁ else σ₂) ^ 2 * (1 + estLeverage2D f nₑ Δ r j l),
          mul_nonneg (sq_nonneg _)
            (add_nonneg zero_le_one (estLeverage2D_nonneg f nₑ Δ r j l))⟩) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let N : ℕ := nₑ + 1 + 2 * r + j.1 + 1
  let I : Fin nₑ → ℝ := fun k ↦
    ∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l
  let J : ℝ := ∫ s in (((nₑ + 1 + 2 * r + j.1 : ℕ) : ℝ) * (Δ : ℝ))..
    ((((nₑ + 1 + 2 * r + j.1 : ℕ) + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l
  let D : ℝ := ∑ k : Fin nₑ, I k ^ 2
  let σl : ℝ := if l = 0 then σ₁ else σ₂
  have hσl : σCoordU σ₁ σ₂ l = σl := by fin_cases l <;> rfl
  let idx : Option (Fin nₑ) → Fin N := fun o ↦ match o with
    | none => ⟨nₑ + 1 + 2 * r + j.1, by omega⟩
    | some k => ⟨k.1, by omega⟩
  have hidx_inj : Function.Injective idx := by
    rintro (a | a) (b | b) hab
    · rfl
    · simp only [idx, Fin.ext_iff] at hab; omega
    · simp only [idx, Fin.ext_iff] at hab; omega
    · simp only [idx, Fin.ext_iff] at hab; exact congrArg some (Fin.ext hab)
  let Z : Option (Fin nₑ) → Ω → ℝ := fun o ω ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l) (uniformGrid Δ N) ω (idx o)
  have hZ_ind : iIndepFun Z P :=
    (iIndepFun_norm_coord_and_l hW hΔ N).precomp (g := fun o ↦ (l, idx o))
      fun a b h ↦ hidx_inj (Prod.ext_iff.mp h).2
  have hZ_law : ∀ o, HasLaw (Z o) (gaussianReal 0 1) P := fun o ↦
    hasLaw_norm_coord hW hΔ N l (idx o)
  let a : Option (Fin nₑ) → ℝ := fun o ↦ match o with
    | none => σl
    | some k => -(σl * (J / D) * I k)
  have hcomb := hasLaw_linearComb_stdGaussian hZ_ind hZ_law a
  have hvar : (⟨∑ o : Option (Fin nₑ), a o ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ : ℝ≥0) =
      ⟨σl ^ 2 * (1 + estLeverage2D f nₑ Δ r j l),
        mul_nonneg (sq_nonneg _)
          (add_nonneg zero_le_one (estLeverage2D_nonneg f nₑ Δ r j l))⟩ := by
    ext
    change ∑ o : Option (Fin nₑ), a o ^ 2 = σl ^ 2 * (1 + estLeverage2D f nₑ Δ r j l)
    rw [Fintype.sum_option, estLeverage2D_apply]
    simp only [a, neg_sq, mul_pow, ← Finset.mul_sum]
    change σl ^ 2 + σl ^ 2 * (J / D) ^ 2 * D = σl ^ 2 * (1 + J ^ 2 / D)
    rw [div_pow]; field_simp [hD]
  rw [hvar] at hcomb
  refine hcomb.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [estCenteredIncr2D_eq_linearComb hX hΔ nₑ r j l hD N (by omega) ω, hσl, Fintype.sum_option]
  simp only [a, Z, idx, neg_mul, Finset.sum_neg_distrib]
  change σl * (Z none ω - J / D * ∑ k : Fin nₑ, I k * Z (some k) ω) =
    σl * Z none ω + -∑ k : Fin nₑ, σl * (J / D) * I k * Z (some k) ω
  have hsum : ∑ k : Fin nₑ, σl * (J / D) * I k * Z (some k) ω =
      σl * (J / D) * ∑ k : Fin nₑ, I k * Z (some k) ω := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

private lemma integral_det_sq_pi_six (a₀₀ a₁₀ a₀₁ a₁₁ : ℝ) :
    ∫ u : Fin 6 → ℝ,
      ((u 0 - a₀₀ * u 4) * (u 3 - a₁₁ * u 5) - (u 2 - a₀₁ * u 5) * (u 1 - a₁₀ * u 4)) ^ 2
      ∂(Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) =
      2 + a₀₀ ^ 2 + a₁₀ ^ 2 + a₀₁ ^ 2 + a₁₁ ^ 2 + (a₀₀ * a₁₁ - a₀₁ * a₁₀) ^ 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  let π₆ : Measure (Fin 6 → ℝ) := Measure.pi fun _ : Fin 6 ↦ γ
  have hmom : ∀ (e : Fin 6 → ℕ),
      Integrable (fun u : Fin 6 → ℝ ↦ ∏ k : Fin 6, u k ^ e k) π₆ ∧
        ∫ u : Fin 6 → ℝ, (∏ k : Fin 6, u k ^ e k) ∂π₆ =
          ∏ k : Fin 6, ∫ x : ℝ, x ^ e k ∂γ := fun e ↦
    ⟨Integrable.fintype_prod fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 (e k),
      integral_fintype_prod_eq_prod fun k x ↦ x ^ e k⟩
  have hm0 : ∫ x : ℝ, x ^ (0 : ℕ) ∂γ = 1 := by simp [γ]
  have hm2 : ∫ x : ℝ, x ^ (2 : ℕ) ∂γ = 1 := by
    simpa [γ] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  let c₃ : ℝ := a₀₀ * a₁₁ - a₀₁ * a₁₀
  let M : Fin 7 → (Fin 6 → ℝ) → ℝ :=
    ![fun u ↦ u 0 * u 3, fun u ↦ -(u 2 * u 1),
      fun u ↦ -(a₁₁ * u 0 * u 5), fun u ↦ a₀₁ * u 1 * u 5,
      fun u ↦ -(a₀₀ * u 3 * u 4), fun u ↦ a₁₀ * u 2 * u 4,
      fun u ↦ c₃ * u 4 * u 5]
  have hsumM : ∀ u : Fin 6 → ℝ,
      (u 0 - a₀₀ * u 4) * (u 3 - a₁₁ * u 5) - (u 2 - a₀₁ * u 5) * (u 1 - a₁₀ * u 4) =
        ∑ i : Fin 7, M i u := fun u ↦ by
    simp only [Fin.sum_univ_seven, M, c₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  have hsqM : ∀ u : Fin 6 → ℝ,
      ((u 0 - a₀₀ * u 4) * (u 3 - a₁₁ * u 5) - (u 2 - a₀₁ * u 5) * (u 1 - a₁₀ * u 4)) ^ 2 =
        ∑ i : Fin 7, ∑ j : Fin 7, M i u * M j u := fun u ↦ by
    rw [hsumM u, sq, Finset.sum_mul_sum]
  let coeff : Fin 7 → ℝ := ![1, -1, -a₁₁, a₀₁, -a₀₀, a₁₀, c₃]
  let pIdx : Fin 7 → Fin 6 := ![0, 2, 0, 1, 3, 2, 4]
  let qIdx : Fin 7 → Fin 6 := ![3, 1, 5, 5, 4, 4, 5]
  have hM_eq : ∀ (i : Fin 7) (u : Fin 6 → ℝ), M i u = coeff i * (u (pIdx i) * u (qIdx i)) := by
    intro i u; fin_cases i <;> simp [M, coeff, pIdx, qIdx] <;> ring
  have hpq_ne : ∀ i : Fin 7, pIdx i ≠ qIdx i := by decide
  have hpair_uniq : ∀ i j : Fin 7, i ≠ j →
      ∃ k : Fin 6, Odd ((if k = pIdx i then 1 else 0) + (if k = qIdx i then 1 else 0) +
        (if k = pIdx j then 1 else 0) + (if k = qIdx j then 1 else 0)) := by decide
  have hpair_int : ∀ i j : Fin 7,
      Integrable (fun u : Fin 6 → ℝ ↦ M i u * M j u) π₆ ∧
        ∫ u : Fin 6 → ℝ, M i u * M j u ∂π₆ = if i = j then coeff i ^ 2 else 0 := by
    intro i j
    let e : Fin 6 → ℕ := fun k ↦
      (if k = pIdx i then 1 else 0) + (if k = qIdx i then 1 else 0) +
        (if k = pIdx j then 1 else 0) + (if k = qIdx j then 1 else 0)
    have hprod_eq : (fun u : Fin 6 → ℝ ↦ M i u * M j u) =
        fun u ↦ (coeff i * coeff j) * ∏ k : Fin 6, u k ^ e k := by
      ext u
      rw [hM_eq i u, hM_eq j u]
      have hfactor : u (pIdx i) * u (qIdx i) * (u (pIdx j) * u (qIdx j)) =
          ∏ k : Fin 6, u k ^ e k := by
        simp only [e, pow_add, Finset.prod_mul_distrib]
        have hsingle : ∀ a : Fin 6,
            ∏ k : Fin 6, u k ^ (if k = a then 1 else 0) = u a := fun a ↦ by
          rw [Finset.prod_eq_single a]
          · simp
          · intro b _ hb; simp [hb]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [hsingle (pIdx i), hsingle (qIdx i), hsingle (pIdx j), hsingle (qIdx j)]; ring
      calc coeff i * (u (pIdx i) * u (qIdx i)) * (coeff j * (u (pIdx j) * u (qIdx j)))
          = (coeff i * coeff j) * (u (pIdx i) * u (qIdx i) * (u (pIdx j) * u (qIdx j))) := by ring
        _ = (coeff i * coeff j) * ∏ k : Fin 6, u k ^ e k := by rw [hfactor]
    rw [hprod_eq]
    refine ⟨(hmom e).1.const_mul (coeff i * coeff j), ?_⟩
    rw [integral_const_mul, (hmom e).2]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hprod1 : ∏ k : Fin 6, ∫ x : ℝ, x ^ e k ∂γ = 1 := by
        refine Finset.prod_eq_one fun k _ ↦ ?_
        have hne := hpq_ne i
        by_cases hp : k = pIdx i
        · have hq : k ≠ qIdx i := hp ▸ hne
          have he2 : e k = 2 := by
            simp only [e, hp, hne, ↓reduceIte]
          rw [he2]; exact hm2
        · by_cases hq : k = qIdx i
          · have he2 : e k = 2 := by
              simp only [e, hq, hne.symm, ↓reduceIte]
            rw [he2]; exact hm2
          · have he0 : e k = 0 := by simp [e, hp, hq]
            rw [he0]; exact hm0
      rw [hprod1, mul_one, sq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      obtain ⟨k₀, ⟨m, hm⟩⟩ := hpair_uniq i j hij
      have hzero : ∫ x : ℝ, x ^ e k₀ ∂γ = 0 := by
        have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m
        have hek : e k₀ = 2 * m + 1 := hm
        rw [hek]
        simpa [centralMoment, γ] using hodd
      have hprod0 : ∏ k : Fin 6, ∫ x : ℝ, x ^ e k ∂γ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) hzero
      rw [hprod0, mul_zero]
  simp_rw [hsqM]
  rw [integral_finsetSum (s := Finset.univ)
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hpair_int i j).1)]
  have hrow : ∀ i : Fin 7, ∫ u, (∑ j : Fin 7, M i u * M j u) ∂π₆ = coeff i ^ 2 := fun i ↦ by
    rw [integral_finsetSum (s := Finset.univ) fun j _ ↦ (hpair_int i j).1]
    simp_rw [fun j ↦ (hpair_int i j).2]
    simp
  simp_rw [hrow]
  simp only [Fin.sum_univ_seven, coeff, c₃, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **Exact unconditional expectation of `estPairDetSq2D` (refutation of Section 3.3, L797)**:
under the linear-drift 2D SDE with nonzero first-subsample drift energy `D_0 ≠ 0, D_1 ≠ 0`,
`E[estPairDetSq2D X f nₑ Δ r] = σ₁² σ₂² * (2 + h_{r0,0} + h_{r1,0} + h_{r0,1} + h_{r1,1} +
(a_{r0,0} a_{r1,1} - a_{r0,1} a_{r1,0})²) ≥ 2 σ₁² σ₂²`,
with strict inequality whenever `σ₁ ≠ 0, σ₂ ≠ 0` and at least one leverage is positive — directly
disproving the paper's deflation claim `(1 - h_{ii,1})(1 - h_{ii,2})` at L797. -/
theorem integral_estPairDetSq2D_ge
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (nₑ r : ℕ)
    (hD : ∀ l : Fin 2, ∑ k : Fin nₑ,
      (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l) ^ 2 ≠ 0) :
    ∫ ω, estPairDetSq2D X f nₑ Δ r ω ∂P ≥
      (σ₁ ^ 2 * σ₂ ^ 2) * (2 +
        estLeverage2D f nₑ Δ r 0 0 + estLeverage2D f nₑ Δ r 1 0 +
        estLeverage2D f nₑ Δ r 0 1 + estLeverage2D f nₑ Δ r 1 1) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let N : ℕ := nₑ + 1 + 2 * r + 2
  let I : Fin 2 → Fin nₑ → ℝ := fun l k ↦
    ∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l
  let D : Fin 2 → ℝ := fun l ↦ ∑ k : Fin nₑ, I l k ^ 2
  have hD_pos : ∀ l : Fin 2, 0 < D l := fun l ↦
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm (hD l))
  let J : Fin 2 → Fin 2 → ℝ := fun j l ↦
    ∫ s in (((nₑ + 1 + 2 * r + j.1 : ℕ) : ℝ) * (Δ : ℝ))..
      ((((nₑ + 1 + 2 * r + j.1 : ℕ) + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l
  let a : Fin 2 → Fin 2 → ℝ := fun j l ↦ J j l / √(D l)
  let Z : Fin 2 → Fin N → Ω → ℝ := fun l k ω ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l) (uniformGrid Δ N) ω k
  let U : Fin 2 → Ω → ℝ := fun l ω ↦ ∑ k : Fin nₑ, (I l k / √(D l)) * Z l ⟨k.1, by omega⟩ ω
  let V : Ω → Fin 6 → ℝ := fun ω ↦
    ![Z 0 ⟨nₑ + 1 + 2 * r, by omega⟩ ω, Z 0 ⟨nₑ + 1 + 2 * r + 1, by omega⟩ ω,
      Z 1 ⟨nₑ + 1 + 2 * r, by omega⟩ ω, Z 1 ⟨nₑ + 1 + 2 * r + 1, by omega⟩ ω,
      U 0 ω, U 1 ω]
  -- Construct `V` as a linear map of the `2N`-vector of i.i.d. `N(0,1)` increments `(l, k)`.
  have hZ_ind_all := iIndepFun_norm_coord_and_l hW hΔ N
  have hZ_all_law : HasLaw (fun ω (p : Fin 2 × Fin N) ↦ Z p.1 p.2 ω)
      (Measure.pi fun _ : Fin 2 × Fin N ↦ gaussianReal 0 1) P := by
    have hm : ∀ p : Fin 2 × Fin N, Measurable (fun ω ↦ Z p.1 p.2 ω) := fun p ↦
      (measurable_pi_apply p.2).comp (measurable_norm_coord hW Δ N p.1)
    refine ⟨(measurable_pi_iff.mpr hm).aemeasurable, ?_⟩
    rw [hZ_ind_all.map_fun_eq_pi_map fun p ↦ (hm p).aemeasurable]
    congr 1; funext p; exact (hasLaw_norm_coord hW hΔ N p.1 p.2).map_eq
  have hZ_std : HasLaw (fun ω ↦ WithLp.toLp 2 fun p : Fin 2 × Fin N ↦ Z p.1 p.2 ω)
      (multivariateGaussian 0 (1 : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ)) P := by
    rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
    exact (hasLaw_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable).comp hZ_all_law
  let L : Matrix (Fin 6) (Fin 2 × Fin N) ℝ := Matrix.of fun i p ↦
    match i with
    | 0 => if p = (0, ⟨nₑ + 1 + 2 * r, by omega⟩) then 1 else 0
    | 1 => if p = (0, ⟨nₑ + 1 + 2 * r + 1, by omega⟩) then 1 else 0
    | 2 => if p = (1, ⟨nₑ + 1 + 2 * r, by omega⟩) then 1 else 0
    | 3 => if p = (1, ⟨nₑ + 1 + 2 * r + 1, by omega⟩) then 1 else 0
    | 4 => if h : p.1 = 0 ∧ p.2.1 < nₑ then I 0 ⟨p.2.1, h.2⟩ / √(D 0) else 0
    | 5 => if h : p.1 = 1 ∧ p.2.1 < nₑ then I 1 ⟨p.2.1, h.2⟩ / √(D 1) else 0
  have hsum_emb : ∀ (l : Fin 2) (g : Fin nₑ → ℝ),
      (∑ p : Fin 2 × Fin N, if h : p.1 = l ∧ p.2.1 < nₑ then g ⟨p.2.1, h.2⟩ else 0) =
        ∑ k : Fin nₑ, g k := fun l g ↦ by
    rw [Fintype.sum_prod_type]
    have hother : ∀ l' : Fin 2, l' ≠ l →
        (∑ k : Fin N, if h : l' = l ∧ k.1 < nₑ then g ⟨k.1, h.2⟩ else 0) = 0 := fun l' hl' ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hl']
    rw [Finset.sum_eq_single l (fun l' _ hl' ↦ hother l' hl') (by simp)]
    let emb : Fin nₑ → Fin N := fun k ↦ ⟨k.1, by omega⟩
    let S : Finset (Fin N) := Finset.univ.image emb
    have hsub : (∑ k : Fin N, if h : l = l ∧ k.1 < nₑ then g ⟨k.1, h.2⟩ else 0) =
        ∑ k ∈ S, if h : l = l ∧ k.1 < nₑ then g ⟨k.1, h.2⟩ else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
      have hge : ¬ k.1 < nₑ := fun hlt ↦ hk <|
        Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩
      simp [hge]
    rw [hsub]
    have himg : ∑ k ∈ Finset.univ.image emb,
        (if h : l = l ∧ k.1 < nₑ then g ⟨k.1, h.2⟩ else 0) =
        ∑ k : Fin nₑ, if h : l = l ∧ (emb k).1 < nₑ then g ⟨(emb k).1, h.2⟩ else 0 :=
      Finset.sum_image fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
    rw [show S = Finset.univ.image emb from rfl, himg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [emb, k.2]
  have hLLt : L * Lᵀ = 1 := by
    ext i j
    have hnorm_l : ∀ l : Fin 2, ∑ k : Fin nₑ, (I l k / √(D l)) ^ 2 = 1 := fun l ↦ by
      simp_rw [div_pow, Real.sq_sqrt (hD_pos l).le, ← Finset.sum_div]
      exact div_self (hD l)
    have hmul_entry : (L * Lᵀ) i j = ∑ p : Fin 2 × Fin N, L i p * L j p := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul_entry]
    have hdisj : ∀ p : Fin 2 × Fin N, i ≠ j → L i p * L j p = 0 := by
      intro p hij
      fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      all_goals simp only [L, Matrix.of_apply]
      all_goals split_ifs with h1 h2
      all_goals first
        | rw [mul_zero]
        | rw [zero_mul]
        | (subst h1; simp [Fin.ext_iff] at h2; done)
        | (subst h1; simp at h2; omega)
        | (subst h2; simp at h1; done)
        | (subst h2; simp at h1; omega)
        | (have := h1.1.symm.trans h2.1; simp at this)
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      fin_cases i
      · simp [L]
      · simp [L]
      · simp [L]
      · simp [L]
      · simp only [L, Matrix.of_apply]
        have heq : (∑ p : Fin 2 × Fin N,
            (if h : p.1 = 0 ∧ p.2.1 < nₑ then I 0 ⟨p.2.1, h.2⟩ / √(D 0) else 0) *
            (if h : p.1 = 0 ∧ p.2.1 < nₑ then I 0 ⟨p.2.1, h.2⟩ / √(D 0) else 0)) =
            ∑ p : Fin 2 × Fin N,
              if h : p.1 = 0 ∧ p.2.1 < nₑ then (I 0 ⟨p.2.1, h.2⟩ / √(D 0)) ^ 2 else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        rw [heq, hsum_emb 0 (fun k ↦ (I 0 k / √(D 0)) ^ 2), hnorm_l 0]
      · simp only [L, Matrix.of_apply]
        have heq : (∑ p : Fin 2 × Fin N,
            (if h : p.1 = 1 ∧ p.2.1 < nₑ then I 1 ⟨p.2.1, h.2⟩ / √(D 1) else 0) *
            (if h : p.1 = 1 ∧ p.2.1 < nₑ then I 1 ⟨p.2.1, h.2⟩ / √(D 1) else 0)) =
            ∑ p : Fin 2 × Fin N,
              if h : p.1 = 1 ∧ p.2.1 < nₑ then (I 1 ⟨p.2.1, h.2⟩ / √(D 1)) ^ 2 else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        rw [heq, hsum_emb 1 (fun k ↦ (I 1 k / √(D 1)) ^ 2), hnorm_l 1]
    · rw [Matrix.one_apply_ne hij]
      exact Finset.sum_eq_zero fun p _ ↦ hdisj p hij
  have hV_lp : (fun ω ↦ WithLp.toLp 2 (V ω)) =
      fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 fun p : Fin 2 × Fin N ↦ Z p.1 p.2 ω) + 0 := by
    ext ω i
    simp only [add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    fin_cases i
    · simp [V, L]
    · simp [V, L]
    · simp [V, L]
    · simp [V, L]
    · simp only [V, U, L, Matrix.of_apply]
      have heq : (∑ p : Fin 2 × Fin N,
          (if h : p.1 = 0 ∧ p.2.1 < nₑ then I 0 ⟨p.2.1, h.2⟩ / √(D 0) else 0) *
            Z p.1 p.2 ω) =
          ∑ p : Fin 2 × Fin N, if h : p.1 = 0 ∧ p.2.1 < nₑ then
            I 0 ⟨p.2.1, h.2⟩ / √(D 0) * Z 0 ⟨p.2.1, by omega⟩ ω else 0 :=
        Finset.sum_congr rfl fun p _ ↦ by
          split_ifs with h
          · rcases h with ⟨hp1, _⟩; congr 1; simp [hp1]
          · simp
      rw [heq, hsum_emb 0 (fun k ↦ I 0 k / √(D 0) * Z 0 ⟨k.1, by omega⟩ ω)]
      rfl
    · simp only [V, U, L, Matrix.of_apply]
      have heq : (∑ p : Fin 2 × Fin N,
          (if h : p.1 = 1 ∧ p.2.1 < nₑ then I 1 ⟨p.2.1, h.2⟩ / √(D 1) else 0) *
            Z p.1 p.2 ω) =
          ∑ p : Fin 2 × Fin N, if h : p.1 = 1 ∧ p.2.1 < nₑ then
            I 1 ⟨p.2.1, h.2⟩ / √(D 1) * Z 1 ⟨p.2.1, by omega⟩ ω else 0 :=
        Finset.sum_congr rfl fun p _ ↦ by
          split_ifs with h
          · rcases h with ⟨hp1, _⟩; congr 1; simp [hp1]
          · simp
      rw [heq, hsum_emb 1 (fun k ↦ I 1 k / √(D 1) * Z 1 ⟨k.1, by omega⟩ ω)]
      rfl
  have hV_mg : HasLaw (fun ω ↦ WithLp.toLp 2 (V ω))
      (multivariateGaussian 0 (1 : Matrix (Fin 6) (Fin 6) ℝ)) P := by
    rw [hV_lp]
    have haff := (hasLaw_map (X := fun x ↦ L.toEuclideanLin x + 0)
      (by fun_prop : Measurable _).aemeasurable).comp hZ_std
    rwa [TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0,
      map_zero, zero_add, Matrix.mul_one, hLLt] at haff
  have hV_law : HasLaw V (Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1) P := by
    have hof := (hasLaw_map (X := (WithLp.ofLp : EuclideanSpace ℝ (Fin 6) → Fin 6 → ℝ))
      (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).comp hV_mg
    have hpi6 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 6)) 1).map WithLp.ofLp =
        Measure.pi fun _ : Fin 6 ↦ gaussianReal 0 1 := by
      rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
        Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
          (PiLp.continuous_toLp 2 _).measurable]
      have hid : ((WithLp.ofLp : EuclideanSpace ℝ (Fin 6) → Fin 6 → ℝ) ∘ WithLp.toLp 2) = id :=
        funext fun _ ↦ rfl
      rw [hid, Measure.map_id]
    rw [hpi6] at hof
    exact hof
  let F : (Fin 6 → ℝ) → ℝ := fun u ↦
    (σ₁ ^ 2 * σ₂ ^ 2) *
      ((u 0 - a 0 0 * u 4) * (u 3 - a 1 1 * u 5) - (u 2 - a 0 1 * u 5) * (u 1 - a 1 0 * u 4)) ^ 2
  have hdet_eq : estPairDetSq2D X f nₑ Δ r = F ∘ V := by
    ext ω
    have heq_jl : ∀ j l : Fin 2, estCenteredIncr2D X f nₑ Δ r j l ω =
        σCoordU σ₁ σ₂ l * (Z l ⟨nₑ + 1 + 2 * r + j.1, by omega⟩ ω - a j l * U l ω) :=
      fun j l ↦ by
        rw [estCenteredIncr2D_eq_linearComb hX hΔ nₑ r j l (hD l) N (by omega) ω]
        congr 1; dsimp only [a, U, J, D, I, Z]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsq : √(D l) * √(D l) = D l := Real.mul_self_sqrt (hD_pos l).le
        change J j l / D l * (I l k * Z l ⟨k.1, by omega⟩ ω) =
          J j l / √(D l) * (I l k / √(D l) * Z l ⟨k.1, by omega⟩ ω)
        rw [← mul_assoc (J j l / √(D l)), div_mul_div_comm, hsq]; ring
    have h00 := heq_jl 0 0
    have h11 := heq_jl 1 1
    have h01 := heq_jl 0 1
    have h10 := heq_jl 1 0
    change estCenteredIncr2D X f nₑ Δ r 0 0 ω = σ₁ * (V ω 0 - a 0 0 * V ω 4) at h00
    change estCenteredIncr2D X f nₑ Δ r 1 1 ω = σ₂ * (V ω 3 - a 1 1 * V ω 5) at h11
    change estCenteredIncr2D X f nₑ Δ r 0 1 ω = σ₂ * (V ω 2 - a 0 1 * V ω 5) at h01
    change estCenteredIncr2D X f nₑ Δ r 1 0 ω = σ₁ * (V ω 1 - a 1 0 * V ω 4) at h10
    rw [estPairDetSq2D_apply, h00, h11, h01, h10]
    simp only [Function.comp_apply, F]; ring
  rw [hdet_eq, hV_law.integral_comp (by fun_prop : Measurable F).aestronglyMeasurable]
  simp only [F, integral_const_mul, integral_det_sq_pi_six]
  have ha_sq : ∀ j l : Fin 2, a j l ^ 2 = estLeverage2D f nₑ Δ r j l := fun j l ↦ by
    rw [estLeverage2D_apply]; dsimp only [a, J, D, I]
    rw [div_pow, Real.sq_sqrt (hD_pos l).le]
  rw [ha_sq 0 0, ha_sq 1 0, ha_sq 0 1, ha_sq 1 1]
  have hnn : 0 ≤ (σ₁ ^ 2 * σ₂ ^ 2) * (a 0 0 * a 1 1 - a 0 1 * a 1 0) ^ 2 := by positivity
  linarith

/-- Strict lower bound `E[estPairDetSq2D] > 2 σ₁² σ₂²` whenever `σ₁ ≠ 0, σ₂ ≠ 0` and at least one
second-subsample leverage is strictly positive, refuting the deflation claim at L797. -/
theorem integral_estPairDetSq2D_gt
    (hX : IsTimeDriftSDE2D X x₀ (fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l) σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (nₑ r : ℕ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (hD : ∀ l : Fin 2, ∑ k : Fin nₑ,
      (∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), f s l) ^ 2 ≠ 0)
    (hlev : 0 < estLeverage2D f nₑ Δ r 0 0 + estLeverage2D f nₑ Δ r 1 0 +
      estLeverage2D f nₑ Δ r 0 1 + estLeverage2D f nₑ Δ r 1 1) :
    2 * σ₁ ^ 2 * σ₂ ^ 2 < ∫ ω, estPairDetSq2D X f nₑ Δ r ω ∂P := by
  have hge := integral_estPairDetSq2D_ge hX hW hΔ nₑ r hD
  have hpos : 0 < σ₁ ^ 2 * σ₂ ^ 2 := mul_pos (sq_pos_of_ne_zero hσ₁) (sq_pos_of_ne_zero hσ₂)
  nlinarith

end SecondSubsample

/-! ### Finite-sample counterexample to `thm:2d_test_unknown drift` (L807–815) -/

section Counterexample2DUnknownDrift

private def quadDet4 (c₀ c₁ : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  ((z 0 - c₀) * (z 3 - c₁) - (z 2 - c₁) * (z 1 - c₀)) ^ 2

private lemma measurable_quadDet4 (c₀ c₁ : ℝ) : Measurable (quadDet4 c₀ c₁) := by
  have h0 : Measurable (fun z : Fin 4 → ℝ ↦ z 0 - c₀) :=
    (measurable_pi_apply 0).sub measurable_const
  have h1 : Measurable (fun z : Fin 4 → ℝ ↦ z 1 - c₀) :=
    (measurable_pi_apply 1).sub measurable_const
  have h2 : Measurable (fun z : Fin 4 → ℝ ↦ z 2 - c₁) :=
    (measurable_pi_apply 2).sub measurable_const
  have h3 : Measurable (fun z : Fin 4 → ℝ ↦ z 3 - c₁) :=
    (measurable_pi_apply 3).sub measurable_const
  exact ((h0.mul h3).sub (h2.mul h1)).pow_const 2

private lemma integral_quadDet4_and_sq (c₀ c₁ : ℝ) :
    let π₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
    let S : ℝ := 2 * (c₀ ^ 2 + c₁ ^ 2)
    MemLp (quadDet4 c₀ c₁) 2 π₄ ∧
      (∫ z, quadDet4 c₀ c₁ z ∂π₄ = 2 + S) ∧
      (∫ z, quadDet4 c₀ c₁ z ^ 2 ∂π₄ = 24 + 24 * S + 3 * S ^ 2) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let π₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ γ
  have : IsProbabilityMeasure γ := inferInstance
  have : IsProbabilityMeasure π₄ := inferInstance
  let rot : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun z ↦
    ![(z 0 + z 1) / √2, (z 0 - z 1) / √2, (z 2 + z 3) / √2, (z 2 - z 3) / √2]
  have hrot_mp : MeasurePreserving rot π₄ π₄ := by
    have hmeas_rot : Measurable rot :=
      measurable_pi_iff.mpr fun k ↦ by fin_cases k <;> fun_prop
    refine ⟨hmeas_rot, ?_⟩
    let R : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1 / √2, 1 / √2, 0, 0],
                  ![1 / √2, -(1 / √2), 0, 0],
                  ![0, 0, 1 / √2, 1 / √2],
                  ![0, 0, 1 / √2, -(1 / √2)] ]
    have hRRt : R * Rᵀ = 1 := by
      have hsq2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_four, one_div, hsq2] <;>
        norm_num
    have hstd : π₄.map (WithLp.toLp 2) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [multivariateGaussian_zero_one, map_pi_eq_stdGaussian]
    have hR_eq : (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) ∘ rot =
        (fun x ↦ R.toEuclideanLin x + 0) ∘ (WithLp.toLp 2) := by
      ext z i
      fin_cases i <;>
        simp [rot, R, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
          Fin.sum_univ_four] <;> ring
    have hmap_lp : (π₄.map rot).map (WithLp.toLp 2) = π₄.map (WithLp.toLp 2) := by
      rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable hmeas_rot, hR_eq,
        ← Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable, hstd,
        TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one R 0,
        map_zero, zero_add, Matrix.mul_one, hRRt]
    have hof := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ))
      hmap_lp
    have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ) :=
      (PiLp.continuous_ofLp 2 _).measurable
    have hm_to : Measurable (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) :=
      (PiLp.continuous_toLp 2 _).measurable
    rw [Measure.map_map hm_of hm_to, Measure.map_map hm_of hm_to] at hof
    have hid : ((WithLp.ofLp : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ) ∘ WithLp.toLp 2) = id :=
      funext fun _ ↦ rfl
    rwa [hid, Measure.map_id, Measure.map_id] at hof
  let d₀ : ℝ := √2 * c₀
  let d₁ : ℝ := √2 * c₁
  let Q : (Fin 4 → ℝ) → ℝ := fun w ↦ (w 1 * (w 2 - d₁) - w 3 * (w 0 - d₀)) ^ 2
  have hQ_rot : ∀ z : Fin 4 → ℝ, quadDet4 c₀ c₁ z = Q (rot z) := fun z ↦ by
    simp only [quadDet4, Q, rot, d₀, d₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hinner : (z 0 - c₀) * (z 3 - c₁) - (z 2 - c₁) * (z 1 - c₀) =
        (z 0 - z 1) / √2 * ((z 2 + z 3) / √2 - √2 * c₁) -
          (z 2 - z 3) / √2 * ((z 0 + z 1) / √2 - √2 * c₀) := by
      field_simp [hne]; rw [h2]; ring
    rw [hinner]
  have hmom : ∀ (g : Fin 4 → ℝ → ℝ),
      (∀ k : Fin 4, Integrable (g k) γ) →
      Integrable (fun w : Fin 4 → ℝ ↦ ∏ k : Fin 4, g k (w k)) π₄ ∧
        ∫ w : Fin 4 → ℝ, (∏ k : Fin 4, g k (w k)) ∂π₄ = ∏ k : Fin 4, ∫ x : ℝ, g k x ∂γ :=
    fun g hg ↦ ⟨Integrable.fintype_prod hg, integral_fintype_prod_eq_prod g⟩
  have hpow_int : ∀ (d : ℝ) (k : ℕ), Integrable (fun x : ℝ ↦ (x - d) ^ k) γ := fun d k ↦ by
    have hbin : (fun x : ℝ ↦ (x - d) ^ k) =
        fun x ↦ ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (-d) ^ (k - j)) * x ^ j := by
      ext x; rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hbin]
    exact integrable_finsetSum _ fun j _ ↦
      (TauCeti.integrable_pow_gaussianReal 0 1 j).const_mul _
  have hm0 : ∫ x : ℝ, (1 : ℝ) ∂γ = 1 := by simp [γ]
  have hm1 : ∫ x : ℝ, x ∂γ = 0 := integral_id_gaussianReal
  have hm2 : ∫ x : ℝ, x ^ 2 ∂γ = 1 := by
    simpa [γ] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm3 : ∫ x : ℝ, x ^ 3 ∂γ = 0 := by
    have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
    simpa [centralMoment, γ] using h
  have hm4 : ∫ x : ℝ, x ^ 4 ∂γ = 3 := by
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simpa [γ] using h
  have hshift2 : ∀ d : ℝ, ∫ x : ℝ, (x - d) ^ 2 ∂γ = 1 + d ^ 2 := fun d ↦ by
    have h := TauCeti.Probability.integral_sq_gaussianReal (-d) 1
    have hmap : ∫ x : ℝ, (x - d) ^ 2 ∂γ = ∫ y : ℝ, y ^ 2 ∂gaussianReal (-d) 1 := by
      have h1 : γ.map (fun x ↦ x - d) = gaussianReal (-d) 1 := by
        simpa [γ, sub_eq_add_neg] using gaussianReal_map_add_const (μ := 0) (v := 1) (-d)
      rw [← h1, integral_map (by fun_prop) (by fun_prop)]
    rw [hmap, h]; simp [add_comm]
  have i1 : Integrable (fun x : ℝ ↦ x) γ := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have i2 : Integrable (fun x : ℝ ↦ x ^ 2) γ := TauCeti.integrable_pow_gaussianReal 0 1 2
  have i3 : Integrable (fun x : ℝ ↦ x ^ 3) γ := TauCeti.integrable_pow_gaussianReal 0 1 3
  have i4 : Integrable (fun x : ℝ ↦ x ^ 4) γ := TauCeti.integrable_pow_gaussianReal 0 1 4
  have hshift4 : ∀ d : ℝ, ∫ x : ℝ, (x - d) ^ 4 ∂γ = 3 + 6 * d ^ 2 + d ^ 4 := fun d ↦ by
    have hexp : ∀ x : ℝ, (x - d) ^ 4 =
        x ^ 4 + (-4 * d) * x ^ 3 + (6 * d ^ 2) * x ^ 2 + (-4 * d ^ 3) * x + d ^ 4 := fun x ↦ by
      ring
    simp_rw [hexp]
    have h43 : Integrable (fun x : ℝ ↦ x ^ 4 + (-4 * d) * x ^ 3) γ := i4.add (i3.const_mul _)
    have h432 : Integrable (fun x : ℝ ↦ x ^ 4 + (-4 * d) * x ^ 3 + (6 * d ^ 2) * x ^ 2) γ :=
      h43.add (i2.const_mul _)
    have h4321 : Integrable
        (fun x : ℝ ↦ x ^ 4 + (-4 * d) * x ^ 3 + (6 * d ^ 2) * x ^ 2 + (-4 * d ^ 3) * x) γ :=
      h432.add (i1.const_mul _)
    rw [integral_add h4321 (integrable_const _), integral_add h432 (i1.const_mul _),
      integral_add h43 (i2.const_mul _), integral_add i4 (i3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      hm1, hm2, hm3, hm4]
    ring
  have hprod4 : ∀ (g₀ g₁ g₂ g₃ : ℝ → ℝ),
      Integrable g₀ γ → Integrable g₁ γ → Integrable g₂ γ → Integrable g₃ γ →
      Integrable (fun w : Fin 4 → ℝ ↦ g₀ (w 0) * g₁ (w 1) * g₂ (w 2) * g₃ (w 3)) π₄ ∧
        ∫ w : Fin 4 → ℝ, g₀ (w 0) * g₁ (w 1) * g₂ (w 2) * g₃ (w 3) ∂π₄ =
          (∫ x, g₀ x ∂γ) * (∫ x, g₁ x ∂γ) * (∫ x, g₂ x ∂γ) * (∫ x, g₃ x ∂γ) := by
    intro g₀ g₁ g₂ g₃ h0 h1 h2 h3
    let g : Fin 4 → ℝ → ℝ := ![g₀, g₁, g₂, g₃]
    have hg : ∀ k : Fin 4, Integrable (g k) γ := fun k ↦ by fin_cases k <;> assumption
    have h := hmom g hg
    have hpe : (fun w : Fin 4 → ℝ ↦ ∏ k : Fin 4, g k (w k)) =
        fun w ↦ g₀ (w 0) * g₁ (w 1) * g₂ (w 2) * g₃ (w 3) := by
      ext w; simp [g, Fin.prod_univ_four, mul_assoc]
    have hpr : ∏ k : Fin 4, ∫ x : ℝ, g k x ∂γ =
        (∫ x, g₀ x ∂γ) * (∫ x, g₁ x ∂γ) * (∫ x, g₂ x ∂γ) * (∫ x, g₃ x ∂γ) := by
      simp [g, Fin.prod_univ_four, mul_assoc]
    rwa [hpe, hpr] at h
  have hQ_eq : ∀ w : Fin 4 → ℝ, Q w =
      1 * w 1 ^ 2 * (w 2 - d₁) ^ 2 * 1 +
      (-2) * ((w 0 - d₀) * w 1 * (w 2 - d₁) * w 3) +
      (w 0 - d₀) ^ 2 * 1 * 1 * w 3 ^ 2 := fun w ↦ by
    dsimp only [Q]; ring
  have hQ_t1 := hprod4 (fun _ ↦ 1) (· ^ 2) (fun x ↦ (x - d₁) ^ 2) (fun _ ↦ 1)
    (integrable_const 1) i2 (hpow_int d₁ 2) (integrable_const 1)
  have hQ_t2 := hprod4 (fun x ↦ x - d₀) (fun x ↦ x) (fun x ↦ x - d₁) (fun x ↦ x)
    (hpow_int d₀ 1 |>.congr (Filter.Eventually.of_forall fun x ↦ by simp)) i1
    (hpow_int d₁ 1 |>.congr (Filter.Eventually.of_forall fun x ↦ by simp)) i1
  have hQ_t3 := hprod4 (fun x ↦ (x - d₀) ^ 2) (fun _ ↦ 1) (fun _ ↦ 1) (· ^ 2)
    (hpow_int d₀ 2) (integrable_const 1) (integrable_const 1) i2
  have hQ_int_val : ∫ w, Q w ∂π₄ = 2 + 2 * (c₀ ^ 2 + c₁ ^ 2) := by
    simp_rw [hQ_eq]
    have h12 : Integrable (fun w : Fin 4 → ℝ ↦
        1 * w 1 ^ 2 * (w 2 - d₁) ^ 2 * 1 + (-2) * ((w 0 - d₀) * w 1 * (w 2 - d₁) * w 3)) π₄ :=
      hQ_t1.1.add (hQ_t2.1.const_mul (-2))
    rw [integral_add h12 hQ_t3.1, integral_add hQ_t1.1 (hQ_t2.1.const_mul (-2)),
      integral_const_mul, hQ_t1.2, hQ_t2.2, hQ_t3.2, hm0, hm1, hm2, hshift2 d₀, hshift2 d₁]
    simp only [d₀, d₁, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hQ2_eq : ∀ w : Fin 4 → ℝ, Q w ^ 2 =
      (1 * w 1 ^ 4 * (w 2 - d₁) ^ 4 * 1) +
      (-4) * ((w 0 - d₀) * w 1 ^ 3 * (w 2 - d₁) ^ 3 * w 3) +
      6 * ((w 0 - d₀) ^ 2 * w 1 ^ 2 * (w 2 - d₁) ^ 2 * w 3 ^ 2) +
      (-4) * ((w 0 - d₀) ^ 3 * w 1 * (w 2 - d₁) * w 3 ^ 3) +
      ((w 0 - d₀) ^ 4 * 1 * 1 * w 3 ^ 4) := fun w ↦ by
    dsimp only [Q]; ring
  have hS1 := hprod4 (fun _ ↦ 1) (· ^ 4) (fun x ↦ (x - d₁) ^ 4) (fun _ ↦ 1)
    (integrable_const 1) i4 (hpow_int d₁ 4) (integrable_const 1)
  have hS2 := hprod4 (fun x ↦ x - d₀) (· ^ 3) (fun x ↦ (x - d₁) ^ 3) (fun x ↦ x)
    (hpow_int d₀ 1 |>.congr (Filter.Eventually.of_forall fun x ↦ by simp)) i3 (hpow_int d₁ 3) i1
  have hS3 := hprod4 (fun x ↦ (x - d₀) ^ 2) (· ^ 2) (fun x ↦ (x - d₁) ^ 2) (· ^ 2)
    (hpow_int d₀ 2) i2 (hpow_int d₁ 2) i2
  have hS4 := hprod4 (fun x ↦ (x - d₀) ^ 3) (fun x ↦ x) (fun x ↦ x - d₁) (· ^ 3)
    (hpow_int d₀ 3) i1
    (hpow_int d₁ 1 |>.congr (Filter.Eventually.of_forall fun x ↦ by simp)) i3
  have hS5 := hprod4 (fun x ↦ (x - d₀) ^ 4) (fun _ ↦ 1) (fun _ ↦ 1) (· ^ 4)
    (hpow_int d₀ 4) (integrable_const 1) (integrable_const 1) i4
  have hS12 : Integrable (fun w : Fin 4 → ℝ ↦
      1 * w 1 ^ 4 * (w 2 - d₁) ^ 4 * 1 +
      (-4) * ((w 0 - d₀) * w 1 ^ 3 * (w 2 - d₁) ^ 3 * w 3)) π₄ :=
    hS1.1.add (hS2.1.const_mul (-4))
  have hS123 : Integrable (fun w : Fin 4 → ℝ ↦
      1 * w 1 ^ 4 * (w 2 - d₁) ^ 4 * 1 +
      (-4) * ((w 0 - d₀) * w 1 ^ 3 * (w 2 - d₁) ^ 3 * w 3) +
      6 * ((w 0 - d₀) ^ 2 * w 1 ^ 2 * (w 2 - d₁) ^ 2 * w 3 ^ 2)) π₄ :=
    hS12.add (hS3.1.const_mul 6)
  have hS1234 : Integrable (fun w : Fin 4 → ℝ ↦
      1 * w 1 ^ 4 * (w 2 - d₁) ^ 4 * 1 +
      (-4) * ((w 0 - d₀) * w 1 ^ 3 * (w 2 - d₁) ^ 3 * w 3) +
      6 * ((w 0 - d₀) ^ 2 * w 1 ^ 2 * (w 2 - d₁) ^ 2 * w 3 ^ 2) +
      (-4) * ((w 0 - d₀) ^ 3 * w 1 * (w 2 - d₁) * w 3 ^ 3)) π₄ :=
    hS123.add (hS4.1.const_mul (-4))
  have hQ2_int : Integrable (fun w ↦ Q w ^ 2) π₄ := by
    simp_rw [hQ2_eq]; exact hS1234.add hS5.1
  have hQ2_val : ∫ w, Q w ^ 2 ∂π₄ =
      24 + 24 * (2 * (c₀ ^ 2 + c₁ ^ 2)) + 3 * (2 * (c₀ ^ 2 + c₁ ^ 2)) ^ 2 := by
    simp_rw [hQ2_eq]
    rw [integral_add hS1234 hS5.1, integral_add hS123 (hS4.1.const_mul (-4)),
      integral_add hS12 (hS3.1.const_mul 6), integral_add hS1.1 (hS2.1.const_mul (-4)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hS1.2, hS2.2, hS3.2, hS4.2, hS5.2,
      hm0, hm1, hm2, hm3, hm4, hshift2 d₀, hshift2 d₁, hshift4 d₀, hshift4 d₁]
    have h24 : √2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
    simp only [d₀, d₁, mul_pow, Real.sq_sqrt zero_le_two, h24]; ring
  have hQ_meas : Measurable Q := by fun_prop
  have hmem_Q : MemLp Q 2 π₄ :=
    (memLp_two_iff_integrable_sq_norm hQ_meas.aestronglyMeasurable).mpr
      (hQ2_int.congr (Filter.Eventually.of_forall fun w ↦ by simp [Q]))
  have hcomp_eq : quadDet4 c₀ c₁ = Q ∘ rot := funext hQ_rot
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp_eq]; exact hmem_Q.comp_measurePreserving hrot_mp
  · have h1 := integral_map (μ := π₄) hrot_mp.measurable.aemeasurable hQ_meas.aestronglyMeasurable
    rw [hrot_mp.map_eq] at h1
    rw [show (∫ z, quadDet4 c₀ c₁ z ∂π₄) = ∫ z, Q (rot z) ∂π₄ by simp_rw [hQ_rot]]
    exact h1.symm.trans hQ_int_val
  · have h2 := integral_map (μ := π₄) hrot_mp.measurable.aemeasurable
      (hQ_meas.pow_const 2).aestronglyMeasurable
    rw [hrot_mp.map_eq] at h2
    rw [show (∫ z, quadDet4 c₀ c₁ z ^ 2 ∂π₄) = ∫ z, Q (rot z) ^ 2 ∂π₄ by simp_rw [hQ_rot]]
    exact h2.symm.trans hQ2_val

private lemma cond_prob_avg_quadDet4_ge (c₀ c₁ : ℝ)
    (hlo : 3 ≤ 3 * (c₀ ^ 2 + c₁ ^ 2)) (hhi : 3 * (c₀ ^ 2 + c₁ ^ 2) ≤ 10) :
    let m : ℕ := 498
    let πZ : Measure (Fin m → Fin 4 → ℝ) :=
      Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
    let zt : ℝ := thresholdEst2D 1000 3 1 1 (1 / 20)
    (5993 / 10043 : ℝ) ≤
      πZ.real {z : Fin m → Fin 4 → ℝ |
        zt ≤ (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 c₀ c₁ (z r)} := by
  intro m πZ zt
  let π₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
  have : IsProbabilityMeasure π₄ := inferInstance
  have : IsProbabilityMeasure πZ := inferInstance
  obtain ⟨hmem4, hmean4, hsq4⟩ := integral_quadDet4_and_sq c₀ c₁
  let S : ℝ := 2 * (c₀ ^ 2 + c₁ ^ 2)
  have hS_lo : 2 ≤ S := by dsimp only [S]; linarith
  have hS_hi : S ≤ 20 / 3 := by dsimp only [S]; linarith
  let μ₀ : ℝ := 2 + S
  have hμ₀_ge : 4 ≤ μ₀ := by dsimp only [μ₀]; linarith
  have hzt_lt : zt < 29 / 10 := by
    rw [show zt = 2 * (1 ^ 2 * 1 ^ 2) * (√(10 / (((1000 : ℝ) - (3 : ℝ)) * (1 / 20))) + 1) by
      exact thresholdEst2D_def 1000 3 1 1 (1 / 20)]
    have hsqrt_lt : √(10 / (((1000 : ℝ) - (3 : ℝ)) * (1 / 20))) < 9 / 20 := by
      refine Real.sqrt_lt' (by norm_num) |>.mpr ?_; norm_num
    linarith
  have hη_pos : 0 < μ₀ - zt := by linarith
  have hη_ge : (11 / 10 : ℝ) ≤ μ₀ - zt := by linarith
  let X : Fin m → (Fin m → Fin 4 → ℝ) → ℝ := fun r z ↦ quadDet4 c₀ c₁ (z r)
  let T : Fin m → (Fin m → Fin 4 → ℝ) → ℝ := fun r z ↦ X r z - μ₀
  have hX_mp : ∀ r : Fin m, MeasurePreserving (fun z : Fin m → Fin 4 → ℝ ↦ z r) πZ π₄ :=
    fun r ↦ measurePreserving_eval (fun _ : Fin m ↦ π₄) r
  have hX_mem : ∀ r : Fin m, MemLp (X r) 2 πZ := fun r ↦
    hmem4.comp_measurePreserving (hX_mp r)
  have hT_mem : ∀ r : Fin m, MemLp (T r) 2 πZ := fun r ↦ (hX_mem r).sub (memLp_const μ₀)
  have hT_ind : Pairwise fun r₁ r₂ : Fin m ↦ IndepFun (T r₁) (T r₂) πZ := by
    have hind_eval : iIndepFun (fun (r : Fin m) (z : Fin m → Fin 4 → ℝ) ↦ z r) πZ :=
      iIndepFun_pi (X := fun _ ↦ (id : (Fin 4 → ℝ) → Fin 4 → ℝ)) fun _ ↦ aemeasurable_id
    have hmeas_q : Measurable (fun w : Fin 4 → ℝ ↦ quadDet4 c₀ c₁ w - μ₀) :=
      (measurable_quadDet4 c₀ c₁).sub measurable_const
    exact fun r₁ r₂ hne ↦ (hind_eval.indepFun hne).comp hmeas_q hmeas_q
  let Y : (Fin m → Fin 4 → ℝ) → ℝ := fun z ↦ μ₀ - (1 / (m : ℝ)) * ∑ r : Fin m, X r z
  have hY_eq : Y = fun z ↦ ∑ r : Fin m, (-(1 / (m : ℝ))) * T r z := by
    ext z; dsimp only [Y, T]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := by norm_num [m]
    field_simp [hm_ne]; ring
  have hY_mem : MemLp Y 2 πZ := by
    rw [hY_eq]
    convert memLp_finsetSum' (Finset.univ : Finset (Fin m))
      (fun r _ ↦ (hT_mem r).const_mul (-(1 / (m : ℝ)))) using 1
    ext z; simp
  have hY_sq_int : Integrable (fun z ↦ Y z ^ 2) πZ :=
    (memLp_two_iff_integrable_sq_norm hY_mem.aestronglyMeasurable).mp hY_mem |>.congr
      (Filter.Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hX_mean : ∀ r : Fin m, ∫ z, X r z ∂πZ = μ₀ := fun r ↦ by
    have h1 := integral_map (μ := πZ) (hX_mp r).measurable.aemeasurable
      (measurable_quadDet4 c₀ c₁).aestronglyMeasurable
    rw [(hX_mp r).map_eq] at h1
    exact h1.symm.trans hmean4
  have hY_mean : ∫ z, Y z ∂πZ = 0 := by
    rw [hY_eq, integral_finsetSum (s := Finset.univ)
        fun r _ ↦ ((hT_mem r).const_mul _).integrable one_le_two]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_const_mul]
    change (-(1 / (m : ℝ))) * ∫ z, (X r z - μ₀) ∂πZ = 0
    rw [integral_sub ((hX_mem r).integrable one_le_two) (integrable_const μ₀),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hX_mean r, sub_self, mul_zero]
  have hvar4 : variance (quadDet4 c₀ c₁) π₄ ≤ 243 := by
    rw [variance_eq_sub hmem4, hmean4,
      show (∫ w, (quadDet4 c₀ c₁ ^ 2) w ∂π₄) = ∫ w, quadDet4 c₀ c₁ w ^ 2 ∂π₄ from rfl, hsq4]
    have hval : 24 + 24 * S + 3 * S ^ 2 - (2 + S) ^ 2 = 20 + 20 * S + 2 * S ^ 2 := by ring
    change 24 + 24 * S + 3 * S ^ 2 - (2 + S) ^ 2 ≤ 243
    rw [hval]
    have hS_nn : 0 ≤ S := by linarith
    nlinarith [sq_nonneg (S - 20 / 3)]
  have hY_sq_le : ∫ z, Y z ^ 2 ∂πZ ≤ 243 / (m : ℝ) := by
    have hv := variance_eq_integral hY_mem.aemeasurable
    rw [hY_mean] at hv
    have hv_eq : ∫ z, Y z ^ 2 ∂πZ = variance Y πZ := by simpa using hv.symm
    rw [hv_eq, hY_eq, TauCeti.Probability.variance_weighted_coordinate_sum
        (fun _ : Fin m ↦ -(1 / (m : ℝ))) hT_mem hT_ind]
    have hvarT : ∀ r : Fin m, variance (T r) πZ = variance (quadDet4 c₀ c₁) π₄ := fun r ↦ by
      rw [variance_sub_const (hX_mem r).aestronglyMeasurable μ₀]
      have hvm := variance_map (μ := πZ) (X := quadDet4 c₀ c₁)
        (Y := fun z : Fin m → Fin 4 → ℝ ↦ z r)
        (measurable_quadDet4 c₀ c₁).aemeasurable (hX_mp r).measurable.aemeasurable
      rw [(hX_mp r).map_eq] at hvm
      exact hvm.symm
    simp_rw [hvarT]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by norm_num [m]
    have hsimpl : (m : ℝ) * ((-(1 / (m : ℝ))) ^ 2 * variance (quadDet4 c₀ c₁) π₄) =
        variance (quadDet4 c₀ c₁) π₄ / (m : ℝ) := by field_simp [hm_pos.ne']
    rw [hsimpl]
    exact div_le_div_of_nonneg_right hvar4 hm_pos.le
  have hcheb := TauCeti.meas_gt_le_div_sq_of_integral_sq_le hY_sq_int hY_sq_le hη_pos
  have hfail_le : πZ.real {z | (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 c₀ c₁ (z r) < zt} ≤
      4050 / 10043 := by
    have hset_eq : {z : Fin m → Fin 4 → ℝ |
        (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 c₀ c₁ (z r) < zt} =
        {z | μ₀ - zt < Y z} := by
      ext z; simp only [mem_ofPred_eq, Y, X]; constructor <;> intro h <;> linarith
    rw [hset_eq, measureReal_def]
    calc (πZ {z | μ₀ - zt < Y z}).toReal
        ≤ (ENNReal.ofReal ((243 / (m : ℝ)) / (μ₀ - zt) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = (243 / (m : ℝ)) / (μ₀ - zt) ^ 2 :=
          ENNReal.toReal_ofReal (by positivity)
      _ ≤ (243 / (498 : ℝ)) / (11 / 10 : ℝ) ^ 2 := by
          have hm_eq : (m : ℝ) = 498 := by norm_num [m]
          rw [hm_eq]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by norm_num) hη_ge 2)
      _ = 4050 / 10043 := by norm_num
  have hmeas_lt : MeasurableSet
      {z : Fin m → Fin 4 → ℝ | (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 c₀ c₁ (z r) < zt} := by
    refine measurableSet_lt ?_ measurable_const
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    exact (measurable_quadDet4 c₀ c₁).comp (measurable_pi_apply r)
  have hcompl : {z : Fin m → Fin 4 → ℝ | zt ≤ (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 c₀ c₁ (z r)} =
      {z : Fin m → Fin 4 → ℝ | (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 c₀ c₁ (z r) < zt}ᶜ := by
    ext z; simp [not_lt]
  rw [hcompl, measureReal_compl hmeas_lt, probReal_univ]
  linarith

/-- **Finite-sample counterexample refuting `thm:2d_test_unknown drift` (L807–815)**:
for `nₑ = 3, n = 1000, Δ = 1, α = 1/20`, constant drift basis `f ≡ (1, 1)`, true drift `θ = 0`,
and null diffusion `σ₁ = σ₂ = σ₁₀ = σ₂₀ = 1` (so all standing assumptions hold, including uniform
leverage `estLeverage2D f 3 1 r j l = 1/3 ≤ 1`), the sample-split 2D test `testEst2DReject` has
Type I error strictly greater than `α = 1/20`. -/
theorem exists_testEst2DReject_typeI_gt_alpha :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)),
      let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
      IsTimeDriftSDE2D X 0 (fun s ↦ WithLp.toLp 2 fun l ↦ (0 : Fin 2 → ℝ) l * f s l) 1 1 W ∧
        IsStandardBrownianVec W P ∧
        (∀ r j l, estLeverage2D f 3 1 r j l = 1 / 3) ∧
        P.real {ω | testEst2DReject f 1000 3 1 1 1 (1 / 20) X ω} > 1 / 20 := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 2
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  have hX : IsTimeDriftSDE2D W 0
      (fun s ↦ WithLp.toLp 2 fun l ↦ (0 : Fin 2 → ℝ) l * f s l) 1 1 W :=
    isTimeDriftSDE2D_iff.mpr ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  have hf_int : ∀ (a c : ℝ) (l : Fin 2), ∫ s in a..c, f s l = c - a := fun a c l ↦ by
    have hf1 : ∀ s : ℝ, f s l = 1 := fun _ ↦ by fin_cases l <;> rfl
    simp_rw [hf1]; simp
  have hlev : ∀ r j l, estLeverage2D f 3 1 r j l = 1 / 3 := fun r j l ↦ by
    rw [estLeverage2D_apply]
    simp_rw [hf_int]
    simp only [Fin.sum_univ_three, Nat.cast_add, Nat.cast_one, mul_one, Fin.val_zero, Fin.val_one,
      Fin.val_two, Nat.cast_zero, Nat.cast_ofNat]
    norm_num
  refine ⟨Ω, mΩ, P, W, W, hX, hW, hlev, ?_⟩
  let m : ℕ := 498
  let N : ℕ := 1000
  let B : Fin 2 → Fin N → Ω → ℝ := fun l k ω ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l) (uniformGrid 1 N) ω k
  have hB_ind := iIndepFun_norm_coord_and_l hW zero_lt_one N
  let U : Ω → ℝ × ℝ := fun ω ↦
    ((∑ k : Fin 3, B 0 ⟨k.1, by omega⟩ ω) / √3, (∑ k : Fin 3, B 1 ⟨k.1, by omega⟩ ω) / √3)
  let Z : Ω → Fin m → Fin 4 → ℝ := fun ω r ↦
    ![B 0 ⟨4 + 2 * r.1, by omega⟩ ω, B 0 ⟨4 + 2 * r.1 + 1, by omega⟩ ω,
      B 1 ⟨4 + 2 * r.1, by omega⟩ ω, B 1 ⟨4 + 2 * r.1 + 1, by omega⟩ ω]
  let γ : Measure ℝ := gaussianReal 0 1
  let μU : Measure (ℝ × ℝ) := γ.prod γ
  let π₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ γ
  let πZ : Measure (Fin m → Fin 4 → ℝ) := Measure.pi fun _ : Fin m ↦ π₄
  let S_U : Finset (Fin 2 × Fin N) :=
    Finset.univ.image (fun p : Fin 2 × Fin 3 ↦ (p.1, ⟨p.2.1, by omega⟩))
  let S_Z : Finset (Fin 2 × Fin N) :=
    Finset.univ.image (fun p : Fin 2 × Fin (2 * m) ↦ (p.1, ⟨4 + p.2.1, by omega⟩))
  have hSUZ_disj : Disjoint S_U S_Z := by
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    simp only [S_U, S_Z, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨⟨l₁, k₁⟩, rfl⟩
    rcases h2 with ⟨⟨l₂, k₂⟩, h⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
  have hU_Z_ind : IndepFun U Z P := by
    have hblk := hB_ind.indepFun_finset S_U S_Z hSUZ_disj
      (fun p ↦ (measurable_pi_apply p.2).comp (measurable_norm_coord hW 1 N p.1))
    let φU : (S_U → ℝ) → ℝ × ℝ := fun g ↦
      ((∑ k : Fin 3, g ⟨(0, ⟨k.1, by omega⟩),
          Finset.mem_image.mpr ⟨(0, k), Finset.mem_univ _, rfl⟩⟩) / √3,
       (∑ k : Fin 3, g ⟨(1, ⟨k.1, by omega⟩),
          Finset.mem_image.mpr ⟨(1, k), Finset.mem_univ _, rfl⟩⟩) / √3)
    let φZ : (S_Z → ℝ) → Fin m → Fin 4 → ℝ := fun g r ↦
      ![g ⟨(0, ⟨4 + 2 * r.1, by omega⟩),
            Finset.mem_image.mpr ⟨(0, ⟨2 * r.1, by omega⟩), Finset.mem_univ _, rfl⟩⟩,
        g ⟨(0, ⟨4 + 2 * r.1 + 1, by omega⟩),
            Finset.mem_image.mpr ⟨(0, ⟨2 * r.1 + 1, by omega⟩), Finset.mem_univ _, rfl⟩⟩,
        g ⟨(1, ⟨4 + 2 * r.1, by omega⟩),
            Finset.mem_image.mpr ⟨(1, ⟨2 * r.1, by omega⟩), Finset.mem_univ _, rfl⟩⟩,
        g ⟨(1, ⟨4 + 2 * r.1 + 1, by omega⟩),
            Finset.mem_image.mpr ⟨(1, ⟨2 * r.1 + 1, by omega⟩), Finset.mem_univ _, rfl⟩⟩]
    have hφU : Measurable φU := by dsimp only [φU]; fun_prop
    have hφZ : Measurable φZ :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun k ↦ by fin_cases k <;> fun_prop
    exact (hblk.comp hφU hφZ).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hU_law : HasLaw U μU P := by
    have hUl : ∀ l : Fin 2, HasLaw (fun ω ↦ (∑ k : Fin 3, B l ⟨k.1, by omega⟩ ω) / √3) γ P :=
      fun l ↦ by
        let g₃ : Fin 3 → Fin 2 × Fin N := fun k ↦ (l, ⟨k.1, by omega⟩)
        have hg₃_inj : Function.Injective g₃ := fun x y h ↦
          Fin.ext (congrArg (fun p : Fin 2 × Fin N ↦ p.2.1) h)
        have hind_l : iIndepFun (fun k : Fin 3 ↦ B l ⟨k.1, by omega⟩) P :=
          hB_ind.precomp hg₃_inj
        have hlaw_l : ∀ k : Fin 3, HasLaw (B l ⟨k.1, by omega⟩) γ P := fun k ↦
          hasLaw_norm_coord hW zero_lt_one N l ⟨k.1, by omega⟩
        have hc := hasLaw_linearComb_stdGaussian hind_l hlaw_l (fun _ : Fin 3 ↦ (√3)⁻¹)
        have hv1 : (⟨∑ _ : Fin 3, (√3)⁻¹ ^ 2,
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ : ℝ≥0) = 1 := by
          ext; simp [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        rw [hv1] at hc
        refine hc.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [← Finset.mul_sum, inv_mul_eq_div]
    have hU01_ind : IndepFun (fun ω ↦ (∑ k : Fin 3, B 0 ⟨k.1, by omega⟩ ω) / √3)
        (fun ω ↦ (∑ k : Fin 3, B 1 ⟨k.1, by omega⟩ ω) / √3) P := by
      let S₀ : Finset (Fin 2 × Fin N) := Finset.univ.image fun k : Fin 3 ↦ (0, ⟨k.1, by omega⟩)
      let S₁ : Finset (Fin 2 × Fin N) := Finset.univ.image fun k : Fin 3 ↦ (1, ⟨k.1, by omega⟩)
      have hd : Disjoint S₀ S₁ := by
        refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
        simp only [S₀, S₁, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; simp at h
      have hb := hB_ind.indepFun_finset S₀ S₁ hd
        (fun p ↦ (measurable_pi_apply p.2).comp (measurable_norm_coord hW 1 N p.1))
      let ψ₀ : (S₀ → ℝ) → ℝ := fun g ↦
        (∑ k : Fin 3, g ⟨(0, ⟨k.1, by omega⟩),
          Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩) / √3
      let ψ₁ : (S₁ → ℝ) → ℝ := fun g ↦
        (∑ k : Fin 3, g ⟨(1, ⟨k.1, by omega⟩),
          Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩) / √3
      have hψ₀ : Measurable ψ₀ := by dsimp only [ψ₀]; fun_prop
      have hψ₁ : Measurable ψ₁ := by dsimp only [ψ₁]; fun_prop
      exact (hb.comp hψ₀ hψ₁).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hU01_ind.hasLaw_prod (hUl 0) (hUl 1)
  have hZ_law : HasLaw Z πZ P := by
    let e : Fin m × Fin 4 → Fin 2 × Fin N := fun p ↦ match p.2 with
      | 0 => (0, ⟨4 + 2 * p.1.1, by omega⟩)
      | 1 => (0, ⟨4 + 2 * p.1.1 + 1, by omega⟩)
      | 2 => (1, ⟨4 + 2 * p.1.1, by omega⟩)
      | 3 => (1, ⟨4 + 2 * p.1.1 + 1, by omega⟩)
    have he_inj : Function.Injective e := by
      rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ hab
      fin_cases k₁ <;> fin_cases k₂ <;> simp only [e, Prod.mk.injEq, Fin.ext_iff] at hab <;>
        first | omega | (have : r₁ = r₂ := Fin.ext (by omega); simp [this])
    have hZ_flat : iIndepFun (fun p : Fin m × Fin 4 ↦ fun ω ↦ Z ω p.1 p.2) P :=
      (hB_ind.precomp he_inj).congr fun ⟨r, k⟩ ↦ Filter.Eventually.of_forall fun ω ↦ by
        fin_cases k <;> rfl
    have hZ_flat_law : ∀ p : Fin m × Fin 4, HasLaw (fun ω ↦ Z ω p.1 p.2) γ P := fun ⟨r, k⟩ ↦ by
      fin_cases k
      · exact hasLaw_norm_coord hW zero_lt_one N 0 ⟨4 + 2 * r.1, by omega⟩
      · exact hasLaw_norm_coord hW zero_lt_one N 0 ⟨4 + 2 * r.1 + 1, by omega⟩
      · exact hasLaw_norm_coord hW zero_lt_one N 1 ⟨4 + 2 * r.1, by omega⟩
      · exact hasLaw_norm_coord hW zero_lt_one N 1 ⟨4 + 2 * r.1 + 1, by omega⟩
    have hpi_flat : P.map (fun ω (p : Fin m × Fin 4) ↦ Z ω p.1 p.2) =
        Measure.pi fun _ : Fin m × Fin 4 ↦ γ := by
      rw [hZ_flat.map_fun_eq_pi_map fun p ↦ (hZ_flat_law p).aemeasurable]
      congr 1; funext p; exact (hZ_flat_law p).map_eq
    let eqv : (Σ _ : Fin m, Fin 4) ≃ Fin m × Fin 4 := Equiv.sigmaEquivProd (Fin m) (Fin 4)
    have hcurry := (TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin 4) ↦ γ)).comp
      (measurePreserving_piCongrLeft (fun _ : Σ _ : Fin m, Fin 4 ↦ γ) eqv.symm)
    have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun r ↦
      measurable_pi_iff.mpr fun k ↦ by
        fin_cases k
        · exact (measurable_pi_apply ⟨4 + 2 * r.1, by omega⟩).comp
            (measurable_norm_coord hW 1 N 0)
        · exact (measurable_pi_apply ⟨4 + 2 * r.1 + 1, by omega⟩).comp
            (measurable_norm_coord hW 1 N 0)
        · exact (measurable_pi_apply ⟨4 + 2 * r.1, by omega⟩).comp
            (measurable_norm_coord hW 1 N 1)
        · exact (measurable_pi_apply ⟨4 + 2 * r.1 + 1, by omega⟩).comp
            (measurable_norm_coord hW 1 N 1)
    have hZflat_meas : Measurable (fun ω (p : Fin m × Fin 4) ↦ Z ω p.1 p.2) :=
      measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp hZ_meas)
    let φc : (Fin m × Fin 4 → ℝ) → Fin m → Fin 4 → ℝ :=
      (MeasurableEquiv.piCurry (fun _ _ ↦ ℝ)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqv.symm)
    have hφc_meas : Measurable φc :=
      (MeasurableEquiv.piCurry (fun _ _ ↦ ℝ)).measurable.comp
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eqv.symm).measurable
    refine ⟨hZ_meas.aemeasurable, ?_⟩
    have hcomp : Z = φc ∘ (fun ω (p : Fin m × Fin 4) ↦ Z ω p.1 p.2) := by
      ext ω r k
      simp only [Function.comp_apply, φc, MeasurableEquiv.coe_piCurry,
        MeasurableEquiv.coe_piCongrLeft]
      rfl
    rw [hcomp, ← Measure.map_map hφc_meas hZflat_meas, hpi_flat]
    exact hcurry.map_eq
  have hUZ_law : HasLaw (fun ω ↦ (U ω, Z ω)) (μU.prod πZ) P :=
    hU_Z_ind.hasLaw_prod hU_law hZ_law
  let zt : ℝ := thresholdEst2D 1000 3 1 1 (1 / 20)
  let G : (ℝ × ℝ) × (Fin m → Fin 4 → ℝ) → ℝ := fun q ↦
    (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 (q.1.1 / √3) (q.1.2 / √3) (q.2 r)
  have hstat_eq : ∀ ω, statEst2D W f 1000 3 1 ω = G (U ω, Z ω) := fun ω ↦ by
    have hD3 : ∀ l : Fin 2, ∑ k : Fin 3,
        (∫ s in ((k.1 : ℝ) * ((1 : ℝ≥0) : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * ((1 : ℝ≥0) : ℝ)),
          f s l) ^ 2 ≠ 0 := fun l ↦ by
      simp_rw [hf_int]; simp
    have hincr : ∀ (r : Fin m) (j l : Fin 2),
        estCenteredIncr2D W f 3 1 r j l ω =
          B l ⟨4 + 2 * r.1 + j.1, by omega⟩ ω -
            ((∑ k : Fin 3, B l ⟨k.1, by omega⟩ ω) / √3) / √3 := fun r j l ↦ by
      have h := estCenteredIncr2D_eq_linearComb hX zero_lt_one 3 r.1 j l (hD3 l) N (by omega) ω
      simp_rw [NNReal.coe_one, hf_int] at h
      have h1 : ∀ l : Fin 2, σCoordU (1 : ℝ) 1 l = 1 := fun l ↦ by fin_cases l <;> rfl
      rw [h1 l, one_mul] at h
      have hsum3 : (∑ k : Fin 3, ((((k.1 + 1 : ℕ) : ℝ) * 1 - (k.1 : ℝ) * 1)) ^ 2) = 3 := by
        simp
      rw [hsum3] at h
      have hsub1 : ((((3 + 1 + 2 * r.1 + j.1 : ℕ) + 1 : ℕ) : ℝ) * 1 -
          ((3 + 1 + 2 * r.1 + j.1 : ℕ) : ℝ) * 1) = 1 := by push_cast; ring
      have hsubk : ∀ k : Fin 3, (((k.1 + 1 : ℕ) : ℝ) * 1 - (k.1 : ℝ) * 1) = 1 := fun k ↦ by
        push_cast; ring
      simp_rw [hsub1, hsubk, one_mul] at h
      rw [h]
      have hsq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      change B l ⟨4 + 2 * r.1 + j.1, by omega⟩ ω -
          1 / 3 * ∑ k : Fin 3, B l ⟨k.1, by omega⟩ ω = _
      rw [div_div, hsq3]; ring
    rw [statEst2D_apply]
    have hcoeff : (2 / (((1000 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) - 1)) = 1 / (m : ℝ) := by norm_num [m]
    rw [hcoeff]
    change (1 / (m : ℝ)) * ∑ r : Fin m, estPairDetSq2D W f 3 1 r ω =
      (1 / (m : ℝ)) * ∑ r : Fin m, quadDet4 ((U ω).1 / √3) ((U ω).2 / √3) (Z ω r)
    refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [estPairDetSq2D_apply, hincr r 0 0, hincr r 1 1, hincr r 0 1, hincr r 1 0]
    simp [quadDet4, U, Z]
  -- Evaluate `P.real {testEst2DReject}` via `μU.prod πZ` and Tonelli on `E`.
  let A : Set ((ℝ × ℝ) × (Fin m → Fin 4 → ℝ)) := {q | zt ≤ G q}
  have hG_meas : Measurable G := by
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    have hz : ∀ k : Fin 4, Measurable (fun q : (ℝ × ℝ) × (Fin m → Fin 4 → ℝ) ↦ q.2 r k) :=
      fun k ↦ (measurable_pi_apply k).comp ((measurable_pi_apply r).comp measurable_snd)
    have hc0 : Measurable (fun q : (ℝ × ℝ) × (Fin m → Fin 4 → ℝ) ↦ q.1.1 / √3) :=
      (measurable_fst.comp measurable_fst).div_const _
    have hc1 : Measurable (fun q : (ℝ × ℝ) × (Fin m → Fin 4 → ℝ) ↦ q.1.2 / √3) :=
      (measurable_snd.comp measurable_fst).div_const _
    exact ((((hz 0).sub hc0).mul ((hz 3).sub hc1)).sub
      (((hz 2).sub hc1).mul ((hz 1).sub hc0))).pow_const 2
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hG_meas
  have hpre_eq : {ω | testEst2DReject f 1000 3 1 1 1 (1 / 20) W ω} =
      (fun ω ↦ (U ω, Z ω)) ⁻¹' A := by
    ext ω; simp only [mem_ofPred_eq, testEst2DReject_iff, mem_preimage, A, hstat_eq ω, zt]
  have hP_eq : P.real ((fun ω ↦ (U ω, Z ω)) ⁻¹' A) = (μU.prod πZ).real A := by
    rw [← hUZ_law.map_eq, map_measureReal_apply_of_aemeasurable hUZ_law.aemeasurable hA_meas]
  rw [hpre_eq, hP_eq]
  let E : Set (ℝ × ℝ) := {u | 3 ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 10}
  have hE_meas : MeasurableSet E :=
    have hnorm2 : Measurable (fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2) :=
      (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
    (measurableSet_le measurable_const hnorm2).inter (measurableSet_le hnorm2 measurable_const)
  have htonelli : (μU.prod πZ) A ≥
      ENNReal.ofReal (5993 / 10043) * μU E := by
    rw [Measure.prod_apply hA_meas]
    calc ENNReal.ofReal (5993 / 10043) * μU E
        = ∫⁻ _u in E, ENNReal.ofReal (5993 / 10043) ∂μU := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ u in E, πZ (Prod.mk u ⁻¹' A) ∂μU := by
          refine setLIntegral_mono' hE_meas fun u hu ↦ ?_
          have hc := cond_prob_avg_quadDet4_ge (u.1 / √3) (u.2 / √3)
            (by rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith [hu.1])
            (by rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith [hu.2])
          have hslice : Prod.mk u ⁻¹' A =
              {z : Fin m → Fin 4 → ℝ | zt ≤ (1 / (m : ℝ)) *
                ∑ r : Fin m, quadDet4 (u.1 / √3) (u.2 / √3) (z r)} := rfl
          rw [hslice, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top πZ _)]
          exact hc
      _ ≤ ∫⁻ u, πZ (Prod.mk u ⁻¹' A) ∂μU := setLIntegral_le_lintegral E _
  have hR_law : μU.map (fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2) = expMeasure (1 / 2) := by
    have hcomp2 : (fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2) ∘ MeasurableEquiv.finTwoArrow =
        fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2 := by ext y; simp [Fin.sum_univ_two]
    dsimp only [μU]
    rw [← (measurePreserving_finTwoArrow γ).map_eq,
      Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
      hcomp2, TauCeti.Probability.map_sum_sq_pi_gaussianReal 1]
    simp [TauCeti.Probability.chiSquaredMeasure_two]
  have hE_real : μU.real E ≥ 1 / 8 - 1024 / 59049 := by
    have : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) :=
      isProbabilityMeasure_expMeasure (by norm_num)
    have hE_pre : E = (fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2) ⁻¹' Icc 3 10 := rfl
    have hIcc_ge : (expMeasure (1 / 2 : ℝ)).real (Ioc 3 10) ≤
        (expMeasure (1 / 2 : ℝ)).real (Icc 3 10) :=
      measureReal_mono Ioc_subset_Icc_self
    have hIoc_eq : (expMeasure (1 / 2 : ℝ)).real (Ioc 3 10) =
        Real.exp (-3 / 2) - Real.exp (-5) := by
      have hdiff : Ioi (3 : ℝ) \ Ioi 10 = Ioc 3 10 := by
        ext x; simp [mem_Ioc]
      rw [← hdiff,
        measureReal_sdiff (μ := expMeasure (1 / 2 : ℝ))
          (Ioi_subset_Ioi (by norm_num : (3 : ℝ) ≤ 10)) measurableSet_Ioi,
        TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2) 3,
        TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2) 10]
      norm_num
    have hmapE : μU.real E = (expMeasure (1 / 2 : ℝ)).real (Icc 3 10) := by
      rw [hE_pre, ← map_measureReal_apply (by fun_prop) measurableSet_Icc, hR_law]
    have hexp_lo : (1 / 8 : ℝ) ≤ Real.exp (-3 / 2) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 3
      rw [← Real.exp_nat_mul] at h3; norm_num at h3 ⊢; linarith
    have hexp_hi : Real.exp (-5) ≤ 1024 / 59049 := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have h10 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) h1 10
      rw [← Real.exp_nat_mul] at h10; norm_num at h10
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 59049 / 1024) h10
      rw [← Real.exp_neg] at hinv; norm_num at hinv; linarith
    linarith [hmapE, hIcc_ge, hIoc_eq]
  have hprod_ge : (5993 / 10043 : ℝ) * μU.real E ≤ (μU.prod πZ).real A := by
    rw [measureReal_def, measureReal_def]
    have hle := ENNReal.toReal_mono (measure_ne_top (μU.prod πZ) A) htonelli
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hle
    exact hle
  have hnum : (1 / 20 : ℝ) < (5993 / 10043 : ℝ) * (1 / 8 - 1024 / 59049) := by norm_num
  nlinarith

end Counterexample2DUnknownDrift

end Papers.arxiv_2307_10888
