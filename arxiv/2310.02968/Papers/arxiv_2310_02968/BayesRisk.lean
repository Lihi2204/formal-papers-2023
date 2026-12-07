module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.EstimatorMSE

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Hierarchical Bayes Risk Infrastructure and Population Posterior Optimality

Shared Gaussian atom orthogonality and Bayes-optimality infrastructure for `TwoLevelBayesSetup`,
together with exact integrated Bayes risk, $L^2$ posterior-mean optimality, and two-sided
asymptotic Bayes risk rate bounds for the population function $g$ in `arXiv:2310.02968v3`
under standard Lean axioms.

## Source correspondence
From `bodytext.tex` and `proofs_v5.tex`:
- Theorem 1 (`\label{thm:lbbayesriskg}`, `bodytext.tex:105-114`, Sec. S.2 `proofs_v5.tex:243-326`):
  `TwoLevelBayesSetup.bayesRisk_postMeanG`, `TwoLevelBayesSetup.bayesRisk_postMeanG_le`,
  `TwoLevelBayesSetup.iInf_bayesRisk_popFunc_eq`, `bayesRisk_popFunc_rate`, and
  `iInf_bayesRisk_popFunc_rate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

section Helpers

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Split a finite sum over `Fin m` into the `0`-th index and the remaining indices when
`0 < m`. -/
theorem sum_fin_split_zero {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ j : Fin m, f j) = f ⟨0, hm⟩ + ∑ j : Fin m, if j.1 = 0 then 0 else f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hm⟩)]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ if j.1 = 0 then 0 else f j)
    (Finset.mem_univ ⟨0, hm⟩)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp [hj0]

/-- Sum over `Fin m` of a piecewise constant equal to `a` at index `0` and `b` elsewhere. -/
theorem sum_fin_ite_val_eq_zero {m : ℕ} (hm : 0 < m) (a b : ℝ) :
    (∑ j : Fin m, if j.1 = 0 then a else b) = a + ((m - 1 : ℕ) : ℝ) * b := by
  rw [sum_fin_split_zero hm]
  simp only [↓reduceIte]
  congr 1
  have hcard : (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin m ↦ if j.1 = 0 then (0 : ℝ) else if j.1 = 0 then a else b)
    (Finset.mem_univ ⟨0, hm⟩)]
  simp only [↓reduceIte, zero_add]
  have hconst : ∀ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
      (if j.1 = 0 then (0 : ℝ) else if j.1 = 0 then a else b) = b := by
    intro j hj
    have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [hj0]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]

/-- Square of `n ^ (-(1 / 2))` equals `n⁻¹` for `1 ≤ n`. -/
theorem rpow_neg_half_sq_eq_inv {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
  norm_num
  exact Real.rpow_neg_one (n : ℝ)

/-- Finite linear combination of independent standard normal random variables is centered Gaussian
with variance equal to the sum of squared coefficients. -/
theorem hasLaw_finset_sum_mul_stdGaussian {ι : Type*} [IsProbabilityMeasure P]
    {Z : ι → Ω → ℝ} (hZ : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (s : Finset ι) (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, c i * Z i ω)
      (gaussianReal 0 (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _))) P := by
  classical
  let Z' : ι → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (Z i)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hZ'_ae : ∀ i, Z i =ᵐ[P] Z' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hZ'_ind : iIndepFun Z' P := hZ.congr hZ'_ae
  have hlaw' : ∀ i, HasLaw (Z' i) (gaussianReal 0 1) P :=
    fun i ↦ (hlaw i).congr (hZ'_ae i).symm
  have hs' : HasLaw (fun ω ↦ ∑ i ∈ s, c i * Z' i ω)
      (gaussianReal 0 (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _))) P := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        exact ⟨aemeasurable_const, by simp⟩
    | @insert i₀ s' hi₀ ih =>
        simp only [Finset.sum_insert hi₀]
        have hdisj : Disjoint ({i₀} : Set ι) (s' : Set ι) :=
          Set.disjoint_singleton_left.mpr (by simpa using hi₀)
        have hind_blk := indep_blockSigma_of_disjoint hZ'_ind hZ'_meas hdisj
        have hm1 : Measurable[blockSigma Z' {i₀}] (fun ω ↦ c i₀ * Z' i₀ ω) :=
          measurable_const.mul (measurable_blockSigma_of_mem (Set.mem_singleton i₀))
        have hm2 : Measurable[blockSigma Z' (s' : Set ι)]
            (fun ω ↦ ∑ i ∈ s', c i * Z' i ω) :=
          Finset.measurable_sum s' fun i hi ↦
            measurable_const.mul (measurable_blockSigma_of_mem hi)
        have hind_fun : IndepFun (fun ω ↦ c i₀ * Z' i₀ ω)
            (fun ω ↦ ∑ i ∈ s', c i * Z' i ω) P := by
          rw [indepFun_iff_measure_inter_preimage_eq_mul]
          intro A B hA hB
          rw [Indep_iff] at hind_blk
          exact hind_blk _ _ (hm1 hA) (hm2 hB)
        have hhead0 := gaussianReal_const_mul (hlaw' i₀) (c i₀)
        have hhead : HasLaw (fun ω ↦ c i₀ * Z' i₀ ω)
            (gaussianReal 0 (NNReal.mk (c i₀ ^ 2) (sq_nonneg _))) P := by
          refine ⟨hhead0.aemeasurable, hhead0.map_eq.trans ?_⟩
          rw [mul_zero, mul_one]
        have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_fun hhead ih
        have hadd : ((fun ω ↦ c i₀ * Z' i₀ ω) + fun ω ↦ ∑ i ∈ s', c i * Z' i ω) =
            fun ω ↦ c i₀ * Z' i₀ ω + ∑ i ∈ s', c i * Z' i ω := rfl
        rw [hadd, add_zero] at hmap
        exact ⟨hhead.aemeasurable.add ih.aemeasurable, hmap⟩
  refine hs'.congr ?_
  filter_upwards [ae_ball_iff s.countable_toSet |>.mpr fun i _ ↦ hZ'_ae i] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]

/-- Square integrability and exact second moment for a centered Gaussian random variable. -/
theorem integrable_and_integral_sq_of_hasLaw_centered_gaussian
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (v : ℝ) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by simp)).integrable_norm_pow
      two_ne_zero
    simpa [Real.norm_eq_abs, sq_abs] using h
  refine ⟨hX.integrable_fun_comp hsq, ?_⟩
  rw [show (fun ω ↦ X ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X from rfl,
    hX.integral_comp hsq.aestronglyMeasurable, integral_sq_gaussianReal]
  ring

/-- Almost-sure square summability from summable coordinate second moments. -/
theorem ae_summable_sq_of_summable_integral_sq {c : ℕ → Ω → ℝ}
    (hc_meas : ∀ k, AEMeasurable (c k) P)
    (hc_int : ∀ k, Integrable (fun ω ↦ c k ω ^ 2) P)
    (hc_sum : Summable (fun k ↦ ∫ ω, c k ω ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun k ↦ c k ω ^ 2) := by
  let c' : ℕ → Ω → ℝ := fun k ↦ (hc_meas k).mk (c k)
  have hc'_meas : ∀ k, Measurable (c' k) := fun k ↦ (hc_meas k).measurable_mk
  have hc'_ae : ∀ k, c k =ᵐ[P] c' k := fun k ↦ (hc_meas k).ae_eq_mk
  have hg_meas : ∀ k : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (c' k ω ^ 2)) :=
    fun k ↦ ENNReal.measurable_ofReal.comp ((hc'_meas k).pow_const 2)
  have hlint : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (c' k ω ^ 2) ∂P =
      ENNReal.ofReal (∑' k : ℕ, ∫ ω, c k ω ^ 2 ∂P) := by
    rw [lintegral_tsum fun k ↦ (hg_meas k).aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hc_sum]
    refine tsum_congr fun k ↦ ?_
    have hint' : Integrable (fun ω ↦ c' k ω ^ 2) P :=
      (hc_int k).congr ((hc'_ae k).fun_comp (fun x : ℝ ↦ x ^ 2))
    have hint_eq : ∫ ω, c' k ω ^ 2 ∂P = ∫ ω, c k ω ^ 2 ∂P :=
      integral_congr_ae ((hc'_ae k).symm.fun_comp (fun x : ℝ ↦ x ^ 2))
    rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all P fun _ ↦ sq_nonneg _)]
  have hlt : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (c' k ω ^ 2) ∂P < ⊤ :=
    hlint ▸ ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hg_meas) hlt.ne, ae_all_iff.mpr hc'_ae]
    with ω hω hcω
  refine (ENNReal.summable_toReal hω.ne).congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ← hcω k]

/-- Parseval square-integrability and expected squared norm from summable basis coordinate
second moments. -/
theorem integrable_and_integral_norm_sq_of_coord_sq {u : Ω → L2Unit}
    (ψ : HilbertBasis ℕ ℝ L2Unit) (hu : AEStronglyMeasurable u P)
    (hint : ∀ k : ℕ, Integrable (fun ω ↦ ⟪u ω, ψ k⟫_ℝ ^ 2) P)
    (hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 2 ∂P)) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 2) P ∧
      ∫ ω, ‖u ω‖ ^ 2 ∂P = ∑' k : ℕ, ∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 2 ∂P := by
  have hlint0 := hilbertBasis_lintegral_norm_sub_sq P ψ hu 0
  simp only [sub_zero, inner_zero_left] at hlint0
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (‖u ω‖ ^ 2) ∂P =
      ENNReal.ofReal (∑' k : ℕ, ∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 2 ∂P) := by
    rw [hlint0, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum]
    exact tsum_congr fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all P fun _ ↦ sq_nonneg _)).symm
  have hu_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hu.norm.pow 2)
      (ae_of_all P fun _ ↦ sq_nonneg _)).mp (hlint_eq ▸ ENNReal.ofReal_ne_top)
  refine ⟨hu_int, ?_⟩
  have h0 := hilbertBasis_integral_norm_sub_sq P ψ hu 0 (by simpa only [sub_zero] using hu_int)
  simpa only [sub_zero, inner_zero_left] using h0

/-- Independent standard normal family `(ζ_k, ξ^{(j)}_k, Z^{(j)}_k)` of `TwoLevelBayesSetup`. -/
def bayesBaseAtoms (B : TwoLevelBayesSetup m Ω P) :
    ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → Ω → ℝ :=
  Sum.elim B.ζ
    (Sum.elim (fun p ω ↦ B.ξ p.1 p.2 ω) (fun p ω ↦ B.wienerCoord p.1 p.2 ω))

/-- Definitional unfolding of `bayesBaseAtoms`. -/
theorem bayesBaseAtoms_def (B : TwoLevelBayesSetup m Ω P) :
    bayesBaseAtoms B =
      Sum.elim B.ζ
        (Sum.elim (fun p ω ↦ B.ξ p.1 p.2 ω) (fun p ω ↦ B.wienerCoord p.1 p.2 ω)) := by
  rfl

/-- Marginal standard normal law for every atom in `bayesBaseAtoms B`. -/
theorem bayesBaseAtoms_hasLaw (B : TwoLevelBayesSetup m Ω P)
    (a : ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ))) :
    HasLaw (bayesBaseAtoms B a) (gaussianReal 0 1) P := by
  rcases a with k | (p | p)
  · exact B.hζ_law k
  · exact B.hξ_law p.1 p.2
  · have h := (B.hW.toIsIndepPreBrownian.coord p.1).hasLaw_wienerIntegralL2_orthonormal 1
      B.ψ.orthonormal p.2
    simpa only [bayesBaseAtoms, Sum.elim_inr, ← B.wienerCoord_def] using h

/-- Joint mutual independence of all atoms in `bayesBaseAtoms B`. -/
theorem bayesBaseAtoms_iIndepFun (B : TwoLevelBayesSetup m Ω P) :
    iIndepFun (bayesBaseAtoms B) P := by
  refine B.h_bayes_indep.congr fun a ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  rcases a with k | (p | p)
  · rfl
  · rfl
  · simp [bayesBaseAtoms, B.wienerCoord_def]

private lemma bayesBaseAtoms_isGaussianProcess (B : TwoLevelBayesSetup m Ω P) :
    IsGaussianProcess (bayesBaseAtoms B) P where
  hasGaussianLaw I :=
    iIndepFun.hasGaussianLaw (fun i : I ↦ (bayesBaseAtoms_hasLaw B i.1).hasGaussianLaw)
      ((bayesBaseAtoms_iIndepFun B).precomp Subtype.val_injective)

/-- Zero-covariance orthogonality for finite linear combinations of `bayesBaseAtoms B`. -/
private lemma integral_mul_comp_eq_zero_of_cov_eq_zero (B : TwoLevelBayesSetup m Ω P)
    {E : Ω → ℝ} {IE : Finset (ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)))}
    {cE : ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ}
    (hE_eq : ∀ ω, E ω = ∑ a ∈ IE, cE a * bayesBaseAtoms B a ω)
    {Y : Ω → Fin m → ℕ → ℝ}
    {IY : Fin m → ℕ → Finset (ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)))}
    {cY : Fin m → ℕ → ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ}
    (hY_eq : ∀ ω j r, Y ω j r = ∑ a ∈ IY j r, cY j r a * bayesBaseAtoms B a ω)
    (hcov : ∀ j r, cov[E, fun ω ↦ Y ω j r; P] = 0)
    {φ : (Fin m → ℕ → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hE_int : Integrable E P) (hφ_int : Integrable (fun ω ↦ φ (Y ω)) P) :
    ∫ ω, E ω * φ (Y ω) ∂P = 0 := by
  have := B.isProbabilityMeasure
  classical
  have hZ := bayesBaseAtoms_isGaussianProcess B
  let W : Unit ⊕ (Fin m × ℕ) → Ω → ℝ :=
    Sum.elim (fun _ ↦ E) (fun p ω ↦ Y ω p.1 p.2)
  have hW_gp : IsGaussianProcess W P := by
    refine hZ.of_isGaussianProcess fun s ↦ ?_
    rcases s with ⟨⟩ | ⟨j, r⟩
    · let L : (IE → ℝ) →L[ℝ] ℝ :=
        (∑ a : IE, cE a.1 • LinearMap.proj a).toContinuousLinearMap
      refine ⟨IE, L, fun ω ↦ ?_⟩
      change E ω = L _
      rw [hE_eq ω]
      simp [L, Finset.sum_attach IE (fun a ↦ cE a * bayesBaseAtoms B a ω)]
    · let L : (IY j r → ℝ) →L[ℝ] ℝ :=
        (∑ a : IY j r, cY j r a.1 • LinearMap.proj a).toContinuousLinearMap
      refine ⟨IY j r, L, fun ω ↦ ?_⟩
      change Y ω j r = L _
      rw [hY_eq ω j r]
      simp [L, Finset.sum_attach (IY j r) (fun a ↦ cY j r a * bayesBaseAtoms B a ω)]
  have hind_proc : IndepFun (fun ω (_ : Unit) ↦ E ω) (fun ω (p : Fin m × ℕ) ↦ Y ω p.1 p.2) P :=
    hW_gp.indepFun_of_covariance_eq_zero (fun _ ↦ hE_int.aemeasurable)
      (fun p ↦ hW_gp.aemeasurable (Sum.inr p)) fun _ p ↦ hcov p.1 p.2
  have hm_unit : Measurable (fun f : Unit → ℝ ↦ f ()) := measurable_pi_apply ()
  have hm_mat : Measurable (fun (g : Fin m × ℕ → ℝ) (j : Fin m) (r : ℕ) ↦ g (j, r)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun r ↦
      (measurable_pi_apply (j, r) : Measurable (fun g : Fin m × ℕ → ℝ ↦ g (j, r)))
  have hind_EY : IndepFun E Y P := hind_proc.comp hm_unit hm_mat
  have hind_Eφ : IndepFun E (fun ω ↦ φ (Y ω)) P :=
    hind_EY.comp measurable_id hφ_meas
  have hE_zero : ∫ ω, E ω ∂P = 0 := by
    have hE_fun : E = fun ω ↦ ∑ a ∈ IE, cE a * bayesBaseAtoms B a ω := funext hE_eq
    have hsum_int : ∀ s : Finset (ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ))),
        Integrable (fun ω ↦ ∑ a ∈ s, cE a * bayesBaseAtoms B a ω) P ∧
          ∫ ω, (∑ a ∈ s, cE a * bayesBaseAtoms B a ω) ∂P =
            ∑ a ∈ s, ∫ ω, cE a * bayesBaseAtoms B a ω ∂P := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨integrable_const 0, by simp⟩
      | @insert a s' ha ih =>
          have hint1 : Integrable (fun ω ↦ cE a * bayesBaseAtoms B a ω) P :=
            ((bayesBaseAtoms_hasLaw B a).hasGaussianLaw.integrable).const_mul _
          simp only [Finset.sum_insert ha]
          exact ⟨hint1.add ih.1, by rw [integral_add hint1 ih.1, ih.2]⟩
    rw [hE_fun, (hsum_int IE).2]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_const_mul, (bayesBaseAtoms_hasLaw B a).integral_eq, integral_id_gaussianReal,
      mul_zero]
  change ∫ ω, (E * fun ω ↦ φ (Y ω)) ω ∂P = 0
  rw [hind_Eφ.integral_mul_eq_mul_integral hE_int.aestronglyMeasurable hφ_int.aestronglyMeasurable,
    hE_zero, zero_mul]

private lemma cov_finset_sum_bayesBaseAtoms (B : TwoLevelBayesSetup m Ω P)
    (I J : Finset (ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ))))
    (c d : ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ) :
    cov[fun ω ↦ ∑ a ∈ I, c a * bayesBaseAtoms B a ω,
        fun ω ↦ ∑ b ∈ J, d b * bayesBaseAtoms B b ω; P] =
      ∑ a ∈ I ∩ J, c a * d a := by
  have := B.isProbabilityMeasure
  classical
  have hmem : ∀ a, MemLp (bayesBaseAtoms B a) 2 P :=
    fun a ↦ (bayesBaseAtoms_hasLaw B a).hasGaussianLaw.memLp_two
  have hsum1 : (fun ω ↦ ∑ a ∈ I, c a * bayesBaseAtoms B a ω) =
      ∑ a ∈ I, fun ω ↦ c a * bayesBaseAtoms B a ω := by
    ext ω; simp only [Finset.sum_apply]
  have hsum2 : (fun ω ↦ ∑ b ∈ J, d b * bayesBaseAtoms B b ω) =
      ∑ b ∈ J, fun ω ↦ d b * bayesBaseAtoms B b ω := by
    ext ω; simp only [Finset.sum_apply]
  rw [hsum1, hsum2, covariance_sum_sum' (X := fun a ω ↦ c a * bayesBaseAtoms B a ω)
    (Y := fun b ω ↦ d b * bayesBaseAtoms B b ω)
    (fun a _ ↦ (hmem a).const_mul (c a)) (fun b _ ↦ (hmem b).const_mul (d b))]
  have hterm : ∀ a b,
      cov[fun ω ↦ c a * bayesBaseAtoms B a ω, fun ω ↦ d b * bayesBaseAtoms B b ω; P] =
        if a = b then c a * d a else 0 := by
    intro a b
    rw [covariance_const_mul_left, covariance_const_mul_right]
    by_cases hab : a = b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, hab, covariance_self (hmem b).aemeasurable,
        (bayesBaseAtoms_hasLaw B b).variance_eq, variance_id_gaussianReal]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
        ((bayesBaseAtoms_iIndepFun B).indepFun hab).covariance_eq_zero (hmem a) (hmem b)]
      ring
  simp_rw [hterm]
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_ite_eq J a (fun _ ↦ c a * d a),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- Canonical coordinate version of `bayesObsMatrix` expressed directly in `bayesBaseAtoms B`. -/
def bayesObsAtomMat (B : TwoLevelBayesSetup m Ω P) (n : ℕ) (ω : Ω) (j : Fin m)
    (r : ℕ) : ℝ :=
  √(B.lam r : ℝ) * bayesBaseAtoms B (Sum.inl r) ω +
    √(B.tlam r : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, r))) ω +
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, r))) ω

/-- Definitional unfolding of `bayesObsAtomMat`. -/
theorem bayesObsAtomMat_def (B : TwoLevelBayesSetup m Ω P) (n : ℕ) (ω : Ω) (j : Fin m)
    (r : ℕ) :
    bayesObsAtomMat B n ω j r =
      √(B.lam r : ℝ) * bayesBaseAtoms B (Sum.inl r) ω +
        √(B.tlam r : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, r))) ω +
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, r))) ω := by
  rfl

/-- Almost-sure equality between `bayesObsMatrix` and `bayesObsAtomMat`. -/
theorem bayesObsMatrix_ae_eq_atomMat (B : TwoLevelBayesSetup m Ω P) (n : ℕ) :
    B.bayesObsMatrix n =ᵐ[P] bayesObsAtomMat B n := by
  filter_upwards [B.bayes_coords_ae_eq n] with ω hω
  ext j r
  exact hω.2.2 j r

private def obsAtomFinset (m : ℕ) (j : Fin m) (r : ℕ) :
    Finset (ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ))) :=
  {Sum.inl r, Sum.inr (Sum.inl (j, r)), Sum.inr (Sum.inr (j, r))}

private def obsAtomCoeff (B : TwoLevelBayesSetup m Ω P) (n : ℕ) (j : Fin m) (r : ℕ) :
    ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ := fun a ↦
  if a = Sum.inl r then √(B.lam r : ℝ)
  else if a = Sum.inr (Sum.inl (j, r)) then √(B.tlam r : ℝ)
  else if a = Sum.inr (Sum.inr (j, r)) then (n : ℝ) ^ (-(1 / 2 : ℝ))
  else 0

private lemma bayesObsAtomMat_eq_sum (B : TwoLevelBayesSetup m Ω P) (n : ℕ) (ω : Ω)
    (j : Fin m) (r : ℕ) :
    bayesObsAtomMat B n ω j r =
      ∑ a ∈ obsAtomFinset m j r, obsAtomCoeff B n j r a * bayesBaseAtoms B a ω := by
  classical
  dsimp [bayesObsAtomMat, obsAtomFinset, obsAtomCoeff]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [↓reduceIte, reduceCtorEq, Sum.inr.injEq]
  ring

/-- Finset of all base atoms appearing at frequency mode `k` across `m` subjects. -/
def modeAtomFinset (m k : ℕ) : Finset (ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ))) :=
  insert (Sum.inl k)
    ((Finset.univ.image fun j : Fin m ↦ Sum.inr (Sum.inl (j, k))) ∪
      (Finset.univ.image fun j : Fin m ↦ Sum.inr (Sum.inr (j, k))))

/-- Decomposition of a sum over `modeAtomFinset m k` into population, subject, and noise
parts. -/
theorem sum_modeAtomFinset (m k : ℕ) (f : ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ) :
    (∑ a ∈ modeAtomFinset m k, f a) =
      f (Sum.inl k) +
        (∑ j : Fin m, f (Sum.inr (Sum.inl (j, k)))) +
        (∑ j : Fin m, f (Sum.inr (Sum.inr (j, k)))) := by
  have hnot : (Sum.inl k : ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ))) ∉
      (Finset.univ.image fun j : Fin m ↦ Sum.inr (Sum.inl (j, k))) ∪
        (Finset.univ.image fun j : Fin m ↦ Sum.inr (Sum.inr (j, k))) := by simp
  have hdisj : Disjoint
      (Finset.univ.image fun j : Fin m ↦ (Sum.inr (Sum.inl (j, k)) :
        ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ))))
      (Finset.univ.image fun j : Fin m ↦ Sum.inr (Sum.inr (j, k))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    cases h
  dsimp [modeAtomFinset]
  rw [Finset.sum_insert hnot, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1),
    add_assoc]

private lemma inter_modeAtomFinset_obsAtomFinset (m k : ℕ) (j : Fin m) :
    modeAtomFinset m k ∩ obsAtomFinset m j k = obsAtomFinset m j k := by
  refine Finset.inter_eq_right.mpr fun x hx ↦ ?_
  simp only [obsAtomFinset, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  · exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))

private lemma disjoint_modeAtomFinset_obsAtomFinset {m k r : ℕ} (hrk : r ≠ k) (j : Fin m) :
    Disjoint (modeAtomFinset m k) (obsAtomFinset m j r) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [obsAtomFinset, Finset.mem_insert, Finset.mem_singleton] at hx2
  simp only [modeAtomFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hx1
  rcases hx2 with rfl | rfl | rfl
  · rcases hx1 with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact hrk (Sum.inl.inj h)
    · cases h
    · cases h
  · rcases hx1 with h | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact hrk (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2.symm
    · cases h
  · rcases hx1 with h | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · exact hrk (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2.symm

/-- Exact covariance between a mode-`k` linear combination of `bayesBaseAtoms` and entry `(j, r)`
of `bayesObsAtomMat`. -/
theorem cov_modeAtom_obsAtom (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (k : ℕ) (j : Fin m)
    (r : ℕ) (c : ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ) :
    cov[fun ω ↦ ∑ a ∈ modeAtomFinset m k, c a * bayesBaseAtoms B a ω,
        fun ω ↦ bayesObsAtomMat B n ω j r; P] =
      if r = k then
        c (Sum.inl k) * √(B.lam k : ℝ) +
          c (Sum.inr (Sum.inl (j, k))) * √(B.tlam k : ℝ) +
          c (Sum.inr (Sum.inr (j, k))) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
      else 0 := by
  rw [funext (fun ω ↦ bayesObsAtomMat_eq_sum B n ω j r), cov_finset_sum_bayesBaseAtoms]
  by_cases hrk : r = k
  · subst hrk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inter_modeAtomFinset_obsAtomFinset]
    dsimp [obsAtomFinset]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [obsAtomCoeff, ↓reduceIte, reduceCtorEq, Sum.inr.injEq]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk,
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_modeAtomFinset_obsAtomFinset hrk j),
      Finset.sum_empty]

/-- General Hilbert-space Bayes optimality from coordinate-wise zero-covariance orthogonality. -/
private lemma bayesRisk_le_of_coord_orth (B : TwoLevelBayesSetup m Ω P) {n : ℕ}
    {target : Ω → L2Unit} (htarget_aem : AEStronglyMeasurable target P)
    {fhat₀ : (Fin m → ℕ → ℝ) → L2Unit} (hf₀_meas : StronglyMeasurable fhat₀)
    (hf₀_int : Integrable (fun ω ↦ ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖ ^ 2) P)
    (horth : ∀ (fhat : (Fin m → ℕ → ℝ) → L2Unit), StronglyMeasurable fhat →
      Integrable (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - target ω‖ ^ 2) P →
      ∀ k : ℕ,
        ∫ ω, ⟪fhat (B.bayesObsMatrix n ω) - fhat₀ (B.bayesObsMatrix n ω), B.ψ k⟫_ℝ *
          ⟪B.ψ k, fhat₀ (B.bayesObsMatrix n ω) - target ω⟫_ℝ ∂P = 0)
    {fhat : (Fin m → ℕ → ℝ) → L2Unit} (hf_meas : StronglyMeasurable fhat)
    (hf_int : Integrable (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - target ω‖ ^ 2) P) :
    ∫ ω, ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖fhat (B.bayesObsMatrix n ω) - target ω‖ ^ 2 ∂P := by
  have := B.isProbabilityMeasure
  let u : Ω → L2Unit := fun ω ↦ fhat (B.bayesObsMatrix n ω) - fhat₀ (B.bayesObsMatrix n ω)
  let v : Ω → L2Unit := fun ω ↦ fhat₀ (B.bayesObsMatrix n ω) - target ω
  let w : Ω → L2Unit := fun ω ↦ fhat (B.bayesObsMatrix n ω) - target ω
  have hu_aem : AEStronglyMeasurable u P :=
    (hf_meas.aestronglyMeasurable.comp_aemeasurable (B.aemeasurable_bayesObsMatrix n)).sub
      (hf₀_meas.aestronglyMeasurable.comp_aemeasurable (B.aemeasurable_bayesObsMatrix n))
  have hv_aem : AEStronglyMeasurable v P :=
    (hf₀_meas.aestronglyMeasurable.comp_aemeasurable (B.aemeasurable_bayesObsMatrix n)).sub
      htarget_aem
  have hu_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P := by
    refine Integrable.mono' ((hf_int.const_mul 2).add (hf₀_int.const_mul 2))
      (hu_aem.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsub : u ω = w ω - v ω := by dsimp [u, v, w]; abel
    have htri : ‖w ω - v ω‖ ≤ ‖w ω‖ + ‖v ω‖ := norm_sub_le _ _
    have hsq : ‖u ω‖ ^ 2 ≤ (‖w ω‖ + ‖v ω‖) ^ 2 := by
      rw [hsub]; exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    dsimp only [Pi.add_apply, w, v] at hsq ⊢
    linarith [sq_nonneg (‖fhat (B.bayesObsMatrix n ω) - target ω‖ -
      ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖)]
  let cross : ℕ → Ω → ℝ := fun k ω ↦ ⟪u ω, B.ψ k⟫_ℝ * ⟪B.ψ k, v ω⟫_ℝ
  have hcross_aem : ∀ k : ℕ, AEStronglyMeasurable (cross k) P := fun k ↦
    (hu_aem.inner aestronglyMeasurable_const).mul (aestronglyMeasurable_const.inner hv_aem)
  have hcoord_of : ∀ {z : Ω → L2Unit}, AEStronglyMeasurable z P →
      Integrable (fun ω ↦ ‖z ω‖ ^ 2) P →
      (∀ k : ℕ, Integrable (fun ω ↦ ⟪z ω, B.ψ k⟫_ℝ ^ 2) P) ∧
        Summable (fun k : ℕ ↦ ∫ ω, ⟪z ω, B.ψ k⟫_ℝ ^ 2 ∂P) := by
    intro z hz_aem hz_int
    have hlint := hilbertBasis_lintegral_norm_sub_sq P B.ψ hz_aem 0
    simp only [sub_zero, inner_zero_left] at hlint
    have htop : (∫⁻ ω, ENNReal.ofReal (‖z ω‖ ^ 2) ∂P) ≠ ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable (hz_aem.norm.pow 2)
        (ae_of_all P fun _ ↦ sq_nonneg _)).mpr hz_int
    have hne : ∀ k : ℕ, (∫⁻ ω, ENNReal.ofReal (⟪z ω, B.ψ k⟫_ℝ ^ 2) ∂P) ≠ ⊤ := by
      intro k
      have hle : (∫⁻ ω, ENNReal.ofReal (⟪z ω, B.ψ k⟫_ℝ ^ 2) ∂P) ≤
          ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (⟪z ω, B.ψ j⟫_ℝ ^ 2) ∂P :=
        le_tsum (fun j ↦ ∫⁻ ω, ENNReal.ofReal (⟪z ω, B.ψ j⟫_ℝ ^ 2) ∂P) k
      rw [← hlint] at hle
      exact (lt_of_le_of_lt hle htop.lt_top).ne
    have hint : ∀ k : ℕ, Integrable (fun ω ↦ ⟪z ω, B.ψ k⟫_ℝ ^ 2) P := fun k ↦
      (lintegral_ofReal_ne_top_iff_integrable ((hz_aem.inner aestronglyMeasurable_const).pow 2)
        (ae_of_all P fun _ ↦ sq_nonneg _)).mp (hne k)
    refine ⟨hint, (ENNReal.summable_toReal (hlint ▸ htop)).congr fun k ↦ ?_⟩
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
      ((hint k).aestronglyMeasurable)).symm
  obtain ⟨hu_coord_int, hu_summ⟩ := hcoord_of hu_aem hu_int
  obtain ⟨hv_coord_int, hv_summ⟩ := hcoord_of hv_aem hf₀_int
  have hcross_le : ∀ k ω, ‖cross k ω‖ ≤
      (1 / 2) * ⟪u ω, B.ψ k⟫_ℝ ^ 2 + (1 / 2) * ⟪v ω, B.ψ k⟫_ℝ ^ 2 := fun k ω ↦ by
    dsimp only [cross]
    have hcomm : ⟪B.ψ k, v ω⟫_ℝ = ⟪v ω, B.ψ k⟫_ℝ := real_inner_comm _ _
    rw [Real.norm_eq_abs, abs_mul, hcomm]
    linarith [sq_nonneg (|⟪u ω, B.ψ k⟫_ℝ| - |⟪v ω, B.ψ k⟫_ℝ|),
      sq_abs (⟪u ω, B.ψ k⟫_ℝ), sq_abs (⟪v ω, B.ψ k⟫_ℝ)]
  have hcross_int : ∀ k : ℕ, Integrable (cross k) P := fun k ↦
    Integrable.mono' (((hu_coord_int k).const_mul (1 / 2)).add
      ((hv_coord_int k).const_mul (1 / 2))) (hcross_aem k)
      (Filter.Eventually.of_forall fun ω ↦ hcross_le k ω)
  have hnorm_cross_summ : Summable (fun k : ℕ ↦ ∫ ω, ‖cross k ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hu_summ.mul_left (1 / 2)).add (hv_summ.mul_left (1 / 2)))
    calc ∫ ω, ‖cross k ω‖ ∂P
        ≤ ∫ ω, ((1 / 2) * ⟪u ω, B.ψ k⟫_ℝ ^ 2 + (1 / 2) * ⟪v ω, B.ψ k⟫_ℝ ^ 2) ∂P :=
            integral_mono (hcross_int k).norm
              (((hu_coord_int k).const_mul (1 / 2)).add ((hv_coord_int k).const_mul (1 / 2)))
              (hcross_le k)
      _ = (1 / 2) * (∫ ω, ⟪u ω, B.ψ k⟫_ℝ ^ 2 ∂P) +
            (1 / 2) * (∫ ω, ⟪v ω, B.ψ k⟫_ℝ ^ 2 ∂P) := by
            rw [integral_add ((hu_coord_int k).const_mul _) ((hv_coord_int k).const_mul _),
              integral_const_mul, integral_const_mul]
  have hinner_eq : (fun ω ↦ ⟪u ω, v ω⟫_ℝ) = fun ω ↦ ∑' k : ℕ, cross k ω := by
    funext ω; exact (B.ψ.tsum_inner_mul_inner (u ω) (v ω)).symm
  have hinner_int : Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P := by
    refine Integrable.mono' ((hu_int.const_mul (1 / 2)).add (hf₀_int.const_mul (1 / 2)))
      (hu_aem.inner hv_aem) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcs : ‖⟪u ω, v ω⟫_ℝ‖ ≤ ‖u ω‖ * ‖v ω‖ := abs_real_inner_le_norm (u ω) (v ω)
    dsimp only [Pi.add_apply, v] at hcs ⊢
    linarith [sq_nonneg (‖u ω‖ - ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖)]
  have hinner_zero : ∫ ω, ⟪u ω, v ω⟫_ℝ ∂P = 0 := by
    have h := integral_tsum_of_summable_integral_norm hcross_int hnorm_cross_summ
    rw [← hinner_eq] at h
    rw [← h]
    have hz : (fun k : ℕ ↦ ∫ ω, cross k ω ∂P) = fun _ ↦ 0 :=
      funext fun k ↦ horth fhat hf_meas hf_int k
    rw [hz, tsum_zero]
  have hpyth : (fun ω ↦ ‖w ω‖ ^ 2) =
      fun ω ↦ (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) + 2 * ⟪u ω, v ω⟫_ℝ := by
    funext ω
    have hw : w ω = u ω + v ω := by dsimp [u, v, w]; abel
    rw [hw, norm_add_sq_real]; ring
  have hint_eq : ∫ ω, ‖w ω‖ ^ 2 ∂P =
      ((∫ ω, ‖u ω‖ ^ 2 ∂P) + (∫ ω, ‖v ω‖ ^ 2 ∂P)) + 2 * (∫ ω, ⟪u ω, v ω⟫_ℝ ∂P) := by
    have huv_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) P := hu_int.add hf₀_int
    rw [hpyth, integral_add huv_int (hinner_int.const_mul 2),
      integral_add hu_int hf₀_int, integral_const_mul]
  have hu_nonneg : 0 ≤ ∫ ω, ‖u ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  dsimp only [v, w] at hint_eq hu_nonneg hinner_zero ⊢
  linarith

/-- Shared reduction of Bayes optimality to mode-atom zero covariance. -/
theorem bayesRisk_le_of_atom_residual (B : TwoLevelBayesSetup m Ω P) {n : ℕ}
    {target : Ω → L2Unit} (htarget_aem : AEStronglyMeasurable target P)
    {fhat₀ : (Fin m → ℕ → ℝ) → L2Unit} (hf₀_meas : StronglyMeasurable fhat₀)
    (hf₀_int : Integrable (fun ω ↦ ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖ ^ 2) P)
    {Eatom : ℕ → Ω → ℝ} {cE : ℕ → ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ}
    (hE_sum : ∀ k ω, Eatom k ω = ∑ a ∈ modeAtomFinset m k, cE k a * bayesBaseAtoms B a ω)
    (hE_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, ⟪B.ψ k, fhat₀ (B.bayesObsMatrix n ω) - target ω⟫_ℝ = Eatom k ω)
    (hE_int : ∀ k : ℕ, Integrable (Eatom k) P)
    (hcov : ∀ (k : ℕ) (j : Fin m) (r : ℕ),
      cov[Eatom k, fun ω ↦ bayesObsAtomMat B n ω j r; P] = 0)
    {fhat : (Fin m → ℕ → ℝ) → L2Unit} (hf_meas : StronglyMeasurable fhat)
    (hf_int : Integrable (fun ω ↦ ‖fhat (B.bayesObsMatrix n ω) - target ω‖ ^ 2) P) :
    ∫ ω, ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖fhat (B.bayesObsMatrix n ω) - target ω‖ ^ 2 ∂P := by
  have := B.isProbabilityMeasure
  refine bayesRisk_le_of_coord_orth B htarget_aem hf₀_meas hf₀_int ?_ hf_meas hf_int
  intro ghat hghat_meas hghat_int k
  let φ : (Fin m → ℕ → ℝ) → ℝ := fun Y ↦ ⟪ghat Y - fhat₀ Y, B.ψ k⟫_ℝ
  have hφ_meas : Measurable φ :=
    ((hghat_meas.sub hf₀_meas).inner stronglyMeasurable_const).measurable
  have hφ_obs_aem : AEStronglyMeasurable (fun ω ↦ φ (B.bayesObsMatrix n ω)) P :=
    hφ_meas.aestronglyMeasurable.comp_aemeasurable (B.aemeasurable_bayesObsMatrix n)
  have hφ_sq_int : Integrable (fun ω ↦ φ (B.bayesObsMatrix n ω) ^ 2) P := by
    refine Integrable.mono' ((hghat_int.const_mul 2).add (hf₀_int.const_mul 2))
      (hφ_obs_aem.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm
      (ghat (B.bayesObsMatrix n ω) - fhat₀ (B.bayesObsMatrix n ω)) (B.ψ k)
    rw [B.ψ.orthonormal.1 k, mul_one] at hcs
    have htri : ‖ghat (B.bayesObsMatrix n ω) - fhat₀ (B.bayesObsMatrix n ω)‖ ≤
        ‖ghat (B.bayesObsMatrix n ω) - target ω‖ +
          ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖ := by
      simpa [sub_sub_sub_cancel_right] using
        norm_sub_le (ghat (B.bayesObsMatrix n ω) - target ω)
          (fhat₀ (B.bayesObsMatrix n ω) - target ω)
    have hsq : φ (B.bayesObsMatrix n ω) ^ 2 ≤
        (‖ghat (B.bayesObsMatrix n ω) - target ω‖ +
          ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖) ^ 2 := by
      rw [← sq_abs (φ (B.bayesObsMatrix n ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcs.trans htri) 2
    dsimp only [Pi.add_apply] at hsq ⊢
    linarith [sq_nonneg (‖ghat (B.bayesObsMatrix n ω) - target ω‖ -
      ‖fhat₀ (B.bayesObsMatrix n ω) - target ω‖)]
  have hφ_obs_int : Integrable (fun ω ↦ φ (B.bayesObsMatrix n ω)) P := by
    refine Integrable.mono' ((hφ_sq_int.const_mul (1 / 2)).add (integrable_const (1 / 2)))
      hφ_obs_aem (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    linarith [sq_nonneg (|φ (B.bayesObsMatrix n ω)| - 1), sq_abs (φ (B.bayesObsMatrix n ω))]
  have hφ_atom_int : Integrable (fun ω ↦ φ (bayesObsAtomMat B n ω)) P :=
    hφ_obs_int.congr (by filter_upwards [bayesObsMatrix_ae_eq_atomMat B n] with ω hω; rw [hω])
  have hae_prod :
      (fun ω ↦ φ (B.bayesObsMatrix n ω) *
        ⟪B.ψ k, fhat₀ (B.bayesObsMatrix n ω) - target ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ Eatom k ω * φ (bayesObsAtomMat B n ω) := by
    filter_upwards [hE_ae, bayesObsMatrix_ae_eq_atomMat B n] with ω hE hY
    rw [hE k, hY, mul_comm]
  rw [integral_congr_ae hae_prod]
  exact integral_mul_comp_eq_zero_of_cov_eq_zero B (hE_sum k) (bayesObsAtomMat_eq_sum B n)
    (hcov k) hφ_meas (hE_int k) hφ_atom_int

end Helpers

/-! ### 1. Exact Bayes Risk and Posterior Mean Optimality for Population Function $g$ (Theorem 1) -/

namespace TwoLevelBayesSetup

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def popResidualAtom (B : TwoLevelBayesSetup m Ω P) (n k : ℕ) (ω : Ω) : ℝ :=
  let s : ℝ := (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) /
    ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))
  (s - 1) * √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
    (s / (m : ℝ)) * ∑ j : Fin m,
      (√(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω +
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω)

private def popAtomCoeff (B : TwoLevelBayesSetup m Ω P) (n k : ℕ) :
    ℕ ⊕ ((Fin m × ℕ) ⊕ (Fin m × ℕ)) → ℝ :=
  let s : ℝ := (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) /
    ((n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))
  fun a ↦ match a with
  | Sum.inl r => if r = k then (s - 1) * √(B.lam k : ℝ) else 0
  | Sum.inr (Sum.inl p) => if p.2 = k then (s / (m : ℝ)) * √(B.tlam k : ℝ) else 0
  | Sum.inr (Sum.inr p) => if p.2 = k then (s / (m : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) else 0

private lemma popResidualAtom_eq_sum (B : TwoLevelBayesSetup m Ω P) (n k : ℕ) (ω : Ω) :
    popResidualAtom B n k ω =
      ∑ a ∈ modeAtomFinset m k, popAtomCoeff B n k a * bayesBaseAtoms B a ω := by
  rw [sum_modeAtomFinset]
  dsimp [popResidualAtom, popAtomCoeff]
  simp only [↓reduceIte, Finset.mul_sum]
  conv_rhs => rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma popResidualAtom_eq_sub (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (k : ℕ) (ω : Ω) :
    postMeanGCoord B.lam B.tlam m n k (bayesObsAtomMat B n ω) -
      √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω = popResidualAtom B n k ω := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp [popResidualAtom]
  rw [postMeanGCoord_def, allSubjMean_def]
  dsimp [bayesObsAtomMat]
  have hsum : (∑ j : Fin m,
      (√(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
        √(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω +
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω)) =
      (m : ℝ) * (√(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω) +
        ∑ j : Fin m, (√(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω +
          ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω) := by
    have hterm : (fun j : Fin m ↦
        √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
          √(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω +
          ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω) =
        fun j : Fin m ↦ √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω +
          (√(B.tlam k : ℝ) * bayesBaseAtoms B (Sum.inr (Sum.inl (j, k))) ω +
            ((n : ℝ) ^ (-(1 / 2 : ℝ))) * bayesBaseAtoms B (Sum.inr (Sum.inr (j, k))) ω) := by
      ext j; ring
    rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hterm j, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hm_pos.ne']
  ring

private lemma popResidual_hasLaw (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (k : ℕ) :
    HasLaw (popResidualAtom B n k)
      (gaussianReal 0
        (NNReal.mk
          (((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
            ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹))
          (by positivity))) P := by
  have := B.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_eq : popResidualAtom B n k =
      fun ω ↦ ∑ a ∈ modeAtomFinset m k, popAtomCoeff B n k a * bayesBaseAtoms B a ω :=
    funext (popResidualAtom_eq_sum B n k)
  have hlaw0 := hasLaw_finset_sum_mul_stdGaussian (bayesBaseAtoms_iIndepFun B)
    (bayesBaseAtoms_hasLaw B) (modeAtomFinset m k) (popAtomCoeff B n k)
  have hvar : ((∑ a ∈ modeAtomFinset m k, NNReal.mk (popAtomCoeff B n k a ^ 2) (sq_nonneg _) :
      ℝ≥0) : ℝ) =
      ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
        ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹) := by
    rw [NNReal.coe_sum, sum_modeAtomFinset]
    simp only [NNReal.coe_mk, popAtomCoeff, ↓reduceIte, mul_pow,
      Real.sq_sqrt (B.lam k).coe_nonneg, Real.sq_sqrt (B.tlam k).coe_nonneg,
      rpow_neg_half_sq_eq_inv hn]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hden1 : (n : ℝ) * (B.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) ≠ 0 := by
      positivity
    have hden2 : (m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹ ≠ 0 := by positivity
    field_simp [hm_pos.ne', hn_pos.ne', hden1, hden2]
    ring
  rw [hsum_eq]
  refine ⟨hlaw0.aemeasurable, hlaw0.map_eq.trans ?_⟩
  congr 1; ext; exact hvar

private lemma summable_popRiskTerm (B : TwoLevelBayesSetup m Ω P) (n : ℕ) :
    Summable (fun k : ℕ ↦
      ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
        ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) B.summable_lam
  have hadd_pos : 0 < (B.tlam k : ℝ) + (n : ℝ)⁻¹ :=
    add_pos_of_pos_of_nonneg (NNReal.coe_pos.mpr (B.htlam.pos k)) (by positivity)
  have hden : (B.tlam k : ℝ) + (n : ℝ)⁻¹ ≤
      (m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹ := by
    linarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (B.lam k).coe_nonneg]
  calc ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
        ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹)
      ≤ ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) / ((B.tlam k : ℝ) + (n : ℝ)⁻¹) :=
          div_le_div_of_nonneg_left (by positivity) hadd_pos hden
    _ = (B.lam k : ℝ) := mul_div_cancel_right₀ _ hadd_pos.ne'

private lemma popResidual_ae_eq (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (∀ᵐ ω ∂P, ∀ k : ℕ,
      ⟪B.ψ k, postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω⟫_ℝ =
        popResidualAtom B n k ω) := by
  have := B.isProbabilityMeasure
  let targetTerm : ℕ → ℝ := fun k ↦
    ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
      ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹)
  have htarget_sum : Summable targetTerm := B.summable_popRiskTerm n
  let c : ℕ → Ω → ℝ := fun k ω ↦ postMeanGCoord B.lam B.tlam m n k (B.bayesObsMatrix n ω)
  have hc_meas : ∀ k : ℕ, AEMeasurable (c k) P := by
    intro k
    have hm_coord : Measurable (fun Y : Fin m → ℕ → ℝ ↦ postMeanGCoord B.lam B.tlam m n k Y) := by
      simp_rw [postMeanGCoord_def]
      exact measurable_const.mul (measurable_allSubjMean k)
    exact hm_coord.comp_aemeasurable (B.aemeasurable_bayesObsMatrix n)
  have hpop_law : ∀ k : ℕ,
      HasLaw (fun ω ↦ √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω)
        (gaussianReal 0 (B.lam k)) P := by
    intro k
    have h1 := gaussianReal_const_mul (B.hζ_law k) √(B.lam k : ℝ)
    refine ⟨h1.aemeasurable, h1.map_eq.trans ?_⟩
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt (B.lam k).coe_nonneg]
  have hc_int_val : ∀ k : ℕ, Integrable (fun ω ↦ c k ω ^ 2) P ∧
      ∫ ω, c k ω ^ 2 ∂P ≤ 2 * targetTerm k + 2 * (B.lam k : ℝ) := by
    intro k
    have hres :=
      integrable_and_integral_sq_of_hasLaw_centered_gaussian (popResidual_hasLaw B hm hn k)
    have hpop := integrable_and_integral_sq_of_hasLaw_centered_gaussian (hpop_law k)
    have hae_c : c k =ᵐ[P] fun ω ↦
        popResidualAtom B n k ω + √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω := by
      filter_upwards [bayesObsMatrix_ae_eq_atomMat B n] with ω hY
      dsimp only [c]; rw [hY, ← popResidualAtom_eq_sub B hm k ω]; ring
    have hc_int : Integrable (fun ω ↦ c k ω ^ 2) P := by
      refine Integrable.mono' ((hres.1.const_mul 2).add (hpop.1.const_mul 2))
        ((hc_meas k).aestronglyMeasurable.pow 2) ?_
      filter_upwards [hae_c] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), hω]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg
        (popResidualAtom B n k ω - √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω)]
    refine ⟨hc_int, ?_⟩
    have hint_le : ∫ ω, c k ω ^ 2 ∂P ≤
        ∫ ω, (2 * popResidualAtom B n k ω ^ 2 +
          2 * (√(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω) ^ 2) ∂P := by
      refine integral_mono_ae hc_int ((hres.1.const_mul 2).add (hpop.1.const_mul 2)) ?_
      filter_upwards [hae_c] with ω hω; rw [hω]
      nlinarith [sq_nonneg
        (popResidualAtom B n k ω - √(B.lam k : ℝ) * bayesBaseAtoms B (Sum.inl k) ω)]
    rw [integral_add (hres.1.const_mul 2) (hpop.1.const_mul 2), integral_const_mul,
      integral_const_mul, hres.2, hpop.2] at hint_le
    exact hint_le
  have hc_sum_int : Summable (fun k : ℕ ↦ ∫ ω, c k ω ^ 2 ∂P) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (hc_int_val k).2) ((htarget_sum.mul_left 2).add (B.summable_lam.mul_left 2))
  have hc_ae_sum : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ c k ω ^ 2) :=
    ae_summable_sq_of_summable_integral_sq hc_meas (fun k ↦ (hc_int_val k).1) hc_sum_int
  filter_upwards [hc_ae_sum, B.bayes_coords_ae_eq n, bayesObsMatrix_ae_eq_atomMat B n]
    with ω hcsum hω hY k
  rw [real_inner_comm, inner_sub_left, postMeanG_def, inner_hilbertSeries_right B.ψ hcsum k]
  change c k ω - ⟪B.popFunc ω, B.ψ k⟫_ℝ = _
  dsimp only [c]
  rw [hY, hω.1 k]
  exact popResidualAtom_eq_sub B hm k ω

private lemma popResidual_cov_obsAtom_eq_zero (B : TwoLevelBayesSetup m Ω P) {n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℕ) (j : Fin m) (r : ℕ) :
    cov[popResidualAtom B n k, fun ω ↦ bayesObsAtomMat B n ω j r; P] = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [funext (popResidualAtom_eq_sum B n k), cov_modeAtom_obsAtom]
  by_cases hrk : r = k
  · subst hrk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [popAtomCoeff, ↓reduceIte]
    have hden : (n : ℝ) * (B.tlam r : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (B.lam r : ℝ) ≠ 0 := by
      positivity
    have h1 : ∀ a b : ℝ, (a * b) * b = a * b ^ 2 := fun a b ↦ by ring
    rw [h1 _ √(B.lam r : ℝ), h1 _ √(B.tlam r : ℝ), h1 _ ((n : ℝ) ^ (-(1 / 2 : ℝ))),
      Real.sq_sqrt (B.lam r).coe_nonneg, Real.sq_sqrt (B.tlam r).coe_nonneg,
      rpow_neg_half_sq_eq_inv hn]
    field_simp [hm_pos.ne', hn_pos.ne', hden]
    ring
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hrk

/-- **Exact Integrated Bayes Risk of the Population Posterior Mean** (`\label{thm:lbbayesriskg}`):
under the hierarchical Bayesian model `B`, the posterior mean estimator `postMeanG` has finite
integrated squared error equal to
$$\sum_{k=0}^{\infty} \frac{\lambda_k (\tilde\lambda_k + n^{-1})}{m \lambda_k + \tilde\lambda_k +
  n^{-1}}.$$ -/
theorem bayesRisk_postMeanG (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Integrable (fun ω ↦ ‖postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P ∧
      ∫ ω, ‖postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P =
        ∑' k : ℕ, ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
          ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹) := by
  have := B.isProbabilityMeasure
  let targetTerm : ℕ → ℝ := fun k ↦
    ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
      ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹)
  have htarget_sum : Summable targetTerm := B.summable_popRiskTerm n
  let u : Ω → L2Unit := fun ω ↦ postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω
  have hpop_aem : AEStronglyMeasurable B.popFunc P := by
    rw [funext B.popFunc_def]
    exact aestronglyMeasurable_karhunenLoeve B.ψ 0 B.lam fun k ↦ (B.hζ_law k).aemeasurable
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_postMeanG B.ψ B.lam B.tlam n).aestronglyMeasurable.comp_aemeasurable
      (B.aemeasurable_bayesObsMatrix n)).sub hpop_aem
  have hcoord : ∀ k : ℕ,
      Integrable (fun ω ↦ ⟪u ω, B.ψ k⟫_ℝ ^ 2) P ∧
        ∫ ω, ⟪u ω, B.ψ k⟫_ℝ ^ 2 ∂P = targetTerm k := by
    intro k
    have hae : (fun ω ↦ ⟪u ω, B.ψ k⟫_ℝ) =ᵐ[P] popResidualAtom B n k := by
      filter_upwards [popResidual_ae_eq B hm hn] with ω hω
      rw [real_inner_comm]; exact hω k
    exact integrable_and_integral_sq_of_hasLaw_centered_gaussian
      ((popResidual_hasLaw B hm hn k).congr hae)
  have hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, B.ψ k⟫_ℝ ^ 2 ∂P) :=
    htarget_sum.congr fun k ↦ ((hcoord k).2).symm
  obtain ⟨hu_int, hu_val⟩ :=
    integrable_and_integral_norm_sq_of_coord_sq B.ψ hu (fun k ↦ (hcoord k).1) hsum
  exact ⟨hu_int, hu_val.trans (tsum_congr fun k ↦ (hcoord k).2)⟩

/-- **Bayes Optimality of the Population Posterior Mean** (`\label{thm:lbbayesriskg}`):
for any square-integrable strongly measurable estimator `ghat` of `B.popFunc`, the integrated
squared error of `postMeanG` is at most that of `ghat`. -/
theorem bayesRisk_postMeanG_le (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ghat : (Fin m → ℕ → ℝ) → L2Unit} (hghat_meas : StronglyMeasurable ghat)
    (hghat_int :
      Integrable (fun ω ↦ ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P) :
    ∫ ω, ‖postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P := by
  have := B.isProbabilityMeasure
  have hpop_aem : AEStronglyMeasurable B.popFunc P := by
    rw [funext B.popFunc_def]
    exact aestronglyMeasurable_karhunenLoeve B.ψ 0 B.lam fun k ↦ (B.hζ_law k).aemeasurable
  exact bayesRisk_le_of_atom_residual B hpop_aem
    (stronglyMeasurable_postMeanG B.ψ B.lam B.tlam n) (bayesRisk_postMeanG B hm hn).1
    (popResidualAtom_eq_sum B n) (popResidual_ae_eq B hm hn)
    (fun k ↦ (popResidual_hasLaw B hm hn k).hasGaussianLaw.integrable)
    (popResidual_cov_obsAtom_eq_zero B hm hn) hghat_meas hghat_int

/-- Exact infimum characterization of the population Bayes risk (`\label{thm:lbbayesriskg}`). -/
theorem iInf_bayesRisk_popFunc_eq (B : TwoLevelBayesSetup m Ω P) {n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    (⨅ ghat : {ghat : (Fin m → ℕ → ℝ) → L2Unit //
        StronglyMeasurable ghat ∧
          Integrable (fun ω ↦ ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P},
      ∫ ω, ‖ghat.1 (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P) =
      ∫ ω, ‖postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P := by
  let g₀ : {ghat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable ghat ∧
        Integrable (fun ω ↦ ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P} :=
    ⟨postMeanG B.ψ B.lam B.tlam n, stronglyMeasurable_postMeanG B.ψ B.lam B.tlam n,
      (bayesRisk_postMeanG B hm hn).1⟩
  have hne : Nonempty {ghat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable ghat ∧
        Integrable (fun ω ↦ ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P} := ⟨g₀⟩
  have hbdd : BddBelow (Set.range fun ghat : {ghat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable ghat ∧
        Integrable (fun ω ↦ ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P} ↦
      ∫ ω, ‖ghat.1 (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P) :=
    ⟨0, by rintro _ ⟨ghat, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  exact le_antisymm (ciInf_le hbdd g₀)
    (le_ciInf fun ghat ↦ bayesRisk_postMeanG_le B hm hn ghat.2.1 ghat.2.2)

end TwoLevelBayesSetup

/-- **Two-Sided Asymptotic Bayes Risk Rate for Population Function $g$**
(`\label{thm:lbbayesriskg}`). -/
theorem bayesRisk_popFunc_rate {α c₁ c₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (B : TwoLevelBayesSetup m Ω P),
      B.α = α → B.c₁ = c₁ → B.c₂ = c₂ →
        B.αtilde = αtilde → B.d₁ = d₁ → B.d₂ = d₂ →
        C₁ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          ∫ ω, ‖postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P ∧
        ∫ ω, ‖postMeanG B.ψ B.lam B.tlam n (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P ≤
          C₂ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁ hd₂
  obtain ⟨c_lo, hc_lo, hharm_lo⟩ := Real.le_tsum_weighted_rpow_div (c₂ := c₂) hα hc₁
  obtain ⟨c_hi, hc_hi, hharm_hi⟩ := Real.tsum_weighted_rpow_div_le hα hc₁ hc₂_pos.le
  let c₀ : ℝ := c₁ * d₁ / (c₂ + d₂ + 1)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let S_tilde : ℝ := d₂ * ∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))
  have hsum_rpow_tilde : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) := by
    simpa only [show -(1 + 2 * αtilde) = -1 - 2 * αtilde by ring] using
      Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * αtilde)
  have hS_tilde_pos : 0 < S_tilde := by
    dsimp [S_tilde]
    have h0 : (0 : ℝ) < (((0 : ℕ) : ℝ) + 1) ^ (-1 - 2 * αtilde) := by positivity
    have hle : (((0 : ℕ) : ℝ) + 1) ^ (-1 - 2 * αtilde) ≤
        ∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) :=
      hsum_rpow_tilde.le_tsum 0 fun _ _ ↦ by positivity
    exact mul_pos hd₂_pos (lt_of_lt_of_le h0 hle)
  refine ⟨(1 / 2) * min c₀ c_lo, by positivity, max S_tilde c_hi, by positivity, ?_⟩
  intro m n hm hn Ω _ P B hBα hBc₁ hBc₂ hBαt hBd₁ hBd₂
  subst hBα hBc₁ hBc₂ hBαt hBd₁ hBd₂
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnm_ge1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by push_cast; nlinarith
  rw [(B.bayesRisk_postMeanG hm hn).2]
  let term : ℕ → ℝ := fun k ↦
    ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) /
      ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹)
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun _ ↦ by positivity
  have hterm_sum : Summable term := B.summable_popRiskTerm n
  have hlam_bd := ((isPolyDecay_iff B.lam B.α B.c₁ B.c₂).mp B.hlam).2.2
  have htlam_bd := ((isPolyDecay_iff B.tlam B.αtilde B.d₁ B.d₂).mp B.htlam).2.2
  have hharm_bounds := hharm_hi (fun k ↦ (B.lam k).coe_nonneg)
    (fun k ↦ (hlam_bd k).1) (fun k ↦ (hlam_bd k).2) hnm_ge1
  have hharm_lo_bound := hharm_lo (fun k ↦ (hlam_bd k).1) (fun k ↦ (hlam_bd k).2) hnm_ge1
  refine ⟨?_, ?_⟩
  · have h0_le : term 0 ≤ ∑' k : ℕ, term k := hterm_sum.le_tsum 0 fun _ _ ↦ hterm_nn _
    have h0_ge : c₀ * (m : ℝ)⁻¹ ≤ term 0 := by
      have hlam0_lo : B.c₁ ≤ (B.lam 0 : ℝ) := by simpa using (hlam_bd 0).1
      have hlam0_hi : (B.lam 0 : ℝ) ≤ B.c₂ := by simpa using (hlam_bd 0).2
      have htlam0_lo : B.d₁ ≤ (B.tlam 0 : ℝ) := by simpa using (htlam_bd 0).1
      have htlam0_hi : (B.tlam 0 : ℝ) ≤ B.d₂ := by simpa using (htlam_bd 0).2
      have hn_inv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
      have hnum : B.c₁ * B.d₁ ≤ (B.lam 0 : ℝ) * ((B.tlam 0 : ℝ) + (n : ℝ)⁻¹) :=
        mul_le_mul hlam0_lo (by linarith [inv_pos.mpr hn_pos]) hd₁.le (B.lam 0).coe_nonneg
      have hden : (m : ℝ) * (B.lam 0 : ℝ) + (B.tlam 0 : ℝ) + (n : ℝ)⁻¹ ≤
          (B.c₂ + B.d₂ + 1) * (m : ℝ) := by nlinarith
      dsimp [term, c₀]
      rw [← one_div (m : ℝ), div_mul_div_comm, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc B.c₁ * B.d₁ * ((m : ℝ) * (B.lam 0 : ℝ) + (B.tlam 0 : ℝ) + (n : ℝ)⁻¹)
          ≤ ((B.lam 0 : ℝ) * ((B.tlam 0 : ℝ) + (n : ℝ)⁻¹)) * ((B.c₂ + B.d₂ + 1) * (m : ℝ)) :=
              mul_le_mul hnum hden (by positivity) (by positivity)
        _ = (B.lam 0 : ℝ) * ((B.tlam 0 : ℝ) + (n : ℝ)⁻¹) * ((B.c₂ + B.d₂ + 1) * (m : ℝ)) := by
              ring
    have hpt_ge : ∀ k : ℕ,
        (B.lam k : ℝ) / (1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ)) ≤ term k := by
      intro k
      dsimp [term]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have hnonneg : 0 ≤ (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) ^ 2 * (B.tlam k : ℝ) := by positivity
      calc (B.lam k : ℝ) * ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹)
          ≤ (B.lam k : ℝ) * ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹) +
              (n : ℝ) * (m : ℝ) * (B.lam k : ℝ) ^ 2 * (B.tlam k : ℝ) :=
                le_add_of_nonneg_right hnonneg
        _ = ((B.lam k : ℝ) * ((B.tlam k : ℝ) + (n : ℝ)⁻¹)) *
              (1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)) := by
              field_simp [hn_pos.ne']; ring
    have hharm_le_sum :
        c_lo * ((n * m : ℕ) : ℝ) ^ (-(2 * B.α) / (1 + 2 * B.α)) ≤ ∑' k : ℕ, term k :=
      hharm_lo_bound.trans (hharm_bounds.1.tsum_le_tsum hpt_ge hterm_sum)
    have hmin1 : min c₀ c_lo ≤ c₀ := min_le_left c₀ c_lo
    have hmin2 : min c₀ c_lo ≤ c_lo := min_le_right c₀ c_lo
    have h1 : (1 / 2) * min c₀ c_lo * (m : ℝ)⁻¹ ≤ (1 / 2) * (∑' k : ℕ, term k) := by
      nlinarith [inv_nonneg.mpr hm_pos.le]
    have h2 : (1 / 2) * min c₀ c_lo * ((n * m : ℕ) : ℝ) ^ (-(2 * B.α) / (1 + 2 * B.α)) ≤
        (1 / 2) * (∑' k : ℕ, term k) := by
      nlinarith [Real.rpow_nonneg (zero_le_one.trans hnm_ge1) (-(2 * B.α) / (1 + 2 * B.α))]
    linarith
  · let g_up : ℕ → ℝ := fun k ↦
      (m : ℝ)⁻¹ * (B.tlam k : ℝ) +
        (B.lam k : ℝ) / (1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ))
    have hg_up_sum : Summable g_up :=
      (B.summable_tlam.mul_left (m : ℝ)⁻¹).add hharm_bounds.1
    have hpt_le : ∀ k : ℕ, term k ≤ g_up k := by
      intro k
      dsimp [term, g_up]
      have hlam_pos : 0 < (B.lam k : ℝ) := NNReal.coe_pos.mpr (B.hlam.pos k)
      have h1 : ((B.lam k : ℝ) * (B.tlam k : ℝ)) /
          ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹) ≤
          (m : ℝ)⁻¹ * (B.tlam k : ℝ) := by
        calc ((B.lam k : ℝ) * (B.tlam k : ℝ)) /
              ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹)
            ≤ ((B.lam k : ℝ) * (B.tlam k : ℝ)) / ((m : ℝ) * (B.lam k : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by linarith [(B.tlam k).coe_nonneg, inv_pos.mpr hn_pos])
          _ = (m : ℝ)⁻¹ * (B.tlam k : ℝ) := by field_simp [hm_pos.ne', hlam_pos.ne']
      have h2 : ((B.lam k : ℝ) * (n : ℝ)⁻¹) /
          ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹) ≤
          (B.lam k : ℝ) / (1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have hnonneg : 0 ≤ (B.lam k : ℝ) * (B.tlam k : ℝ) := by positivity
        calc (B.lam k : ℝ) * (n : ℝ)⁻¹ * (1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ))
            ≤ (B.lam k : ℝ) * (n : ℝ)⁻¹ * (1 + (n : ℝ) * (m : ℝ) * (B.lam k : ℝ)) +
                (B.lam k : ℝ) * (B.tlam k : ℝ) := le_add_of_nonneg_right hnonneg
          _ = (B.lam k : ℝ) * ((m : ℝ) * (B.lam k : ℝ) + (B.tlam k : ℝ) + (n : ℝ)⁻¹) := by
                field_simp [hn_pos.ne']; ring
      rw [mul_add, add_div]
      exact add_le_add h1 h2
    have hsum_le : ∑' k : ℕ, term k ≤
        (m : ℝ)⁻¹ * (∑' k : ℕ, (B.tlam k : ℝ)) +
          ∑' k : ℕ, (B.lam k : ℝ) / (1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ)) := by
      calc ∑' k : ℕ, term k ≤ ∑' k : ℕ, g_up k := hterm_sum.tsum_le_tsum hpt_le hg_up_sum
        _ = (∑' k : ℕ, (m : ℝ)⁻¹ * (B.tlam k : ℝ)) +
              ∑' k : ℕ, (B.lam k : ℝ) / (1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ)) :=
              (B.summable_tlam.mul_left _).tsum_add hharm_bounds.1
        _ = (m : ℝ)⁻¹ * (∑' k : ℕ, (B.tlam k : ℝ)) +
              ∑' k : ℕ, (B.lam k : ℝ) / (1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ)) := by
              rw [tsum_mul_left]
    have htlam_sum_le : ∑' k : ℕ, (B.tlam k : ℝ) ≤ S_tilde := by
      dsimp [S_tilde]
      rw [← tsum_mul_left]
      exact B.summable_tlam.tsum_le_tsum (fun k ↦ (htlam_bd k).2) (hsum_rpow_tilde.mul_left _)
    have h1 : (m : ℝ)⁻¹ * (∑' k : ℕ, (B.tlam k : ℝ)) ≤ max S_tilde c_hi * (m : ℝ)⁻¹ := by
      calc (m : ℝ)⁻¹ * (∑' k : ℕ, (B.tlam k : ℝ))
          ≤ (m : ℝ)⁻¹ * S_tilde := mul_le_mul_of_nonneg_left htlam_sum_le (inv_nonneg.mpr hm_pos.le)
        _ = S_tilde * (m : ℝ)⁻¹ := mul_comm _ _
        _ ≤ max S_tilde c_hi * (m : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hm_pos.le)
    have h2 : (∑' k : ℕ, (B.lam k : ℝ) / (1 + ((n * m : ℕ) : ℝ) * (B.lam k : ℝ))) ≤
        max S_tilde c_hi * ((n * m : ℕ) : ℝ) ^ (-(2 * B.α) / (1 + 2 * B.α)) :=
      hharm_bounds.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (zero_le_one.trans hnm_ge1) _))
    linarith

/-- **Two-Sided Asymptotic Minimax Bayes Risk Rate for Population Function $g$**
(`\label{thm:lbbayesriskg}`). -/
theorem iInf_bayesRisk_popFunc_rate {α c₁ c₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (B : TwoLevelBayesSetup m Ω P),
      B.α = α → B.c₁ = c₁ → B.c₂ = c₂ →
        B.αtilde = αtilde → B.d₁ = d₁ → B.d₂ = d₂ →
        C₁ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          (⨅ ghat : {ghat : (Fin m → ℕ → ℝ) → L2Unit //
              StronglyMeasurable ghat ∧
                Integrable (fun ω ↦ ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P},
            ∫ ω, ‖ghat.1 (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P) ∧
        (⨅ ghat : {ghat : (Fin m → ℕ → ℝ) → L2Unit //
            StronglyMeasurable ghat ∧
              Integrable (fun ω ↦ ‖ghat (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2) P},
          ∫ ω, ‖ghat.1 (B.bayesObsMatrix n ω) - B.popFunc ω‖ ^ 2 ∂P) ≤
          C₂ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hrate⟩ := bayesRisk_popFunc_rate hα hc₁ hc₂ hαtilde hd₁ hd₂
  refine ⟨C₁, hC₁, C₂, hC₂, fun hm hn Ω _ P B h1 h2 h3 h4 h5 h6 ↦ ?_⟩
  rw [B.iInf_bayesRisk_popFunc_eq hm hn]
  exact hrate hm hn B h1 h2 h3 h4 h5 h6

end Papers.arxiv_2310_02968
