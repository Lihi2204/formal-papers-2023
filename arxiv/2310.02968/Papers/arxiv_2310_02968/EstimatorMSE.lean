module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v1), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.Estimators

import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exact Coordinate Gaussian Laws and Frequentist MSE Decompositions

Exact coordinate Gaussian laws, mutual independence of empirical mode summaries, and exact
Parseval frequentist MSE identities for `threshEstG`, `doubleThreshEstF`, `postMeanG`, and
`postMeanF` in `arXiv:2310.02968v1` under standard Lean axioms.

## Source correspondence
From `proofs_v5.tex`:
- Coordinate Gaussian laws and empirical means: Sections S.1 and S.2.
- Frequentist MSE decompositions: `\eqref{eq:gwnbayesriskgbias}` (Section S.2/S.8),
  `\eqref{eq:misef}` (Section S.9), Section S.5/S.6 (`postMeanF`), and Section S.11 (`threshEstG`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

section FrequentistMSE

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma sum_fin_split_zero {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ j : Fin m, f j) = f ⟨0, hm⟩ + ∑ j : Fin m, if j.1 = 0 then 0 else f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hm⟩)]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ if j.1 = 0 then 0 else f j)
    (Finset.mem_univ ⟨0, hm⟩)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp [hj0]

private lemma sum_fin_ite_val_eq_zero {m : ℕ} (hm : 0 < m) (a b : ℝ) :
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

private lemma hasLaw_finset_sum_mul_gaussianReal {ι : Type*} [IsProbabilityMeasure P]
    {Z : ι → Ω → ℝ} (hZ : iIndepFun Z P) {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal (μ i) (v i)) P)
    (s : Finset ι) (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, c i * Z i ω)
      (gaussianReal (∑ i ∈ s, c i * μ i)
        (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
  classical
  let Z' : ι → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (Z i)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hZ'_ae : ∀ i, Z i =ᵐ[P] Z' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hZ'_ind : iIndepFun Z' P := hZ.congr hZ'_ae
  have hlaw' : ∀ i, HasLaw (Z' i) (gaussianReal (μ i) (v i)) P :=
    fun i ↦ (hlaw i).congr (hZ'_ae i).symm
  have hs' : HasLaw (fun ω ↦ ∑ i ∈ s, c i * Z' i ω)
      (gaussianReal (∑ i ∈ s, c i * μ i)
        (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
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
        have hhead := gaussianReal_const_mul (hlaw' i₀) (c i₀)
        have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_fun hhead ih
        exact ⟨hhead.aemeasurable.add ih.aemeasurable, hmap⟩
  refine hs'.congr ?_
  filter_upwards [ae_ball_iff s.countable_toSet |>.mpr fun i _ ↦ hZ'_ae i] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]

private lemma integrable_and_integral_sq_of_hasLaw_gaussianReal
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (v : ℝ) + μ ^ 2 := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) := by
    have h := (memLp_id_gaussianReal' (μ := μ) (v := v) 2 (by simp)).integrable_norm_pow
      two_ne_zero
    simpa [Real.norm_eq_abs, sq_abs] using h
  refine ⟨hX.integrable_fun_comp hsq, ?_⟩
  rw [show (fun ω ↦ X ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ X from rfl,
    hX.integral_comp hsq.aestronglyMeasurable, integral_sq_gaussianReal]

private lemma ae_summable_sq_of_summable_integral_sq {c : ℕ → Ω → ℝ}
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
  have hlt : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (c' k ω ^ 2) ∂P < ⊤ := by
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hg_meas) hlt.ne, ae_all_iff.mpr hc'_ae]
    with ω hω hcω
  have hsumm_enn : Summable (fun k : ℕ ↦ (ENNReal.ofReal (c' k ω ^ 2)).toReal) :=
    ENNReal.summable_toReal hω.ne
  refine hsumm_enn.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ← hcω k]

private lemma integrable_and_integral_norm_sq_of_coord_sq {u : Ω → L2Unit}
    (ψ : HilbertBasis ℕ ℝ L2Unit) (hu : AEStronglyMeasurable u P)
    (hint : ∀ k : ℕ, Integrable (fun ω ↦ ⟪u ω, ψ k⟫_ℝ ^ 2) P)
    (hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 2 ∂P)) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 2) P ∧
      ∫ ω, ‖u ω‖ ^ 2 ∂P = ∑' k : ℕ, ∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 2 ∂P := by
  have hlint0 := hilbertBasis_lintegral_norm_sub_sq P ψ hu 0
  simp only [sub_zero, inner_zero_left] at hlint0
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (⟪u ω, ψ k⟫_ℝ ^ 2) ∂P =
        ENNReal.ofReal (∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 2 ∂P) := fun k ↦
    (ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all P fun _ ↦ sq_nonneg _)).symm
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (‖u ω‖ ^ 2) ∂P =
      ENNReal.ofReal (∑' k : ℕ, ∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 2 ∂P) := by
    rw [hlint0, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum]
    exact tsum_congr hterm
  have hu_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hu.norm.pow 2)
      (ae_of_all P fun _ ↦ sq_nonneg _)).mp (hlint_eq ▸ ENNReal.ofReal_ne_top)
  refine ⟨hu_int, ?_⟩
  have h0 := hilbertBasis_integral_norm_sub_sq P ψ hu 0
    (by simpa only [sub_zero] using hu_int)
  simpa only [sub_zero, inner_zero_left] using h0

private lemma iIndepFun_coord_summary (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit)
    {F : ℕ → (Fin m → ℝ) → ℝ} (hF : ∀ k, Measurable (F k)) :
    iIndepFun (fun k ω ↦ F k (fun j ↦ M.obsMatrix n gStar ω j k)) P := by
  have := M.isProbabilityMeasure
  let U : Fin m × ℕ → Ω → ℝ := fun p ω ↦ M.obsMatrix n gStar ω p.1 p.2
  have hU_aem : ∀ p, AEMeasurable (U p) P :=
    fun p ↦ ((M.aemeasurable_obsMatrix n gStar).eval p.1).eval p.2
  let U' : Fin m × ℕ → Ω → ℝ := fun p ↦ (hU_aem p).mk (U p)
  have hU'_meas : ∀ p, Measurable (U' p) := fun p ↦ (hU_aem p).measurable_mk
  have hU'_ae : ∀ p, U p =ᵐ[P] U' p := fun p ↦ (hU_aem p).ae_eq_mk
  have hind' : iIndepFun U' P := (M.obsMatrix_iIndepFun n gStar).congr hU'_ae
  let S : ℕ → Set (Fin m × ℕ) := fun k ↦ {p | p.2 = k}
  have hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
    intro k₁ k₂ hk
    rw [Set.disjoint_iff]
    rintro p ⟨rfl, rfl⟩
    exact hk rfl
  have hmeas_blk : ∀ k : ℕ,
      @Measurable Ω ℝ (blockSigma U' (S k)) _
        (fun ω ↦ F k (fun j ↦ U' (j, k) ω)) := by
    intro k
    refine Measurable.comp (mα := blockSigma U' (S k)) (hF k) ?_
    refine (@measurable_pi_iff Ω (Fin m) (fun _ ↦ ℝ) (blockSigma U' (S k)) _
      (fun ω j ↦ U' (j, k) ω)).mpr fun j ↦ ?_
    exact measurable_blockSigma_of_mem (Z := U') (S := S k) (i := (j, k)) rfl
  have hind_F := iIndepFun_of_disjoint_blockSigma hind' hU'_meas hdisj hmeas_blk
  refine hind_F.congr fun k ↦ ?_
  filter_upwards [ae_all_iff.mpr fun j : Fin m ↦ hU'_ae (j, k)] with ω hω
  congr 1
  ext j
  exact (hω j).symm

/-- Exact Gaussian marginal law `N(⟪gStar, ψ k⟫, obsVar n k / m)` of `allSubjMean` under the
frequentist two-level model when `1 ≤ m` and `1 ≤ n`. -/
theorem allSubjMean_hasLaw (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) (k : ℕ) :
    HasLaw (fun ω ↦ allSubjMean (M.obsMatrix n gStar ω) k)
      (gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k / (m : ℝ≥0))) P := by
  have := M.isProbabilityMeasure
  have hind_j : iIndepFun (fun (j : Fin m) ω ↦ M.obsMatrix n gStar ω j k) P :=
    (M.obsMatrix_iIndepFun n gStar).precomp (g := fun j : Fin m ↦ (j, k))
      fun _ _ h ↦ (Prod.mk.inj h).1
  have hsum := hasLaw_finset_sum_mul_gaussianReal hind_j
    (fun j ↦ M.obsMatrix_hasLaw hn gStar j k) Finset.univ (fun _ ↦ (m : ℝ)⁻¹)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : (∑ _ : Fin m, (m : ℝ)⁻¹ * ⟪gStar, M.ψ k⟫_ℝ) = ⟪gStar, M.ψ k⟫_ℝ := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ hm_ne]
  have hvar : (∑ _ : Fin m, NNReal.mk (((m : ℝ)⁻¹) ^ 2) (sq_nonneg _) * M.obsVar n k) =
      M.obsVar n k / (m : ℝ≥0) := by
    ext
    push_cast
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hlaw_eq : gaussianReal (∑ _ : Fin m, (m : ℝ)⁻¹ * ⟪gStar, M.ψ k⟫_ℝ)
      (∑ _ : Fin m, NNReal.mk (((m : ℝ)⁻¹) ^ 2) (sq_nonneg _) * M.obsVar n k) =
      gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k / (m : ℝ≥0)) := by
    rw [hmean, hvar]
  have hsum' : HasLaw (fun ω ↦ ∑ j : Fin m, (m : ℝ)⁻¹ * M.obsMatrix n gStar ω j k)
      (gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k / (m : ℝ≥0))) P :=
    ⟨hsum.aemeasurable, hsum.map_eq.trans hlaw_eq⟩
  refine hsum'.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [allSubjMean_def, Finset.mul_sum]

/-- Mutual independence of `allSubjMean` across basis coordinates `k : ℕ`. -/
theorem allSubjMean_iIndepFun (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) :
    iIndepFun (fun k ω ↦ allSubjMean (M.obsMatrix n gStar ω) k) P := by
  have heq : (fun k ω ↦ allSubjMean (M.obsMatrix n gStar ω) k) =
      fun k ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, M.obsMatrix n gStar ω j k := by
    funext k ω; exact allSubjMean_def _ k
  rw [heq]
  exact iIndepFun_coord_summary M n gStar (F := fun _ y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, y j) fun _ ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)

/-- Exact Gaussian marginal law `N(⟪gStar, ψ k⟫, obsVar n k / (m - 1))` of `otherSubjMean` when
`2 ≤ m` and `1 ≤ n`. -/
theorem otherSubjMean_hasLaw (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (gStar : L2Unit) (k : ℕ) :
    HasLaw (fun ω ↦ otherSubjMean (M.obsMatrix n gStar ω) k)
      (gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k / ((m - 1 : ℕ) : ℝ≥0))) P := by
  have := M.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  have hm1_ne : (((m - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hind_j : iIndepFun (fun (j : Fin m) ω ↦ M.obsMatrix n gStar ω j k) P :=
    (M.obsMatrix_iIndepFun n gStar).precomp (g := fun j : Fin m ↦ (j, k))
      fun _ _ h ↦ (Prod.mk.inj h).1
  let c : Fin m → ℝ := fun j ↦ if j.1 = 0 then 0 else ((m - 1 : ℕ) : ℝ)⁻¹
  have hsum := hasLaw_finset_sum_mul_gaussianReal hind_j
    (fun j ↦ M.obsMatrix_hasLaw hn gStar j k) Finset.univ c
  have hmean : (∑ j : Fin m, c j * ⟪gStar, M.ψ k⟫_ℝ) = ⟪gStar, M.ψ k⟫_ℝ := by
    have hite : (fun j : Fin m ↦ c j * ⟪gStar, M.ψ k⟫_ℝ) =
        fun j : Fin m ↦ if j.1 = 0 then 0 else ((m - 1 : ℕ) : ℝ)⁻¹ * ⟪gStar, M.ψ k⟫_ℝ := by
      ext j; dsimp [c]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0,
      zero_add, mul_inv_cancel_left₀ hm1_ne]
  have hvar : (∑ j : Fin m, NNReal.mk (c j ^ 2) (sq_nonneg _) * M.obsVar n k) =
      M.obsVar n k / ((m - 1 : ℕ) : ℝ≥0) := by
    ext
    have hcoe : (((M.obsVar n k / ((m - 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) =
        (M.obsVar n k : ℝ) / ((m - 1 : ℕ) : ℝ) := by
      rw [NNReal.coe_div]
      rfl
    rw [NNReal.coe_sum, hcoe]
    have hite : (fun j : Fin m ↦ ((NNReal.mk (c j ^ 2) (sq_nonneg _) * M.obsVar n k : ℝ≥0) : ℝ)) =
        fun j : Fin m ↦ if j.1 = 0 then 0 else ((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (M.obsVar n k : ℝ) := by
      ext j; dsimp [c]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0, zero_add]
    field_simp [hm1_ne]
  have hlaw_eq : gaussianReal (∑ j : Fin m, c j * ⟪gStar, M.ψ k⟫_ℝ)
      (∑ j : Fin m, NNReal.mk (c j ^ 2) (sq_nonneg _) * M.obsVar n k) =
      gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k / ((m - 1 : ℕ) : ℝ≥0)) := by
    rw [hmean, hvar]
  have hsum' : HasLaw (fun ω ↦ ∑ j : Fin m, c j * M.obsMatrix n gStar ω j k)
      (gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k / ((m - 1 : ℕ) : ℝ≥0))) P :=
    ⟨hsum.aemeasurable, hsum.map_eq.trans hlaw_eq⟩
  refine hsum'.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [otherSubjMean_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [c]
  split_ifs <;> ring

/-- Mutual independence of `otherSubjMean` across basis coordinates `k : ℕ`. -/
theorem otherSubjMean_iIndepFun (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) :
    iIndepFun (fun k ω ↦ otherSubjMean (M.obsMatrix n gStar ω) k) P := by
  have heq : (fun k ω ↦ otherSubjMean (M.obsMatrix n gStar ω) k) =
      fun k ω ↦ ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m,
        if j.1 = 0 then 0 else M.obsMatrix n gStar ω j k := by
    funext k ω; exact otherSubjMean_def _ k
  rw [heq]
  exact iIndepFun_coord_summary M n gStar
    (F := fun _ y ↦ ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, if j.1 = 0 then 0 else y j) fun _ ↦ by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
      by_cases hj : j.1 = 0
      · simp [hj]
      · simpa only [hj, ↓reduceIte] using measurable_pi_apply j

/-- Exact centered Gaussian marginal law `N(0, obsVar n k * (1 + (m - 1)⁻¹))` of the contrast
`subjOneObs - otherSubjMean` when `2 ≤ m` and `1 ≤ n`. -/
theorem subjOneObs_sub_otherSubjMean_hasLaw (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (gStar : L2Unit) (k : ℕ) :
    HasLaw (fun ω ↦ subjOneObs (M.obsMatrix n gStar ω) k -
        otherSubjMean (M.obsMatrix n gStar ω) k)
      (gaussianReal 0 (M.obsVar n k * (1 + ((m - 1 : ℕ) : ℝ≥0)⁻¹))) P := by
  have := M.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  have hm1_ne : (((m - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hind_j : iIndepFun (fun (j : Fin m) ω ↦ M.obsMatrix n gStar ω j k) P :=
    (M.obsMatrix_iIndepFun n gStar).precomp (g := fun j : Fin m ↦ (j, k))
      fun _ _ h ↦ (Prod.mk.inj h).1
  let c : Fin m → ℝ := fun j ↦ if j.1 = 0 then 1 else -(((m - 1 : ℕ) : ℝ)⁻¹)
  have hsum := hasLaw_finset_sum_mul_gaussianReal hind_j
    (fun j ↦ M.obsMatrix_hasLaw hn gStar j k) Finset.univ c
  have hmean : (∑ j : Fin m, c j * ⟪gStar, M.ψ k⟫_ℝ) = 0 := by
    have hite : (fun j : Fin m ↦ c j * ⟪gStar, M.ψ k⟫_ℝ) =
        fun j : Fin m ↦ if j.1 = 0 then ⟪gStar, M.ψ k⟫_ℝ
          else -(((m - 1 : ℕ) : ℝ)⁻¹) * ⟪gStar, M.ψ k⟫_ℝ := by
      ext j; dsimp [c]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
    field_simp [hm1_ne]
    ring
  have hvar : (∑ j : Fin m, NNReal.mk (c j ^ 2) (sq_nonneg _) * M.obsVar n k) =
      M.obsVar n k * (1 + ((m - 1 : ℕ) : ℝ≥0)⁻¹) := by
    ext
    have hcoe : ((M.obsVar n k * (1 + ((m - 1 : ℕ) : ℝ≥0)⁻¹) : ℝ≥0) : ℝ) =
        (M.obsVar n k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv]
      rfl
    rw [NNReal.coe_sum, hcoe]
    have hite : (fun j : Fin m ↦ ((NNReal.mk (c j ^ 2) (sq_nonneg _) * M.obsVar n k : ℝ≥0) : ℝ)) =
        fun j : Fin m ↦ if j.1 = 0 then (M.obsVar n k : ℝ)
          else ((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (M.obsVar n k : ℝ) := by
      ext j; dsimp [c]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
    field_simp [hm1_ne]
  have hlaw_eq : gaussianReal (∑ j : Fin m, c j * ⟪gStar, M.ψ k⟫_ℝ)
      (∑ j : Fin m, NNReal.mk (c j ^ 2) (sq_nonneg _) * M.obsVar n k) =
      gaussianReal 0 (M.obsVar n k * (1 + ((m - 1 : ℕ) : ℝ≥0)⁻¹)) := by
    rw [hmean, hvar]
  have hsum' : HasLaw (fun ω ↦ ∑ j : Fin m, c j * M.obsMatrix n gStar ω j k)
      (gaussianReal 0 (M.obsVar n k * (1 + ((m - 1 : ℕ) : ℝ≥0)⁻¹))) P :=
    ⟨hsum.aemeasurable, hsum.map_eq.trans hlaw_eq⟩
  refine hsum'.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [sum_fin_split_zero hm0, subjOneObs_apply_of_pos hm0, otherSubjMean_def]
  simp only [c, ↓reduceIte, one_mul, sub_eq_add_neg]
  congr 1
  rw [← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Mutual independence of `subjOneObs - otherSubjMean` across basis coordinates `k : ℕ`. -/
theorem subjOneObs_sub_otherSubjMean_iIndepFun (M : TwoLevelFreqSetup m Ω P) (n : ℕ)
    (gStar : L2Unit) :
    iIndepFun (fun k ω ↦ subjOneObs (M.obsMatrix n gStar ω) k -
      otherSubjMean (M.obsMatrix n gStar ω) k) P := by
  have heq : (fun k ω ↦ subjOneObs (M.obsMatrix n gStar ω) k -
      otherSubjMean (M.obsMatrix n gStar ω) k) =
      fun k ω ↦ (if hm : 0 < m then M.obsMatrix n gStar ω ⟨0, hm⟩ k else 0) -
        ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, if j.1 = 0 then 0 else M.obsMatrix n gStar ω j k := by
    funext k ω
    rw [subjOneObs_def, otherSubjMean_def]
  rw [heq]
  exact iIndepFun_coord_summary M n gStar
    (F := fun _ y ↦ (if hm : 0 < m then y ⟨0, hm⟩ else 0) -
      ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, if j.1 = 0 then 0 else y j) fun _ ↦ by
      refine Measurable.sub ?_ ?_
      · by_cases hm : 0 < m
        · simpa only [hm, ↓reduceDIte] using measurable_pi_apply (⟨0, hm⟩ : Fin m)
        · simp [hm]
      · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
        by_cases hj : j.1 = 0
        · simp [hj]
        · simpa only [hj, ↓reduceIte] using measurable_pi_apply j

/-- Exact Parseval frequentist MSE decomposition of the population thresholding estimator
`threshEstG`. -/
theorem threshEstG_mse (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (K : ℕ) (gStar : L2Unit) :
    Integrable (fun ω ↦ ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2) P ∧
      ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P =
        (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) +
          ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 := by
  have := M.isProbabilityMeasure
  let u : Ω → L2Unit := fun ω ↦ threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_threshEstG M.ψ K).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub aestronglyMeasurable_const
  have hcoord : ∀ k : ℕ,
      Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) P ∧
        ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P =
          if k < K then ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)
          else ⟪M.ψ k, gStar⟫_ℝ ^ 2 := by
    intro k
    by_cases hk : k < K
    · have heq : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =
          fun ω ↦ (-⟪gStar, M.ψ k⟫_ℝ) + allSubjMean (M.obsMatrix n gStar ω) k := by
        ext ω
        dsimp only [u]
        rw [inner_sub_left, inner_threshEstG_basis, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        ring
      have hlaw0 := gaussianReal_const_add (allSubjMean_hasLaw M hm hn gStar k) (-⟪gStar, M.ψ k⟫_ℝ)
      obtain ⟨hint, hval⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal hlaw0
      have hsq_eq : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) =
          fun ω ↦ (-⟪gStar, M.ψ k⟫_ℝ + allSubjMean (M.obsMatrix n gStar ω) k) ^ 2 := by
        funext ω; rw [congr_fun heq ω]
      refine ⟨hint.congr (Filter.Eventually.of_forall fun ω ↦ (congr_fun hsq_eq ω).symm), ?_⟩
      rw [hsq_eq, hval, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      simp [M.coe_obsVar]
    · have heq : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) = fun _ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2 := by
        ext ω
        dsimp only [u]
        rw [inner_sub_left, inner_threshEstG_basis, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
          zero_sub, neg_sq, real_inner_comm]
      rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩
  have htail_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  have hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) := by
    rw [← summable_nat_add_iff K]
    refine (htail_sum.comp_injective (add_left_injective K)).congr fun k ↦ ?_
    rw [(hcoord (k + K)).2]
    have hnot : ¬ (k + K < K) := by omega
    simp [hnot]
  obtain ⟨hu_int, hu_val⟩ :=
    integrable_and_integral_norm_sq_of_coord_sq M.ψ hu (fun k ↦ (hcoord k).1) hsum
  refine ⟨hu_int, ?_⟩
  rw [hu_val, ← hsum.sum_add_tsum_nat_add K]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(hcoord k).2, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h]
  · refine tsum_congr fun k ↦ ?_
    have hnot : ¬ (k + K < K) := by omega
    rw [(hcoord (k + K)).2, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma mode_stdGaussian_iIndepFun (M : TwoLevelFreqSetup m Ω P) (k : ℕ) :
    iIndepFun (Sum.elim (fun (j : Fin m) ω ↦ M.ξ j k ω)
      (fun (j : Fin m) ω ↦ M.wienerCoord j k ω)) P := by
  let emb : Fin m ⊕ Fin m → (Fin m × ℕ) ⊕ (Fin m × ℕ) :=
    Sum.elim (fun j ↦ Sum.inl (j, k)) (fun j ↦ Sum.inr (j, k))
  have hinj : Function.Injective emb := by
    rintro (j₁ | j₁) (j₂ | j₂) h
    · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj h)).1
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h.symm Sum.inl_ne_inr
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj h)).1
  have hpre := M.h_indep.precomp hinj
  refine hpre.congr ?_
  rintro (j | j)
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Function.comp_def, emb, Sum.elim_inr]
      exact (M.wienerCoord_def j k ω).symm

private lemma mode_stdGaussian_hasLaw (M : TwoLevelFreqSetup m Ω P) (k : ℕ)
    (a : Fin m ⊕ Fin m) :
    HasLaw (Sum.elim (fun (j : Fin m) ω ↦ M.ξ j k ω)
      (fun (j : Fin m) ω ↦ M.wienerCoord j k ω) a) (gaussianReal 0 1) P := by
  rcases a with j | j
  · exact M.hξ_law j k
  · exact M.wienerCoord_hasLaw j k

private lemma rpow_neg_half_sq_eq_inv {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
  norm_num
  exact Real.rpow_neg_one (n : ℝ)

/-- Exact Parseval frequentist MSE decomposition of the subject-specific double-thresholding
estimator `doubleThreshEstF`. -/
theorem doubleThreshEstF_mse (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (gStar : L2Unit) :
    Integrable
      (fun ω ↦ ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
        M.subjOneFunc gStar ω‖ ^ 2) P ∧
      ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ 2 ∂P =
        (k₁ : ℝ) / (n : ℝ) +
          (∑ k ∈ Finset.Ico k₁ k₂,
            ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
              (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) +
          ∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ)) := by
  have := M.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  have hm1_ne : (((m - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let j₀ : Fin m := ⟨0, hm0⟩
  let u : Ω → L2Unit :=
    fun ω ↦ doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_doubleThreshEstF M.ψ k₁ k₂).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub (M.aestronglyMeasurable_subjOneFunc gStar)
  have hsubj_ae : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ = ⟪gStar, M.ψ k⟫_ℝ + √(M.tlam k : ℝ) * M.ξ j₀ k ω := by
    intro k
    filter_upwards [karhunenLoeve_inner_basis_ae M.ψ gStar M.summable_tlam (M.hξ_law j₀) k]
      with ω hω
    rw [M.subjOneFunc_eq_of_pos hm0, M.subjFunc_def]
    exact hω
  let coordVal : ℕ → ℝ := fun k ↦
    if k < k₁ then (n : ℝ)⁻¹
    else if k < k₂ then
      (M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) + (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
    else ⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ)
  have hcoord : ∀ k : ℕ,
      Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) P ∧
        ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P = coordVal k := by
    intro k
    by_cases h1 : k < k₁
    · have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P]
          fun ω ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j₀ k ω := by
        filter_upwards [M.obsMatrix_ae_eq n gStar, hsubj_ae k] with ω hobs hsub
        rw [show ⟪u ω, M.ψ k⟫_ℝ =
          ⟪doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ -
            ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ from inner_sub_left _ _ _,
          inner_doubleThreshEstF_basis M.ψ k₁ k₂, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          subjOneObs_apply_of_pos hm0, hobs j₀ k, hsub]
        ring
      have hlaw := (gaussianReal_const_mul (M.wienerCoord_hasLaw j₀ k)
        ((n : ℝ) ^ (-(1 / 2 : ℝ)))).congr hae
      obtain ⟨hint, hval⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal hlaw
      refine ⟨hint, ?_⟩
      rw [hval]
      dsimp only [coordVal]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one,
        mul_one, mul_zero, zero_pow two_ne_zero, add_zero]
      exact rpow_neg_half_sq_eq_inv hn
    · by_cases h2 : k < k₂
      · let Zk := Sum.elim (fun (j : Fin m) ω ↦ M.ξ j k ω)
          (fun (j : Fin m) ω ↦ M.wienerCoord j k ω)
        let ck : Fin m ⊕ Fin m → ℝ :=
          Sum.elim
            (fun j ↦ if j.1 = 0 then -√(M.tlam k : ℝ)
              else ((m - 1 : ℕ) : ℝ)⁻¹ * √(M.tlam k : ℝ))
            (fun j ↦ if j.1 = 0 then 0
              else ((m - 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
        have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P]
            fun ω ↦ ∑ a : Fin m ⊕ Fin m, ck a * Zk a ω := by
          filter_upwards [M.obsMatrix_ae_eq n gStar, hsubj_ae k] with ω hobs hsub
          rw [show ⟪u ω, M.ψ k⟫_ℝ =
            ⟪doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ -
              ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ from inner_sub_left _ _ _,
            inner_doubleThreshEstF_basis M.ψ k₁ k₂, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h, otherSubjMean_def, hsub,
            Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          have hobs_sum : (∑ j : Fin m, if j.1 = 0 then 0 else M.obsMatrix n gStar ω j k) =
              ((m - 1 : ℕ) : ℝ) * ⟪gStar, M.ψ k⟫_ℝ +
                ∑ j : Fin m, if j.1 = 0 then 0
                  else √(M.tlam k : ℝ) * M.ξ j k ω +
                    ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω := by
            have hterm : ∀ j : Fin m,
                (if j.1 = 0 then 0 else M.obsMatrix n gStar ω j k) =
                  (if j.1 = 0 then 0 else ⟪gStar, M.ψ k⟫_ℝ) +
                    (if j.1 = 0 then 0
                      else √(M.tlam k : ℝ) * M.ξ j k ω +
                        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω) := by
              intro j
              rw [hobs j k]
              split_ifs <;> ring
            simp_rw [hterm, Finset.sum_add_distrib, sum_fin_ite_val_eq_zero hm0, zero_add]
          have hrhs_split := sum_fin_split_zero hm0
            (fun j : Fin m ↦ ck (Sum.inl j) * Zk (Sum.inl j) ω +
              ck (Sum.inr j) * Zk (Sum.inr j) ω)
          rw [hobs_sum, hrhs_split]
          have hhead : ck (Sum.inl j₀) * Zk (Sum.inl j₀) ω +
              ck (Sum.inr j₀) * Zk (Sum.inr j₀) ω = -√(M.tlam k : ℝ) * M.ξ j₀ k ω := by
            dsimp [ck, Zk, j₀]
            simp
          have htail : (∑ j : Fin m, if j.1 = 0 then 0
              else ck (Sum.inl j) * Zk (Sum.inl j) ω + ck (Sum.inr j) * Zk (Sum.inr j) ω) =
              ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, if j.1 = 0 then 0
                else √(M.tlam k : ℝ) * M.ξ j k ω +
                  ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [ck, Zk]
            split_ifs <;> ring
          rw [hhead, htail]
          field_simp [hm1_ne]
          ring
        have hlaw0 := (hasLaw_finset_sum_mul_gaussianReal (mode_stdGaussian_iIndepFun M k)
          (mode_stdGaussian_hasLaw M k) Finset.univ ck).congr hae
        obtain ⟨hint, hval⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal hlaw0
        refine ⟨hint, ?_⟩
        rw [hval]
        simp only [mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, mul_one, coordVal, h1, h2, ↓reduceIte]
        rw [NNReal.coe_sum, Fintype.sum_sum_type]
        have hsq1 : (∑ j : Fin m, (NNReal.mk (ck (Sum.inl j) ^ 2) (sq_nonneg _) : ℝ)) =
            (M.tlam k : ℝ) + ((m - 1 : ℕ) : ℝ) *
              (((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (M.tlam k : ℝ)) := by
          have hite : (fun j : Fin m ↦ (NNReal.mk (ck (Sum.inl j) ^ 2) (sq_nonneg _) : ℝ)) =
              fun j : Fin m ↦ if j.1 = 0 then (M.tlam k : ℝ)
                else ((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (M.tlam k : ℝ) := by
            ext j; dsimp [ck]
            split_ifs <;> simp [mul_pow, Real.sq_sqrt (M.tlam k).coe_nonneg]
          rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
        have hsq2 : (∑ j : Fin m, (NNReal.mk (ck (Sum.inr j) ^ 2) (sq_nonneg _) : ℝ)) =
            ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (n : ℝ)⁻¹) := by
          have hite : (fun j : Fin m ↦ (NNReal.mk (ck (Sum.inr j) ^ 2) (sq_nonneg _) : ℝ)) =
              fun j : Fin m ↦ if j.1 = 0 then 0
                else ((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (n : ℝ)⁻¹ := by
            ext j; dsimp [ck]
            split_ifs
            · simp
            · rw [NNReal.coe_mk, mul_pow, rpow_neg_half_sq_eq_inv hn]
          rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0,
            zero_add]
        rw [hsq1, hsq2]
        field_simp [hm1_ne]
      · have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P]
            fun ω ↦ (-⟪gStar, M.ψ k⟫_ℝ) + (-√(M.tlam k : ℝ)) * M.ξ j₀ k ω := by
          filter_upwards [hsubj_ae k] with ω hsub
          rw [show ⟪u ω, M.ψ k⟫_ℝ =
            ⟪doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ -
              ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ from inner_sub_left _ _ _,
            inner_doubleThreshEstF_basis M.ψ k₁ k₂, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, hsub]
          ring
        have hmul := gaussianReal_const_mul (M.hξ_law j₀ k) (-√(M.tlam k : ℝ))
        have hlaw := (gaussianReal_const_add hmul (-⟪gStar, M.ψ k⟫_ℝ)).congr hae
        obtain ⟨hint, hval⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal hlaw
        refine ⟨hint, ?_⟩
        rw [hval]
        simp only [coordVal, h1, h2, ↓reduceIte, mul_zero, zero_add, mul_one, NNReal.coe_mk,
          neg_sq, Real.sq_sqrt (M.tlam k).coe_nonneg, real_inner_comm]
        ring
  have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  have htail_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ)) :=
    hg_sum.add M.summable_tlam
  have hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) := by
    rw [← summable_nat_add_iff k₂]
    refine (htail_sum.comp_injective (add_left_injective k₂)).congr fun k ↦ ?_
    have hnot1 : ¬ (k + k₂ < k₁) := by omega
    have hnot2 : ¬ (k + k₂ < k₂) := by omega
    simp [(hcoord (k + k₂)).2, coordVal, hnot1, hnot2]
  obtain ⟨hu_int, hu_val⟩ :=
    integrable_and_integral_norm_sq_of_coord_sq M.ψ hu (fun k ↦ (hcoord k).1) hsum
  refine ⟨hu_int, ?_⟩
  rw [hu_val, ← hsum.sum_add_tsum_nat_add k₂,
    ← Finset.sum_range_add_sum_Ico (fun k ↦ ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) hk, add_assoc]
  have hpart1 : (∑ k ∈ Finset.range k₁, ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) =
      (k₁ : ℝ) / (n : ℝ) := by
    have h1 : ∀ k ∈ Finset.range k₁, ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P = (n : ℝ)⁻¹ := by
      intro k hkr
      have hlt : k < k₁ := Finset.mem_range.mp hkr
      simp [(hcoord k).2, coordVal, hlt]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      div_eq_mul_inv]
  have hpart2 : (∑ k ∈ Finset.Ico k₁ k₂, ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) =
      ∑ k ∈ Finset.Ico k₁ k₂,
        ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
          (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)) := by
    refine Finset.sum_congr rfl fun k hkI ↦ ?_
    rcases Finset.mem_Ico.mp hkI with ⟨hk₁k, hkk₂⟩
    have hnot1 : ¬ (k < k₁) := not_lt.mpr hk₁k
    simp [(hcoord k).2, coordVal, hnot1, hkk₂]
  have hpart3 : (∑' k : ℕ, ∫ ω, ⟪u ω, M.ψ (k + k₂)⟫_ℝ ^ 2 ∂P) =
      ∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ)) := by
    refine tsum_congr fun k ↦ ?_
    have hnot1 : ¬ (k + k₂ < k₁) := by omega
    have hnot2 : ¬ (k + k₂ < k₂) := by omega
    simp [(hcoord (k + k₂)).2, coordVal, hnot1, hnot2]
  rw [hpart1, hpart2, hpart3, add_assoc]

private lemma summable_sq_of_summable_nnreal {zeta : ℕ → ℝ≥0}
    (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ))) :
    Summable (fun k : ℕ ↦ (zeta k : ℝ) ^ 2) := by
  let S : ℝ := ∑' j : ℕ, (zeta j : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hzeta.mul_left S)
  have hle : (zeta k : ℝ) ≤ S := hzeta.le_tsum k fun j _ ↦ (zeta j).coe_nonneg
  rw [sq]
  exact mul_le_mul_of_nonneg_right hle (zeta k).coe_nonneg

/-- Exact Parseval frequentist MSE decomposition of the population posterior mean estimator
`postMeanG` for any summable prior eigenvalue sequence `zeta`. -/
theorem postMeanG_mse (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {zeta : ℕ → ℝ≥0} (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ))) (gStar : L2Unit) :
    Integrable (fun ω ↦ ‖postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2) P ∧
      ∫ ω, ‖postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P =
        ∑' k : ℕ,
          ((((n : ℝ) * (M.tlam k : ℝ) + 1) /
              ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1)) ^ 2 *
            ⟪M.ψ k, gStar⟫_ℝ ^ 2 +
            (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
              ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2) := by
  have := M.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℕ → ℝ := fun k ↦
    (n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
      ((n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))
  let c : ℕ → Ω → ℝ := fun k ω ↦ postMeanGCoord zeta M.tlam m n k (M.obsMatrix n gStar ω)
  have hc_law : ∀ k : ℕ, HasLaw (c k)
      (gaussianReal (s k * ⟪gStar, M.ψ k⟫_ℝ)
        (NNReal.mk (s k ^ 2) (sq_nonneg _) * (M.obsVar n k / (m : ℝ≥0)))) P := by
    intro k
    refine (gaussianReal_const_mul (allSubjMean_hasLaw M hm hn gStar k) (s k)).congr ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [c, s]
      exact postMeanGCoord_def zeta M.tlam m n k _
  have hs_le_one : ∀ k : ℕ, s k ≤ 1 := fun k ↦ by
    dsimp [s]
    rw [div_le_one (by positivity)]
    linarith [mul_nonneg hn_pos.le (M.tlam k).coe_nonneg]
  have hs_nonneg : ∀ k : ℕ, 0 ≤ s k := fun k ↦ by dsimp [s]; positivity
  have hvar_eq : ∀ k : ℕ,
      ((NNReal.mk (s k ^ 2) (sq_nonneg _) * (M.obsVar n k / (m : ℝ≥0)) : ℝ≥0) : ℝ) =
        (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
          ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2 := by
    intro k
    push_cast
    simp only [M.coe_obsVar]
    dsimp [s]
    have hden : (n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by
      positivity
    field_simp [hm_pos.ne', hn_pos.ne', hden]
    ring
  have hvar_sum : Summable (fun k : ℕ ↦
      (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_sq_of_summable_nnreal hzeta).mul_left ((n : ℝ) * (m : ℝ)))
    have h1 : (n : ℝ) * (M.tlam k : ℝ) + 1 ≤
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2 := by
      have hge1 : 1 ≤ (n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1 := by
        linarith [mul_nonneg hn_pos.le (M.tlam k).coe_nonneg,
          mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg]
      have hle : (n : ℝ) * (M.tlam k : ℝ) + 1 ≤
          (n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1 := by
        linarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg]
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  have hc_int_val : ∀ k : ℕ, Integrable (fun ω ↦ c k ω ^ 2) P ∧
      ∫ ω, c k ω ^ 2 ∂P =
        ((NNReal.mk (s k ^ 2) (sq_nonneg _) * (M.obsVar n k / (m : ℝ≥0)) : ℝ≥0) : ℝ) +
          (s k * ⟪gStar, M.ψ k⟫_ℝ) ^ 2 :=
    fun k ↦ integrable_and_integral_sq_of_hasLaw_gaussianReal (hc_law k)
  have hc_sum_int : Summable (fun k : ℕ ↦ ∫ ω, c k ω ^ 2 ∂P) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hvar_sum.add hg_sum)
    rw [(hc_int_val k).2, hvar_eq k, mul_pow, real_inner_comm]
    have hs_sq : s k ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ (hs_nonneg k) (hs_le_one k) 2
      rwa [one_pow] at hsq
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) hs_sq) _
  have hc_ae_sum : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ c k ω ^ 2) :=
    ae_summable_sq_of_summable_integral_sq (fun k ↦ (hc_law k).aemeasurable)
      (fun k ↦ (hc_int_val k).1) hc_sum_int
  let u : Ω → L2Unit := fun ω ↦ postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_postMeanG M.ψ zeta M.tlam n).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub aestronglyMeasurable_const
  let targetTerm : ℕ → ℝ := fun k ↦
    (((n : ℝ) * (M.tlam k : ℝ) + 1) /
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1)) ^ 2 *
      ⟪M.ψ k, gStar⟫_ℝ ^ 2 +
      (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2
  have hcoord : ∀ k : ℕ,
      Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) P ∧
        ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P = targetTerm k := by
    intro k
    have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P] fun ω ↦ (-⟪gStar, M.ψ k⟫_ℝ) + c k ω := by
      filter_upwards [hc_ae_sum] with ω hω
      rw [show ⟪u ω, M.ψ k⟫_ℝ =
        ⟪postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ - ⟪gStar, M.ψ k⟫_ℝ
        from inner_sub_left _ _ _, postMeanG_def, inner_hilbertSeries_right M.ψ hω k]
      ring
    have hlaw_diff := (gaussianReal_const_add (hc_law k) (-⟪gStar, M.ψ k⟫_ℝ)).congr hae
    obtain ⟨hint, hval⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal hlaw_diff
    refine ⟨hint, ?_⟩
    rw [hval, hvar_eq k]
    dsimp [targetTerm, s]
    have hden : (n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by
      positivity
    have hden' : (n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1 ≠ 0 := by
      positivity
    rw [real_inner_comm gStar (M.ψ k)]
    field_simp [hden, hden']
    ring
  have hbias_sum : Summable (fun k : ℕ ↦
      (((n : ℝ) * (M.tlam k : ℝ) + 1) /
          ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1)) ^ 2 *
        ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hg_sum
    have hle1 : ((n : ℝ) * (M.tlam k : ℝ) + 1) /
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg]
    have hnn1 : 0 ≤ ((n : ℝ) * (M.tlam k : ℝ) + 1) /
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) := by positivity
    have hsq1 : (((n : ℝ) * (M.tlam k : ℝ) + 1) /
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1)) ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ hnn1 hle1 2
      rwa [one_pow] at hsq
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) :=
    (hbias_sum.add hvar_sum).congr fun k ↦ ((hcoord k).2).symm
  obtain ⟨hu_int, hu_val⟩ :=
    integrable_and_integral_norm_sq_of_coord_sq M.ψ hu (fun k ↦ (hcoord k).1) hsum
  exact ⟨hu_int, hu_val.trans (tsum_congr fun k ↦ (hcoord k).2)⟩

/-- Coordinate noise/variance contribution $\delta_k$ in the frequentist MSE of the subject-specific
posterior mean estimator `postMeanF` under arbitrary working eigenvalues `zeta` and `tzeta` and
true subject-deviation eigenvalues `tlam`. -/
def postMeanFNoiseTerm (zeta tzeta tlam : ℕ → ℝ≥0) (m n k : ℕ) : ℝ :=
  let w : ℝ := (n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)
  let s : ℝ := (n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
    ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))
  (w + (1 - w) * s / (m : ℝ) - 1) ^ 2 * (tlam k : ℝ) +
    (w + (1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹ +
    ((m - 1 : ℕ) : ℝ) *
      (((1 - w) * s / (m : ℝ)) ^ 2 * (tlam k : ℝ) +
        ((1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹)

/-- Definitional unfolding of `postMeanFNoiseTerm`. -/
theorem postMeanFNoiseTerm_def (zeta tzeta tlam : ℕ → ℝ≥0) (m n k : ℕ) :
    postMeanFNoiseTerm zeta tzeta tlam m n k =
      let w : ℝ := (n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)
      let s : ℝ := (n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
        ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))
      (w + (1 - w) * s / (m : ℝ) - 1) ^ 2 * (tlam k : ℝ) +
        (w + (1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹ +
        ((m - 1 : ℕ) : ℝ) *
          (((1 - w) * s / (m : ℝ)) ^ 2 * (tlam k : ℝ) +
            ((1 - w) * s / (m : ℝ)) ^ 2 * (n : ℝ)⁻¹) := by
  rfl

/-- Simplification of `postMeanFNoiseTerm` when the subject-deviation eigenvalues are well-specified
(`tzeta = tlam`), `1 ≤ m`, and `1 ≤ n`. -/
theorem postMeanFNoiseTerm_wellSpecified (zeta tlam : ℕ → ℝ≥0) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (k : ℕ) :
    postMeanFNoiseTerm zeta tlam tlam m n k =
      (tlam k : ℝ) / ((n : ℝ) * (tlam k : ℝ) + 1) +
        (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 /
          (((n : ℝ) * (tlam k : ℝ) + 1) *
            ((n : ℝ) * (tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hden1 : (n : ℝ) * (tlam k : ℝ) + 1 ≠ 0 := by positivity
  have hden2 :
      (n : ℝ) * (tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by positivity
  rw [postMeanFNoiseTerm_def, hm_cast]
  dsimp only
  field_simp [hm_pos.ne', hn_pos.ne', hden1, hden2]
  ring

/-- Exact Parseval frequentist MSE decomposition of the subject-specific posterior mean estimator
`postMeanF` for any summable working eigenvalue sequences `zeta` and `tzeta`. -/
theorem postMeanF_mse (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {zeta tzeta : ℕ → ℝ≥0} (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ)))
    (htzeta : Summable (fun k : ℕ ↦ (tzeta k : ℝ))) (gStar : L2Unit) :
    Integrable
      (fun ω ↦ ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) -
        M.subjOneFunc gStar ω‖ ^ 2) P ∧
      ∫ ω, ‖postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ 2 ∂P =
        ∑' k : ℕ,
          ((1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) ^ 2 *
            ⟪M.ψ k, gStar⟫_ℝ ^ 2 +
            postMeanFNoiseTerm zeta tzeta M.tlam m n k) := by
  have := M.isProbabilityMeasure
  have hm0 : 0 < m := hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let j₀ : Fin m := ⟨0, hm0⟩
  let w : ℕ → ℝ := fun k ↦ (n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)
  let s : ℕ → ℝ := fun k ↦
    (n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
      ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))
  let v : ℕ → ℝ := fun k ↦ (1 - w k) * s k / (m : ℝ)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have hw_le_one : ∀ k, w k ≤ 1 := fun k ↦ by
    dsimp [w]; rw [div_le_one (by positivity)]; linarith
  have hw_le_mul : ∀ k, w k ≤ (n : ℝ) * (tzeta k : ℝ) := fun k ↦ by
    dsimp [w]
    exact div_le_self (by positivity) (by linarith [mul_nonneg hn_pos.le (tzeta k).coe_nonneg])
  have hv_eq : ∀ k, v k =
      (n : ℝ) * (zeta k : ℝ) /
        (((n : ℝ) * (tzeta k : ℝ) + 1) *
          ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) := by
    intro k
    dsimp [v, w, s]
    have hd1 : (n : ℝ) * (tzeta k : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by
      positivity
    field_simp [hm_pos.ne', hd1, hd2]
    ring
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦ by rw [hv_eq k]; positivity
  have hv_le_mul : ∀ k, v k ≤ (n : ℝ) * (zeta k : ℝ) := fun k ↦ by
    rw [hv_eq k]
    have hd : 1 ≤ ((n : ℝ) * (tzeta k : ℝ) + 1) *
        ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)) := by
      have h1 : 1 ≤ (n : ℝ) * (tzeta k : ℝ) + 1 := by
        linarith [mul_nonneg hn_pos.le (tzeta k).coe_nonneg]
      have h2 : 1 ≤ (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) := by
        linarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg]
      nlinarith
    exact div_le_self (by positivity) hd
  have hwv_le_one : ∀ k, w k + (m : ℝ) * v k ≤ 1 := by
    intro k
    have hident : 1 - (w k + (m : ℝ) * v k) =
        1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)) := by
      dsimp [w, v, s]
      have hd1 : (n : ℝ) * (tzeta k : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by
        positivity
      field_simp [hm_pos.ne', hd1, hd2]
      ring
    have hpos : 0 ≤ 1 - (w k + (m : ℝ) * v k) := by rw [hident]; positivity
    linarith
  have hw_plus_v_le_one : ∀ k, w k + v k ≤ 1 := fun k ↦ by
    have h1m : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hv_le : v k ≤ (m : ℝ) * v k := le_mul_of_one_le_left (hv_nonneg k) h1m
    linarith [hwv_le_one k]
  let c : ℕ → Ω → ℝ := fun k ω ↦ postMeanFCoord zeta tzeta m n k (M.obsMatrix n gStar ω)
  have hc_ae_sum : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ c k ω ^ 2) := by
    have hc_meas : ∀ k, AEMeasurable (c k) P := by
      intro k
      have hmF : Measurable (fun Y : Fin m → ℕ → ℝ ↦ postMeanFCoord zeta tzeta m n k Y) := by
        have heq : (fun Y : Fin m → ℕ → ℝ ↦ postMeanFCoord zeta tzeta m n k Y) =
            fun Y ↦ ((n : ℝ) * (tzeta k : ℝ) / ((n : ℝ) * (tzeta k : ℝ) + 1)) * subjOneObs Y k +
              (1 / ((n : ℝ) * (tzeta k : ℝ) + 1)) *
                (((n : ℝ) * (m : ℝ) * (zeta k : ℝ) /
                  ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) *
                  allSubjMean Y k) := by
          funext Y
          rw [postMeanFCoord_def, postMeanGCoord_def]
        rw [heq]
        exact (measurable_const.mul (measurable_subjOneObs k)).add
          (measurable_const.mul (measurable_const.mul (measurable_allSubjMean k)))
      exact hmF.comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)
    let aTerm : ℕ → Ω → ℝ := fun k ω ↦ w k * subjOneObs (M.obsMatrix n gStar ω) k
    let bTerm : ℕ → Ω → ℝ := fun k ω ↦
      ((m : ℝ) * v k) * allSubjMean (M.obsMatrix n gStar ω) k
    have hc_eq : ∀ k ω, c k ω = aTerm k ω + bTerm k ω := by
      intro k ω
      rw [show c k ω = postMeanFCoord zeta tzeta m n k (M.obsMatrix n gStar ω) from rfl,
        postMeanFCoord_def, postMeanGCoord_def]
      dsimp [aTerm, bTerm, w, v, s]
      have hd1 : (n : ℝ) * (tzeta k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_pos.ne', hd1]
      ring
    have ha_law : ∀ k, HasLaw (aTerm k)
        (gaussianReal (w k * ⟪gStar, M.ψ k⟫_ℝ)
          (NNReal.mk (w k ^ 2) (sq_nonneg _) * M.obsVar n k)) P := by
      intro k
      have h0 : HasLaw (fun ω ↦ subjOneObs (M.obsMatrix n gStar ω) k)
          (gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k)) P := by
        refine (M.obsMatrix_hasLaw hn gStar j₀ k).congr ?_
        exact Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [j₀]
          exact subjOneObs_apply_of_pos hm0 (M.obsMatrix n gStar ω) k
      exact gaussianReal_const_mul h0 (w k)
    have hb_law : ∀ k, HasLaw (bTerm k)
        (gaussianReal (((m : ℝ) * v k) * ⟪gStar, M.ψ k⟫_ℝ)
          (NNReal.mk (((m : ℝ) * v k) ^ 2) (sq_nonneg _) * (M.obsVar n k / (m : ℝ≥0)))) P :=
      fun k ↦ gaussianReal_const_mul (allSubjMean_hasLaw M hm hn gStar k) ((m : ℝ) * v k)
    have hc_int : ∀ k, Integrable (fun ω ↦ c k ω ^ 2) P := by
      intro k
      obtain ⟨hia, _⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal (ha_law k)
      obtain ⟨hib, _⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal (hb_law k)
      refine Integrable.mono' ((hia.const_mul 2).add (hib.const_mul 2))
        ((hc_meas k).aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hc_eq k ω]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (aTerm k ω - bTerm k ω)]
    let B : ℝ := (∑' j : ℕ, (M.tlam j : ℝ)) + 1 + ‖gStar‖ ^ 2
    have hB_ge : ∀ k : ℕ, (M.tlam k : ℝ) + (n : ℝ)⁻¹ + ⟪gStar, M.ψ k⟫_ℝ ^ 2 ≤ B := by
      intro k
      have ht : (M.tlam k : ℝ) ≤ ∑' j : ℕ, (M.tlam j : ℝ) :=
        M.summable_tlam.le_tsum k fun j _ ↦ (M.tlam j).coe_nonneg
      have hn_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      have hg_le : ⟪gStar, M.ψ k⟫_ℝ ^ 2 ≤ ‖gStar‖ ^ 2 := by
        have hcs := abs_real_inner_le_norm (M.ψ k) gStar
        rw [M.ψ.orthonormal.1 k, one_mul] at hcs
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rwa [sq_abs, real_inner_comm] at hsq
      linarith
    have hdom_sum : Summable (fun k : ℕ ↦
        2 * B * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2) +
          2 * B * (((m : ℝ) * (n : ℝ)) ^ 2 * (zeta k : ℝ) ^ 2)) :=
      ((summable_sq_of_summable_nnreal htzeta).mul_left ((n : ℝ) ^ 2) |>.mul_left (2 * B)).add
        ((summable_sq_of_summable_nnreal hzeta).mul_left (((m : ℝ) * (n : ℝ)) ^ 2)
          |>.mul_left (2 * B))
    have hc_sum : Summable (fun k : ℕ ↦ ∫ ω, c k ω ^ 2 ∂P) := by
      refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (fun k ↦ ?_) hdom_sum
      obtain ⟨hia, hva⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal (ha_law k)
      obtain ⟨hib, hvb⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal (hb_law k)
      have hle_pt : ∀ ω, c k ω ^ 2 ≤ 2 * aTerm k ω ^ 2 + 2 * bTerm k ω ^ 2 := fun ω ↦ by
        rw [hc_eq k ω]
        nlinarith [sq_nonneg (aTerm k ω - bTerm k ω)]
      have hint_le : ∫ ω, c k ω ^ 2 ∂P ≤
          ∫ ω, (2 * aTerm k ω ^ 2 + 2 * bTerm k ω ^ 2) ∂P :=
        integral_mono (hc_int k) ((hia.const_mul 2).add (hib.const_mul 2)) hle_pt
      rw [integral_add (hia.const_mul 2) (hib.const_mul 2), integral_const_mul,
        integral_const_mul, hva, hvb] at hint_le
      refine hint_le.trans (add_le_add ?_ ?_)
      · push_cast
        simp only [M.coe_obsVar]
        have hw_sq : w k ^ 2 ≤ (n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (hw_nonneg k) (hw_le_mul k) 2
          rwa [mul_pow] at hsq
        calc 2 * (w k ^ 2 * ((M.tlam k : ℝ) + (n : ℝ)⁻¹) + (w k * ⟪gStar, M.ψ k⟫_ℝ) ^ 2)
            = 2 * ((M.tlam k : ℝ) + (n : ℝ)⁻¹ + ⟪gStar, M.ψ k⟫_ℝ ^ 2) * w k ^ 2 := by ring
          _ ≤ 2 * B * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hB_ge k) (by norm_num))
              hw_sq (sq_nonneg _) (by positivity)
      · push_cast
        simp only [M.coe_obsVar]
        have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
        have hdiv_le : ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) ≤ (M.tlam k : ℝ) + (n : ℝ)⁻¹ :=
          div_le_self (by positivity) hm1
        have hmv_sq : ((m : ℝ) * v k) ^ 2 ≤ ((m : ℝ) * (n : ℝ)) ^ 2 * (zeta k : ℝ) ^ 2 := by
          have h : (m : ℝ) * v k ≤ (m : ℝ) * ((n : ℝ) * (zeta k : ℝ)) :=
            mul_le_mul_of_nonneg_left (hv_le_mul k) hm_pos.le
          have hsq := pow_le_pow_left₀ (mul_nonneg hm_pos.le (hv_nonneg k)) h 2
          calc ((m : ℝ) * v k) ^ 2
              ≤ ((m : ℝ) * ((n : ℝ) * (zeta k : ℝ))) ^ 2 := hsq
            _ = ((m : ℝ) * (n : ℝ)) ^ 2 * (zeta k : ℝ) ^ 2 := by ring
        calc 2 * (((m : ℝ) * v k) ^ 2 * (((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) +
              ((m : ℝ) * v k * ⟪gStar, M.ψ k⟫_ℝ) ^ 2)
            ≤ 2 * (((m : ℝ) * v k) ^ 2 * ((M.tlam k : ℝ) + (n : ℝ)⁻¹) +
              ((m : ℝ) * v k) ^ 2 * ⟪gStar, M.ψ k⟫_ℝ ^ 2) := by
              rw [mul_pow ((m : ℝ) * v k) ⟪gStar, M.ψ k⟫_ℝ]
              refine mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg _)) le_rfl)
                (by norm_num)
          _ = 2 * ((M.tlam k : ℝ) + (n : ℝ)⁻¹ + ⟪gStar, M.ψ k⟫_ℝ ^ 2) * ((m : ℝ) * v k) ^ 2 := by
            ring
          _ ≤ 2 * B * (((m : ℝ) * (n : ℝ)) ^ 2 * (zeta k : ℝ) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hB_ge k) (by norm_num))
              hmv_sq (sq_nonneg _) (by positivity)
    exact ae_summable_sq_of_summable_integral_sq hc_meas hc_int hc_sum
  let u : Ω → L2Unit :=
    fun ω ↦ postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_postMeanF M.ψ zeta tzeta n).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub (M.aestronglyMeasurable_subjOneFunc gStar)
  have hsubj_ae : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ = ⟪gStar, M.ψ k⟫_ℝ + √(M.tlam k : ℝ) * M.ξ j₀ k ω := by
    intro k
    filter_upwards [karhunenLoeve_inner_basis_ae M.ψ gStar M.summable_tlam (M.hξ_law j₀) k]
      with ω hω
    rw [M.subjOneFunc_eq_of_pos hm0, M.subjFunc_def]
    exact hω
  let targetTerm : ℕ → ℝ := fun k ↦
    (1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) ^ 2 *
      ⟪M.ψ k, gStar⟫_ℝ ^ 2 +
      postMeanFNoiseTerm zeta tzeta M.tlam m n k
  have hcoord : ∀ k : ℕ,
      Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 2) P ∧
        ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P = targetTerm k := by
    intro k
    let Zk := Sum.elim (fun (j : Fin m) ω ↦ M.ξ j k ω)
      (fun (j : Fin m) ω ↦ M.wienerCoord j k ω)
    let ck : Fin m ⊕ Fin m → ℝ :=
      Sum.elim
        (fun j ↦ if j.1 = 0 then (w k + v k - 1) * √(M.tlam k : ℝ) else v k * √(M.tlam k : ℝ))
        (fun j ↦ if j.1 = 0 then (w k + v k) * ((n : ℝ) ^ (-(1 / 2 : ℝ)))
          else v k * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
    let bias_k : ℝ :=
      -(1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) *
        ⟪gStar, M.ψ k⟫_ℝ
    have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P]
        fun ω ↦ bias_k + ∑ a : Fin m ⊕ Fin m, ck a * Zk a ω := by
      filter_upwards [hc_ae_sum, M.obsMatrix_ae_eq n gStar, hsubj_ae k] with ω hcsum hobs hsub
      rw [show ⟪u ω, M.ψ k⟫_ℝ =
        ⟪postMeanF M.ψ zeta tzeta n (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ -
          ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ from inner_sub_left _ _ _,
        postMeanF_def, inner_hilbertSeries_right M.ψ hcsum k]
      change postMeanFCoord zeta tzeta m n k (M.obsMatrix n gStar ω) - _ = _
      rw [postMeanFCoord_def, postMeanGCoord_def, subjOneObs_apply_of_pos hm0, allSubjMean_def,
        hsub, Fintype.sum_sum_type]
      have hobs_sum : (∑ j : Fin m, M.obsMatrix n gStar ω j k) =
          (m : ℝ) * ⟪gStar, M.ψ k⟫_ℝ +
            √(M.tlam k : ℝ) * (M.ξ j₀ k ω + ∑ j : Fin m, if j.1 = 0 then 0 else M.ξ j k ω) +
            ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (M.wienerCoord j₀ k ω +
                ∑ j : Fin m, if j.1 = 0 then 0 else M.wienerCoord j k ω) := by
        have hterm : (fun j : Fin m ↦ M.obsMatrix n gStar ω j k) =
            fun j : Fin m ↦ ⟪gStar, M.ψ k⟫_ℝ + √(M.tlam k : ℝ) * M.ξ j k ω +
              ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω := by
          ext j; exact hobs j k
        rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hterm j, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum, sum_fin_split_zero hm0 (fun j ↦ M.ξ j k ω),
          sum_fin_split_zero hm0 (fun j ↦ M.wienerCoord j k ω)]
      rw [hobs_sum, hobs j₀ k, sum_fin_split_zero hm0 (fun j ↦ ck (Sum.inl j) * Zk (Sum.inl j) ω),
        sum_fin_split_zero hm0 (fun j ↦ ck (Sum.inr j) * Zk (Sum.inr j) ω)]
      have hξ_rest : (∑ x : Fin m, if x.1 = 0 then 0 else ck (Sum.inl x) * Zk (Sum.inl x) ω) =
          v k * √(M.tlam k : ℝ) * ∑ j : Fin m, if j.1 = 0 then 0 else M.ξ j k ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [ck, Zk]; split_ifs <;> ring
      have hw_rest : (∑ x : Fin m, if x.1 = 0 then 0 else ck (Sum.inr x) * Zk (Sum.inr x) ω) =
          v k * ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
            ∑ j : Fin m, if j.1 = 0 then 0 else M.wienerCoord j k ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [ck, Zk]; split_ifs <;> ring
      rw [hξ_rest, hw_rest]
      change _ = bias_k + (((w k + v k - 1) * √(M.tlam k : ℝ) * M.ξ j₀ k ω + _) +
        ((w k + v k) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j₀ k ω + _))
      dsimp [bias_k, w, v, s]
      have hd1 : (n : ℝ) * (tzeta k : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : (n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≠ 0 := by
        positivity
      field_simp [hm_pos.ne', hd1, hd2]
      ring
    have hsum_law := hasLaw_finset_sum_mul_gaussianReal (mode_stdGaussian_iIndepFun M k)
      (mode_stdGaussian_hasLaw M k) Finset.univ ck
    have hlaw_diff := (gaussianReal_const_add hsum_law bias_k).congr hae
    obtain ⟨hint, hval⟩ := integrable_and_integral_sq_of_hasLaw_gaussianReal hlaw_diff
    refine ⟨hint, ?_⟩
    rw [hval]
    simp only [mul_zero, Finset.sum_const_zero, mul_one, zero_add]
    rw [NNReal.coe_sum, Fintype.sum_sum_type]
    have hsq1 : (∑ j : Fin m, (NNReal.mk (ck (Sum.inl j) ^ 2) (sq_nonneg _) : ℝ)) =
        (w k + v k - 1) ^ 2 * (M.tlam k : ℝ) +
          ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (M.tlam k : ℝ)) := by
      have hite : (fun j : Fin m ↦ (NNReal.mk (ck (Sum.inl j) ^ 2) (sq_nonneg _) : ℝ)) =
          fun j : Fin m ↦ if j.1 = 0 then (w k + v k - 1) ^ 2 * (M.tlam k : ℝ)
            else v k ^ 2 * (M.tlam k : ℝ) := by
        ext j; dsimp [ck]
        split_ifs <;> simp [mul_pow, Real.sq_sqrt (M.tlam k).coe_nonneg]
      rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
    have hsq2 : (∑ j : Fin m, (NNReal.mk (ck (Sum.inr j) ^ 2) (sq_nonneg _) : ℝ)) =
        (w k + v k) ^ 2 * (n : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (n : ℝ)⁻¹) := by
      have hite : (fun j : Fin m ↦ (NNReal.mk (ck (Sum.inr j) ^ 2) (sq_nonneg _) : ℝ)) =
          fun j : Fin m ↦ if j.1 = 0 then (w k + v k) ^ 2 * (n : ℝ)⁻¹
            else v k ^ 2 * (n : ℝ)⁻¹ := by
        ext j; dsimp [ck]
        split_ifs
        · simp only [NNReal.coe_mk, mul_pow, rpow_neg_half_sq_eq_inv hn]
        · rw [NNReal.coe_mk, mul_pow, rpow_neg_half_sq_eq_inv hn]
      rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
    rw [hsq1, hsq2]
    dsimp [targetTerm, bias_k, postMeanFNoiseTerm, w, v, s]
    rw [real_inner_comm gStar (M.ψ k)]
    ring
  have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  have hbias_sum : Summable (fun k : ℕ ↦
      (1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) ^ 2 *
        ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hg_sum
    have hle1 : 1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [mul_nonneg hn_pos.le (tzeta k).coe_nonneg,
        mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg]
    have hnn1 : 0 ≤ 1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ)) := by
      positivity
    have hsq1 : (1 / ((n : ℝ) * (tzeta k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (zeta k : ℝ))) ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ hnn1 hle1 2
      rwa [one_pow] at hsq
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  let Tmax : ℝ := ∑' j : ℕ, (M.tlam j : ℝ)
  have hnoise_sum : Summable (fun k : ℕ ↦ postMeanFNoiseTerm zeta tzeta M.tlam m n k) := by
    have hs1 : Summable (fun k : ℕ ↦ (M.tlam k : ℝ)) := M.summable_tlam
    have hs2 : Summable (fun k : ℕ ↦ 2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2)) :=
      ((summable_sq_of_summable_nnreal htzeta).mul_left ((n : ℝ) ^ 2)).mul_left (2 * (n : ℝ)⁻¹)
    have hs3 : Summable (fun k : ℕ ↦
        (2 * (n : ℝ)⁻¹ + ((m - 1 : ℕ) : ℝ) * (Tmax + (n : ℝ)⁻¹)) *
          ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2)) :=
      ((summable_sq_of_summable_nnreal hzeta).mul_left ((n : ℝ) ^ 2)).mul_left _
    refine Summable.of_nonneg_of_le
      (fun k ↦ by rw [postMeanFNoiseTerm_def]; dsimp only; positivity)
      (fun k ↦ ?_) ((hs1.add hs2).add hs3)
    change (w k + v k - 1) ^ 2 * (M.tlam k : ℝ) + (w k + v k) ^ 2 * (n : ℝ)⁻¹ +
        ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (M.tlam k : ℝ) + v k ^ 2 * (n : ℝ)⁻¹) ≤ _
    have h1 : (w k + v k - 1) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ w k + v k := add_nonneg (hw_nonneg k) (hv_nonneg k)
      have hle := hw_plus_v_le_one k
      nlinarith
    have h2 : (w k + v k) ^ 2 ≤ 2 * w k ^ 2 + 2 * v k ^ 2 := by
      nlinarith [sq_nonneg (w k - v k)]
    have hw_sq : w k ^ 2 ≤ (n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (hw_nonneg k) (hw_le_mul k) 2
      rwa [mul_pow] at hsq
    have hv_sq : v k ^ 2 ≤ (n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (hv_nonneg k) (hv_le_mul k) 2
      rwa [mul_pow] at hsq
    have ht_le : (M.tlam k : ℝ) ≤ Tmax :=
      M.summable_tlam.le_tsum k fun j _ ↦ (M.tlam j).coe_nonneg
    have ht1 : (w k + v k - 1) ^ 2 * (M.tlam k : ℝ) ≤ (M.tlam k : ℝ) :=
      mul_le_of_le_one_left (M.tlam k).coe_nonneg h1
    have ht2 : (w k + v k) ^ 2 * (n : ℝ)⁻¹ ≤
        2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2) +
          2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by
      calc (w k + v k) ^ 2 * (n : ℝ)⁻¹
          ≤ (2 * w k ^ 2 + 2 * v k ^ 2) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 2 * (n : ℝ)⁻¹ * w k ^ 2 + 2 * (n : ℝ)⁻¹ * v k ^ 2 := by ring
        _ ≤ 2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (tzeta k : ℝ) ^ 2) +
              2 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by gcongr
    have ht3 : ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (M.tlam k : ℝ) + v k ^ 2 * (n : ℝ)⁻¹) ≤
        ((m - 1 : ℕ) : ℝ) * (Tmax + (n : ℝ)⁻¹) * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by
      calc ((m - 1 : ℕ) : ℝ) * (v k ^ 2 * (M.tlam k : ℝ) + v k ^ 2 * (n : ℝ)⁻¹)
          = ((m - 1 : ℕ) : ℝ) * ((M.tlam k : ℝ) + (n : ℝ)⁻¹) * v k ^ 2 := by ring
        _ ≤ ((m - 1 : ℕ) : ℝ) * (Tmax + (n : ℝ)⁻¹) * ((n : ℝ) ^ 2 * (zeta k : ℝ) ^ 2) := by
            gcongr
    linarith
  have hsum : Summable (fun k : ℕ ↦ ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 2 ∂P) :=
    (hbias_sum.add hnoise_sum).congr fun k ↦ ((hcoord k).2).symm
  obtain ⟨hu_int, hu_val⟩ :=
    integrable_and_integral_norm_sq_of_coord_sq M.ψ hu (fun k ↦ (hcoord k).1) hsum
  exact ⟨hu_int, hu_val.trans (tsum_congr fun k ↦ (hcoord k).2)⟩

end FrequentistMSE

end Papers.arxiv_2310_02968
