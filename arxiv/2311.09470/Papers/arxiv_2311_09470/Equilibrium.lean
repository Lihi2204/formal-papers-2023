module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Clenet, François Massol, Jamal
   Najim, "Impact of a block structure on the Lotka-Volterra model", arXiv:2311.09470 (v4),
   https://arxiv.org/abs/2311.09470. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LotkaVolterraStability
public import Papers.arxiv_2311_09470.Defs
import PaperLib.Probability.RandomMatrix.SemicircleLaw
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.RandomMatrixUniversality.RealGaussianNorm
import PaperLib.Probability.RandomMatrixUniversality.RectGaussianNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Unique Globally Stable Equilibrium of the Block-Structured Lotka-Volterra Model

Macroscopic moment and spectral-norm bounds for block-structured Gaussian interaction matrices,
per-capita invasion-rate characterization of non-invadability, eigenvalue characterization of
Lyapunov diagonal stability and Takeuchi-Adachi global stability, Gaussian variance-profile law of
`H = B + Bᵀ`, almost-sure eventual unique globally stable equilibrium for `b` and `2` communities
(with a Gaussian counterexample under left multiplication by `diag(β)` at unequal proportions),
and the single-community reduction `2 σ² < 1 ↔ σ < 1 / √2`.

## Main declarations & source correspondence (`arXiv:2311.09470v4`)
* `L147–153`: `integral_blockInteractionMatrix_mulVec_macroscopic`,
  `integral_sq_blockInteractionMatrix_mulVec`, `ae_eventually_l2_opNorm_blockInteractionMatrix_le`.
* `\label{eq:block_non_inva_1}`–`\label{th:block_takeuchi}`:
  `tendsto_invasionRate_unitGrowthLVField`, `isLyapunovDiagStable_iff_exists_eigenvalues_neg`,
  `takeuchi_adachi_genericLV`, `takeuchi_adachi_unitGrowthLV`.
* `\label{th:block_unicite_centered}` (`L366–479`, `L1418–1443`):
  `posDef_one_sub_add_transpose_of_l2_opNorm_lt_two`, `iIndepFun_and_hasLaw_symmInteractionMatrix`,
  `ae_eventually_unique_equilibrium_b_blocks`, `ae_eventually_unique_equilibrium_two_blocks`,
  `ae_eventually_unique_equilibrium_equal_two_blocks`, `exists_intended_domain_equilibrium_model`,
  `exists_counterexample_paperDiagBetaSymmSq_lt_one`, `singleCommunity_stability_threshold_iff`.

All definitions and theorems in this module rely only on standard Lean axioms.
-/

public section
namespace Papers.arxiv_2311_09470
noncomputable section
open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix NNReal

/-! ### 1. Macroscopic Mean, Variance, and Operator-Norm Bounds -/

private lemma hasLaw_zero_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    HasLaw (fun _ : Ω ↦ (0 : ℝ)) (gaussianReal 0 (0 : ℝ).toNNReal) P := by
  rw [Real.toNNReal_zero, gaussianReal_zero_var]
  exact { aemeasurable := aemeasurable_const, map_eq := Measure.map_const P (0 : ℝ) ▸ by simp }

private lemma iIndepFun_zero_const {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : iIndepFun (fun (_ : ι) (_ : Ω) ↦ (0 : ℝ)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  by_cases h : ∀ i ∈ S, (0 : ℝ) ∈ sets i
  · rw [Set.eq_univ_iff_forall.mpr fun _ ↦ Set.mem_iInter₂.mpr fun i hi ↦ h i hi, measure_univ]
    exact (Finset.prod_eq_one fun i hi ↦ by
      rw [show (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets i = Set.univ from
        Set.eq_univ_iff_forall.mpr fun _ ↦ h i hi, measure_univ]).symm
  · push Not at h; rcases h with ⟨i₀, hi₀, hnot⟩
    rw [Set.eq_empty_iff_forall_notMem.mpr fun _ hall ↦ hnot (Set.mem_iInter₂.mp hall i₀ hi₀),
      measure_empty, eq_comm]
    exact Finset.prod_eq_zero hi₀ (by
      rw [show (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' sets i₀ = ∅ by ext; simp [hnot], measure_empty])

private lemma hasLaw_stdNormal_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    Integrable X P ∧ Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = 1 := by
  have hm2 := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := hm2.integrable one_le_two
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (hm2.integrable_norm_pow two_ne_zero).congr (Eventually.of_forall fun x ↦ by simp [sq_abs])
  refine ⟨hX.integrable_comp h1, hX.integrable_comp h2,
    by rw [hX.integral_eq, integral_id_gaussianReal], ?_⟩
  simpa [Function.comp_def] using (hX.integral_comp (f := fun x : ℝ ↦ x ^ 2)
    h2.aestronglyMeasurable).trans (TauCeti.Probability.integral_sq_gaussianReal 0 1)

private lemma hasLaw_const_mul_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (c : ℝ) :
    HasLaw (fun ω ↦ c * X ω) (gaussianReal 0 (c ^ 2).toNNReal) P :=
  ({ aemeasurable := (measurable_const_mul c).aemeasurable
     map_eq := by
       rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext
       simp [Real.toNNReal_of_nonneg (sq_nonneg c)] } :
    HasLaw (c * ·) (gaussianReal 0 (c ^ 2).toNNReal) (gaussianReal 0 1)).comp hX

/-- Zero macroscopic mean `E[(B x)_k] = 0` for any deterministic abundance vector `x`. -/
theorem integral_blockInteractionMatrix_mulVec_macroscopic {b : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    {A : Ω → Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
    (hlaw : ∀ k ℓ, HasLaw (fun ω ↦ A ω k ℓ) (gaussianReal 0 1) P)
    (x : Fin (totalSpecies blockSize) → ℝ) (k : Fin (totalSpecies blockSize)) :
    ∫ ω, (blockInteractionMatrix blockSize s (A ω) *ᵥ x) k ∂P = 0 := by
  let c ℓ := (Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ *
    s (communityOf blockSize k) (communityOf blockSize ℓ) * x ℓ
  have heq : (fun ω ↦ (blockInteractionMatrix blockSize s (A ω) *ᵥ x) k) =
      fun ω ↦ ∑ ℓ, c ℓ * A ω k ℓ := by
    ext ω; simp only [Matrix.mulVec, dotProduct, blockInteractionMatrix_apply, c]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, integral_finsetSum _ fun ℓ _ ↦ ((hasLaw_stdNormal_moments (hlaw k ℓ)).1).const_mul _]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [integral_const_mul, (hasLaw_stdNormal_moments (hlaw k ℓ)).2.2.1, mul_zero]

/-- Exact macroscopic second moment `E[((B x)_k)^2] = n⁻¹ ∑_ℓ s_{c(k), c(ℓ)}^2 x_ℓ^2`. -/
theorem integral_sq_blockInteractionMatrix_mulVec {b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    {A : Ω → Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
    (hind : iIndepFun (fun p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize) ↦
      fun ω ↦ A ω p.1 p.2) P)
    (hlaw : ∀ k ℓ, HasLaw (fun ω ↦ A ω k ℓ) (gaussianReal 0 1) P)
    (x : Fin (totalSpecies blockSize) → ℝ) (k : Fin (totalSpecies blockSize)) :
    ∫ ω, ((blockInteractionMatrix blockSize s (A ω) *ᵥ x) k) ^ 2 ∂P =
      (totalSpecies blockSize : ℝ)⁻¹ * ∑ ℓ : Fin (totalSpecies blockSize),
        (s (communityOf blockSize k) (communityOf blockSize ℓ)) ^ 2 * (x ℓ) ^ 2 := by
  have hn_pos : 0 < (totalSpecies blockSize : ℝ) := Nat.cast_pos.mpr k.pos
  let c ℓ := (Real.sqrt (totalSpecies blockSize : ℝ))⁻¹ *
    s (communityOf blockSize k) (communityOf blockSize ℓ) * x ℓ
  have hsq : (fun ω ↦ ((blockInteractionMatrix blockSize s (A ω) *ᵥ x) k) ^ 2) =
      fun ω ↦ ∑ ℓ₁, ∑ ℓ₂, (c ℓ₁ * c ℓ₂) * (A ω k ℓ₁ * A ω k ℓ₂) := by
    ext ω; have h1 : (blockInteractionMatrix blockSize s (A ω) *ᵥ x) k = ∑ ℓ, c ℓ * A ω k ℓ := by
      simp only [Matrix.mulVec, dotProduct, blockInteractionMatrix_apply, c]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp ℓ₁ ℓ₂ : Integrable (fun ω ↦ (c ℓ₁ * c ℓ₂) * (A ω k ℓ₁ * A ω k ℓ₂)) P := by
    rcases eq_or_ne ℓ₁ ℓ₂ with rfl | hne
    · simpa [sq] using ((hasLaw_stdNormal_moments (hlaw k ℓ₁)).2.1).const_mul (c ℓ₁ * c ℓ₁)
    · exact ((iIndepFun.indepFun hind (fun h ↦ hne (Prod.mk.inj h).2)).integrable_mul
        (hasLaw_stdNormal_moments (hlaw k ℓ₁)).1
        (hasLaw_stdNormal_moments (hlaw k ℓ₂)).1).const_mul _
  rw [hsq, integral_finsetSum _ fun ℓ₁ _ ↦ integrable_finsetSum _ fun ℓ₂ _ ↦ hp ℓ₁ ℓ₂,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
  rw [integral_finsetSum _ fun ℓ₂ _ ↦ hp ℓ₁ ℓ₂, Finset.sum_eq_single ℓ₁]
  · rw [integral_const_mul, show ∫ ω, A ω k ℓ₁ * A ω k ℓ₁ ∂P = 1 by
      simpa [sq] using (hasLaw_stdNormal_moments (hlaw k ℓ₁)).2.2.2, mul_one,
      show c ℓ₁ * c ℓ₁ = ((Real.sqrt (totalSpecies blockSize : ℝ))⁻¹) ^ 2 *
        (s (communityOf blockSize k) (communityOf blockSize ℓ₁) ^ 2 * x ℓ₁ ^ 2) by dsimp [c]; ring,
      inv_pow, Real.sq_sqrt hn_pos.le]
  · intro ℓ₂ _ hne; rw [integral_const_mul, (iIndepFun.indepFun hind
      (fun h ↦ hne (Prod.mk.inj h).2.symm)).integral_fun_mul_eq_mul_integral
      (hasLaw_stdNormal_moments (hlaw k ℓ₁)).1.aestronglyMeasurable
      (hasLaw_stdNormal_moments (hlaw k ℓ₂)).1.aestronglyMeasurable,
      (hasLaw_stdNormal_moments (hlaw k ℓ₁)).2.2.1, zero_mul, mul_zero]
  · exact fun hmem ↦ (hmem (Finset.mem_univ ℓ₁)).elim

section MacroscopicOpNorm
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_submatrix_finCongr {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (M : Matrix (Fin n₁) (Fin n₁) ℝ) :
    ‖M.submatrix (finCongr h).symm (finCongr h).symm‖ = ‖M‖ := by subst h; simp

private lemma blockSubmatrix_props {b N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (bs : Fin b → ℕ) (hm : totalSpecies bs = N) (s : Matrix (Fin b) (Fin b) ℝ)
    {A : Ω → Matrix (Fin (totalSpecies bs)) (Fin (totalSpecies bs)) ℝ}
    (hind : iIndepFun (fun p : Fin (totalSpecies bs) × Fin (totalSpecies bs) ↦
      fun ω ↦ A ω p.1 p.2) P)
    (hlaw : ∀ k ℓ, HasLaw (fun ω ↦ A ω k ℓ) (gaussianReal 0 1) P) :
    let e := (finCongr hm).symm
    iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦
      (blockInteractionMatrix bs s (A ω)).submatrix e e p.1 p.2) P ∧
    ∀ i j : Fin N, HasLaw (fun ω ↦ (blockInteractionMatrix bs s (A ω)).submatrix e e i j)
      (gaussianReal 0
        (s (communityOf bs (e i)) (communityOf bs (e j)) ^ 2 / (N : ℝ)).toNNReal) P := by
  subst hm; refine ⟨(iIndepFun.comp hind (fun p x ↦ (Real.sqrt (totalSpecies bs : ℝ))⁻¹ *
      s (communityOf bs p.1) (communityOf bs p.2) * x) fun _ ↦
        measurable_const.mul measurable_id).congr
      fun _ ↦ Eventually.of_forall fun _ ↦ by simp, fun i j ↦ ?_⟩
  have hN : 0 < (totalSpecies bs : ℝ) := Nat.cast_pos.mpr i.pos
  let c := (Real.sqrt (totalSpecies bs : ℝ))⁻¹ * s (communityOf bs i) (communityOf bs j)
  have hc : c ^ 2 = s (communityOf bs i) (communityOf bs j) ^ 2 / (totalSpecies bs : ℝ) := by
    dsimp [c]; rw [mul_pow, inv_pow, Real.sq_sqrt hN.le, div_eq_inv_mul]
  exact (hc ▸ hasLaw_const_mul_stdNormal (hlaw i j) c).congr
    (Eventually.of_forall fun _ ↦ by simp [c])

/-- Almost-sure macroscopic `O(1)` spectral-norm bound `‖B_m‖ ≤ 2 √(∑_{i, j} s_{i j}^2) + δ`. -/
theorem ae_eventually_l2_opNorm_blockInteractionMatrix_le {b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (blockSize : ℕ → Fin b → ℕ)
    (hinj : Function.Injective (fun m ↦ totalSpecies (blockSize m))) (s : Matrix (Fin b) (Fin b) ℝ)
    (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ)
    (hind : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) P)
    (hlaw : ∀ m k ℓ, HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ‖blockInteractionMatrix (blockSize m) s (A m ω)‖ ≤
      2 * Real.sqrt (∑ i : Fin b, ∑ j : Fin b, s i j ^ 2) + δ := by
  classical
  let ρ : ℝ := ∑ i : Fin b, ∑ j : Fin b, s i j ^ 2
  have hρ : 0 ≤ ρ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_le i j : s i j ^ 2 ≤ ρ :=
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  let v (N : ℕ) (i j : Fin N) : ℝ := if h : ∃ m, totalSpecies (blockSize m) = N then
    let e := (finCongr h.choose_spec).symm
    s (communityOf (blockSize h.choose) (e i))
      (communityOf (blockSize h.choose) (e j)) ^ 2 / N else 0
  let M (N : ℕ) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
    if h : ∃ m, totalSpecies (blockSize m) = N then
      (blockInteractionMatrix (blockSize h.choose) s (A h.choose ω)).submatrix
        (finCongr h.choose_spec).symm (finCongr h.choose_spec).symm else 0
  have hmax N i j : v N i j ≤ ρ / (N : ℝ) := by
    dsimp [v]; split_ifs
    exacts [div_le_div_of_nonneg_right (hs_le _ _) (Nat.cast_nonneg N), by positivity]
  have hrc {N : ℕ} (k : Fin N) (f : Fin N → ℝ) (hf : ∀ l, f l ≤ ρ / (N : ℝ)) :
      ∑ l, f l ≤ ρ + ρ / (N : ℝ) := by
    have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr k.pos).ne'
    exact ((Finset.sum_le_sum fun l _ ↦ hf l).trans_eq (by simp; field_simp [hN])).trans
      (le_add_of_nonneg_right (div_nonneg hρ (Nat.cast_nonneg N)))
  have bp {N : ℕ} (h : ∃ m, totalSpecies (blockSize m) = N) :=
    blockSubmatrix_props _ h.choose_spec s (hind _) (hlaw _)
  have hae := ProbabilityTheory.ae_eventually_l2_opNorm_le_rectGaussianProfile hρ hρ hδ v
    (fun N i j ↦ by dsimp [v]; split_ifs <;> positivity)
    (fun N i ↦ hrc i _ (hmax N i)) (fun N j ↦ hrc j _ fun i ↦ hmax N i j) hmax M
    (fun N ↦ by dsimp [M]; split_ifs with h; exacts [(bp h).1, iIndepFun_zero_const P])
    (fun N i j ↦ by dsimp [M, v]; split_ifs with h; exacts [(bp h).2 i j, hasLaw_zero_const P])
  filter_upwards [hae] with ω hω
  filter_upwards [(Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite).eventually hω] with m hm
  have hex : ∃ m', totalSpecies (blockSize m') = totalSpecies (blockSize m) := ⟨m, rfl⟩
  have hM_eq : M (totalSpecies (blockSize m)) ω =
      (blockInteractionMatrix (blockSize hex.choose) s (A hex.choose ω)).submatrix
        (finCongr hex.choose_spec).symm (finCongr hex.choose_spec).symm := by simp [M, hex]
  rwa [hM_eq, l2_opNorm_submatrix_finCongr, hinj hex.choose_spec] at hm

end MacroscopicOpNorm

/-! ### 2. Non-Invadability Limit, Lyapunov Diagonal Stability, and Takeuchi-Adachi Theorem -/

/-- Right-sided per-capita invasion-rate limit when species `k` is absent (`x^*_k = 0`). -/
theorem tendsto_invasionRate_genericLVField {n : ℕ} (r : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    {xStar : Fin n → ℝ} {k : Fin n} (hxk : xStar k = 0) :
    Tendsto (fun u : ℝ ↦ u⁻¹ * genericLVField r B (Function.update xStar k u) k)
      (𝓝[>] 0) (𝓝 (r k - xStar k + (B *ᵥ xStar) k)) := by
  have hupd : Continuous (fun u : ℝ ↦ Function.update xStar k u) := continuous_pi fun j ↦ by
    by_cases hj : j = k
    · subst hj; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hj] using continuous_const
  have hcont : Continuous (fun u : ℝ ↦ r k - u + (B *ᵥ Function.update xStar k u) k) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hat0 : r k - 0 + (B *ᵥ Function.update xStar k 0) k = r k - xStar k + (B *ᵥ xStar) k := by
    rw [Function.update_eq_self_iff.mpr hxk.symm, hxk]
  refine (hat0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [genericLVField_apply, Function.update_self, inv_mul_cancel_left₀ hu.ne']

/-- Unit-growth specialization (`r = 1`) of the per-capita invasion-rate limit at `x^*_k = 0`. -/
theorem tendsto_invasionRate_unitGrowthLVField {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {xStar : Fin n → ℝ} {k : Fin n} (hxk : xStar k = 0) :
    Tendsto (fun u : ℝ ↦ u⁻¹ * unitGrowthLVField B (Function.update xStar k u) k)
      (𝓝[>] 0) (𝓝 (1 - xStar k + (B *ᵥ xStar) k)) := by
  simpa [unitGrowthLVField_def] using tendsto_invasionRate_genericLVField 1 B hxk

/-- Non-positivity of the invasion-rate limit at `x^*_k = 0` iff `1 - x^*_k + (B x^*)_k ≤ 0`. -/
theorem invasionRate_limit_nonpos_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {xStar : Fin n → ℝ} {k : Fin n} (hxk : xStar k = 0) :
    (∃ L : ℝ, Tendsto (fun u : ℝ ↦ u⁻¹ * unitGrowthLVField B (Function.update xStar k u) k)
      (𝓝[>] 0) (𝓝 L) ∧ L ≤ 0) ↔ 1 - xStar k + (B *ᵥ xStar) k ≤ 0 := by
  have hlim := tendsto_invasionRate_unitGrowthLVField B hxk
  exact ⟨fun ⟨L, hL, hle⟩ ↦ tendsto_nhds_unique hlim hL ▸ hle, fun hle ↦ ⟨_, hlim, hle⟩⟩

/-- Every symmetric real matrix of the form `diag(d) * M + Mᵀ * diag(d)` is Hermitian. -/
theorem isHermitian_diag_mul_add_transpose_mul {n : ℕ} (d : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, add_comm]

/-- Equivalence between `Matrix.IsLyapunovDiagStable M` and negativity of all eigenvalues of
`diag(d) * M + Mᵀ * diag(d)`. -/
theorem isLyapunovDiagStable_iff_exists_eigenvalues_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsLyapunovDiagStable ↔ ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧
      ∀ i : Fin n, (isHermitian_diag_mul_add_transpose_mul d M).eigenvalues i < 0 := by
  rw [Matrix.isLyapunovDiagStable_iff]; refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  have hQ := isHermitian_diag_mul_add_transpose_mul d M; rw [hQ.neg.posDef_iff_eigenvalues_pos]
  have h1 : (∀ j, 0 < hQ.neg.eigenvalues j) ↔
      ∀ x ∈ spectrum ℝ (-(Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d)), 0 < x := by
    rw [hQ.neg.spectrum_real_eq_range_eigenvalues]; simp
  have h2 : (∀ i, hQ.eigenvalues i < 0) ↔
      ∀ x ∈ spectrum ℝ (Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d), x < 0 := by
    rw [hQ.spectrum_real_eq_range_eigenvalues]; simp
  rw [h1, h2, ← spectrum.neg_eq]
  exact ⟨fun h x hx ↦ neg_pos.mp (h (-x) (Set.neg_mem_neg.mpr hx)),
    fun h x hx ↦ by rw [Set.mem_neg] at hx; exact neg_neg x ▸ neg_pos.mpr (h (-x) hx)⟩

/-- Bridge identity between `genericLVField r B` and
`ODE.generalizedLotkaVolterraField r (-1 + B)`. -/
theorem genericLVField_eq_lotkaVolterraField {n : ℕ} (r : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    genericLVField r B = ODE.generalizedLotkaVolterraField r (-1 + B) := by
  ext y k
  simp only [genericLVField_apply, ODE.generalizedLotkaVolterraField_apply, Matrix.add_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply]; ring

/-- **Takeuchi-Adachi Global Stability Theorem** for arbitrary growth rates `r : Fin n → ℝ`. -/
theorem takeuchi_adachi_genericLV {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hM : (-1 + B).IsLyapunovDiagStable) (r : Fin n → ℝ) :
    (∃! yStar : Fin n → ℝ, IsNonInvadableEquilibrium r B yStar) ∧
      ∀ yStar : Fin n → ℝ, IsNonInvadableEquilibrium r B yStar →
        ∀ y₀ : Fin n → ℝ, (∀ k, 0 < y₀ k) →
          let y := ODE.lotkaVolterraSolution hM r y₀
          y 0 = y₀ ∧ (∀ t ≥ 0, ∀ k, 0 < y t k) ∧
            (∀ t ≥ 0, HasDerivAt y (genericLVField r B (y t)) t) ∧
            (∀ z : ℝ → Fin n → ℝ, z 0 = y₀ → (∀ t ≥ 0, ∀ k, 0 < z t k) →
              (∀ t ≥ 0, HasDerivWithinAt z (genericLVField r B (z t)) (Set.Ici 0) t) →
              ∀ t ≥ 0, z t = y t) ∧ Tendsto y atTop (𝓝 yStar) := by
  have hneg : -(-1 + B) = 1 - B := by ext i j; simp [sub_eq_add_neg, add_comm]
  refine ⟨by simpa only [isNonInvadableEquilibrium_def, hneg] using
      hM.existsUnique_isLCPSolution (-r), fun yStar hyStar y₀ hy₀ ↦ ?_⟩
  have hyStar_lcp : Complementarity.IsLCPSolution (-(-1 + B)) (-r) yStar := by
    rwa [hneg, ← isNonInvadableEquilibrium_def]
  exact ⟨ODE.lotkaVolterraSolution_zero hM r hy₀,
    fun t _ k ↦ ODE.lotkaVolterraSolution_pos hM r y₀ t k,
    fun t ht ↦ genericLVField_eq_lotkaVolterraField r B ▸
      ODE.hasDerivAt_lotkaVolterraSolution hM r hy₀ ht,
    fun z hz0 hz_pos hz_deriv t ht ↦ ODE.eq_lotkaVolterraSolution_on_Ici hM r hz0 hz_pos
      (fun s hs ↦ genericLVField_eq_lotkaVolterraField r B ▸ hz_deriv s hs) ht,
    ODE.tendsto_lotkaVolterraSolution hM hyStar_lcp hy₀⟩

/-- Unit-growth (`r = 1`) specialization of the Takeuchi-Adachi global stability theorem. -/
theorem takeuchi_adachi_unitGrowthLV {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hM : (-1 + B).IsLyapunovDiagStable) :
    (∃! xStar : Fin n → ℝ, IsNonInvadableEquilibrium 1 B xStar) ∧
      ∀ xStar : Fin n → ℝ, IsNonInvadableEquilibrium 1 B xStar →
        ∀ x₀ : Fin n → ℝ, (∀ k, 0 < x₀ k) →
          let x := ODE.lotkaVolterraSolution hM 1 x₀
          x 0 = x₀ ∧ (∀ t ≥ 0, ∀ k, 0 < x t k) ∧
            (∀ t ≥ 0, HasDerivAt x (unitGrowthLVField B (x t)) t) ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨huniq, hdyn⟩ := takeuchi_adachi_genericLV hM 1
  exact ⟨huniq, fun xStar hxStar x₀ hx₀ ↦
    let ⟨h0, hpos, hderiv, _, htend⟩ := hdyn xStar hxStar x₀ hx₀
    ⟨h0, hpos, fun t ht ↦ unitGrowthLVField_def B _ ▸ hderiv t ht, htend⟩⟩

/-! ### 3. Variance-Profile Gaussian Law and Existence-Uniqueness of Block Equilibria -/

/-- Algebraic decomposition `(1 - B) + (1 - B)ᵀ = 2 • 1 - symmInteractionMatrix B`. -/
theorem one_sub_add_transpose_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (1 - B) + (1 - B)ᵀ = (2 : ℝ) • 1 - symmInteractionMatrix B := by
  ext k ℓ; simp [symmInteractionMatrix_apply, two_mul]; ring

section SpectralStability
open scoped Matrix.Norms.L2Operator

/-- Quadratic-form bound `|v ⬝ᵥ (H *ᵥ v)| ≤ ‖H‖ * (v ⬝ᵥ v)` in the `L^2` matrix operator norm. -/
theorem abs_dotProduct_mulVec_le_l2_opNorm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : |v ⬝ᵥ (H *ᵥ v)| ≤ ‖H‖ * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  let y : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (H *ᵥ v)
  have hinner : inner ℝ x y = v ⬝ᵥ (H *ᵥ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  have hx_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, sq, dotProduct]
  calc |v ⬝ᵥ (H *ᵥ v)| = |inner ℝ x y| := by rw [hinner]
    _ ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    _ ≤ ‖x‖ * (‖H‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec H x) (norm_nonneg x)
    _ = ‖H‖ * (v ⬝ᵥ v) := by rw [← hx_sq]; ring

/-- If `‖symmInteractionMatrix B‖ < 2` in `L^2` operator norm, `(1 - B) + (1 - B)ᵀ` is positive
definite and `-1 + B` is Lyapunov diagonally stable. -/
theorem posDef_one_sub_add_transpose_of_l2_opNorm_lt_two {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hnorm : ‖symmInteractionMatrix B‖ < 2) :
    ((1 - B) + (1 - B)ᵀ).PosDef ∧ (-1 + B).IsLyapunovDiagStable := by
  have hpos : ((1 - B) + (1 - B)ᵀ).PosDef := by
    rw [one_sub_add_transpose_eq, Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, (isSymm_symmInteractionMatrix B).eq]
    · have hv_pos : 0 < v ⬝ᵥ v := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hv
      have hH := (abs_le.mp (abs_dotProduct_mulVec_le_l2_opNorm (symmInteractionMatrix B) v)).2
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]; nlinarith
  refine ⟨hpos, Matrix.isLyapunovDiagStable_of_neg_add_transpose_posDef ?_⟩
  rwa [show -((-1 + B) + (-1 + B)ᵀ) = (1 - B) + (1 - B)ᵀ by ext k ℓ; simp; ring]

end SpectralStability

/-- Exact entrywise variance profile of `H = symmInteractionMatrix (blockInteractionMatrix ...)`. -/
def symmBlockVarProfile {b : ℕ} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    (k ℓ : Fin (totalSpecies blockSize)) : ℝ :=
  if k = ℓ then 4 * s (communityOf blockSize k) (communityOf blockSize k) ^ 2 /
    (totalSpecies blockSize : ℝ) else qveProfileMatrix blockSize s k ℓ

theorem symmBlockVarProfile_def {b : ℕ} (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ) :
    symmBlockVarProfile blockSize s = fun k ℓ ↦ if k = ℓ then
      4 * s (communityOf blockSize k) (communityOf blockSize k) ^ 2 / (totalSpecies blockSize : ℝ)
    else qveProfileMatrix blockSize s k ℓ := by rfl

@[simp] theorem symmBlockVarProfile_self {b : ℕ} (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ) (k : Fin (totalSpecies blockSize)) :
    symmBlockVarProfile blockSize s k k = 4 * s (communityOf blockSize k)
      (communityOf blockSize k) ^ 2 / (totalSpecies blockSize : ℝ) := by simp [symmBlockVarProfile]

@[simp] theorem symmBlockVarProfile_of_ne {b : ℕ} (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ) {k ℓ : Fin (totalSpecies blockSize)} (h : k ≠ ℓ) :
    symmBlockVarProfile blockSize s k ℓ = qveProfileMatrix blockSize s k ℓ := by
  simp [symmBlockVarProfile, h]

/-- Exact Gaussian variance-profile law of `H = symmInteractionMatrix (blockInteractionMatrix ...)`.
-/
theorem iIndepFun_and_hasLaw_symmInteractionMatrix {b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (blockSize : Fin b → ℕ) (s : Matrix (Fin b) (Fin b) ℝ)
    {A : Ω → Matrix (Fin (totalSpecies blockSize)) (Fin (totalSpecies blockSize)) ℝ}
    (hind : iIndepFun
      (fun p : Fin (totalSpecies blockSize) × Fin (totalSpecies blockSize) ↦ fun ω ↦ A ω p.1 p.2) P)
    (hlaw : ∀ k ℓ, HasLaw (fun ω ↦ A ω k ℓ) (gaussianReal 0 1) P) :
    let H ω := symmInteractionMatrix (blockInteractionMatrix blockSize s (A ω))
    (∀ ω, (H ω).IsSymm) ∧ iIndepFun (fun p : {uv : Fin (totalSpecies blockSize) ×
      Fin (totalSpecies blockSize) // uv.1 ≤ uv.2} ↦ fun ω ↦ H ω p.1.1 p.1.2) P ∧
      ∀ k ℓ, HasLaw (fun ω ↦ H ω k ℓ)
        (gaussianReal 0 (symmBlockVarProfile blockSize s k ℓ).toNNReal) P := by
  classical
  let n := totalSpecies blockSize; let Upper := {uv : Fin n × Fin n // uv.1 ≤ uv.2}
  let blk (p : Upper) : Finset (Fin n × Fin n) := {p.1, (p.1.2, p.1.1)}
  have hdisj : Pairwise fun p₁ p₂ ↦ Disjoint (blk p₁) (blk p₂) := by
    rintro ⟨⟨u₁, v₁⟩, hu₁⟩ ⟨⟨u₂, v₂⟩, hu₂⟩ hne; rw [Finset.disjoint_left]; intro q hq₁ hq₂
    apply hne; apply Subtype.ext
    simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
    have hle₁ : u₁.val ≤ v₁.val := hu₁; have hle₂ : u₂.val ≤ v₂.val := hu₂
    rcases hq₁ with rfl | rfl <;> rcases hq₂ with h2 | h2
    · exact h2
    · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
      cases Fin.ext (le_antisymm hle₁ hle₂); rfl
    · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
      cases Fin.ext (le_antisymm hle₁ hle₂); rfl
    · exact Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1
  let φ (p : Upper) (u : blk p → ℝ) : ℝ := (Real.sqrt (n : ℝ))⁻¹ *
    (s (communityOf blockSize p.1.1) (communityOf blockSize p.1.2) * u ⟨p.1, by simp [blk]⟩ +
      s (communityOf blockSize p.1.2) (communityOf blockSize p.1.1) *
        u ⟨(p.1.2, p.1.1), by simp [blk]⟩)
  refine ⟨fun _ ↦ isSymm_symmInteractionMatrix _,
    (iIndepFun.comp (ProbabilityTheory.iIndepFun.finsets_comp (fun q ↦ (hlaw q.1 q.2).aemeasurable)
      hind blk hdisj) φ fun _ ↦ measurable_const.mul ((measurable_const.mul
        (measurable_pi_apply _)).add (measurable_const.mul (measurable_pi_apply _)))).congr
      fun _ ↦ Eventually.of_forall fun _ ↦ by simp [φ, n], fun k ℓ ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr k.pos
  rcases eq_or_ne k ℓ with rfl | hne
  · rw [symmBlockVarProfile_self]
    let c : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (2 * s (communityOf blockSize k) (communityOf blockSize k))
    have hc_sq :
        c ^ 2 = 4 * s (communityOf blockSize k) (communityOf blockSize k) ^ 2 / (n : ℝ) := by
      dsimp [c]; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring
    exact (hc_sq ▸ hasLaw_const_mul_stdNormal (hlaw k k) c).congr
      (Eventually.of_forall fun _ ↦ by simp [c, n]; ring)
  · rw [symmBlockVarProfile_of_ne blockSize s hne, qveProfileMatrix_apply]
    let c₁ := (Real.sqrt (n : ℝ))⁻¹ * s (communityOf blockSize k) (communityOf blockSize ℓ)
    let c₂ := (Real.sqrt (n : ℝ))⁻¹ * s (communityOf blockSize ℓ) (communityOf blockSize k)
    have hl₁ := hasLaw_const_mul_stdNormal (hlaw k ℓ) c₁
    have hl₂ := hasLaw_const_mul_stdNormal (hlaw ℓ k) c₂
    exact ({ aemeasurable := hl₁.aemeasurable.add hl₂.aemeasurable
             map_eq := by
               have hind' : IndepFun (fun ω ↦ c₁ * A ω k ℓ) (fun ω ↦ c₂ * A ω ℓ k) P :=
                 (iIndepFun.indepFun hind (fun h ↦ hne (Prod.mk.inj h).1)).comp
                   (measurable_const_mul c₁) (measurable_const_mul c₂)
               have hsum := gaussianReal_add_gaussianReal_of_indepFun hind' hl₁ hl₂
               refine hsum.trans ?_
               rw [add_zero, ← Real.toNNReal_add (sq_nonneg c₁) (sq_nonneg c₂)]
               congr 2; dsimp [c₁, c₂]
               rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring } :
      HasLaw ((fun ω ↦ c₁ * A ω k ℓ) + fun ω ↦ c₂ * A ω ℓ k) _ P).congr
      (Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, symmInteractionMatrix_blockInteractionMatrix_apply, c₁, c₂, n]
        ring)

section RepairedTheorem2
open scoped Matrix.Norms.L2Operator

private lemma symmBlockSubmatrix_props {b N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (bs : Fin b → ℕ) (hm : totalSpecies bs = N)
    (s : Matrix (Fin b) (Fin b) ℝ) {ρ : ℝ}
    (hrow : ∀ i : Fin b, ∑ j : Fin b, (s i j ^ 2 + s j i ^ 2) * communityProportions bs j ≤ ρ)
    {A : Ω → Matrix (Fin (totalSpecies bs)) (Fin (totalSpecies bs)) ℝ}
    (hind : iIndepFun (fun p : Fin (totalSpecies bs) × Fin (totalSpecies bs) ↦
      fun ω ↦ A ω p.1 p.2) P)
    (hlaw : ∀ k ℓ, HasLaw (fun ω ↦ A ω k ℓ) (gaussianReal 0 1) P) :
    let e := (finCongr hm).symm; let Csum := ∑ i : Fin b, ∑ j : Fin b, s i j ^ 2
    let Hsub ω := (symmInteractionMatrix (blockInteractionMatrix bs s (A ω))).submatrix e e
    (∀ u v, symmBlockVarProfile bs s (e u) (e v) = symmBlockVarProfile bs s (e v) (e u)) ∧
      (∀ u v, 0 ≤ symmBlockVarProfile bs s (e u) (e v)) ∧
      (∀ u v, symmBlockVarProfile bs s (e u) (e v) ≤ (4 * Csum) / (N : ℝ)) ∧
      (∀ u, ∑ v, symmBlockVarProfile bs s (e u) (e v) ≤ ρ + (2 * Csum) / (N : ℝ)) ∧
      (∀ ω, (Hsub ω).IsSymm) ∧
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ fun ω ↦ Hsub ω p.1.1 p.1.2) P ∧
      (∀ u v, HasLaw (fun ω ↦ Hsub ω u v)
        (gaussianReal 0 (symmBlockVarProfile bs s (e u) (e v)).toNNReal) P) := by
  subst hm
  have hC : 0 ≤ ∑ i : Fin b, ∑ j : Fin b, s i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_le i j : s i j ^ 2 ≤ ∑ i : Fin b, ∑ j : Fin b, s i j ^ 2 :=
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hl := iIndepFun_and_hasLaw_symmInteractionMatrix bs s hind hlaw
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_,
    fun ω ↦ (hl.1 ω).submatrix _, hl.2.1, hl.2.2⟩ <;>
    simp only [finCongr_refl, Equiv.refl_symm, Equiv.refl_apply]
  · by_cases h : u = v
    · subst h; rfl
    · rw [symmBlockVarProfile_of_ne bs s h, symmBlockVarProfile_of_ne bs s (Ne.symm h)]
      simp [qveProfileMatrix_apply, add_comm]
  · by_cases h : u = v
    · subst h; rw [symmBlockVarProfile_self]; positivity
    · rw [symmBlockVarProfile_of_ne bs s h, qveProfileMatrix_apply]; positivity
  · by_cases h : u = v
    · subst h; rw [symmBlockVarProfile_self]; exact div_le_div_of_nonneg_right
        (by linarith [hs_le (communityOf bs u) (communityOf bs u)]) (Nat.cast_nonneg _)
    · rw [symmBlockVarProfile_of_ne bs s h, qveProfileMatrix_apply]
      exact div_le_div_of_nonneg_right
        (by linarith [hC, hs_le (communityOf bs u) (communityOf bs v),
          hs_le (communityOf bs v) (communityOf bs u)]) (Nat.cast_nonneg _)
  · have hdiff v : symmBlockVarProfile bs s u v = |qveProfileMatrix bs s u v| +
        if v = u then 2 * s (communityOf bs u) (communityOf bs u) ^ 2 / (totalSpecies bs : ℝ)
        else 0 := by
      rw [abs_of_nonneg (by rw [qveProfileMatrix_apply]; positivity)]
      by_cases hvu : v = u
      · subst hvu; simp [symmBlockVarProfile_self, qveProfileMatrix_apply]; ring
      · simp [hvu, symmBlockVarProfile_of_ne _ _ (Ne.symm hvu)]
    simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [rowSum_qveProfileMatrix bs s (mem_communityFinset_iff.mpr rfl)]
    exact add_le_add (hrow _) (div_le_div_of_nonneg_right
      (by linarith [hs_le (communityOf bs u) (communityOf bs u)]) (Nat.cast_nonneg _))

/-- **Repaired Theorem 2 (`b`-blocks)**: under `linftyMatNorm (rightDiagBetaSymmSq β s) < 1`,
almost surely eventually `(1 - B_m) + (1 - B_m)ᵀ` is positive definite and `unitGrowthLVField`
admits a unique globally attracting non-invadable equilibrium. -/
theorem ae_eventually_unique_equilibrium_b_blocks {b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (blockSize : ℕ → Fin b → ℕ)
    (hinj : Function.Injective (fun m ↦ totalSpecies (blockSize m)))
    {β : Fin b → ℝ} (hβ : Tendsto (fun m ↦ communityProportions (blockSize m)) atTop (𝓝 β))
    {s : Matrix (Fin b) (Fin b) ℝ} (hnorm : linftyMatNorm (rightDiagBetaSymmSq β s) < 1)
    (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ)
    (hind : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) P)
    (hlaw : ∀ m k ℓ, HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      let B := blockInteractionMatrix (blockSize m) s (A m ω)
      ((1 - B) + (1 - B)ᵀ).PosDef ∧ ∃ hM : (-1 + B).IsLyapunovDiagStable,
        (∃! xStar, IsNonInvadableEquilibrium 1 B xStar) ∧
        ∀ xStar, IsNonInvadableEquilibrium 1 B xStar → ∀ x₀, (∀ k, 0 < x₀ k) →
          Tendsto (ODE.lotkaVolterraSolution hM 1 x₀) atTop (𝓝 xStar) := by
  classical
  let r₀ := linftyMatNorm (rightDiagBetaSymmSq β s); let ρ := (r₀ + 1) / 2
  have hr₀_nn : 0 ≤ r₀ := linftyMatNorm_nonneg _
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hβ_nn j : 0 ≤ β j := ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hβ)
    (Eventually.of_forall fun m ↦ communityProportions_nonneg (blockSize m) j)
  have hrow_β_lt i : ∑ j : Fin b, (s i j ^ 2 + s j i ^ 2) * β j < ρ := by
    have hle := (linftyMatNorm_le_iff hr₀_nn).mp le_rfl i
    rw [show (∑ j : Fin b, |rightDiagBetaSymmSq β s i j|) = _ from Finset.sum_congr rfl fun j _ ↦ by
      rw [rightDiagBetaSymmSq_apply, abs_of_nonneg (mul_nonneg (by positivity) (hβ_nn j))]] at hle
    dsimp [ρ, r₀] at *; linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (eventually_all.mpr fun i ↦
    ((show Continuous (fun v : Fin b → ℝ ↦ ∑ j : Fin b, (s i j ^ 2 + s j i ^ 2) * v j) by
      fun_prop).continuousAt.tendsto.comp hβ).eventually (ge_mem_nhds (hrow_β_lt i)))
  let Csum := ∑ i : Fin b, ∑ j : Fin b, s i j ^ 2
  have hC : 0 ≤ Csum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let a (N : ℕ) (u v : Fin N) : ℝ := if h : ∃ m, M₀ ≤ m ∧ totalSpecies (blockSize m) = N then
    symmBlockVarProfile (blockSize h.choose) s
      ((finCongr h.choose_spec.2).symm u) ((finCongr h.choose_spec.2).symm v) else 0
  let Hext (N : ℕ) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ :=
    if h : ∃ m, M₀ ≤ m ∧ totalSpecies (blockSize m) = N then
      (symmInteractionMatrix (blockInteractionMatrix (blockSize h.choose) s
        (A h.choose ω))).submatrix (finCongr h.choose_spec.2).symm (finCongr h.choose_spec.2).symm
    else 0
  have sp {N : ℕ} (h : ∃ m, M₀ ≤ m ∧ totalSpecies (blockSize m) = N) :=
    symmBlockSubmatrix_props _ h.choose_spec.2 s (hM₀ _ h.choose_spec.1) (hind _) (hlaw _)
  have hsqrt : Real.sqrt ρ < 1 :=
    (Real.sqrt_lt hρ_pos.le zero_le_one).mpr (by dsimp [ρ, r₀]; linarith)
  have hae := ProbabilityTheory.ae_eventually_l2_opNorm_le_of_hasLaw_realSymmGaussian
    hρ_pos.le (mul_nonneg zero_le_four hC) (sub_pos.mpr hsqrt) a
    (fun N u v ↦ by dsimp [a]; split_ifs with h; exacts [(sp h).1 u v, rfl])
    (fun N u v ↦ by dsimp [a]; split_ifs with h; exacts [(sp h).2.1 u v, le_rfl])
    (fun N u ↦ by
      dsimp [a]; split_ifs with h
      exacts [(sp h).2.2.2.1 u, by simp only [Finset.sum_const_zero]; positivity])
    (fun N u v ↦ by dsimp [a]; split_ifs with h; exacts [(sp h).2.2.1 u v, by positivity]) Hext
    (fun N ω ↦ by dsimp [Hext]; split_ifs with h; exacts [(sp h).2.2.2.2.1 ω, Matrix.isSymm_zero])
    (fun N ↦ by dsimp [Hext]; split_ifs with h; exacts [(sp h).2.2.2.2.2.1, iIndepFun_zero_const P])
    (fun N u v _ ↦ by dsimp [Hext, a]; split_ifs with h; exacts [(sp h).2.2.2.2.2.2 u v,
      hasLaw_zero_const P])
  filter_upwards [hae] with ω hω; filter_upwards [eventually_ge_atTop M₀,
    (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite).eventually hω] with m hm_ge hm_norm
  have hex : ∃ m', M₀ ≤ m' ∧ totalSpecies (blockSize m') = totalSpecies (blockSize m) :=
    ⟨m, hm_ge, rfl⟩
  have hH_eq : Hext (totalSpecies (blockSize m)) ω = (symmInteractionMatrix
    (blockInteractionMatrix (blockSize hex.choose) s (A hex.choose ω))).submatrix
    (finCongr hex.choose_spec.2).symm (finCongr hex.choose_spec.2).symm := by simp [Hext, hex]
  rw [hH_eq, l2_opNorm_submatrix_finCongr, hinj hex.choose_spec.2] at hm_norm
  obtain ⟨hpos, hM⟩ := posDef_one_sub_add_transpose_of_l2_opNorm_lt_two
    (hm_norm.trans_lt (by linarith))
  obtain ⟨huniq, hdyn⟩ := takeuchi_adachi_unitGrowthLV hM
  exact ⟨hpos, hM, huniq, fun xStar hxStar x₀ hx₀ ↦ (hdyn xStar hxStar x₀ hx₀).2.2.2⟩

/-- Two-community (`b = 2`) specialization of `ae_eventually_unique_equilibrium_b_blocks`. -/
theorem ae_eventually_unique_equilibrium_two_blocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n₁ n₂ : ℕ → ℕ)
    (hinj : Function.Injective (fun m ↦ n₁ m + n₂ m)) {β : Fin 2 → ℝ}
    (hβ : Tendsto (fun m ↦ communityProportions (twoBlockSizes (n₁ m) (n₂ m))) atTop (𝓝 β))
    {s : Matrix (Fin 2) (Fin 2) ℝ} (hnorm : linftyMatNorm (rightDiagBetaSymmSq β s) < 1)
    (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
      (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ)
    (hind : ∀ m, iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) P)
    (hlaw : ∀ m k ℓ, HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      let B := blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) s (A m ω)
      ((1 - B) + (1 - B)ᵀ).PosDef ∧ ∃ hM : (-1 + B).IsLyapunovDiagStable,
        (∃! xStar, IsNonInvadableEquilibrium 1 B xStar) ∧
        ∀ xStar, IsNonInvadableEquilibrium 1 B xStar → ∀ x₀, (∀ k, 0 < x₀ k) →
          Tendsto (ODE.lotkaVolterraSolution hM 1 x₀) atTop (𝓝 xStar) :=
  ae_eventually_unique_equilibrium_b_blocks (fun m ↦ twoBlockSizes (n₁ m) (n₂ m))
    (by simpa [totalSpecies_twoBlockSizes] using hinj) hβ hnorm A hind hlaw

/-- Constant-proportion specialization (`communityProportions (blockSize m) = β` for all `m`). -/
theorem ae_eventually_unique_equilibrium_const_proportions {b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (blockSize : ℕ → Fin b → ℕ)
    (hinj : Function.Injective (fun m ↦ totalSpecies (blockSize m)))
    {β : Fin b → ℝ} (hβ : ∀ m, communityProportions (blockSize m) = β)
    {s : Matrix (Fin b) (Fin b) ℝ} (hnorm : linftyMatNorm (rightDiagBetaSymmSq β s) < 1)
    (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (blockSize m)))
      (Fin (totalSpecies (blockSize m))) ℝ)
    (hind : ∀ m, iIndepFun (fun p : Fin (totalSpecies (blockSize m)) ×
      Fin (totalSpecies (blockSize m)) ↦ fun ω ↦ A m ω p.1 p.2) P)
    (hlaw : ∀ m k ℓ, HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      let B := blockInteractionMatrix (blockSize m) s (A m ω)
      ((1 - B) + (1 - B)ᵀ).PosDef ∧ ∃ hM : (-1 + B).IsLyapunovDiagStable,
        (∃! xStar, IsNonInvadableEquilibrium 1 B xStar) ∧
        ∀ xStar, IsNonInvadableEquilibrium 1 B xStar → ∀ x₀, (∀ k, 0 < x₀ k) →
          Tendsto (ODE.lotkaVolterraSolution hM 1 x₀) atTop (𝓝 xStar) :=
  ae_eventually_unique_equilibrium_b_blocks blockSize hinj
    (tendsto_const_nhds.congr fun m ↦ (hβ m).symm) hnorm A hind hlaw

/-- Equal-size two-community corollary (`β = ![1/2, 1/2]`): left and right scalings coincide. -/
theorem ae_eventually_unique_equilibrium_equal_two_blocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n₁ : ℕ → ℕ) (hpos : ∀ m, 0 < n₁ m)
    (hinj : Function.Injective n₁) {s : Matrix (Fin 2) (Fin 2) ℝ}
    (hnorm : linftyMatNorm (paperDiagBetaSymmSq ![1 / 2, 1 / 2] s) < 1)
    (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₁ m))))
      (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₁ m)))) ℝ)
    (hind : ∀ m, iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₁ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₁ m))) ↦ fun ω ↦ A m ω p.1 p.2) P)
    (hlaw : ∀ m k ℓ, HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      let B := blockInteractionMatrix (twoBlockSizes (n₁ m) (n₁ m)) s (A m ω)
      ((1 - B) + (1 - B)ᵀ).PosDef ∧ ∃ hM : (-1 + B).IsLyapunovDiagStable,
        (∃! xStar, IsNonInvadableEquilibrium 1 B xStar) ∧
        ∀ xStar, IsNonInvadableEquilibrium 1 B xStar → ∀ x₀, (∀ k, 0 < x₀ k) →
          Tendsto (ODE.lotkaVolterraSolution hM 1 x₀) atTop (𝓝 xStar) := by
  rw [linftyMatNorm_paperDiagBetaSymmSq_eq_right_of_const_beta
    (fun i j : Fin 2 ↦ by fin_cases i <;> fin_cases j <;> rfl)] at hnorm
  have hprop m : communityProportions (twoBlockSizes (n₁ m) (n₁ m)) = ![1 / 2, 1 / 2] := by
    ext i; have hn : (n₁ m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos m).ne'
    fin_cases i <;> simp [communityProportions_apply] <;> field_simp [hn] <;> ring
  exact ae_eventually_unique_equilibrium_const_proportions (fun m ↦ twoBlockSizes (n₁ m) (n₁ m))
    (fun m₁ m₂ h ↦ hinj (by simp only [totalSpecies_twoBlockSizes] at h; omega))
    hprop hnorm A hind hlaw

/-- Concrete intended-domain non-vacuity witness on `Measure.infinitePi` of `N(0, 1)` variables. -/
theorem exists_intended_domain_equilibrium_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n₁ n₂ : ℕ → ℕ) (s : Matrix (Fin 2) (Fin 2) ℝ)
      (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
        (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ),
      StrictMono (fun m ↦ n₁ m + n₂ m) ∧
      (∀ m, communityProportions (twoBlockSizes (n₁ m) (n₂ m)) = ![1 / 3, 2 / 3]) ∧
      (∀ i j, 0 < s i j) ∧ s 0 1 ≠ s 1 0 ∧
      linftyMatNorm (rightDiagBetaSymmSq ![1 / 3, 2 / 3] s) < 1 ∧
      (∀ m, iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
        Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) P) ∧
      (∀ m k ℓ, HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P) ∧
      (∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
        let B := blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) s (A m ω)
        ((1 - B) + (1 - B)ᵀ).PosDef ∧ ∃ hM : (-1 + B).IsLyapunovDiagStable,
          (∃! xStar, IsNonInvadableEquilibrium 1 B xStar) ∧
          ∀ xStar, IsNonInvadableEquilibrium 1 B xStar → ∀ x₀, (∀ k, 0 < x₀ k) →
            Tendsto (ODE.lotkaVolterraSolution hM 1 x₀) atTop (𝓝 xStar)) := by
  let Ω := (ℕ × ℕ × ℕ) → ℝ; let P : Measure Ω := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let n₁ m := m + 1; let n₂ m := 2 * (m + 1)
  let s : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 3], ![1 / 4, 1 / 2]]
  let A (m : ℕ) (ω : Ω) : Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
      (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ :=
    Matrix.of fun k ℓ ↦ ω (m, k.val, ℓ.val)
  have hmono : StrictMono (fun m ↦ n₁ m + n₂ m) := fun _ _ hab ↦ by dsimp [n₁, n₂]; omega
  have hprop m : communityProportions (twoBlockSizes (n₁ m) (n₂ m)) = ![1 / 3, 2 / 3] := by
    ext i; have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    fin_cases i <;> simp [communityProportions_apply, n₁, n₂] <;> field_simp [hm] <;> ring
  have hnorm : linftyMatNorm (rightDiagBetaSymmSq ![1 / 3, 2 / 3] s) < 1 := by
    rw [linftyMatNorm_lt_iff zero_lt_one]; intro i
    fin_cases i <;> simp [Fin.sum_univ_two, rightDiagBetaSymmSq_apply, s] <;> norm_num
  have hind m : iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
      Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) P :=
    ProbabilityTheory.iIndepFun.precomp (g := fun p ↦ (m, p.1.val, p.2.val))
      (fun _ _ h ↦ Prod.ext (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2))
      (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id)
  have hlaw m k ℓ : HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ × ℕ × ℕ ↦ gaussianReal 0 1) (m, k.val, ℓ.val)).hasLaw
  exact ⟨Ω, inferInstance, P, inferInstance, n₁, n₂, s, A, hmono, hprop,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [s], by simp [s], hnorm, hind, hlaw,
    ae_eventually_unique_equilibrium_const_proportions _
      (by simpa [totalSpecies_twoBlockSizes] using hmono.injective) hprop hnorm A hind hlaw⟩

end RepairedTheorem2

/-! ### 4. Single-Community Reduction (May-Clenet Threshold) -/

/-- Single-community reduction: for constant `s_{i j} = σ` and `β ≥ 0` summing to `1`,
`linftyMatNorm (rightDiagBetaSymmSq β s) = 2 * σ ^ 2`. -/
theorem linftyMatNorm_rightDiagBetaSymmSq_const_two (σ : ℝ) {β : Fin 2 → ℝ}
    (hβ₀ : 0 ≤ β 0) (hβ₁ : 0 ≤ β 1) (hsum : β 0 + β 1 = 1) :
    linftyMatNorm (rightDiagBetaSymmSq β (Matrix.of fun _ _ : Fin 2 ↦ σ)) = 2 * σ ^ 2 := by
  rw [linftyMatNorm_fin_eq_sup_sum_abs]
  have hrow i : (∑ j : Fin 2, |rightDiagBetaSymmSq β (Matrix.of fun _ _ : Fin 2 ↦ σ) i j|) =
      2 * σ ^ 2 := by
    rw [Fin.sum_univ_two, rightDiagBetaSymmSq_apply, rightDiagBetaSymmSq_apply]
    simp only [Matrix.of_apply]; rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linear_combination 2 * σ ^ 2 * hsum
  simp_rw [hrow, Finset.sup'_const]

/-- Symmetric `diag(1/√2)` conjugation identity in the single-community reduction. -/
theorem symmConj_half_symmStrengthSq_const_two (σ : ℝ) :
    let D := Matrix.diagonal ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
    let s := Matrix.of fun _ _ : Fin 2 ↦ σ
    D * symmStrengthSq s * D = Matrix.of (fun _ _ : Fin 2 ↦ σ ^ 2) ∧
      linftyMatNorm (D * symmStrengthSq s * D) = 2 * σ ^ 2 := by
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt zero_le_two]
  have hmat : Matrix.diagonal ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] *
      symmStrengthSq (Matrix.of fun _ _ : Fin 2 ↦ σ) *
      Matrix.diagonal ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] = Matrix.of fun _ _ : Fin 2 ↦ σ ^ 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, symmStrengthSq_apply] <;> nlinarith [hsq]
  refine ⟨hmat, ?_⟩; rw [hmat, linftyMatNorm_fin_eq_sup_sum_abs]
  have hrow i : (∑ j : Fin 2, |(Matrix.of fun _ _ : Fin 2 ↦ σ ^ 2) i j|) = 2 * σ ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.of_apply, abs_of_nonneg (sq_nonneg σ)]; ring
  simp_rw [hrow, Finset.sup'_const]

/-- Equivalence `2 σ² < 1 ↔ |σ| < 1 / √2` (and `↔ σ < 1 / √2` for `σ ≥ 0`). -/
theorem singleCommunity_stability_threshold_iff (σ : ℝ) :
    (2 * σ ^ 2 < 1 ↔ |σ| < 1 / Real.sqrt 2) ∧
      (0 ≤ σ → (2 * σ ^ 2 < 1 ↔ σ < 1 / Real.sqrt 2)) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1 : 2 * σ ^ 2 < 1 ↔ |σ| < 1 / Real.sqrt 2 :=
    ⟨fun h ↦ (sq_lt_sq.mp (by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; linarith)).trans_eq
        (abs_of_pos (div_pos zero_lt_one hsqrt_pos)),
     fun h ↦ by
      have hsq : |σ| ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
        refine sq_lt_sq.mpr ?_
        rw [abs_abs, abs_of_pos (div_pos zero_lt_one hsqrt_pos)]
        exact h
      rw [sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq; linarith⟩
  exact ⟨h1, fun hσ ↦ h1.trans (by rw [abs_of_nonneg hσ])⟩

/-! ### 5. Gaussian Random-Matrix Counterexample at Unequal Community Proportions -/

section Counterexample
open scoped Matrix.Norms.L2Operator

private lemma iIndepFun_prod_select {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (sel : ι → Bool) {X : ι → Ω₁ → ℝ} {Y : ι → Ω₂ → ℝ}
    (hX : iIndepFun (fun p : {i : ι // sel i = false} ↦ X p.1) P₁)
    (hY : iIndepFun (fun p : {i : ι // sel i = true} ↦ Y p.1) P₂) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ if sel i then Y i ω.2 else X i ω.1) (P₁.prod P₂) := by
  classical
  let Z i (ω : Ω₁ × Ω₂) := if sel i then Y i ω.2 else X i ω.1
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let S₀ := S.subtype fun i ↦ sel i = false; let S₁ := S.subtype fun i ↦ sel i = true
  have hinter : (⋂ i ∈ S, Z i ⁻¹' sets i) =
      (⋂ p ∈ S₀, X p.1 ⁻¹' sets p.1) ×ˢ (⋂ p ∈ S₁, Y p.1 ⁻¹' sets p.1) := by
    ext ⟨ω₁, ω₂⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₀, S₁,
      Finset.mem_subtype, Z]
    exact ⟨fun h ↦ ⟨fun p hp ↦ by simpa [p.2] using h p.1 hp,
      fun p hp ↦ by simpa [p.2] using h p.1 hp⟩,
      fun ⟨h₀, h₁⟩ i hi ↦ by cases hs : sel i; exacts [h₀ ⟨i, hs⟩ hi, h₁ ⟨i, hs⟩ hi]⟩
  have hL (p : {i // sel i = false}) :
      (P₁.prod P₂) (Z p.1 ⁻¹' sets p.1) = P₁ (X p.1 ⁻¹' sets p.1) := by
    rw [show Z p.1 ⁻¹' sets p.1 = (X p.1 ⁻¹' sets p.1) ×ˢ Set.univ by ext; simp [Z, p.2],
      Measure.prod_prod, measure_univ, mul_one]
  have hR (p : {i // sel i = true}) :
      (P₁.prod P₂) (Z p.1 ⁻¹' sets p.1) = P₂ (Y p.1 ⁻¹' sets p.1) := by
    rw [show Z p.1 ⁻¹' sets p.1 = Set.univ ×ˢ (Y p.1 ⁻¹' sets p.1) by ext; simp [Z, p.2],
      Measure.prod_prod, measure_univ, one_mul]
  rw [hinter, Measure.prod_prod,
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX S₀
      fun p hp ↦ hsets p.1 (Finset.mem_subtype.mp hp),
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY S₁
      fun p hp ↦ hsets p.1 (Finset.mem_subtype.mp hp),
    ← Finset.prod_congr rfl fun p _ ↦ hL p, ← Finset.prod_congr rfl fun p _ ↦ hR p]
  let f i := (P₁.prod P₂) (Z i ⁻¹' sets i)
  have hp (b : Bool) : (∏ p ∈ S.subtype (fun i ↦ sel i = b), f p.1) =
      ∏ i ∈ S.filter (fun i ↦ sel i = b), f i :=
    Finset.prod_bij (fun p _ ↦ p.1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩,
        Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1, rfl⟩) fun _ _ ↦ rfl
  rw [show S₀ = _ from rfl, show S₁ = _ from rfl, hp false, hp true,
    show S.filter (fun i ↦ sel i = false) = S.filter (fun i ↦ ¬ sel i = true) by congr; ext; simp,
    mul_comm, Finset.prod_filter_mul_prod_filter_not]

private lemma hasLaw_inv_sqrt_two_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hi : IndepFun X Y P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (Real.sqrt 2)⁻¹ * (X ω + Y ω)) (gaussianReal 0 1) P := by
  have hc := hasLaw_const_mul_stdNormal hX (Real.sqrt 2)⁻¹
  have hd := hasLaw_const_mul_stdNormal hY (Real.sqrt 2)⁻¹
  refine ({ aemeasurable := hc.aemeasurable.add hd.aemeasurable, map_eq := ?_ } :
    HasLaw ((fun ω ↦ (Real.sqrt 2)⁻¹ * X ω) + fun ω ↦ (Real.sqrt 2)⁻¹ * Y ω)
      (gaussianReal 0 1) P).congr (Eventually.of_forall fun _ ↦ by simp; ring)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun
    (hi.comp (measurable_const_mul (Real.sqrt 2)⁻¹) (measurable_const_mul (Real.sqrt 2)⁻¹)) hc hd
  refine hsum.trans ?_; rw [add_zero, ← Real.toNNReal_add (sq_nonneg _) (sq_nonneg _),
    inv_pow, Real.sq_sqrt zero_le_two]; norm_num

private lemma hasLaw_sum_mul_stdNormal {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hind : iIndepFun Y P) (hmeas : ∀ r, Measurable (Y r))
    (hlaw : ∀ r, HasLaw (Y r) (gaussianReal 0 1) P) (S : Finset ι) (u : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ r ∈ S, u r * Y r ω) (gaussianReal 0 (∑ r ∈ S, u r ^ 2).toNNReal) P := by
  classical
  induction S using Finset.cons_induction with
  | empty => simpa using hasLaw_zero_const P
  | cons a t hat ih =>
    have hind_at : IndepFun (fun ω ↦ u a * Y a ω) (fun ω ↦ ∑ r ∈ t, u r * Y r ω) P :=
      ((ProbabilityTheory.iIndepFun.indepFun_finset {a} t
        (Finset.disjoint_singleton_left.mpr hat) hind hmeas).comp
        (measurable_const.mul (measurable_pi_apply ⟨a, Finset.mem_singleton_self a⟩))
        (Finset.measurable_sum t.attach fun r _ ↦
          (measurable_const (a := u r.1)).mul (measurable_pi_apply r))).congr EventuallyEq.rfl
        (Eventually.of_forall fun ω ↦ by dsimp; exact Finset.sum_attach t fun r ↦ u r * Y r ω)
    have hl₁ := hasLaw_const_mul_stdNormal (hlaw a) (u a)
    refine ({ aemeasurable := hl₁.aemeasurable.add ih.aemeasurable, map_eq := ?_ } :
      HasLaw ((fun ω ↦ u a * Y a ω) + fun ω ↦ ∑ r ∈ t, u r * Y r ω) _ P).congr
      (Eventually.of_forall fun _ ↦ by dsimp; rw [Finset.sum_cons])
    rw [gaussianReal_add_gaussianReal_of_indepFun hind_at hl₁ ih, add_zero, Finset.sum_cons,
      Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma norm_smul_unit {n : ℕ} {w : Fin n → ℝ} (hw : 0 < w ⬝ᵥ w) :
    ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 1 := by
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']

private lemma exists_unit_vec_rayleigh_ge {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hmap : H.map Complex.ofReal = (c : ℂ) • G) {k : Fin n} (heig : 9 / 5 < hG.eigenvalues k)
    (hc_val : 178 / 100 ≤ c * (9 / 5)) :
    ∃ u : Fin n → ℝ, u ⬝ᵥ u = 1 ∧ 178 / 100 ≤ u ⬝ᵥ (H *ᵥ u) := by
  let z : Fin n → ℂ := (hG.eigenvectorBasis k).ofLp; let lam := c * hG.eigenvalues k
  have hz_ne : z ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := hG.eigenvectorBasis.orthonormal.1 k
    rwa [show hG.eigenvectorBasis k = 0 from WithLp.ofLp_injective _ h0, norm_zero] at h1
  have hmul r : (H.map Complex.ofReal *ᵥ z) r = (lam : ℂ) * z r := by
    rw [hmap, Matrix.smul_mulVec, hG.mulVec_eigenvectorBasis k]; simp [z, lam, mul_assoc]
  let x t := (z t).re; let y t := (z t).im; let w₀ := if x = 0 then y else x
  have hx : H *ᵥ x = lam • x := funext fun r ↦ by
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum, x] using congrArg Complex.re (hmul r)
  have hy : H *ᵥ y = lam • y := funext fun r ↦ by
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum, y] using congrArg Complex.im (hmul r)
  have hw₀_ne : w₀ ≠ 0 := by
    dsimp [w₀]; split_ifs with hx0
    exacts [fun hy0 ↦ hz_ne (funext fun t ↦ Complex.ext (congrFun hx0 t) (congrFun hy0 t)), hx0]
  have hw₀_mul : H *ᵥ w₀ = lam • w₀ := by dsimp [w₀]; split_ifs <;> assumption
  have hu_unit := norm_smul_unit (w := w₀)
    (by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hw₀_ne)
  refine ⟨(Real.sqrt (w₀ ⬝ᵥ w₀))⁻¹ • w₀, hu_unit, ?_⟩
  rw [Matrix.mulVec_smul, hw₀_mul, smul_comm, dotProduct_smul, smul_eq_mul, hu_unit, mul_one]
  exact hc_val.trans (mul_le_mul_of_nonneg_left heig.le hc)

private lemma ae_unit_rayleigh_topLeft {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {ξ : ℕ × ℕ × ℕ → Ω₁ → ℝ} (hind : iIndepFun ξ P₁)
    (hmeas : ∀ q, Measurable (ξ q)) (hlaw : ∀ q, HasLaw (ξ q) (gaussianReal 0 1) P₁) :
    ∀ᵐ ω₁ ∂P₁, ∀ᶠ m : ℕ in atTop,
      let H₁₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r t ↦
        (10 * Real.sqrt (m + 1 : ℝ))⁻¹ * (7 * ξ (0, r.val, t.val) ω₁ + 7 * ξ (0, t.val, r.val) ω₁)
      ∃ u : Fin (m + 1) → ℝ, u ⬝ᵥ u = 1 ∧ 178 / 100 ≤ u ⬝ᵥ (H₁₁ *ᵥ u) := by
  classical
  let blk (p : ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) := if p.1 = p.2 then {(0, p.1, p.1)}
    else if p.1 < p.2 then {(0, p.1, p.2), (0, p.2, p.1)} else {(2, p.1, p.2)}
  have hmem (p : ℕ × ℕ) q : q ∈ blk p ↔ (p.1 = p.2 ∧ q = (0, p.1, p.1)) ∨
      (p.1 < p.2 ∧ (q = (0, p.1, p.2) ∨ q = (0, p.2, p.1))) ∨ (p.2 < p.1 ∧ q = (2, p.1, p.2)) := by
    rcases p with ⟨a, b⟩
    by_cases h1 : a = b <;> by_cases h2 : a < b <;> simp [blk, h1, h2] <;> omega
  have hdisj : Pairwise fun p₁ p₂ ↦ Disjoint (blk p₁) (blk p₂) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne; rw [Finset.disjoint_left]; intro q hq₁ hq₂; apply hne
    rw [hmem] at hq₁ hq₂; rcases hq₁ with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hq₂ with ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> simp only [Prod.mk.injEq] at h <;>
      exact Prod.ext (by omega) (by omega)
  let φ (p : ℕ × ℕ) (u : blk p → ℝ) : ℝ :=
    if h1 : p.1 = p.2 then u ⟨(0, p.1, p.1), by simp [blk, h1]⟩
    else if h2 : p.1 < p.2 then (Real.sqrt 2)⁻¹ *
      (u ⟨(0, p.1, p.2), by simp [blk, h1, h2]⟩ + u ⟨(0, p.2, p.1), by simp [blk, h1, h2]⟩)
    else u ⟨(2, p.1, p.2), by simp [blk, h1, h2]⟩
  let g (p : ℕ × ℕ) (ω₁ : Ω₁) := φ p fun q ↦ ξ q.1 ω₁
  have hind_g : iIndepFun g P₁ := iIndepFun.comp
    (ProbabilityTheory.iIndepFun.finsets_comp (fun q ↦ (hmeas q).aemeasurable) hind blk hdisj) φ
    fun p ↦ by
      dsimp [φ]; split_ifs
      exacts [measurable_pi_apply _,
        measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _)),
        measurable_pi_apply _]
  have hlaw_g p : HasLaw (g p) (gaussianReal 0 1) P₁ := by
    rcases p with ⟨a, b⟩; dsimp [g, φ]; split_ifs with h1 h2
    exacts [hlaw (0, a, a), hasLaw_inv_sqrt_two_add
      (iIndepFun.indepFun hind (by intro h; simp at h; omega)) (hlaw _) (hlaw _), hlaw (2, a, b)]
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max 0 (min 1 (x - 9 / 5))) (by fun_prop) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
  have hpos_int : 0 < ∫ x, f x ∂TauCeti.Probability.semicircleReal 0 1 := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ show (0 : ℝ) ≤ f x from le_max_left _ _) (f.integrable _)]
    by_contra h0; have hmem2 : (2 : ℝ) ∈ (TauCeti.Probability.semicircleReal 0 1).support := by
      rw [TauCeti.Probability.support_semicircleReal]; simp
    exact (Measure.mem_support_iff.mp hmem2) (eventually_smallSets.mpr ⟨Function.support f,
      mem_of_superset (Ioi_mem_nhds (by norm_num : (9 / 5 : ℝ) < 2)) fun x hx ↦
        ne_of_gt (lt_max_of_lt_right (lt_min zero_lt_one (by linarith [hx.out]))),
      fun u hu hlt ↦ h0 (hlt.trans_le (measure_mono hu))⟩)
  have hc_val : (178 / 100 : ℝ) ≤ (7 * Real.sqrt 2 / 10) * (9 / 5) := by
    have hsq : (178 / 100 : ℝ) ^ 2 ≤ ((7 * Real.sqrt 2 / 10) * (9 / 5)) ^ 2 := by
      rw [show (7 * Real.sqrt 2 / 10) * (9 / 5) = (63 / 50) * Real.sqrt 2 by ring, mul_pow,
        Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [sq_nonneg ((7 * Real.sqrt 2 / 10) * (9 / 5)), Real.sqrt_nonneg 2]
  filter_upwards [TauCeti.Probability.ae_tendsto_spectralMeasure_gaussianEnsemble_one hind_g hlaw_g]
    with ω₁ hω₁
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω₁) f
  simp only [ProbabilityMeasure.coe_mk] at hint
  filter_upwards [hint.eventually (Ioi_mem_nhds hpos_int)] with m hm
  let hG :=
    TauCeti.Probability.isHermitian_gaussianEnsemble 1 (m + 1) fun p ↦ g (p.1.val, p.2.val) ω₁
  rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul] at hm
  obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.univ, 0 < f (hG.eigenvalues k) := by
    by_contra hall; push Not at hall
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg (m + 1)))
      (Finset.sum_nonpos hall)]
  have heig : 9 / 5 < hG.eigenvalues k := by
    change 0 < max 0 (min 1 (hG.eigenvalues k - 9 / 5)) at hk
    have hmin : 0 < min 1 (hG.eigenvalues k - 9 / 5) := by
      rcases max_choice 0 (min 1 (hG.eigenvalues k - 9 / 5)) with heq | heq <;> linarith
    linarith [lt_min_iff.mp hmin]
  refine exists_unit_vec_rayleigh_ge hG (by positivity) ?_ heig hc_val
  ext r t; have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hre : (10 * Real.sqrt (m + 1 : ℝ))⁻¹ *
      (7 * ξ (0, r.val, t.val) ω₁ + 7 * ξ (0, t.val, r.val) ω₁) =
      (7 * Real.sqrt 2 / 10) * ((Real.sqrt (m + 1 : ℝ))⁻¹ *
        if r.val = t.val then Real.sqrt 2 * g (t.val, t.val) ω₁
        else if r.val < t.val then g (r.val, t.val) ω₁ else g (t.val, r.val) ω₁) := by
    rw [mul_inv_rev]; split_ifs with hrt hlt
    · simp only [g, φ, hrt, ↓reduceDIte]
      linear_combination -(7 / 10) * (Real.sqrt (m + 1 : ℝ))⁻¹ * ξ (0, t.val, t.val) ω₁ * hsq2
    · simp only [g, φ, hrt, hlt, ↓reduceDIte]
      linear_combination -(7 / 10) * (Real.sqrt (m + 1 : ℝ))⁻¹ *
        (ξ (0, r.val, t.val) ω₁ + ξ (0, t.val, r.val) ω₁) * mul_inv_cancel₀ h2
    · have hgt : t.val < r.val := by omega
      simp only [g, φ, Nat.ne_of_lt hgt, hgt, ↓reduceDIte]
      linear_combination -(7 / 10) * (Real.sqrt (m + 1 : ℝ))⁻¹ *
        (ξ (0, t.val, r.val) ω₁ + ξ (0, r.val, t.val) ω₁) * mul_inv_cancel₀ h2
  simp only [Matrix.map_apply, Matrix.of_apply, hre, Matrix.smul_apply,
    TauCeti.Probability.gaussianEnsemble_apply, ↓reduceIte, Fin.ext_iff, Fin.lt_def, smul_eq_mul]
  split_ifs with hrt <;> simp [hrt]

private lemma ae_offDiag_norm_sq_gt {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {η : ℕ × ℕ × ℕ → Ω₂ → ℝ} (hind : iIndepFun η P₂)
    (hmeas : ∀ q, Measurable (η q)) (hlaw : ∀ q, HasLaw (η q) (gaussianReal 0 1) P₂)
    (u : (m : ℕ) → Fin (m + 1) → ℝ) (hu : ∀ m, u m ⬝ᵥ u m = 1) :
    ∀ᵐ ω₂ ∂P₂, ∀ᶠ m : ℕ in atTop,
      let w : Fin (99 * (m + 1)) → ℝ := fun q ↦ (10 * Real.sqrt (m + 1 : ℝ))⁻¹ *
        ∑ r : Fin (m + 1), u m r * ((Real.sqrt 2)⁻¹ *
          (η (m, r.val, (m + 1) + q.val) ω₂ + η (m, (m + 1) + q.val, r.val) ω₂))
      96 / 100 < w ⬝ᵥ w := by
  classical
  have hg₀_int : Integrable (fun x : ℝ ↦ min (x ^ 2) 36) (gaussianReal 0 1) :=
    (integrable_const (36 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg x) (by norm_num))]
      exact min_le_right _ _)
  have hg₀_ge : (47 / 48 : ℝ) ≤ ∫ x, min (x ^ 2) 36 ∂gaussianReal 0 1 := by
    have hm4 := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      ((hm4.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_norm_pow two_ne_zero).congr
        (Eventually.of_forall fun x ↦ by simp [sq_abs])
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) :=
      (hm4.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun x ↦ by
        simp only [id_eq, Real.norm_eq_abs]
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = x ^ 4 := by rw [sq_abs]; ring)
    have hlow : ∫ x, (x ^ 2 - x ^ 4 / 144) ∂gaussianReal 0 1 = 47 / 48 := by
      rw [integral_sub h2 (h4.div_const 144), integral_div,
        TauCeti.Probability.integral_sq_gaussianReal 0 1,
        show (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ (x - 0) ^ 4 by ext; ring,
        TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1]; norm_num
    exact hlow ▸ integral_mono (h2.sub (h4.div_const 144)) hg₀_int fun x ↦
      le_min (by nlinarith [sq_nonneg (x ^ 2)]) (by nlinarith [sq_nonneg (x ^ 2 - 72)])
  let Y m (p : Fin (99 * (m + 1)) × Fin (m + 1)) ω₂ := (Real.sqrt 2)⁻¹ *
    (η (m, p.2.val, (m + 1) + p.1.val) ω₂ + η (m, (m + 1) + p.1.val, p.2.val) ω₂)
  let Z m (q : Fin (99 * (m + 1))) ω₂ := ∑ r : Fin (m + 1), u m r * Y m (q, r) ω₂
  have hZ m : iIndepFun (Z m) P₂ ∧ (∀ q, Measurable (Z m q)) ∧
      ∀ q, HasLaw (Z m q) (gaussianReal 0 1) P₂ := by
    let blk (p : Fin (99 * (m + 1)) × Fin (m + 1)) : Finset (ℕ × ℕ × ℕ) :=
      {(m, p.2.val, (m + 1) + p.1.val), (m, (m + 1) + p.1.val, p.2.val)}
    have hdisj : Pairwise fun p₁ p₂ ↦ Disjoint (blk p₁) (blk p₂) := by
      rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ hne; rw [Finset.disjoint_left]; intro x hx₁ hx₂; apply hne
      have hr₁ := r₁.isLt; have hr₂ := r₂.isLt
      simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
      · have h := Prod.mk.inj (hx₁.symm.trans hx₂)
        exact Prod.ext (Fin.ext (by linarith [Prod.mk.inj h.2 |>.2]))
          (Fin.ext (Prod.mk.inj h.2 |>.1))
      · have h := Prod.mk.inj (hx₁.symm.trans hx₂)
        exact False.elim (by have := Prod.mk.inj h.2 |>.1; omega)
      · have h := Prod.mk.inj (hx₁.symm.trans hx₂)
        exact False.elim (by have := Prod.mk.inj h.2 |>.1; omega)
      · have h := Prod.mk.inj (hx₁.symm.trans hx₂)
        exact Prod.ext (Fin.ext (by linarith [Prod.mk.inj h.2 |>.1]))
          (Fin.ext (Prod.mk.inj h.2 |>.2))
    have hYm : ∀ p, Measurable (Y m p) := fun _ ↦ measurable_const.mul ((hmeas _).add (hmeas _))
    have hindY : iIndepFun (Y m) P₂ := by
      let blk₀ p : blk p := ⟨(m, p.2.val, (m + 1) + p.1.val), by simp [blk]⟩
      let blk₁ p : blk p := ⟨(m, (m + 1) + p.1.val, p.2.val), by simp [blk]⟩
      exact (iIndepFun.comp (ProbabilityTheory.iIndepFun.finsets_comp
        (fun x ↦ (hmeas x).aemeasurable) hind blk hdisj)
        (fun p (v : blk p → ℝ) ↦ (Real.sqrt 2)⁻¹ * (v (blk₀ p) + v (blk₁ p)))
        fun p ↦ measurable_const.mul
          ((measurable_pi_apply (blk₀ p)).add (measurable_pi_apply (blk₁ p)))).congr
        fun _ ↦ Eventually.of_forall fun _ ↦ rfl
    have hlawY p : HasLaw (Y m p) (gaussianReal 0 1) P₂ := hasLaw_inv_sqrt_two_add
      (iIndepFun.indepFun hind (by have := p.2.isLt; intro h; simp at h; omega)) (hlaw _) (hlaw _)
    let blkZ (q : Fin (99 * (m + 1))) : Finset (Fin (99 * (m + 1)) × Fin (m + 1)) :=
      Finset.univ.image (q, ·)
    have hdisjZ : Pairwise fun q₁ q₂ ↦ Disjoint (blkZ q₁) (blkZ q₂) := fun q₁ q₂ hne ↦ by
      dsimp; rw [Finset.disjoint_left]; intro p hp₁ hp₂; simp only [blkZ, Finset.mem_image,
        Finset.mem_univ, true_and] at hp₁ hp₂
      rcases hp₁ with ⟨r₁, rfl⟩; rcases hp₂ with ⟨r₂, h⟩; exact hne (Prod.mk.inj h).1.symm
    refine ⟨(iIndepFun.comp (ProbabilityTheory.iIndepFun.finsets_comp (fun p ↦ (hYm p).aemeasurable)
      hindY blkZ hdisjZ) (fun q (v : blkZ q → ℝ) ↦ ∑ r : Fin (m + 1), u m r *
        v ⟨(q, r), Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
      fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_pi_apply _)).congr
      fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
      fun q ↦ Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (hYm (q, r)), fun q ↦ ?_⟩
    have hsum := hasLaw_sum_mul_stdNormal
      (ProbabilityTheory.iIndepFun.precomp (Prod.mk_right_injective q) hindY)
      (fun r ↦ hYm (q, r)) (fun r ↦ hlawY (q, r)) Finset.univ (u m)
    have hu_sq : (∑ r : Fin (m + 1), u m r ^ 2) = 1 := by simpa [dotProduct, sq] using hu m
    simpa [Z, hu_sq] using hsum
  let α : ℝ := 1 / 256608; have hα : 0 < α := by norm_num
  let S m : Set Ω₂ := {ω₂ |
    let w (q : Fin (99 * (m + 1))) := (10 * Real.sqrt (m + 1 : ℝ))⁻¹ * Z m q ω₂
    w ⬝ᵥ w ≤ 96 / 100}
  have hbound m : P₂ (S m) ≤ ENNReal.ofReal (2 * Real.exp (-α) * (Real.exp (-α)) ^ m) := by
    have hm_pos : 0 < (m + 1 : ℝ) := by positivity
    let f (z : Fin (99 * (m + 1)) → ℝ) := (100 * (m + 1 : ℝ))⁻¹ * ∑ q, min (z q ^ 2) 36
    let c (_ : Fin (99 * (m + 1))) := 36 / (100 * (m + 1 : ℝ))
    have hbd (q₀ : Fin (99 * (m + 1))) (z z' : Fin (99 * (m + 1)) → ℝ)
        (hl : ∀ l, l ≠ q₀ → z l = z' l) : |f z - f z'| ≤ c q₀ := by
      have hsub : f z - f z' =
          (100 * (m + 1 : ℝ))⁻¹ * (min (z q₀ ^ 2) 36 - min (z' q₀ ^ 2) 36) := by
        dsimp [f]; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single q₀]
        exacts [fun l _ hne ↦ by rw [hl l hne, sub_self], fun h ↦ (h (Finset.mem_univ q₀)).elim]
      dsimp [c]; rw [hsub, abs_mul, abs_of_pos (by positivity), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (by positivity) <;>
        linarith [le_min (sq_nonneg (z q₀)) (by norm_num : (0 : ℝ) ≤ 36),
          min_le_right (z q₀ ^ 2) 36,
          le_min (sq_nonneg (z' q₀)) (by norm_num : (0 : ℝ) ≤ 36), min_le_right (z' q₀ ^ 2) 36]
    have hmean_ge : (1551 / 1600 : ℝ) ≤ ∫ ω₂, f (fun q ↦ Z m q ω₂) ∂P₂ := by
      dsimp [f]; rw [integral_const_mul]
      rw [integral_finsetSum (f := fun q ω₂ ↦ min (Z m q ω₂ ^ 2) 36) Finset.univ
        fun q _ ↦ ((hZ m).2.2 q).integrable_comp hg₀_int]
      have hterm q : (47 / 48 : ℝ) ≤ ∫ ω₂, min (Z m q ω₂ ^ 2) 36 ∂P₂ :=
        hg₀_ge.trans_eq (((hZ m).2.2 q).integral_comp (f := fun x : ℝ ↦ min (x ^ 2) 36)
          hg₀_int.aestronglyMeasurable).symm
      calc (1551 / 1600 : ℝ) = (100 * (m + 1 : ℝ))⁻¹ *
              ∑ _ : Fin (99 * (m + 1)), (47 / 48 : ℝ) := by simp; field_simp [hm_pos.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hterm q) (by positivity)
    have hincl : S m ⊆ {ω₂ | (1 / 200 : ℝ) ≤ |f (fun q ↦ Z m q ω₂) -
        ∫ ω', f (fun q ↦ Z m q ω') ∂P₂|} := fun ω₂ hω₂ ↦ by
      have hfw : f (fun q ↦ Z m q ω₂) ≤ (96 / 100 : ℝ) :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ min_le_left _ _)
          (by positivity)).trans
          (le_trans (le_of_eq (by
            simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [show ((10 * Real.sqrt (m + 1 : ℝ))⁻¹ * Z m q ω₂) *
                ((10 * Real.sqrt (m + 1 : ℝ))⁻¹ * Z m q ω₂) =
              ((10 * Real.sqrt (m + 1 : ℝ))⁻¹) ^ 2 * Z m q ω₂ ^ 2 by ring,
              inv_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring)) hω₂)
      change (1 / 200 : ℝ) ≤ _
      exact le_abs.mpr (Or.inr (by rw [neg_sub]; linarith [hmean_ge, hfw]))
    have hf_meas : Measurable f := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).pow_const 2).min measurable_const))
    have hmcd :=
      ProbabilityTheory.iIndepFun.measureReal_abs_sub_integral_ge_le_of_bounded_differences
        (fun q ↦ ((hZ m).2.1 q).aemeasurable) (hZ m).1 hf_meas c hbd
        (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rw [show -(1 / 200 : ℝ) ^ 2 / (2 * ∑ q : Fin (99 * (m + 1)), (c q / 2) ^ 2) =
        -α * (m + 1 : ℝ) by
      dsimp [c, α]; simp; field_simp [hm_pos.ne']; ring,
      show 2 * Real.exp (-α * (m + 1 : ℝ)) = 2 * Real.exp (-α) * (Real.exp (-α)) ^ m by
        rw [← Real.exp_nat_mul, mul_assoc 2, ← Real.exp_add]; congr 2; ring] at hmcd
    calc P₂ (S m) ≤ P₂ {ω | 1 / 200 ≤ |f (fun q ↦ Z m q ω) - ∫ ω', f (fun q ↦ Z m q ω') ∂P₂|} :=
          measure_mono hincl
      _ = ENNReal.ofReal (P₂.real _) := (ofReal_measureReal (μ := P₂)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-α) * (Real.exp (-α)) ^ m) := ENNReal.ofReal_le_ofReal hmcd
  have hsum := (summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).mul_left (2 * Real.exp (-α))
  have htsum : (∑' m, P₂ (S m)) ≠ ⊤ := ne_top_of_le_ne_top
    ((ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm ▸ ENNReal.ofReal_ne_top)
    (tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem htsum] with ω₂ hω₂
  exact hω₂.mono fun m hm ↦ lt_of_not_ge (by simpa [S, Z, Y] using hm)

private def HasNegRatQuad {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ q : Fin n → ℚ, q ≠ 0 ∧ (fun i ↦ (q i : ℝ)) ⬝ᵥ (Q *ᵥ fun i ↦ (q i : ℝ)) < 0
private lemma not_posDef_of_hasNegRatQuad {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : HasNegRatQuad Q) : ¬ Q.PosDef := by
  rintro hpos; rcases h with ⟨q, hq, hlt⟩
  have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2
    (show (fun j ↦ (q j : ℝ)) ≠ 0 from
      fun h0 ↦ hq (funext fun i ↦ Rat.cast_eq_zero.mp (congrFun h0 i)))
  rw [star_trivial] at hgt; linarith
private lemma hasNegRatQuad_of_exists_real {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (v : Fin n → ℝ) (hv_lt : v ⬝ᵥ (Q *ᵥ v) < 0) : HasNegRatQuad Q := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  obtain ⟨q, hq_lt⟩ := (DenseRange.piMap fun _ : Fin n ↦ Rat.denseRange_cast).exists_mem_open
    (isOpen_lt hcont continuous_const) ⟨v, hv_lt⟩
  exact ⟨q, fun h0 ↦ by
    rw [h0, show Pi.map (fun _ : Fin n ↦ (Rat.cast : ℚ → ℝ)) 0 = 0 by ext; simp] at hq_lt
    change (0 : Fin n → ℝ) ⬝ᵥ (Q *ᵥ 0) < 0 at hq_lt; rw [zero_dotProduct] at hq_lt
    exact lt_irrefl 0 hq_lt, hq_lt⟩
private lemma measurableSet_eventually_hasNegRatQuad {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ → ℕ} {Q : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ}
    (hM : ∀ m i j, Measurable fun ω ↦ Q m ω i j) :
    MeasurableSet {ω : Ω | ∀ᶠ m : ℕ in atTop, HasNegRatQuad (Q m ω)} := by
  rw [show {ω : Ω | ∀ᶠ m : ℕ in atTop, HasNegRatQuad (Q m ω)} =
      ⋃ M : ℕ, ⋂ m : {m : ℕ // M ≤ m}, ⋃ q : {q : Fin (N m.1) → ℚ // q ≠ 0},
        {ω | (∑ i, (q.1 i : ℝ) * ∑ j, Q m.1 ω i j * (q.1 j : ℝ)) < 0} by
    ext ω; simp [eventually_atTop, HasNegRatQuad, dotProduct, Matrix.mulVec]]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_lt (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hM m.1 i j).mul measurable_const))
      measurable_const
private noncomputable def chooseUnitVec {m : ℕ} (P_u : (Fin (m + 1) → ℝ) → Prop) :
    Fin (m + 1) → ℝ := by
  classical
  exact if h : ∃ v, v ⬝ᵥ v = 1 ∧ P_u v then h.choose else fun i ↦ if i.val = 0 then 1 else 0
private lemma chooseUnitVec_unit {m : ℕ} (P_u : (Fin (m + 1) → ℝ) → Prop) :
    chooseUnitVec P_u ⬝ᵥ chooseUnitVec P_u = 1 := by
  classical dsimp [chooseUnitVec]; split_ifs with h
  · exact h.choose_spec.1
  · simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
    exacts [by simp, fun b _ hb ↦ by simp [show b.val ≠ 0 from fun h0 ↦ hb (Fin.ext h0)],
      fun hm0 ↦ (hm0 (Finset.mem_univ _)).elim]
private lemma chooseUnitVec_spec {m : ℕ} {P_u : (Fin (m + 1) → ℝ) → Prop}
    (hex : ∃ v, v ⬝ᵥ v = 1 ∧ P_u v) : P_u (chooseUnitVec P_u) := by
  classical dsimp [chooseUnitVec]; split_ifs; exact hex.choose_spec.2

/-- **Gaussian counterexample to un-repaired left scaling `paperDiagBetaSymmSq`**: at community
sizes `n₁(m) = m + 1` and `n₂(m) = 99(m + 1)` (`β = ![1/100, 99/100]`), there exists `s > 0` with
`linftyMatNorm (paperDiagBetaSymmSq β s) < 1` while `(1 - B_m) + (1 - B_m)ᵀ` is almost surely
eventually not positive definite. -/
theorem exists_counterexample_paperDiagBetaSymmSq_lt_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n₁ n₂ : ℕ → ℕ) (s : Matrix (Fin 2) (Fin 2) ℝ)
      (A : (m : ℕ) → Ω → Matrix (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))))
        (Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m)))) ℝ),
      (∀ m, n₁ m = m + 1 ∧ n₂ m = 99 * (m + 1)) ∧ StrictMono (fun m ↦ n₁ m + n₂ m) ∧
      (∀ m, communityProportions (twoBlockSizes (n₁ m) (n₂ m)) = ![1 / 100, 99 / 100]) ∧
      (∀ i j, 0 < s i j) ∧ linftyMatNorm (paperDiagBetaSymmSq ![1 / 100, 99 / 100] s) < 1 ∧
      (∀ m, iIndepFun (fun p : Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ×
        Fin (totalSpecies (twoBlockSizes (n₁ m) (n₂ m))) ↦ fun ω ↦ A m ω p.1 p.2) P) ∧
      (∀ m k ℓ, HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) P) ∧
      (∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
        let B := blockInteractionMatrix (twoBlockSizes (n₁ m) (n₂ m)) s (A m ω)
        ¬ ((1 - B) + (1 - B)ᵀ).PosDef) := by
  let Ω₁ := (ℕ × ℕ × ℕ) → ℝ; let Ω₂ := (ℕ × ℕ × ℕ) → ℝ
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let n₁ m := m + 1; let n₂ m := 99 * (m + 1); let bs m := twoBlockSizes (n₁ m) (n₂ m)
  let N m := totalSpecies (bs m)
  let s : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![7, (Real.sqrt 2)⁻¹], ![(Real.sqrt 2)⁻¹, 1 / 100]]
  let sel m (p : Fin (N m) × Fin (N m)) := decide (communityOf (bs m) p.1 ≠ communityOf (bs m) p.2)
  let idx₁ m (p : Fin (N m) × Fin (N m)) :=
    (if (communityOf (bs m) p.1).val = 0 then 0 else m + 3, p.1.val, p.2.val)
  let idx₂ m (p : Fin (N m) × Fin (N m)) := (m, p.1.val, p.2.val)
  let A m (ω : Ω₁ × Ω₂) : Matrix (Fin (N m)) (Fin (N m)) ℝ :=
    Matrix.of fun k ℓ ↦ if sel m (k, ℓ) then ω.2 (idx₂ m (k, ℓ)) else ω.1 (idx₁ m (k, ℓ))
  have hmono : StrictMono (fun m ↦ n₁ m + n₂ m) := fun _ _ hab ↦ by dsimp [n₁, n₂]; omega
  have hprop m : communityProportions (bs m) = ![1 / 100, 99 / 100] := by
    ext i; have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    fin_cases i <;> simp [bs, communityProportions_apply, n₁, n₂] <;> field_simp [hm] <;> ring
  have hnorm : linftyMatNorm (paperDiagBetaSymmSq ![1 / 100, 99 / 100] s) < 1 := by
    have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [linftyMatNorm_lt_iff zero_lt_one]; intro i
    fin_cases i <;> simp [Fin.sum_univ_two, paperDiagBetaSymmSq_apply, s, hsq2] <;> norm_num
  have hind₁ : iIndepFun (fun (q : ℕ × ℕ × ℕ) (ω₁ : Ω₁) ↦ ω₁ q) P₁ :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hind₂ : iIndepFun (fun (q : ℕ × ℕ × ℕ) (ω₂ : Ω₂) ↦ ω₂ q) P₂ :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hlaw₁ q : HasLaw (fun ω₁ : Ω₁ ↦ ω₁ q) (gaussianReal 0 1) P₁ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ × ℕ ↦ gaussianReal 0 1) q).hasLaw
  have hlaw₂ q : HasLaw (fun ω₂ : Ω₂ ↦ ω₂ q) (gaussianReal 0 1) P₂ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ × ℕ ↦ gaussianReal 0 1) q).hasLaw
  have hind m : iIndepFun (fun (p : Fin (N m) × Fin (N m)) ω ↦ A m ω p.1 p.2) (P₁.prod P₂) :=
    iIndepFun_prod_select (P₁ := P₁) (P₂ := P₂) (sel m)
      (X := fun p ω₁ ↦ ω₁ (idx₁ m p)) (Y := fun p ω₂ ↦ ω₂ (idx₂ m p))
      (ProbabilityTheory.iIndepFun.precomp (g := fun p : {p // sel m p = false} ↦ idx₁ m p.1)
        (fun _ _ h ↦ Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
          (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2))) hind₁)
      (ProbabilityTheory.iIndepFun.precomp (g := fun p : {p // sel m p = true} ↦ idx₂ m p.1)
        (fun _ _ h ↦ Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
          (Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2))) hind₂)
  have hmp₁ : MeasurePreserving Prod.fst (P₁.prod P₂) P₁ := measurePreserving_fst
  have hmp₂ : MeasurePreserving Prod.snd (P₁.prod P₂) P₂ := measurePreserving_snd
  have hlaw m k ℓ : HasLaw (fun ω ↦ A m ω k ℓ) (gaussianReal 0 1) (P₁.prod P₂) := by
    dsimp [A]; split_ifs
    exacts [((hlaw₂ (idx₂ m (k, ℓ))).comp hmp₂.hasLaw).congr (Eventually.of_forall fun _ ↦ rfl),
      ((hlaw₁ (idx₁ m (k, ℓ))).comp hmp₁.hasLaw).congr (Eventually.of_forall fun _ ↦ rfl)]
  refine ⟨Ω₁ × Ω₂, inferInstance, P₁.prod P₂, inferInstance, n₁, n₂, s, A, fun _ ↦ ⟨rfl, rfl⟩,
    hmono, hprop, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [s], hnorm, hind, hlaw, ?_⟩
  let Q m (ω : Ω₁ × Ω₂) : Matrix (Fin (N m)) (Fin (N m)) ℝ :=
    (1 - blockInteractionMatrix (bs m) s (A m ω)) + (1 - blockInteractionMatrix (bs m) s (A m ω))ᵀ
  have hQ_meas m k ℓ : Measurable fun ω : Ω₁ × Ω₂ ↦ Q m ω k ℓ := by
    have hent a b : Measurable fun ω : Ω₁ × Ω₂ ↦ A m ω a b := by
      dsimp [A]; split_ifs
      exacts [(measurable_pi_apply _).comp measurable_snd,
        (measurable_pi_apply _).comp measurable_fst]
    rw [show (fun ω : Ω₁ × Ω₂ ↦ Q m ω k ℓ) = fun ω ↦
        ((1 : Matrix _ _ ℝ) k ℓ - (Real.sqrt (N m : ℝ))⁻¹ *
          s (communityOf (bs m) k) (communityOf (bs m) ℓ) * A m ω k ℓ) +
        ((1 : Matrix _ _ ℝ) ℓ k - (Real.sqrt (N m : ℝ))⁻¹ *
          s (communityOf (bs m) ℓ) (communityOf (bs m) k) * A m ω ℓ k) by
      ext ω; simp [Q, N, blockInteractionMatrix_apply, Matrix.one_apply, eq_comm]]
    exact (measurable_const.sub (measurable_const.mul (hent k ℓ))).add
      (measurable_const.sub (measurable_const.mul (hent ℓ k)))
  suffices hae_rat : ∀ᵐ ω ∂(P₁.prod P₂), ∀ᶠ m : ℕ in atTop, HasNegRatQuad (Q m ω) by
    filter_upwards [hae_rat] with ω hω; exact hω.mono fun m hm ↦ not_posDef_of_hasNegRatQuad hm
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eventually_hasNegRatQuad hQ_meas)]
  let emb₁ m (r : Fin (m + 1)) : Fin (N m) :=
    ⟨r.val, by dsimp [N]; rw [totalSpecies_twoBlockSizes]; dsimp [n₁, n₂]; omega⟩
  let emb₂ m (q : Fin (99 * (m + 1))) : Fin (N m) :=
    ⟨(m + 1) + q.val, by dsimp [N]; rw [totalSpecies_twoBlockSizes]; dsimp [n₁, n₂]; omega⟩
  have hc₁ m r : communityOf (bs m) (emb₁ m r) = 0 := communityOf_twoBlockSizes_of_lt r.isLt
  have hc₂ m q : communityOf (bs m) (emb₂ m q) = 1 :=
    communityOf_twoBlockSizes_of_le (Nat.le_add_right (m + 1) q.val)
  have hsqrt_tot m : Real.sqrt (N m : ℝ) = 10 * Real.sqrt (m + 1 : ℝ) := by
    dsimp [N]; rw [totalSpecies_twoBlockSizes]; dsimp [n₁, n₂]; push_cast
    rw [show (m + 1 : ℝ) + 99 * (m + 1) = 10 ^ 2 * (m + 1) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  let bs₂ (m : ℕ) (_ : Fin 1) := 99 * (m + 1)
  have hbs₂ m : totalSpecies (bs₂ m) = 99 * (m + 1) := by simp [totalSpecies_def, bs₂]
  let s₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Real.sqrt 99 / 1000
  let A₂ m (ω₁ : Ω₁) : Matrix (Fin (totalSpecies (bs₂ m))) (Fin (totalSpecies (bs₂ m))) ℝ :=
    Matrix.of fun q₁ q₂ ↦ ω₁ (m + 3, (m + 1) + q₁.val, (m + 1) + q₂.val)
  have hae₂ := ae_eventually_l2_opNorm_blockInteractionMatrix_le bs₂
    (fun m₁ m₂ h ↦ by dsimp at h; rw [hbs₂, hbs₂] at h; omega) s₂ A₂
    (fun m ↦ ProbabilityTheory.iIndepFun.precomp
      (g := fun p : Fin (totalSpecies (bs₂ m)) × Fin (totalSpecies (bs₂ m)) ↦
        (m + 3, (m + 1) + p.1.val, (m + 1) + p.2.val))
      (fun p₁ p₂ h ↦ by
        have h1 := Prod.mk.inj (Prod.mk.inj h).2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) hind₁)
    (fun _ _ _ ↦ hlaw₁ _) (by norm_num : (0 : ℝ) < 1 / 200)
  filter_upwards [ae_unit_rayleigh_topLeft hind₁ (fun _ ↦ measurable_pi_apply _) hlaw₁, hae₂]
    with ω₁ hω₁_top hω₁_bot
  let R_u m (u : Fin (m + 1) → ℝ) : Prop := 178 / 100 ≤ u ⬝ᵥ ((Matrix.of fun r t : Fin (m + 1) ↦
    (10 * Real.sqrt (m + 1 : ℝ))⁻¹ * (7 * ω₁ (0, r.val, t.val) + 7 * ω₁ (0, t.val, r.val))) *ᵥ u)
  let u m := chooseUnitVec (R_u m)
  have hu_unit m : u m ⬝ᵥ u m = 1 := chooseUnitVec_unit (R_u m)
  filter_upwards [ae_offDiag_norm_sq_gt hind₂ (fun _ ↦ measurable_pi_apply _) hlaw₂ u hu_unit]
    with ω₂ hω₂
  filter_upwards [hω₁_top, hω₁_bot, hω₂] with m hm_top hm_bot hm_off
  have hu_ray : R_u m (u m) := chooseUnitVec_spec hm_top
  let H := symmInteractionMatrix (blockInteractionMatrix (bs m) s (A m (ω₁, ω₂)))
  let H₁₁ := H.submatrix (emb₁ m) (emb₁ m); let H₁₂ := H.submatrix (emb₁ m) (emb₂ m)
  let H₂₂ := H.submatrix (emb₂ m) (emb₂ m)
  have hH₁₁_eq : H₁₁ = Matrix.of fun r t ↦ (10 * Real.sqrt (m + 1 : ℝ))⁻¹ *
      (7 * ω₁ (0, r.val, t.val) + 7 * ω₁ (0, t.val, r.val)) := by
    ext r t; simp [H₁₁, H, symmInteractionMatrix_blockInteractionMatrix_apply,
      N, hsqrt_tot m, A, sel, idx₁, hc₁, s, emb₁]
  have hH₂₂_norm : ‖H₂₂‖ ≤ 1 / 20 := by
    let M₂ := (blockInteractionMatrix (bs₂ m) s₂ (A₂ m ω₁)).submatrix
      (finCongr (hbs₂ m)).symm (finCongr (hbs₂ m)).symm
    have hH₂₂_eq : H₂₂ = M₂ + M₂ᵀ := by
      ext q₁ q₂; have hm_pos : 0 < (m + 1 : ℝ) := by positivity
      have h99 : Real.sqrt 99 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [H₂₂, H, M₂, Matrix.submatrix_apply, Matrix.add_apply, Matrix.transpose_apply,
        symmInteractionMatrix_blockInteractionMatrix_apply, blockInteractionMatrix_apply,
        show totalSpecies (bs m) = N m from rfl, hsqrt_tot m, hbs₂ m, A, A₂, sel, idx₁, hc₂,
        s, s₂, Matrix.of_apply, Fin.val_one, one_ne_zero, ↓reduceIte, ne_self_iff_false,
        decide_false, Bool.false_eq_true, finCongr_symm_apply, Fin.val_cast, emb₂]
      rw [show ((99 * (m + 1) : ℕ) : ℝ) = 99 * (m + 1 : ℝ) by push_cast; ring,
        Real.sqrt_mul (by positivity)]
      field_simp [h99, (Real.sqrt_pos.mpr hm_pos).ne']; simp; ring
    have hs₂_le : 2 * Real.sqrt (∑ i : Fin 1, ∑ j : Fin 1, s₂ i j ^ 2) + 1 / 200 ≤ 1 / 40 := by
      have h1 : (∑ i : Fin 1, ∑ j : Fin 1, s₂ i j ^ 2) ≤ (1 / 100 : ℝ) ^ 2 := by
        simp [s₂, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99)]; norm_num
      linarith [(Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by norm_num))]
    have hM₂_le : ‖M₂‖ ≤ 1 / 40 := by
      rw [show ‖M₂‖ = ‖blockInteractionMatrix (bs₂ m) s₂ (A₂ m ω₁)‖ from
        l2_opNorm_submatrix_finCongr (hbs₂ m) _]
      exact hm_bot.trans hs₂_le
    have hM₂T : ‖M₂ᵀ‖ = ‖M₂‖ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    rw [hH₂₂_eq]; exact (norm_add_le M₂ M₂ᵀ).trans (by linarith)
  let w (q : Fin (99 * (m + 1))) := (10 * Real.sqrt (m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1), u m r *
    ((Real.sqrt 2)⁻¹ * (ω₂ (m, r.val, (m + 1) + q.val) + ω₂ (m, (m + 1) + q.val, r.val)))
  have hw_eq : H₁₂ᵀ *ᵥ u m = w := by
    ext q; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, H₁₂, H,
      Matrix.submatrix_apply, symmInteractionMatrix_blockInteractionMatrix_apply,
      show totalSpecies (bs m) = N m from rfl, hsqrt_tot m, A, sel, idx₂, hc₁, hc₂, s,
      Matrix.of_apply, zero_ne_one, one_ne_zero, ne_eq, not_false_eq_true, decide_true,
      ↓reduceIte, w, Finset.mul_sum, emb₁, emb₂]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  have hw_pos : 0 < w ⬝ᵥ w := by linarith
  have hw_sqrt : 979 / 1000 < Real.sqrt (w ⬝ᵥ w) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 979 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num)
      (by linarith [show (979 / 1000 : ℝ) ^ 2 < 96 / 100 by norm_num])
  let u₂ := (Real.sqrt (w ⬝ᵥ w))⁻¹ • w
  have hu₂_unit : u₂ ⬝ᵥ u₂ = 1 := norm_smul_unit hw_pos
  have hu₂_w : u₂ ⬝ᵥ w = Real.sqrt (w ⬝ᵥ w) := by
    simp only [u₂, smul_dotProduct, smul_eq_mul]
    calc (Real.sqrt (w ⬝ᵥ w))⁻¹ * (w ⬝ᵥ w)
        = (Real.sqrt (w ⬝ᵥ w))⁻¹ * (Real.sqrt (w ⬝ᵥ w) * Real.sqrt (w ⬝ᵥ w)) := by
            rw [Real.mul_self_sqrt hw_pos.le]
      _ = Real.sqrt (w ⬝ᵥ w) := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hw_pos).ne' _
  have hu₂_bot : -(1 / 20 : ℝ) ≤ u₂ ⬝ᵥ (H₂₂ *ᵥ u₂) := by
    have habs := (abs_le.mp (abs_dotProduct_mulVec_le_l2_opNorm H₂₂ u₂)).1
    rw [hu₂_unit, mul_one] at habs; linarith
  let e : Fin (m + 1) ⊕ Fin (99 * (m + 1)) ≃ Fin (N m) :=
    finSumFinEquiv.trans (finCongr (totalSpecies_twoBlockSizes (n₁ m) (n₂ m)).symm)
  have he₁ r : e (Sum.inl r) = emb₁ m r := by apply Fin.ext; simp [e, emb₁, n₁]
  have he₂ q : e (Sum.inr q) = emb₂ m q := by apply Fin.ext; simp [e, emb₂, n₁]
  let v₁ := (4 / 5 : ℝ) • u m; let v₂ := (3 / 5 : ℝ) • u₂; let v := Sum.elim v₁ v₂ ∘ e.symm
  have hv₁ r : v (emb₁ m r) = v₁ r := by rw [← he₁ r]; simp [v]
  have hv₂ q : v (emb₂ m q) = v₂ q := by rw [← he₂ q]; simp [v]
  have hv_unit : v ⬝ᵥ v = 1 := by
    have hdot : v ⬝ᵥ v = v₁ ⬝ᵥ v₁ + v₂ ⬝ᵥ v₂ := by
      simp only [dotProduct]; rw [← e.sum_comp, Fintype.sum_sum_type]
      simp_rw [he₁, he₂, hv₁, hv₂]
    rw [hdot]
    simp only [v₁, v₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu_unit m, hu₂_unit]; norm_num
  have hv_H : 2 < v ⬝ᵥ (H *ᵥ v) := by
    have hsymm : H.IsSymm := isSymm_symmInteractionMatrix _
    have hexp : v ⬝ᵥ (H *ᵥ v) = v₁ ⬝ᵥ (H₁₁ *ᵥ v₁) + 2 * (v₂ ⬝ᵥ (H₁₂ᵀ *ᵥ v₁)) +
        v₂ ⬝ᵥ (H₂₂ *ᵥ v₂) := by
      simp only [dotProduct, Matrix.mulVec]; rw [← e.sum_comp, Fintype.sum_sum_type]
      have hl (r : Fin (m + 1)) : (∑ j, H (e (Sum.inl r)) j * v j) =
          (∑ r', H (emb₁ m r) (emb₁ m r') * v₁ r') + ∑ q, H (emb₁ m r) (emb₂ m q) * v₂ q := by
        rw [← e.sum_comp, Fintype.sum_sum_type]; simp_rw [he₁, he₂, hv₁, hv₂]
      have hr (q : Fin (99 * (m + 1))) : (∑ j, H (e (Sum.inr q)) j * v j) =
          (∑ r', H (emb₂ m q) (emb₁ m r') * v₁ r') + ∑ q', H (emb₂ m q) (emb₂ m q') * v₂ q' := by
        rw [← e.sum_comp, Fintype.sum_sum_type]; simp_rw [he₁, he₂, hv₁, hv₂]
      simp_rw [hl, hr, he₁, he₂, hv₁, hv₂, mul_add, Finset.sum_add_distrib]
      have h12 : (∑ r, v₁ r * ∑ q, H (emb₁ m r) (emb₂ m q) * v₂ q) =
          ∑ q, v₂ q * ∑ r, H (emb₁ m r) (emb₂ m q) * v₁ r := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h21 : (∑ q, v₂ q * ∑ r, H (emb₂ m q) (emb₁ m r) * v₁ r) =
          ∑ q, v₂ q * ∑ r, H (emb₁ m r) (emb₂ m q) * v₁ r :=
        Finset.sum_congr rfl fun q _ ↦ congrArg (v₂ q * ·)
          (Finset.sum_congr rfl fun r _ ↦ by rw [hsymm.apply])
      simp only [H₁₁, H₁₂, H₂₂, Matrix.submatrix_apply, Matrix.transpose_apply]; linarith [h12, h21]
    have ht₁ : (16 / 25 : ℝ) * (178 / 100) ≤ v₁ ⬝ᵥ (H₁₁ *ᵥ v₁) := by
      simp only [v₁, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hH₁₁_eq]
      nlinarith [hu_ray]
    have ht₂ : (12 / 25 : ℝ) * (979 / 1000) < v₂ ⬝ᵥ (H₁₂ᵀ *ᵥ v₁) := by
      simp only [v₁, v₂, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hw_eq, hu₂_w]; nlinarith [hw_sqrt]
    have ht₃ : -(9 / 500 : ℝ) ≤ v₂ ⬝ᵥ (H₂₂ *ᵥ v₂) := by
      simp only [v₂, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      nlinarith [hu₂_bot]
    linarith
  exact hasNegRatQuad_of_exists_real v (by
    dsimp [Q]; rw [one_sub_add_transpose_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]; linarith)

end Counterexample
end
end Papers.arxiv_2311_09470
