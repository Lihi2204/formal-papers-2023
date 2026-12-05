module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Fan, Christos Thrampoulidis, Mark
   Schmidt, "Fast Convergence of Random Reshuffling under Over-Parameterization and the
   Polyak-\L ojasiewicz Condition", arXiv:2304.00459 (v1), https://arxiv.org/abs/2304.00459.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.SampleMeanVariance
public import Papers.arxiv_2304_00459.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Smoothness, Telescoping Identities, Sampling, and Uniform Product Measures

Helper lemmas for component smoothness and the Polyak–Łojasiewicz inequality, inner-epoch and
single-epoch displacement telescoping identities (including constant-permutation IG comparison),
uniform without-replacement sampling mean and variance recalls, and product uniform probability
measures and tower-property decompositions for Random Reshuffling (RR) and Stochastic Gradient
Descent (SGD).

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_00459

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

section SmoothnessAndPL

/-- If every component `(f i, g i)` is `L_i i`-smooth and `0 < n`, then the uniform
finite-sum objective `TauCeti.finiteSumObj f` has `componentLipMax hn L_i`-Lipschitz gradient
`TauCeti.finiteSumGrad g`. -/
theorem hasLipschitzGrad_finiteSumObj_componentLipMax
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {L_i : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (componentLipMax hn L_i)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) :=
  TauCeti.hasLipschitzGrad_finiteSumObj hn fun i ↦
    (hsmooth_i i).mono (le_componentLipMax hn L_i i)

/-- For any `L`-smooth objective satisfying the `μ`-Polyak–Łojasiewicz inequality with
reference value `fStar`, if `fStar < F x` at some point `x : E`, then `μ ≤ L`. -/
theorem mu_le_lip_of_isPolyakLojasiewicz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L fStar : ℝ} {F : E → ℝ} {G : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F G)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar F G)
    (hne : ∃ x : E, fStar < F x) :
    μ ≤ L := by
  rcases eq_or_lt_of_le hsmooth.nonneg with rfl | hL
  · obtain ⟨x, hx⟩ := hne
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - μ⁻¹ • G x)
    have hsub : (x - μ⁻¹ • G x) - x = -(μ⁻¹ • G x) := sub_sub_cancel_left x (μ⁻¹ • G x)
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hdesc
    have hlow : fStar ≤ F (x - μ⁻¹ • G x) := hpl.le_apply (x - μ⁻¹ • G x)
    have hpl_x : 2 * μ * (F x - fStar) ≤ ‖G x‖ ^ 2 := hpl.two_mul_sub_le_norm_sq x
    have hμ_pos : 0 < μ := hpl.pos
    have hμ_inv : 0 < μ⁻¹ := inv_pos.2 hμ_pos
    have h1 : μ⁻¹ * ‖G x‖ ^ 2 ≤ F x - fStar := by linarith
    have h2 : μ * (μ⁻¹ * ‖G x‖ ^ 2) ≤ μ * (F x - fStar) :=
      mul_le_mul_of_nonneg_left h1 hμ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at h2
    have hgap : 0 < F x - fStar := sub_pos.2 hx
    nlinarith
  · obtain ⟨x, hx⟩ := hne
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • G x)
    have hsub : (x - L⁻¹ • G x) - x = -(L⁻¹ • G x) := sub_sub_cancel_left x (L⁻¹ • G x)
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
    have hLne : L ≠ 0 := hL.ne'
    have hlow : fStar ≤ F (x - L⁻¹ • G x) := hpl.le_apply (x - L⁻¹ • G x)
    have hgrad_le : ‖G x‖ ^ 2 ≤ 2 * L * (F x - fStar) := by
      have hquad : 0 ≤ (2 * L)⁻¹ * (2 * L * (F x - fStar) - ‖G x‖ ^ 2) := by
        have hrewrite :
            (2 * L)⁻¹ * (2 * L * (F x - fStar) - ‖G x‖ ^ 2) =
              (F x + -(L⁻¹ * ‖G x‖ ^ 2) + L / 2 * (L⁻¹ ^ 2 * ‖G x‖ ^ 2)) - fStar := by
          field_simp [hLne]
          ring
        linarith
      have hpos : 0 < (2 * L)⁻¹ := inv_pos.2 (mul_pos two_pos hL)
      have hdiff : 0 ≤ 2 * L * (F x - fStar) - ‖G x‖ ^ 2 :=
        nonneg_of_mul_nonneg_right hquad hpos
      linarith
    have hpl_x : 2 * μ * (F x - fStar) ≤ ‖G x‖ ^ 2 := hpl.two_mul_sub_le_norm_sq x
    have hgap : 0 < F x - fStar := sub_pos.2 hx
    nlinarith

end SmoothnessAndPL

section InnerEpochAndEpoch

/-- Telescoping displacement over the first $k \le n$ inner steps:
$$x_k - x = -\eta \sum_{j=0}^{k-1} g_{\pi(j)}(x_j).$$ -/
theorem rrInnerStep_sub_eq_neg_smul_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (g : Fin n → E → E) (η : ℝ) (π : Equiv.Perm (Fin n)) (x : E) {k : ℕ} (hk : k ≤ n) :
    rrInnerStep g η π x k - x =
      -(η • ∑ j : Fin k,
        g (π ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩) (rrInnerStep g η π x j)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_le hk
    rw [rrInnerStep_succ_of_lt g η π x hk', sub_right_comm, ih hk'.le, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, smul_add, neg_add_rev, sub_eq_add_neg]
    abel

/-- Total displacement over a single epoch under permutation $\pi$. -/
theorem rrEpoch_sub_eq_neg_smul_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (g : Fin n → E → E) (η : ℝ) (π : Equiv.Perm (Fin n)) (x : E) :
    rrEpoch g η π x - x =
      -(η • ∑ j : Fin n, g (π j) (rrInnerStep g η π x j)) := by
  simpa [rrEpoch_def] using rrInnerStep_sub_eq_neg_smul_sum g η π x le_rfl

/-- Running Random Reshuffling with a constant permutation sequence `fun _ ↦ π` coincides with
the deterministic Incremental Gradient iterate `igIter`. -/
theorem rrRun_const_eq_igIter {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ}
    (g : Fin n → E → E) (η : ℝ) (π : Equiv.Perm (Fin n)) (x₀ : E) (T : ℕ) :
    rrRun g η x₀ T (fun _ ↦ π) = igIter g η π x₀ T := by
  induction T with
  | zero =>
    rw [rrRun_zero, igIter_zero]
  | succ T ih =>
    rw [rrRun_succ, igIter_succ]
    exact congrArg (rrEpoch g η π) ih

end InnerEpochAndEpoch

section RandomReshuffling

/-- `rrProductMeasure T n` is a probability measure for every $T, n \in \mathbb{N}$. -/
instance instIsProbabilityMeasureRrProductMeasure (T n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    IsProbabilityMeasure (rrProductMeasure T n) := by
  rw [rrProductMeasure_def]
  infer_instance

/-- Singleton `ℝ≥0∞` mass under `rrProductMeasure T n` equals $(n!)^{-T}$. -/
@[simp]
theorem rrProductMeasure_singleton (T n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (ω : Fin T → Equiv.Perm (Fin n)) :
    rrProductMeasure T n {ω} = ((n.factorial ^ T : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [rrProductMeasure_def, Measure.pi_singleton]
  simp [Equiv.Perm.uniformMeasure_singleton, ENNReal.inv_pow]

/-- Singleton real mass under `rrProductMeasure T n` equals $(n!)^{-T}$. -/
@[simp]
theorem rrProductMeasure_real_singleton (T n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (ω : Fin T → Equiv.Perm (Fin n)) :
    (rrProductMeasure T n).real {ω} = ((n.factorial ^ T : ℕ) : ℝ)⁻¹ := by
  rw [measureReal_def, rrProductMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Every function on `Fin T → Perm (Fin n)` is integrable against `rrProductMeasure T n`. -/
theorem integrable_rrProductMeasure (T n : ℕ) {F : Type*}
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    [NormedAddCommGroup F] (Φ : (Fin T → Equiv.Perm (Fin n)) → F) :
    Integrable Φ (rrProductMeasure T n) :=
  Integrable.of_finite

/-- Expectation under `rrProductMeasure T n` is the uniform average over all $(n!)^T$
permutation sequences. -/
theorem integral_rrProductMeasure_eq_avg (T n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (Φ : (Fin T → Equiv.Perm (Fin n)) → ℝ) :
    ∫ ω, Φ ω ∂rrProductMeasure T n =
      ((n.factorial ^ T : ℕ) : ℝ)⁻¹ * ∑ ω : Fin T → Equiv.Perm (Fin n), Φ ω := by
  rw [integral_fintype (integrable_rrProductMeasure T n Φ)]
  simp only [rrProductMeasure_real_singleton, smul_eq_mul, ← Finset.mul_sum]

/-- At $T = 0$, expectation under `rrProductMeasure 0 n` evaluates at the empty tuple. -/
theorem integral_rrProductMeasure_zero (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (Φ : (Fin 0 → Equiv.Perm (Fin n)) → ℝ) :
    ∫ ω, Φ ω ∂rrProductMeasure 0 n = Φ Fin.elim0 := by
  rw [integral_rrProductMeasure_eq_avg, Fintype.sum_unique]
  simp only [pow_zero, Nat.cast_one, inv_one, one_mul]
  exact congrArg Φ (Subsingleton.elim _ _)

/-- Tower-property Fubini decomposition peeling off the final epoch permutation $\pi \in S_n$. -/
theorem integral_rrProductMeasure_succ (T n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (Φ : (Fin (T + 1) → Equiv.Perm (Fin n)) → ℝ) :
    ∫ ω : Fin (T + 1) → Equiv.Perm (Fin n), Φ ω ∂rrProductMeasure (T + 1) n =
      ∫ ω' : Fin T → Equiv.Perm (Fin n),
        (∫ π : Equiv.Perm (Fin n), Φ (Fin.snoc ω' π)
          ∂Equiv.Perm.uniformMeasure (Fin n))
        ∂rrProductMeasure T n := by
  rw [integral_rrProductMeasure_eq_avg, integral_rrProductMeasure_eq_avg]
  simp only [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]
  rw [← (Fin.snocEquiv (fun _ : Fin (T + 1) ↦ Equiv.Perm (Fin n))).sum_comp Φ,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.snocEquiv_apply, Nat.pow_succ, Nat.cast_mul, mul_inv_rev, ← Finset.mul_sum]
  ring

/-- Tower-property decomposition for integrands depending on the pre-epoch iterate
`rrRun g η x₀ t (Fin.init ω)` and the final epoch permutation `ω (Fin.last t)`. -/
theorem integral_rrProductMeasure_last {E : Type*} [Sub E] [SMul ℝ E] (t n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (g : Fin n → E → E) (η : ℝ) (x₀ : E)
    (Ψ : E → Equiv.Perm (Fin n) → ℝ) :
    ∫ ω : Fin (t + 1) → Equiv.Perm (Fin n),
        Ψ (rrRun g η x₀ t (Fin.init ω)) (ω (Fin.last t))
        ∂rrProductMeasure (t + 1) n =
      ∫ ω' : Fin t → Equiv.Perm (Fin n),
        (∫ π : Equiv.Perm (Fin n), Ψ (rrRun g η x₀ t ω') π
          ∂Equiv.Perm.uniformMeasure (Fin n))
        ∂rrProductMeasure t n := by
  rw [integral_rrProductMeasure_succ]
  simp only [Fin.init_snoc, Fin.snoc_last]

end RandomReshuffling

section StochasticGradientDescent

/-- For $0 < n$, `sgdUniformIndex n` is a probability measure. -/
theorem isProbabilityMeasure_sgdUniformIndex {n : ℕ} (hn : 0 < n) [MeasurableSpace (Fin n)]
    [MeasurableSingletonClass (Fin n)] :
    IsProbabilityMeasure (sgdUniformIndex n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [sgdUniformIndex_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- `sgdUniformIndex n` is a finite measure on `Fin n` for every $n \in \mathbb{N}$. -/
instance instIsFiniteMeasureSgdUniformIndex (n : ℕ) [MeasurableSpace (Fin n)]
    [MeasurableSingletonClass (Fin n)] :
    IsFiniteMeasure (sgdUniformIndex n) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨?_⟩
    simp [sgdUniformIndex_def]
  · have : IsProbabilityMeasure (sgdUniformIndex n) :=
      isProbabilityMeasure_sgdUniformIndex (Nat.pos_of_ne_zero hn)
    infer_instance

/-- Singleton `ℝ≥0∞` mass under `sgdUniformIndex n` equals $n^{-1}$. -/
@[simp]
theorem sgdUniformIndex_singleton (n : ℕ) [MeasurableSpace (Fin n)]
    [MeasurableSingletonClass (Fin n)] (i : Fin n) :
    sgdUniformIndex n {i} = (n : ℝ≥0∞)⁻¹ := by
  rw [sgdUniformIndex_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

/-- Singleton real mass under `sgdUniformIndex n` equals $n^{-1}$. -/
@[simp]
theorem sgdUniformIndex_real_singleton (n : ℕ) [MeasurableSpace (Fin n)]
    [MeasurableSingletonClass (Fin n)] (i : Fin n) :
    (sgdUniformIndex n).real {i} = (n : ℝ)⁻¹ := by
  rw [measureReal_def, sgdUniformIndex_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Expectation under `sgdUniformIndex n` is the uniform average over `Fin n`. -/
theorem integral_sgdUniformIndex {n : ℕ} [MeasurableSpace (Fin n)]
    [MeasurableSingletonClass (Fin n)] (f : Fin n → ℝ) :
    ∫ i : Fin n, f i ∂sgdUniformIndex n = (n : ℝ)⁻¹ * ∑ i : Fin n, f i := by
  rw [sgdUniformIndex_def, TauCeti.Probability.integral_uniformOn_univ]
  simp

/-- For $0 < n$, `sgdProductMeasure K n` is a probability measure. -/
theorem isProbabilityMeasure_sgdProductMeasure {n : ℕ} (hn : 0 < n) (K : ℕ)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)] :
    IsProbabilityMeasure (sgdProductMeasure K n) := by
  have : ∀ _ : Fin K, IsProbabilityMeasure (sgdUniformIndex n) :=
    fun _ ↦ isProbabilityMeasure_sgdUniformIndex hn
  rw [sgdProductMeasure_def]
  infer_instance

/-- Singleton `ℝ≥0∞` mass under `sgdProductMeasure K n` equals $n^{-K}$. -/
@[simp]
theorem sgdProductMeasure_singleton (K n : ℕ)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ξ : Fin K → Fin n) :
    sgdProductMeasure K n {ξ} = ((n ^ K : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [sgdProductMeasure_def, Measure.pi_singleton]
  simp [ENNReal.inv_pow]

/-- Singleton real mass under `sgdProductMeasure K n` equals $n^{-K}$. -/
@[simp]
theorem sgdProductMeasure_real_singleton (K n : ℕ)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ξ : Fin K → Fin n) :
    (sgdProductMeasure K n).real {ξ} = ((n ^ K : ℕ) : ℝ)⁻¹ := by
  rw [measureReal_def, sgdProductMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- For $0 < n$, every function on `Fin K → Fin n` is integrable against `sgdProductMeasure K n`. -/
theorem integrable_sgdProductMeasure {K n : ℕ} (hn : 0 < n) {F : Type*}
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    [NormedAddCommGroup F] (Φ : (Fin K → Fin n) → F) :
    Integrable Φ (sgdProductMeasure K n) := by
  have : IsProbabilityMeasure (sgdProductMeasure K n) :=
    isProbabilityMeasure_sgdProductMeasure hn K
  exact Integrable.of_finite

/-- For $0 < n$, expectation under `sgdProductMeasure K n` is the uniform average over all $n^K$
index sequences. -/
theorem integral_sgdProductMeasure_eq_avg {K n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (Φ : (Fin K → Fin n) → ℝ) :
    ∫ ξ, Φ ξ ∂sgdProductMeasure K n =
      ((n ^ K : ℕ) : ℝ)⁻¹ * ∑ ξ : Fin K → Fin n, Φ ξ := by
  rw [integral_fintype (integrable_sgdProductMeasure hn Φ)]
  simp only [sgdProductMeasure_real_singleton, smul_eq_mul, ← Finset.mul_sum]

/-- At $K = 0$, expectation under `sgdProductMeasure 0 n` evaluates at the empty tuple. -/
theorem integral_sgdProductMeasure_zero {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (Φ : (Fin 0 → Fin n) → ℝ) :
    ∫ ξ, Φ ξ ∂sgdProductMeasure 0 n = Φ Fin.elim0 := by
  rw [integral_sgdProductMeasure_eq_avg hn, Fintype.sum_unique]
  simp only [pow_zero, Nat.cast_one, inv_one, one_mul]
  exact congrArg Φ (Subsingleton.elim _ _)

/-- Tower-property Fubini decomposition peeling off the final SGD index $i \in \mathrm{Fin}\, n$. -/
theorem integral_sgdProductMeasure_succ {K n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (Φ : (Fin (K + 1) → Fin n) → ℝ) :
    ∫ ξ : Fin (K + 1) → Fin n, Φ ξ ∂sgdProductMeasure (K + 1) n =
      ∫ ξ' : Fin K → Fin n,
        (∫ i : Fin n, Φ (Fin.snoc ξ' i) ∂sgdUniformIndex n)
        ∂sgdProductMeasure K n := by
  rw [integral_sgdProductMeasure_eq_avg hn, integral_sgdProductMeasure_eq_avg hn]
  simp only [integral_sgdUniformIndex]
  rw [← (Fin.snocEquiv (fun _ : Fin (K + 1) ↦ Fin n)).sum_comp Φ,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.snocEquiv_apply, Nat.pow_succ, Nat.cast_mul, mul_inv_rev, ← Finset.mul_sum]
  ring

end StochasticGradientDescent

section WithoutReplacementSampling

/-- Without-replacement sample mean expectation: for $1 \le k \le n$, the Bochner expectation
of the uniform $k$-prefix sample mean equals the full sample mean
$n^{-1} \sum_{i : \mathrm{Fin}\, n} X(i)$. -/
theorem prefixSampleMean_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n k : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (X : Fin n → E) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ∫ σ, Equiv.Perm.prefixSampleMean X hk σ ∂Equiv.Perm.uniformMeasure (Fin n) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, X i :=
  Equiv.Perm.integral_prefixSampleMean X hk1 hk

/-- Without-replacement sample mean variance: for $1 \le k \le n$ and
$\bar{x} = n^{-1} \sum_{i : \mathrm{Fin}\, n} X(i)$,
$$\mathbb{E}\bigl[\|\bar{X}_k(\sigma) - \bar{x}\|^2\bigr]
  = \frac{n - k}{k(n - 1)} \cdot \frac{1}{n} \sum_{i : \mathrm{Fin}\, n} \|X(i) - \bar{x}\|^2.$$ -/
theorem prefixSampleMean_norm_sub_sq_integral_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n k : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (X : Fin n → E) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    ∫ σ, ‖Equiv.Perm.prefixSampleMean X hk σ - xBar‖ ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      ((n - k : ℝ) / ((k : ℝ) * (n - 1 : ℝ))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2) :=
  Equiv.Perm.integral_norm_prefixSampleMean_sub_sq X hk1 hk

end WithoutReplacementSampling

end Papers.arxiv_2304_00459

end
