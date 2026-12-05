module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford M. Neal, Jeffrey S. Rosenthal,
   "Efficiency of reversible MCMC methods: elementary derivations and applications to composite
   methods", arXiv:2305.18268v2 (revised March 2024; J. Appl. Probab. 62 (2025), 188-208),
   https://arxiv.org/abs/2305.18268, DOI: https://doi.org/10.1017/jpr.2024.48. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_18268.Preliminaries
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.Stationary
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Stationary Path Law, Autocovariance, and Asymptotic Variance (`arXiv:2305.18268`, Sections 1–3)

Formalization of the stationary Markov chain path law, lag-$k$ autocovariance, finite-sample
variance expansion, asymptotic variance $v(f, P)$, and efficiency dominance from Sections 1–3 of
Neal and Rosenthal (`arXiv:2305.18268`):

- `Papers.arxiv_2305_18268.stationaryPathLaw`: stationary Markov chain path measure on
  $\mathbb{N} \to S$ constructed via `TauCeti.Probability.markovChainLaw`.
- `Papers.arxiv_2305_18268.lagAutocov`: lag-$k$ autocovariance
  $\gamma_k = \langle f, P^k f \rangle_\pi$ and its stationary path-expectation identity
  $\mathbb{E}_{\pi,P}[f(X_t) g(X_{t+k})] = \langle f, P^k g \rangle_\pi$.
- `Papers.arxiv_2305_18268.finiteSampleVar` and
  `Papers.arxiv_2305_18268.finiteSampleVar_eq_sum_lagAutocov`: finite-sample variance along a
  stationary trajectory and its autocovariance expansion
  $\frac{1}{N} \mathrm{Var}(\sum_{i=0}^{N-1} f(X_i)) =
  \gamma_0 + 2 \sum_{k=1}^{N-1} \frac{N-k}{N} \gamma_k$.
- `Papers.arxiv_2305_18268.asymptoticVariance` and
  `Papers.arxiv_2305_18268.EfficiencyDominates`: the limiting variance
  $v(f, P) = \lim_{N \to \infty} \frac{1}{N} \mathrm{Var}(\sum_{i=0}^{N-1} f(X_i))$
  and the efficiency-dominance preorder $v(f, P) \le v(f, Q)$ for all
  $f : S \to \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2305_18268.toPMF`, `Papers.arxiv_2305_18268.toRowStochastic`,
  `Papers.arxiv_2305_18268.stationaryPathLaw`,
  `Papers.arxiv_2305_18268.expectation_eval_eq_sum`,
  `Papers.arxiv_2305_18268.expectation_prod_eq_l2Inner`,
  `Papers.arxiv_2305_18268.lagAutocov`,
  `Papers.arxiv_2305_18268.lagAutocov_eq_expectation`,
  `Papers.arxiv_2305_18268.lagAutocov_eq_inner_pow`,
  `Papers.arxiv_2305_18268.lagAutocov_eq_sum_eigenbasis`,
  `Papers.arxiv_2305_18268.finiteSampleVar`,
  `Papers.arxiv_2305_18268.finiteSampleVar_eq_center`,
  `Papers.arxiv_2305_18268.finiteSampleVar_eq_sum_lagAutocov`,
  `Papers.arxiv_2305_18268.asymptoticVariance`,
  `Papers.arxiv_2305_18268.asymptoticVariance_eq_of_tendsto`,
  `Papers.arxiv_2305_18268.asymptoticVariance_eq_center`,
  `Papers.arxiv_2305_18268.EfficiencyDominates`,
  `Papers.arxiv_2305_18268.efficiencyDominates_iff_l2Zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.18268v2`), Sections 1–3:
- Equation (1) (lines 123–129) and efficiency dominance (lines 146–153):
  `asymptoticVariance`, `EfficiencyDominates`.
- Mean-centering invariance (Section 2, lines 368–370): `finiteSampleVar_eq_center`,
  `asymptoticVariance_eq_center`, `efficiencyDominates_iff_l2Zero`.
- Stationary expectation and lag-$k$ autocovariance (Section 2, lines 380–408):
  `expectation_prod_eq_l2Inner`, `lagAutocov`, `lagAutocov_eq_expectation`,
  `lagAutocov_eq_sum_eigenbasis`.
- Finite-sample variance autocovariance expansion (Section 3, lines 454–467):
  `finiteSampleVar_eq_sum_lagAutocov`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix Topology InnerProductSpace

namespace Papers.arxiv_2305_18268

open WeightedL2 (l2ZeroSubspace)

section PathLawAndExpectation

variable {S : Type*} [Fintype S]

/-- Convert a strictly positive probability distribution `π : S → ℝ` to a `PMF S`. -/
noncomputable def toPMF (π : S → ℝ) (hπ : IsPosProbDist π) : PMF S :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (π x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hπ.pos x).le), hπ.sum_eq_one,
      ENNReal.ofReal_one])

@[simp] theorem toPMF_apply (π : S → ℝ) (hπ : IsPosProbDist π) (x : S) :
    (toPMF π hπ x).toReal = π x := by
  simp [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hπ.pos x).le]

/-- Convert a real transition matrix `P : Matrix S S ℝ` to `Matrix.rowStochastic ℝ≥0 S`. -/
def toRowStochastic [DecidableEq S] (P : Matrix S S ℝ) (hP : IsTransitionMatrix P) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun x y ↦ (⟨P x y, hP.nonneg x y⟩ : ℝ≥0), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun x ↦ ?_⟩
    ext
    simp only [NNReal.coe_sum, NNReal.coe_one]
    exact hP.row_sum x⟩

@[simp] theorem toRowStochastic_val_coe [DecidableEq S] (P : Matrix S S ℝ)
    (hP : IsTransitionMatrix P) (x y : S) :
    ((toRowStochastic P hP).val x y : ℝ) = P x y := rfl

private theorem toRowStochastic_pow_val_coe [DecidableEq S] (P : Matrix S S ℝ)
    (hP : IsTransitionMatrix P) (k : ℕ) (x y : S) :
    (((toRowStochastic P hP ^ k).val x y : ℝ≥0) : ℝ) = (P ^ k) x y := by
  induction k generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  | succ k ih =>
    rw [pow_succ, pow_succ, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [NNReal.coe_mul, ih x z, toRowStochastic_val_coe]

/-- The path law on `ℕ → S` of the homogeneous Markov chain with initial distribution `π` and
transition matrix `P`, equipped with the discrete `σ`-algebra on `S`. -/
noncomputable def stationaryPathLaw (π : S → ℝ) (hπ : IsPosProbDist π) (P : Matrix S S ℝ)
    (hP : IsTransitionMatrix P) :
    @Measure (ℕ → S) (@MeasurableSpace.pi ℕ (fun _ ↦ S) (fun _ ↦ ⊤)) := by
  classical
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact markovChainLaw (toPMF π hπ).toMeasure
    (Matrix.rowStochastic.toKernel (toRowStochastic P hP))

private lemma isProbabilityMeasure_stationaryPathLaw (π : S → ℝ) (hπ : IsPosProbDist π)
    (P : Matrix S S ℝ) (hP : IsTransitionMatrix P) :
    let : MeasurableSpace S := ⊤
    IsProbabilityMeasure (stationaryPathLaw π hπ P hP) := by
  classical
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  dsimp [stationaryPathLaw]
  infer_instance

private theorem toKernel_invariant_of_isStationary [DecidableEq S] {π : S → ℝ}
    (hπ : IsPosProbDist π) {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    (hstat : IsStationary π P) :
    let : MeasurableSpace S := ⊤
    have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
    (Matrix.rowStochastic.toKernel (toRowStochastic P hP)).Invariant (toPMF π hπ).toMeasure := by
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext y
  simp only [Matrix.vecMul, dotProduct]
  push_cast
  simp only [toPMF_apply, toRowStochastic_val_coe]
  exact hstat y

private theorem integrable_eval_stationaryPathLaw (π : S → ℝ) (hπ : IsPosProbDist π)
    (P : Matrix S S ℝ) (hP : IsTransitionMatrix P) (f : S → ℝ) (t : ℕ) :
    let : MeasurableSpace S := ⊤
    Integrable (fun ω : ℕ → S ↦ f (ω t)) (stationaryPathLaw π hπ P hP) := by
  classical
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (stationaryPathLaw π hπ P hP) :=
    isProbabilityMeasure_stationaryPathLaw π hπ P hP
  have hmeas : Measurable (fun ω : ℕ → S ↦ f (ω t)) :=
    (measurable_from_top (f := f)).comp (measurable_pi_apply t)
  refine (integrable_const (∑ x : S, ‖f x‖)).mono' hmeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω ↦
    Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ (ω t))

private theorem integrable_prod_eval_stationaryPathLaw (π : S → ℝ) (hπ : IsPosProbDist π)
    (P : Matrix S S ℝ) (hP : IsTransitionMatrix P) (f g : S → ℝ) (t s : ℕ) :
    let : MeasurableSpace S := ⊤
    Integrable (fun ω : ℕ → S ↦ f (ω t) * g (ω s)) (stationaryPathLaw π hπ P hP) := by
  let : MeasurableSpace S := ⊤
  exact (integrable_eval_stationaryPathLaw π hπ P hP f t).mul_bdd
    (integrable_eval_stationaryPathLaw π hπ P hP g s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun x _ ↦ norm_nonneg (g x)) (Finset.mem_univ (ω s)))

/-- Under stationarity, the marginal expectation of `f(X_t)` at any time `t` equals
$\sum_{x \in S} f(x) \pi(x)$. -/
theorem expectation_eval_eq_sum {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hstat : IsStationary π P) (f : S → ℝ) (t : ℕ) :
    let : MeasurableSpace S := ⊤
    ∫ ω, f (ω t) ∂(stationaryPathLaw π hπ P hP) = ∑ x, f x * π x := by
  classical
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let ν : Measure S := (toPMF π hπ).toMeasure
  let M := toRowStochastic P hP
  let κ : Kernel S S := Matrix.rowStochastic.toKernel M
  have hinv : κ.Invariant ν := toKernel_invariant_of_isStationary hπ hP hstat
  have hmp := hinv.measurePreserving_shift_markovChainLaw.iterate t
  have hmap : (markovChainLaw ν κ).map (fun ω : ℕ → S ↦ ω t) = ν := by
    have hcomp : (fun ω : ℕ → S ↦ ω t) = (fun ω : ℕ → S ↦ ω 0) ∘ (shift S)^[t] := by
      ext ω; simp [shift_iterate_apply]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (measurable_shift_iterate t),
      hmp.map_eq, markovChainLaw_map_eval_zero]
  have hint : ∫ ω, f (ω t) ∂(markovChainLaw ν κ) = ∫ x, f x ∂ν := by
    rw [← integral_map (measurable_pi_apply t).aemeasurable
      (measurable_from_top (f := f)).aestronglyMeasurable, hmap]
  change ∫ ω, f (ω t) ∂(markovChainLaw ν κ) = ∑ x, f x * π x
  rw [hint, PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [smul_eq_mul, mul_comm]

/-- **Stationary two-time expectation formula** (Section 2, lines 382–386):
$\mathbb{E}_{\pi, P}[f(X_t) g(X_{t+k})] = \langle f, P^k g \rangle_\pi$. -/
theorem expectation_prod_eq_l2Inner [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P)
    (f g : S → ℝ) (t k : ℕ) :
    let : MeasurableSpace S := ⊤
    ∫ ω, f (ω t) * g (ω (t + k)) ∂(stationaryPathLaw π hπ P hP) = l2Inner π f (P ^ k *ᵥ g) := by
  classical
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let ν : Measure S := (toPMF π hπ).toMeasure
  let M := toRowStochastic P hP
  let κ : Kernel S S := Matrix.rowStochastic.toKernel M
  have hinv : κ.Invariant ν := toKernel_invariant_of_isStationary hπ hP hstat
  have hmp := hinv.measurePreserving_shift_markovChainLaw.iterate t
  let Φ₀ : (ℕ → S) → S × S := fun ω ↦ (ω 0, ω k)
  let Φₜ : (ℕ → S) → S × S := fun ω ↦ (ω t, ω (t + k))
  have hΦ₀ : Measurable Φ₀ := (measurable_pi_apply 0).prodMk (measurable_pi_apply k)
  have hΦₜ : Measurable Φₜ := (measurable_pi_apply t).prodMk (measurable_pi_apply (t + k))
  have hmap_eq : (markovChainLaw ν κ).map Φₜ = (markovChainLaw ν κ).map Φ₀ := by
    have hcomp : Φₜ = Φ₀ ∘ (shift S)^[t] := by
      ext ω <;> simp [Φₜ, Φ₀, shift_iterate_apply, Nat.add_comm]
    rw [hcomp, ← Measure.map_map hΦ₀ (measurable_shift_iterate t), hmp.map_eq]
  have hpair_mass (x y : S) :
      ((markovChainLaw ν κ).map Φ₀).real {(x, y)} = π x * (P ^ k) x y := by
    rw [measureReal_def, Measure.map_apply hΦ₀ (measurableSet_singleton (x, y))]
    have hpre : Φ₀ ⁻¹' {(x, y)} = {ω : ℕ → S | ω 0 = x} ∩ {ω : ℕ → S | ω k = y} := by
      ext ω; simp [Φ₀]
    rw [hpre, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply ((measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply k) measurable_const))
        (Kernel.aemeasurable _),
      lintegral_fintype]
    have hterm (z : S) :
        ν {z} * κ.markovChainKernel z ({ω : ℕ → S | ω 0 = x} ∩ {ω : ℕ → S | ω k = y}) =
          if z = x then ν {x} * ((κ ^ k) x {y}) else 0 := by
      rw [Kernel.markovChainKernel_apply]
      have hae := markovChainLaw_dirac_ae_apply_zero κ z
      by_cases hzx : z = x
      · subst hzx
        simp only [↓reduceIte]
        congr 1
        have hae_set : ({ω : ℕ → S | ω 0 = z} ∩ {ω : ℕ → S | ω k = y} : Set (ℕ → S)) =ᵐ[
            markovChainLaw (Measure.dirac z) κ] {ω : ℕ → S | ω k = y} := by
          filter_upwards [hae] with ω hω
          simp [hω]
        rw [measure_congr hae_set, Measure.markovChainLaw_setOf_apply_eq_comp,
          Measure.dirac_bind (Kernel.measurable _)]
      · simp only [hzx, ↓reduceIte, mul_eq_zero]
        right
        have hsub : ({ω : ℕ → S | ω 0 = x} ∩ {ω : ℕ → S | ω k = y} : Set (ℕ → S)) ⊆
            {ω : ℕ → S | ω 0 ≠ z} :=
          fun ω hω h0 ↦ hzx (h0.symm.trans hω.1)
        exact measure_mono_null hsub (ae_iff.mp hae)
    rw [Finset.sum_congr rfl fun z _ ↦ (mul_comm _ (ν {z})).trans (hterm z)]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hνx : ν {x} = ENNReal.ofReal (π x) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ x), toPMF_apply]
    have hκxy : (κ ^ k) x {y} = ENNReal.ofReal ((P ^ k) x y) := by
      rw [← Matrix.rowStochastic.toKernel_pow M k, Matrix.rowStochastic.toKernel_apply_singleton,
        ← toRowStochastic_pow_val_coe P hP k x y, ENNReal.ofReal_coe_nnreal]
    rw [hνx, hκxy, ← ENNReal.ofReal_mul (hπ.pos x).le, ENNReal.toReal_ofReal]
    exact mul_nonneg (hπ.pos x).le
      (by rw [← toRowStochastic_pow_val_coe P hP k x y]; exact NNReal.coe_nonneg _)
  have h1 : ∫ ω, f (ω t) * g (ω (t + k)) ∂(markovChainLaw ν κ) =
      ∫ p : S × S, f p.1 * g p.2 ∂((markovChainLaw ν κ).map Φₜ) := by
    rw [integral_map hΦₜ.aemeasurable
      (measurable_of_countable (fun p : S × S ↦ f p.1 * g p.2)).aestronglyMeasurable]
  have hlaw : stationaryPathLaw π hπ P hP = markovChainLaw ν κ := by
    dsimp [stationaryPathLaw, ν, M, κ]
    congr <;> exact Subsingleton.elim _ _
  rw [hlaw, h1, hmap_eq, integral_fintype Integrable.of_finite]
  simp_rw [hpair_mass, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [l2Inner_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- The **lag-$k$ autocovariance** $\gamma_k = \langle f, P^k f \rangle_\pi$ for $f \in L^2_0(\pi)$
(Section 2, lines 391–397). -/
def lagAutocov [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) (k : ℕ) : ℝ :=
  l2Inner π f (P ^ k *ᵥ f)

theorem lagAutocov_def [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) (k : ℕ) :
    lagAutocov π P f k = l2Inner π f (P ^ k *ᵥ f) := rfl

/-- For $f \in L^2_0(\pi)$, $\gamma_k = \mathbb{E}_{\pi, P}[f(X_t) f(X_{t+k})]$. -/
theorem lagAutocov_eq_expectation [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P)
    (f : l2ZeroSubspace π hπ.pos) (t k : ℕ) :
    let : MeasurableSpace S := ⊤
    ∫ ω, (f : WeightedL2 π hπ.pos).toFun (ω t) * (f : WeightedL2 π hπ.pos).toFun (ω (t + k))
        ∂(stationaryPathLaw π hπ P hP) =
      lagAutocov π P (f : WeightedL2 π hπ.pos).toFun k :=
  expectation_prod_eq_l2Inner hπ hP hstat (f : WeightedL2 π hπ.pos).toFun
    (f : WeightedL2 π hπ.pos).toFun t k

/-- Express lag-$k$ autocovariance on $L^2_0(\pi)$ via the restricted operator `matrixOpZero`. -/
theorem lagAutocov_eq_inner_pow [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hstat : IsStationary π P) (f : l2ZeroSubspace π hπ.pos) (k : ℕ) :
    lagAutocov π P (f : WeightedL2 π hπ.pos).toFun k =
      ⟪f, ((WeightedL2.matrixOpZero π hπ.pos P hstat) ^ k) f⟫_ℝ := by
  let T₀ := WeightedL2.matrixOpZero π hπ.pos P hstat
  have hk (n : ℕ) :
      ((T₀ ^ n) f : WeightedL2 π hπ.pos) = WeightedL2.matrixOp π hπ.pos (P ^ n) f := by
    induction n with
    | zero => simp [T₀]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
        WeightedL2.coe_matrixOpZero, ih, pow_succ', WeightedL2.matrixOp_mul, LinearMap.comp_apply]
  rw [lagAutocov_def]
  change l2Inner π (f : WeightedL2 π hπ.pos).toFun (P ^ k *ᵥ (f : WeightedL2 π hπ.pos).toFun) =
    l2Inner π (f : WeightedL2 π hπ.pos).toFun ((T₀ ^ k) f : WeightedL2 π hπ.pos).toFun
  rw [hk k, WeightedL2.matrixOp_toFun]

/-- Eigenbasis expansion of lag-$k$ autocovariance on $L^2_0(\pi)$ (Section 2, lines 401–407):
$\gamma_k = \sum_{i} a_i^2 \lambda_i^k$. -/
theorem lagAutocov_eq_sum_eigenbasis [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hstat : IsStationary π P) (hrev : IsReversible π P) {m : ℕ}
    (hm : Module.finrank ℝ (l2ZeroSubspace π hπ.pos) = m)
    (f : l2ZeroSubspace π hπ.pos) (k : ℕ) :
    let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
    let b := hT.eigenvectorBasis hm
    let ev := hT.eigenvalues hm
    lagAutocov π P (f : WeightedL2 π hπ.pos).toFun k =
      ∑ i : Fin m, (b.repr f i) ^ 2 * (ev i) ^ k := by
  classical
  intro hT b ev
  let T₀ := WeightedL2.matrixOpZero π hπ.pos P hstat
  have hrepr : b.repr ((T₀ ^ k) f) = WithLp.toLp 2 (fun i ↦ (ev i) ^ k * b.repr f i) := by
    ext i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      have h1 := hT.eigenvectorBasis_apply_self_apply hm ((T₀ ^ k) f) i
      change b.repr (T₀ ((T₀ ^ k) f)) i = _ at h1
      rw [h1, ih]
      change (hT.eigenvalues hm i) * (ev i ^ k * (b.repr f).ofLp i) =
        ev i ^ (k + 1) * (b.repr f).ofLp i
      dsimp [ev]
      ring
  rw [lagAutocov_eq_inner_pow hπ hstat f k, ← b.repr.inner_map_map f ((T₀ ^ k) f),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, hrepr, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end PathLawAndExpectation

section FiniteSampleVariance

variable {S : Type*} [Fintype S]

/-- Finite-sample variance $\mathrm{Var}_{\pi, P}\!\left(\sum_{i=0}^{N-1} f(X_i)\right)$ along a
stationary trajectory of length $N$. -/
noncomputable def finiteSampleVar (π : S → ℝ) (hπ : IsPosProbDist π) (P : Matrix S S ℝ)
    (hP : IsTransitionMatrix P) (f : S → ℝ) (N : ℕ) : ℝ :=
  let : MeasurableSpace S := ⊤
  variance (fun ω : ℕ → S ↦ ∑ i ∈ Finset.range N, f (ω i)) (stationaryPathLaw π hπ P hP)

/-- Centering `f` by subtracting its `π`-expectation leaves `finiteSampleVar` unchanged for every
sample size `N` (Section 2, lines 368–370). -/
theorem finiteSampleVar_eq_center {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (f : S → ℝ) (N : ℕ) :
    finiteSampleVar π hπ P hP f N =
      finiteSampleVar π hπ P hP (fun x ↦ f x - ∑ y, f y * π y) N := by
  classical
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let μ := stationaryPathLaw π hπ P hP
  have : IsProbabilityMeasure μ := isProbabilityMeasure_stationaryPathLaw π hπ P hP
  let c : ℝ := ∑ y, f y * π y
  let f₀ : S → ℝ := fun x ↦ f x - c
  have hmeas : Measurable (fun ω : ℕ → S ↦ ∑ i ∈ Finset.range N, f₀ (ω i)) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_from_top (f := f₀)).comp (measurable_pi_apply i)
  have hfun : (fun ω : ℕ → S ↦ ∑ i ∈ Finset.range N, f (ω i)) =
      (fun ω : ℕ → S ↦ (∑ i ∈ Finset.range N, f₀ (ω i)) + (N : ℝ) * c) := by
    ext ω
    simp only [f₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sub_add_cancel]
  change variance (fun ω : ℕ → S ↦ ∑ i ∈ Finset.range N, f (ω i)) μ =
    variance (fun ω : ℕ → S ↦ ∑ i ∈ Finset.range N, f₀ (ω i)) μ
  rw [hfun]
  exact variance_add_const hmeas.aestronglyMeasurable ((N : ℝ) * c)

/-- **Autocovariance expansion of finite-sample variance** (Section 3, lines 454–467):
For $f \in L^2_0(\pi)$ and $N \ge 1$,
$$\frac{1}{N} \mathrm{Var}_{\pi, P}\!\left(\sum_{i=0}^{N-1} f(X_i)\right)
  = \gamma_0 + 2 \sum_{k=1}^{N-1} \frac{N - k}{N} \gamma_k.$$ -/
theorem finiteSampleVar_eq_sum_lagAutocov [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P)
    (f : l2ZeroSubspace π hπ.pos) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (N : ℝ)) * finiteSampleVar π hπ P hP (f : WeightedL2 π hπ.pos).toFun N =
      lagAutocov π P (f : WeightedL2 π hπ.pos).toFun 0 +
        2 * ∑ k ∈ Finset.Icc 1 (N - 1),
          ((N - k : ℝ) / (N : ℝ)) * lagAutocov π P (f : WeightedL2 π hπ.pos).toFun k := by
  classical
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let μ := stationaryPathLaw π hπ P hP
  have : IsProbabilityMeasure μ := isProbabilityMeasure_stationaryPathLaw π hπ P hP
  let fn : S → ℝ := (f : WeightedL2 π hπ.pos).toFun
  let S_N : (ℕ → S) → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, fn (ω i)
  have hS_meas : Measurable S_N :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_from_top (f := fn)).comp (measurable_pi_apply i)
  have hmean_zero : ∫ ω, S_N ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_eval_stationaryPathLaw π hπ P hP fn i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [expectation_eval_eq_sum hπ hP hstat fn i]
    exact (WeightedL2.mem_l2ZeroSubspace_iff f.1).mp f.2
  have hvar : finiteSampleVar π hπ P hP fn N = ∫ ω, (S_N ω) ^ 2 ∂μ :=
    variance_of_integral_eq_zero hS_meas.aemeasurable hmean_zero
  have hsq_exp : ∫ ω, (S_N ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∫ ω, fn (ω i) * fn (ω j) ∂μ := by
    have hfun : (fun ω ↦ (S_N ω) ^ 2) =
        (fun ω ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, fn (ω i) * fn (ω j)) := by
      ext ω
      simp only [S_N, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hfun, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_prod_eval_stationaryPathLaw π hπ P hP fn fn i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
      integrable_prod_eval_stationaryPathLaw π hπ P hP fn fn i j
  have hij (i j : ℕ) :
      ∫ ω, fn (ω i) * fn (ω j) ∂μ =
        if i = j then lagAutocov π P fn 0
        else if i < j then lagAutocov π P fn (j - i) else lagAutocov π P fn (i - j) := by
    by_cases heq : i = j
    · subst heq; simp only [↓reduceIte]
      simpa [lagAutocov] using expectation_prod_eq_l2Inner hπ hP hstat fn fn i 0
    · by_cases hlt : i < j
      · simp only [heq, hlt, ↓reduceIte]
        have hj : j = i + (j - i) := (Nat.add_sub_of_le hlt.le).symm
        conv_lhs => rw [hj]
        exact expectation_prod_eq_l2Inner hπ hP hstat fn fn i (j - i)
      · have hgt : j < i := by omega
        simp only [heq, hlt, ↓reduceIte]
        have hi : i = j + (i - j) := (Nat.add_sub_of_le hgt.le).symm
        have hcomm : (fun ω : ℕ → S ↦ fn (ω i) * fn (ω j)) =
            (fun ω : ℕ → S ↦ fn (ω j) * fn (ω (j + (i - j)))) := by
          ext ω; rw [mul_comm, ← hi]
        rw [hcomm]
        exact expectation_prod_eq_l2Inner hπ hP hstat fn fn j (i - j)
  have hcomb : ∀ (γ : ℕ → ℝ) (M : ℕ), 1 ≤ M →
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        if i = j then γ 0 else if i < j then γ (j - i) else γ (i - j)) =
      (M : ℝ) * γ 0 + 2 * ∑ k ∈ Finset.Icc 1 (M - 1), ((M - k : ℝ)) * γ k := by
    intro γ M hM
    induction M with
    | zero => omega
    | succ M ih =>
      by_cases hM0 : M = 0
      · subst hM0; simp
      · have hM1 : 1 ≤ M := by omega
        rw [Finset.sum_range_succ]
        have hsplit : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M + 1),
            (if i = j then γ 0 else if i < j then γ (j - i) else γ (i - j)) =
            (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              if i = j then γ 0 else if i < j then γ (j - i) else γ (i - j)) +
            ∑ i ∈ Finset.range M, γ (M - i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_range_succ]
          have him : i < M := Finset.mem_range.mp hi
          simp [him.ne, him]
        have hlast : ∑ j ∈ Finset.range (M + 1),
            (if M = j then γ 0 else if M < j then γ (j - M) else γ (M - j)) =
            (∑ j ∈ Finset.range M, γ (M - j)) + γ 0 := by
          rw [Finset.sum_range_succ]
          simp only [↓reduceIte, add_left_inj]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j < M := Finset.mem_range.mp hj
          simp [hjm.ne', not_lt.mpr hjm.le]
        rw [hsplit, hlast, ih hM1]
        have hreindex : ∑ i ∈ Finset.range M, γ (M - i) = ∑ k ∈ Finset.Icc 1 M, γ k :=
          Finset.sum_bij (fun i _ ↦ M - i)
            (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega,
              by have := Finset.mem_range.mp hi; omega⟩)
            (fun _ hi₁ _ hi₂ h ↦ by
              have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
            (fun k hk ↦ ⟨M - k, Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hk; omega),
              by rcases Finset.mem_Icc.mp hk; omega⟩)
            (fun _ _ ↦ rfl)
        have hIcc : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hreindex]
        simp only [Nat.add_sub_cancel]
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hIcc_sum : ∑ k ∈ Finset.Icc 1 (M - 1), (((M + 1 : ℕ) : ℝ) - (k : ℝ)) * γ k =
            (∑ k ∈ Finset.Icc 1 (M - 1), ((M - k : ℝ)) * γ k) +
              ∑ k ∈ Finset.Icc 1 (M - 1), γ k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
        have htop : (((M + 1 : ℕ) : ℝ) - (M : ℝ)) * γ M = γ M := by push_cast; ring
        rw [hIcc_sum, htop]
        push_cast; ring
  rw [hvar, hsq_exp]
  simp_rw [hij]
  rw [hcomb (lagAutocov π P fn) N hN]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (1 / (N : ℝ)) * ((N : ℝ) * lagAutocov π P fn 0 +
          2 * ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ)) * lagAutocov π P fn k)
      = ((1 / (N : ℝ)) * (N : ℝ)) * lagAutocov π P fn 0 +
          2 * ((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - 1),
            ((N - k : ℝ)) * lagAutocov π P fn k) := by ring
    _ = lagAutocov π P fn 0 +
          2 * ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * lagAutocov π P fn k := by
        rw [one_div_mul_cancel hN_ne, one_mul, Finset.mul_sum]
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Asymptotic variance** $v(f, P)$ of the ergodic average $\frac{1}{N} \sum_{i=0}^{N-1} f(X_i)$
(Section 1, Equation (1), lines 123–129). -/
noncomputable def asymptoticVariance (π : S → ℝ) (hπ : IsPosProbDist π) (P : Matrix S S ℝ)
    (hP : IsTransitionMatrix P) (f : S → ℝ) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ (1 / (N : ℝ)) * finiteSampleVar π hπ P hP f N)

theorem asymptoticVariance_eq_of_tendsto {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (f : S → ℝ) {v : ℝ}
    (hv : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * finiteSampleVar π hπ P hP f N) atTop (𝓝 v)) :
    asymptoticVariance π hπ P hP f = v :=
  hv.limUnder_eq

/-- Subtracting the `π`-mean of `f` leaves $v(f, P)$ invariant (Section 2, lines 368–370). -/
theorem asymptoticVariance_eq_center {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (f : S → ℝ) :
    asymptoticVariance π hπ P hP f =
      asymptoticVariance π hπ P hP (fun x ↦ f x - ∑ y, f y * π y) := by
  simp_rw [asymptoticVariance, finiteSampleVar_eq_center hπ hP f]

/-- **Efficiency dominance** (Section 1, lines 146–153): transition matrix `P` efficiency-dominates
`Q` with respect to `π` if $v(f, P) \le v(f, Q)$ for all $f : S \to \mathbb{R}$. -/
def EfficiencyDominates (π : S → ℝ) (hπ : IsPosProbDist π) (P : Matrix S S ℝ)
    (hP : IsTransitionMatrix P) (Q : Matrix S S ℝ) (hQ : IsTransitionMatrix Q) : Prop :=
  ∀ f : S → ℝ, asymptoticVariance π hπ P hP f ≤ asymptoticVariance π hπ Q hQ f

theorem efficiencyDominates_iff_l2Zero {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) {Q : Matrix S S ℝ} (hQ : IsTransitionMatrix Q) :
    EfficiencyDominates π hπ P hP Q hQ ↔
      ∀ f : l2ZeroSubspace π hπ.pos,
        asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun ≤
          asymptoticVariance π hπ Q hQ (f : WeightedL2 π hπ.pos).toFun := by
  refine ⟨fun h f ↦ h (f : WeightedL2 π hπ.pos).toFun, fun h f ↦ ?_⟩
  let f₀ : l2ZeroSubspace π hπ.pos := WeightedL2.center π hπ.pos hπ.sum_eq_one ⟨f⟩
  have hf₀ : (f₀ : WeightedL2 π hπ.pos).toFun = fun x ↦ f x - ∑ y, f y * π y := by
    simp [f₀]
  rw [asymptoticVariance_eq_center hπ hP f, asymptoticVariance_eq_center hπ hQ f, ← hf₀]
  exact h f₀

end FiniteSampleVariance

end Papers.arxiv_2305_18268
