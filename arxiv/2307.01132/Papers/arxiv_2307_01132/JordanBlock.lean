module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_01132.Basic
public import Papers.arxiv_2307_01132.EntireExtension
public import Papers.arxiv_2307_01132.FiniteDifferences
public import PaperLib.Probability.Distributions.CramerDecomposition
public import PaperLib.Probability.Moments.LukacsCharFun
public import PaperLib.Analysis.Complex.ZeroFreeOrder

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Jordan Block Operator at Eigenvalue `-1` and Support Reduction

This module formalizes Lemma 2.5 (`lem13`) and its sharpness converse from G.M. Feldman's paper
"On a characterization theorem in the space `ℝⁿ`" (`arXiv:2307.01132`, `main.tex:202-348`):

1. **Jordan block operator `αₙ` at eigenvalue `-1`**: defines `jordanNegOneOp n` on
   `EuclideanSpace ℝ (Fin n)` with `(αₙ x)ᵢ = -xᵢ + xᵢ₊₁` for `i + 1 < n` and `(αₙ x)ₙ₋₁ = -xₙ₋₁`,
   establishes its invertibility (`jordanNegOneEquiv n`), computes its Hilbert-space adjoint, and
   identifies `ker(I + αₙ) = span {e₀}`.
2. **Two-variable Jordan block functional equation**: combines third-order finite differences on
   `Range(I + α₂*)`, Marcinkiewicz–Lukacs Gaussian rigidity, partial entire extensions
   (`sliceEntireCharFun`), and Hadamard quadratic exponential factorization to show that any
   solution `(μ₁, μ₂)` of Heyde's equation for `α₂` satisfies
   `charFun μⱼ (0, y₂) = exp(i x y₂)` for some `x : ℝ`.
3. **Inductive support reduction (`lem13`) and sharpness converse**: proves by induction on `n ≥ 2`
   that if `L₂ = ξ₁ + αₙ ξ₂` has symmetric conditional distribution given `L₁ = ξ₁ + ξ₂`, then
   shifts `τ₁ = τ₂` of the laws of `ξ₁, ξ₂` are supported in `ker(I + αₙ)` and preserve
   conditional symmetry, and proves the sharpness converse for every law supported in
   `ker(I + αₙ)` and every shift pair `t₁ + αₙ t₂ = 0`.

## Main declarations

* `Papers.arxiv_2307_01132.jordanNegOneOp`, `Papers.arxiv_2307_01132.jordanNegOneEquiv`:
  the Jordan block operator `αₙ` at eigenvalue `-1` and its linear equivalence.
* `Papers.arxiv_2307_01132.adjoint_jordanNegOneOp_apply`: coordinate formula for `αₙ*`.
* `Papers.arxiv_2307_01132.ker_one_add_jordanNegOneOp`,
  `Papers.arxiv_2307_01132.mem_ker_one_add_jordanNegOneOp_iff`: kernel of `I + αₙ`.
* `Papers.arxiv_2307_01132.exists_shift_supported_in_ker_jordanNegOneOp`: Lemma 2.5 (`lem13`).
* `Papers.arxiv_2307_01132.jordanNegOneOp_sharpness`: sharpness converse of Lemma 2.5.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:203-216`: `jordanNegOneOp`, `jordanNegOneEquiv`, `adjoint_jordanNegOneOp_apply`,
  `ker_one_add_jordanNegOneOp`.
* `lem13`, Steps 1–3 (`main.tex:213-342`): `exists_shift_supported_in_ker_jordanNegOneOp`.
* `main.tex:343-348`: `jordanNegOneOp_sharpness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section JordanOperator

/-- The `n × n` Jordan block operator `αₙ` at eigenvalue `-1` on `EuclideanSpace ℝ (Fin n)`,
acting on coordinates by `(αₙ x)ᵢ = -xᵢ + xᵢ₊₁` for `i + 1 < n` and `(αₙ x)ᵢ = -xᵢ` at the
last coordinate. -/
def jordanNegOneOp (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦
    if h : (i : ℕ) + 1 < n then -x i + x ⟨(i : ℕ) + 1, h⟩ else -x i
  map_add' x y := by ext i; dsimp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext i; dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Definitional unfolding of `jordanNegOneOp`. -/
theorem jordanNegOneOp_def (n : ℕ) :
    jordanNegOneOp n =
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin n ↦
          if h : (i : ℕ) + 1 < n then -x i + x ⟨(i : ℕ) + 1, h⟩ else -x i
        map_add' := fun x y ↦ by ext i; dsimp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun r x ↦ by
          ext i; dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring } :=
  rfl

/-- Pointwise coordinate evaluation of `jordanNegOneOp`. -/
@[simp]
theorem jordanNegOneOp_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (jordanNegOneOp n x) i =
      if h : (i : ℕ) + 1 < n then -x i + x ⟨(i : ℕ) + 1, h⟩ else -x i :=
  rfl

/-- Linear equivalence associated to the invertible Jordan block operator `jordanNegOneOp n`. -/
noncomputable def jordanNegOneEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hinj : Function.Injective (jordanNegOneOp n) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_bot]; ext i
    suffices hcoord : ∀ d : ℕ, ∀ j : Fin n, n - (j : ℕ) = d → x j = 0 from
      hcoord (n - (i : ℕ)) i rfl
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
        intro j hd
        have h0 : (jordanNegOneOp n x) j = 0 := by rw [hx]; rfl
        rw [jordanNegOneOp_apply] at h0
        split_ifs at h0 with hj
        · have hnext : x ⟨(j : ℕ) + 1, hj⟩ = 0 :=
            ih (n - ((j : ℕ) + 1)) (by omega) ⟨(j : ℕ) + 1, hj⟩ rfl
          rw [hnext, add_zero, neg_eq_zero] at h0; exact h0
        · exact neg_eq_zero.mp h0
  LinearEquiv.ofBijective (jordanNegOneOp n) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Coercion of `jordanNegOneEquiv n` to a linear map coincides with `jordanNegOneOp n`. -/
theorem jordanNegOneEquiv_toLinearMap (n : ℕ) :
    (jordanNegOneEquiv n).toLinearMap = jordanNegOneOp n := rfl

/-- Coordinate formula for the Hilbert-space adjoint `LinearMap.adjoint (jordanNegOneOp n)`. -/
theorem adjoint_jordanNegOneOp_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (LinearMap.adjoint (jordanNegOneOp n) y) i =
      if h : 0 < (i : ℕ) then y ⟨(i : ℕ) - 1, by omega⟩ - y i else -y i := by
  have hcoord : ∀ (k : Fin n) (v : EuclideanSpace ℝ (Fin n)),
      v k = ⟪EuclideanSpace.single k (1 : ℝ), v⟫ := fun k v ↦ by
    simp [EuclideanSpace.inner_single_left]
  rw [hcoord i, LinearMap.adjoint_inner_right]
  have hop_single :
      jordanNegOneOp n (EuclideanSpace.single i (1 : ℝ)) =
        (if h : 0 < (i : ℕ) then EuclideanSpace.single ⟨(i : ℕ) - 1, by omega⟩ (1 : ℝ) else 0) -
          EuclideanSpace.single i (1 : ℝ) := by
    ext j
    split_ifs with h
    · simp only [jordanNegOneOp_apply, PiLp.sub_apply, PiLp.single_apply, Fin.ext_iff]
      split_ifs <;> try { exfalso; omega }
      all_goals ring
    · simp only [jordanNegOneOp_apply, PiLp.sub_apply, PiLp.zero_apply, PiLp.single_apply,
        Fin.ext_iff]
      split_ifs <;> try { exfalso; omega }
      all_goals ring
  rw [hop_single]; split_ifs with h
  · rw [inner_sub_left, ← hcoord, ← hcoord]
  · rw [inner_sub_left, inner_zero_left, zero_sub, ← hcoord]

/-- Characterization of membership in `ker(I + jordanNegOneOp n)` for `n ≥ 1`: a vector lies in
`ker(I + αₙ)` if and only if all coordinates beyond index `0` vanish. -/
theorem mem_ker_one_add_jordanNegOneOp_iff {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
          jordanNegOneOp n) ↔
      ∀ i : Fin n, i ≠ ⟨0, hn⟩ → x i = 0 := by
  rw [LinearMap.mem_ker]; constructor
  · intro hx i hi
    have hipos : 0 < (i : ℕ) := by by_contra h0; apply hi; ext; dsimp; omega
    let prev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hprev_lt : (prev : ℕ) + 1 < n := by dsimp [prev]; omega
    have h0 :
        (((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
          jordanNegOneOp n) x) prev = 0 := by rw [hx]; rfl
    simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, PiLp.add_apply,
      jordanNegOneOp_apply] at h0
    split_ifs at h0
    have hidx : (⟨(prev : ℕ) + 1, hprev_lt⟩ : Fin n) = i := by ext; dsimp [prev]; omega
    rw [hidx] at h0; linarith
  · intro hzero; ext i
    simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, PiLp.add_apply,
      jordanNegOneOp_apply, PiLp.zero_apply]
    split_ifs with h
    · have hne : (⟨(i : ℕ) + 1, h⟩ : Fin n) ≠ ⟨0, hn⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      rw [hzero _ hne]; ring
    · ring

/-- The kernel `ker(I + jordanNegOneOp n)` for `n ≥ 1` is spanned by the first standard basis
vector `EuclideanSpace.single ⟨0, hn⟩ 1`. -/
theorem ker_one_add_jordanNegOneOp (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
          jordanNegOneOp n) =
      Submodule.span ℝ {EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)} := by
  ext x; rw [mem_ker_one_add_jordanNegOneOp_iff hn, Submodule.mem_span_singleton]; constructor
  · intro hzero; refine ⟨x ⟨0, hn⟩, ?_⟩; ext i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs with hi
    · subst hi; ring
    · rw [hzero i hi, mul_zero]
  · rintro ⟨c, rfl⟩ i hi; simp [hi]

end JordanOperator

section TwoVariableEquation

private lemma charFun_zero_prob {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    charFun μ 0 = 1 := by
  simp [charFun_zero]

private lemma charFun_map_neg_eq_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) (y : E) :
    charFun (μ.map (-id)) y = starRingEnd ℂ (charFun μ y) := by
  have hneg : (-id : E → E) = Neg.neg := funext fun _ ↦ rfl
  rw [hneg, charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Complex.exp_conj]; congr 1; simp [inner_neg_left]

private lemma charFun_map_of_inner_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure E) {T : E → F} (hT : Measurable T) {S : F → E}
    (hinner : ∀ (x : E) (w : F), ⟪T x, w⟫ = ⟪x, S w⟫) (w : F) :
    charFun (μ.map T) w = charFun μ (S w) := by
  rw [charFun_apply, integral_map hT.aemeasurable (by fun_prop), charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [hinner x w]

private noncomputable def fin2IsoPiLp :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) where
  toFun y := WithLp.toLp 2 (EuclideanSpace.single 0 (y 0), EuclideanSpace.single 0 (y 1))
  invFun w := WithLp.toLp 2 ![(WithLp.ofLp w).1 0, (WithLp.ofLp w).2 0]
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.norm_single]

@[simp]
private lemma fin2IsoPiLp_apply (y : EuclideanSpace ℝ (Fin 2)) :
    fin2IsoPiLp y = WithLp.toLp 2 (EuclideanSpace.single 0 (y 0), EuclideanSpace.single 0 (y 1)) :=
  rfl

@[simp]
private lemma fin2IsoPiLp_symm_apply
    (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    fin2IsoPiLp.symm w = WithLp.toLp 2 ![(WithLp.ofLp w).1 0, (WithLp.ofLp w).2 0] :=
  rfl

private lemma differentiable_eq_of_eq_ofReal {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hreal : ∀ t : ℝ, f (t : ℂ) = g (t : ℂ)) (z : ℂ) : f z = g z := by
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), f w = g w := by
    have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht
    exact hofReal.frequently (Filter.Eventually.of_forall fun t ↦ hreal t).frequently
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eqOn_of_preconnected_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg)
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ z)

private lemma differentiable_eq_zero_of_eq_zero_on_real_ball {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {y₀ r : ℝ} (hr : 0 < r)
    (hreal : ∀ u : ℝ, |u - y₀| < r → f (u : ℂ) = 0) (z : ℂ) : f z = 0 := by
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (y₀ : ℂ), f w = 0 := by
    have htend : Tendsto (fun s : ℝ ↦ ((y₀ + s : ℝ) : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (y₀ : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using ((by fun_prop : Continuous fun s : ℝ ↦
        ((y₀ + s : ℝ) : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      intro heq; have hre := congrArg Complex.re heq; simp only [Complex.ofReal_re] at hre
      exact hs (by linarith)
    refine htend.frequently ?_
    have hev : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), f ((y₀ + s : ℝ) : ℂ) = 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs _
      have hs' : |s| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
      exact hreal (y₀ + s) (by simpa [add_sub_cancel_left] using hs')
    exact hev.frequently
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eqOn_of_preconnected_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_const 0))
    isPreconnected_univ (Set.mem_univ (y₀ : ℂ)) hfreq (Set.mem_univ z)

private lemma linear_coeff_eq_zero_of_cexp_quadratic_eq_one {α₀ α₁ α₂ : ℂ}
    (h : ∀ z : ℂ, Complex.exp (α₀ + α₁ * z + α₂ * z ^ 2) = 1) : α₁ = 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (α₀ + α₁ * z + α₂ * z ^ 2))
      (Complex.exp (α₀ + α₁ * 0 + α₂ * 0 ^ 2) * (α₁ + 2 * α₂ * 0)) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ α₀ + α₁ * z) α₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul α₁).const_add α₀
    have h2 : HasDerivAt (fun z : ℂ ↦ α₂ * z ^ 2) (2 * α₂ * 0) 0 := by
      convert (hasDerivAt_pow 2 (0 : ℂ)).const_mul α₂ using 1; ring
    have h12 : HasDerivAt (fun z : ℂ ↦ α₀ + α₁ * z + α₂ * z ^ 2) (α₁ + 2 * α₂ * 0) 0 := by
      simpa using h1.fun_add h2
    exact h12.cexp
  have hfun : (fun z : ℂ ↦ Complex.exp (α₀ + α₁ * z + α₂ * z ^ 2)) = fun _ ↦ (1 : ℂ) := funext h
  rw [hfun] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero α₀)

private lemma exists_eq_dirac_of_conv_map_neg_eq_dirac_zero
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hconv : ρ ∗ ρ.map (-id) = Measure.dirac 0) : ∃ x : ℝ, ρ = Measure.dirac x := by
  have hneg : (-id : ℝ → ℝ) = Neg.neg := funext fun _ ↦ rfl
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (by fun_prop)
  have h0 := congrArg (fun ν : Measure ℝ ↦ ν ({0} : Set ℝ)ᶜ) hconv
  rw [Measure.conv, Measure.map_apply (by fun_prop) (measurableSet_singleton 0).compl,
    Measure.dirac_apply' _ (measurableSet_singleton 0).compl] at h0
  have h0' : (ρ.prod (ρ.map (-id))) {p : ℝ × ℝ | p.1 + p.2 ≠ 0} = 0 := by
    convert h0 using 2
    · ext p; simp
    · simp
  rw [Measure.prod_apply hmeas] at h0'
  have hlint : ∫⁻ u : ℝ, ρ {u}ᶜ ∂ρ = 0 := by
    refine Eq.trans ?_ h0'
    congr 1 with u
    rw [hneg, Measure.map_apply measurable_neg (hmeas.preimage measurable_prodMk_left)]
    congr 1; ext v
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      ne_eq, not_iff_not]
    constructor <;> intro h <;> linarith
  have hex_atom : ∃ x : ℝ, ρ {x} ≠ 0 := by
    by_contra hall; push Not at hall
    have hcompl_one : ∀ u : ℝ, ρ {u}ᶜ = 1 := fun u ↦ by
      have hsum := measure_add_measure_compl (μ := ρ) (measurableSet_singleton u)
      rwa [hall u, zero_add, measure_univ] at hsum
    simp only [hcompl_one, lintegral_const, measure_univ, mul_one, one_ne_zero] at hlint
  obtain ⟨x, hx_ne⟩ := hex_atom
  have hx_compl : ρ {x}ᶜ = 0 := by
    have hle : ρ {x} * ρ {x}ᶜ ≤ ∫⁻ u : ℝ, ρ {u}ᶜ ∂ρ := by
      calc ρ {x} * ρ {x}ᶜ
        _ = ∫⁻ _ in ({x} : Set ℝ)ᶜ, ρ {x} ∂ρ := by rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ u in ({x} : Set ℝ)ᶜ, ρ {u}ᶜ ∂ρ := by
            refine setLIntegral_mono' (measurableSet_singleton x).compl fun u hu ↦ measure_mono ?_
            intro y hy; simp only [Set.mem_singleton_iff] at hy
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢; subst hy; exact Ne.symm hu
        _ ≤ ∫⁻ u : ℝ, ρ {u}ᶜ ∂ρ := setLIntegral_le_lintegral _ _
    rw [hlint, nonpos_iff_eq_zero, mul_eq_zero] at hle; exact hle.resolve_left hx_ne
  refine ⟨x, ?_⟩; ext s hs
  rw [← measure_inter_add_sdiff s (measurableSet_singleton x),
    measure_mono_null (Set.sdiff_subset_compl s {x}) hx_compl, add_zero, Measure.dirac_apply' _ hs]
  by_cases hxs : x ∈ s
  · have hx_one : ρ {x} = 1 := by
      have hsum := measure_add_measure_compl (μ := ρ) (measurableSet_singleton x)
      rwa [hx_compl, add_zero, measure_univ] at hsum
    rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxs), hx_one,
      Set.indicator_of_mem hxs, Pi.one_apply]
  · rw [Set.inter_singleton_eq_empty.mpr hxs, measure_empty, Set.indicator_of_notMem hxs]

/-- Two-variable Jordan block functional equation (`main.tex:284-287`) for measures on
`WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))`. -/
abbrev TwoVarJordanEq
    (μ₁ μ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : ℝ,
    charFun μ₁ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
      EuclideanSpace.single 0 (u₂ + v₂))) *
    charFun μ₂ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
      EuclideanSpace.single 0 (u₂ + v₁ - v₂))) =
    charFun μ₁ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
      EuclideanSpace.single 0 (u₂ - v₂))) *
    charFun μ₂ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
      EuclideanSpace.single 0 (u₂ - v₁ + v₂)))

private lemma twoVarJordan_symmetrized_second_axis_gaussian
    (μ₁ μ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (heq : TwoVarJordanEq μ₁ μ₂) :
    ∃ σ₁ σ₂ : ℝ≥0, ∀ t : ℝ,
      charFun (μ₁ ∗ μ₁.map (-id)) (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
        Complex.exp (-(σ₁ : ℂ) * (t : ℂ) ^ 2 / 2) ∧
      charFun (μ₂ ∗ μ₂.map (-id)) (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
        Complex.exp (-(σ₂ : ℂ) * (t : ℂ) ^ 2 / 2) := by
  let ρ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₁.map fin2IsoPiLp.symm
  let ρ₂ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₂.map fin2IsoPiLp.symm
  have _ : IsProbabilityMeasure ρ₁ := inferInstance
  have _ : IsProbabilityMeasure ρ₂ := inferInstance
  have hchar_ρ : ∀ (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
      (y : EuclideanSpace ℝ (Fin 2)),
      charFun (μ.map fin2IsoPiLp.symm) y = charFun μ (fin2IsoPiLp y) := fun μ y ↦
    charFun_map_of_inner_eq μ (by fun_prop)
      (fun w z ↦ by rw [← fin2IsoPiLp.inner_map_map, fin2IsoPiLp.apply_symm_apply]) y
  have hheyde_ρ : SatisfiesHeydeEq (jordanNegOneOp 2) ρ₁ ρ₂ := by
    rw [satisfiesHeydeEq_iff]; intro u v; dsimp [ρ₁, ρ₂]
    rw [hchar_ρ, hchar_ρ, hchar_ρ, hchar_ρ]
    have h1 : fin2IsoPiLp (u + v) =
        WithLp.toLp 2 (EuclideanSpace.single 0 (u 0 + v 0),
          EuclideanSpace.single 0 (u 1 + v 1)) := by
      apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
    have h2 : fin2IsoPiLp (u + LinearMap.adjoint (jordanNegOneOp 2) v) =
        WithLp.toLp 2 (EuclideanSpace.single 0 (u 0 - v 0),
          EuclideanSpace.single 0 (u 1 + v 0 - v 1)) := by
      apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;>
        simp [adjoint_jordanNegOneOp_apply, sub_eq_add_neg, add_assoc]
    have h3 : fin2IsoPiLp (u - v) =
        WithLp.toLp 2 (EuclideanSpace.single 0 (u 0 - v 0),
          EuclideanSpace.single 0 (u 1 - v 1)) := by
      apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp [sub_eq_add_neg]
    have h4 : fin2IsoPiLp (u - LinearMap.adjoint (jordanNegOneOp 2) v) =
        WithLp.toLp 2 (EuclideanSpace.single 0 (u 0 + v 0),
          EuclideanSpace.single 0 (u 1 - v 0 + v 1)) := by
      apply WithLp.ofLp_injective 2; ext i <;> fin_cases i
      · simp [adjoint_jordanNegOneOp_apply]
      · simp [adjoint_jordanNegOneOp_apply]; ring
    rw [h1, h2, h3, h4]; exact heq (u 0) (v 0) (u 1) (v 1)
  let ν₁ : Measure (EuclideanSpace ℝ (Fin 2)) := ρ₁ ∗ ρ₁.map (-id)
  let ν₂ : Measure (EuclideanSpace ℝ (Fin 2)) := ρ₂ ∗ ρ₂.map (-id)
  have _ : IsProbabilityMeasure ν₁ := inferInstance
  have _ : IsProbabilityMeasure ν₂ := inferInstance
  have hheyde_ν : SatisfiesHeydeEq (jordanNegOneOp 2) ν₁ ν₂ :=
    satisfiesHeydeEq_symmetrize (jordanNegOneOp 2) ρ₁ ρ₂ hheyde_ρ
  have hν_cf : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ]
      (y : EuclideanSpace ℝ (Fin 2)),
      charFun (ρ ∗ ρ.map (-id)) y = ((‖charFun ρ y‖ ^ 2 : ℝ) : ℂ) := by
    intro ρ _ y
    rw [charFun_conv, charFun_map_neg_eq_star, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hν_re_pos : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ],
      ∃ r : ℝ, 0 < r ∧ ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ < r →
        3 / 4 ≤ (charFun (ρ ∗ ρ.map (-id)) y).re := by
    intro ρ _
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (charFun (ρ ∗ ρ.map (-id)) y).re) :=
      Complex.continuous_re.comp continuous_charFun
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 4)
      (by norm_num)
    refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
    have hd := hr (by simpa [dist_zero_right] using hy)
    rw [Real.dist_eq, abs_lt, charFun_zero_prob] at hd
    norm_num at hd
    linarith
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hν_re_pos ρ₁
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hν_re_pos ρ₂
  let δ : ℝ := min r₁ r₂ / 8
  have hδ_pos : 0 < δ := by positivity
  let P₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.log (charFun ν₁ y).re
  let P₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.log (charFun ν₂ y).re
  have hP_eq : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖u‖ < δ → ‖v‖ < δ →
      P₁ (u + v) + P₂ (u + LinearMap.adjoint (jordanNegOneOp 2) v) -
        P₁ (u - v) - P₂ (u - LinearMap.adjoint (jordanNegOneOp 2) v) = 0 := by
    intro u v hu hv
    have hadj_le : ‖LinearMap.adjoint (jordanNegOneOp 2) v‖ ≤ 3 * ‖v‖ := by
      have hsum : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, hsum]
      simp only [adjoint_jordanNegOneOp_apply, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte,
        Fin.val_one, zero_lt_one, Nat.sub_self, Fin.zero_eta, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v 0 + v 1)]
    have hδr₁ : 8 * δ ≤ r₁ := by dsimp [δ]; linarith [min_le_left r₁ r₂]
    have hδr₂ : 8 * δ ≤ r₂ := by dsimp [δ]; linarith [min_le_right r₁ r₂]
    have h1_pos : 0 < (charFun ν₁ (u + v)).re := by
      linarith [hr₁ (u + v) ((norm_add_le u v).trans_lt (by linarith))]
    have h2_pos : 0 < (charFun ν₂ (u + LinearMap.adjoint (jordanNegOneOp 2) v)).re := by
      linarith [hr₂ (u + LinearMap.adjoint (jordanNegOneOp 2) v)
        ((norm_add_le u _).trans_lt (by linarith))]
    have h3_pos : 0 < (charFun ν₁ (u - v)).re := by
      linarith [hr₁ (u - v) ((norm_sub_le u v).trans_lt (by linarith))]
    have h4_pos : 0 < (charFun ν₂ (u - LinearMap.adjoint (jordanNegOneOp 2) v)).re := by
      linarith [hr₂ (u - LinearMap.adjoint (jordanNegOneOp 2) v)
        ((norm_sub_le u _).trans_lt (by linarith))]
    have hcf_eq := hheyde_ν u v
    have hre_cf : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ]
        (w : EuclideanSpace ℝ (Fin 2)),
        charFun (ρ ∗ ρ.map (-id)) w = ((charFun (ρ ∗ ρ.map (-id)) w).re : ℂ) := fun ρ _ w ↦ by
      rw [hν_cf, Complex.ofReal_re]
    rw [hre_cf ρ₁ (u + v), hre_cf ρ₂ (u + LinearMap.adjoint (jordanNegOneOp 2) v),
      hre_cf ρ₁ (u - v), hre_cf ρ₂ (u - LinearMap.adjoint (jordanNegOneOp 2) v),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at hcf_eq
    have hlog := congrArg Real.log hcf_eq
    rw [Real.log_mul h1_pos.ne' h2_pos.ne', Real.log_mul h3_pos.ne' h4_pos.ne'] at hlog
    dsimp [P₁, P₂]; linarith
  have hsub_inj : Function.Injective
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) -
        LinearMap.adjoint (jordanNegOneOp 2)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro y hy
    rw [LinearMap.mem_ker] at hy; rw [Submodule.mem_bot]
    have hy0 : y 0 - (LinearMap.adjoint (jordanNegOneOp 2) y) 0 = 0 :=
      congrFun (congrArg WithLp.ofLp hy) 0
    have hy1 : y 1 - (LinearMap.adjoint (jordanNegOneOp 2) y) 1 = 0 :=
      congrFun (congrArg WithLp.ofLp hy) 1
    simp only [adjoint_jordanNegOneOp_apply, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte,
      Fin.val_one, zero_lt_one, Nat.sub_self, Fin.zero_eta] at hy0 hy1
    ext i; fin_cases i <;> simp only [PiLp.zero_apply, Fin.zero_eta, Fin.mk_one] <;> linarith
  have hsub_bij : Function.Bijective
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) -
        LinearMap.adjoint (jordanNegOneOp 2)) :=
    ⟨hsub_inj, LinearMap.injective_iff_surjective.mp hsub_inj⟩
  obtain ⟨η, hη_pos, hdiff3⟩ := finDiff_three_eq_zero_on_range_one_add_adjoint (jordanNegOneOp 2)
    (jordanNegOneEquiv 2).bijective hsub_bij hδ_pos hP_eq
  let e2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, t]
  have he2_norm : ∀ t : ℝ, ‖e2 t‖ = |t| := fun t ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e2, sq_abs]
  have he2_mem : ∀ t : ℝ, e2 t ∈ LinearMap.range
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        LinearMap.adjoint (jordanNegOneOp 2)) := fun t ↦
    ⟨WithLp.toLp 2 ![t, 0], by ext i; fin_cases i <;> simp [e2, adjoint_jordanNegOneOp_apply]⟩
  have hgauss_axis : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ],
      (∀ y ∈ LinearMap.range
          ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
            LinearMap.adjoint (jordanNegOneOp 2)),
        ∀ h ∈ LinearMap.range
          ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
            LinearMap.adjoint (jordanNegOneOp 2)),
          ‖y‖ < η → ‖h‖ < η →
            (finDiff h)^[3] (fun w ↦ Real.log (charFun (ρ ∗ ρ.map (-id)) w).re) y = 0) →
      ∃ σ : ℝ≥0, ∀ t : ℝ,
        charFun (ρ ∗ ρ.map (-id)) (e2 t) = Complex.exp (-(σ : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro ρ _ hρ_diff
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hν_re_pos ρ
    let η' : ℝ := min (η / 4) (r₀ / 4)
    have hη'_pos : 0 < η' := by positivity
    let g : ℝ → ℝ := fun t ↦ Real.log (max (charFun (ρ ∗ ρ.map (-id)) (e2 t)).re (1 / 2))
    let e2Lin : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := e2
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [e2]
        map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp [e2] }
    have he2_cont : Continuous e2 := e2Lin.continuous_of_finiteDimensional
    have hg_cont : Continuous g := by
      refine Continuous.log (Continuous.max
        (Complex.continuous_re.comp (continuous_charFun.comp he2_cont)) continuous_const) fun t ↦ ?_
      linarith [le_max_right (charFun (ρ ∗ ρ.map (-id)) (e2 t)).re (1 / 2 : ℝ)]
    have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
      dsimp [g]; have he2_neg : e2 (-t) = -e2 t := by ext i; fin_cases i <;> simp [e2]
      rw [he2_neg, charFun_neg, Complex.conj_re]
    have hg_zero : g 0 = 0 := by
      have he2_0 : e2 0 = 0 := by ext i; fin_cases i <;> simp [e2]
      simp only [g, he2_0, charFun_zero]; norm_num
    have hg_agree : ∀ s : ℝ, |s| < r₀ → g s = Real.log (charFun (ρ ∗ ρ.map (-id)) (e2 s)).re :=
      fun s hs ↦ by dsimp [g]; rw [max_eq_left (by linarith [hr₀ (e2 s) (by rwa [he2_norm])])]
    have hg_diff : ∀ t h : ℝ, |t| < η' → |h| < η' → (finDiff h)^[3] g t = 0 := by
      intro t h ht hh
      have hηr : 4 * η' ≤ r₀ := by dsimp [η']; linarith [min_le_right (η / 4) (r₀ / 4)]
      have hηη : 4 * η' ≤ η := by dsimp [η']; linarith [min_le_left (η / 4) (r₀ / 4)]
      have ht_lt : |t| < r₀ := by linarith
      have ht1_lt : |t + h| < r₀ := (abs_add_le t h).trans_lt (by linarith)
      have ht2_lt : |t + h + h| < r₀ :=
        (abs_add_le (t + h) h).trans_lt (by linarith [abs_add_le t h])
      have ht3_lt : |t + h + h + h| < r₀ :=
        (abs_add_le (t + h + h) h).trans_lt (by linarith [abs_add_le (t + h) h, abs_add_le t h])
      have he2_add : ∀ a b : ℝ, e2 (a + b) = e2 a + e2 b := fun a b ↦ by
        ext i; fin_cases i <;> simp [e2]
      have h3 := hρ_diff (e2 t) (he2_mem t) (e2 h) (he2_mem h)
        (by rw [he2_norm]; linarith) (by rw [he2_norm]; linarith)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        finDiff_apply, ← he2_add] at h3 ⊢
      rw [hg_agree t ht_lt, hg_agree (t + h) ht1_lt, hg_agree (t + h + h) ht2_lt,
        hg_agree (t + h + h + h) ht3_lt]
      exact h3
    obtain ⟨c, hc⟩ :=
      eq_const_mul_sq_of_finDiff_three_eq_zero hg_cont hg_even hg_zero hη'_pos hg_diff
    have hc_nonpos : c ≤ 0 := by
      have hle := hc (η' / 2) (by rw [abs_of_pos (by positivity)])
      have hr_lt : |η' / 2| < r₀ := by
        rw [abs_of_pos (by positivity)]
        have : 4 * η' ≤ r₀ := by dsimp [η']; linarith [min_le_right (η / 4) (r₀ / 4)]
        linarith
      rw [hg_agree (η' / 2) hr_lt] at hle
      have hre_le : (charFun (ρ ∗ ρ.map (-id)) (e2 (η' / 2))).re ≤ 1 :=
        (Complex.re_le_norm _).trans (norm_charFun_le_one _)
      have hre_pos : 0 < (charFun (ρ ∗ ρ.map (-id)) (e2 (η' / 2))).re := by
        linarith [hr₀ (e2 (η' / 2)) (by rwa [he2_norm])]
      have hlog_le := Real.log_nonpos hre_pos.le hre_le
      rw [hle] at hlog_le
      have hsq_pos : 0 < (η' / 2) ^ 2 := by positivity
      nlinarith
    let σ : ℝ≥0 := ⟨-2 * c, by linarith⟩
    let π₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
    have hcf_map : ∀ t : ℝ, charFun ((ρ ∗ ρ.map (-id)).map π₂) t =
        charFun (ρ ∗ ρ.map (-id)) (e2 t) := fun t ↦
      charFun_map_of_inner_eq (ρ ∗ ρ.map (-id)) (by fun_prop)
        (fun w s ↦ by
          simp [π₂, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]) t
    have hmap_eq : (ρ ∗ ρ.map (-id)).map π₂ = gaussianReal 0 σ := by
      refine ProbabilityTheory.eq_gaussianReal_of_charFun_eventuallyEq 0 σ ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Metric.ball 0 (η' / 2), Metric.ball_mem_nhds 0 (by positivity), fun t ht ↦ ?_⟩
      have ht_abs : |t| ≤ η' / 2 := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using (Metric.mem_ball.mp ht).le
      have ht_r0 : |t| < r₀ := by
        have : 4 * η' ≤ r₀ := by dsimp [η']; linarith [min_le_right (η / 4) (r₀ / 4)]
        linarith
      rw [hcf_map, hν_cf]
      have hre_pos : 0 < (charFun (ρ ∗ ρ.map (-id)) (e2 t)).re := by
        linarith [hr₀ (e2 t) (by rwa [he2_norm])]
      have hre_eq : (charFun (ρ ∗ ρ.map (-id)) (e2 t)).re = ‖charFun ρ (e2 t)‖ ^ 2 := by
        rw [hν_cf, Complex.ofReal_re]
      have hlog := hc t ht_abs; rw [hg_agree t ht_r0, hre_eq] at hlog
      have hpos_sq : 0 < ‖charFun ρ (e2 t)‖ ^ 2 := by rw [← hre_eq]; exact hre_pos
      have hexp := congrArg Real.exp hlog
      rw [← Real.exp_log hpos_sq, hexp, Complex.ofReal_exp]; congr 1
      have hσ : (σ : ℝ) = -2 * c := rfl; push_cast; rw [hσ]; push_cast; ring
    refine ⟨σ, fun t ↦ ?_⟩
    rw [← hcf_map t, hmap_eq, charFun_gaussianReal]; simp; ring_nf
  obtain ⟨σ₁, hσ₁⟩ := hgauss_axis ρ₁ fun y hy h hh hy_lt hh_lt ↦ (hdiff3 y hy h hh hy_lt hh_lt).1
  obtain ⟨σ₂, hσ₂⟩ := hgauss_axis ρ₂ fun y hy h hh hy_lt hh_lt ↦ (hdiff3 y hy h hh hy_lt hh_lt).2
  have ht_eq : ∀ t : ℝ,
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single 0 t) =
        fin2IsoPiLp (e2 t) := fun t ↦ by
    apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp [e2]
  refine ⟨σ₁, σ₂, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [ht_eq t, charFun_conv, charFun_map_neg_eq_star, ← hchar_ρ, ← charFun_map_neg_eq_star,
      ← charFun_conv, hσ₁ t]
  · rw [ht_eq t, charFun_conv, charFun_map_neg_eq_star, ← hchar_ρ, ← charFun_map_neg_eq_star,
      ← charFun_conv, hσ₂ t]

private noncomputable def twoVarSlice
    (τ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    (y₁ : ℝ) (z₂ : ℂ) : ℂ :=
  sliceEntireCharFun τ (EuclideanSpace.single 0 y₁) (fun _ : Fin 1 ↦ z₂)

private lemma differentiable_twoVarSlice
    (τ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure τ] {σ : ℝ≥0}
    (hσ : ∀ t : ℝ, charFun τ (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
      Complex.exp (-(σ : ℂ) * (t : ℂ) ^ 2 / 2)) (y₁ : ℝ) :
    Differentiable ℂ (twoVarSlice τ y₁) := by
  have hF0_eq : ∀ s₂ : EuclideanSpace ℝ (Fin 1),
      Complex.exp (-(σ : ℂ) * ((s₂ 0 : ℝ) : ℂ) ^ 2 / 2) = charFun τ (WithLp.toLp 2 (0, s₂)) := by
    intro s₂
    have hs₂ : s₂ = EuclideanSpace.single 0 (s₂ 0) := by ext k; fin_cases k; simp
    rw [hs₂, hσ (s₂ 0)]; simp
  have hF₀_diff :
      Differentiable ℂ (fun w : Fin 1 → ℂ ↦ Complex.exp (-(σ : ℂ) * (w 0) ^ 2 / 2)) := by
    fun_prop
  exact (differentiable_sliceEntireCharFun τ hF₀_diff hF0_eq _).comp
    (differentiable_pi.mpr fun _ ↦ differentiable_id)

private lemma twoVarSlice_ofReal
    (τ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    (y₁ t : ℝ) :
    twoVarSlice τ y₁ (t : ℂ) =
      charFun τ (WithLp.toLp 2 (EuclideanSpace.single 0 y₁, EuclideanSpace.single 0 t)) := by
  dsimp only [twoVarSlice]
  convert sliceEntireCharFun_ofReal τ
    (EuclideanSpace.single 0 y₁) (EuclideanSpace.single 0 t) using 2
  ext k; fin_cases k; simp

private lemma twoVarSlice_zero_eq
    (τ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure τ] {σ : ℝ≥0}
    (hσ : ∀ t : ℝ, charFun τ (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
      Complex.exp (-(σ : ℂ) * (t : ℂ) ^ 2 / 2)) (z : ℂ) :
    twoVarSlice τ 0 z = Complex.exp (-(σ : ℂ) * z ^ 2 / 2) := by
  have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext k; fin_cases k; simp
  have hdiff_rhs : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (-(σ : ℂ) * w ^ 2 / 2)) :=
    (((differentiable_id.pow 2).const_mul (-(σ : ℂ))).div_const (2 : ℂ)).cexp
  refine differentiable_eq_of_eq_ofReal (differentiable_twoVarSlice τ hσ 0) hdiff_rhs
    (fun t ↦ ?_) z
  rw [twoVarSlice_ofReal, h0, hσ t]

private lemma norm_twoVarSlice_le_exp_sq
    (τ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure τ] {σ : ℝ≥0}
    (hσ : ∀ t : ℝ, charFun τ (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
      Complex.exp (-(σ : ℂ) * (t : ℂ) ^ 2 / 2)) (y₁ : ℝ) (z₂ : ℂ) :
    ‖twoVarSlice τ y₁ z₂‖ ≤ 1 * Real.exp (((σ : ℝ) / 2) * ‖z₂‖ ^ 2) := by
  obtain ⟨w, hw, hle⟩ := norm_sliceEntireCharFun_le_zero_slice τ
    (EuclideanSpace.single 0 y₁) (fun _ : Fin 1 ↦ z₂) (fun _ ↦ le_rfl)
  have hw_fun : w = fun _ : Fin 1 ↦ w 0 := by ext k; fin_cases k; rfl
  have h0 : sliceEntireCharFun τ 0 (fun _ : Fin 1 ↦ w 0) =
      Complex.exp (-(σ : ℂ) * (w 0) ^ 2 / 2) := by
    have heq0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext k; fin_cases k; simp
    have h2 := twoVarSlice_zero_eq τ hσ (w 0); dsimp [twoVarSlice] at h2; rwa [heq0] at h2
  dsimp only [twoVarSlice]; rw [hw_fun, h0, Complex.norm_exp] at hle
  rw [one_mul]; refine hle.trans (Real.exp_le_exp.mpr ?_)
  have hre : (-(σ : ℂ) * (w 0) ^ 2 / 2).re = -((σ : ℝ) / 2) * ((w 0).re ^ 2 - (w 0).im ^ 2) := by
    simp [sq, Complex.mul_re, Complex.mul_im]; ring
  have hre_le : (-(σ : ℂ) * (w 0) ^ 2 / 2).re ≤ ((σ : ℝ) / 2) * ‖w 0‖ ^ 2 := by
    rw [hre, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [show (0 : ℝ) ≤ (σ : ℝ) from σ.2, sq_nonneg (w 0).re, sq_nonneg (w 0).im]
  have hw_sq : ‖w 0‖ ^ 2 ≤ ‖z₂‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hw 0)
  exact hre_le.trans (mul_le_mul_of_nonneg_left hw_sq (by positivity))

private lemma twoVarJordan_gaussian_params_eq_zero
    (τ₁ τ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure τ₁] [IsProbabilityMeasure τ₂] (heq : TwoVarJordanEq τ₁ τ₂)
    {σ₁ σ₂ : ℝ≥0}
    (hσ₁ : ∀ t : ℝ, charFun τ₁ (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
      Complex.exp (-(σ₁ : ℂ) * (t : ℂ) ^ 2 / 2))
    (hσ₂ : ∀ t : ℝ, charFun τ₂ (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
      Complex.exp (-(σ₂ : ℂ) * (t : ℂ) ^ 2 / 2)) :
    σ₁ = 0 ∧ σ₂ = 0 := by
  have hΦ_complex : ∀ (u₁ v₁ : ℝ) (u₂ v₂ : ℂ),
      twoVarSlice τ₁ (u₁ + v₁) (u₂ + v₂) *
        twoVarSlice τ₂ (u₁ - v₁) (u₂ + (v₁ : ℂ) - v₂) =
      twoVarSlice τ₁ (u₁ - v₁) (u₂ - v₂) *
        twoVarSlice τ₂ (u₁ + v₁) (u₂ - (v₁ : ℂ) + v₂) := by
    intro u₁ v₁ u₂ v₂
    have hreal_v₂ : ∀ (t₂ : ℝ) (w₂ : ℂ),
        twoVarSlice τ₁ (u₁ + v₁) (w₂ + (t₂ : ℂ)) *
          twoVarSlice τ₂ (u₁ - v₁) (w₂ + (v₁ : ℂ) - (t₂ : ℂ)) =
        twoVarSlice τ₁ (u₁ - v₁) (w₂ - (t₂ : ℂ)) *
          twoVarSlice τ₂ (u₁ + v₁) (w₂ - (v₁ : ℂ) + (t₂ : ℂ)) := by
      intro t₂ w₂
      refine differentiable_eq_of_eq_ofReal
        (((differentiable_twoVarSlice τ₁ hσ₁ (u₁ + v₁)).comp (differentiable_id.add_const _)).mul
          ((differentiable_twoVarSlice τ₂ hσ₂ (u₁ - v₁)).comp
            ((differentiable_id.add_const _).sub_const _)))
        (((differentiable_twoVarSlice τ₁ hσ₁ (u₁ - v₁)).comp (differentiable_id.sub_const _)).mul
          ((differentiable_twoVarSlice τ₂ hσ₂ (u₁ + v₁)).comp
            ((differentiable_id.sub_const _).add_const _)))
        (fun s₂ ↦ ?_) w₂
      simp only [Function.comp_apply, Pi.mul_apply, id_eq]
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, ← Complex.ofReal_add, twoVarSlice_ofReal, twoVarSlice_ofReal,
        twoVarSlice_ofReal, twoVarSlice_ofReal]
      exact heq u₁ v₁ s₂ t₂
    refine differentiable_eq_of_eq_ofReal
      (((differentiable_twoVarSlice τ₁ hσ₁ (u₁ + v₁)).comp (differentiable_id.const_add _)).mul
        ((differentiable_twoVarSlice τ₂ hσ₂ (u₁ - v₁)).comp (differentiable_id.const_sub _)))
      (((differentiable_twoVarSlice τ₁ hσ₁ (u₁ - v₁)).comp (differentiable_id.const_sub _)).mul
        ((differentiable_twoVarSlice τ₂ hσ₂ (u₁ + v₁)).comp (differentiable_id.const_add _)))
      (fun t₂ ↦ hreal_v₂ t₂ u₂) v₂
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ne⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ y₁ : ℝ, |y₁| < δ₀ →
      twoVarSlice τ₁ y₁ 0 ≠ 0 ∧ twoVarSlice τ₂ y₁ 0 ≠ 0 := by
    let emb1 : ℝ →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      { toFun := fun y₁ ↦ WithLp.toLp 2 (EuclideanSpace.single 0 y₁, 0)
        map_add' := fun _ _ ↦ by
          apply WithLp.ofLp_injective 2; ext k <;> fin_cases k <;> simp
        map_smul' := fun _ _ ↦ by
          apply WithLp.ofLp_injective 2; ext k <;> fin_cases k <;> simp }
    have hcont : ∀ (τ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
        [IsProbabilityMeasure τ], Continuous (fun y₁ : ℝ ↦ twoVarSlice τ y₁ 0) := by
      intro τ _
      have hfun : (fun y₁ : ℝ ↦ twoVarSlice τ y₁ 0) = fun y₁ : ℝ ↦ charFun τ (emb1 y₁) := by
        funext y₁
        have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := rfl
        rw [h0, twoVarSlice_ofReal]
        congr 2; ext k <;> fin_cases k <;> simp
      rw [hfun]
      exact continuous_charFun.comp emb1.continuous_of_finiteDimensional
    have h10 : twoVarSlice τ₁ 0 0 = 1 := by simp [twoVarSlice_zero_eq τ₁ hσ₁]
    have h20 : twoVarSlice τ₂ 0 0 = 1 := by simp [twoVarSlice_zero_eq τ₂ hσ₂]
    obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.continuousAt_iff.mp
      ((hcont τ₁).continuousAt (x := 0)) (1 / 2) (by norm_num)
    obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.continuousAt_iff.mp
      ((hcont τ₂).continuousAt (x := 0)) (1 / 2) (by norm_num)
    refine ⟨min d₁ d₂, lt_min hd₁_pos hd₂_pos, fun y₁ hy₁ ↦ ⟨?_, ?_⟩⟩
    · intro hz
      have hd := hd₁ (by simpa [dist_zero_right, Real.norm_eq_abs] using (lt_min_iff.mp hy₁).1)
      rw [hz, h10, dist_zero_left, norm_one] at hd; linarith
    · intro hz
      have hd := hd₂ (by simpa [dist_zero_right, Real.norm_eq_abs] using (lt_min_iff.mp hy₁).2)
      rw [hz, h20, dist_zero_left, norm_one] at hd; linarith
  have hΦ₁_ne : ∀ y₁ : ℝ, |y₁| < δ₀ → ∀ z₂ : ℂ, twoVarSlice τ₁ y₁ z₂ ≠ 0 := by
    intro y₁ hy₁ z₂ hz₂
    let r : ℝ := (δ₀ - |y₁|) / 4
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hex_u₁ : ∃ u₁ : ℝ, |u₁ - y₁| < r ∧
        twoVarSlice τ₂ y₁ (z₂ - (y₁ : ℂ) + (u₁ : ℂ)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hident := differentiable_eq_zero_of_eq_zero_on_real_ball
        ((differentiable_twoVarSlice τ₂ hσ₂ y₁).comp (differentiable_id.const_add _))
        hr_pos hall ((y₁ : ℂ) - z₂)
      dsimp only [Function.comp_apply, id_eq] at hident
      have harg : z₂ - (y₁ : ℂ) + ((y₁ : ℂ) - z₂) = 0 := by ring
      rw [harg] at hident
      exact (hδ₀_ne y₁ hy₁).2 hident
    obtain ⟨u₁, hu₁_near, hu₁_ne⟩ := hex_u₁
    have h2u_lt : ∀ u₁ : ℝ, |u₁ - y₁| < r → |2 * u₁ - y₁| < δ₀ := fun u₁ hu₁ ↦ by
      have hrew : 2 * u₁ - y₁ = y₁ + 2 * (u₁ - y₁) := by ring
      rw [hrew]
      have habs : |2 * (u₁ - y₁)| = 2 * |u₁ - y₁| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le y₁ (2 * (u₁ - y₁)), show 4 * r = δ₀ - |y₁| by dsimp [r]; ring]
    have hvanish : twoVarSlice τ₁ (2 * u₁ - y₁) 0 = 0 := by
      have hc := hΦ_complex u₁ (y₁ - u₁) (z₂ / 2) (z₂ / 2)
      have ha5 : z₂ / 2 - ((y₁ - u₁ : ℝ) : ℂ) + z₂ / 2 = z₂ - (y₁ : ℂ) + (u₁ : ℂ) := by
        push_cast; ring
      rw [add_sub_cancel, add_halves, show u₁ - (y₁ - u₁) = 2 * u₁ - y₁ by ring,
        sub_self, ha5, hz₂, zero_mul] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_right hu₁_ne
    exact (hδ₀_ne (2 * u₁ - y₁) (h2u_lt u₁ hu₁_near)).1 hvanish
  have hΦ₂_ne : ∀ y₁ : ℝ, |y₁| < δ₀ → ∀ z₂ : ℂ, twoVarSlice τ₂ y₁ z₂ ≠ 0 := by
    intro y₁ hy₁ z₂ hz₂
    let r : ℝ := (δ₀ - |y₁|) / 4
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hex_u₁ : ∃ u₁ : ℝ, |u₁ - y₁| < r ∧
        twoVarSlice τ₁ y₁ (z₂ + (y₁ : ℂ) - (u₁ : ℂ)) ≠ 0 := by
      by_contra hall; push Not at hall
      have hident := differentiable_eq_zero_of_eq_zero_on_real_ball
        ((differentiable_twoVarSlice τ₁ hσ₁ y₁).comp (differentiable_id.const_sub _))
        hr_pos hall (z₂ + (y₁ : ℂ))
      dsimp only [Function.comp_apply, id_eq] at hident
      rw [sub_self] at hident
      exact (hδ₀_ne y₁ hy₁).1 hident
    obtain ⟨u₁, hu₁_near, hu₁_ne⟩ := hex_u₁
    have h2u_lt : |2 * u₁ - y₁| < δ₀ := by
      have hrew : 2 * u₁ - y₁ = y₁ + 2 * (u₁ - y₁) := by ring
      rw [hrew]
      have habs : |2 * (u₁ - y₁)| = 2 * |u₁ - y₁| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le y₁ (2 * (u₁ - y₁)), show 4 * r = δ₀ - |y₁| by dsimp [r]; ring]
    have hvanish : twoVarSlice τ₂ (2 * u₁ - y₁) 0 = 0 := by
      let v₁ : ℝ := u₁ - y₁
      let u₂ : ℂ := z₂ / 2
      let v₂ : ℂ := (v₁ : ℂ) - z₂ / 2
      have hc := hΦ_complex u₁ v₁ u₂ v₂
      have ha2 : u₂ + v₂ = (v₁ : ℂ) := by dsimp [u₂, v₂]; ring
      have ha4 : u₂ + (v₁ : ℂ) - v₂ = z₂ := by dsimp [u₂, v₂]; ring
      have ha5 : u₂ - v₂ = z₂ + (y₁ : ℂ) - (u₁ : ℂ) := by dsimp [u₂, v₂, v₁]; push_cast; ring
      have ha6 : u₂ - (v₁ : ℂ) + v₂ = 0 := by dsimp [u₂, v₂]; ring
      rw [show u₁ - v₁ = y₁ by dsimp [v₁]; ring,
        show u₁ + v₁ = 2 * u₁ - y₁ by dsimp [v₁]; ring,
        ha2, ha4, ha5, ha6, hz₂, mul_zero] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left hu₁_ne
    exact (hδ₀_ne (2 * u₁ - y₁) h2u_lt).2 hvanish
  have hσ₂_zero : σ₂ = 0 := by
    let y₁ : ℝ := δ₀ / 2
    have hy₁ : |y₁| < δ₀ := by dsimp [y₁]; rw [abs_of_pos (by positivity)]; linarith
    obtain ⟨c₁, b₁, a₁, hquad₁⟩ :=
      (differentiable_twoVarSlice τ₁ hσ₁ y₁).exists_eq_cexp_quadratic_of_norm_le_exp_sq
        (hΦ₁_ne y₁ hy₁) ⟨1, (σ₁ : ℝ) / 2, norm_twoVarSlice_le_exp_sq τ₁ hσ₁ y₁⟩
    obtain ⟨c₂, b₂, a₂, hquad₂⟩ :=
      (differentiable_twoVarSlice τ₂ hσ₂ y₁).exists_eq_cexp_quadratic_of_norm_le_exp_sq
        (hΦ₂_ne y₁ hy₁) ⟨1, (σ₂ : ℝ) / 2, norm_twoVarSlice_le_exp_sq τ₂ hσ₂ y₁⟩
    let h : ℂ := ((y₁ / 2 : ℝ) : ℂ)
    have hmid : ∀ u₂ v₂ : ℂ,
        Complex.exp
          ((c₁ + b₁ * (u₂ + v₂) + a₁ * (u₂ + v₂) ^ 2 - (σ₂ : ℂ) * (u₂ + h - v₂) ^ 2 / 2) -
            (-(σ₁ : ℂ) * (u₂ - v₂) ^ 2 / 2 + c₂ + b₂ * (u₂ - h + v₂) +
              a₂ * (u₂ - h + v₂) ^ 2)) = 1 := by
      intro u₂ v₂
      have hc := hΦ_complex (y₁ / 2) (y₁ / 2) u₂ v₂
      rw [add_halves y₁, sub_self (y₁ / 2), hquad₁, hquad₂, twoVarSlice_zero_eq τ₁ hσ₁,
        twoVarSlice_zero_eq τ₂ hσ₂, ← Complex.exp_add, ← Complex.exp_add] at hc
      have hmul := congrArg
        (· * Complex.exp (-(-(σ₁ : ℂ) * (u₂ - v₂) ^ 2 / 2 + c₂ + b₂ * (u₂ - h + v₂) +
          a₂ * (u₂ - h + v₂) ^ 2))) hc
      simp only [← Complex.exp_add, ← sub_eq_add_neg] at hmul
      have hrhs :
          Complex.exp
            (-↑↑σ₁ * (u₂ - v₂) ^ 2 / 2 + (c₂ + b₂ * (u₂ - h + v₂) + a₂ * (u₂ - h + v₂) ^ 2) -
              (-↑↑σ₁ * (u₂ - v₂) ^ 2 / 2 + c₂ + b₂ * (u₂ - h + v₂) + a₂ * (u₂ - h + v₂) ^ 2)) =
            1 := by
        have hzero :
            -↑↑σ₁ * (u₂ - v₂) ^ 2 / 2 + (c₂ + b₂ * (u₂ - h + v₂) + a₂ * (u₂ - h + v₂) ^ 2) -
              (-↑↑σ₁ * (u₂ - v₂) ^ 2 / 2 + c₂ + b₂ * (u₂ - h + v₂) + a₂ * (u₂ - h + v₂) ^ 2) =
              0 := by ring
        rw [hzero, Complex.exp_zero]
      rw [hrhs] at hmul
      dsimp only [h] at hmul ⊢
      convert hmul using 2; ring
    have hcoeff_u : b₁ - (σ₂ : ℂ) * h - b₂ + 2 * a₂ * h = 0 :=
      linear_coeff_eq_zero_of_cexp_quadratic_eq_one
        (α₀ := c₁ - (σ₂ : ℂ) * h ^ 2 / 2 - (c₂ + b₂ * (-h) + a₂ * (-h) ^ 2))
        (α₁ := b₁ - (σ₂ : ℂ) * h - b₂ + 2 * a₂ * h)
        (α₂ := a₁ - (σ₂ : ℂ) / 2 + (σ₁ : ℂ) / 2 - a₂)
        (fun z ↦ by convert hmid z 0 using 2; ring)
    have hcoeff_v : b₁ + (σ₂ : ℂ) * h - b₂ + 2 * a₂ * h = 0 :=
      linear_coeff_eq_zero_of_cexp_quadratic_eq_one
        (α₀ := c₁ - (σ₂ : ℂ) * h ^ 2 / 2 - (c₂ + b₂ * (-h) + a₂ * (-h) ^ 2))
        (α₁ := b₁ + (σ₂ : ℂ) * h - b₂ + 2 * a₂ * h)
        (α₂ := a₁ - (σ₂ : ℂ) / 2 + (σ₁ : ℂ) / 2 - a₂)
        (fun z ↦ by convert hmid 0 z using 2; ring)
    have h2σh : 2 * (σ₂ : ℂ) * h = 0 := by linear_combination hcoeff_v - hcoeff_u
    have hh_ne : h ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [h, y₁]; positivity)
    have hσ₂_C : (σ₂ : ℂ) = 0 := by
      have hmul : (σ₂ : ℂ) * (2 * h) = 0 := by linear_combination h2σh
      exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero two_ne_zero hh_ne)
    exact NNReal.coe_eq_zero.mp (Complex.ofReal_eq_zero.mp hσ₂_C)
  have hσ₁_zero : σ₁ = 0 := by
    have hc := heq 0 0 (1 / 2) (1 / 2)
    have h0vec : WithLp.toLp 2 ((EuclideanSpace.single (0 : Fin 1) (0 : ℝ)),
        (EuclideanSpace.single (0 : Fin 1) (0 : ℝ))) = 0 := by
      apply WithLp.ofLp_injective 2; ext i <;> fin_cases i <;> simp
    have h01 : (EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) = 0 := by ext i; fin_cases i; simp
    rw [zero_add, sub_zero, add_halves, sub_self, show (1 / 2 : ℝ) + 0 - 1 / 2 = 0 by ring,
      show (1 / 2 : ℝ) - 0 + 1 / 2 = 1 by ring, h0vec, h01, charFun_zero_prob,
      charFun_zero_prob, mul_one, one_mul, hσ₁ 1, hσ₂ 1, hσ₂_zero] at hc
    simp only [Complex.ofReal_one, one_pow, mul_one, NNReal.coe_zero, Complex.ofReal_zero, neg_zero,
      zero_div, Complex.exp_zero] at hc
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hc
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at hnorm
    have hre : (-(σ₁ : ℂ) / 2).re = -(σ₁ : ℝ) / 2 := by simp
    rw [hre] at hnorm; ext; simp only [NNReal.coe_zero]; linarith
  exact ⟨hσ₁_zero, hσ₂_zero⟩

private lemma twoVarJordan_symmetrized_second_axis_eq_one
    (μ₁ μ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (heq : TwoVarJordanEq μ₁ μ₂) :
    ∀ y₂ : ℝ,
      charFun (μ₁ ∗ μ₁.map (-id)) (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) = 1 ∧
      charFun (μ₂ ∗ μ₂.map (-id)) (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) = 1 := by
  obtain ⟨σ₁, σ₂, hσ⟩ := twoVarJordan_symmetrized_second_axis_gaussian μ₁ μ₂ heq
  have hconv_neg :
      ∀ (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
        [IsProbabilityMeasure μ] (w),
        charFun (μ ∗ μ.map (-id)) w = charFun μ w * starRingEnd ℂ (charFun μ w) :=
    fun μ _ w ↦ by rw [charFun_conv, charFun_map_neg_eq_star]
  have hτ_symm_heq : TwoVarJordanEq (μ₁ ∗ μ₁.map (-id)) (μ₂ ∗ μ₂.map (-id)) := by
    intro u₁ v₁ u₂ v₂
    simp only [hconv_neg]
    let a1 := charFun μ₁ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
      EuclideanSpace.single 0 (u₂ + v₂)))
    let a2 := charFun μ₂ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
      EuclideanSpace.single 0 (u₂ + v₁ - v₂)))
    let b1 := charFun μ₁ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ - v₁),
      EuclideanSpace.single 0 (u₂ - v₂)))
    let b2 := charFun μ₂ (WithLp.toLp 2 (EuclideanSpace.single 0 (u₁ + v₁),
      EuclideanSpace.single 0 (u₂ - v₁ + v₂)))
    have h0 : a1 * a2 = b1 * b2 := heq u₁ v₁ u₂ v₂
    have hconj : starRingEnd ℂ a1 * starRingEnd ℂ a2 = starRingEnd ℂ b1 * starRingEnd ℂ b2 := by
      simpa [map_mul] using congrArg (starRingEnd ℂ) h0
    calc (a1 * starRingEnd ℂ a1) * (a2 * starRingEnd ℂ a2)
      _ = (a1 * a2) * (starRingEnd ℂ a1 * starRingEnd ℂ a2) := by ring
      _ = (b1 * b2) * (starRingEnd ℂ b1 * starRingEnd ℂ b2) := by rw [h0, hconj]
      _ = (b1 * starRingEnd ℂ b1) * (b2 * starRingEnd ℂ b2) := by ring
  have hgeneral :
      ∀ (τ₁ τ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
        [IsProbabilityMeasure τ₁] [IsProbabilityMeasure τ₂],
        TwoVarJordanEq τ₁ τ₂ →
        (∀ t : ℝ, charFun τ₁ (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
          Complex.exp (-(σ₁ : ℂ) * (t : ℂ) ^ 2 / 2)) →
        (∀ t : ℝ, charFun τ₂ (WithLp.toLp 2 (0, EuclideanSpace.single 0 t)) =
          Complex.exp (-(σ₂ : ℂ) * (t : ℂ) ^ 2 / 2)) →
        σ₁ = 0 ∧ σ₂ = 0 :=
    fun τ₁ τ₂ _ _ h1 h2 h3 ↦ twoVarJordan_gaussian_params_eq_zero τ₁ τ₂ h1 h2 h3
  obtain ⟨hσ₁_zero, hσ₂_zero⟩ :=
    hgeneral (μ₁ ∗ μ₁.map (-id)) (μ₂ ∗ μ₂.map (-id)) hτ_symm_heq
      (fun t ↦ (hσ t).1) (fun t ↦ (hσ t).2)
  exact fun y₂ ↦ ⟨by rw [(hσ y₂).1, hσ₁_zero]; norm_num, by rw [(hσ y₂).2, hσ₂_zero]; norm_num⟩

private lemma twoVarJordan_eval_zero_zero_half
    (μ₁ μ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (heq : TwoVarJordanEq μ₁ μ₂)
    (y₂ : ℝ) :
    charFun μ₁ (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) =
      charFun μ₂ (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 0 := by
    ext i; fin_cases i; simp
  have ha1 : EuclideanSpace.single (0 : Fin 1) (y₂ / 2 + y₂ / 2) = EuclideanSpace.single 0 y₂ := by
    rw [add_halves]
  have ha2 : EuclideanSpace.single (0 : Fin 1) (y₂ / 2 + 0 - y₂ / 2) = 0 := by
    rw [add_zero, sub_self, ← h0]
  have ha3 : EuclideanSpace.single (0 : Fin 1) (y₂ / 2 - y₂ / 2) = 0 := by
    rw [sub_self, ← h0]
  have ha4 : EuclideanSpace.single (0 : Fin 1) (y₂ / 2 - 0 + y₂ / 2) =
      EuclideanSpace.single 0 y₂ := by
    rw [sub_zero, add_halves]
  have hc := heq 0 0 (y₂ / 2) (y₂ / 2)
  rw [add_zero, sub_zero, ← h0, ha1, ha2, ha3, ha4] at hc
  have h0_pair :
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) = 0 :=
    congrArg (WithLp.toLp 2) Prod.mk_zero_zero
  rw [h0_pair, charFun_zero_prob, charFun_zero_prob, mul_one, one_mul] at hc
  exact hc

private noncomputable def projSecondFin1
    (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) : ℝ :=
  (WithLp.ofLp w).2 0

private lemma measurable_projSecondFin1 : Measurable projSecondFin1 :=
  ((continuous_apply 0).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_snd.comp
        (WithLp.prod_continuous_ofLp 2
          (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))))).measurable

private lemma charFun_map_projSecondFin1
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    (y₂ : ℝ) :
    charFun (μ.map projSecondFin1) y₂ =
      charFun μ (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) := by
  rw [charFun_apply, integral_map measurable_projSecondFin1.aemeasurable (by fun_prop),
    charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [WithLp.prod_inner_apply, inner_zero_right, zero_add, EuclideanSpace.inner_single_right]
  simp only [projSecondFin1, RCLike.inner_apply, conj_trivial]

private lemma twoVarJordan_axis_exp_of_symm_one
    (μ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure μ]
    (h1 : ∀ y₂ : ℝ,
      charFun (μ ∗ μ.map (-id)) (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) = 1) :
    ∃ x : ℝ, ∀ y₂ : ℝ,
      charFun μ (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) =
        Complex.exp ((x : ℂ) * (y₂ : ℂ) * I) := by
  have _ : IsProbabilityMeasure (μ.map projSecondFin1) := inferInstance
  have hconv0 :
      (μ.map projSecondFin1) ∗ (μ.map projSecondFin1).map (-id) = Measure.dirac 0 := by
    apply Measure.ext_of_charFun; ext y₂
    rw [charFun_conv, charFun_map_neg_eq_star, charFun_map_projSecondFin1, charFun_dirac]
    have h1' := h1 y₂
    rw [charFun_conv, charFun_map_neg_eq_star] at h1'
    rw [h1', inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  obtain ⟨x, hx⟩ := exists_eq_dirac_of_conv_map_neg_eq_dirac_zero (μ.map projSecondFin1) hconv0
  refine ⟨x, fun y₂ ↦ ?_⟩
  rw [← charFun_map_projSecondFin1, hx, charFun_dirac]; simp only [RCLike.inner_apply, conj_trivial]
  congr 1; push_cast; ring

/-- **Step 2 of Lemma 2.5 (`lem13`, `main.tex:276-316`).** Every pair of probability measures
solving `TwoVarJordanEq` restricts along the second axis to pure imaginary exponentials
`y₂ ↦ exp(i x y₂)` for a common real parameter `x : ℝ`. -/
theorem twoVarJordan_charFun_second_axis
    (μ₁ μ₂ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (heq : TwoVarJordanEq μ₁ μ₂) :
    ∃ x : ℝ, ∀ y₂ : ℝ,
      charFun μ₁ (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) =
        Complex.exp ((x : ℂ) * (y₂ : ℂ) * I) ∧
      charFun μ₂ (WithLp.toLp 2 (0, EuclideanSpace.single 0 y₂)) =
        Complex.exp ((x : ℂ) * (y₂ : ℂ) * I) := by
  have hsymm1 := twoVarJordan_symmetrized_second_axis_eq_one μ₁ μ₂ heq
  obtain ⟨x₁, hcf₁⟩ := twoVarJordan_axis_exp_of_symm_one μ₁ fun y₂ ↦ (hsymm1 y₂).1
  obtain ⟨x₂, hcf₂⟩ := twoVarJordan_axis_exp_of_symm_one μ₂ fun y₂ ↦ (hsymm1 y₂).2
  have hx_eq : x₁ = x₂ := by
    let y₂ : ℝ := 1 / (|x₁ - x₂| + 1)
    have hy₂_pos : 0 < y₂ := by dsimp [y₂]; positivity
    have hy₂_lt : |x₁ - x₂| * y₂ < 1 := by
      dsimp [y₂]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have hc := twoVarJordan_eval_zero_zero_half μ₁ μ₂ heq y₂
    rw [hcf₁ y₂, hcf₂ y₂] at hc
    have hexp1 : Complex.exp (((x₁ - x₂) * y₂ : ℝ) * I) = 1 := by
      have hmul := congrArg (· * Complex.exp (-((x₂ : ℂ) * (y₂ : ℂ) * I))) hc
      simp only [← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hmul
      convert hmul using 2; push_cast; ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hk_real : (x₁ - x₂) * y₂ = (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    have hk_zero : k = 0 := by
      by_contra hkne
      have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have habs_eq : |(x₁ - x₂) * y₂| = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [abs_mul, abs_of_pos hy₂_pos] at habs_eq
      nlinarith
    rw [hk_zero, Int.cast_zero, zero_mul] at hk_real
    linarith [(mul_eq_zero.mp hk_real).resolve_right hy₂_pos.ne']
  refine ⟨x₁, fun y₂ ↦ ⟨hcf₁ y₂, ?_⟩⟩
  rw [hx_eq]; exact hcf₂ y₂

end TwoVariableEquation

end Papers.arxiv_2307_01132
