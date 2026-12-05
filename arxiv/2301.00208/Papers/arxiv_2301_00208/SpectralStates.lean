module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Mathieu, Francois Schulz,
   "Invertibility preserving mappings onto finite $C^*$-algebras", arXiv:2301.00208,
   https://arxiv.org/abs/2301.00208v1, DOI: https://doi.org/10.4064/sm230101-27-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
public import PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.StrictComparison
public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.Normed.Algebra.Jacobson

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Finite $C^*$-Algebras, Spectral States, Numerical Ranges, and Radical Preliminaries

This module formalizes under standard Lean axioms the algebraic, order-theoretic, convex, and
spectral preliminaries for invertibility-preserving linear mappings onto finite $C^*$-algebras.

## Main declarations

* `IsFiniteCStarAlgebra`, `IsFiniteCStarAlgebra.isProjectionFinite`,
  `isFaithful_of_isSimpleCStarAlgebra`
* `exists_unital_tracial_faithful_linearMap_not_pos_complex_prod`,
  `exists_unital_tracial_faithful_linearMap_not_pos_not_continuous_bcf_nat`,
  `exists_positiveLinearMap_of_unital_faithful_im_star_mul_self_eq_zero`,
  `pos_of_norm_eq_one_and_map_one`
* `spectralStates`, `numericalRange`, `exists_unit_conj_norm_lt_of_spectralRadius_lt`,
  `sInf_norm_unit_conj_eq_spectralRadius`, `convexHull_spectrum_eq_iInter_numericalRange`,
  `map_mul_comm_of_mem_spectralStates`, `apply_mem_convexHull_spectrum_of_mem_spectralStates`,
  `toWeakDual_mem_spectralStates_of_isTracialState`
* `IsSpectrumPreserving`, `IsSpectralIsometry`, `jacobson_eq_bot_of_cstarAlgebra`,
  `mem_jacobson_of_forall_spectrum_add_subset`,
  `IsSpectrumPreserving.injective_of_jacobson_eq_bot`,
  `IsSpectrumPreserving.map_one_of_surjective`, `principalComponent`,
  `principalComponent_eq_prod_exp`, `exponentialSpectrum`

## Source correspondence

* Section 1 (, lines 79–91): spectrum-preserving mappings, Zemánek's radical
  characterization, Jordan isomorphisms.
* Section 2 (, lines 115–130): finite $C^*$-algebras, states $S$, spectral
  states $Sp$, Bonsall–Duncan traciality and convex-hull inclusion, algebra numerical range $V(a)$,
  and the Berberian–Hildebrandt identity
  $\mathrm{co}\,\sigma(a) = \bigcap_{b \in G(A)} V(b a b^{-1})$.
* Section 4 (, lines 296–303, 316, 321–332, 339–340): unitality and
  injectivity of surjective spectrum-preserving maps onto semisimple Banach algebras, faithfulness
  of tracial states on simple $C^*$-algebras, Remark  relating finite
  $C^*$-algebras to Murray–von Neumann finiteness of $1$, the principal component $G_1(B)$ and
  exponential spectrum $\sigma_\varepsilon(x)$, and spectral isometries.

## Formalization Notes

* Section 2, lines 115–118 (`arXiv:2301.00208v1`): the preliminary prose defines a faithful tracial
  state on a unital $C^*$-algebra $A$ as a linear functional $\tau$ satisfying
  $\tau(1) = 1 = \|1\|$, $\tau(a b) = \tau(b a)$, and $\tau(a^* a) = 0 \Rightarrow a = 0$, and
  asserts that such a functional is necessarily positive and bounded. Without either $\|\tau\| = 1$
  (part of the standard definition of a state in lines 119–120) or real-valuedness on positive
  squares $\mathrm{Im}\,\tau(a^* a) = 0$, complex-valued combinations fail positivity already on
  $\mathbb{C} \times \mathbb{C}$
  (`exists_unital_tracial_faithful_linearMap_not_pos_complex_prod`) and fail both positivity and
  continuity on $\ell^\infty(\mathbb{N}, \mathbb{C})$
  (`exists_unital_tracial_faithful_linearMap_not_pos_not_continuous_bcf_nat`). Both sharp repaired
  characterizations are proved in
  `exists_positiveLinearMap_of_unital_faithful_im_star_mul_self_eq_zero` and
  `pos_of_norm_eq_one_and_map_one`, and `IsFiniteCStarAlgebra` uses the canonical positive tracial
  state predicate `PositiveLinearMap.IsTracialState`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ComplexOrder ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2301_00208

/-! ### 1. Finite $C^*$-Algebras, Projection-Finiteness, and Simple $C^*$-Algebras -/

section FiniteCStarAlgebra

/-- A unital $C^*$-algebra $A$ is *finite* (in the tracial sense) if it admits a faithful tracial
state $\tau : A \to_{\mathrm{p}} \mathbb{C}$. -/
def IsFiniteCStarAlgebra (A : Type*) [CStarAlgebra A] [PartialOrder A] : Prop :=
  ∃ τ : A →ₚ[ℂ] ℂ, τ.IsTracialState ∧ τ.IsFaithful

/-- Definitional unfolding of `IsFiniteCStarAlgebra`. -/
theorem isFiniteCStarAlgebra_def (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    IsFiniteCStarAlgebra A = ∃ τ : A →ₚ[ℂ] ℂ, τ.IsTracialState ∧ τ.IsFaithful := rfl

/-- Characterization of `IsFiniteCStarAlgebra` via existence of a faithful tracial state. -/
@[simp, grind =]
theorem isFiniteCStarAlgebra_iff (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    IsFiniteCStarAlgebra A ↔ ∃ τ : A →ₚ[ℂ] ℂ, τ.IsTracialState ∧ τ.IsFaithful := Iff.rfl

/-- Any unital $\mathbb{C}$-semiring admitting a tracial state is nontrivial. -/
theorem nontrivial_of_isTracialState {A : Type*} [Semiring A] [PartialOrder A] [Module ℂ A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) : Nontrivial A :=
  ⟨⟨1, 0, fun h10 ↦ one_ne_zero (hτ.map_one.symm.trans ((congrArg τ h10).trans (map_zero τ)))⟩⟩

/-- Every finite unital $C^*$-algebra is nontrivial. -/
theorem IsFiniteCStarAlgebra.nontrivial {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (hA : IsFiniteCStarAlgebra A) : Nontrivial A :=
  let ⟨_, hτ, _⟩ := hA; nontrivial_of_isTracialState hτ

/-- Every unital $C^*$-algebra admitting a faithful tracial state is projection-finite: the
identity $1_A$ has no proper Murray–von Neumann equivalent subprojection. -/
theorem IsFiniteCStarAlgebra.isProjectionFinite {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hA : IsFiniteCStarAlgebra A) :
    StarProjection.IsProjectionFinite A :=
  let ⟨_, htr, hfaith⟩ := hA; (htr.isStablyFinite_of_isFaithful hfaith).isProjectionFinite

/-- $\mathbb{C}$ is a finite $C^*$-algebra, witnessed by the identity state. -/
theorem isFiniteCStarAlgebra_complex : IsFiniteCStarAlgebra ℂ :=
  ⟨PositiveLinearMap.id ℂ ℂ, ⟨rfl, fun x y ↦ mul_comm x y⟩, fun _ hz ↦
    (mul_eq_zero.mp hz).elim star_eq_zero.mp id⟩

/-- A binary product $A \times B$ of finite unital $C^*$-algebras is finite, witnessed by the
midpoint tracial state $\frac{1}{2}(\tau_1 \circ \mathrm{fst} + \tau_2 \circ \mathrm{snd})$. -/
theorem isFiniteCStarAlgebra_prod {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsFiniteCStarAlgebra A) (hB : IsFiniteCStarAlgebra B) :
    IsFiniteCStarAlgebra (A × B) := by
  obtain ⟨τ₁, htr₁, hf₁⟩ := hA
  obtain ⟨τ₂, htr₂, hf₂⟩ := hB
  have hc_pos : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  let τ : (A × B) →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    (((2⁻¹ : ℝ) : ℂ) • (τ₁.toLinearMap.comp (LinearMap.fst ℂ A B) +
      τ₂.toLinearMap.comp (LinearMap.snd ℂ A B)))
    fun p hp ↦ mul_nonneg hc_pos (add_nonneg (τ₁.map_nonneg hp.1) (τ₂.map_nonneg hp.2))
  refine ⟨τ, ⟨by
    change ((2⁻¹ : ℝ) : ℂ) * (τ₁ 1 + τ₂ 1) = 1
    rw [htr₁.map_one, htr₂.map_one]; push_cast; norm_num,
    fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩
  · change ((2⁻¹ : ℝ) : ℂ) * (τ₁ (x.1 * y.1) + τ₂ (x.2 * y.2)) =
      ((2⁻¹ : ℝ) : ℂ) * (τ₁ (y.1 * x.1) + τ₂ (y.2 * x.2))
    rw [htr₁.map_mul_comm, htr₂.map_mul_comm]
  · change ((2⁻¹ : ℝ) : ℂ) * (τ₁ (star x.1 * x.1) + τ₂ (star x.2 * x.2)) = 0 at hx
    have hsum : τ₁ (star x.1 * x.1) + τ₂ (star x.2 * x.2) = 0 :=
      (mul_eq_zero.mp hx).resolve_left (by push_cast; norm_num)
    obtain ⟨h1_re, h1_im⟩ := Complex.nonneg_iff.mp (τ₁.map_nonneg (star_mul_self_nonneg x.1))
    obtain ⟨h2_re, h2_im⟩ := Complex.nonneg_iff.mp (τ₂.map_nonneg (star_mul_self_nonneg x.2))
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.zero_re] at hre
    have hr1 : (τ₁ (star x.1 * x.1)).re = (0 : ℂ).re := by simp only [Complex.zero_re]; linarith
    have hr2 : (τ₂ (star x.2 * x.2)).re = (0 : ℂ).re := by simp only [Complex.zero_re]; linarith
    exact Prod.ext (hf₁ x.1 (Complex.ext hr1 h1_im.symm))
      (hf₂ x.2 (Complex.ext hr2 h2_im.symm))

/-- Every matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ with $k \ge 1$ (`[NeZero k]`) is finite,
witnessed by `CStarMatrix.normalizedTrace k`. -/
theorem isFiniteCStarAlgebra_cstarMatrix (k : ℕ) [NeZero k] :
    IsFiniteCStarAlgebra (CStarMatrix (Fin k) (Fin k) ℂ) :=
  ⟨CStarMatrix.normalizedTrace k, CStarMatrix.isTracialState_and_isFaithful_normalizedTrace k⟩

/-- The algebra $\mathcal{B}(\ell^2(\mathbb{N}))$ of bounded linear operators on
$\ell^2(\mathbb{N})$ is not a finite $C^*$-algebra. -/
theorem not_isFiniteCStarAlgebra_lp_l2 :
    ¬ IsFiniteCStarAlgebra (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun ⟨_, htr, hfaith⟩ ↦
    StarProjection.k0Unit_lp_l2_eq_zero.2.1 (htr.isStablyFinite_of_isFaithful hfaith)

private lemma map_star_mul_eq_zero_of_map_star_mul_self_eq_zero {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) {x : A} (hx : τ (star x * x) = 0) (y : A) :
    τ (star x * y) = 0 := by
  have hle := PositiveLinearMap.norm_map_star_mul_le τ x y
  rw [hx, norm_zero, Real.sqrt_zero, zero_mul] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Every tracial state on a simple unital $C^*$-algebra is faithful. -/
theorem isFaithful_of_isSimpleCStarAlgebra {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hS : CStarAlgebra.IsSimpleCStarAlgebra A)
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) : τ.IsFaithful := by
  let S₀ : Set A := {x : A | τ (star x * x) = 0}
  have h0 : (0 : A) ∈ S₀ := by simp [S₀]
  have hadd : ∀ {x y : A}, x ∈ S₀ → y ∈ S₀ → x + y ∈ S₀ := fun {x y} hx hy ↦ by
    have hx0 : τ (star x * x) = 0 := hx
    have hy0 : τ (star y * y) = 0 := hy
    have hxy := map_star_mul_eq_zero_of_map_star_mul_self_eq_zero τ hx0 y
    have hyx := map_star_mul_eq_zero_of_map_star_mul_self_eq_zero τ hy0 x
    change τ (star (x + y) * (x + y)) = 0
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hx0, hy0, hxy, hyx]; simp
  have hneg : ∀ {x : A}, x ∈ S₀ → -x ∈ S₀ := fun {x} hx ↦ by
    have hx0 : τ (star x * x) = 0 := hx
    change τ (star (-x) * (-x)) = 0
    simpa using hx0
  have hleft : ∀ (a : A) {x : A}, x ∈ S₀ → a * x ∈ S₀ := fun a {x} hx ↦ by
    have hx0 : τ (star x * x) = 0 := hx
    change τ (star (a * x) * (a * x)) = 0
    have hconj : star (a * x) * (a * x) ≤ ‖star a * a‖ • (star x * x) := by
      simpa [star_mul, mul_assoc] using
        CStarAlgebra.star_left_conjugate_le_norm_smul x (star a * a)
    refine le_antisymm ?_ (τ.map_nonneg (star_mul_self_nonneg _))
    calc τ (star (a * x) * (a * x))
        ≤ τ (‖star a * a‖ • (star x * x)) := OrderHomClass.mono τ hconj
      _ = 0 := by rw [← Complex.coe_smul, map_smul, smul_eq_mul, hx0, mul_zero]
  have hright : ∀ {x : A} (a : A), x ∈ S₀ → x * a ∈ S₀ := fun {x} a hx ↦ by
    change τ (star (x * a) * (x * a)) = 0
    have htr_eq : τ (star (x * a) * (x * a)) = τ (star (a * star a) * (star x * x)) := by
      calc τ (star (x * a) * (x * a))
          = τ ((star a * (star x * x)) * a) := by simp [star_mul, mul_assoc]
        _ = τ (a * (star a * (star x * x))) := hτ.map_mul_comm _ a
        _ = τ (star (a * star a) * (star x * x)) := by simp [star_mul, mul_assoc]
    rw [htr_eq]
    have hxx : τ (star (star x * x) * (star x * x)) = 0 := by
      have h1 : star x * x ∈ S₀ := hleft (star x) hx
      simpa [S₀, mul_assoc] using h1
    have hcs := map_star_mul_eq_zero_of_map_star_mul_self_eq_zero τ hxx (a * star a)
    simpa [← map_star τ, star_mul] using congrArg star hcs
  let N : TwoSidedIdeal A :=
    TwoSidedIdeal.mk' S₀ h0 hadd hneg (fun {a x} hx ↦ hleft a hx) (fun {x a} hx ↦ hright a hx)
  have hN_mem (x : A) : x ∈ N ↔ x ∈ S₀ :=
    TwoSidedIdeal.mem_mk' S₀ h0 hadd hneg (fun {a y} hy ↦ hleft a hy)
      (fun {y a} hy ↦ hright a hy) x
  have hN_closed : IsClosed (N : Set A) := by
    rw [Set.ext hN_mem]
    let τL : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass τ
    exact isClosed_eq (τL.continuous.comp (continuous_star.mul continuous_id)) continuous_const
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : A) ∈ N := by rw [htop]; trivial
    have h10 : τ (star (1 : A) * 1) = 0 := (hN_mem 1).mp h1
    rw [star_one, one_mul, hτ.map_one] at h10
    exact one_ne_zero h10
  have hN_bot : N = ⊥ := (hS.2 N hN_closed).resolve_right hN_ne_top
  intro x hx
  have hxN : x ∈ N := (hN_mem x).mpr hx
  rwa [hN_bot, TwoSidedIdeal.mem_bot] at hxN

end FiniteCStarAlgebra

/-! ### 2. Section 2 Discrepancy Counterexamples and Sharp Repaired Characterizations -/

section DiscrepancyAndRepairs

/-- On $A = \mathbb{C} \times \mathbb{C}$, the $\mathbb{C}$-linear functional
$\tau(z, w) = (1 - i) z + i w$ satisfies $\tau(1) = 1 = \|1\|$, $\tau(a b) = \tau(b a)$, and
$\tau(a^* a) = 0 \Rightarrow a = 0$, yet fails positivity on $(0, 1) \ge 0$. -/
theorem exists_unital_tracial_faithful_linearMap_not_pos_complex_prod :
    ∃ τ : (ℂ × ℂ) →ₗ[ℂ] ℂ,
      τ 1 = 1 ∧ ‖(1 : ℂ × ℂ)‖ = 1 ∧
      (∀ a b : ℂ × ℂ, τ (a * b) = τ (b * a)) ∧
      (∀ a : ℂ × ℂ, τ (star a * a) = 0 → a = 0) ∧
      ∃ a : ℂ × ℂ, 0 ≤ a ∧ ¬ (0 ≤ τ a) := by
  let τ : (ℂ × ℂ) →ₗ[ℂ] ℂ :=
    (1 - Complex.I) • LinearMap.fst ℂ ℂ ℂ + Complex.I • LinearMap.snd ℂ ℂ ℂ
  refine ⟨τ, by change (1 - Complex.I) * 1 + Complex.I * 1 = 1; ring, norm_one,
    fun a b ↦ by rw [mul_comm], ?_, (0, 1), ⟨le_rfl, zero_le_one⟩, fun hle ↦ ?_⟩
  · rintro ⟨z, w⟩ h0
    change (1 - Complex.I) * (star z * z) + Complex.I * (star w * w) = 0 at h0
    have hz : star z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hw : star w * w = (Complex.normSq w : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hz, hw] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re,
      Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.I_im, Complex.ofReal_im,
      Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
    exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
      (Complex.normSq_eq_zero.mp (by linarith))
  · have him := (Complex.nonneg_iff.mp hle).2
    change (0 : ℝ) = ((1 - Complex.I) * 0 + Complex.I * 1).im at him
    simp at him

/-- Pointwise partial order on `BoundedContinuousFunction ℕ ℂ` induced by `ComplexOrder`, placed
inside the paper namespace for the infinite-dimensional Section 2 counterexample. -/
instance instPartialOrderBoundedContinuousFunctionNatComplex :
    PartialOrder (BoundedContinuousFunction ℕ ℂ) :=
  PartialOrder.lift (fun f : BoundedContinuousFunction ℕ ℂ ↦ (f : ℕ → ℂ)) DFunLike.coe_injective

/-- Pointwise `StarOrderedRing` instance on `BoundedContinuousFunction ℕ ℂ`. -/
instance instStarOrderedRingBoundedContinuousFunctionNatComplex :
    StarOrderedRing (BoundedContinuousFunction ℕ ℂ) where
  le_iff f g := by
    constructor
    · intro hfg
      let s : BoundedContinuousFunction ℕ ℂ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun n ↦ ((Real.sqrt ((g - f) n).re : ℝ) : ℂ)) continuous_of_discreteTopology
          (Real.sqrt ‖g - f‖) fun n ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_sqrt
              ((Complex.re_le_norm ((g - f) n)).trans ((g - f).norm_coe_le_norm n))
      refine ⟨star s * s, AddSubmonoid.subset_closure ⟨s, rfl⟩, ?_⟩
      ext n
      have hpt : 0 ≤ (g - f) n := sub_nonneg.mpr (hfg n)
      obtain ⟨hr_nonneg, hi_zero⟩ := Complex.nonneg_iff.mp hpt
      have hsq : (star s * s) n = (g - f) n := by
        change star ((Real.sqrt ((g - f) n).re : ℝ) : ℂ) *
          ((Real.sqrt ((g - f) n).re : ℝ) : ℂ) = (g - f) n
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hr_nonneg]
        exact Complex.ext (by simp) (by simpa using hi_zero)
      calc g n = f n + (g - f) n := (add_sub_cancel (f n) (g n)).symm
        _ = (f + star s * s) n := by rw [add_apply, hsq]
    · rintro ⟨p, hp, rfl⟩ n
      refine le_add_of_nonneg_right ?_
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hx => rcases hx with ⟨s, rfl⟩; exact star_mul_self_nonneg (s n)
      | zero => exact le_rfl
      | add _ _ _ _ ihx ihy => exact add_nonneg ihx ihy

private def bcfIndicatorReal (k : ℕ) : BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun n ↦ if n = k then 1 else 0)
    continuous_of_discreteTopology 1 fun _ ↦ by split_ifs <;> norm_num

private def bcfOfRealLinear :
    BoundedContinuousFunction ℕ ℝ →ₗ[ℝ] BoundedContinuousFunction ℕ ℂ where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup (fun n ↦ (f n : ℂ))
    continuous_of_discreteTopology ‖f‖ fun n ↦ by
      simpa [Complex.norm_real] using f.norm_coe_le_norm n
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def bcfReCLM : BoundedContinuousFunction ℕ ℂ →L[ℝ] BoundedContinuousFunction ℕ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup (fun n ↦ (f n).re)
        continuous_of_discreteTopology ‖f‖ fun n ↦
          (Complex.abs_re_le_norm (f n)).trans (f.norm_coe_le_norm n)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 fun f ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun n ↦
        (Complex.abs_re_le_norm (f n)).trans (f.norm_coe_le_norm n)

@[simp]
private lemma bcfReCLM_apply (f : BoundedContinuousFunction ℕ ℂ) (n : ℕ) :
    bcfReCLM f n = (f n).re := rfl

private def bcfImCLM : BoundedContinuousFunction ℕ ℂ →L[ℝ] BoundedContinuousFunction ℕ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup (fun n ↦ (f n).im)
        continuous_of_discreteTopology ‖f‖ fun n ↦
          (Complex.abs_im_le_norm (f n)).trans (f.norm_coe_le_norm n)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 fun f ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun n ↦
        (Complex.abs_im_le_norm (f n)).trans (f.norm_coe_le_norm n)

@[simp]
private lemma bcfImCLM_apply (f : BoundedContinuousFunction ℕ ℂ) (n : ℕ) :
    bcfImCLM f n = (f n).im := rfl

private lemma linearIndependent_one_and_indicators :
    LinearIndependent ℝ (Option.elim · (1 : BoundedContinuousFunction ℕ ℝ)
      (fun k : ℕ ↦ bcfIndicatorReal (k + 1))) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 : (∑ x ∈ s, g x • Option.elim x (1 : BoundedContinuousFunction ℕ ℝ)
      (fun k : ℕ ↦ bcfIndicatorReal (k + 1))) 0 = 0 := by rw [hg]; rfl
  have hnone : (if Option.none ∈ s then g Option.none else 0) = 0 := by
    have hsum0 : (∑ x ∈ s, g x * (Option.elim x (1 : BoundedContinuousFunction ℕ ℝ)
        (fun k : ℕ ↦ bcfIndicatorReal (k + 1)) 0)) = 0 := by
      simpa [FunLike.coe_sum, Finset.sum_apply] using h0
    have hterm : ∀ x ∈ s, g x * (Option.elim x (1 : BoundedContinuousFunction ℕ ℝ)
        (fun k : ℕ ↦ bcfIndicatorReal (k + 1)) 0) =
        if x = Option.none then g Option.none else 0 := fun x _ ↦ by
      cases x <;> simp [bcfIndicatorReal]
    rwa [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hsum0
  cases i with
  | none => simpa [hi] using hnone
  | some k =>
    have hk1 : (∑ x ∈ s, g x • Option.elim x (1 : BoundedContinuousFunction ℕ ℝ)
        (fun m : ℕ ↦ bcfIndicatorReal (m + 1))) (k + 1) = 0 := by rw [hg]; rfl
    have hsumk : (∑ x ∈ s, g x * (Option.elim x (1 : BoundedContinuousFunction ℕ ℝ)
        (fun m : ℕ ↦ bcfIndicatorReal (m + 1)) (k + 1))) = 0 := by
      simpa [FunLike.coe_sum, Finset.sum_apply] using hk1
    have htermk : ∀ x ∈ s, g x * (Option.elim x (1 : BoundedContinuousFunction ℕ ℝ)
        (fun m : ℕ ↦ bcfIndicatorReal (m + 1)) (k + 1)) =
        (if x = Option.none then g Option.none else 0) +
        (if x = Option.some k then g (Option.some k) else 0) := fun x _ ↦ by
      cases x with
      | none => simp
      | some m =>
        by_cases hmk : m = k
        · subst hmk; simp [bcfIndicatorReal]
        · have hkm : k ≠ m := Ne.symm hmk
          simp [bcfIndicatorReal, hmk, hkm]
    rwa [Finset.sum_congr rfl htermk, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', hnone, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hsumk

/-- On the infinite-dimensional commutative unital $C^*$-algebra
$A = \mathrm{BoundedContinuousFunction}\,\mathbb{N}\,\mathbb{C}$, there exists a $\mathbb{C}$-linear
functional $\tau : A \to \mathbb{C}$ satisfying $\tau(1) = 1 = \|1\|$, $\tau(a b) = \tau(b a)$, and
$\tau(a^* a) = 0 \Rightarrow a = 0$ that is neither positive nor continuous. -/
theorem exists_unital_tracial_faithful_linearMap_not_pos_not_continuous_bcf_nat :
    ∃ τ : BoundedContinuousFunction ℕ ℂ →ₗ[ℂ] ℂ,
      τ 1 = 1 ∧ ‖(1 : BoundedContinuousFunction ℕ ℂ)‖ = 1 ∧
      (∀ a b : BoundedContinuousFunction ℕ ℂ, τ (a * b) = τ (b * a)) ∧
      (∀ a : BoundedContinuousFunction ℕ ℂ, τ (star a * a) = 0 → a = 0) ∧
      (∃ a : BoundedContinuousFunction ℕ ℂ, 0 ≤ a ∧ ¬ (0 ≤ τ a)) ∧
      ¬ Continuous τ := by
  have hgeom_real : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective Nat.succ_injective
  have hsum_one_real : ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n + 1) = 1 := by
    have hsplit := (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
      (by positivity) (by norm_num)).tsum_eq_zero_add
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hsplit
    norm_num at hsplit; linarith
  have hsummable_ω (f : BoundedContinuousFunction ℕ ℂ) :
      Summable (fun n : ℕ ↦ ((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * f n) :=
    Summable.of_norm_bounded (hgeom_real.mul_left ‖f‖) fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm n) (by positivity)
  let ω : BoundedContinuousFunction ℕ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∑' n : ℕ, ((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * f n
      map_add' := fun f g ↦ by
        simp_rw [add_apply, mul_add]; exact (hsummable_ω f).tsum_add (hsummable_ω g)
      map_smul' := fun c f ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
        exact (hsummable_ω f).tsum_mul_left c }
  have hω_cont : Continuous ω := AddMonoidHomClass.continuous_of_bound ω 1 fun f ↦ by
    rw [one_mul]
    calc ‖ω f‖ ≤ ∑' n : ℕ, ‖((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * f n‖ :=
          norm_tsum_le_tsum_norm (hsummable_ω f).norm
      _ ≤ ∑' n : ℕ, ‖f‖ * ((2 : ℝ)⁻¹) ^ (n + 1) :=
          Summable.tsum_le_tsum (fun n ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm n) (by positivity))
            (hsummable_ω f).norm (hgeom_real.mul_left ‖f‖)
      _ = ‖f‖ := by rw [tsum_mul_left, hsum_one_real, mul_one]
  have hω_one : ω 1 = 1 := by
    change ∑' n : ℕ, ((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * 1 = 1
    simp_rw [mul_one, ← Complex.ofReal_tsum, hsum_one_real, Complex.ofReal_one]
  have hstar_mul_apply (f : BoundedContinuousFunction ℕ ℂ) (n : ℕ) :
      (star f * f) n = (Complex.normSq (f n) : ℂ) := by
    change star (f n) * f n = (Complex.normSq (f n) : ℂ)
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hω_star_im (f : BoundedContinuousFunction ℕ ℂ) : (ω (star f * f)).im = 0 := by
    have hterm (n : ℕ) : ((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * (star f * f) n =
        ((((2 : ℝ)⁻¹) ^ (n + 1) * Complex.normSq (f n) : ℝ) : ℂ) := by
      rw [hstar_mul_apply, ← Complex.ofReal_mul]
    change (∑' n : ℕ, ((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * (star f * f) n).im = 0
    simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_im]
  have hω_faithful (f : BoundedContinuousFunction ℕ ℂ) (hf : (ω (star f * f)).re = 0) : f = 0 := by
    have hterm (n : ℕ) : ((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * (star f * f) n =
        ((((2 : ℝ)⁻¹) ^ (n + 1) * Complex.normSq (f n) : ℝ) : ℂ) := by
      rw [hstar_mul_apply, ← Complex.ofReal_mul]
    have hreal_sum : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1) * Complex.normSq (f n)) := by
      have h := hsummable_ω (star f * f); simp_rw [hterm] at h; exact Complex.summable_ofReal.mp h
    have htsum_eq : ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n + 1) * Complex.normSq (f n) = 0 := by
      have hf' : (∑' n : ℕ, ((((2 : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) * (star f * f) n).re = 0 := hf
      simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re] at hf'
      exact hf'
    ext n
    have hn_le : 0 ≤ ((2 : ℝ)⁻¹) ^ (n + 1) * Complex.normSq (f n) :=
      mul_nonneg (by positivity) (Complex.normSq_nonneg _)
    have hn_up : ((2 : ℝ)⁻¹) ^ (n + 1) * Complex.normSq (f n) ≤ 0 := by
      rw [← htsum_eq]
      exact hreal_sum.le_tsum n fun m _ ↦ mul_nonneg (by positivity) (Complex.normSq_nonneg _)
    have hn_zero : ((2 : ℝ)⁻¹) ^ (n + 1) * Complex.normSq (f n) = 0 := le_antisymm hn_up hn_le
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hn_zero).resolve_left (by positivity))
  let v : Option ℕ → BoundedContinuousFunction ℕ ℝ :=
    fun o ↦ Option.elim o 1 (fun k ↦ bcfIndicatorReal (k + 1))
  let W : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) := Submodule.span ℝ (Set.range v)
  let bW : Module.Basis (Option ℕ) ℝ W := Module.Basis.span linearIndependent_one_and_indicators
  let φW : W →ₗ[ℝ] ℝ :=
    bW.constr ℝ (fun o : Option ℕ ↦ Option.elim o (0 : ℝ) (fun k ↦ (k + 1 : ℝ)))
  obtain ⟨ψ₀, hψ₀⟩ := φW.exists_extend
  have hψ₀_apply (o : Option ℕ) :
      ψ₀ (v o) = Option.elim o (0 : ℝ) (fun k ↦ (k + 1 : ℝ)) := by
    have hmem : v o ∈ W := Submodule.subset_span (Set.mem_range_self o)
    have hb : (⟨v o, hmem⟩ : W) = bW o :=
      Subtype.ext (Module.Basis.coe_span_apply linearIndependent_one_and_indicators o).symm
    calc ψ₀ (v o) = (ψ₀.comp W.subtype) ⟨v o, hmem⟩ := rfl
      _ = Option.elim o (0 : ℝ) (fun k ↦ (k + 1 : ℝ)) := by rw [hψ₀, hb]; simp [φW]
  have hψ₀_one : ψ₀ 1 = 0 := hψ₀_apply Option.none
  have hψ₀_ind (k : ℕ) : ψ₀ (bcfIndicatorReal (k + 1)) = (k + 1 : ℝ) :=
    hψ₀_apply (Option.some k)
  let ψ : BoundedContinuousFunction ℕ ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (ψ₀ (bcfReCLM f) : ℂ) + Complex.I * (ψ₀ (bcfImCLM f) : ℂ)
      map_add' := fun _ _ ↦ by simp only [map_add, Complex.ofReal_add]; ring
      map_smul' := fun c f ↦ by
        have hre_cf : bcfReCLM (c • f) = c.re • bcfReCLM f - c.im • bcfImCLM f := by
          ext n; simp [Complex.mul_re]
        have him_cf : bcfImCLM (c • f) = c.re • bcfImCLM f + c.im • bcfReCLM f := by
          ext n; simp [Complex.mul_im]
        rw [hre_cf, him_cf, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [RingHom.id_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_mul]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] }
  have hψ_one : ψ 1 = 0 := by
    have hre1 : bcfReCLM 1 = 1 := by ext; simp
    have him1 : bcfImCLM 1 = 0 := by ext; simp
    simp [ψ, hre1, him1, hψ₀_one]
  have hψ_star_im (f : BoundedContinuousFunction ℕ ℂ) : (ψ (star f * f)).im = 0 := by
    have him0 : bcfImCLM (star f * f) = 0 := by
      ext n; rw [bcfImCLM_apply, hstar_mul_apply, Complex.ofReal_im, zero_apply]
    simp [ψ, him0]
  let τ : BoundedContinuousFunction ℕ ℂ →ₗ[ℂ] ℂ := ω + Complex.I • ψ
  refine ⟨τ, by simp [τ, hω_one, hψ_one], norm_one, fun a b ↦ by rw [mul_comm], ?_, ?_, ?_⟩
  · intro f hf
    have hre_eq : (τ (star f * f)).re = (ω (star f * f)).re := by
      simp [τ, Complex.mul_re, hψ_star_im f]
    exact hω_faithful f (hre_eq.symm.trans (by rw [hf, Complex.zero_re]))
  · let a1 : BoundedContinuousFunction ℕ ℂ := bcfOfRealLinear (bcfIndicatorReal 1)
    refine ⟨a1, fun n ↦ ?_, fun hle ↦ ?_⟩
    · change (0 : ℂ) ≤ ((bcfIndicatorReal 1 n : ℝ) : ℂ)
      rw [Complex.zero_le_real]; dsimp [bcfIndicatorReal]; split_ifs <;> norm_num
    · have him_le := (Complex.nonneg_iff.mp hle).2
      have hre_a1 : bcfReCLM a1 = bcfIndicatorReal 1 := by ext; simp [a1, bcfOfRealLinear]
      have him_a1 : bcfImCLM a1 = 0 := by ext; simp [a1, bcfOfRealLinear]
      have ha1_sq : star a1 * a1 = a1 := by
        ext n
        change star ((bcfIndicatorReal 1 n : ℝ) : ℂ) * ((bcfIndicatorReal 1 n : ℝ) : ℂ) =
          ((bcfIndicatorReal 1 n : ℝ) : ℂ)
        dsimp [bcfIndicatorReal]; split_ifs <;> simp
      have hω_im_a1 : (ω a1).im = 0 := by rw [← ha1_sq]; exact hω_star_im a1
      have hτ_im_a1 : (τ a1).im = 1 := by
        simp [τ, ψ, hre_a1, him_a1, hω_im_a1, hψ₀_ind 0]
      linarith
  · intro hτ_cont
    have hIψ_cont : Continuous (fun f : BoundedContinuousFunction ℕ ℂ ↦ (Complex.I • ψ) f) := by
      rw [show (fun f ↦ (Complex.I • ψ) f) = fun f ↦ τ f - ω f by ext; simp [τ]]
      exact hτ_cont.sub hω_cont
    have hψ_cont : Continuous ψ := by
      rw [show (ψ : BoundedContinuousFunction ℕ ℂ → ℂ) =
        fun f ↦ (-Complex.I) * (Complex.I • ψ) f by
          ext; simp only [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]; norm_num]
      exact continuous_const.mul hIψ_cont
    let ψL : BoundedContinuousFunction ℕ ℂ →L[ℂ] ℂ := { toLinearMap := ψ, cont := hψ_cont }
    obtain ⟨k, hk⟩ := exists_nat_gt ‖ψL‖
    let ek : BoundedContinuousFunction ℕ ℂ := bcfOfRealLinear (bcfIndicatorReal (k + 1))
    have hek_norm : ‖ek‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun n ↦ by
      change ‖((bcfIndicatorReal (k + 1) n : ℝ) : ℂ)‖ ≤ 1
      dsimp [bcfIndicatorReal]; split_ifs <;> norm_num
    have hψ_ek : ψ ek = ((k + 1 : ℕ) : ℂ) := by
      have hre_ek : bcfReCLM ek = bcfIndicatorReal (k + 1) := by ext; simp [ek, bcfOfRealLinear]
      have him_ek : bcfImCLM ek = 0 := by ext; simp [ek, bcfOfRealLinear]
      simp [ψ, hre_ek, him_ek, hψ₀_ind k]
    have hbound : (k : ℝ) + 1 ≤ ‖ψL‖ :=
      calc (k : ℝ) + 1 = ‖((k + 1 : ℕ) : ℂ)‖ := by rw [Complex.norm_natCast]; push_cast; rfl
        _ = ‖ψL ek‖ := by rw [← hψ_ek]; rfl
        _ ≤ ‖ψL‖ * ‖ek‖ := ψL.le_opNorm ek
        _ ≤ ‖ψL‖ := by linarith [mul_le_mul_of_nonneg_left hek_norm (norm_nonneg ψL)]
    linarith

/-- **Sharp repaired characterization 1**: on any unital $C^*$-algebra $A$, a $\mathbb{C}$-linear
functional $\tau : A \to \mathbb{C}$ satisfying $\tau(1) = 1$,
$\tau(a^* a) = 0 \Rightarrow a = 0$, and $\mathrm{Im}\,\tau(a^* a) = 0$ for all $a \in A$ is
automatically positive and continuous, and bundles into a faithful `PositiveLinearMap`. -/
theorem exists_positiveLinearMap_of_unital_faithful_im_star_mul_self_eq_zero
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₗ[ℂ] ℂ) (h1 : τ 1 = 1) (hfaith : ∀ a : A, τ (star a * a) = 0 → a = 0)
    (him : ∀ a : A, (τ (star a * a)).im = 0) :
    (∀ a : A, 0 ≤ a → 0 ≤ τ a) ∧ Continuous τ ∧
      ∃ ω : A →ₚ[ℂ] ℂ, ω.toLinearMap = τ ∧ ω.IsFaithful := by
  have hstar_nonneg (x : A) : 0 ≤ τ (star x * x) := by
    rw [Complex.nonneg_iff]
    refine ⟨?_, (him x).symm⟩
    by_contra! hneg
    let a : ℝ → A := fun t ↦ ((1 - t : ℝ) : ℂ) • (1 : A) + (t : ℂ) • x
    let q : ℝ → ℝ := fun t ↦
      (1 - t) ^ 2 + t * (1 - t) * (τ (x + star x)).re + t ^ 2 * (τ (star x * x)).re
    have hqa (t : ℝ) : (τ (star (a t) * a t)).re = q t := by
      have hexp : star (a t) * a t =
          (((1 - t) ^ 2 : ℝ) : ℂ) • (1 : A) +
          ((t * (1 - t) : ℝ) : ℂ) • (x + star x) +
          ((t ^ 2 : ℝ) : ℂ) • (star x * x) := by
        simp only [a, star_add, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
          add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, smul_add]
        push_cast
        rw [sq, sq, show (1 - (t : ℂ)) * t = t * (1 - t) by ring]
        abel
      rw [hexp, map_add, map_add, map_smul, map_smul, map_smul, h1]
      simp only [q, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re,
        Complex.re_ofReal_mul]
    have hq_cont : Continuous q := by fun_prop
    have h0_mem : (0 : ℝ) ∈ Icc (q 1) (q 0) := by refine ⟨?_, ?_⟩ <;> simp [q, hneg.le]
    obtain ⟨t₀, _, ht₀_eq⟩ := intermediate_value_Icc' zero_le_one hq_cont.continuousOn h0_mem
    have ht₀_ne0 : t₀ ≠ 0 := by intro rfl; simp [q] at ht₀_eq
    have ha_zero : a t₀ = 0 := hfaith (a t₀) (Complex.ext ((hqa t₀).trans ht₀_eq) (him (a t₀)))
    let c : ℝ := -(1 - t₀) / t₀
    have hx_eq : x = (c : ℂ) • (1 : A) := by
      have ht0c : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_ne0
      calc x = (t₀ : ℂ)⁻¹ • ((t₀ : ℂ) • x) := by rw [inv_smul_smul₀ ht0c]
        _ = (c : ℂ) • (1 : A) := by
            rw [eq_neg_of_add_eq_zero_right ha_zero, smul_neg, smul_smul, ← neg_smul]
            congr 1; simp only [c, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub,
              Complex.ofReal_one]; ring
    have hxx_pos : 0 ≤ (τ (star x * x)).re := by
      rw [hx_eq, star_smul, star_one, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
        one_mul, ← Complex.ofReal_mul, map_smul, h1, smul_eq_mul, mul_one, Complex.ofReal_re]
      exact mul_self_nonneg c
    linarith
  have hpos : ∀ a : A, 0 ≤ a → 0 ≤ τ a := fun a ha ↦
    AddSubmonoid.closure_induction (fun _ hx ↦ by rcases hx with ⟨s, rfl⟩; exact hstar_nonneg s)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_nonneg hx hy)
      (StarOrderedRing.nonneg_iff.mp ha)
  let ω : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ τ hpos
  exact ⟨hpos, (PositiveContinuousLinearMap.ofClass ω : A →L[ℂ] ℂ).continuous, ω, rfl, hfaith⟩

/-- **Sharp repaired characterization 2**: on any unital $C^*$-algebra $A$, a continuous
$\mathbb{C}$-linear functional $\tau : A \toL[\mathbb{C}] \mathbb{C}$ satisfying $\|\tau\| = 1$ and
$\tau(1) = 1$ belongs to `TauCeti.stateSpace A` and is automatically positive. -/
theorem pos_of_norm_eq_one_and_map_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →L[ℂ] ℂ) (hnorm : ‖τ‖ = 1) (h1 : τ 1 = 1) :
    StrongDual.toWeakDual τ ∈ TauCeti.stateSpace A ∧ ∀ a : A, 0 ≤ a → 0 ≤ τ a :=
  let hmem := TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨hnorm, h1⟩
  ⟨hmem, fun _ ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hmem ha⟩

end DiscrepancyAndRepairs

/-! ### 3. Spectral States, Algebra Numerical Range, and Berberian–Hildebrandt Identity -/

section SpectralStatesAndNumericalRange

/-- The set $Sp$ of *spectral states* of a unital $C^*$-algebra $A$: states $f \in S(A)$ satisfying
$\|f(x)\| \le \rho(x)$ for every $x \in A$. -/
def spectralStates (A : Type*) [CStarAlgebra A] [PartialOrder A] : Set (WeakDual ℂ A) :=
  {f ∈ TauCeti.stateSpace A | ∀ x : A, ENNReal.ofReal ‖f x‖ ≤ spectralRadius ℂ x}

/-- Definitional unfolding of `spectralStates`. -/
theorem spectralStates_def (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    spectralStates A =
      {f ∈ TauCeti.stateSpace A | ∀ x : A, ENNReal.ofReal ‖f x‖ ≤ spectralRadius ℂ x} := rfl

/-- Membership characterization for `spectralStates`. -/
@[simp, grind =]
theorem mem_spectralStates_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {f : WeakDual ℂ A} :
    f ∈ spectralStates A ↔
      f ∈ TauCeti.stateSpace A ∧ ∀ x : A, ENNReal.ofReal ‖f x‖ ≤ spectralRadius ℂ x := Iff.rfl

/-- Equivalence between `ENNReal.ofReal ‖f x‖ ≤ spectralRadius ℂ x` and the real bound
`‖f x‖ ≤ (spectralRadius ℂ x).toReal` in the definition of `spectralStates`. -/
theorem mem_spectralStates_iff_toReal {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {f : WeakDual ℂ A} :
    f ∈ spectralStates A ↔
      f ∈ TauCeti.stateSpace A ∧ ∀ x : A, ‖f x‖ ≤ (spectralRadius ℂ x).toReal :=
  mem_spectralStates_iff.trans <| and_congr_right' <| forall_congr' fun x ↦
    ENNReal.ofReal_le_iff_le_toReal
      ((spectralRadius_le_nnNorm x).trans_lt ENNReal.coe_lt_top).ne

/-- The *algebra numerical range* $V(a) = \{f(a) \mid f \in S(A)\}$ of an element $a$ in a unital
$C^*$-algebra $A$. -/
def numericalRange {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) : Set ℂ :=
  (fun f : WeakDual ℂ A ↦ f a) '' TauCeti.stateSpace A

/-- Definitional unfolding of `numericalRange`. -/
theorem numericalRange_def {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) :
    numericalRange a = (fun f : WeakDual ℂ A ↦ f a) '' TauCeti.stateSpace A := rfl

/-- Membership characterization for `numericalRange`. -/
@[simp, grind =]
theorem mem_numericalRange_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] {a : A} {z : ℂ} :
    z ∈ numericalRange a ↔ ∃ f ∈ TauCeti.stateSpace A, f a = z := Iff.rfl

/-- The algebra numerical range $V(a)$ is convex over $\mathbb{R}$. -/
theorem convex_numericalRange {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) : Convex ℝ (numericalRange a) :=
  TauCeti.convex_stateSpace.linear_image
    { toFun := fun f : WeakDual ℂ A ↦ f a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The algebra numerical range $V(a)$ is compact in $\mathbb{C}$. -/
theorem isCompact_numericalRange {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) : IsCompact (numericalRange a) :=
  TauCeti.isCompact_stateSpace.image (WeakDual.eval_continuous a)

/-- Every value in $V(a)$ has norm at most $\|a\|$. -/
theorem norm_le_of_mem_numericalRange {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {a : A} {z : ℂ} (hz : z ∈ numericalRange a) : ‖z‖ ≤ ‖a‖ := by
  rcases hz with ⟨f, hf, hfa⟩
  exact hfa ▸ TauCeti.norm_apply_le_of_mem_stateSpace hf a

/-- **Rota–Hildebrandt conjugation norm lemma**: in a unital $C^*$-algebra $A$, for every $a \in A$
and every real $r > \rho(a)$, there exists an invertible element $u \in A^\times$ such that
$\|u a u^{-1}\| < r$. -/
theorem exists_unit_conj_norm_lt_of_spectralRadius_lt {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) {r : ℝ}
    (hr : (spectralRadius ℂ a).toReal < r) :
    ∃ u : Aˣ, ‖(u : A) * a * ↑u⁻¹‖ < r := by
  have hr_pos : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact ⟨1, by rw [Subsingleton.elim ((1 : Aˣ) * a * ↑(1 : Aˣ)⁻¹ : A) 0, norm_zero]; exact hr_pos⟩
  · let y : A := ((r⁻¹ : ℝ) : ℂ) • a
    have hy_rad : gelfandRadius y < 1 := by
      rw [gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        show gelfandRadius a = (spectralRadius ℂ a).toReal by
          rw [spectrum.spectralRadius_eq_gelfandRadius,
            ENNReal.toReal_ofReal (gelfandRadius_nonneg a)],
        inv_mul_lt_iff₀ hr_pos, mul_one]
      exact hr
    obtain ⟨ρ₀, hρ_gt, hρ_lt1⟩ := exists_between hy_rad
    obtain ⟨C, _, hpow_le⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt y hρ_gt
    have hρ2_lt1 : ρ₀ ^ 2 < 1 := by nlinarith [(gelfandRadius_nonneg y).trans hρ_gt.le]
    have hsum : Summable (fun n : ℕ ↦ star (y ^ n) * y ^ n) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          rw [CStarRing.norm_star_mul_self, ← sq]
          exact (pow_le_pow_left₀ (norm_nonneg _) (hpow_le n) 2).trans_eq (by ring))
        ((summable_geometric_of_lt_one (by positivity) hρ2_lt1).mul_left (C ^ 2))).of_norm
    let h : A := ∑' n : ℕ, star (y ^ n) * y ^ n
    let tail : A := ∑' n : ℕ, star (y ^ (n + 1)) * y ^ (n + 1)
    have hh_split : h = 1 + tail := by simpa [h, tail] using hsum.tsum_eq_zero_add
    have h1_le_h : 1 ≤ h :=
      hh_split ▸ le_add_of_nonneg_right (tsum_nonneg fun n ↦ star_mul_self_nonneg (y ^ (n + 1)))
    have hh_nonneg : 0 ≤ h := zero_le_one.trans h1_le_h
    have hh_sp : IsStrictlyPositive h := isStrictlyPositive_one.of_le h1_le_h
    have hyhy : star y * h * y = h - 1 := by
      have hleft : star y * h = ∑' n : ℕ, star y * (star (y ^ n) * y ^ n) :=
        (hsum.tsum_mul_left (star y)).symm
      have hboth : (star y * h) * y = ∑' n : ℕ, (star y * (star (y ^ n) * y ^ n)) * y := by
        rw [hleft, ← (hsum.mul_left (star y)).tsum_mul_right y]
      have hterm (n : ℕ) :
          (star y * (star (y ^ n) * y ^ n)) * y = star (y ^ (n + 1)) * y ^ (n + 1) := by
        calc (star y * (star (y ^ n) * y ^ n)) * y
            = star (y ^ n * y) * (y ^ n * y) := by rw [star_mul, mul_assoc, mul_assoc, mul_assoc]
          _ = star (y ^ (n + 1)) * y ^ (n + 1) := by rw [← pow_succ]
      simp_rw [hterm] at hboth
      rw [hboth, hh_split, add_sub_cancel_left]
    have hh_norm_ge1 : 1 ≤ ‖h‖ := by
      simpa using CStarAlgebra.norm_le_norm_of_le_of_nonneg h1_le_h zero_le_one
    have hh_norm_pos : 0 < ‖h‖ := zero_lt_one.trans_le hh_norm_ge1
    let c : ℝ := 1 - ‖h‖⁻¹
    have hc_nonneg : 0 ≤ c := sub_nonneg.mpr (inv_le_one_of_one_le₀ hh_norm_ge1)
    have hc_lt1 : c < 1 := sub_lt_self 1 (inv_pos.mpr hh_norm_pos)
    have hh_sub_le : h - 1 ≤ c • h := by
      have hlhs : cfc (fun t : ℝ ↦ (fun s : ℝ ↦ s) t - (fun _ : ℝ ↦ (1 : ℝ)) t) h = h - 1 := by
        rw [cfc_sub (fun s : ℝ ↦ s) (fun _ : ℝ ↦ (1 : ℝ)) h continuousOn_id continuousOn_const,
          cfc_id' ℝ h hh_nonneg.isSelfAdjoint, cfc_const_one ℝ h hh_nonneg.isSelfAdjoint]
      change cfc (fun t : ℝ ↦ t - 1) h = h - 1 at hlhs
      rw [← hlhs, ← cfc_const_mul_id c h hh_nonneg.isSelfAdjoint]
      refine cfc_mono fun t ht ↦ ?_
      have hinv_le : ‖h‖⁻¹ * t ≤ 1 := (inv_mul_le_one₀ hh_norm_pos).mpr
        ((Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht))
      dsimp [c]; linarith
    let u : Aˣ := hh_sp.isUnit.unit.cfcRpow (1 / 2 : ℝ) hh_nonneg
    have hu_val : (u : A) = h ^ (1 / 2 : ℝ) := by
      change (hh_sp.isUnit.unit : A) ^ (1 / 2 : ℝ) = h ^ (1 / 2 : ℝ)
      rw [IsUnit.unit_spec]
    have hu_inv_val : (↑u⁻¹ : A) = h ^ (-(1 / 2 : ℝ)) := by
      change (hh_sp.isUnit.unit : A) ^ (-(1 / 2 : ℝ)) = h ^ (-(1 / 2 : ℝ))
      rw [IsUnit.unit_spec]
    have hu_sa : IsSelfAdjoint (u : A) :=
      hu_val ▸ (CFC.rpow_nonneg (a := h) (y := (1 / 2 : ℝ))).isSelfAdjoint
    have hu_inv_sa : IsSelfAdjoint (↑u⁻¹ : A) :=
      hu_inv_val ▸ (CFC.rpow_nonneg (a := h) (y := -(1 / 2 : ℝ))).isSelfAdjoint
    have hu_sq : (u : A) * (u : A) = h := by
      rw [hu_val, ← CFC.rpow_add hh_sp.isUnit]
      norm_num
      exact CFC.rpow_one h hh_nonneg
    have hu_inv_conj : (↑u⁻¹ : A) * h * (↑u⁻¹ : A) = 1 := by
      rw [hu_inv_val]
      exact CFC.conjugate_rpow_neg_one_half h hh_sp
    let w : A := (u : A) * y * ↑u⁻¹
    have hw_star_mul : star w * w ≤ algebraMap ℝ A c := by
      calc star w * w
          = (↑u⁻¹ : A) * (star y * h * y) * ↑u⁻¹ := by
            simp only [w, star_mul, hu_inv_sa.star_eq, hu_sa.star_eq, mul_assoc]
            rw [← mul_assoc (u : A) (u : A), hu_sq]
        _ = (↑u⁻¹ : A) * (h - 1) * ↑u⁻¹ := by rw [hyhy]
        _ ≤ (↑u⁻¹ : A) * (c • h) * ↑u⁻¹ := hu_inv_sa.conjugate_le_conjugate hh_sub_le
        _ = algebraMap ℝ A c := by
            rw [mul_smul_comm, smul_mul_assoc, hu_inv_conj, Algebra.algebraMap_eq_smul_one]
    have hw_norm_lt1 : ‖w‖ < 1 := by
      have hw_sq : ‖w‖ ^ 2 ≤ c := by
        rw [sq, ← CStarRing.norm_star_mul_self]
        exact (CStarAlgebra.norm_le_iff_le_algebraMap (star w * w) hc_nonneg
          (star_mul_self_nonneg w)).mpr hw_star_mul
      exact (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mp (hw_sq.trans_lt (by simpa using hc_lt1))
    refine ⟨u, ?_⟩
    have hconj_eq : (u : A) * a * ↑u⁻¹ = (r : ℂ) • w := by
      rw [show a = (r : ℂ) • y by simp [y, smul_smul, mul_inv_cancel₀ hr_pos.ne'],
        mul_smul_comm, smul_mul_assoc]
    rw [hconj_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact mul_lt_of_lt_one_right hr_pos hw_norm_lt1

private lemma conj_norm_lb {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) (u : Aˣ) :
    (spectralRadius ℂ a).toReal ≤ ‖(u : A) * a * ↑u⁻¹‖ := by
  let b : A := (u : A) * a * ↑u⁻¹
  have hspec : spectralRadius ℂ b = spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum.units_conjugate]
  have hle : spectralRadius ℂ a ≤ (‖b‖₊ : ℝ≥0∞) := by
    rw [← hspec]
    exact spectralRadius_le_nnNorm b
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.coe_toReal ‖b‖₊)

/-- **Rota–Hildebrandt similarity-norm infimum**: in any unital $C^*$-algebra $A$,
$\inf_{u \in A^\times} \|u a u^{-1}\| = \rho(a)$. -/
theorem sInf_norm_unit_conj_eq_spectralRadius {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) :
    sInf (Set.range (fun u : Aˣ ↦ ‖(u : A) * a * ↑u⁻¹‖)) = (spectralRadius ℂ a).toReal := by
  let f : Aˣ → ℝ := fun u ↦ ‖(u : A) * a * ↑u⁻¹‖
  have hlb : ∀ x ∈ Set.range f, (spectralRadius ℂ a).toReal ≤ x := by
    rintro _ ⟨u, rfl⟩
    exact conj_norm_lb a u
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty f) hlb)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu⟩ := exists_unit_conj_norm_lt_of_spectralRadius_lt a
    (lt_add_of_pos_right (spectralRadius ℂ a).toReal hε)
  exact (ciInf_le ⟨(spectralRadius ℂ a).toReal, hlb⟩ u).trans hu.le

/-- **Hahn–Banach spectral inclusion**: in a unital $C^*$-algebra $A$, every spectral value of
$a \in A$ belongs to the algebra numerical range $V(a)$. -/
theorem spectrum_subset_numericalRange {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : A) :
    spectrum ℂ a ⊆ numericalRange a := by
  intro μ hμ
  have hnt : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact Set.notMem_empty μ (spectrum.of_subsingleton (R := ℂ) a ▸ hμ)
  have hbound_lin (α β : ℂ) : ‖α + β * μ‖ ≤ ‖α • (1 : A) + β • a‖ := by
    refine spectrum.norm_le_norm_of_mem ?_
    by_cases hβ : β = 0
    · subst hβ
      rw [zero_mul, add_zero, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one,
        spectrum.scalar_eq]
      exact Set.mem_singleton α
    · rw [spectrum.mem_iff] at hμ ⊢
      intro hu
      have heq : β • (algebraMap ℂ A μ - a) =
          algebraMap ℂ A (α + β * μ) - (α • (1 : A) + β • a) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_smul, smul_sub,
          smul_smul]; abel
      obtain ⟨w, hw⟩ := hu
      refine hμ ⟨⟨β⁻¹ • (w : A), β • (↑w⁻¹ : A), ?_, ?_⟩, ?_⟩
      · rw [smul_mul_smul_comm, Units.mul_inv, inv_mul_cancel₀ hβ, one_smul]
      · rw [smul_mul_smul_comm, Units.inv_mul, mul_inv_cancel₀ hβ, one_smul]
      · dsimp only
        rw [hw, ← heq, inv_smul_smul₀ hβ]
  by_cases ha_mem : a ∈ Submodule.span ℂ {(1 : A)}
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha_mem
    have hμ' : μ ∈ spectrum ℂ (algebraMap ℂ A c) := by
      rwa [Algebra.algebraMap_eq_smul_one, hc]
    rw [spectrum.scalar_eq, Set.mem_singleton_iff] at hμ'
    obtain ⟨f, hf⟩ := TauCeti.stateSpace_nonempty (A := A)
    exact ⟨f, hf, by
      change f a = μ
      rw [← hc, map_smul, TauCeti.map_one_of_mem_stateSpace hf, smul_eq_mul, mul_one, hμ']⟩
  · let v : Fin 2 → A := ![1, a]
    have hli : LinearIndependent ℂ v := by
      rw [LinearIndependent.pair_iff]
      intro c d hcd
      by_cases hd : d = 0
      · subst hd
        simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hcd
        exact ⟨hcd, rfl⟩
      · exfalso
        apply ha_mem
        rw [Submodule.mem_span_singleton]
        refine ⟨-d⁻¹ * c, ?_⟩
        have hd_eq : d • a = -(c • (1 : A)) := eq_neg_of_add_eq_zero_right hcd
        calc (-d⁻¹ * c) • (1 : A) = (-d⁻¹) • (c • (1 : A)) := (smul_smul _ _ _).symm
          _ = d⁻¹ • (-(c • (1 : A))) := by rw [neg_smul, smul_neg]
          _ = a := by rw [← hd_eq, inv_smul_smul₀ hd a]
    let p : Submodule ℂ A := Submodule.span ℂ (Set.range v)
    let bp : Module.Basis (Fin 2) ℂ p := Module.Basis.span hli
    let φ₀_lin : p →ₗ[ℂ] ℂ := bp.constr ℂ ![1, μ]
    have hbp0 : (bp 0 : A) = 1 := Module.Basis.coe_span_apply hli 0
    have hbp1 : (bp 1 : A) = a := Module.Basis.coe_span_apply hli 1
    have h1_mem : (1 : A) ∈ p := Submodule.subset_span ⟨0, rfl⟩
    have ha_mem_p : a ∈ p := Submodule.subset_span ⟨1, rfl⟩
    have h1_eq_bp0 : (⟨1, h1_mem⟩ : p) = bp 0 := Subtype.ext hbp0.symm
    have ha_eq_bp1 : (⟨a, ha_mem_p⟩ : p) = bp 1 := Subtype.ext hbp1.symm
    have hφ₀_1 : φ₀_lin ⟨1, h1_mem⟩ = 1 := by
      rw [h1_eq_bp0, Module.Basis.constr_basis]; rfl
    have hφ₀_a : φ₀_lin ⟨a, ha_mem_p⟩ = μ := by
      rw [ha_eq_bp1, Module.Basis.constr_basis]; rfl
    have hφ₀_le (w : p) : ‖φ₀_lin w‖ ≤ 1 * ‖w‖ := by
      rw [one_mul]
      have hw : w = (bp.repr w 0) • bp 0 + (bp.repr w 1) • bp 1 := by
        conv_lhs => rw [← bp.sum_repr w, Fin.sum_univ_two]
      have hval : (w : A) = (bp.repr w 0) • (1 : A) + (bp.repr w 1) • a := by
        have hv0 := congrArg Subtype.val hw
        simpa [hbp0, hbp1] using hv0
      have hmap : φ₀_lin w = bp.repr w 0 + bp.repr w 1 * μ := by
        conv_lhs => rw [hw, map_add, map_smul, map_smul, Module.Basis.constr_basis,
          Module.Basis.constr_basis]
        simp [mul_comm]
      have hnorm_w : ‖w‖ = ‖(w : A)‖ := rfl
      rw [hmap, hnorm_w, hval]
      exact hbound_lin (bp.repr w 0) (bp.repr w 1)
    let φ₀ : StrongDual ℂ p := φ₀_lin.mkContinuous 1 hφ₀_le
    have hφ₀_norm : ‖φ₀‖ = 1 := by
      refine le_antisymm (φ₀_lin.mkContinuous_norm_le zero_le_one hφ₀_le) ?_
      have hle := φ₀.le_opNorm ⟨1, h1_mem⟩
      rwa [show ‖φ₀ ⟨1, h1_mem⟩‖ = 1 by change ‖φ₀_lin ⟨1, h1_mem⟩‖ = 1; rw [hφ₀_1, norm_one],
        show ‖(⟨1, h1_mem⟩ : p)‖ = 1 by change ‖(1 : A)‖ = 1; exact norm_one, mul_one] at hle
    obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq p φ₀
    exact ⟨StrongDual.toWeakDual φ,
      TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr
        ⟨hφ_norm.trans hφ₀_norm, (hφ_ext ⟨1, h1_mem⟩).trans hφ₀_1⟩,
      (hφ_ext ⟨a, ha_mem_p⟩).trans hφ₀_a⟩

/-- The convex hull of the spectrum $\mathrm{co}\,\sigma(a)$ is contained in the algebra numerical
range $V(a)$. -/
theorem convexHull_spectrum_subset_numericalRange {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : A) :
    convexHull ℝ (spectrum ℂ a) ⊆ numericalRange a :=
  convexHull_min (spectrum_subset_numericalRange a) (convex_numericalRange a)

/-- **Berberian–Hildebrandt convex-hull identity**: for every element $a$ of a unital $C^*$-algebra
$A$, $\mathrm{co}\,\sigma(a) = \bigcap_{u \in A^\times} V(u a u^{-1})$. -/
theorem convexHull_spectrum_eq_iInter_numericalRange {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) :
    convexHull ℝ (spectrum ℂ a) = ⋂ u : Aˣ, numericalRange ((u : A) * a * ↑u⁻¹) := by
  refine Subset.antisymm (subset_iInter fun u ↦ ?_) ?_
  · rw [← spectrum.units_conjugate (u := u) (a := a)]
    exact convexHull_spectrum_subset_numericalRange ((u : A) * a * ↑u⁻¹)
  · intro z hz
    have hz_u (u : Aˣ) : z ∈ numericalRange ((u : A) * a * ↑u⁻¹) := mem_iInter.mp hz u
    obtain ⟨f₁, hf₁, _⟩ := hz_u 1
    have hnt : Nontrivial A := ⟨⟨1, 0, fun h10 ↦ by
      have h1 := TauCeti.map_one_of_mem_stateSpace hf₁
      rw [h10, map_zero] at h1; exact zero_ne_one h1⟩⟩
    let K : Set ℂ := convexHull ℝ (spectrum ℂ a)
    have hK_cpt : IsCompact K := (spectrum.isCompact a).convexHull
    by_contra hzK
    obtain ⟨L, c, hKL, hcL⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ (spectrum ℂ a)) hK_cpt.isClosed hzK
    let ξ : ℂ := (L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)
    have hL_repr (w : ℂ) : L w = (ξ * w).re := by
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul]; simp [ξ, Complex.mul_re, smul_eq_mul]; ring
    have hξ_ne : ξ ≠ 0 := fun hξ0 ↦ by
      have hL0 (w : ℂ) : L w = 0 := by rw [hL_repr, hξ0, zero_mul, Complex.zero_re]
      obtain ⟨w₀, hw₀⟩ := (spectrum.nonempty a).convexHull (𝕜 := ℝ)
      have h1 := hKL w₀ hw₀; rw [hL0] at h1 hcL; linarith
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    let e : ℂ := ((‖ξ‖⁻¹ : ℝ) : ℂ) * ξ
    have he_norm : ‖e‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le),
        inv_mul_cancel₀ hξ_pos.ne']
    have he_re (w : ℂ) : (e * w).re = L w / ‖ξ‖ := by
      rw [hL_repr w]
      dsimp only [e]
      rw [mul_assoc, Complex.re_ofReal_mul, div_eq_inv_mul]
    let δ : ℝ := (L z - c) / ‖ξ‖
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hcL) hξ_pos
    have hsep (w : ℂ) (hw : w ∈ K) : (e * w).re ≤ (e * z).re - δ := by
      rw [he_re w, he_re z, ← sub_div]
      exact (div_le_div_iff_of_pos_right hξ_pos).mpr (by linarith [hKL w hw])
    obtain ⟨M, _, hM⟩ := hK_cpt.isBounded.exists_pos_norm_le
    let α : ℝ := (e * z).re - δ
    let M' : ℝ := M + |α| + 1
    have hM'_pos : 0 < M' := lt_of_le_of_lt (add_nonneg (by
      obtain ⟨w₀, hw₀⟩ := (spectrum.nonempty a).convexHull (𝕜 := ℝ)
      exact (norm_nonneg w₀).trans (hM w₀ hw₀)) (abs_nonneg α)) (lt_add_one _)
    let R : ℝ := M' ^ 2 / (2 * δ) + M' + 1
    have hR_ge_M' : M' ≤ R := by
      dsimp [R]; linarith [div_nonneg (sq_nonneg M') (by positivity : (0 : ℝ) ≤ 2 * δ)]
    have hM'2_lt : M' ^ 2 < 2 * R * δ := by
      have h1 : 2 * R * δ = M' ^ 2 + 2 * δ * (M' + 1) := by dsimp [R]; field_simp; ring
      linarith [mul_pos hδ_pos hM'_pos]
    let z₀ : ℂ := star e * ((α - R : ℝ) : ℂ)
    have he_mul_star : e * star e = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm, one_pow,
        Complex.ofReal_one]
    let r₀ : ℝ := Real.sqrt (R ^ 2 + M' ^ 2)
    have hr₀_lt : r₀ < R + δ :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        (by rw [Real.sq_sqrt (by positivity)]; nlinarith)
    have hw_dist (w : ℂ) (hw : w ∈ spectrum ℂ a) : ‖w - z₀‖ ≤ r₀ := by
      have hwK : w ∈ K := subset_convexHull ℝ (spectrum ℂ a) hw
      have hwn : ‖w‖ ≤ M := hM w hwK
      have hew : e * (w - z₀) = e * w - ((α - R : ℝ) : ℂ) := by
        rw [mul_sub, ← mul_assoc, he_mul_star, one_mul]
      let x : ℝ := (e * w).re - α
      let y : ℝ := (e * w).im
      have hx_nonpos : x ≤ 0 := sub_nonpos.mpr (hsep w hwK)
      have hx_abs : |x| ≤ M' := by
        have h1 : |(e * w).re| ≤ M :=
          (Complex.abs_re_le_norm (e * w)).trans (by rw [norm_mul, he_norm, one_mul]; exact hwn)
        calc |x| ≤ |(e * w).re| + |α| := abs_sub _ _
          _ ≤ M' := by dsimp [M']; linarith
      have hy_abs : |y| ≤ M' := by
        have h1 : |y| ≤ M :=
          (Complex.abs_im_le_norm (e * w)).trans (by rw [norm_mul, he_norm, one_mul]; exact hwn)
        exact h1.trans (by dsimp [M']; linarith [abs_nonneg α])
      refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
      rw [show ‖w - z₀‖ = ‖e * (w - z₀)‖ by rw [norm_mul, he_norm, one_mul],
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hew,
        show (e * w - ((α - R : ℝ) : ℂ)).re = x + R by simp [x]; ring,
        show (e * w - ((α - R : ℝ) : ℂ)).im = y by simp [y], ← sq, ← sq]
      have h1 : (x + R) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (by linarith [neg_abs_le x]) (by linarith) 2
      have h2 : y ^ 2 ≤ M' ^ 2 := sq_abs y ▸ pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
      linarith
    have hrad_lt : (spectralRadius ℂ (a - algebraMap ℂ A z₀)).toReal < R + δ := by
      refine lt_of_le_of_lt ?_ hr₀_lt
      obtain ⟨ζ, hζ_mem, hζ_eq⟩ :=
        spectrum.exists_nnNorm_eq_spectralRadius (a - algebraMap ℂ A z₀)
      rw [← spectrum.sub_singleton_eq] at hζ_mem
      rcases Set.mem_sub.mp hζ_mem with ⟨w, hw, _, h_z0_eq, hwζ⟩
      rw [Set.mem_singleton_iff] at h_z0_eq; subst h_z0_eq
      rw [← hζ_eq, ENNReal.coe_toReal, coe_nnNorm, ← hwζ]
      exact hw_dist w hw
    obtain ⟨u, hu⟩ :=
      exists_unit_conj_norm_lt_of_spectralRadius_lt (a - algebraMap ℂ A z₀) hrad_lt
    obtain ⟨fu, hfu, hfuz⟩ := mem_numericalRange_iff.mp (hz_u u)
    have hconj_sub : (u : A) * (a - algebraMap ℂ A z₀) * ↑u⁻¹ =
        (u : A) * a * ↑u⁻¹ - algebraMap ℂ A z₀ := by
      rw [mul_sub, sub_mul, ← Algebra.commutes z₀ (u : A), mul_assoc (algebraMap ℂ A z₀),
        Units.mul_inv, mul_one]
    have hfu_sub : fu ((u : A) * (a - algebraMap ℂ A z₀) * ↑u⁻¹) = z - z₀ := by
      rw [hconj_sub, map_sub, hfuz, Algebra.algebraMap_eq_smul_one, map_smul,
        TauCeti.map_one_of_mem_stateSpace hfu, smul_eq_mul, mul_one]
    have hz_dist : R + δ ≤ ‖z - z₀‖ := by
      have hez : e * (z - z₀) = e * z - ((α - R : ℝ) : ℂ) := by
        rw [mul_sub, ← mul_assoc, he_mul_star, one_mul]
      calc R + δ = (e * (z - z₀)).re := by rw [hez]; simp [α]; ring
        _ ≤ ‖e * (z - z₀)‖ := Complex.re_le_norm _
        _ = ‖z - z₀‖ := by rw [norm_mul, he_norm, one_mul]
    have hnorm_z : ‖z - z₀‖ < R + δ := by
      calc ‖z - z₀‖ = ‖fu ((u : A) * (a - algebraMap ℂ A z₀) * ↑u⁻¹)‖ := by rw [hfu_sub]
        _ ≤ ‖(u : A) * (a - algebraMap ℂ A z₀) * ↑u⁻¹‖ :=
            TauCeti.norm_apply_le_of_mem_stateSpace hfu _
        _ < R + δ := hu
    linarith

/-- **Bonsall–Duncan traciality of spectral states**: every spectral state $f \in Sp(A)$ on a
unital $C^*$-algebra $A$ is tracial ($f(a b) = f(b a)$ for all $a, b \in A$). -/
theorem map_mul_comm_of_mem_spectralStates {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {f : WeakDual ℂ A} (hf : f ∈ spectralStates A) (a b : A) :
    f (a * b) = f (b * a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨_, hf_spec⟩ := mem_spectralStates_iff_toReal.mp hf
  let fL : A →L[ℂ] ℂ := WeakDual.toStrongDual f
  let u : ℂ → A := fun z ↦ NormedSpace.exp (z • a)
  let v : ℂ → A := fun z ↦ NormedSpace.exp (z • (-a))
  let uz : ℂ → Aˣ := fun z ↦
    ⟨u z, v z, by
      dsimp only [u, v]
      have hcomm : Commute (z • a) (z • (-a)) :=
        ((Commute.refl a).neg_right.smul_left z).smul_right z
      rw [← NormedSpace.exp_add_of_commute hcomm, ← smul_add, add_neg_cancel, smul_zero,
        NormedSpace.exp_zero],
     by
      dsimp only [u, v]
      have hcomm : Commute (z • (-a)) (z • a) :=
        ((Commute.refl a).neg_left.smul_left z).smul_right z
      rw [← NormedSpace.exp_add_of_commute hcomm, ← smul_add, neg_add_cancel, smul_zero,
        NormedSpace.exp_zero]⟩
  let g : ℂ → A := fun z ↦ u z * (b * v z)
  let φ : ℂ → ℂ := fun z ↦ fL (g z)
  have hφ_deriv (z : ℂ) :
      HasDerivAt φ (fL (u z * (b * ((-a) * v z)) + (u z * a) * (b * v z))) z := by
    have hu_deriv : HasDerivAt u (u z * a) z := hasDerivAt_exp_smul_const a z
    have hv_deriv : HasDerivAt v ((-a) * v z) z := hasDerivAt_exp_smul_const' (-a) z
    have hbv_deriv : HasDerivAt (fun w ↦ b * v w) (b * ((-a) * v z)) z :=
      (ContinuousLinearMap.mul ℂ A b).hasFDerivAt.comp_hasDerivAt z hv_deriv
    have hg_deriv : HasDerivAt g (u z * (b * ((-a) * v z)) + (u z * a) * (b * v z)) z :=
      (ContinuousLinearMap.mul ℂ A).hasDerivAt_of_bilinear
        (fun _ ↦ hu_deriv) (fun _ ↦ hbv_deriv)
    exact fL.hasFDerivAt.comp_hasDerivAt z hg_deriv
  have hφ_diff : Differentiable ℂ φ := fun w ↦ (hφ_deriv w).differentiableAt
  have hφ_bdd : Bornology.IsBounded (Set.range φ) := by
    refine Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr
      ⟨(spectralRadius ℂ b).toReal, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (hf_spec (g z)).trans_eq ?_
    congr 1
    have hgz : g z = (uz z : A) * b * ↑(uz z)⁻¹ := (mul_assoc (u z) b (v z)).symm
    rw [hgz, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum.units_conjugate]
  have hφ_const : ∀ z : ℂ, φ z = φ 0 := fun z ↦
    hφ_diff.apply_eq_apply_of_bounded hφ_bdd z 0
  have hderiv_zero : HasDerivAt φ 0 0 := by
    have hcongr : φ = fun _ : ℂ ↦ φ 0 := funext hφ_const
    rw [hcongr]
    exact hasDerivAt_const (0 : ℂ) (φ 0)
  have heq0 := (hφ_deriv 0).unique hderiv_zero
  have hu0 : u 0 = 1 := by simp [u]
  have hv0 : v 0 = 1 := by simp [v]
  rw [hu0, hv0] at heq0
  simp only [one_mul, mul_one, mul_neg, map_add, map_neg] at heq0
  change fL (a * b) = fL (b * a)
  exact eq_of_sub_eq_zero (by linear_combination heq0)

/-- Every spectral state $f \in Sp(A)$ maps $a \in A$ into $\mathrm{co}\,\sigma(a)$. -/
theorem apply_mem_convexHull_spectrum_of_mem_spectralStates {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {f : WeakDual ℂ A} (hf : f ∈ spectralStates A) (a : A) :
    f a ∈ convexHull ℝ (spectrum ℂ a) := by
  rw [convexHull_spectrum_eq_iInter_numericalRange, mem_iInter]
  intro u
  refine ⟨f, hf.1, ?_⟩
  change f ((u : A) * a * ↑u⁻¹) = f a
  rw [map_mul_comm_of_mem_spectralStates hf ((u : A) * a) ↑u⁻¹, ← mul_assoc, Units.inv_mul,
    one_mul]

/-- View a tracial state $\tau : A \to_{\mathrm{p}} \mathbb{C}$ as an element of `WeakDual ℂ A`. -/
def toWeakDualOfPositiveLinearMap {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) : WeakDual ℂ A :=
  StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)

/-- Evaluation of `toWeakDualOfPositiveLinearMap τ` coincides with `τ`. -/
@[simp, grind =]
theorem toWeakDualOfPositiveLinearMap_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (a : A) :
    toWeakDualOfPositiveLinearMap τ a = τ a := rfl

/-- Every tracial state $\tau$ on a unital $C^*$-algebra $A$ belongs to `TauCeti.stateSpace A`. -/
theorem toWeakDualOfPositiveLinearMap_mem_stateSpace {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    toWeakDualOfPositiveLinearMap τ ∈ TauCeti.stateSpace A :=
  TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun _ ha ↦ τ.map_nonneg ha, hτ.map_one⟩

/-- For every tracial state $\tau$ on a unital $C^*$-algebra $A$ and every $a \in A$,
$\tau(a) \in \mathrm{co}\,\sigma(a)$. -/
theorem tracialState_apply_mem_convexHull_spectrum {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : A) :
    τ a ∈ convexHull ℝ (spectrum ℂ a) := by
  rw [convexHull_spectrum_eq_iInter_numericalRange, mem_iInter]
  intro u
  refine ⟨toWeakDualOfPositiveLinearMap τ, toWeakDualOfPositiveLinearMap_mem_stateSpace hτ, ?_⟩
  change τ ((u : A) * a * ↑u⁻¹) = τ a
  rw [hτ.map_mul_comm ((u : A) * a) ↑u⁻¹, ← mul_assoc, Units.inv_mul, one_mul]

/-- Every tracial state $\tau$ on a unital $C^*$-algebra $A$ is spectrally bounded:
$\|\tau(a)\| \le \rho(a)$ for all $a \in A$. -/
theorem norm_tracialState_apply_le_spectralRadius {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : A) :
    ‖τ a‖ ≤ (spectralRadius ℂ a).toReal := by
  have hsub : spectrum ℂ a ⊆ Metric.closedBall (0 : ℂ) (spectralRadius ℂ a).toReal := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : (‖w‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
      rw [spectralRadius_eq_of_unital]; exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hw
    exact (ENNReal.toReal_mono ((spectralRadius_le_nnNorm a).trans_lt ENNReal.coe_lt_top).ne
      hle).trans_eq' (ENNReal.coe_toReal ‖w‖₊).symm
  simpa [Metric.mem_closedBall, dist_zero_right] using
    convexHull_min hsub (convex_closedBall 0 _) (tracialState_apply_mem_convexHull_spectrum hτ a)

/-- Every tracial state $\tau$ on a unital $C^*$-algebra $A$ belongs to `spectralStates A`. -/
theorem toWeakDual_mem_spectralStates_of_isTracialState {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    toWeakDualOfPositiveLinearMap τ ∈ spectralStates A :=
  mem_spectralStates_iff_toReal.mpr
    ⟨toWeakDualOfPositiveLinearMap_mem_stateSpace hτ,
      norm_tracialState_apply_le_spectralRadius hτ⟩

end SpectralStatesAndNumericalRange

/-! ### 4. Spectrum-Preserving Maps, Zemánek Radical Shift, Principal Component & Exp Spectrum -/

section SpectrumAndExponentialPrelims

/-- A $\mathbb{C}$-linear map $T : A \to B$ between unital $\mathbb{C}$-algebras is
*spectrum-preserving* if $\sigma(T x) = \sigma(x)$ for every $x \in A$. -/
def IsSpectrumPreserving {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (T : A →ₗ[ℂ] B) : Prop :=
  ∀ x : A, spectrum ℂ (T x) = spectrum ℂ x

/-- Definitional unfolding of `IsSpectrumPreserving`. -/
theorem isSpectrumPreserving_def {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (T : A →ₗ[ℂ] B) :
    IsSpectrumPreserving T = ∀ x : A, spectrum ℂ (T x) = spectrum ℂ x := rfl

/-- Characterization of `IsSpectrumPreserving`. -/
@[simp, grind =]
theorem isSpectrumPreserving_iff {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {T : A →ₗ[ℂ] B} :
    IsSpectrumPreserving T ↔ ∀ x : A, spectrum ℂ (T x) = spectrum ℂ x := Iff.rfl

/-- A $\mathbb{C}$-linear map $T : A \to B$ between unital normed $\mathbb{C}$-algebras is a
*spectral isometry* if $\rho(T x) = \rho(x)$ for every $x \in A$. -/
def IsSpectralIsometry {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] (T : A →ₗ[ℂ] B) : Prop :=
  ∀ x : A, spectralRadius ℂ (T x) = spectralRadius ℂ x

/-- Definitional unfolding of `IsSpectralIsometry`. -/
theorem isSpectralIsometry_def {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] (T : A →ₗ[ℂ] B) :
    IsSpectralIsometry T = ∀ x : A, spectralRadius ℂ (T x) = spectralRadius ℂ x := rfl

/-- Characterization of `IsSpectralIsometry`. -/
@[simp, grind =]
theorem isSpectralIsometry_iff {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] {T : A →ₗ[ℂ] B} :
    IsSpectralIsometry T ↔ ∀ x : A, spectralRadius ℂ (T x) = spectralRadius ℂ x := Iff.rfl

/-- Every spectrum-preserving linear map is a spectral isometry. -/
theorem IsSpectrumPreserving.isSpectralIsometry {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] {T : A →ₗ[ℂ] B} (hT : IsSpectrumPreserving T) :
    IsSpectralIsometry T := fun x ↦ by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hT x]

/-- Every spectrum-preserving linear map preserves invertibility in both directions:
$\mathrm{IsUnit}\,(T x) \iff \mathrm{IsUnit}\,x$. -/
theorem IsSpectrumPreserving.isUnit_iff {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {T : A →ₗ[ℂ] B} (hT : IsSpectrumPreserving T) (x : A) :
    IsUnit (T x) ↔ IsUnit x := by
  rw [← spectrum.zero_notMem_iff ℂ, ← spectrum.zero_notMem_iff ℂ, hT x]

/-- Every unital $C^*$-algebra is Jacobson semisimple: $\mathrm{rad}(A) = \bot$. -/
theorem jacobson_eq_bot_of_cstarAlgebra (A : Type*) [CStarAlgebra A] :
    Ring.jacobson A = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have hspec :=
    (TauCeti.Ring.mem_jacobson_iff_forall_spectralRadius_mul_eq_zero (𝕜 := ℂ)).mp ha (star a)
  have hnorm_sq := CStarAlgebra.toReal_spectralRadius_star_mul_self_eq_norm_sq a
  rw [hspec, ENNReal.toReal_zero] at hnorm_sq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq.symm)

/-- **Zemánek's spectral-shift radical characterization** (inclusion direction): in any unital
complex Banach algebra $A$, if $\sigma(x + a) \subseteq \sigma(x)$ for every $x \in A$, then
$a \in \mathrm{rad}(A)$. -/
theorem mem_jacobson_of_forall_spectrum_add_subset {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} (h : ∀ x : A, spectrum ℂ (x + a) ⊆ spectrum ℂ x) :
    a ∈ Ring.jacobson A := by
  have hscalar_mul : ∀ c : ℂ, ∀ x : A, spectrum ℂ (x + c • a) ⊆ spectrum ℂ x := fun c x μ hμ ↦ by
    by_cases hc : c = 0
    · simpa [hc] using hμ
    · let cu : ℂˣ := Units.mk0 c hc
      have h1 : cu⁻¹ • μ ∈ spectrum ℂ (cu⁻¹ • x + a) := by
        have heq : cu⁻¹ • (x + c • a) = cu⁻¹ • x + a := by
          rw [smul_add, Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
            smul_smul, inv_mul_cancel₀ hc, one_smul]
        have hμ' : cu • (cu⁻¹ • μ) ∈ spectrum ℂ (cu • (cu⁻¹ • (x + c • a))) := by
          rwa [smul_inv_smul, smul_inv_smul]
        rw [spectrum.smul_mem_smul_iff, heq] at hμ'
        exact hμ'
      have h2 : cu⁻¹ • μ ∈ spectrum ℂ (cu⁻¹ • x) := h (cu⁻¹ • x) h1
      have h3 : cu • (cu⁻¹ • μ) ∈ spectrum ℂ (cu • (cu⁻¹ • x)) :=
        spectrum.smul_mem_smul_iff.mpr h2
      rwa [smul_inv_smul, smul_inv_smul] at h3
  have hunit_mul_smul {u : Aˣ} (c : ℂ) : IsUnit (1 + (u : A) * (c • a)) := by
    have h0_not : (0 : ℂ) ∉ spectrum ℂ ((↑u⁻¹ : A) + c • a) :=
      fun h0 ↦ spectrum.zero_notMem ℂ u⁻¹.isUnit (hscalar_mul c (↑u⁻¹ : A) h0)
    have heq : (u : A) * ((↑u⁻¹ : A) + c • a) = 1 + (u : A) * (c • a) := by
      rw [mul_add, Units.mul_inv]
    exact heq ▸ u.isUnit.mul ((spectrum.zero_notMem_iff ℂ).mp h0_not)
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  let M : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M := by positivity
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  let c : ℂ := (M : ℂ)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hM_ne
  have hnorm_cy : ‖-(c • y)‖ < 1 := by
    rw [norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      inv_mul_lt_iff₀ hM_pos, mul_one]
    dsimp [M]; linarith
  obtain ⟨u, hu⟩ : IsUnit (1 + c • y) := by
    simpa [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hnorm_cy
  obtain ⟨w, hw⟩ := hunit_mul_smul (u := u) c⁻¹
  have h2 : IsUnit (1 + (↑w⁻¹ : A) * ((-c⁻¹) • a)) :=
    hunit_mul_smul (u := w⁻¹) (-c⁻¹)
  have heq : (w : A) * (1 + (↑w⁻¹ : A) * ((-c⁻¹) • a)) = 1 + y * a := by
    calc (w : A) * (1 + (↑w⁻¹ : A) * ((-c⁻¹) • a))
        = (w : A) - c⁻¹ • a := by
          rw [mul_add, mul_one, ← mul_assoc (w : A), Units.mul_inv, one_mul, neg_smul,
            sub_eq_add_neg]
      _ = 1 + (1 + c • y) * (c⁻¹ • a) - c⁻¹ • a := by rw [hw, hu]
      _ = 1 + y * a := by
          rw [add_mul, one_mul, smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul]; abel
  exact heq ▸ w.isUnit.mul h2

/-- Every spectrum-preserving linear map $T : A \to B$ from a Jacobson-semisimple unital complex
Banach algebra $A$ ($\mathrm{rad}(A) = \bot$) is injective. -/
theorem IsSpectrumPreserving.injective_of_jacobson_eq_bot {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Ring B] [Algebra ℂ B]
    (hjac : Ring.jacobson A = ⊥) {T : A →ₗ[ℂ] B} (hT : IsSpectrumPreserving T) :
    Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro a ha
  have hmem : a ∈ Ring.jacobson A := by
    refine mem_jacobson_of_forall_spectrum_add_subset fun x ↦ ?_
    rw [← hT (x + a), ← hT x, map_add, LinearMap.mem_ker.mp ha, add_zero]
  rwa [hjac, Ideal.mem_bot] at hmem

/-- Every surjective spectrum-preserving linear map $T : A \to B$ onto a Jacobson-semisimple unital
complex Banach algebra $B$ ($\mathrm{rad}(B) = \bot$) is unital ($T 1 = 1$). -/
theorem IsSpectrumPreserving.map_one_of_surjective {A B : Type*}
    [Ring A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (hjac : Ring.jacobson B = ⊥) {T : A →ₗ[ℂ] B} (hT : IsSpectrumPreserving T)
    (hsurj : Function.Surjective T) : T 1 = 1 := by
  have hmem : T 1 - 1 ∈ Ring.jacobson B := by
    refine mem_jacobson_of_forall_spectrum_add_subset fun y μ hμ ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have heq : T x + (T 1 - 1) = T (x + 1) - algebraMap ℂ B 1 := by
      rw [LinearMap.map_add, RingHom.map_one]; abel
    rw [heq, ← spectrum.sub_singleton_eq, hT (x + 1),
      ← RingHom.map_one (algebraMap ℂ A), ← spectrum.add_singleton_eq] at hμ
    rcases Set.mem_sub.mp hμ with ⟨w, hw, _, h1_eq, hwμ⟩
    rcases Set.mem_add.mp hw with ⟨z, hz, _, h1_eq', hzw⟩
    rw [Set.mem_singleton_iff] at h1_eq h1_eq'
    subst h1_eq; subst h1_eq'
    have hμz : μ = z := by linear_combination -hwμ - hzw
    rw [hμz, hT x]
    exact hz
  rw [hjac, Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- The *principal component* $G_1(B)$ of the group of units $B^\times$ of a unital Banach algebra
$B$, defined as `connectedComponent (1 : Bˣ)`. -/
def principalComponent (B : Type*) [NormedRing B] : Set Bˣ :=
  connectedComponent (1 : Bˣ)

/-- Definitional unfolding of `principalComponent`. -/
theorem principalComponent_def (B : Type*) [NormedRing B] :
    principalComponent B = connectedComponent (1 : Bˣ) := rfl

/-- Membership characterization for `principalComponent`. -/
@[simp, grind =]
theorem mem_principalComponent_iff {B : Type*} [NormedRing B] {u : Bˣ} :
    u ∈ principalComponent B ↔ u ∈ connectedComponent (1 : Bˣ) := Iff.rfl

/-- Exponential of an element $b$ in a real Banach algebra $B$ bundled as a unit `Bˣ`. -/
def expUnit {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (b : B) : Bˣ :=
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  { val := NormedSpace.exp b
    inv := NormedSpace.exp (-b)
    val_inv := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl b)), add_neg_cancel,
        NormedSpace.exp_zero]
    inv_val := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl b)), neg_add_cancel,
        NormedSpace.exp_zero] }

/-- Coercion of `expUnit b` to $B$ equals `NormedSpace.exp b`. -/
@[simp, grind =]
theorem coe_expUnit {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (b : B) :
    (expUnit b : B) = NormedSpace.exp b := rfl

/-- In any real (or complex) Banach algebra $B$, the subgroup of $B^\times$ generated by
$\{\exp(b) \mid b \in B\}$ is both open and closed, and coincides with the principal component
$G_1(B)$. -/
theorem principalComponent_eq_closure_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] :
    principalComponent B = (Subgroup.closure (Set.range (expUnit (B := B))) : Set Bˣ) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  let H : Subgroup Bˣ := Subgroup.closure (Set.range (expUnit (B := B)))
  have h1_nhds : (H : Set Bˣ) ∈ 𝓝 (1 : Bˣ) := by
    have hopen : IsOpen {u : Bˣ | (u : B) ∈ Metric.ball (1 : B) 1} :=
      Metric.isOpen_ball.preimage Units.continuous_val
    refine Filter.mem_of_superset (hopen.mem_nhds (Metric.mem_ball_self zero_lt_one)) fun u hu ↦ ?_
    have hexp : NormedSpace.exp (NormedSpace.log (u : B)) = (u : B) :=
      NormedSpace.exp_log_of_mem_ball hu
    have hu_eq : u = expUnit (NormedSpace.log (u : B)) := Units.ext hexp.symm
    rw [hu_eq]
    exact Subgroup.subset_closure (Set.mem_range_self _)
  have hH_open : IsOpen (H : Set Bˣ) := H.isOpen_of_mem_nhds h1_nhds
  have hH_clopen : IsClopen (H : Set Bˣ) := ⟨H.isClosed_of_isOpen hH_open, hH_open⟩
  refine Subset.antisymm (hH_clopen.connectedComponent_subset H.one_mem) ?_
  have hH_pc : IsPathConnected (H : Set Bˣ) := by
    refine ⟨1, H.one_mem, fun {u} hu ↦ Subgroup.closure_induction
      (fun w hw ↦ by
        rcases hw with ⟨b, rfl⟩
        exact ⟨{
          toFun := fun t ↦ expUnit ((t : ℝ) • b)
          continuous_toFun := Units.continuous_iff.mpr
            ⟨NormedSpace.exp_continuous.comp (continuous_subtype_val.smul continuous_const),
             NormedSpace.exp_continuous.comp (continuous_subtype_val.smul continuous_const).neg⟩
          source' := Units.ext (by simp [expUnit])
          target' := Units.ext (by simp [expUnit]) },
          fun t ↦ Subgroup.subset_closure ⟨(t : ℝ) • b, rfl⟩⟩)
      (JoinedIn.refl H.one_mem)
      (fun x y _ _ hx ⟨γ₂, hγ₂⟩ ↦ hx.trans
        ⟨{ toFun := fun t ↦ x * γ₂ t
           continuous_toFun := continuous_const.mul γ₂.continuous
           source' := by simp
           target' := by simp },
         fun t ↦ H.mul_mem ‹x ∈ H› (hγ₂ t)⟩)
      (fun x _ ⟨γ, hγ⟩ ↦
        (show JoinedIn (H : Set Bˣ) x⁻¹ 1 from
          ⟨{ toFun := fun t ↦ x⁻¹ * γ t
             continuous_toFun := continuous_const.mul γ.continuous
             source' := by simp
             target' := by simp },
           fun t ↦ H.mul_mem (H.inv_mem ‹x ∈ H›) (hγ t)⟩).symm) hu⟩
  exact hH_pc.isConnected.isPreconnected.subset_connectedComponent H.one_mem

private lemma list_reverse_neg_exp_mul_prod {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (L : List B) :
    ((L.reverse.map Neg.neg).map NormedSpace.exp).prod * (L.map NormedSpace.exp).prod = 1 := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  induction L with
  | nil => simp
  | cons b bs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    calc ((bs.reverse.map Neg.neg).map NormedSpace.exp).prod * NormedSpace.exp (-b) *
          (NormedSpace.exp b * (bs.map NormedSpace.exp).prod)
        = ((bs.reverse.map Neg.neg).map NormedSpace.exp).prod *
            (NormedSpace.exp (-b) * NormedSpace.exp b) * (bs.map NormedSpace.exp).prod := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl b)),
            neg_add_cancel, NormedSpace.exp_zero, mul_one, ih]

private lemma list_map_exp_prod_eq_coe_expUnit_prod {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (L : List B) :
    (L.map NormedSpace.exp).prod = (((L.map (expUnit (B := B))).prod : Bˣ) : B) := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul, coe_expUnit,
      ih]

/-- Characterization of the principal component $G_1(B)$ via finite products of exponentials:
$u \in G_1(B)$ iff $(u : B) = \prod_i \exp(b_i)$ for a list of elements $b_i \in B$. -/
theorem principalComponent_eq_prod_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (u : Bˣ) :
    u ∈ principalComponent B ↔
      ∃ L : List B, (u : B) = (L.map NormedSpace.exp).prod := by
  rw [principalComponent_eq_closure_exp, SetLike.mem_coe]
  refine ⟨fun hu ↦ Subgroup.closure_induction
    (fun _ hw ↦ by rcases hw with ⟨b, rfl⟩; exact ⟨[b], by simp⟩)
    ⟨[], by simp⟩
    (fun x y _ _ ⟨Lx, hLx⟩ ⟨Ly, hLy⟩ ↦
      ⟨Lx ++ Ly, by rw [List.map_append, List.prod_append, ← hLx, ← hLy, Units.val_mul]⟩)
    (fun x _ ⟨Lx, hLx⟩ ↦ ⟨Lx.reverse.map Neg.neg, by
      have hprod := list_reverse_neg_exp_mul_prod Lx
      rw [← hLx] at hprod
      calc (↑x⁻¹ : B) = 1 * (↑x⁻¹ : B) := (one_mul _).symm
        _ = (((Lx.reverse.map Neg.neg).map NormedSpace.exp).prod * (x : B)) * ↑x⁻¹ := by
            rw [← hprod]
        _ = ((Lx.reverse.map Neg.neg).map NormedSpace.exp).prod := by
            rw [mul_assoc, Units.mul_inv, mul_one]⟩) hu, ?_⟩
  rintro ⟨L, hL⟩
  have hu_eq : u = (L.map (expUnit (B := B))).prod :=
    Units.ext (hL.trans (list_map_exp_prod_eq_coe_expUnit_prod L))
  rw [hu_eq]
  exact Subgroup.list_prod_mem _ fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨b, _, rfl⟩
    exact Subgroup.subset_closure (Set.mem_range_self b)

/-- The *exponential spectrum* $\sigma_\varepsilon(x)$ of an element $x$ in a unital Banach algebra
$B$: the set of scalars $\mu \in \mathbb{C}$ such that $\mu 1 - x \notin G_1(B)$ (either
$\mu 1 - x$ is not invertible, or its unit does not lie in `principalComponent B`). -/
def exponentialSpectrum {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (x : B) : Set ℂ :=
  {μ : ℂ | ¬ ∃ u ∈ principalComponent B, (u : B) = algebraMap ℂ B μ - x}

/-- Definitional unfolding of `exponentialSpectrum`. -/
theorem exponentialSpectrum_def {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (x : B) :
    exponentialSpectrum x =
      {μ : ℂ | ¬ ∃ u ∈ principalComponent B, (u : B) = algebraMap ℂ B μ - x} := rfl

/-- Membership characterization for `exponentialSpectrum`. -/
@[simp, grind =]
theorem mem_exponentialSpectrum_iff {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    {x : B} {μ : ℂ} :
    μ ∈ exponentialSpectrum x ↔
      ¬ ∃ u ∈ principalComponent B, (u : B) = algebraMap ℂ B μ - x := Iff.rfl

/-- For every element $x$ of a unital complex Banach algebra $B$,
$\sigma(x) \subseteq \sigma_\varepsilon(x)$. -/
theorem spectrum_subset_exponentialSpectrum {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (x : B) : spectrum ℂ x ⊆ exponentialSpectrum x := by
  intro μ hμ ⟨u, _, hu⟩
  rw [spectrum.mem_iff] at hμ
  exact hμ (hu ▸ u.isUnit)

end SpectrumAndExponentialPrelims

end Papers.arxiv_2301_00208
