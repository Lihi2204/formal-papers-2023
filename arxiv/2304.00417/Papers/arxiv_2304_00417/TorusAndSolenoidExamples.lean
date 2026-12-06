module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_00417.MainTheorem
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Torus and Rational Solenoid Counterexamples (Remark 3.4, Examples 2 and 3)

This module constructs the two connected compact Abelian group counterexamples in Remark 3.4 of
`arXiv:2304.00417v1` under standard Lean axioms, showing that neither hypothesis (ii)
($I \pm \alpha \in \mathrm{Aut}(X)$) nor hypothesis (iii) (non-zero absolutely continuous
component with respect to Haar measure $m_X$) can be omitted from Theorem 2.1:

1. **Remark 3.4, Example 2 (`TorusTwo`, `torusTwoAut`, `torusTwoGaussian₁`, `torusTwoGaussian₂`)**:
   on the connected compact second-countable Hausdorff group $X = \mathbb{T}^2$, the hyperbolic
   automorphism $\alpha = \begin{pmatrix} -1 & 1 \\ 1 & -2 \end{pmatrix}$ satisfies
   $I + \alpha \in \mathrm{Aut}(\mathbb{T}^2)$ while $I - \alpha \notin \mathrm{Aut}(\mathbb{T}^2)$
   (having non-trivial kernel element $(1/5, 2/5)$). Non-degenerate centered Gaussian measures
   $\mu_1, \mu_2$ with covariance matrices $A_1 = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}$
   and $A_2 = I_2$ satisfy the conditional-symmetry functional equation and are absolutely
   continuous with respect to $m_{\mathbb{T}^2}$, yet $\mu_1$ is not a shifted subgroup Haar
   distribution.
2. **Remark 3.4, Example 3 (`DiscreteRat`, `RatSolenoid`, `ratSolenoidMulAut`,
   `ratSolenoidGaussian`)**: on the $\mathbf{a}$-adic solenoid $X = \Sigma_{\mathbf{a}}$ for
   $\mathbf{a} = (2, 3, 4, \dots)$ (realized via Pontryagin duality as the dual of discrete
   $\mathbb{Q}$), $X$ is compact, connected, second-countable, and Hausdorff; multiplication by
   any negative rational $q \ne -1$ satisfies $I \pm q \in \mathrm{Aut}(X)$, and centered Gaussian
   measures $\mu_1, \mu_2$ with variances $\sigma_1, \sigma_2 \ge 0$ satisfying
   $\sigma_1 + q\sigma_2 = 0$ (specialized in particular at $q = -2, \sigma_1 = 2, \sigma_2 = 1$)
   satisfy the conditional-symmetry functional equation without being shifted subgroup Haar
   distributions, and every Gaussian distribution on `RatSolenoid` is mutually singular with
   respect to $m_X$.

## Main declarations

* `Papers.arxiv_2304_00417.TorusTwo`,
  `Papers.arxiv_2304_00417.torusTwoAut`,
  `Papers.arxiv_2304_00417.isTopAut_id_add_torusTwoAut`,
  `Papers.arxiv_2304_00417.not_isTopAut_id_sub_torusTwoAut`,
  `Papers.arxiv_2304_00417.torusTwoGaussian₁`,
  `Papers.arxiv_2304_00417.torusTwoGaussian₂`,
  `Papers.arxiv_2304_00417.charFunFunctionalEq_torusTwoGaussian`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_torusTwoGaussian`,
  `Papers.arxiv_2304_00417.hasNonzeroACPart_torusTwoGaussian₁`,
  `Papers.arxiv_2304_00417.hasNonzeroACPart_torusTwoGaussian₂`,
  `Papers.arxiv_2304_00417.torusTwoGaussian₁_ne_subgroupHaar_conv_dirac`.
* `Papers.arxiv_2304_00417.DiscreteRat`,
  `Papers.arxiv_2304_00417.RatSolenoid`,
  `Papers.arxiv_2304_00417.ratSolenoidMulAut`,
  `Papers.arxiv_2304_00417.isTopAut_id_add_ratSolenoidMulAut_of_ne`,
  `Papers.arxiv_2304_00417.isTopAut_id_sub_ratSolenoidMulAut_of_ne`,
  `Papers.arxiv_2304_00417.isTopAut_id_add_ratSolenoidMulAut`,
  `Papers.arxiv_2304_00417.isTopAut_id_sub_ratSolenoidMulAut`,
  `Papers.arxiv_2304_00417.ratSolenoidGaussian`,
  `Papers.arxiv_2304_00417.lcaCharFun_ratSolenoidGaussian`,
  `Papers.arxiv_2304_00417.charFunFunctionalEq_ratSolenoidGaussian_of_eq`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_ratSolenoidGaussian_of_eq`,
  `Papers.arxiv_2304_00417.charFunFunctionalEq_ratSolenoidGaussian`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_ratSolenoidGaussian`,
  `Papers.arxiv_2304_00417.ratSolenoidGaussian_ne_subgroupHaar_conv_dirac`,
  `Papers.arxiv_2304_00417.ratSolenoidGaussian_two_ne_subgroupHaar_conv_dirac`,
  `Papers.arxiv_2304_00417.not_hasNonzeroACPart_ratSolenoidGaussian_of_eq`,
  `Papers.arxiv_2304_00417.not_hasNonzeroACPart_ratSolenoidGaussian`,
  `Papers.arxiv_2304_00417.not_hasNonzeroACPart_of_isLCAGaussian_ratSolenoid`,
  `Papers.arxiv_2304_00417.mutuallySingular_haarDist_of_isLCAGaussian_ratSolenoid`.

## Source correspondence

* Section 3 (`arXiv:2304.00417v1`, lines 483–551): Remark 3.4, Examples 2 and 3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Shared One-Dimensional Gaussian Characteristic Function -/

private def gaussVar (σ : ℝ) : ℝ≥0 :=
  Real.toNNReal (σ / (2 * Real.pi ^ 2))

private lemma coe_gaussVar {σ : ℝ} (hσ : 0 ≤ σ) :
    (gaussVar σ : ℝ) = σ / (2 * Real.pi ^ 2) :=
  Real.coe_toNNReal _ (by positivity)

private def realSelfDualEquiv : ℝ ≃ₜ+ DualGroup ℝ :=
  continuousAddEquivOfMul PontryaginDual.realMulEquiv

private lemma charPair_realSelfDualEquiv (t c : ℝ) :
    charPair t (realSelfDualEquiv c) = AddCircle.toCircle ((t * c : ℝ) : AddCircle (1 : ℝ)) := by
  change PontryaginDual.realCharacterAt (Multiplicative.ofAdd c) (Multiplicative.ofAdd t) = _
  rw [PontryaginDual.realCharacterAt_apply, toAdd_ofAdd, toAdd_ofAdd, mul_comm]

private lemma lcaCharFun_gaussianReal_std (σ : ℝ) (hσ : 0 ≤ σ) (c : ℝ) :
    lcaCharFun (gaussianReal 0 (gaussVar σ)) (realSelfDualEquiv c) =
      Complex.exp (-(σ * c ^ 2)) := by
  rw [lcaCharFun_def]
  have hint : (fun t : ℝ ↦ (charPair t (realSelfDualEquiv c) : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((2 * Real.pi * c : ℝ) * t * Complex.I) := by
    ext t
    rw [charPair_realSelfDualEquiv, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    push_cast
    ring_nf
  rw [hint, ← charFun_apply_real, charFun_gaussianReal]
  have hexp : ((2 * Real.pi * c : ℝ) : ℂ) * (0 : ℝ) * Complex.I -
      ((gaussVar σ : ℝ) : ℂ) * ((2 * Real.pi * c : ℝ) : ℂ) ^ 2 / 2 =
        (-(σ * c ^ 2) : ℂ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hreal : -((gaussVar σ : ℝ) * (2 * Real.pi * c) ^ 2 / 2) = -(σ * c ^ 2) := by
      rw [coe_gaussVar hσ]; field_simp [hpi]
    have hzero : ((2 * Real.pi * c : ℝ) : ℂ) * (0 : ℝ) * Complex.I = 0 := by simp
    rw [hzero, zero_sub]
    exact_mod_cast hreal
  rw [hexp]

private lemma lcaCharFun_gaussianReal_map {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ →+ X) (hf : Continuous f)
    (σ : ℝ) (hσ : 0 ≤ σ) (y : DualGroup X) (c : ℝ)
    (hpair : ∀ t : ℝ, charPair (f t) y = AddCircle.toCircle ((t * c : ℝ) : AddCircle (1 : ℝ))) :
    lcaCharFun ((gaussianReal 0 (gaussVar σ)).map f) y =
      Complex.exp (-(σ * c ^ 2)) := by
  rw [lcaCharFun_map_continuousAddMonoidHom f hf]
  have hdual : Additive.ofMul ((Additive.toMul y).comp
      ⟨f.toMultiplicative, continuous_ofAdd.comp (hf.comp continuous_toAdd)⟩) =
      realSelfDualEquiv c :=
    dualGroup_ext fun t ↦ (hpair t).trans (charPair_realSelfDualEquiv t c).symm
  rw [← lcaCharFun_gaussianReal_std σ hσ c]
  congr 1

/-! ### 2. Remark 3.4, Example 2: Two-Dimensional Torus $\mathbb{T}^2$ -/

section TorusTwoExample

/-- The two-dimensional torus $X = \mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$
(`main.tex` line 483). -/
abbrev TorusTwo : Type := Fin 2 → AddCircle (1 : ℝ)

local instance instSecondCountableTopologyUnitAddCircle :
    SecondCountableTopology (AddCircle (1 : ℝ)) :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    ⟨QuotientAddGroup.mk_surjective, QuotientAddGroup.continuous_mk,
      QuotientAddGroup.isOpenMap_coe⟩

private def torusTwoLinear (a b c d : ℤ) (x : TorusTwo) : TorusTwo :=
  ![a • x 0 + c • x 1, b • x 0 + d • x 1]

private lemma torusTwoLinear_continuous (a b c d : ℤ) : Continuous (torusTwoLinear a b c d) :=
  continuous_pi fun i ↦ by
    fin_cases i
    · exact ((continuous_zsmul a).comp (continuous_apply 0)).add
        ((continuous_zsmul c).comp (continuous_apply 1))
    · exact ((continuous_zsmul b).comp (continuous_apply 0)).add
        ((continuous_zsmul d).comp (continuous_apply 1))

private lemma torusTwoLinear_add (a b c d : ℤ) (x y : TorusTwo) :
    torusTwoLinear a b c d (x + y) = torusTwoLinear a b c d x + torusTwoLinear a b c d y := by
  ext i; fin_cases i <;> simp [torusTwoLinear] <;> abel

/-- The topological automorphism $\alpha \in \mathrm{Aut}(\mathbb{T}^2)$ defined by the
unimodular integer matrix $\begin{pmatrix} -1 & 1 \\ 1 & -2 \end{pmatrix}$
(`main.tex` lines 505–506). -/
def torusTwoAut : TorusTwo ≃ₜ+ TorusTwo where
  toFun := torusTwoLinear (-1) 1 1 (-2)
  invFun := torusTwoLinear (-2) (-1) (-1) (-1)
  left_inv x := by
    ext i; fin_cases i <;> (simp [torusTwoLinear]; module)
  right_inv y := by
    ext i; fin_cases i <;> (simp [torusTwoLinear]; module)
  map_add' := torusTwoLinear_add (-1) 1 1 (-2)
  continuous_toFun := torusTwoLinear_continuous (-1) 1 1 (-2)
  continuous_invFun := torusTwoLinear_continuous (-2) (-1) (-1) (-1)

@[simp]
theorem torusTwoAut_apply_zero (x : TorusTwo) : torusTwoAut x 0 = -x 0 + x 1 := by
  simp [torusTwoAut, torusTwoLinear]

@[simp]
theorem torusTwoAut_apply_one (x : TorusTwo) : torusTwoAut x 1 = x 0 - (2 : ℤ) • x 1 := by
  simp [torusTwoAut, torusTwoLinear, sub_eq_add_neg]

/-- $I + \alpha \in \mathrm{Aut}(\mathbb{T}^2)$, with matrix
$\begin{pmatrix} 0 & 1 \\ 1 & -1 \end{pmatrix}$ and inverse
$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ (`main.tex` line 516). -/
theorem isTopAut_id_add_torusTwoAut :
    IsTopAut (fun x : TorusTwo ↦ x + torusTwoAut x) := by
  let β : TorusTwo ≃ₜ+ TorusTwo :=
    { toFun := torusTwoLinear 0 1 1 (-1)
      invFun := torusTwoLinear 1 1 1 0
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [torusTwoLinear]
      right_inv := fun y ↦ by
        ext i; fin_cases i <;> simp [torusTwoLinear]
      map_add' := torusTwoLinear_add 0 1 1 (-1)
      continuous_toFun := torusTwoLinear_continuous 0 1 1 (-1)
      continuous_invFun := torusTwoLinear_continuous 1 1 1 0 }
  refine ⟨β, funext fun x ↦ funext fun i ↦ ?_⟩
  fin_cases i
  · change torusTwoLinear 0 1 1 (-1) x 0 = x 0 + torusTwoAut x 0
    simp [torusTwoLinear, torusTwoAut_apply_zero]
  · change torusTwoLinear 0 1 1 (-1) x 1 = x 1 + torusTwoAut x 1
    simp [torusTwoLinear, torusTwoAut_apply_one]; module

/-- Condition (ii) fails on $\mathbb{T}^2$: $I - \alpha \notin \mathrm{Aut}(\mathbb{T}^2)$ since
$x_0 = (1/5, 2/5) \ne 0$ satisfies $(I - \alpha)(x_0) = 0$ (`main.tex` line 516). -/
theorem not_isTopAut_id_sub_torusTwoAut :
    ¬ IsTopAut (fun x : TorusTwo ↦ x - torusTwoAut x) := by
  rintro ⟨β, hβ⟩
  let x₀ : TorusTwo := ![((1 / 5 : ℝ) : AddCircle (1 : ℝ)), ((2 / 5 : ℝ) : AddCircle (1 : ℝ))]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hcoord : ((1 / 5 : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun h0 0
    rw [AddCircle.coe_eq_zero_iff] at hcoord
    rcases hcoord with ⟨k, hk⟩
    rw [zsmul_one] at hk
    have h2 : (5 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (5 : ℝ) * (k : ℝ) = 1)
    omega
  have hker : x₀ - torusTwoAut x₀ = 0 := by
    ext i
    fin_cases i
    · have h0 : x₀ 0 = ((1 / 5 : ℝ) : AddCircle (1 : ℝ)) := rfl
      have h1 : x₀ 1 = ((2 / 5 : ℝ) : AddCircle (1 : ℝ)) := rfl
      have ha0 : torusTwoAut x₀ 0 = -x₀ 0 + x₀ 1 := torusTwoAut_apply_zero x₀
      change x₀ 0 - torusTwoAut x₀ 0 = 0
      rw [ha0, h0, h1]
      have hval : ((1 / 5 : ℝ) : AddCircle (1 : ℝ)) -
          (-((1 / 5 : ℝ) : AddCircle (1 : ℝ)) + ((2 / 5 : ℝ) : AddCircle (1 : ℝ))) =
          (((1 / 5 : ℝ) - (-(1 / 5 : ℝ) + (2 / 5 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) := rfl
      rw [hval]; norm_num
    · have h0 : x₀ 0 = ((1 / 5 : ℝ) : AddCircle (1 : ℝ)) := rfl
      have h1 : x₀ 1 = ((2 / 5 : ℝ) : AddCircle (1 : ℝ)) := rfl
      have ha1 : torusTwoAut x₀ 1 = x₀ 0 - (2 : ℤ) • x₀ 1 := torusTwoAut_apply_one x₀
      change x₀ 1 - torusTwoAut x₀ 1 = 0
      rw [ha1, h0, h1]
      have hval : ((2 / 5 : ℝ) : AddCircle (1 : ℝ)) -
          (((1 / 5 : ℝ) : AddCircle (1 : ℝ)) -
            (2 : ℤ) • ((2 / 5 : ℝ) : AddCircle (1 : ℝ))) =
          (((2 / 5 : ℝ) - ((1 / 5 : ℝ) - (2 : ℤ) • (2 / 5 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) := rfl
      rw [hval, AddCircle.coe_eq_zero_iff]
      refine ⟨1, ?_⟩
      simp [zsmul_eq_mul]; norm_num
  exact hx₀_ne (β.injective (by rw [congrFun hβ x₀, hker, map_zero]))

/-- Canonical quotient projection $\mathbb{R}^2 \to \mathbb{T}^2$. -/
def torusTwoProj : (Fin 2 → ℝ) →+ TorusTwo where
  toFun v i := (v i : AddCircle (1 : ℝ))
  map_zero' := by ext i; simp
  map_add' v₁ v₂ := by ext i; simp

private lemma continuous_torusTwoProj : Continuous torusTwoProj :=
  continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp (continuous_apply i)

private lemma surjective_torusTwoProj : Surjective torusTwoProj := fun θ ↦
  ⟨fun i ↦ Quotient.out (θ i), funext fun i ↦ QuotientAddGroup.out_eq' (θ i)⟩

/-- Frequency vector in $\mathbb{R}^2$ associated to a character $y \in \widehat{\mathbb{T}^2}$
via pullback along $\mathbb{R}^2 \to \mathbb{T}^2$. -/
def torusTwoDualFreq : DualGroup TorusTwo →+ (Fin 2 → ℝ) :=
  (piRealDualEquiv 2).symm.toAddMonoidHom.comp
    { toFun := fun y ↦ Additive.ofMul ((Additive.toMul y).comp
        ⟨torusTwoProj.toMultiplicative,
          continuous_ofAdd.comp (continuous_torusTwoProj.comp continuous_toAdd)⟩)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

private lemma charPair_torusTwoProj (v : Fin 2 → ℝ) (y : DualGroup TorusTwo) :
    charPair (torusTwoProj v) y =
      AddCircle.toCircle
        ((torusTwoDualFreq y 0 * v 0 + torusTwoDualFreq y 1 * v 1 : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 : charPair (torusTwoProj v) y =
      charPair v (piRealDualEquiv 2 (torusTwoDualFreq y)) := by
    have h2 : Additive.ofMul ((Additive.toMul y).comp
        ⟨torusTwoProj.toMultiplicative,
          continuous_ofAdd.comp (continuous_torusTwoProj.comp continuous_toAdd)⟩) =
        piRealDualEquiv 2 (torusTwoDualFreq y) :=
      ((piRealDualEquiv 2).apply_symm_apply _).symm
    rw [← h2]; rfl
  rw [h1, charPair_piRealDualEquiv, Fin.sum_univ_two]

private lemma lcaCharFun_map_torusTwoProj (μ : Measure (Fin 2 → ℝ))
    (y : DualGroup TorusTwo) :
    lcaCharFun (μ.map torusTwoProj) y =
      lcaCharFun μ (piRealDualEquiv 2 (torusTwoDualFreq y)) := by
  rw [lcaCharFun_map_continuousAddMonoidHom torusTwoProj continuous_torusTwoProj]
  congr 1
  exact dualGroup_ext fun v ↦ by
    change charPair (torusTwoProj v) y = _
    rw [charPair_torusTwoProj, charPair_piRealDualEquiv, Fin.sum_univ_two]

private lemma torusTwoDualFreq_injective : Injective torusTwoDualFreq := by
  intro y₁ y₂ h
  refine dualGroup_ext fun θ ↦ ?_
  obtain ⟨v, rfl⟩ := surjective_torusTwoProj θ
  rw [charPair_torusTwoProj, charPair_torusTwoProj, h]

private lemma eq_zero_of_forall_mul_mem_zmultiples_one {c : ℝ}
    (h : ∀ t : ℝ, c * t ∈ AddSubgroup.zmultiples (1 : ℝ)) : c = 0 := by
  by_contra hc
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (h ((2 * c)⁻¹))
  rw [zsmul_one] at hk
  have h1 : c * (2 * c)⁻¹ = 1 / 2 := by field_simp [hc]
  have h2 : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
  omega

/-- Adjoint action of `torusTwoAut` on dual frequencies:
$\tilde{\alpha}(m, n) = (-m + n, m - 2n)$ (`main.tex` line 500). -/
theorem torusTwoDualFreq_adjointAut_torusTwoAut (y : DualGroup TorusTwo) :
    torusTwoDualFreq (adjointAut torusTwoAut y) =
      ![-torusTwoDualFreq y 0 + torusTwoDualFreq y 1,
        torusTwoDualFreq y 0 - 2 * torusTwoDualFreq y 1] := by
  have hall : ∀ v : Fin 2 → ℝ,
      AddCircle.toCircle
        ((torusTwoDualFreq (adjointAut torusTwoAut y) 0 * v 0 +
          torusTwoDualFreq (adjointAut torusTwoAut y) 1 * v 1 : ℝ) : AddCircle (1 : ℝ)) =
      AddCircle.toCircle
        (((-torusTwoDualFreq y 0 + torusTwoDualFreq y 1) * v 0 +
          (torusTwoDualFreq y 0 - 2 * torusTwoDualFreq y 1) * v 1 : ℝ) : AddCircle (1 : ℝ)) := by
    intro v
    rw [← charPair_torusTwoProj, charPair_adjointAut]
    have hproj : torusTwoAut (torusTwoProj v) =
        torusTwoProj ![-v 0 + v 1, v 0 - 2 * v 1] := by
      ext i
      match i with
      | 0 =>
        rw [torusTwoAut_apply_zero]
        change ((-v 0 : ℝ) : AddCircle (1 : ℝ)) + ((v 1 : ℝ) : AddCircle (1 : ℝ)) =
          (((-v 0 + v 1 : ℝ) : AddCircle (1 : ℝ)))
        rfl
      | 1 =>
        rw [torusTwoAut_apply_one]
        have hz : ((2 : ℤ) • ((v 1 : ℝ) : AddCircle (1 : ℝ))) =
            (((2 : ℝ) * v 1 : ℝ) : AddCircle (1 : ℝ)) := by
          rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]; norm_num
        change ((v 0 : ℝ) : AddCircle (1 : ℝ)) - (2 : ℤ) • ((v 1 : ℝ) : AddCircle (1 : ℝ)) =
          (((v 0 - 2 * v 1 : ℝ) : AddCircle (1 : ℝ)))
        rw [hz]; rfl
    rw [hproj, charPair_torusTwoProj]
    congr 2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  ext i; fin_cases i
  · change torusTwoDualFreq (adjointAut torusTwoAut y) 0 =
      -torusTwoDualFreq y 0 + torusTwoDualFreq y 1
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_mul_mem_zmultiples_one fun t ↦ ?_
    have hv := AddCircle.injective_toCircle one_ne_zero (hall ![t, 0])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero] at hv
    rw [QuotientAddGroup.eq] at hv; convert AddSubgroup.neg_mem _ hv using 1; ring
  · change torusTwoDualFreq (adjointAut torusTwoAut y) 1 =
      torusTwoDualFreq y 0 - 2 * torusTwoDualFreq y 1
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_mul_mem_zmultiples_one fun t ↦ ?_
    have hv := AddCircle.injective_toCircle one_ne_zero (hall ![0, t])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_add] at hv
    rw [QuotientAddGroup.eq] at hv; convert AddSubgroup.neg_mem _ hv using 1; ring

/-- Standard centered Gaussian distribution on $\mathbb{R}^2$ with covariance
$(2\pi^2)^{-1} I_2$. -/
def stdRealGaussian2 : Measure (Fin 2 → ℝ) :=
  ((gaussianReal 0 (gaussVar 1)).prod (gaussianReal 0 (gaussVar 1))).map
    (fun p : ℝ × ℝ ↦ ![p.1, p.2])

/-- Shear automorphism on $\mathbb{R}^2$ sending $(v_0, v_1) \mapsto (v_0, -v_0 + v_1)$. -/
def realShearB : (Fin 2 → ℝ) ≃ₜ+ (Fin 2 → ℝ) where
  toFun v := ![v 0, -v 0 + v 1]
  invFun w := ![w 0, w 0 + w 1]
  left_inv v := by
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  right_inv w := by
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  map_add' v₁ v₂ := by
    ext i; fin_cases i
    · simp [Matrix.cons_val_zero]
    · simp [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 0).neg.add (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 0).add (continuous_apply 1)

private lemma continuous_pairToFin2 : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

private instance instIsProbabilityMeasureStdRealGaussian2 :
    IsProbabilityMeasure stdRealGaussian2 :=
  (Measure.isProbabilityMeasure_map_iff continuous_pairToFin2.measurable.aemeasurable).mpr
    inferInstance

private lemma isLCAGaussian_stdRealGaussian2 : IsLCAGaussian stdRealGaussian2 := by
  let g1 : Measure ℝ := gaussianReal 0 (gaussVar 1)
  have _ : IsProbabilityMeasure g1 := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  let incl0 : ℝ →+ (Fin 2 → ℝ) :=
    { toFun := fun t ↦ ![t, 0], map_zero' := by ext i; fin_cases i <;> rfl,
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp }
  let incl1 : ℝ →+ (Fin 2 → ℝ) :=
    { toFun := fun t ↦ ![0, t], map_zero' := by ext i; fin_cases i <;> rfl,
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp }
  have hcont0 : Continuous incl0 :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
  have hcont1 : Continuous incl1 :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
  have hg (k : Fin 2) (incl : ℝ →+ (Fin 2 → ℝ)) (hc : Continuous incl)
      (hpair : ∀ (t : ℝ) (ξ : Fin 2 → ℝ),
        charPair (incl t) (piRealDualEquiv 2 ξ) =
          AddCircle.toCircle ((t * ξ k : ℝ) : AddCircle (1 : ℝ))) :
      IsLCAGaussian (g1.map incl) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance, 0,
      fun y ↦ (((piRealDualEquiv 2).symm y) k) ^ 2,
      ((continuous_apply k).comp (piRealDualEquiv 2).symm.continuous).pow 2,
      fun _ ↦ sq_nonneg _,
      fun u v ↦ by simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]; ring, fun y ↦ ?_⟩
    rw [charPair_zero_left, Circle.coe_one, one_mul, Complex.ofReal_exp]
    rw [lcaCharFun_gaussianReal_map incl hc 1 zero_le_one y ((piRealDualEquiv 2).symm y k)
      fun t ↦ ?_]
    · congr 2; push_cast; ring
    · have hy : y = piRealDualEquiv 2 ((piRealDualEquiv 2).symm y) :=
        ((piRealDualEquiv 2).apply_symm_apply y).symm
      conv_lhs => rw [hy]
      exact hpair t ((piRealDualEquiv 2).symm y)
  have hg0 := hg 0 incl0 hcont0 fun t ξ ↦ by
    rw [charPair_piRealDualEquiv, Fin.sum_univ_two]; simp [incl0, mul_comm]
  have hg1 := hg 1 incl1 hcont1 fun t ξ ↦ by
    rw [charPair_piRealDualEquiv, Fin.sum_univ_two]; simp [incl1, mul_comm]
  have hconv : (g1.map incl0) ∗ (g1.map incl1) = stdRealGaussian2 := by
    rw [Measure.conv, Measure.map_prod_map _ _ hcont0.measurable hcont1.measurable,
      Measure.map_map measurable_add (hcont0.measurable.prodMap hcont1.measurable)]
    congr 1; ext ⟨a, b⟩ i; fin_cases i <;> simp [incl0, incl1]
  rw [← hconv]; exact hg0.conv hg1

private lemma lcaCharFun_stdRealGaussian2 (ξ : Fin 2 → ℝ) :
    lcaCharFun stdRealGaussian2 (piRealDualEquiv 2 ξ) =
      Complex.exp (-(ξ 0 ^ 2 + ξ 1 ^ 2)) := by
  let g1 : Measure ℝ := gaussianReal 0 (gaussVar 1)
  have hmeas : AEStronglyMeasurable
      (fun x : Fin 2 → ℝ ↦ (charPair x (piRealDualEquiv 2 ξ) : ℂ))
      ((gaussianReal 0 (gaussVar 1)).prod (gaussianReal 0 (gaussVar 1)) |>.map
        (fun p : ℝ × ℝ ↦ ![p.1, p.2])) :=
    ((continuous_subtype_val : Continuous (fun z : Circle ↦ (z : ℂ))).comp
      (continuous_charPair_left _)).aestronglyMeasurable
  rw [stdRealGaussian2, lcaCharFun_def,
    integral_map continuous_pairToFin2.measurable.aemeasurable hmeas]
  have hprod : (fun p : ℝ × ℝ ↦ (charPair (![p.1, p.2] : Fin 2 → ℝ) (piRealDualEquiv 2 ξ) : ℂ)) =
      fun p : ℝ × ℝ ↦
        (AddCircle.toCircle ((ξ 0 * p.1 : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (AddCircle.toCircle ((ξ 1 * p.2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) := by
    ext ⟨a, b⟩
    rw [charPair_piRealDualEquiv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, QuotientAddGroup.mk_add, AddCircle.toCircle_add, Circle.coe_mul]
  rw [hprod, integral_prod_mul
    (fun a : ℝ ↦ (AddCircle.toCircle ((ξ 0 * a : ℝ) : AddCircle (1 : ℝ)) : ℂ))
    (fun b : ℝ ↦ (AddCircle.toCircle ((ξ 1 * b : ℝ) : AddCircle (1 : ℝ)) : ℂ))]
  have hc (c : ℝ) :
      ∫ t : ℝ, (AddCircle.toCircle ((c * t : ℝ) : AddCircle (1 : ℝ)) : ℂ) ∂g1 =
        Complex.exp (-(c ^ 2)) := by
    have h1 := lcaCharFun_gaussianReal_std 1 zero_le_one c
    rw [lcaCharFun_def] at h1
    simpa [g1, charPair_realSelfDualEquiv, mul_comm] using h1
  rw [hc (ξ 0), hc (ξ 1), ← Complex.exp_add]
  congr 1; ring

/-- Centered Gaussian distribution $\mu_1$ on $\mathbb{T}^2$ with covariance matrix
$A_1 = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}$ (`main.tex` lines 507–511). -/
def torusTwoGaussian₁ : Measure TorusTwo :=
  (stdRealGaussian2.map realShearB).map torusTwoProj

/-- Centered Gaussian distribution $\mu_2$ on $\mathbb{T}^2$ with covariance matrix
$A_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ (`main.tex` lines 508–511). -/
def torusTwoGaussian₂ : Measure TorusTwo :=
  stdRealGaussian2.map torusTwoProj

instance instIsProbabilityMeasureTorusTwoGaussian₁ : IsProbabilityMeasure torusTwoGaussian₁ := by
  rw [torusTwoGaussian₁]
  exact (Measure.isProbabilityMeasure_map_iff continuous_torusTwoProj.measurable.aemeasurable).mpr
    ((Measure.isProbabilityMeasure_map_iff realShearB.continuous.measurable.aemeasurable).mpr
      inferInstance)

instance instIsProbabilityMeasureTorusTwoGaussian₂ : IsProbabilityMeasure torusTwoGaussian₂ := by
  rw [torusTwoGaussian₂]
  exact (Measure.isProbabilityMeasure_map_iff continuous_torusTwoProj.measurable.aemeasurable).mpr
    inferInstance

theorem isLCAGaussian_torusTwoGaussian₁ : IsLCAGaussian torusTwoGaussian₁ := by
  rw [torusTwoGaussian₁]
  exact (isLCAGaussian_stdRealGaussian2.map_continuousAddMonoidHom
    realShearB.toAddMonoidHom realShearB.continuous).map_continuousAddMonoidHom
    torusTwoProj continuous_torusTwoProj

theorem isLCAGaussian_torusTwoGaussian₂ : IsLCAGaussian torusTwoGaussian₂ := by
  rw [torusTwoGaussian₂]
  exact isLCAGaussian_stdRealGaussian2.map_continuousAddMonoidHom
    torusTwoProj continuous_torusTwoProj

/-- $\hat{\mu}_1(y) = \exp(-\langle A_1 y, y\rangle) = \exp(-((y_0 - y_1)^2 + y_1^2))$
(`main.tex` line 511). -/
theorem lcaCharFun_torusTwoGaussian₁ (y : DualGroup TorusTwo) :
    lcaCharFun torusTwoGaussian₁ y =
      Complex.exp (-((torusTwoDualFreq y 0 - torusTwoDualFreq y 1) ^ 2 +
        (torusTwoDualFreq y 1) ^ 2)) := by
  let ξ : Fin 2 → ℝ := torusTwoDualFreq y
  rw [torusTwoGaussian₁, lcaCharFun_map_torusTwoProj, lcaCharFun_map_aut]
  have hadj : adjointAut realShearB (piRealDualEquiv 2 ξ) =
      piRealDualEquiv 2 ![ξ 0 - ξ 1, ξ 1] := by
    refine dualGroup_ext fun v ↦ ?_
    rw [charPair_adjointAut, charPair_piRealDualEquiv, charPair_piRealDualEquiv,
      Fin.sum_univ_two, Fin.sum_univ_two]
    congr 2
    simp only [realShearB, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hadj, lcaCharFun_stdRealGaussian2]; simp [ξ]

/-- $\hat{\mu}_2(y) = \exp(-\langle A_2 y, y\rangle) = \exp(-(y_0^2 + y_1^2))$
(`main.tex` line 511). -/
theorem lcaCharFun_torusTwoGaussian₂ (y : DualGroup TorusTwo) :
    lcaCharFun torusTwoGaussian₂ y =
      Complex.exp (-((torusTwoDualFreq y 0) ^ 2 + (torusTwoDualFreq y 1) ^ 2)) := by
  rw [torusTwoGaussian₂, lcaCharFun_map_torusTwoProj, lcaCharFun_stdRealGaussian2]

/-- Direct verification that $(\mu_1, \mu_2)$ satisfies Feldman's characteristic-function
functional equation with respect to $\alpha = \begin{pmatrix} -1 & 1 \\ 1 & -2 \end{pmatrix}$
(`main.tex` line 514). -/
theorem charFunFunctionalEq_torusTwoGaussian :
    CharFunFunctionalEq torusTwoAut torusTwoGaussian₁ torusTwoGaussian₂ := by
  intro u v
  rw [lcaCharFun_torusTwoGaussian₁, lcaCharFun_torusTwoGaussian₂,
    lcaCharFun_torusTwoGaussian₁, lcaCharFun_torusTwoGaussian₂,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply,
    torusTwoDualFreq_adjointAut_torusTwoAut, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast; ring

theorem isSymmetricCondDistrib_torusTwoGaussian :
    IsSymmetricCondDistrib (fun p : TorusTwo × TorusTwo ↦ p.1 + torusTwoAut p.2)
      (fun p : TorusTwo × TorusTwo ↦ p.1 + p.2)
      (torusTwoGaussian₁.prod torusTwoGaussian₂) :=
  (isSymmetricCondDistrib_prod_iff torusTwoAut torusTwoGaussian₁ torusTwoGaussian₂).mpr
    charFunFunctionalEq_torusTwoGaussian

private lemma hasNonzeroACPart_pushforward_torusTwo {ν : Measure (Fin 2 → ℝ)}
    (hpos : ∀ B : Set (Fin 2 → ℝ), MeasurableSet B → 0 < volume B → 0 < ν B) :
    HasNonzeroACPart (ν.map torusTwoProj) (haarDist TorusTwo) := by
  let m0 : Measure TorusTwo := Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (1 : ℝ)))
  have hm0_haar : m0.IsAddHaarMeasure := inferInstance
  rw [hasNonzeroACPart_iff_of_isAddHaarMeasure (ν.map torusTwoProj) (haarDist TorusTwo) m0]
  intro ⟨S, hS_meas, hνS, hmS⟩
  let I₀ : Set (Fin 2 → ℝ) := Set.pi univ fun _ : Fin 2 ↦ Ioc (0 : ℝ) 1
  have hI₀_meas : MeasurableSet I₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hmap_m0 : (volume.restrict I₀).map torusTwoProj = m0 := by
    have hvol_pi : (volume.restrict I₀ : Measure (Fin 2 → ℝ)) =
        Measure.pi fun _ : Fin 2 ↦ (volume.restrict (Ioc (0 : ℝ) 1) : Measure ℝ) := by
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [hvol_pi]
    change (Measure.pi fun _ : Fin 2 ↦ (volume.restrict (Ioc (0 : ℝ) 1) : Measure ℝ)).map
      (fun (v : Fin 2 → ℝ) (i : Fin 2) ↦ ((v i : ℝ) : AddCircle (1 : ℝ))) = m0
    rw [Measure.pi_map_pi fun _ ↦ QuotientAddGroup.continuous_mk.measurable.aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ by
      simpa [zero_add] using (AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0).map_eq)
  have hnull_compl : volume (I₀ ∩ torusTwoProj ⁻¹' Sᶜ) = 0 := by
    have h1 : (volume.restrict I₀) (torusTwoProj ⁻¹' Sᶜ) = m0 Sᶜ := by
      rw [← hmap_m0, Measure.map_apply continuous_torusTwoProj.measurable hS_meas.compl]
    rw [hmS, Measure.restrict_apply (continuous_torusTwoProj.measurable hS_meas.compl)] at h1
    rwa [Set.inter_comm] at h1
  have hI₀_vol : volume I₀ = 1 := by
    rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Ioc]
  have hB_pos : 0 < volume (I₀ ∩ torusTwoProj ⁻¹' S) := by
    have hunion : I₀ = (I₀ ∩ torusTwoProj ⁻¹' S) ∪ (I₀ ∩ torusTwoProj ⁻¹' Sᶜ) := by ext v; simp
    have hle : volume I₀ ≤
        volume (I₀ ∩ torusTwoProj ⁻¹' S) + volume (I₀ ∩ torusTwoProj ⁻¹' Sᶜ) := by
      conv_lhs => rw [hunion]
      exact measure_union_le _ _
    rw [hI₀_vol, hnull_compl, add_zero] at hle
    exact zero_lt_one.trans_le hle
  have hν_pos := hpos (I₀ ∩ torusTwoProj ⁻¹' S)
    (hI₀_meas.inter (continuous_torusTwoProj.measurable hS_meas)) hB_pos
  have hsub : ν (I₀ ∩ torusTwoProj ⁻¹' S) ≤ (ν.map torusTwoProj) S := by
    rw [Measure.map_apply continuous_torusTwoProj.measurable hS_meas]
    exact measure_mono inter_subset_right
  exact (hν_pos.trans_le hsub).ne' hνS

private def pairFin2MeasEquiv : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  measurable_toFun := continuous_pairToFin2.measurable
  measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)

private lemma map_pairFin2MeasEquiv_prod_volume :
    (volume.prod volume).map pairFin2MeasEquiv = (volume : Measure (Fin 2 → ℝ)) := by
  have hpi : (volume : Measure (Fin 2 → ℝ)) = Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ) :=
    volume_pi
  rw [hpi]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply pairFin2MeasEquiv.measurable (MeasurableSet.univ_pi hs)]
  have hpre : pairFin2MeasEquiv ⁻¹' Set.pi univ s = s 0 ×ˢ s 1 := by
    ext ⟨a, b⟩; simp [pairFin2MeasEquiv, Fin.forall_fin_two]
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

private lemma stdRealGaussian2_pos_of_volume_pos {B : Set (Fin 2 → ℝ)}
    (hB_meas : MeasurableSet B) (hB_pos : 0 < volume B) : 0 < stdRealGaussian2 B := by
  let v : ℝ≥0 := gaussVar 1
  have hv : v ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_inj, NNReal.coe_zero, coe_gaussVar zero_le_one]
    exact one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero))
  have hg_wd : gaussianReal 0 v = volume.withDensity (gaussianPDF 0 v) :=
    Measure.ext fun s hs ↦ by rw [gaussianReal_apply 0 hv s, withDensity_apply _ hs]
  let A : Set (ℝ × ℝ) := pairFin2MeasEquiv ⁻¹' B
  have hA_meas : MeasurableSet A := pairFin2MeasEquiv.measurable hB_meas
  have hA_pos : 0 < (volume.prod volume) A := by
    rw [← map_pairFin2MeasEquiv_prod_volume,
      Measure.map_apply pairFin2MeasEquiv.measurable hB_meas] at hB_pos
    exact hB_pos
  rw [stdRealGaussian2, Measure.map_apply continuous_pairToFin2.measurable hB_meas]
  change 0 < ((gaussianReal 0 v).prod (gaussianReal 0 v)) A
  rw [hg_wd, Measure.prod_apply hA_meas]
  have hinner : ∀ x : ℝ, (volume.withDensity (gaussianPDF 0 v)) (Prod.mk x ⁻¹' A) =
      ∫⁻ y, (Prod.mk x ⁻¹' A).indicator (gaussianPDF 0 v) y := fun x ↦ by
    rw [withDensity_apply _ (measurable_prodMk_left hA_meas),
      ← lintegral_indicator (measurable_prodMk_left hA_meas)]
  have hF_meas : Measurable (fun x : ℝ ↦
      ∫⁻ y, (Prod.mk x ⁻¹' A).indicator (gaussianPDF 0 v) y) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ A.indicator (fun q : ℝ × ℝ ↦ gaussianPDF 0 v q.2) p) :=
      ((measurable_gaussianPDF 0 v).comp measurable_snd).indicator hA_meas
    exact h1.lintegral_prod_right'
  simp_rw [hinner]
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 v) hF_meas]
  simp only [Pi.mul_apply]
  have h2d : (∫⁻ x : ℝ, gaussianPDF 0 v x *
      ∫⁻ y : ℝ, (Prod.mk x ⁻¹' A).indicator (gaussianPDF 0 v) y) =
      ∫⁻ p in A, gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2 ∂(volume.prod volume) := by
    rw [← lintegral_indicator hA_meas, lintegral_prod]
    · refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_const_mul _ ((measurable_gaussianPDF 0 v).indicator
        (measurable_prodMk_left hA_meas))]
      refine lintegral_congr fun y ↦ ?_
      by_cases hp : (x, y) ∈ A <;> simp [hp]
    · exact (((measurable_gaussianPDF 0 v).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 v).comp measurable_snd)).indicator hA_meas |>.aemeasurable
  rw [h2d]
  refine (setLIntegral_pos_iff (((measurable_gaussianPDF 0 v).comp measurable_fst).mul
    ((measurable_gaussianPDF 0 v).comp measurable_snd))).mpr ?_
  have hsupp : Function.support (gaussianPDF 0 v ∘ Prod.fst * gaussianPDF 0 v ∘ Prod.snd) =
      Set.univ := by
    ext p; simp [(gaussianPDF_pos 0 hv p.1).ne', (gaussianPDF_pos 0 hv p.2).ne']
  rwa [hsupp, Set.univ_inter]

/-- Condition (iii) holds for $\mu_1$: $\mu_1$ has a non-zero absolutely continuous component
with respect to $m_{\mathbb{T}^2}$ (`main.tex` line 515). -/
theorem hasNonzeroACPart_torusTwoGaussian₁ :
    HasNonzeroACPart torusTwoGaussian₁ (haarDist TorusTwo) := by
  have hshear_meas : Measurable (realShearB : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
    realShearB.continuous.measurable
  rw [torusTwoGaussian₁]
  refine hasNonzeroACPart_pushforward_torusTwo fun B hB_meas hB_pos ↦ ?_
  rw [Measure.map_apply hshear_meas hB_meas]
  refine stdRealGaussian2_pos_of_volume_pos (hshear_meas hB_meas) ?_
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.1 + p.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_fst.neg.add measurable_snd)
  have hshear_map : (volume.prod volume).map f = volume.prod volume := by
    ext U hU
    rw [Measure.map_apply hf hU, Measure.prod_apply (hf hU), Measure.prod_apply hU]
    refine lintegral_congr fun a ↦ ?_
    have hpre : Prod.mk a ⁻¹' (f ⁻¹' U) =
        (fun b : ℝ ↦ (-a) + b) ⁻¹' (Prod.mk a ⁻¹' U) := by ext b; simp [f]
    rw [hpre, measure_preimage_add volume (-a) _]
  have hmap_vol : volume.map (realShearB : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = volume := by
    rw [← map_pairFin2MeasEquiv_prod_volume,
      Measure.map_map hshear_meas pairFin2MeasEquiv.measurable]
    have hcomp : (realShearB : (Fin 2 → ℝ) → (Fin 2 → ℝ)) ∘ pairFin2MeasEquiv =
        pairFin2MeasEquiv ∘ f := by
      ext ⟨a, b⟩ i; fin_cases i <;> simp [f, realShearB, pairFin2MeasEquiv]
    rw [hcomp, ← Measure.map_map pairFin2MeasEquiv.measurable hf, hshear_map]
  have hpre_vol : volume ((realShearB : (Fin 2 → ℝ) → (Fin 2 → ℝ)) ⁻¹' B) = volume B := by
    rw [← Measure.map_apply hshear_meas hB_meas, hmap_vol]
  rwa [hpre_vol]

/-- Condition (iii) holds for $\mu_2$: $\mu_2$ has a non-zero absolutely continuous component
with respect to $m_{\mathbb{T}^2}$ (`main.tex` line 515). -/
theorem hasNonzeroACPart_torusTwoGaussian₂ :
    HasNonzeroACPart torusTwoGaussian₂ (haarDist TorusTwo) := by
  rw [torusTwoGaussian₂]
  exact hasNonzeroACPart_pushforward_torusTwo fun _ hB hpos ↦
    stdRealGaussian2_pos_of_volume_pos hB hpos

/-- $\mu_1$ is not a shifted Haar distribution of any compact open subgroup of $\mathbb{T}^2$
(`main.tex` line 516). -/
theorem torusTwoGaussian₁_ne_subgroupHaar_conv_dirac
    (G : OpenAddSubgroup TorusTwo) (x : TorusTwo) :
    torusTwoGaussian₁ ≠ subgroupHaar G.toAddSubgroup ∗ Measure.dirac x := by
  have hx₀ : (![((1 / 2 : ℝ) : AddCircle (1 : ℝ)), 0] : TorusTwo) ≠ 0 := by
    intro h0
    have hc : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun h0 0
    rw [AddCircle.coe_eq_zero_iff] at hc
    rcases hc with ⟨k, hk⟩
    rw [zsmul_one] at hk
    have h2 : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
    omega
  obtain ⟨y₀, hy₀_pair⟩ := exists_charPair_ne_one_of_ne_zero hx₀
  have hy₀ : y₀ ≠ 0 := fun h0 ↦ hy₀_pair (by rw [h0, charPair_zero_right])
  have hfreq_ne : torusTwoDualFreq y₀ ≠ 0 := fun h0 ↦
    hy₀ (torusTwoDualFreq_injective (h0.trans (map_zero torusTwoDualFreq).symm))
  have hpos : 0 < (torusTwoDualFreq y₀ 0 - torusTwoDualFreq y₀ 1) ^ 2 +
      (torusTwoDualFreq y₀ 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : torusTwoDualFreq y₀ 1 = 0 := by
      nlinarith [sq_nonneg (torusTwoDualFreq y₀ 0 - torusTwoDualFreq y₀ 1)]
    have h0 : torusTwoDualFreq y₀ 0 = 0 := by
      nlinarith [sq_nonneg (torusTwoDualFreq y₀ 0 - torusTwoDualFreq y₀ 1)]
    exact hfreq_ne (funext fun i ↦ by fin_cases i <;> assumption)
  intro heq
  have hrhs : ‖lcaCharFun (subgroupHaar G.toAddSubgroup ∗ Measure.dirac x) y₀‖ = 0 ∨
      ‖lcaCharFun (subgroupHaar G.toAddSubgroup ∗ Measure.dirac x) y₀‖ = 1 := by
    rw [lcaCharFun_conv, lcaCharFun_dirac, norm_mul, Circle.norm_coe, mul_one]
    by_cases hyG : y₀ ∈ annihilatorDual G.toAddSubgroup
    · right; rw [(lcaCharFun_subgroupHaar G.toAddSubgroup y₀).1 hyG, norm_one]
    · left; rw [(lcaCharFun_subgroupHaar G.toAddSubgroup y₀).2 hyG, norm_zero]
  have hlhs : ‖lcaCharFun torusTwoGaussian₁ y₀‖ =
      Real.exp (-((torusTwoDualFreq y₀ 0 - torusTwoDualFreq y₀ 1) ^ 2 +
        (torusTwoDualFreq y₀ 1) ^ 2)) := by
    rw [lcaCharFun_torusTwoGaussian₁, Complex.norm_exp]
    norm_cast
  have hlt1 : ‖lcaCharFun torusTwoGaussian₁ y₀‖ < 1 := by
    rw [hlhs, Real.exp_lt_one_iff]; linarith
  have hgt0 : 0 < ‖lcaCharFun torusTwoGaussian₁ y₀‖ := by
    rw [hlhs]; exact Real.exp_pos _
  rw [heq] at hlt1 hgt0
  rcases hrhs with h0 | h1 <;> linarith

end TorusTwoExample

/-! ### 3. Remark 3.4, Example 3: Rational $\mathbf{a}$-Adic Solenoid $\Sigma_{\mathbf{a}}$ -/

section RatSolenoidExample

/-- The rational numbers $\mathbb{Q}$ equipped with the discrete topology, serving as the
Pontryagin dual of the $\mathbf{a}$-adic solenoid $\Sigma_{\mathbf{a}}$ for
$\mathbf{a} = (2, 3, 4, \dots)$ (`main.tex` line 537). -/
@[ext]
structure DiscreteRat : Type where
  /-- Underlying rational number. -/
  val : ℚ

instance : Zero DiscreteRat := ⟨⟨0⟩⟩
instance : Add DiscreteRat := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance : Neg DiscreteRat := ⟨fun a ↦ ⟨-a.val⟩⟩
instance : Sub DiscreteRat := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance : SMul ℕ DiscreteRat := ⟨fun n a ↦ ⟨n • a.val⟩⟩
instance : SMul ℤ DiscreteRat := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance instAddCommGroupDiscreteRat : AddCommGroup DiscreteRat where
  add_assoc a b c := DiscreteRat.ext (add_assoc a.val b.val c.val)
  zero_add a := DiscreteRat.ext (zero_add a.val)
  add_zero a := DiscreteRat.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := DiscreteRat.ext (zero_nsmul a.val)
  nsmul_succ n a := DiscreteRat.ext (succ_nsmul a.val n)
  neg_add_cancel a := DiscreteRat.ext (neg_add_cancel a.val)
  add_comm a b := DiscreteRat.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := DiscreteRat.ext (sub_eq_add_neg a.val b.val)
  zsmul n a := n • a
  zsmul_zero' a := DiscreteRat.ext (zero_zsmul a.val)
  zsmul_succ' n a := DiscreteRat.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := DiscreteRat.ext (SubNegMonoid.zsmul_neg' n a.val)

instance instTopologicalSpaceDiscreteRat : TopologicalSpace DiscreteRat := ⊥
instance instDiscreteTopologyDiscreteRat : DiscreteTopology DiscreteRat := ⟨rfl⟩
instance instIsTopologicalAddGroupDiscreteRat : IsTopologicalAddGroup DiscreteRat := inferInstance

instance instCountableDiscreteRat : Countable DiscreteRat :=
  Function.Injective.countable (f := DiscreteRat.val) fun _ _ h ↦ DiscreteRat.ext h

instance instSecondCountableTopologyDiscreteRat : SecondCountableTopology DiscreteRat := by
  let b : Set (Set DiscreteRat) := Set.range (fun a : DiscreteRat ↦ ({a} : Set DiscreteRat))
  have hb : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨a, rfl⟩; exact isOpen_discrete _)
      (fun a _ haU _ ↦ ⟨{a}, ⟨a, rfl⟩, mem_singleton a, Set.singleton_subset_iff.mpr haU⟩)
  exact hb.secondCountableTopology (Set.countable_range _)

/-- The $\mathbf{a}$-adic solenoid $X = \Sigma_{\mathbf{a}}$ for $\mathbf{a} = (2, 3, 4, \dots)$,
realized as the Pontryagin dual of discrete $\mathbb{Q}$ (`main.tex` line 537). -/
abbrev RatSolenoid : Type := DualGroup DiscreteRat

instance instCompactSpaceRatSolenoid : CompactSpace RatSolenoid := by
  have _ : CompactSpace (PontryaginDual (Multiplicative DiscreteRat)) := inferInstance
  let hHomeo : RatSolenoid ≃ₜ PontryaginDual (Multiplicative DiscreteRat) :=
    { toFun := Additive.toMul, invFun := Additive.ofMul, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, continuous_toFun := continuous_toMul,
      continuous_invFun := continuous_ofMul }
  exact hHomeo.symm.compactSpace

instance instConnectedSpaceRatSolenoid : ConnectedSpace RatSolenoid := by
  have htf_bidual : IsMulTorsionFree
      (PontryaginDual (PontryaginDual (Multiplicative DiscreteRat))) := by
    refine ⟨fun n hn a b _ hab ↦ ?_⟩
    let e := PontryaginDual.evalEquiv (Multiplicative DiscreteRat)
    have hpow : (e.symm a / e.symm b) ^ n = 1 := by
      rw [div_pow, ← map_pow, ← map_pow, hab, div_self']
    have hnsmul : n • (Multiplicative.toAdd (e.symm a / e.symm b)).val = 0 :=
      congrArg DiscreteRat.val
        (show n • Multiplicative.toAdd (e.symm a / e.symm b) = 0 from hpow)
    rw [nsmul_eq_mul, mul_eq_zero] at hnsmul
    have hab1 : e.symm a / e.symm b = 1 := Multiplicative.toAdd.injective
      (DiscreteRat.ext (hnsmul.resolve_left (Nat.cast_ne_zero.mpr hn)))
    exact e.symm.injective (div_eq_one.mp hab1)
  have hconn_mul : ConnectedSpace (PontryaginDual (Multiplicative DiscreteRat)) :=
    (PontryaginDual.isMulTorsionFree_iff_connectedSpace
      (PontryaginDual (Multiplicative DiscreteRat))).mp htf_bidual
  let hHomeo : RatSolenoid ≃ₜ PontryaginDual (Multiplicative DiscreteRat) :=
    { toFun := Additive.toMul, invFun := Additive.ofMul, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, continuous_toFun := continuous_toMul,
      continuous_invFun := continuous_ofMul }
  exact hHomeo.symm.connectedSpace_iff.mpr hconn_mul

/-- Multiplication by a non-zero rational $q \in \mathbb{Q}^\times$ as a topological automorphism
of discrete $\mathbb{Q}$. -/
def discreteRatMulEquiv (q : ℚ) (hq : q ≠ 0) : DiscreteRat ≃ₜ+ DiscreteRat where
  toFun r := ⟨q * r.val⟩
  invFun r := ⟨q⁻¹ * r.val⟩
  left_inv r := DiscreteRat.ext (inv_mul_cancel_left₀ hq r.val)
  right_inv r := DiscreteRat.ext (mul_inv_cancel_left₀ hq r.val)
  map_add' r₁ r₂ := DiscreteRat.ext (mul_add q r₁.val r₂.val)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Topological automorphism of `RatSolenoid` dual to multiplication by $q \in \mathbb{Q}^\times$
(`main.tex` line 537). -/
def ratSolenoidMulAut (q : ℚ) (hq : q ≠ 0) : RatSolenoid ≃ₜ+ RatSolenoid :=
  adjointAut (discreteRatMulEquiv q hq)

private lemma bidualEquiv_symm_adjointAut_ratSolenoidMulAut (q : ℚ) (hq : q ≠ 0)
    (y : DualGroup RatSolenoid) :
    ((bidualEquiv DiscreteRat).symm (adjointAut (ratSolenoidMulAut q hq) y)).val =
      q * ((bidualEquiv DiscreteRat).symm y).val := by
  have heq : (bidualEquiv DiscreteRat).symm (adjointAut (ratSolenoidMulAut q hq) y) =
      discreteRatMulEquiv q hq ((bidualEquiv DiscreteRat).symm y) := by
    by_contra hne
    obtain ⟨χ, hχ⟩ := exists_charPair_ne_one_of_ne_zero (sub_ne_zero.mpr hne)
    apply hχ
    rw [charPair_sub_left, charPair_bidualEquiv_symm, charPair_adjointAut]
    have hadj : charPair (ratSolenoidMulAut q hq χ) y =
        charPair (discreteRatMulEquiv q hq ((bidualEquiv DiscreteRat).symm y)) χ := by
      have hb : y = bidualEquiv DiscreteRat ((bidualEquiv DiscreteRat).symm y) :=
        ((bidualEquiv DiscreteRat).apply_symm_apply y).symm
      conv_lhs => rw [hb]
      rw [charPair_bidualEquiv, ratSolenoidMulAut, charPair_adjointAut]
    rw [hadj, mul_inv_cancel]
  exact congrArg DiscreteRat.val heq

/-- Proof witness that $-2 \ne 0$ in $\mathbb{Q}$. -/
lemma neg_two_ne_zero : (-2 : ℚ) ≠ 0 := by norm_num

/-- $I + \alpha \in \mathrm{Aut}(X)$ for multiplication by any $q \in \mathbb{Q}^\times$ with
$q \ne -1$ on `RatSolenoid` (`main.tex` lines 539–540). -/
theorem isTopAut_id_add_ratSolenoidMulAut_of_ne (q : ℚ) (hq : q ≠ 0) (hq1 : q ≠ -1) :
    IsTopAut (fun x : RatSolenoid ↦ x + ratSolenoidMulAut q hq x) := by
  rw [isTopAut_id_add_iff_adjointAut]
  have h1q : (1 + q : ℚ) ≠ 0 := fun h ↦ hq1 (by linarith)
  let e : DualGroup RatSolenoid ≃ₜ+ DualGroup RatSolenoid :=
    ((bidualEquiv DiscreteRat).symm.trans (discreteRatMulEquiv (1 + q) h1q)).trans
      (bidualEquiv DiscreteRat)
  refine ⟨e, funext fun y ↦ ?_⟩
  apply (bidualEquiv DiscreteRat).symm.injective
  apply DiscreteRat.ext
  have he : ((bidualEquiv DiscreteRat).symm (e y)).val =
      (1 + q) * ((bidualEquiv DiscreteRat).symm y).val := by simp [e, discreteRatMulEquiv]
  have hadd : ∀ a b : DiscreteRat, (a + b).val = a.val + b.val := fun _ _ ↦ rfl
  rw [he, map_add, hadd, bidualEquiv_symm_adjointAut_ratSolenoidMulAut]
  ring

/-- $I + \alpha \in \mathrm{Aut}(X)$ for $\alpha = -2$ on `RatSolenoid` (`main.tex` line 540). -/
theorem isTopAut_id_add_ratSolenoidMulAut :
    IsTopAut (fun x : RatSolenoid ↦ x + ratSolenoidMulAut (-2) neg_two_ne_zero x) :=
  isTopAut_id_add_ratSolenoidMulAut_of_ne (-2) neg_two_ne_zero (by norm_num)

/-- $I - \alpha \in \mathrm{Aut}(X)$ for multiplication by any $q \in \mathbb{Q}^\times$ with
$q \ne 1$ on `RatSolenoid` (`main.tex` lines 539–540). -/
theorem isTopAut_id_sub_ratSolenoidMulAut_of_ne (q : ℚ) (hq : q ≠ 0) (hq1 : q ≠ 1) :
    IsTopAut (fun x : RatSolenoid ↦ x - ratSolenoidMulAut q hq x) := by
  rw [isTopAut_id_sub_iff_adjointAut]
  have h1q : (1 - q : ℚ) ≠ 0 := fun h ↦ hq1 (by linarith)
  let e : DualGroup RatSolenoid ≃ₜ+ DualGroup RatSolenoid :=
    ((bidualEquiv DiscreteRat).symm.trans (discreteRatMulEquiv (1 - q) h1q)).trans
      (bidualEquiv DiscreteRat)
  refine ⟨e, funext fun y ↦ ?_⟩
  apply (bidualEquiv DiscreteRat).symm.injective
  apply DiscreteRat.ext
  have he : ((bidualEquiv DiscreteRat).symm (e y)).val =
      (1 - q) * ((bidualEquiv DiscreteRat).symm y).val := by simp [e, discreteRatMulEquiv]
  have hsub : ∀ a b : DiscreteRat, (a - b).val = a.val - b.val := fun _ _ ↦ rfl
  rw [he, map_sub, hsub, bidualEquiv_symm_adjointAut_ratSolenoidMulAut]
  ring

/-- $I - \alpha \in \mathrm{Aut}(X)$ for $\alpha = -2$ on `RatSolenoid` (`main.tex` line 540). -/
theorem isTopAut_id_sub_ratSolenoidMulAut :
    IsTopAut (fun x : RatSolenoid ↦ x - ratSolenoidMulAut (-2) neg_two_ne_zero x) :=
  isTopAut_id_sub_ratSolenoidMulAut_of_ne (-2) neg_two_ne_zero (by norm_num)

private def discreteRatToRealMulHom : Multiplicative DiscreteRat →ₜ* Multiplicative ℝ where
  toFun r := Multiplicative.ofAdd ((Multiplicative.toAdd r).val : ℝ)
  map_one' := by
    change Multiplicative.ofAdd ((0 : DiscreteRat).val : ℝ) = 1
    have h0 : ((0 : DiscreteRat).val : ℝ) = 0 := by
      change ((0 : ℚ) : ℝ) = 0; exact Rat.cast_zero
    rw [h0]; rfl
  map_mul' r₁ r₂ := by
    change Multiplicative.ofAdd (((Multiplicative.toAdd r₁).val +
      (Multiplicative.toAdd r₂).val : ℚ) : ℝ) = _
    rw [Rat.cast_add, ofAdd_add]
  continuous_toFun := continuous_of_discreteTopology

/-- Canonical continuous winding homomorphism $\mathbb{R} \to \Sigma_{\mathbf{a}}$ sending
$t \in \mathbb{R}$ to the character $q \mapsto e^{2\pi i t q}$. -/
def ratSolenoidEmbed : ℝ →+ RatSolenoid where
  toFun t := Additive.ofMul
    (PontryaginDual.map discreteRatToRealMulHom
      (PontryaginDual.realCharacterHom (Multiplicative.ofAdd t)))
  map_zero' := by
    change Additive.ofMul (PontryaginDual.map discreteRatToRealMulHom
      (PontryaginDual.realCharacterHom 1)) = 0
    rw [_root_.map_one, _root_.map_one]; rfl
  map_add' t₁ t₂ := by
    change Additive.ofMul (PontryaginDual.map discreteRatToRealMulHom
      (PontryaginDual.realCharacterHom (Multiplicative.ofAdd t₁ * Multiplicative.ofAdd t₂))) = _
    rw [_root_.map_mul, _root_.map_mul]; rfl

private lemma continuous_ratSolenoidEmbed : Continuous ratSolenoidEmbed :=
  continuous_ofMul.comp (((PontryaginDual.map discreteRatToRealMulHom).comp
    PontryaginDual.realCharacterHom).continuous.comp continuous_ofAdd)

/-- Centered Gaussian distribution on `RatSolenoid` with variance parameter $\sigma \ge 0$
(`main.tex` lines 533–535). -/
def ratSolenoidGaussian (σ : ℝ) (_ : 0 ≤ σ) : Measure RatSolenoid :=
  (gaussianReal 0 (gaussVar σ)).map ratSolenoidEmbed

instance instIsProbabilityMeasureRatSolenoidGaussian (σ : ℝ) (hσ : 0 ≤ σ) :
    IsProbabilityMeasure (ratSolenoidGaussian σ hσ) := by
  have _ : IsProbabilityMeasure (gaussianReal 0 (gaussVar σ)) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  rw [ratSolenoidGaussian]
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_ratSolenoidEmbed.measurable.aemeasurable).mpr inferInstance

theorem isLCAGaussian_ratSolenoidGaussian (σ : ℝ) (hσ : 0 ≤ σ) :
    IsLCAGaussian (ratSolenoidGaussian σ hσ) := by
  let v : ℝ≥0 := gaussVar σ
  have _ : IsProbabilityMeasure (gaussianReal 0 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
  have hg : IsLCAGaussian (gaussianReal 0 v) := by
    refine ⟨inferInstance, 0, fun y ↦ σ * (realSelfDualEquiv.symm y) ^ 2,
      continuous_const.mul (realSelfDualEquiv.symm.continuous.pow 2),
      fun _ ↦ mul_nonneg hσ (sq_nonneg _),
      fun u w ↦ by simp only [map_add, map_sub]; ring, fun y ↦ ?_⟩
    rw [charPair_zero_left, Circle.coe_one, one_mul, Complex.ofReal_exp]
    have hy : y = realSelfDualEquiv (realSelfDualEquiv.symm y) :=
      (realSelfDualEquiv.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    rw [lcaCharFun_gaussianReal_std σ hσ (realSelfDualEquiv.symm y)]
    congr 2; push_cast; ring
  rw [ratSolenoidGaussian]
  exact hg.map_continuousAddMonoidHom ratSolenoidEmbed continuous_ratSolenoidEmbed

/-- $\hat{\mu}(y) = \exp(-\sigma y^2)$ for $y \in \mathbb{Q}$ (`main.tex` lines 543–545). -/
theorem lcaCharFun_ratSolenoidGaussian (σ : ℝ) (hσ : 0 ≤ σ) (y : DualGroup RatSolenoid) :
    lcaCharFun (ratSolenoidGaussian σ hσ) y =
      Complex.exp (-(σ * (((bidualEquiv DiscreteRat).symm y).val : ℝ) ^ 2)) := by
  rw [ratSolenoidGaussian]
  refine lcaCharFun_gaussianReal_map ratSolenoidEmbed continuous_ratSolenoidEmbed σ hσ y
    (((bidualEquiv DiscreteRat).symm y).val : ℝ) fun t ↦ ?_
  have hy : y = bidualEquiv DiscreteRat ((bidualEquiv DiscreteRat).symm y) :=
    ((bidualEquiv DiscreteRat).apply_symm_apply y).symm
  conv_lhs => rw [hy]
  rw [charPair_bidualEquiv]
  change PontryaginDual.realCharacterAt (Multiplicative.ofAdd t)
    (discreteRatToRealMulHom (Multiplicative.ofAdd ((bidualEquiv DiscreteRat).symm y))) = _
  rw [PontryaginDual.realCharacterAt_apply, toAdd_ofAdd]
  rfl

/-- General Remark 3.4(3) functional equation: for any $q \in \mathbb{Q}^\times$ and
$\sigma_1, \sigma_2 \ge 0$ with $\sigma_1 + q\sigma_2 = 0$, the Gaussian pair $(\mu_1, \mu_2)$ on
`RatSolenoid` satisfies Feldman's characteristic-function functional equation
(`main.tex` lines 542–548). -/
theorem charFunFunctionalEq_ratSolenoidGaussian_of_eq (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ : ℝ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hrel : σ₁ + (q : ℝ) * σ₂ = 0) :
    CharFunFunctionalEq (ratSolenoidMulAut q hq)
      (ratSolenoidGaussian σ₁ hσ₁) (ratSolenoidGaussian σ₂ hσ₂) := by
  intro u v
  rw [lcaCharFun_ratSolenoidGaussian, lcaCharFun_ratSolenoidGaussian,
    lcaCharFun_ratSolenoidGaussian, lcaCharFun_ratSolenoidGaussian,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_sub]
  have hadd : ∀ a b : DiscreteRat, ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) := fun a b ↦
    Rat.cast_add a.val b.val
  have hsub : ∀ a b : DiscreteRat, ((a - b).val : ℝ) = (a.val : ℝ) - (b.val : ℝ) := fun a b ↦
    Rat.cast_sub a.val b.val
  rw [hadd, hadd, hsub, hsub, bidualEquiv_symm_adjointAut_ratSolenoidMulAut]
  have hσ₁_eq : σ₁ = -(q : ℝ) * σ₂ := by linarith
  rw [hσ₁_eq]
  push_cast
  ring

/-- $(\mu_1, \mu_2)$ with $\sigma_1 = 2, \sigma_2 = 1$ satisfies Feldman's characteristic-function
functional equation for $\alpha = -2$ since $\sigma_1 + \alpha\sigma_2 = 0$
(`main.tex` lines 547–548). -/
theorem charFunFunctionalEq_ratSolenoidGaussian :
    CharFunFunctionalEq (ratSolenoidMulAut (-2) neg_two_ne_zero)
      (ratSolenoidGaussian 2 (by norm_num)) (ratSolenoidGaussian 1 zero_le_one) :=
  charFunFunctionalEq_ratSolenoidGaussian_of_eq (-2) neg_two_ne_zero 2 1 (by norm_num) zero_le_one
    (by norm_num)

/-- General Remark 3.4(3) conditional symmetry: for any $q \in \mathbb{Q}^\times$ and
$\sigma_1, \sigma_2 \ge 0$ with $\sigma_1 + q\sigma_2 = 0$, $L_2 = \xi_1 + q\xi_2$ has symmetric
conditional distribution given $L_1 = \xi_1 + \xi_2$ (`main.tex` lines 548–549). -/
theorem isSymmetricCondDistrib_ratSolenoidGaussian_of_eq (q : ℚ) (hq : q ≠ 0)
    (σ₁ σ₂ : ℝ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hrel : σ₁ + (q : ℝ) * σ₂ = 0) :
    IsSymmetricCondDistrib
      (fun p : RatSolenoid × RatSolenoid ↦ p.1 + ratSolenoidMulAut q hq p.2)
      (fun p : RatSolenoid × RatSolenoid ↦ p.1 + p.2)
      ((ratSolenoidGaussian σ₁ hσ₁).prod (ratSolenoidGaussian σ₂ hσ₂)) :=
  (isSymmetricCondDistrib_prod_iff (ratSolenoidMulAut q hq)
    (ratSolenoidGaussian σ₁ hσ₁) (ratSolenoidGaussian σ₂ hσ₂)).mpr
    (charFunFunctionalEq_ratSolenoidGaussian_of_eq q hq σ₁ σ₂ hσ₁ hσ₂ hrel)

theorem isSymmetricCondDistrib_ratSolenoidGaussian :
    IsSymmetricCondDistrib
      (fun p : RatSolenoid × RatSolenoid ↦ p.1 + ratSolenoidMulAut (-2) neg_two_ne_zero p.2)
      (fun p : RatSolenoid × RatSolenoid ↦ p.1 + p.2)
      ((ratSolenoidGaussian 2 (by norm_num)).prod (ratSolenoidGaussian 1 zero_le_one)) :=
  isSymmetricCondDistrib_ratSolenoidGaussian_of_eq (-2) neg_two_ne_zero 2 1 (by norm_num)
    zero_le_one (by norm_num)

theorem ratSolenoidGaussian_ne_subgroupHaar_conv_dirac (σ : ℝ) (hσ : 0 ≤ σ)
    (G : OpenAddSubgroup RatSolenoid) (x : RatSolenoid) :
    ratSolenoidGaussian σ hσ ≠ subgroupHaar G.toAddSubgroup ∗ Measure.dirac x := by
  let y₁ : DualGroup RatSolenoid := bidualEquiv DiscreteRat ⟨1⟩
  have hy₁_ne : y₁ ≠ 0 := by
    intro h0
    have hval := congrArg (fun z ↦ ((bidualEquiv DiscreteRat).symm z).val) h0
    rw [show (bidualEquiv DiscreteRat).symm y₁ = ⟨1⟩ from
      (bidualEquiv DiscreteRat).symm_apply_apply ⟨1⟩, map_zero] at hval
    exact one_ne_zero hval
  intro heq
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hG_top : G.toAddSubgroup = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hclopen : IsClopen (G : Set RatSolenoid) := ⟨G.isClosed, G.isOpen⟩
      exact SetLike.mem_coe.mp ((hclopen.eq_univ ⟨0, G.zero_mem⟩) ▸ Set.mem_univ z)
    have hnot_mem : y₁ ∉ annihilatorDual G.toAddSubgroup := by
      rw [hG_top, annihilatorDual_top, AddSubgroup.mem_bot]
      exact hy₁_ne
    have hlhs : lcaCharFun (ratSolenoidGaussian 0 hσ) y₁ = 1 := by
      rw [lcaCharFun_ratSolenoidGaussian]; simp
    have hrhs : lcaCharFun (subgroupHaar G.toAddSubgroup ∗ Measure.dirac x) y₁ = 0 := by
      rw [lcaCharFun_conv, (lcaCharFun_subgroupHaar G.toAddSubgroup y₁).2 hnot_mem, zero_mul]
    rw [heq, hrhs] at hlhs
    exact one_ne_zero hlhs.symm
  · have hrhs : ‖lcaCharFun (subgroupHaar G.toAddSubgroup ∗ Measure.dirac x) y₁‖ = 0 ∨
        ‖lcaCharFun (subgroupHaar G.toAddSubgroup ∗ Measure.dirac x) y₁‖ = 1 := by
      rw [lcaCharFun_conv, lcaCharFun_dirac, norm_mul, Circle.norm_coe, mul_one]
      by_cases hyG : y₁ ∈ annihilatorDual G.toAddSubgroup
      · right; rw [(lcaCharFun_subgroupHaar G.toAddSubgroup y₁).1 hyG, norm_one]
      · left; rw [(lcaCharFun_subgroupHaar G.toAddSubgroup y₁).2 hyG, norm_zero]
    have hlhs : ‖lcaCharFun (ratSolenoidGaussian σ hσ) y₁‖ = Real.exp (-σ) := by
      rw [lcaCharFun_ratSolenoidGaussian, Complex.norm_exp]; simp [y₁]
    have hlt1 : ‖lcaCharFun (ratSolenoidGaussian σ hσ) y₁‖ < 1 := by
      rw [hlhs, Real.exp_lt_one_iff]; linarith
    have hgt0 : 0 < ‖lcaCharFun (ratSolenoidGaussian σ hσ) y₁‖ := by
      rw [hlhs]; exact Real.exp_pos _
    rw [heq] at hlt1 hgt0
    rcases hrhs with h0 | h1 <;> linarith

theorem ratSolenoidGaussian_two_ne_subgroupHaar_conv_dirac
    (G : OpenAddSubgroup RatSolenoid) (x : RatSolenoid) :
    ratSolenoidGaussian 2 (by norm_num) ≠ subgroupHaar G.toAddSubgroup ∗ Measure.dirac x :=
  ratSolenoidGaussian_ne_subgroupHaar_conv_dirac 2 (by norm_num) G x

private lemma isOddPadicProduct_ratSolenoid_quot :
    IsOddPadicProduct (RatSolenoid ⧸ AddSubgroup.connectedComponentOfZero RatSolenoid) := by
  have hc_top : AddSubgroup.connectedComponentOfZero RatSolenoid = ⊤ := by
    ext x
    change x ∈ connectedComponent (0 : RatSolenoid) ↔ x ∈ (⊤ : AddSubgroup RatSolenoid)
    rw [PreconnectedSpace.connectedComponent_eq_univ]; simp
  have _ : Subsingleton (RatSolenoid ⧸ AddSubgroup.connectedComponentOfZero RatSolenoid) := by
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    exact QuotientAddGroup.eq.mpr (by rw [hc_top]; trivial)
  exact isOddPadicProduct_of_subsingleton

/-- Condition (iii) fails for any Remark 3.4(3) pair $(\mu_1, \mu_2)$ on `RatSolenoid` with
$q < 0$, $q \ne -1$, $\sigma_1, \sigma_2 \ge 0$, and $\sigma_1 + q\sigma_2 = 0$: neither Gaussian
distribution has a non-zero absolutely continuous component with respect to $m_X$
(`main.tex` lines 539–550). -/
theorem not_hasNonzeroACPart_ratSolenoidGaussian_of_eq (q : ℚ) (hq : q < 0) (hq1 : q ≠ -1)
    (σ₁ σ₂ : ℝ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hrel : σ₁ + (q : ℝ) * σ₂ = 0) :
    ¬ HasNonzeroACPart (ratSolenoidGaussian σ₁ hσ₁) (haarDist RatSolenoid) ∧
      ¬ HasNonzeroACPart (ratSolenoidGaussian σ₂ hσ₂) (haarDist RatSolenoid) := by
  have hnot : ¬ (HasNonzeroACPart (ratSolenoidGaussian σ₁ hσ₁) (haarDist RatSolenoid) ∨
      HasNonzeroACPart (ratSolenoidGaussian σ₂ hσ₂) (haarDist RatSolenoid)) := by
    intro hac
    obtain ⟨G, x₁, _, h₁, _, _⟩ :=
      exists_openAddSubgroup_haar_shift_of_charFunFunctionalEq
        (ratSolenoidMulAut q hq.ne) isOddPadicProduct_ratSolenoid_quot
        (isTopAut_id_add_ratSolenoidMulAut_of_ne q hq.ne hq1)
        (isTopAut_id_sub_ratSolenoidMulAut_of_ne q hq.ne (by linarith))
        (ratSolenoidGaussian σ₁ hσ₁) (ratSolenoidGaussian σ₂ hσ₂)
        hac (charFunFunctionalEq_ratSolenoidGaussian_of_eq q hq.ne σ₁ σ₂ hσ₁ hσ₂ hrel)
    exact ratSolenoidGaussian_ne_subgroupHaar_conv_dirac σ₁ hσ₁ G x₁ h₁
  exact ⟨fun h₁ ↦ hnot (Or.inl h₁), fun h₂ ↦ hnot (Or.inr h₂)⟩

/-- Condition (iii) fails for $(\mu_1, \mu_2)$ on `RatSolenoid`: neither Gaussian distribution has
a non-zero absolutely continuous component with respect to $m_X$ (`main.tex` line 550). -/
theorem not_hasNonzeroACPart_ratSolenoidGaussian :
    ¬ HasNonzeroACPart (ratSolenoidGaussian 2 (by norm_num)) (haarDist RatSolenoid) ∧
      ¬ HasNonzeroACPart (ratSolenoidGaussian 1 zero_le_one) (haarDist RatSolenoid) :=
  not_hasNonzeroACPart_ratSolenoidGaussian_of_eq (-2) (by norm_num) (by norm_num) 2 1
    (by norm_num) zero_le_one (by norm_num)

private lemma parallelogram_rat_eq {ψ : ℚ → ℝ}
    (hpara : ∀ u v : ℚ, ψ (u + v) + ψ (u - v) = 2 * (ψ u + ψ v)) (r : ℚ) :
    ψ r = (r : ℝ) ^ 2 * ψ 1 := by
  have h0 : ψ 0 = 0 := by have h := hpara 0 0; norm_num at h; linarith
  have hneg : ∀ u : ℚ, ψ (-u) = ψ u := fun u ↦ by
    have h := hpara 0 u; rw [zero_add, zero_sub, h0, zero_add] at h; linarith
  have hnat : ∀ (n : ℕ) (u : ℚ), ψ ((n : ℚ) * u) = (n : ℝ) ^ 2 * ψ u := by
    intro n u
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · simp [h0]
      · simp
      · have h1 := ih (n + 1) (by omega)
        have h2 := ih n (by omega)
        have hp := hpara ((n + 1 : ℕ) * u) u
        have hadd : ((n + 1 : ℕ) : ℚ) * u + u = ((n + 2 : ℕ) : ℚ) * u := by push_cast; ring
        have hsub : ((n + 1 : ℕ) : ℚ) * u - u = (n : ℚ) * u := by push_cast; ring
        rw [hadd, hsub, h1, h2] at hp
        have hgoal : ((n + 1 + 1 : ℕ) : ℚ) = ((n + 2 : ℕ) : ℚ) := rfl
        rw [hgoal]
        push_cast at hp ⊢
        linarith
  have hint : ∀ (k : ℤ) (u : ℚ), ψ ((k : ℚ) * u) = (k : ℝ) ^ 2 * ψ u := by
    intro k u
    rcases Int.natAbs_eq k with hk | hk
    · have hkQ : (k : ℚ) = (k.natAbs : ℚ) :=
        (congrArg (Int.cast (R := ℚ)) hk).trans (Int.cast_natCast _)
      have hkR : (k : ℝ) = (k.natAbs : ℝ) :=
        (congrArg (Int.cast (R := ℝ)) hk).trans (Int.cast_natCast _)
      rw [hkQ, hkR]
      exact hnat k.natAbs u
    · have hk' : (k : ℚ) = -(k.natAbs : ℚ) :=
        (congrArg (Int.cast (R := ℚ)) hk).trans (by rw [Int.cast_neg, Int.cast_natCast])
      have hkR : (k : ℝ) = -(k.natAbs : ℝ) :=
        (congrArg (Int.cast (R := ℝ)) hk).trans (by rw [Int.cast_neg, Int.cast_natCast])
      rw [hk', neg_mul, hneg, hkR, neg_sq]
      exact hnat k.natAbs u
  have hnum : (r.den : ℚ) * r = r.num := by rw [mul_comm]; exact Rat.mul_den_eq_num r
  have h1 := hnat r.den r
  have h2 := hint r.num 1
  rw [hnum] at h1
  rw [mul_one] at h2
  have hden0 : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hmul : (r.den : ℝ) ^ 2 * ψ r = (r.num : ℝ) ^ 2 * ψ 1 := h1.symm.trans h2
  have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hr, div_pow]
  field_simp [pow_ne_zero 2 hden0]
  linarith

/-- Every Gaussian distribution on `RatSolenoid` is mutually singular with respect to Haar measure
$m_{\Sigma_{\mathbf{a}}}$ (hence has no non-zero absolutely continuous component, `main.tex` lines
531–535 and 550). -/
theorem not_hasNonzeroACPart_of_isLCAGaussian_ratSolenoid
    {γ : Measure RatSolenoid} (hγ : IsLCAGaussian γ) :
    ¬ HasNonzeroACPart γ (haarDist RatSolenoid) := by
  rcases hγ with ⟨hprob, x, φ, _, hφ_nonneg, hφ_para, hcf⟩
  let ψ : ℚ → ℝ := fun r ↦ φ (bidualEquiv DiscreteRat ⟨r⟩)
  have hpara : ∀ u v : ℚ, ψ (u + v) + ψ (u - v) = 2 * (ψ u + ψ v) := by
    intro u v
    have hadd : (⟨u + v⟩ : DiscreteRat) = ⟨u⟩ + ⟨v⟩ := rfl
    have hsub : (⟨u - v⟩ : DiscreteRat) = ⟨u⟩ - ⟨v⟩ := rfl
    dsimp [ψ]
    rw [hadd, hsub, map_add, map_sub]
    exact hφ_para _ _
  let σ : ℝ := ψ 1
  have hσ : 0 ≤ σ := hφ_nonneg _
  have h2σ : 0 ≤ 2 * σ := by linarith
  have hsymm_eq : symmetrizeMeasure γ = ratSolenoidGaussian (2 * σ) h2σ := by
    refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
    rw [lcaCharFun_symmetrizeMeasure, hcf y, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
      lcaCharFun_ratSolenoidGaussian]
    have hφy : φ y = (((bidualEquiv DiscreteRat).symm y).val : ℝ) ^ 2 * σ := by
      have hy : bidualEquiv DiscreteRat ⟨((bidualEquiv DiscreteRat).symm y).val⟩ = y :=
        (bidualEquiv DiscreteRat).apply_symm_apply y
      calc φ y = ψ ((bidualEquiv DiscreteRat).symm y).val := by dsimp [ψ]; rw [hy]
        _ = (((bidualEquiv DiscreteRat).symm y).val : ℝ) ^ 2 * σ := parallelogram_rat_eq hpara _
    rw [hφy]
    push_cast
    congr 2
    ring
  intro hac
  have hac_symm : HasNonzeroACPart (symmetrizeMeasure γ) (haarDist RatSolenoid) :=
    hac.symmetrizeMeasure
  rw [hsymm_eq] at hac_symm
  exact (not_hasNonzeroACPart_ratSolenoidGaussian_of_eq (-2) (by norm_num) (by norm_num)
    (2 * σ) σ h2σ hσ (by ring)).1 hac_symm

/-- Every Gaussian distribution on `RatSolenoid` is singular with respect to Haar measure
$m_{\Sigma_{\mathbf{a}}}$ (`main.tex` line 550). -/
theorem mutuallySingular_haarDist_of_isLCAGaussian_ratSolenoid
    {γ : Measure RatSolenoid} (hγ : IsLCAGaussian γ) :
    γ ⟂ₘ haarDist RatSolenoid :=
  by_contra fun hnot ↦ not_hasNonzeroACPart_of_isLCAGaussian_ratSolenoid hγ hnot

end RatSolenoidExample

end Papers.arxiv_2304_00417
