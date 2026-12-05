module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08969.SpatialCalculus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified Potential Functionals and Gâteaux Annihilation Identities

This module formalizes the modified potential functionals $g_1, \dots, g_6$, $f_1, f_2$, and
$f(v) = \beta_1 f_1(v) + \beta_2 \tau^2 f_2(v)$ from Section 5 (`\eqref{eq:fDefinition}`) of
Blanes, Casas, González, and Thalhammer (`arXiv:2310.08969`), together with their explicit Gâteaux
directional derivatives and pointwise annihilation along variations $\mathrm{i}\,\phi\,v$ under
standard Lean axioms.

## Main declarations

* `invG₁` (`invG₁_def`), `invG₂` (`invG₂_def`), `invG₃` (`invG₃_def`, `coe_invG₃`),
  `invG₄` (`invG₄_def`), `invG₅` (`invG₅_def`), `invG₆` (`invG₆_def`), `invF₁` (`invF₁_def`),
  `invF₂` (`invF₂_def`), and `modPotF` (`modPotF_def`): the real-valued defining functionals
  from `\eqref{eq:fDefinition}`, plus `contDiff_modPotF` for $C^n$ regularity.
* `gateauxInvG₁` (`gateauxInvG₁_def`), `gateauxInvG₂` (`gateauxInvG₂_def`),
  `gateauxInvG₃` (`gateauxInvG₃_def`), `gateauxInvG₄` (`gateauxInvG₄_def`),
  `gateauxInvG₅` (`gateauxInvG₅_def`), `gateauxInvG₆` (`gateauxInvG₆_def`),
  `gateauxInvF₁` (`gateauxInvF₁_def`), `gateauxInvF₂` (`gateauxInvF₂_def`), and
  `gateauxModPotF` (`gateauxModPotF_def`, `gateauxModPotF_neg_dir`): explicit Gâteaux directional
  derivatives $g_j'(v) w$, $f_k'(v) w$, and $f'(v) w$.
* `gateauxInvG₁_I_mul`, `gateauxInvG₂_I_mul`, `gateauxInvG₃_I_mul`, `gateauxInvG₄_I_mul`,
  `gateauxInvG₆_combination_I_mul`, `gateauxModPotF_I_mul`, and `gateauxModPotF_self`:
  pointwise annihilation $f'(v)(\mathrm{i}\,\phi\,v) = 0$ for every smooth real scalar field
  $\phi$, and in particular $f'(v)(\mathrm{i}\,f(v)\,v) = 0$.

## Source correspondence

* Section 5, equation `\eqref{eq:fDefinition}` (lines 605–616 of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex`): defining functionals
  $f, f_1, f_2, g_1, \dots, g_6$.
* Section 5, Theorem (Invariance principle) Proof (lines 634–690): Gâteaux derivative formulas
  and cancellation identities along $\mathrm{i}\,\phi\,v$ and $\mathrm{i}\,f(v)\,v$.

## Formalization Notes

* None in Section 5.
-/

public section

namespace Papers.arxiv_2310_08969

open scoped ContDiff
open InnerProductSpace Laplacian LineDeriv

section CalculusHelpers

private lemma re_I_mul_ofReal (r : ℝ) : (Complex.I * (r : ℂ)).re = 0 := by
  simp

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]
  exact Complex.mul_conj z

private lemma add_star_eq_two_re (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private lemma contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun y ↦ (f y : ℂ)) := by
  change ContDiff ℝ n (Complex.ofRealCLM ∘ f)
  exact Complex.ofRealCLM.contDiff.comp hf

private lemma contDiff_star_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun y ↦ star (f y)) := by
  change ContDiff ℝ n (Complex.conjCLE ∘ f)
  exact Complex.conjCLE.contDiff.comp hf

private lemma contDiff_lineDeriv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → F} (hf : ContDiff ℝ (n + 1) f) (v : E) :
    ContDiff ℝ n (fun y ↦ lineDeriv ℝ f y v) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_cast)
  have heq : (fun y ↦ lineDeriv ℝ f y v) = fun y ↦ fderiv ℝ f y v := by
    ext y
    exact (hf1 y).lineDeriv_eq_fderiv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ F v).contDiff.comp (hf.fderiv_right (m := n) le_rfl)

private lemma contDiff_laplacian_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → F} (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (Δ f) := by
  have h2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (show 2 ≤ n + 2 by omega))
  have heq : Δ f = fun y ↦
      ∑ i, lineDeriv ℝ (fun z ↦ lineDeriv ℝ f z (stdOrthonormalBasis ℝ E i)) y
        (stdOrthonormalBasis ℝ E i) := by
    ext y
    exact laplacian_eq_sum_lineDeriv (stdOrthonormalBasis ℝ E) h2 y
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ?_
  exact contDiff_lineDeriv_apply (contDiff_lineDeriv_apply hf _) _

end CalculusHelpers

section DefiningFunctions

/-- Real-valued density $g_1(v)(x) = |v(x)|^2$ from `\eqref{eq:fDefinition}`. -/
def invG₁ {E : Type*} (v : E → ℂ) (x : E) : ℝ :=
  Complex.normSq (v x)

/-- Definitional unfolding of `invG₁`. -/
theorem invG₁_def {E : Type*} (v : E → ℂ) (x : E) :
    invG₁ v x = Complex.normSq (v x) := by
  unfold invG₁
  rfl

/-- Real-valued functional $g_2(v)(x) = \Re(\overline{v(x)} \, \Delta v(x))$ from
`\eqref{eq:fDefinition}`. -/
noncomputable def invG₂ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → ℂ) (x : E) : ℝ :=
  (star (v x) * Δ v x).re

/-- Definitional unfolding of `invG₂`. -/
theorem invG₂_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → ℂ) (x : E) :
    invG₂ v x = (star (v x) * Δ v x).re := by
  unfold invG₂
  rfl

/-- Real-valued functional $g_3(v)(x) = \Re((\nabla \bar{v}(x))^{\mathsf{T}} \nabla v(x))$ from
`\eqref{eq:fDefinition}`. -/
noncomputable def invG₃ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → ℂ) (x : E) : ℝ :=
  (gradPair (fun y ↦ star (v y)) v x).re

/-- Definitional unfolding of `invG₃`. -/
theorem invG₃_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → ℂ) (x : E) :
    invG₃ v x = (gradPair (fun y ↦ star (v y)) v x).re := by
  unfold invG₃
  rfl

/-- Since $(\nabla \bar{v})^{\mathsf{T}} \nabla v$ is purely real for differentiable `v`, coercing
`invG₃ v x` to `ℂ` recovers `gradPair (fun y ↦ star (v y)) v x`. -/
theorem coe_invG₃ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℂ} {x : E} (hv : DifferentiableAt ℝ v x) :
    (invG₃ v x : ℂ) = gradPair (fun y ↦ star (v y)) v x :=
  Complex.ext rfl (gradPair_star_self_im hv).symm

/-- Real-valued functional
$g_4(v)(x) = \Re(\overline{v(x)}^2 (\nabla v(x))^{\mathsf{T}} \nabla v(x))$ from
`\eqref{eq:fDefinition}`. -/
noncomputable def invG₄ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → ℂ) (x : E) : ℝ :=
  ((star (v x)) ^ 2 * gradPair v v x).re

/-- Definitional unfolding of `invG₄`. -/
theorem invG₄_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → ℂ) (x : E) :
    invG₄ v x = ((star (v x)) ^ 2 * gradPair v v x).re := by
  unfold invG₄
  rfl

/-- Real-valued functional $g_5(v)(x) = \vartheta (2 g_2(v)(x) + 3 g_3(v)(x))$ from
`\eqref{eq:fDefinition}`. -/
noncomputable def invG₅ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ϑ : ℝ) (v : E → ℂ) (x : E) : ℝ :=
  ϑ * (2 * invG₂ v x + 3 * invG₃ v x)

/-- Definitional unfolding of `invG₅`. -/
theorem invG₅_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ϑ : ℝ) (v : E → ℂ) (x : E) :
    invG₅ ϑ v x = ϑ * (2 * invG₂ v x + 3 * invG₃ v x) := by
  unfold invG₅
  rfl

/-- Real-valued functional
$g_6(v)(x) = g_1(v)(x)(\Delta V(x) + g_5(v)(x)) + \vartheta g_4(v)(x)$ from
`\eqref{eq:fDefinition}`. -/
noncomputable def invG₆ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) : ℝ :=
  invG₁ v x * (Δ V x + invG₅ ϑ v x) + ϑ * invG₄ v x

/-- Definitional unfolding of `invG₆`. -/
theorem invG₆_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) :
    invG₆ V ϑ v x = invG₁ v x * (Δ V x + invG₅ ϑ v x) + ϑ * invG₄ v x := by
  unfold invG₆
  rfl

/-- Real-valued functional $f_1(v)(x) = V(x) + \vartheta g_1(v)(x)$ from
`\eqref{eq:fDefinition}`. -/
def invF₁ {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) : ℝ :=
  V x + ϑ * invG₁ v x

/-- Definitional unfolding of `invF₁`. -/
theorem invF₁_def {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) :
    invF₁ V ϑ v x = V x + ϑ * invG₁ v x := by
  unfold invF₁
  rfl

/-- Real-valued functional $f_2(v)(x) = 2 (\nabla V(x))^{\mathsf{T}} \nabla V(x)
- 4 \vartheta g_6(v)(x)$ from `\eqref{eq:fDefinition}`. -/
noncomputable def invF₂ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) : ℝ :=
  2 * gradPair V V x - 4 * ϑ * invG₆ V ϑ v x

/-- Definitional unfolding of `invF₂`. -/
theorem invF₂_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) :
    invF₂ V ϑ v x = 2 * gradPair V V x - 4 * ϑ * invG₆ V ϑ v x := by
  unfold invF₂
  rfl

/-- Modified potential functional $f(v)(x) = \beta_1 f_1(v)(x) + \beta_2 \tau^2 f_2(v)(x)$ from
`\eqref{eq:fDefinition}`. -/
noncomputable def modPotF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ) (v : E → ℂ) (x : E) : ℝ :=
  β₁ * invF₁ V ϑ v x + β₂ * τ ^ 2 * invF₂ V ϑ v x

/-- Definitional unfolding of `modPotF`. -/
theorem modPotF_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ) (v : E → ℂ) (x : E) :
    modPotF V ϑ β₁ β₂ τ v x = β₁ * invF₁ V ϑ v x + β₂ * τ ^ 2 * invF₂ V ϑ v x := by
  unfold modPotF
  rfl

/-- Spatial $C^n$ regularity of the modified potential $x \mapsto f(v)(x)$ when $V$ and $v$ are
of class $C^{n+2}$. -/
theorem contDiff_modPotF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {V : E → ℝ} (hV : ContDiff ℝ (n + 2) V) (ϑ β₁ β₂ τ : ℝ)
    {v : E → ℂ} (hv : ContDiff ℝ (n + 2) v) :
    ContDiff ℝ n (modPotF V ϑ β₁ β₂ τ v) := by
  let b := stdOrthonormalBasis ℝ E
  have hVn : ContDiff ℝ n V := hV.of_le (by exact_mod_cast Nat.le_add_right n 2)
  have hVn1 : ContDiff ℝ (n + 1) V := hV.of_le (by exact_mod_cast Nat.le_add_right (n + 1) 1)
  have hΔV : ContDiff ℝ n (Δ V) := contDiff_laplacian_apply (n := n) hV
  have hgradV : ContDiff ℝ n (gradPair V V) := by
    have heq : gradPair V V = fun y ↦
        ∑ i, lineDeriv ℝ V y (b i) * lineDeriv ℝ V y (b i) := by
      ext y
      exact gradPair_def V V y
    rw [heq]
    refine ContDiff.sum fun i _ ↦ ?_
    exact (contDiff_lineDeriv_apply (n := n) hVn1 (b i)).mul
      (contDiff_lineDeriv_apply (n := n) hVn1 (b i))
  have hvn : ContDiff ℝ n v := hv.of_le (by exact_mod_cast Nat.le_add_right n 2)
  have hvn1 : ContDiff ℝ (n + 1) v := hv.of_le (by exact_mod_cast Nat.le_add_right (n + 1) 1)
  have hvstarn : ContDiff ℝ n (fun y ↦ star (v y)) := contDiff_star_comp hvn
  have hvstarn1 : ContDiff ℝ (n + 1) (fun y ↦ star (v y)) := contDiff_star_comp hvn1
  have hΔv : ContDiff ℝ n (Δ v) := contDiff_laplacian_apply (n := n) hv
  have hg1 : ContDiff ℝ n (invG₁ v) := by
    have heq : invG₁ v = fun y ↦ (star (v y) * v y).re := by
      ext y
      rw [invG₁_def, star_mul_self_eq_normSq, Complex.ofReal_re]
    rw [heq]
    exact Complex.reCLM.contDiff.comp (hvstarn.mul hvn)
  have hg2 : ContDiff ℝ n (invG₂ v) :=
    Complex.reCLM.contDiff.comp (hvstarn.mul hΔv)
  have hg3 : ContDiff ℝ n (invG₃ v) := by
    have heq : invG₃ v = fun y ↦
        (∑ i, lineDeriv ℝ (fun z ↦ star (v z)) y (b i) * lineDeriv ℝ v y (b i)).re := by
      ext y
      rw [invG₃_def, gradPair_def]
    rw [heq]
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ ↦ ?_)
    exact (contDiff_lineDeriv_apply (n := n) hvstarn1 (b i)).mul
      (contDiff_lineDeriv_apply (n := n) hvn1 (b i))
  have hg4 : ContDiff ℝ n (invG₄ v) := by
    have hgrad_vv : ContDiff ℝ n (gradPair v v) := by
      have heq : gradPair v v = fun y ↦
          ∑ i, lineDeriv ℝ v y (b i) * lineDeriv ℝ v y (b i) := by
        ext y
        exact gradPair_def v v y
      rw [heq]
      refine ContDiff.sum fun i _ ↦ ?_
      exact (contDiff_lineDeriv_apply (n := n) hvn1 (b i)).mul
        (contDiff_lineDeriv_apply (n := n) hvn1 (b i))
    have heq4 : invG₄ v = fun y ↦ ((star (v y)) ^ 2 * gradPair v v y).re := by
      ext y
      exact invG₄_def v y
    rw [heq4]
    exact Complex.reCLM.contDiff.comp ((hvstarn.pow 2).mul hgrad_vv)
  have hg5 : ContDiff ℝ n (invG₅ ϑ v) :=
    contDiff_const.mul ((contDiff_const.mul hg2).add (contDiff_const.mul hg3))
  have hg6 : ContDiff ℝ n (invG₆ V ϑ v) :=
    (hg1.mul (hΔV.add hg5)).add (contDiff_const.mul hg4)
  have hf1 : ContDiff ℝ n (invF₁ V ϑ v) :=
    hVn.add (contDiff_const.mul hg1)
  have hf2 : ContDiff ℝ n (invF₂ V ϑ v) :=
    (contDiff_const.mul hgradV).sub (contDiff_const.mul hg6)
  exact (contDiff_const.mul hf1).add (contDiff_const.mul hf2)

end DefiningFunctions

section GateauxDerivatives

/-- Gâteaux directional derivative $g_1'(v) w(x) = 2 \Re(\overline{v(x)} \, w(x))$ from
line 637 of `arXiv:2310.08969`. -/
def gateauxInvG₁ {E : Type*} (v w : E → ℂ) (x : E) : ℝ :=
  2 * (star (v x) * w x).re

/-- Definitional unfolding of `gateauxInvG₁`. -/
theorem gateauxInvG₁_def {E : Type*} (v w : E → ℂ) (x : E) :
    gateauxInvG₁ v w x = 2 * (star (v x) * w x).re := by
  unfold gateauxInvG₁
  rfl

/-- Gâteaux directional derivative
$g_2'(v) w(x) = \Re(\Delta \bar{v}(x) \, w(x)) + \Re(\overline{v(x)} \, \Delta w(x))$ from
line 638 of `arXiv:2310.08969`. -/
noncomputable def gateauxInvG₂ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v w : E → ℂ) (x : E) : ℝ :=
  (Δ (fun y ↦ star (v y)) x * w x).re + (star (v x) * Δ w x).re

/-- Definitional unfolding of `gateauxInvG₂`. -/
theorem gateauxInvG₂_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v w : E → ℂ) (x : E) :
    gateauxInvG₂ v w x = (Δ (fun y ↦ star (v y)) x * w x).re + (star (v x) * Δ w x).re := by
  unfold gateauxInvG₂
  rfl

/-- Gâteaux directional derivative
$g_3'(v) w(x) = 2 \Re((\nabla \bar{v}(x))^{\mathsf{T}} \nabla w(x))$ from
line 639 of `arXiv:2310.08969`. -/
noncomputable def gateauxInvG₃ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v w : E → ℂ) (x : E) : ℝ :=
  2 * (gradPair (fun y ↦ star (v y)) w x).re

/-- Definitional unfolding of `gateauxInvG₃`. -/
theorem gateauxInvG₃_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v w : E → ℂ) (x : E) :
    gateauxInvG₃ v w x = 2 * (gradPair (fun y ↦ star (v y)) w x).re := by
  unfold gateauxInvG₃
  rfl

/-- Gâteaux directional derivative
$g_4'(v) w(x) = 2 \Re(\overline{v(x)}\,\overline{w(x)} (\nabla v(x))^{\mathsf{T}} \nabla v(x))
+ 2 \Re(\overline{v(x)}^2 (\nabla v(x))^{\mathsf{T}} \nabla w(x))$ from
line 640 of `arXiv:2310.08969`. -/
noncomputable def gateauxInvG₄ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v w : E → ℂ) (x : E) : ℝ :=
  2 * (star (v x) * star (w x) * gradPair v v x).re +
    2 * ((star (v x)) ^ 2 * gradPair v w x).re

/-- Definitional unfolding of `gateauxInvG₄`. -/
theorem gateauxInvG₄_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v w : E → ℂ) (x : E) :
    gateauxInvG₄ v w x =
      2 * (star (v x) * star (w x) * gradPair v v x).re +
        2 * ((star (v x)) ^ 2 * gradPair v w x).re := by
  unfold gateauxInvG₄
  rfl

/-- Gâteaux directional derivative
$g_5'(v) w(x) = 2 \vartheta g_2'(v) w(x) + 3 \vartheta g_3'(v) w(x)$ from
line 641 of `arXiv:2310.08969`. -/
noncomputable def gateauxInvG₅ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ϑ : ℝ) (v w : E → ℂ) (x : E) : ℝ :=
  2 * ϑ * gateauxInvG₂ v w x + 3 * ϑ * gateauxInvG₃ v w x

/-- Definitional unfolding of `gateauxInvG₅`. -/
theorem gateauxInvG₅_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ϑ : ℝ) (v w : E → ℂ) (x : E) :
    gateauxInvG₅ ϑ v w x = 2 * ϑ * gateauxInvG₂ v w x + 3 * ϑ * gateauxInvG₃ v w x := by
  unfold gateauxInvG₅
  rfl

/-- Gâteaux directional derivative
$g_6'(v) w(x) = (\Delta V(x) + g_5(v)(x)) g_1'(v) w(x) + g_1(v)(x) g_5'(v) w(x)
+ \vartheta g_4'(v) w(x)$ from line 642 of `arXiv:2310.08969`. -/
noncomputable def gateauxInvG₆ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v w : E → ℂ) (x : E) : ℝ :=
  (Δ V x + invG₅ ϑ v x) * gateauxInvG₁ v w x +
    invG₁ v x * gateauxInvG₅ ϑ v w x + ϑ * gateauxInvG₄ v w x

/-- Definitional unfolding of `gateauxInvG₆`. -/
theorem gateauxInvG₆_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v w : E → ℂ) (x : E) :
    gateauxInvG₆ V ϑ v w x =
      (Δ V x + invG₅ ϑ v x) * gateauxInvG₁ v w x +
        invG₁ v x * gateauxInvG₅ ϑ v w x + ϑ * gateauxInvG₄ v w x := by
  unfold gateauxInvG₆
  rfl

/-- Gâteaux directional derivative $f_1'(v) w(x) = \vartheta g_1'(v) w(x)$ from
line 635 of `arXiv:2310.08969`. -/
def gateauxInvF₁ {E : Type*} (ϑ : ℝ) (v w : E → ℂ) (x : E) : ℝ :=
  ϑ * gateauxInvG₁ v w x

/-- Definitional unfolding of `gateauxInvF₁`. -/
theorem gateauxInvF₁_def {E : Type*} (ϑ : ℝ) (v w : E → ℂ) (x : E) :
    gateauxInvF₁ ϑ v w x = ϑ * gateauxInvG₁ v w x := by
  unfold gateauxInvF₁
  rfl

/-- Gâteaux directional derivative $f_2'(v) w(x) = -4 \vartheta g_6'(v) w(x)$ from
line 636 of `arXiv:2310.08969`. -/
noncomputable def gateauxInvF₂ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v w : E → ℂ) (x : E) : ℝ :=
  -4 * ϑ * gateauxInvG₆ V ϑ v w x

/-- Definitional unfolding of `gateauxInvF₂`. -/
theorem gateauxInvF₂_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (v w : E → ℂ) (x : E) :
    gateauxInvF₂ V ϑ v w x = -4 * ϑ * gateauxInvG₆ V ϑ v w x := by
  unfold gateauxInvF₂
  rfl

/-- Gâteaux directional derivative
$f'(v) w(x) = \beta_1 f_1'(v) w(x) + \beta_2 \tau^2 f_2'(v) w(x)$ from
line 634 of `arXiv:2310.08969`. -/
noncomputable def gateauxModPotF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ) (v w : E → ℂ) (x : E) : ℝ :=
  β₁ * gateauxInvF₁ ϑ v w x + β₂ * τ ^ 2 * gateauxInvF₂ V ϑ v w x

/-- Definitional unfolding of `gateauxModPotF`. -/
theorem gateauxModPotF_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ) (v w : E → ℂ) (x : E) :
    gateauxModPotF V ϑ β₁ β₂ τ v w x =
      β₁ * gateauxInvF₁ ϑ v w x + β₂ * τ ^ 2 * gateauxInvF₂ V ϑ v w x := by
  unfold gateauxModPotF
  rfl

/-- Oddness of `gateauxModPotF` with respect to the direction argument `w`. -/
theorem gateauxModPotF_neg_dir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ) (v w : E → ℂ) (x : E) :
    gateauxModPotF V ϑ β₁ β₂ τ v (fun y ↦ -w y) x = -gateauxModPotF V ϑ β₁ β₂ τ v w x := by
  have hΔ_neg : Δ (fun y ↦ -w y) x = -Δ w x := by
    change Δ (-w) x = -Δ w x
    rw [InnerProductSpace.laplacian_neg, Pi.neg_apply]
  simp only [gateauxModPotF_def, gateauxInvF₁_def, gateauxInvF₂_def, gateauxInvG₆_def,
    gateauxInvG₅_def, gateauxInvG₄_def, gateauxInvG₃_def, gateauxInvG₂_def, gateauxInvG₁_def,
    gradPair_neg_right, hΔ_neg, star_neg, mul_neg, neg_mul, Complex.neg_re]
  ring

end GateauxDerivatives

section AnnihilationIdentities

/-- Annihilation of $g_1'(v)(\mathrm{i}\,\phi\,v)$ for any real scalar function $\phi$
(line 655 of `arXiv:2310.08969`). -/
theorem gateauxInvG₁_I_mul {E : Type*} (v : E → ℂ) (ϕ : E → ℝ) (x : E) :
    gateauxInvG₁ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x = 0 := by
  rw [gateauxInvG₁_def]
  have h : star (v x) * (Complex.I * (ϕ x : ℂ) * v x) =
      Complex.I * (((ϕ x : ℝ) * Complex.normSq (v x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← star_mul_self_eq_normSq]
    ring
  rw [h, re_I_mul_ofReal, mul_zero]

/-- Identity for $g_2'(v)(\mathrm{i}\,\phi\,v)$ (line 664 of `arXiv:2310.08969`):
$$g_2'(v)(\mathrm{i}\,\phi\,v)
  = 2\,\Re\big(\mathrm{i}\,\bar{v}\,(\nabla \phi)^{\mathsf{T}} \nabla v\big).$$ -/
theorem gateauxInvG₂_I_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℂ} (hv : ContDiff ℝ 2 v)
    {ϕ : E → ℝ} (hϕ : ContDiff ℝ 2 ϕ) (x : E) :
    gateauxInvG₂ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x =
      2 * (Complex.I * star (v x) * gradPair (fun y ↦ (ϕ y : ℂ)) v x).re := by
  let ϕℂ : E → ℂ := fun y ↦ (ϕ y : ℂ)
  have hϕℂ : ContDiff ℝ 2 ϕℂ := contDiff_ofReal_comp hϕ
  have hw_eq : (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) =
      (Complex.I : ℂ) • (fun y ↦ ϕℂ y * v y) := by
    ext y
    simp [ϕℂ, smul_eq_mul, mul_assoc]
  have hΔw : Δ (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x =
      Complex.I * (Δ ϕℂ x * v x + 2 * gradPair ϕℂ v x + ϕℂ x * Δ v x) := by
    rw [hw_eq, InnerProductSpace.laplacian_smul (Complex.I : ℂ) (hϕℂ.mul hv).contDiffAt,
      smul_eq_mul, laplacian_mul hϕℂ hv x]
  rw [gateauxInvG₂_def, hΔw, laplacian_star]
  have hterm1 : (star (Δ v x) * (Complex.I * (ϕ x : ℂ) * v x)).re =
      (Complex.I * (ϕ x : ℂ) * star (star (v x) * Δ v x)).re := by
    congr 1
    rw [star_mul, star_star]
    ring
  have hterm2 :
      (star (v x) * (Complex.I * (Δ ϕℂ x * v x + 2 * gradPair ϕℂ v x + ϕℂ x * Δ v x))).re =
      2 * (Complex.I * star (v x) * gradPair ϕℂ v x).re +
        (Complex.I * (ϕ x : ℂ) * (star (v x) * Δ v x)).re := by
    have hsplit :
        star (v x) * (Complex.I * (Δ ϕℂ x * v x + 2 * gradPair ϕℂ v x + ϕℂ x * Δ v x)) =
        Complex.I * (((Complex.normSq (v x) * Δ ϕ x : ℝ) : ℂ)) +
          ((2 : ℝ) : ℂ) * (Complex.I * star (v x) * gradPair ϕℂ v x) +
          Complex.I * (ϕ x : ℂ) * (star (v x) * Δ v x) := by
      have hlap_r : Δ ϕℂ x = (Δ ϕ x : ℂ) := laplacian_ofReal hϕ x
      rw [hlap_r, Complex.ofReal_mul, ← star_mul_self_eq_normSq]
      simp only [ϕℂ]
      norm_num
      ring
    rw [hsplit, Complex.add_re, Complex.add_re, re_I_mul_ofReal, zero_add, Complex.re_ofReal_mul]
  rw [hterm1, hterm2]
  have hcancel : (Complex.I * (ϕ x : ℂ) * star (star (v x) * Δ v x)).re +
      (Complex.I * (ϕ x : ℂ) * (star (v x) * Δ v x)).re = 0 := by
    have hsum : Complex.I * (ϕ x : ℂ) * star (star (v x) * Δ v x) +
        Complex.I * (ϕ x : ℂ) * (star (v x) * Δ v x) =
        Complex.I * (((ϕ x * (2 * (star (v x) * Δ v x).re) : ℝ) : ℂ)) := by
      have hconj : star (star (v x) * Δ v x) + star (v x) * Δ v x =
          ((2 * (star (v x) * Δ v x).re : ℝ) : ℂ) := by
        rw [add_comm]
        exact add_star_eq_two_re _
      calc
        Complex.I * (ϕ x : ℂ) * star (star (v x) * Δ v x) +
            Complex.I * (ϕ x : ℂ) * (star (v x) * Δ v x)
          = Complex.I * (ϕ x : ℂ) * (star (star (v x) * Δ v x) + star (v x) * Δ v x) := by ring
        _ = Complex.I * (ϕ x : ℂ) * ((2 * (star (v x) * Δ v x).re : ℝ) : ℂ) := by rw [hconj]
        _ = Complex.I * (((ϕ x * (2 * (star (v x) * Δ v x).re) : ℝ) : ℂ)) := by
            push_cast
            ring
    rw [← Complex.add_re, hsum, re_I_mul_ofReal]
  linarith

/-- Identity for $g_3'(v)(\mathrm{i}\,\phi\,v)$ (line 667 of `arXiv:2310.08969`):
$$g_3'(v)(\mathrm{i}\,\phi\,v)
  = 2\,\Re\big(\mathrm{i}\,v\,(\nabla \phi)^{\mathsf{T}} \nabla \bar{v}\big).$$ -/
theorem gateauxInvG₃_I_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℂ} {ϕ : E → ℝ} {x : E}
    (hv : DifferentiableAt ℝ v x) (hϕ : DifferentiableAt ℝ ϕ x) :
    gateauxInvG₃ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x =
      2 * (Complex.I * v x * gradPair (fun y ↦ (ϕ y : ℂ)) (fun y ↦ star (v y)) x).re := by
  let ϕℂ : E → ℂ := fun y ↦ (ϕ y : ℂ)
  let vstar : E → ℂ := fun y ↦ star (v y)
  have hϕℂ : DifferentiableAt ℝ ϕℂ x := Complex.ofRealCLM.differentiableAt.comp x hϕ
  have hw_eq : (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) =
      fun y ↦ Complex.I * (ϕℂ y * v y) := by
    ext y
    simp [ϕℂ, mul_assoc]
  rw [gateauxInvG₃_def, hw_eq,
    gradPair_const_mul_right vstar Complex.I (v := fun y ↦ ϕℂ y * v y) (hϕℂ.mul hv),
    gradPair_mul_right vstar hϕℂ hv]
  have hsplit : Complex.I * (ϕℂ x * gradPair vstar v x + v x * gradPair vstar ϕℂ x) =
      Complex.I * v x * gradPair ϕℂ vstar x +
        Complex.I * (((ϕ x * invG₃ v x : ℝ) : ℂ)) := by
    rw [gradPair_comm vstar ϕℂ x, ← coe_invG₃ hv, Complex.ofReal_mul]
    simp only [ϕℂ]
    ring
  rw [hsplit, Complex.add_re, re_I_mul_ofReal, add_zero]

/-- Identity for $g_4'(v)(\mathrm{i}\,\phi\,v)$ (line 672 of `arXiv:2310.08969`):
$$g_4'(v)(\mathrm{i}\,\phi\,v)
  = 2\,\Re\big(\mathrm{i}\,|v|^2\,\bar{v}\,(\nabla \phi)^{\mathsf{T}} \nabla v\big).$$ -/
theorem gateauxInvG₄_I_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℂ} {ϕ : E → ℝ} {x : E}
    (hv : DifferentiableAt ℝ v x) (hϕ : DifferentiableAt ℝ ϕ x) :
    gateauxInvG₄ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x =
      2 * (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) *
        gradPair (fun y ↦ (ϕ y : ℂ)) v x).re := by
  let ϕℂ : E → ℂ := fun y ↦ (ϕ y : ℂ)
  have hϕℂ : DifferentiableAt ℝ ϕℂ x := Complex.ofRealCLM.differentiableAt.comp x hϕ
  have hw_eq : (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) =
      fun y ↦ Complex.I * (ϕℂ y * v y) := by
    ext y
    simp [ϕℂ, mul_assoc]
  rw [gateauxInvG₄_def]
  have hterm1 : star (v x) * star (Complex.I * (ϕ x : ℂ) * v x) * gradPair v v x =
      -(Complex.I * (ϕ x : ℂ) * (star (v x)) ^ 2 * gradPair v v x) := by
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hgp : gradPair v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x =
      Complex.I * (ϕ x : ℂ) * gradPair v v x +
        Complex.I * v x * gradPair ϕℂ v x := by
    rw [hw_eq,
      gradPair_const_mul_right v Complex.I (v := fun y ↦ ϕℂ y * v y) (hϕℂ.mul hv),
      gradPair_mul_right v hϕℂ hv, gradPair_comm v ϕℂ x]
    simp only [ϕℂ]
    ring
  have hterm2 : (star (v x)) ^ 2 * gradPair v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x =
      Complex.I * (ϕ x : ℂ) * (star (v x)) ^ 2 * gradPair v v x +
        Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x := by
    rw [hgp]
    calc
      (star (v x)) ^ 2 *
          (Complex.I * (ϕ x : ℂ) * gradPair v v x + Complex.I * v x * gradPair ϕℂ v x)
        = Complex.I * (ϕ x : ℂ) * (star (v x)) ^ 2 * gradPair v v x +
            Complex.I * (star (v x) * v x) * star (v x) * gradPair ϕℂ v x := by ring
      _ = Complex.I * (ϕ x : ℂ) * (star (v x)) ^ 2 * gradPair v v x +
            Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x := by
          rw [star_mul_self_eq_normSq]
  rw [hterm1, hterm2, Complex.add_re, Complex.neg_re]
  simp only [ϕℂ]
  ring

/-- Cancellation of the iterated-commutator directional derivative combination
$g_1(v)(2 g_2'(v) + 3 g_3'(v))(\mathrm{i}\,\phi\,v) + g_4'(v)(\mathrm{i}\,\phi\,v) = 0$
(line 678 of `arXiv:2310.08969`). -/
theorem gateauxInvG₆_combination_I_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℂ} (hv : ContDiff ℝ 2 v)
    {ϕ : E → ℝ} (hϕ : ContDiff ℝ 2 ϕ) (x : E) :
    invG₁ v x *
        (2 * gateauxInvG₂ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x +
          3 * gateauxInvG₃ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x) +
      gateauxInvG₄ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x = 0 := by
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hϕ1 : DifferentiableAt ℝ ϕ x := hϕ.differentiable (by norm_num) x
  let ϕℂ : E → ℂ := fun y ↦ (ϕ y : ℂ)
  have hϕℂ1 : DifferentiableAt ℝ ϕℂ x := Complex.ofRealCLM.differentiableAt.comp x hϕ1
  rw [gateauxInvG₂_I_mul hv hϕ x, gateauxInvG₃_I_mul hv1 hϕ1, gateauxInvG₄_I_mul hv1 hϕ1,
    invG₁_def]
  have hstar_gp : gradPair ϕℂ (fun y ↦ star (v y)) x = star (gradPair ϕℂ v x) := by
    have hϕ_star : (fun y ↦ star (ϕℂ y)) = ϕℂ := by
      ext y
      simp [ϕℂ]
    conv_lhs => rw [← hϕ_star]
    exact gradPair_star_star hϕℂ1 hv1
  let z : ℂ := star (v x) * gradPair ϕℂ v x
  have hconj_term : v x * gradPair ϕℂ (fun y ↦ star (v y)) x = star z := by
    rw [hstar_gp]
    simp only [z, star_mul, star_star, mul_comm]
  have hsum :
      ((6 : ℝ) : ℂ) * (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x) +
        ((6 : ℝ) : ℂ) * (Complex.I * (Complex.normSq (v x) : ℂ) * v x *
          gradPair ϕℂ (fun y ↦ star (v y)) x) =
      Complex.I * (((12 * Complex.normSq (v x) * z.re : ℝ) : ℂ)) := by
    calc
      ((6 : ℝ) : ℂ) * (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x) +
          ((6 : ℝ) : ℂ) * (Complex.I * (Complex.normSq (v x) : ℂ) * v x *
            gradPair ϕℂ (fun y ↦ star (v y)) x)
        = ((6 : ℝ) : ℂ) * Complex.I * (Complex.normSq (v x) : ℂ) *
            (z + v x * gradPair ϕℂ (fun y ↦ star (v y)) x) := by
          simp only [z]
          ring
      _ = ((6 : ℝ) : ℂ) * Complex.I * (Complex.normSq (v x) : ℂ) * (z + star z) := by
          rw [hconj_term]
      _ = ((6 : ℝ) : ℂ) * Complex.I * (Complex.normSq (v x) : ℂ) * ((2 * z.re : ℝ) : ℂ) := by
          rw [add_star_eq_two_re]
      _ = Complex.I * (((12 * Complex.normSq (v x) * z.re : ℝ) : ℂ)) := by
          push_cast
          ring
  have hre_zero :
      6 * (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x).re +
        6 * (Complex.I * (Complex.normSq (v x) : ℂ) * v x *
          gradPair ϕℂ (fun y ↦ star (v y)) x).re = 0 := by
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.add_re, hsum, re_I_mul_ofReal]
  have hm1 : Complex.normSq (v x) * (Complex.I * star (v x) * gradPair ϕℂ v x).re =
      (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  have hm2 : Complex.normSq (v x) *
      (Complex.I * v x * gradPair ϕℂ (fun y ↦ star (v y)) x).re =
      (Complex.I * (Complex.normSq (v x) : ℂ) * v x *
        gradPair ϕℂ (fun y ↦ star (v y)) x).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  have hfactor :
      Complex.normSq (v x) *
          (2 * (2 * (Complex.I * star (v x) * gradPair ϕℂ v x).re) +
            3 * (2 * (Complex.I * v x * gradPair ϕℂ (fun y ↦ star (v y)) x).re)) +
        2 * (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x).re =
      6 * (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x).re +
        6 * (Complex.I * (Complex.normSq (v x) : ℂ) * v x *
          gradPair ϕℂ (fun y ↦ star (v y)) x).re := by
    linarith [hm1, hm2]
  change Complex.normSq (v x) *
      (2 * (2 * (Complex.I * star (v x) * gradPair ϕℂ v x).re) +
        3 * (2 * (Complex.I * v x * gradPair ϕℂ (fun y ↦ star (v y)) x).re)) +
    2 * (Complex.I * (Complex.normSq (v x) : ℂ) * star (v x) * gradPair ϕℂ v x).re = 0
  rw [hfactor, hre_zero]

/-- Vanishing of the Gâteaux derivative $f'(v)(\mathrm{i}\,\phi\,v) = 0$ for every smooth real
scalar field $\phi$ (line 685 of `arXiv:2310.08969`). -/
theorem gateauxModPotF_I_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ)
    {v : E → ℂ} (hv : ContDiff ℝ 2 v) {ϕ : E → ℝ} (hϕ : ContDiff ℝ 2 ϕ) (x : E) :
    gateauxModPotF V ϑ β₁ β₂ τ v (fun y ↦ Complex.I * (ϕ y : ℂ) * v y) x = 0 := by
  let w : E → ℂ := fun y ↦ Complex.I * (ϕ y : ℂ) * v y
  have hdecomp : gateauxModPotF V ϑ β₁ β₂ τ v w x =
      ϑ * (β₁ - 4 * β₂ * τ ^ 2 * (Δ V x + invG₅ ϑ v x)) * gateauxInvG₁ v w x -
        4 * ϑ ^ 2 * β₂ * τ ^ 2 *
          (invG₁ v x * (2 * gateauxInvG₂ v w x + 3 * gateauxInvG₃ v w x) +
            gateauxInvG₄ v w x) := by
    simp only [gateauxModPotF_def, gateauxInvF₁_def, gateauxInvF₂_def, gateauxInvG₆_def,
      gateauxInvG₅_def]
    ring
  rw [hdecomp, gateauxInvG₁_I_mul v ϕ x, gateauxInvG₆_combination_I_mul hv hϕ x]
  ring

/-- Vanishing of the self-Gâteaux derivative $f'(v)(\mathrm{i}\,f(v)\,v) = 0$
(line 685 of `arXiv:2310.08969`). -/
theorem gateauxModPotF_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 4 V) (ϑ β₁ β₂ τ : ℝ)
    {v : E → ℂ} (hv : ContDiff ℝ 4 v) (x : E) :
    gateauxModPotF V ϑ β₁ β₂ τ v
      (fun y ↦ Complex.I * (modPotF V ϑ β₁ β₂ τ v y : ℂ) * v y) x = 0 :=
  gateauxModPotF_I_mul V ϑ β₁ β₂ τ (hv.of_le (by norm_num))
    (contDiff_modPotF (n := 2) hV ϑ β₁ β₂ τ hv) x

end AnnihilationIdentities

end Papers.arxiv_2310_08969
