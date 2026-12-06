module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of
   Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the
   Transdermal Transport of Alcohol", arXiv:2304.12327 (v1), https://arxiv.org/abs/2304.12327v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.SectorialForm.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Abstract Parabolic Form Families, Shifted Closed Forms, and Subspace Resolvents

Formalizes the Gelfand triple $V \hookrightarrow H \hookrightarrow V^*$, parameter-dependent
sesquilinear forms satisfying boundedness (**B1**), Gårding coercivity (**B2**), and Lipschitz
parameter continuity (**B3**), the shifted closed accretive form $a_\kappa(\mathbf{q}; \cdot,
\cdot)$ on $H$, and uniform Lax–Milgram resolvent bounds on complete subspaces $U \le V$.

## Main declarations

* `Papers.arxiv_2304_12327.GelfandTriple`, `Papers.arxiv_2304_12327.Antidual`,
  `Papers.arxiv_2304_12327.GelfandTriple.pivot`: Gelfand triple and pivot embedding.
* `Papers.arxiv_2304_12327.ParabolicFormFamily`: parameter-dependent sesquilinear form family
  satisfying boundedness (**B1**), Gårding coercivity (**B2**), and Lipschitz continuity (**B3**).
* `Papers.arxiv_2304_12327.ParabolicFormFamily.shiftedClosedForm`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.isCoercive_shiftedClosedForm`: shifted closed
  accretive form $a_\kappa(\mathbf{q}; \cdot, \cdot)$ on $H$ with domain $\iota(V)$.
* `Papers.arxiv_2304_12327.ParabolicFormFamily.subspaceZeroResolvent`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.subspaceResolvent`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.subspacePartOp`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.isSectorialOfAngle_subspacePartOp`: subspace
  Lax–Milgram resolvents, uniform sector bounds, and part operator on subspaces $U \le V$.
* `Papers.arxiv_2304_12327.ParabolicFormFamily.laxMilgramResolvent`,
  `Papers.arxiv_2304_12327.ParabolicFormFamily.zeroResolvent`: $V$-level Lax–Milgram resolvents.

## Source correspondence

* Asserian, Luczak, and Rosen (2023), Section 6: abstract parabolic systems
  (Eq. (16), **B1–B3**) and regularly dissipative sesquilinear form structure.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric PaperLib Set Topology
open scoped InnerProductSpace NNReal Real

namespace Papers.arxiv_2304_12327

/-! ### Private complex inner-product and rotation helpers -/

section Helpers

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

private lemma re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]

private lemma complex_eq_of_conjLinear_re_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {F G : E →ₗ⋆[ℂ] ℂ} (h : ∀ ψ : E, (F ψ).re = (G ψ).re) (ψ : E) : F ψ = G ψ := by
  apply Complex.ext
  · exact h ψ
  · have hI := h (Complex.I • ψ)
    simp only [map_smulₛₗ, Complex.conj_I, smul_eq_mul, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg] at hI
    exact hI

private lemma re_rot_mul (r s : ℝ) (w : ℂ) :
    (((r : ℂ) + (s : ℂ) * Complex.I) * w).re = r * w.re - s * w.im := by
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma norm_rot (r s : ℝ) (h : r ^ 2 + s ^ 2 = 1) :
    ‖(r : ℂ) + (s : ℂ) * Complex.I‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [← sq, ← sq, h, Real.sqrt_one]

end Helpers

/-! ### Gelfand triple and antidual pivot embedding -/

/-- A Gelfand triple $V \hookrightarrow H \hookrightarrow V^*$ consisting of two complex Hilbert
spaces `V` and `H` together with a dense continuous linear embedding `embed : V →L[ℂ] H`. -/
structure GelfandTriple (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Continuous linear embedding $V \hookrightarrow H$. -/
  embed : V →L[ℂ] H
  /-- Injectivity of the embedding $V \hookrightarrow H$. -/
  injective_embed : Function.Injective embed
  /-- Density of the image of $V$ in $H$. -/
  denseRange_embed : DenseRange embed

/-- The continuous antidual $V^* = V \toL^\star[\mathbb{C}] \mathbb{C}$ of a complex normed
space `V`, consisting of continuous conjugate-linear functionals on `V`. -/
abbrev Antidual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] : Type _ :=
  V →L⋆[ℂ] ℂ

namespace GelfandTriple

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical pivot embedding $H \hookrightarrow V^*$ sending $g \in H$ to
$\psi \mapsto \langle \iota \psi, g \rangle_H$. -/
@[expose] def pivot (G : GelfandTriple V H) (g : H) : Antidual V :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟪G.embed ψ, g⟫_ℂ
      map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, inner_add_left]
      map_smul' := fun c ψ ↦ by simp only [map_smul, inner_smul_left, smul_eq_mul] }
    (‖G.embed‖ * ‖g‖)
    (fun ψ ↦ by
      calc ‖⟪G.embed ψ, g⟫_ℂ‖ ≤ ‖G.embed ψ‖ * ‖g‖ := norm_inner_le_norm _ _
        _ ≤ (‖G.embed‖ * ‖ψ‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right (G.embed.le_opNorm ψ) (norm_nonneg g)
        _ = ‖G.embed‖ * ‖g‖ * ‖ψ‖ := by ring)

@[simp, grind =]
theorem pivot_apply (G : GelfandTriple V H) (g : H) (ψ : V) :
    G.pivot g ψ = ⟪G.embed ψ, g⟫_ℂ := rfl

/-- Injectivity of the pivot embedding $H \hookrightarrow V^*$, from density of $V$ in $H$. -/
theorem pivot_injective (G : GelfandTriple V H) : Function.Injective G.pivot := by
  intro g₁ g₂ hg
  have heq : ∀ y : H, ⟪y, g₁⟫_ℂ = ⟪y, g₂⟫_ℂ := fun y ↦ by
    have hfun : (fun z : H ↦ ⟪z, g₁⟫_ℂ) = (fun z : H ↦ ⟪z, g₂⟫_ℂ) :=
      G.denseRange_embed.equalizer
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
        (funext fun ψ ↦ DFunLike.congr_fun hg ψ)
    exact congrFun hfun y
  exact ext_inner_left ℂ heq

/-- Operator-norm bound on the pivot embedding $H \hookrightarrow V^*$. -/
theorem norm_pivot_le (G : GelfandTriple V H) (g : H) :
    ‖G.pivot g‖ ≤ ‖G.embed‖ * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg G.embed) (norm_nonneg g)) _

end GelfandTriple

/-! ### Abstract parabolic form family (**B1–B3**) and shifted form -/

/-- A parameter-dependent family of sesquilinear forms $a(\mathbf{q}; \cdot, \cdot)$ on a
Gelfand triple $(V, H, \iota)$ satisfying boundedness (**B1**), Gårding coercivity (**B2**), and
Lipschitz parameter continuity (**B3**), equipped with parameter-dependent input and output maps. -/
structure ParabolicFormFamily (Q : Type*) [MetricSpace Q]
    (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : GelfandTriple V H) (ν : ℕ) where
  /-- Parameter-dependent sesquilinear form $a(\mathbf{q}; \cdot, \cdot)$, linear in the first
  argument and conjugate-linear in the second argument. -/
  form : Q → V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ
  /-- Uniform boundedness constant $\alpha_0 > 0$ (**B1**). -/
  α₀ : ℝ
  /-- Positivity of $\alpha_0$. -/
  α₀_pos : 0 < α₀
  /-- Uniform boundedness (**B1**): $|a(\mathbf{q}; \psi_1, \psi_2)| \le \alpha_0 \|\psi_1\|_V
  \|\psi_2\|_V$. -/
  bounded : ∀ q ψ₁ ψ₂, ‖form q ψ₁ ψ₂‖ ≤ α₀ * ‖ψ₁‖ * ‖ψ₂‖
  /-- Gårding shift constant $\lambda_0 \in \mathbb{R}$ (**B2**). -/
  lambda₀ : ℝ
  /-- Coercivity constant $\mu_0 > 0$ (**B2**). -/
  μ₀ : ℝ
  /-- Positivity of $\mu_0$. -/
  μ₀_pos : 0 < μ₀
  /-- Gårding coercivity (**B2**): $\mu_0 \|\psi\|_V^2 \le \mathrm{Re}\, a(\mathbf{q}; \psi,
  \psi) + \lambda_0 \|\iota \psi\|_H^2$. -/
  coercive : ∀ q ψ, μ₀ * ‖ψ‖ ^ 2 ≤ (form q ψ ψ).re + lambda₀ * ‖G.embed ψ‖ ^ 2
  /-- Lipschitz dependence on $\mathbf{q} \in Q$ (**B3**). -/
  continuous_param : ∀ q₁ q₂ ψ₁ ψ₂,
    ‖form q₁ ψ₁ ψ₂ - form q₂ ψ₁ ψ₂‖ ≤ dist q₁ q₂ * ‖ψ₁‖ * ‖ψ₂‖
  /-- Parameter-dependent bounded linear input operator $\mathbf{B}(\mathbf{q}) : \mathbb{R}^\nu
  \to V^*$. -/
  inputOp : Q → (Fin ν → ℝ) →L[ℝ] Antidual V
  /-- Continuity of $\mathbf{q} \mapsto \mathbf{B}(\mathbf{q})$ in the operator norm. -/
  continuous_inputOp : Continuous inputOp
  /-- Parameter-dependent bounded linear output operator $\mathbf{C}(\mathbf{q}) : V \to
  \mathbb{R}$. -/
  outputOp : Q → (V →L[ℝ] ℝ)
  /-- Continuity of $\mathbf{q} \mapsto \mathbf{C}(\mathbf{q})$ in the operator norm. -/
  continuous_outputOp : Continuous outputOp

namespace ParabolicFormFamily

variable {Q : Type*} [MetricSpace Q]
  {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : GelfandTriple V H} {ν : ℕ}

/-- Positive shift parameter $\kappa = \max(\lambda_0, 0) + 1 > 0$ rendering $a_\kappa$ strictly
$V$-coercive. -/
@[expose] def shiftConst (P : ParabolicFormFamily Q V H G ν) : ℝ := max P.lambda₀ 0 + 1

theorem shiftConst_def (P : ParabolicFormFamily Q V H G ν) :
    P.shiftConst = max P.lambda₀ 0 + 1 := rfl

lemma shiftConst_pos (P : ParabolicFormFamily Q V H G ν) : 0 < P.shiftConst := by
  rw [shiftConst_def]; linarith [le_max_right P.lambda₀ 0]

lemma lambda₀_add_one_le_shiftConst (P : ParabolicFormFamily Q V H G ν) :
    P.lambda₀ + 1 ≤ P.shiftConst := by
  rw [shiftConst_def]; linarith [le_max_left P.lambda₀ 0]

/-- Shifted sesquilinear form $a_\kappa(\mathbf{q}; u, \psi) = a(\mathbf{q}; u, \psi) + \kappa
\langle \iota \psi, \iota u \rangle_H$. -/
@[expose] def shiftedForm (P : ParabolicFormFamily Q V H G ν) (q : Q) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun ψ ↦ P.form q u ψ + (P.shiftConst : ℂ) * ⟪G.embed ψ, G.embed u⟫_ℂ
      map_add' := fun ψ₁ ψ₂ ↦ by simp only [map_add, inner_add_left]; ring
      map_smul' := fun c ψ ↦ by
        simp only [map_smulₛₗ, inner_smul_left, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, inner_add_right]
    ring
  map_smul' c u := by
    ext ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
      inner_smul_right, smul_eq_mul, RingHom.id_apply]
    ring

@[simp, grind =]
theorem shiftedForm_apply (P : ParabolicFormFamily Q V H G ν) (q : Q) (u ψ : V) :
    P.shiftedForm q u ψ = P.form q u ψ + (P.shiftConst : ℂ) * ⟪G.embed ψ, G.embed u⟫_ℂ := rfl

/-- Boundedness constant $\alpha_\kappa = \alpha_0 + \kappa \|\iota\|^2 > 0$ of `shiftedForm`. -/
def shiftedBoundConst (P : ParabolicFormFamily Q V H G ν) : ℝ :=
  P.α₀ + P.shiftConst * ‖G.embed‖ ^ 2

lemma shiftedBoundConst_pos (P : ParabolicFormFamily Q V H G ν) : 0 < P.shiftedBoundConst := by
  unfold shiftedBoundConst; have := P.α₀_pos; have := P.shiftConst_pos; positivity

lemma norm_shiftedForm_le (P : ParabolicFormFamily Q V H G ν) (q : Q) (ψ₁ ψ₂ : V) :
    ‖P.shiftedForm q ψ₁ ψ₂‖ ≤ P.shiftedBoundConst * ‖ψ₁‖ * ‖ψ₂‖ := by
  rw [shiftedForm_apply, shiftedBoundConst]
  calc ‖P.form q ψ₁ ψ₂ + (P.shiftConst : ℂ) * ⟪G.embed ψ₂, G.embed ψ₁⟫_ℂ‖
      ≤ ‖P.form q ψ₁ ψ₂‖ + ‖(P.shiftConst : ℂ) * ⟪G.embed ψ₂, G.embed ψ₁⟫_ℂ‖ := norm_add_le _ _
    _ ≤ P.α₀ * ‖ψ₁‖ * ‖ψ₂‖ + P.shiftConst * (‖G.embed ψ₂‖ * ‖G.embed ψ₁‖) := by
        refine add_le_add (P.bounded q ψ₁ ψ₂) ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P.shiftConst_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) P.shiftConst_pos.le
    _ ≤ P.α₀ * ‖ψ₁‖ * ‖ψ₂‖ + P.shiftConst * ((‖G.embed‖ * ‖ψ₂‖) * (‖G.embed‖ * ‖ψ₁‖)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul (G.embed.le_opNorm ψ₂) (G.embed.le_opNorm ψ₁) (norm_nonneg _)
            (by positivity)) P.shiftConst_pos.le)
    _ = (P.α₀ + P.shiftConst * ‖G.embed‖ ^ 2) * ‖ψ₁‖ * ‖ψ₂‖ := by ring

lemma re_shiftedForm_ge_add (P : ParabolicFormFamily Q V H G ν) (q : Q) (ψ : V) :
    P.μ₀ * ‖ψ‖ ^ 2 + ‖G.embed ψ‖ ^ 2 ≤ (P.shiftedForm q ψ ψ).re := by
  rw [shiftedForm_apply, Complex.add_re, Complex.re_ofReal_mul, re_inner_self_eq_norm_sq]
  have h1 := P.coercive q ψ
  have h2 : (P.lambda₀ + 1) * ‖G.embed ψ‖ ^ 2 ≤ P.shiftConst * ‖G.embed ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right P.lambda₀_add_one_le_shiftConst (sq_nonneg _)
  linarith

lemma re_shiftedForm_ge (P : ParabolicFormFamily Q V H G ν) (q : Q) (ψ : V) :
    P.μ₀ * ‖ψ‖ ^ 2 ≤ (P.shiftedForm q ψ ψ).re :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (P.re_shiftedForm_ge_add q ψ)

lemma re_shiftedForm_ge_embed_sq (P : ParabolicFormFamily Q V H G ν) (q : Q) (ψ : V) :
    ‖G.embed ψ‖ ^ 2 ≤ (P.shiftedForm q ψ ψ).re :=
  (le_add_of_nonneg_left (mul_nonneg P.μ₀_pos.le (sq_nonneg _))).trans
    (P.re_shiftedForm_ge_add q ψ)

lemma shiftedForm_sub_param_le (P : ParabolicFormFamily Q V H G ν) (q₁ q₂ : Q) (ψ₁ ψ₂ : V) :
    ‖P.shiftedForm q₁ ψ₁ ψ₂ - P.shiftedForm q₂ ψ₁ ψ₂‖ ≤ dist q₁ q₂ * ‖ψ₁‖ * ‖ψ₂‖ := by
  have heq : P.shiftedForm q₁ ψ₁ ψ₂ - P.shiftedForm q₂ ψ₁ ψ₂ =
      P.form q₁ ψ₁ ψ₂ - P.form q₂ ψ₁ ψ₂ := by simp only [shiftedForm_apply]; abel
  rw [heq]; exact P.continuous_param q₁ q₂ ψ₁ ψ₂

/-- Uniform sector angle $\omega = \arctan(\alpha_\kappa / \mu_0) \in (0, \pi / 2)$ across all
parameters $\mathbf{q} \in Q$ and Galerkin subspaces. -/
def sectorAngle (P : ParabolicFormFamily Q V H G ν) : ℝ :=
  Real.arctan (P.shiftedBoundConst / P.μ₀)

lemma sectorAngle_pos (P : ParabolicFormFamily Q V H G ν) : 0 < P.sectorAngle :=
  Real.arctan_pos.mpr (div_pos P.shiftedBoundConst_pos P.μ₀_pos)

lemma sectorAngle_lt_pi_div_two (P : ParabolicFormFamily Q V H G ν) :
    P.sectorAngle < Real.pi / 2 := Real.arctan_lt_pi_div_two (P.shiftedBoundConst / P.μ₀)

/-- Canonical Dunford–Hankel ray angle $\gamma = (\omega + \pi / 2) / 2 \in (\omega, \pi / 2)$. -/
def rayAngle (P : ParabolicFormFamily Q V H G ν) : ℝ := (P.sectorAngle + Real.pi / 2) / 2

lemma sectorAngle_lt_rayAngle (P : ParabolicFormFamily Q V H G ν) : P.sectorAngle < P.rayAngle := by
  rw [rayAngle]; linarith [P.sectorAngle_lt_pi_div_two]

lemma rayAngle_lt_pi_div_two (P : ParabolicFormFamily Q V H G ν) : P.rayAngle < Real.pi / 2 := by
  rw [rayAngle]; linarith [P.sectorAngle_lt_pi_div_two]

lemma rayAngle_pos (P : ParabolicFormFamily Q V H G ν) : 0 < P.rayAngle :=
  lt_trans P.sectorAngle_pos P.sectorAngle_lt_rayAngle

/-! ### Shifted closed accretive form on `H` -/

private noncomputable def rangeEquiv (G : GelfandTriple V H) :
    V ≃ₗ[ℂ] LinearMap.range G.embed.toLinearMap :=
  LinearEquiv.ofInjective G.embed.toLinearMap G.injective_embed

@[simp]
private lemma coe_rangeEquiv_apply (G : GelfandTriple V H) (v : V) :
    ((rangeEquiv G v : LinearMap.range G.embed.toLinearMap) : H) = G.embed v := rfl

@[simp]
private lemma embed_rangeEquiv_symm (G : GelfandTriple V H)
    (y : LinearMap.range G.embed.toLinearMap) : G.embed ((rangeEquiv G).symm y) = (y : H) :=
  congrArg Subtype.val ((rangeEquiv G).apply_symm_apply y)

private def shiftedClosedFormSesq (P : ParabolicFormFamily Q V H G ν) (q : Q) :
    LinearMap.range G.embed.toLinearMap →ₗ[ℂ]
      LinearMap.range G.embed.toLinearMap →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun ψ ↦ P.shiftedForm q ((rangeEquiv G).symm u) ((rangeEquiv G).symm ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c ψ ↦ by rw [map_smul, map_smulₛₗ] }
  map_add' u₁ u₂ := by ext ψ; simp
  map_smul' c u := by ext ψ; simp

private lemma shiftedClosedFormSesq_bound (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (u v : LinearMap.range G.embed.toLinearMap) :
    ‖P.shiftedClosedFormSesq q u v‖ ≤
      (P.shiftedBoundConst / P.μ₀) *
        Real.sqrt ((P.shiftedClosedFormSesq q u u).re + ‖(u : H)‖ ^ 2) *
        Real.sqrt ((P.shiftedClosedFormSesq q v v).re + ‖(v : H)‖ ^ 2) := by
  change ‖P.shiftedForm q ((rangeEquiv G).symm u) ((rangeEquiv G).symm v)‖ ≤ _
  have hnorm : ∀ w : LinearMap.range G.embed.toLinearMap,
      ‖(rangeEquiv G).symm w‖ ≤
        Real.sqrt ((P.shiftedForm q ((rangeEquiv G).symm w) ((rangeEquiv G).symm w)).re +
          ‖(w : H)‖ ^ 2) / Real.sqrt P.μ₀ := fun w ↦ by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr P.μ₀_pos)]
    calc ‖(rangeEquiv G).symm w‖ * Real.sqrt P.μ₀
        = Real.sqrt (P.μ₀ * ‖(rangeEquiv G).symm w‖ ^ 2) := by
          rw [Real.sqrt_mul P.μ₀_pos.le, Real.sqrt_sq (norm_nonneg _), mul_comm]
      _ ≤ Real.sqrt ((P.shiftedForm q ((rangeEquiv G).symm w) ((rangeEquiv G).symm w)).re +
            ‖(w : H)‖ ^ 2) := Real.sqrt_le_sqrt
          ((P.re_shiftedForm_ge q ((rangeEquiv G).symm w)).trans
            (le_add_of_nonneg_right (sq_nonneg _)))
  calc ‖P.shiftedForm q ((rangeEquiv G).symm u) ((rangeEquiv G).symm v)‖
      ≤ P.shiftedBoundConst * (‖(rangeEquiv G).symm u‖ * ‖(rangeEquiv G).symm v‖) :=
        (P.norm_shiftedForm_le q _ _).trans_eq (by ring)
    _ ≤ P.shiftedBoundConst *
          ((Real.sqrt ((P.shiftedForm q ((rangeEquiv G).symm u) ((rangeEquiv G).symm u)).re +
              ‖(u : H)‖ ^ 2) / Real.sqrt P.μ₀) *
            (Real.sqrt ((P.shiftedForm q ((rangeEquiv G).symm v) ((rangeEquiv G).symm v)).re +
              ‖(v : H)‖ ^ 2) / Real.sqrt P.μ₀)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hnorm u) (hnorm v) (norm_nonneg _) (by positivity))
          P.shiftedBoundConst_pos.le
    _ = _ := by
        change _ = (P.shiftedBoundConst / P.μ₀) *
          Real.sqrt ((P.shiftedForm q ((rangeEquiv G).symm u) ((rangeEquiv G).symm u)).re +
            ‖(u : H)‖ ^ 2) *
          Real.sqrt ((P.shiftedForm q ((rangeEquiv G).symm v) ((rangeEquiv G).symm v)).re +
            ‖(v : H)‖ ^ 2)
        rw [div_mul_div_comm, Real.mul_self_sqrt P.μ₀_pos.le]; ring

private lemma shiftedClosedFormSesq_isClosed (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (u : ℕ → LinearMap.range G.embed.toLinearMap)
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (P.shiftedClosedFormSesq q (u m - u n) (u m - u n)).re +
        ‖((u m - u n : LinearMap.range G.embed.toLinearMap) : H)‖ ^ 2 < ε) :
    ∃ v : LinearMap.range G.embed.toLinearMap, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (P.shiftedClosedFormSesq q (u n - v) (u n - v)).re +
        ‖((u n - v : LinearMap.range G.embed.toLinearMap) : H)‖ ^ 2 < ε := by
  let uV : ℕ → V := fun n ↦ (rangeEquiv G).symm (u n)
  have hc : CauchySeq uV := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hu (P.μ₀ * ε ^ 2) (by positivity [P.μ₀_pos])
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    change (P.shiftedForm q ((rangeEquiv G).symm (u m - u n))
        ((rangeEquiv G).symm (u m - u n))).re +
      ‖((u m - u n : LinearMap.range G.embed.toLinearMap) : H)‖ ^ 2 < P.μ₀ * ε ^ 2 at hmn
    have hsub : (rangeEquiv G).symm (u m - u n) = uV m - uV n := map_sub _ _ _
    rw [hsub] at hmn
    have hlow : P.μ₀ * ‖uV m - uV n‖ ^ 2 < P.μ₀ * ε ^ 2 :=
      ((P.re_shiftedForm_ge q (uV m - uV n)).trans
        (le_add_of_nonneg_right
          (sq_nonneg ‖((u m - u n : LinearMap.range G.embed.toLinearMap) : H)‖))).trans_lt hmn
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left hlow P.μ₀_pos.le)
  obtain ⟨vV, hvV⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨rangeEquiv G vV, fun ε hε ↦ ?_⟩
  set C : ℝ := P.shiftedBoundConst + ‖G.embed‖ ^ 2
  have hC : 0 < C := by dsimp only [C]; have := P.shiftedBoundConst_pos; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hvV (Real.sqrt (ε / C))
    (Real.sqrt_pos.mpr (div_pos hε hC))
  refine ⟨N, fun n hn ↦ ?_⟩
  change (P.shiftedForm q ((rangeEquiv G).symm (u n - rangeEquiv G vV))
      ((rangeEquiv G).symm (u n - rangeEquiv G vV))).re +
    ‖((u n - rangeEquiv G vV : LinearMap.range G.embed.toLinearMap) : H)‖ ^ 2 < ε
  have hsub : (rangeEquiv G).symm (u n - rangeEquiv G vV) = uV n - vV := by
    rw [map_sub, LinearEquiv.symm_apply_apply]
  have hsq : ‖uV n - vV‖ ^ 2 < ε / C :=
    (pow_lt_pow_left₀ (by simpa [dist_eq_norm] using hN n hn) (norm_nonneg _)
      two_ne_zero).trans_eq (Real.sq_sqrt (div_pos hε hC).le)
  have hcoe : ((u n - rangeEquiv G vV : LinearMap.range G.embed.toLinearMap) : H) =
      G.embed (uV n - vV) := by
    dsimp only [uV]; rw [Submodule.coe_sub, map_sub, embed_rangeEquiv_symm, coe_rangeEquiv_apply]
  rw [hsub, hcoe]
  calc (P.shiftedForm q (uV n - vV) (uV n - vV)).re + ‖G.embed (uV n - vV)‖ ^ 2
      ≤ P.shiftedBoundConst * ‖uV n - vV‖ * ‖uV n - vV‖ +
          (‖G.embed‖ * ‖uV n - vV‖) ^ 2 :=
        add_le_add ((Complex.re_le_norm _).trans (P.norm_shiftedForm_le q _ _))
          (pow_le_pow_left₀ (norm_nonneg _) (G.embed.le_opNorm _) 2)
    _ = C * ‖uV n - vV‖ ^ 2 := by dsimp only [C]; ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hsq hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- The shifted closed accretive sesquilinear form $a_\kappa(\mathbf{q}; \cdot, \cdot)$ on $H$
with domain $\iota(V)$. -/
def shiftedClosedForm (P : ParabolicFormFamily Q V H G ν) (q : Q) :
    SectorialForm.ClosedAccretiveForm H where
  domain := LinearMap.range G.embed.toLinearMap
  dense_domain := G.denseRange_embed
  form := P.shiftedClosedFormSesq q
  accretive u := (mul_nonneg P.μ₀_pos.le (sq_nonneg _)).trans
    (P.re_shiftedForm_ge q ((rangeEquiv G).symm u))
  continuityConst := P.shiftedBoundConst / P.μ₀
  continuityConst_pos := div_pos P.shiftedBoundConst_pos P.μ₀_pos
  continuous_bound := P.shiftedClosedFormSesq_bound q
  isClosed_form := P.shiftedClosedFormSesq_isClosed q

/-- The shifted closed form `P.shiftedClosedForm q` is `1`-coercive on `H`. -/
theorem isCoercive_shiftedClosedForm (P : ParabolicFormFamily Q V H G ν) (q : Q) :
    (P.shiftedClosedForm q).IsCoercive 1 := by
  rw [(P.shiftedClosedForm q).isCoercive_iff 1]
  refine ⟨one_pos, fun u ↦ ?_⟩
  rw [one_mul, ← embed_rangeEquiv_symm G u]
  exact P.re_shiftedForm_ge_embed_sq q ((rangeEquiv G).symm u)

/-! ### Subspace Lax–Milgram resolvents -/

private lemma exists_sector_rotation_of_angle (P : ParabolicFormFamily Q V H G ν)
    {θ : ℝ} (hωθ : P.sectorAngle < θ) (hθπ : θ < Real.pi) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (q : Q) {z : ℂ}, z ∉ Complex.closedSector θ →
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (∀ ψ : V, c₁ * ‖ψ‖ ^ 2 ≤ (ζ * P.shiftedForm q ψ ψ).re) ∧
          c₂ * ‖z‖ ≤ (ζ * (-z)).re := by
  set ω : ℝ := P.sectorAngle
  have hω0 : 0 < ω := P.sectorAngle_pos
  have hω_half : ω < Real.pi / 2 := P.sectorAngle_lt_pi_div_two
  have hcosω : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω_half⟩
  have htan : Real.tan ω = P.shiftedBoundConst / P.μ₀ := Real.tan_arctan _
  set α_max : ℝ := max 0 (Real.pi / 2 - (θ + ω) / 2)
  have hωα_max : ω + α_max < Real.pi / 2 := by
    have : ω + α_max = max ω (Real.pi / 2 - (θ - ω) / 2) := by
      dsimp only [α_max]; rcases le_total 0 (Real.pi / 2 - (θ + ω) / 2) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith), add_zero]
    rw [this]; exact max_lt hω_half (by linarith)
  have hcos_max : 0 < Real.cos (ω + α_max) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [le_max_left 0 (Real.pi / 2 - (θ + ω) / 2), Real.pi_pos],
      hωα_max⟩
  refine ⟨(Real.cos (ω + α_max) / Real.cos ω) * P.μ₀,
    min (Real.sin ((θ - ω) / 2)) (Real.cos ω),
    mul_pos (div_pos hcos_max hcosω) P.μ₀_pos,
    lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])) hcosω,
    fun q z hz ↦ ?_⟩
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
  obtain ⟨_, harg⟩ := hz
  set α : ℝ := max 0 (Real.pi / 2 - (|z.arg| + ω) / 2)
  have hα0 : 0 ≤ α := le_max_left _ _
  have hα_le : α ≤ α_max := max_le_max_left 0 (by linarith)
  have hωα_lt : ω + α < Real.pi / 2 := lt_of_le_of_lt (by linarith) hωα_max
  have hcos_le : Real.cos (ω + α_max) ≤ Real.cos (ω + α) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  let σ : ℝ := if 0 ≤ z.arg then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_sin : σ * Real.sin z.arg = Real.sin |z.arg| := by
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Real.sin_neg]
  set ζ : ℂ := (Real.cos α : ℂ) + ((σ * Real.sin α : ℝ) : ℂ) * Complex.I
  refine ⟨ζ, norm_rot _ _ (by rw [mul_pow, hσ_sq, one_mul, Real.cos_sq_add_sin_sq]),
    fun ψ ↦ ?_, ?_⟩
  · have hnum : |(P.shiftedForm q ψ ψ).im| ≤ Real.tan ω * (P.shiftedForm q ψ ψ).re := by
      calc |(P.shiftedForm q ψ ψ).im| ≤ ‖P.shiftedForm q ψ ψ‖ := Complex.abs_im_le_norm _
        _ ≤ P.shiftedBoundConst * ‖ψ‖ * ‖ψ‖ := P.norm_shiftedForm_le q ψ ψ
        _ = (P.shiftedBoundConst / P.μ₀) * (P.μ₀ * ‖ψ‖ ^ 2) := by field_simp [P.μ₀_pos.ne']
        _ ≤ Real.tan ω * (P.shiftedForm q ψ ψ).re := by
            rw [htan]; exact mul_le_mul_of_nonneg_left (P.re_shiftedForm_ge q ψ)
              (div_nonneg P.shiftedBoundConst_pos.le P.μ₀_pos.le)
    have hcos_id : Real.cos α - Real.sin α * Real.tan ω = Real.cos (ω + α) / Real.cos ω := by
      rw [Real.tan_eq_sin_div_cos, Real.cos_add]; field_simp [hcosω.ne']
    have h1 : σ * Real.sin α * (P.shiftedForm q ψ ψ).im ≤
        Real.sin α * (Real.tan ω * (P.shiftedForm q ψ ψ).re) := by
      calc σ * Real.sin α * (P.shiftedForm q ψ ψ).im
          ≤ |σ * Real.sin α * (P.shiftedForm q ψ ψ).im| := le_abs_self _
        _ = Real.sin α * |(P.shiftedForm q ψ ψ).im| := by
            rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg hsinα]
        _ ≤ Real.sin α * (Real.tan ω * (P.shiftedForm q ψ ψ).re) :=
            mul_le_mul_of_nonneg_left hnum hsinα
    have hre1 : (Real.cos (ω + α) / Real.cos ω) * (P.shiftedForm q ψ ψ).re ≤
        (ζ * P.shiftedForm q ψ ψ).re := by
      rw [re_rot_mul, ← hcos_id, sub_mul]; linarith
    calc (Real.cos (ω + α_max) / Real.cos ω) * P.μ₀ * ‖ψ‖ ^ 2
        = (Real.cos (ω + α_max) / Real.cos ω) * (P.μ₀ * ‖ψ‖ ^ 2) := by ring
      _ ≤ (Real.cos (ω + α) / Real.cos ω) * (P.shiftedForm q ψ ψ).re :=
          mul_le_mul (div_le_div_of_nonneg_right hcos_le hcosω.le) (P.re_shiftedForm_ge q ψ)
            (mul_nonneg P.μ₀_pos.le (sq_nonneg _)) (div_nonneg (Real.cos_pos_of_mem_Ioo
              ⟨by linarith, hωα_lt⟩).le hcosω.le)
      _ ≤ (ζ * P.shiftedForm q ψ ψ).re := hre1
  · have hz_eq : (ζ * (-z)).re = ‖z‖ * (-Real.cos (|z.arg| + α)) := by
      rw [re_rot_mul, Complex.neg_re, Complex.neg_im, ← Complex.norm_mul_cos_arg z,
        ← Complex.norm_mul_sin_arg z, Real.cos_add, Real.cos_abs]
      have : Real.cos α * -(‖z‖ * Real.cos z.arg) - σ * Real.sin α * -(‖z‖ * Real.sin z.arg) =
          ‖z‖ * -(Real.cos z.arg * Real.cos α - (σ * Real.sin z.arg) * Real.sin α) := by ring
      rw [this, hσ_sin]
    rw [hz_eq, mul_comm ‖z‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
    rcases le_or_gt 0 (Real.pi / 2 - (|z.arg| + ω) / 2) with hle | hgt
    · have hα_eq : α = Real.pi / 2 - (|z.arg| + ω) / 2 := max_eq_right hle
      have hcos_b := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 2 + (θ - ω) / 2)
        (y := |z.arg| + α) (by linarith [Real.pi_pos])
        (by rw [hα_eq]; linarith [Complex.abs_arg_le_pi z]) (by rw [hα_eq]; linarith)
      have hsin_eq : Real.cos (Real.pi / 2 + (θ - ω) / 2) = -Real.sin ((θ - ω) / 2) := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      rw [hsin_eq] at hcos_b
      exact (min_le_left _ _).trans (by linarith)
    · have hα_eq : α = 0 := max_eq_left hgt.le
      have hcos_b := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi - ω) (y := |z.arg| + α)
        (by linarith [Real.pi_pos])
        (by rw [hα_eq, add_zero]; exact Complex.abs_arg_le_pi z) (by rw [hα_eq, add_zero]; linarith)
      rw [Real.cos_pi_sub] at hcos_b
      exact (min_le_right _ _).trans (by linarith)

private lemma exists_sector_rotation (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle) :
    ∃ (ζ : ℂ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ‖ζ‖ = 1 ∧
      (∀ ψ : V, c₁ * ‖ψ‖ ^ 2 ≤ (ζ * P.shiftedForm q ψ ψ).re) ∧ c₂ * ‖z‖ ≤ (ζ * (-z)).re := by
  have hz' := hz
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz'
  set θ : ℝ := (P.sectorAngle + |z.arg|) / 2
  obtain ⟨c₁, c₂, hc₁, hc₂, hrot⟩ := P.exists_sector_rotation_of_angle (θ := θ)
    (by dsimp only [θ]; linarith)
    (by dsimp only [θ]; linarith [P.sectorAngle_lt_pi_div_two, Complex.abs_arg_le_pi z])
  obtain ⟨ζ, hζ1, hζ2, hζ3⟩ := hrot q (z := z) (by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    exact ⟨hz'.1, by dsimp only [θ]; linarith⟩)
  exact ⟨ζ, c₁, c₂, hc₁, hc₂, hζ1, hζ2, hζ3⟩

private lemma subspace_resolvent_energy_bound (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z ζ : ℂ} {c₁ c₂ : ℝ} (hζ_norm : ‖ζ‖ = 1)
    (hζ_form : ∀ ψ : V, c₁ * ‖ψ‖ ^ 2 ≤ (ζ * P.shiftedForm q ψ ψ).re)
    (hζ_z : c₂ * ‖z‖ ≤ (ζ * (-z)).re) {U : Submodule ℂ V} {f : Antidual V} {u : U}
    (hu : ∀ ψ : U, z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ - P.shiftedForm q (u : V) (ψ : V) =
      f (ψ : V)) :
    c₁ * ‖(u : V)‖ ^ 2 + c₂ * ‖z‖ * ‖G.embed (u : V)‖ ^ 2 ≤ ‖f (u : V)‖ := by
  have hdiag : ζ * (-f (u : V)) =
      ζ * P.shiftedForm q (u : V) (u : V) + ((‖G.embed (u : V)‖ ^ 2 : ℝ) : ℂ) * (ζ * (-z)) := by
    rw [← hu u, inner_self_eq_ofReal_norm_sq]; ring
  calc c₁ * ‖(u : V)‖ ^ 2 + c₂ * ‖z‖ * ‖G.embed (u : V)‖ ^ 2
      ≤ (ζ * P.shiftedForm q (u : V) (u : V)).re +
          (ζ * (-z)).re * ‖G.embed (u : V)‖ ^ 2 :=
        add_le_add (hζ_form (u : V)) (mul_le_mul_of_nonneg_right hζ_z (sq_nonneg _))
    _ = (ζ * (-f (u : V))).re := by rw [hdiag, Complex.add_re, Complex.re_ofReal_mul]; ring
    _ ≤ ‖ζ * (-f (u : V))‖ := Complex.re_le_norm _
    _ = ‖f (u : V)‖ := by rw [norm_mul, hζ_norm, one_mul, norm_neg]

private lemma exists_unique_subspace_var (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (z ζ : ℂ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hζ_norm : ‖ζ‖ = 1)
    (hζ_form : ∀ ψ : V, c₁ * ‖ψ‖ ^ 2 ≤ (ζ * P.shiftedForm q ψ ψ).re)
    (hζ_z : c₂ * ‖z‖ ≤ (ζ * (-z)).re)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    ∃! u : U, ∀ ψ : U,
      z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ - P.shiftedForm q (u : V) (ψ : V) =
        f (ψ : V) := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  let _ : InnerProductSpace ℝ U := InnerProductSpace.rclikeToReal ℂ U
  let B : U →L[ℝ] U →L[ℝ] ℝ := LinearMap.mkContinuous₂
    ({ toFun := fun u : U ↦
        ({ toFun := fun ψ : U ↦
            (ζ * (P.shiftedForm q (u : V) (ψ : V) -
              z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)).re
           map_add' := fun ψ₁ ψ₂ ↦ by
            simp only [Submodule.coe_add, map_add, inner_add_left, mul_add, mul_sub,
              Complex.add_re, Complex.sub_re]; ring
           map_smul' := fun (r : ℝ) (ψ : U) ↦ by
            change (ζ * (P.shiftedForm q (u : V) ((r : ℂ) • (ψ : V)) -
              z * ⟪G.embed ((r : ℂ) • (ψ : V)), G.embed (u : V)⟫_ℂ)).re = _
            simp only [map_smulₛₗ, Complex.conj_ofReal, inner_smul_left, smul_eq_mul,
              RingHom.id_apply]
            rw [show ζ * ((r : ℂ) * P.shiftedForm q (u : V) (ψ : V) -
                  z * ((r : ℂ) * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)) =
                (r : ℂ) * (ζ * (P.shiftedForm q (u : V) (ψ : V) -
                  z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)) by ring, Complex.re_ofReal_mul] } :
          U →ₗ[ℝ] ℝ)
       map_add' := fun u₁ u₂ ↦ by
        ext ψ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
          map_add, inner_add_right, mul_add, mul_sub, Complex.add_re, Complex.sub_re]; ring
       map_smul' := fun (r : ℝ) (u : U) ↦ by
        ext ψ
        change (ζ * (P.shiftedForm q ((r : ℂ) • (u : V)) (ψ : V) -
          z * ⟪G.embed (ψ : V), G.embed ((r : ℂ) • (u : V))⟫_ℂ)).re =
          r * (ζ * (P.shiftedForm q (u : V) (ψ : V) -
            z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)).re
        simp only [map_smul, LinearMap.smul_apply, inner_smul_right, smul_eq_mul]
        rw [show ζ * ((r : ℂ) * P.shiftedForm q (u : V) (ψ : V) -
              z * ((r : ℂ) * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)) =
            (r : ℂ) * (ζ * (P.shiftedForm q (u : V) (ψ : V) -
              z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)) by ring, Complex.re_ofReal_mul] } :
      U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2)
    (fun u ψ ↦ by
      change |(ζ * (P.shiftedForm q (u : V) (ψ : V) -
        z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)).re| ≤
        (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2) * ‖(u : V)‖ * ‖(ψ : V)‖
      calc |(ζ * (P.shiftedForm q (u : V) (ψ : V) -
            z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)).re|
          ≤ ‖ζ * (P.shiftedForm q (u : V) (ψ : V) -
              z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖P.shiftedForm q (u : V) (ψ : V) - z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ‖ := by
            rw [norm_mul, hζ_norm, one_mul]
        _ ≤ P.shiftedBoundConst * ‖(u : V)‖ * ‖(ψ : V)‖ +
              ‖z‖ * ((‖G.embed‖ * ‖(ψ : V)‖) * (‖G.embed‖ * ‖(u : V)‖)) := by
            refine (norm_sub_le _ _).trans (add_le_add (P.norm_shiftedForm_le q _ _) ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
              (mul_le_mul (G.embed.le_opNorm _) (G.embed.le_opNorm _) (norm_nonneg _)
                (by positivity))) (norm_nonneg z)
        _ = (P.shiftedBoundConst + ‖z‖ * ‖G.embed‖ ^ 2) * ‖(u : V)‖ * ‖(ψ : V)‖ := by ring)
  have hB : _root_.IsCoercive B := ⟨c₁, hc₁, fun u ↦ by
    dsimp only [B, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change c₁ * ‖(u : V)‖ * ‖(u : V)‖ ≤
      (ζ * (P.shiftedForm q (u : V) (u : V) - z * ⟪G.embed (u : V), G.embed (u : V)⟫_ℂ)).re
    rw [mul_assoc, ← sq, inner_self_eq_ofReal_norm_sq,
      show ζ * (P.shiftedForm q (u : V) (u : V) - z * ((‖G.embed (u : V)‖ ^ 2 : ℝ) : ℂ)) =
        ζ * P.shiftedForm q (u : V) (u : V) + ((‖G.embed (u : V)‖ ^ 2 : ℝ) : ℂ) * (ζ * (-z))
        by ring, Complex.add_re, Complex.re_ofReal_mul]
    linarith [hζ_form (u : V), mul_le_mul_of_nonneg_right hζ_z (sq_nonneg ‖G.embed (u : V)‖),
      mul_nonneg (mul_nonneg hc₂ (norm_nonneg z)) (sq_nonneg ‖G.embed (u : V)‖)]⟩
  let ℓ : StrongDual ℝ U := LinearMap.mkContinuous
    ({ toFun := fun ψ : U ↦ (ζ * (-f (ψ : V))).re
       map_add' := fun ψ₁ ψ₂ ↦ by simp only [Submodule.coe_add, map_add, neg_add, mul_add,
         Complex.add_re]
       map_smul' := fun (r : ℝ) (ψ : U) ↦ by
        change (ζ * (-f ((r : ℂ) • (ψ : V)))).re = r * (ζ * (-f (ψ : V))).re
        simp only [map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul]
        rw [show ζ * -((r : ℂ) * f (ψ : V)) = (r : ℂ) * (ζ * (-f (ψ : V))) by ring,
          Complex.re_ofReal_mul] } : U →ₗ[ℝ] ℝ)
    ‖f‖ (fun ψ ↦ by
      change |(ζ * (-f (ψ : V))).re| ≤ ‖f‖ * ‖(ψ : V)‖
      calc |(ζ * (-f (ψ : V))).re| ≤ ‖ζ * (-f (ψ : V))‖ := Complex.abs_re_le_norm _
        _ = ‖f (ψ : V)‖ := by rw [norm_mul, hζ_norm, one_mul, norm_neg]
        _ ≤ ‖f‖ * ‖(ψ : V)‖ := f.le_opNorm (ψ : V))
  obtain ⟨u, hu, huniq⟩ := hB.existsUnique_forall_eq ℓ
  refine ⟨u, fun ψ ↦ ?_, fun u' hu' ↦ huniq u' fun ψ ↦ ?_⟩
  · have hconj := complex_eq_of_conjLinear_re_eq
      (F := { toFun := fun φ : U ↦
                ζ * (z * ⟪G.embed (φ : V), G.embed (u : V)⟫_ℂ - P.shiftedForm q (u : V) (φ : V))
              map_add' := fun φ₁ φ₂ ↦ by
                simp only [Submodule.coe_add, inner_add_left, map_add]; ring
              map_smul' := fun c φ ↦ by
                simp only [Submodule.coe_smul, inner_smul_left, map_smulₛₗ, RingHom.id_apply,
                  smul_eq_mul]; ring })
      (G := { toFun := fun φ : U ↦ ζ * f (φ : V)
              map_add' := fun φ₁ φ₂ ↦ by simp only [Submodule.coe_add, map_add, mul_add]
              map_smul' := fun c φ ↦ by
                simp only [Submodule.coe_smul, map_smulₛₗ, smul_eq_mul]; ring })
      (fun φ ↦ by
        have hφ := hu φ
        change (ζ * (P.shiftedForm q (u : V) (φ : V) -
          z * ⟪G.embed (φ : V), G.embed (u : V)⟫_ℂ)).re = (ζ * (-f (φ : V))).re at hφ
        have hneg : (ζ * (z * ⟪G.embed (φ : V), G.embed (u : V)⟫_ℂ -
            P.shiftedForm q (u : V) (φ : V))).re =
            -(ζ * (P.shiftedForm q (u : V) (φ : V) -
              z * ⟪G.embed (φ : V), G.embed (u : V)⟫_ℂ)).re := by
          rw [← Complex.neg_re]; congr 1; ring
        have hneg2 : (ζ * f (φ : V)).re = -(ζ * (-f (φ : V))).re := by
          rw [← Complex.neg_re]; congr 1; ring
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; linarith) ψ
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at hconj
    exact mul_left_cancel₀ hζ0 hconj
  · change (ζ * (P.shiftedForm q (u' : V) (ψ : V) -
      z * ⟪G.embed (ψ : V), G.embed (u' : V)⟫_ℂ)).re = (ζ * (-f (ψ : V))).re
    congr 2; linear_combination -(hu' ψ)

private noncomputable def subspaceResOfVar (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (z : ℂ) (U : Submodule ℂ V) (C : ℝ)
    (hex : ∀ f : Antidual V, ∃ u : U,
      (∀ ψ : U, z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ - P.shiftedForm q (u : V) (ψ : V) =
        f (ψ : V)) ∧
      (∀ u' : U, (∀ ψ : U, z * ⟪G.embed (ψ : V), G.embed (u' : V)⟫_ℂ -
        P.shiftedForm q (u' : V) (ψ : V) = f (ψ : V)) → u' = u))
    (hbound : ∀ f : Antidual V, ‖((hex f).choose : V)‖ ≤ C * ‖f‖) :
    Antidual V →L[ℝ] U :=
  let sol : Antidual V → U := fun f ↦ (hex f).choose
  let hsol : ∀ f : Antidual V, ∀ ψ : U,
      z * ⟪G.embed (ψ : V), G.embed (sol f : V)⟫_ℂ -
        P.shiftedForm q (sol f : V) (ψ : V) = f (ψ : V) :=
    fun f ↦ (hex f).choose_spec.1
  let huniq : ∀ (f : Antidual V) (u' : U),
      (∀ ψ : U, z * ⟪G.embed (ψ : V), G.embed (u' : V)⟫_ℂ -
        P.shiftedForm q (u' : V) (ψ : V) = f (ψ : V)) → u' = sol f :=
    fun f ↦ (hex f).choose_spec.2
  LinearMap.mkContinuous
    { toFun := sol
      map_add' := fun f₁ f₂ ↦ (huniq (f₁ + f₂) (sol f₁ + sol f₂) fun ψ ↦ by
        rw [Submodule.coe_add, map_add, inner_add_right, map_add, LinearMap.add_apply, add_apply]
        linear_combination hsol f₁ ψ + hsol f₂ ψ).symm
      map_smul' := fun r f ↦ (huniq (r • f) (r • sol f) fun ψ ↦ by
        have hcoe : ((r • sol f : U) : V) = (r : ℂ) • (sol f : V) := rfl
        have hr : (r • f) (ψ : V) = (r : ℂ) * f (ψ : V) := rfl
        rw [hcoe, map_smul, inner_smul_right, map_smul, LinearMap.smul_apply, smul_eq_mul, hr]
        linear_combination (r : ℂ) * hsol f ψ).symm }
    C hbound

private lemma exists_unique_subspace_zero_resolvent (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    ∃! u : U, ∀ ψ : U, (0 : ℂ) * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ -
      P.shiftedForm q (u : V) (ψ : V) = f (ψ : V) :=
  P.exists_unique_subspace_var q 0 1 P.μ₀_pos le_rfl norm_one
    (fun ψ ↦ by simpa only [one_mul] using P.re_shiftedForm_ge q ψ) (by simp) U f

/-- Zero-frequency Lax–Milgram inverse $f \mapsto u_0 \in U$ solving
$-a_\kappa(\mathbf{q}; u_0, \psi) = f(\psi)$ for all $\psi \in U$. -/
def subspaceZeroResolvent (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] : Antidual V →L[ℝ] U :=
  subspaceResOfVar P q 0 U P.μ₀⁻¹
    (fun f ↦ P.exists_unique_subspace_zero_resolvent q U f)
    (fun f ↦ by
      set u : U := (P.exists_unique_subspace_zero_resolvent q U f).choose
      have hu := (P.exists_unique_subspace_zero_resolvent q U f).choose_spec.1 u
      have hu' : P.shiftedForm q (u : V) (u : V) = -f (u : V) := by linear_combination -hu
      have hμ := P.μ₀_pos
      have h1 : P.μ₀ * ‖(u : V)‖ ^ 2 ≤ ‖f‖ * ‖(u : V)‖ := by
        calc P.μ₀ * ‖(u : V)‖ ^ 2 ≤ (P.shiftedForm q (u : V) (u : V)).re :=
              P.re_shiftedForm_ge q _
          _ = (-f (u : V)).re := by rw [hu']
          _ ≤ ‖f (u : V)‖ := by simpa only [norm_neg] using Complex.re_le_norm (-f (u : V))
          _ ≤ ‖f‖ * ‖(u : V)‖ := f.le_opNorm _
      change ‖(u : V)‖ ≤ P.μ₀⁻¹ * ‖f‖
      rcases eq_or_lt_of_le (norm_nonneg (u : V)) with h0 | hpos
      · rw [← h0]; positivity
      · rw [inv_mul_eq_div, le_div_iff₀ hμ]; nlinarith)

theorem subspaceZeroResolvent_spec (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) (ψ : U) :
    -P.shiftedForm q (P.subspaceZeroResolvent q U f : V) (ψ : V) = f (ψ : V) := by
  dsimp only [subspaceZeroResolvent, subspaceResOfVar]
  have h := (P.exists_unique_subspace_zero_resolvent q U f).choose_spec.1 ψ
  rwa [zero_mul, zero_sub] at h

theorem subspaceZeroResolvent_unique (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) (u : U)
    (hu : ∀ ψ : U, -P.shiftedForm q (u : V) (ψ : V) = f (ψ : V)) :
    u = P.subspaceZeroResolvent q U f := by
  dsimp only [subspaceZeroResolvent, subspaceResOfVar]
  exact (P.exists_unique_subspace_zero_resolvent q U f).choose_spec.2 u
    (fun ψ ↦ by rw [zero_mul, zero_sub]; exact hu ψ)

theorem norm_subspaceZeroResolvent_le (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    ‖(P.subspaceZeroResolvent q U f : V)‖ ≤ P.μ₀⁻¹ * ‖f‖ := by
  dsimp only [subspaceZeroResolvent, subspaceResOfVar]
  set u : U := (P.exists_unique_subspace_zero_resolvent q U f).choose
  have hu := (P.exists_unique_subspace_zero_resolvent q U f).choose_spec.1 u
  have hu' : P.shiftedForm q (u : V) (u : V) = -f (u : V) := by linear_combination -hu
  have hμ := P.μ₀_pos
  have h1 : P.μ₀ * ‖(u : V)‖ ^ 2 ≤ ‖f‖ * ‖(u : V)‖ := by
    calc P.μ₀ * ‖(u : V)‖ ^ 2 ≤ (P.shiftedForm q (u : V) (u : V)).re := P.re_shiftedForm_ge q _
      _ = (-f (u : V)).re := by rw [hu']
      _ ≤ ‖f (u : V)‖ := by simpa only [norm_neg] using Complex.re_le_norm (-f (u : V))
      _ ≤ ‖f‖ * ‖(u : V)‖ := f.le_opNorm _
  change ‖(u : V)‖ ≤ P.μ₀⁻¹ * ‖f‖
  rcases eq_or_lt_of_le (norm_nonneg (u : V)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [inv_mul_eq_div, le_div_iff₀ hμ]; nlinarith

theorem subspaceZeroResolvent_sub_param (P : ParabolicFormFamily Q V H G ν) (q₁ q₂ : Q)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    ‖(P.subspaceZeroResolvent q₁ U f : V) - (P.subspaceZeroResolvent q₂ U f : V)‖ ≤
      P.μ₀⁻¹ ^ 2 * dist q₁ q₂ * ‖f‖ := by
  set u₁ := P.subspaceZeroResolvent q₁ U f
  set u₂ := P.subspaceZeroResolvent q₂ U f
  have hμ := P.μ₀_pos
  have h1 : P.μ₀ * ‖(u₁ : V) - (u₂ : V)‖ ^ 2 ≤
      dist q₁ q₂ * ‖(u₂ : V)‖ * ‖(u₁ : V) - (u₂ : V)‖ := by
    calc P.μ₀ * ‖(u₁ : V) - (u₂ : V)‖ ^ 2
        ≤ (P.shiftedForm q₁ ((u₁ : V) - (u₂ : V)) ((u₁ : V) - (u₂ : V))).re :=
          P.re_shiftedForm_ge q₁ _
      _ ≤ ‖P.shiftedForm q₁ ((u₁ : V) - (u₂ : V)) ((u₁ : V) - (u₂ : V))‖ :=
          Complex.re_le_norm _
      _ = ‖P.shiftedForm q₂ (u₂ : V) ((u₁ : V) - (u₂ : V)) -
            P.shiftedForm q₁ (u₂ : V) ((u₁ : V) - (u₂ : V))‖ := by
          congr 1
          have hlin : P.shiftedForm q₁ ((u₁ : V) - (u₂ : V)) ((u₁ : V) - (u₂ : V)) =
              P.shiftedForm q₁ (u₁ : V) ((u₁ - u₂ : U) : V) -
              P.shiftedForm q₁ (u₂ : V) ((u₁ - u₂ : U) : V) := by
            change P.shiftedForm q₁ ((u₁ : V) - (u₂ : V)) ((u₁ - u₂ : U) : V) = _
            rw [map_sub, LinearMap.sub_apply]
          rw [hlin]
          have e1 := P.subspaceZeroResolvent_spec q₁ U f (u₁ - u₂)
          have e2 := P.subspaceZeroResolvent_spec q₂ U f (u₁ - u₂)
          linear_combination -e1 + e2
      _ ≤ dist q₂ q₁ * ‖(u₂ : V)‖ * ‖(u₁ : V) - (u₂ : V)‖ :=
          P.shiftedForm_sub_param_le q₂ q₁ _ _
      _ = dist q₁ q₂ * ‖(u₂ : V)‖ * ‖(u₁ : V) - (u₂ : V)‖ := by rw [dist_comm]
  have hu₂ : ‖(u₂ : V)‖ ≤ P.μ₀⁻¹ * ‖f‖ := P.norm_subspaceZeroResolvent_le q₂ U f
  rcases eq_or_lt_of_le (norm_nonneg ((u₁ : V) - (u₂ : V))) with h0 | hpos
  · rw [← h0]; positivity
  · have h2 : P.μ₀ * ‖(u₁ : V) - (u₂ : V)‖ ≤ dist q₁ q₂ * ‖(u₂ : V)‖ := by nlinarith
    calc ‖(u₁ : V) - (u₂ : V)‖ ≤ P.μ₀⁻¹ * (dist q₁ q₂ * ‖(u₂ : V)‖) := by
          rw [inv_mul_eq_div, le_div_iff₀ hμ]; linarith
      _ ≤ P.μ₀⁻¹ * (dist q₁ q₂ * (P.μ₀⁻¹ * ‖f‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu₂ dist_nonneg)
            (inv_nonneg.mpr hμ.le)
      _ = P.μ₀⁻¹ ^ 2 * dist q₁ q₂ * ‖f‖ := by ring

private lemma exists_unique_subspace_resolvent (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    ∃! u : U, ∀ ψ : U,
      z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ - P.shiftedForm q (u : V) (ψ : V) =
        f (ψ : V) := by
  obtain ⟨ζ, c₁, c₂, hc₁, hc₂, hζ_norm, hζ_form, hζ_z⟩ := P.exists_sector_rotation q hz
  exact P.exists_unique_subspace_var q z ζ hc₁ hc₂.le hζ_norm hζ_form hζ_z U f

/-- Subspace Lax–Milgram resolvent $R_U(\mathbf{q}, z) : V^* \to U$ solving
$z \langle \iota \psi, \iota u \rangle_H - a_\kappa(\mathbf{q}; u, \psi) = f(\psi)$ for all
$\psi \in U$ and $z \notin \Sigma_\omega$. -/
def subspaceResolvent (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] : Antidual V →L[ℝ] U :=
  let c₁ : ℝ := (P.exists_sector_rotation q hz).choose_spec.choose
  subspaceResOfVar P q z U c₁⁻¹
    (fun f ↦ P.exists_unique_subspace_resolvent q hz U f)
    (fun f ↦ by
      obtain ⟨c₂, hc₁, hc₂, hζ_norm, hζ_form, hζ_z⟩ :=
        (P.exists_sector_rotation q hz).choose_spec.choose_spec
      set u : U := (P.exists_unique_subspace_resolvent q hz U f).choose
      have hu := (P.exists_unique_subspace_resolvent q hz U f).choose_spec.1
      have he := P.subspace_resolvent_energy_bound q hζ_norm hζ_form hζ_z hu
      have h1 : c₁ * ‖(u : V)‖ ^ 2 ≤ ‖f‖ * ‖(u : V)‖ :=
        ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc₂.le (norm_nonneg z))
          (sq_nonneg _))).trans he).trans (f.le_opNorm _)
      change ‖(u : V)‖ ≤ c₁⁻¹ * ‖f‖
      rcases eq_or_lt_of_le (norm_nonneg (u : V)) with h0 | hpos
      · rw [← h0]; positivity
      · rw [inv_mul_eq_div, le_div_iff₀ hc₁]; nlinarith)

theorem subspaceResolvent_spec (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) (ψ : U) :
    z * ⟪G.embed (ψ : V), G.embed (P.subspaceResolvent q hz U f : V)⟫_ℂ -
      P.shiftedForm q (P.subspaceResolvent q hz U f : V) (ψ : V) = f (ψ : V) := by
  dsimp only [subspaceResolvent, subspaceResOfVar]
  exact (P.exists_unique_subspace_resolvent q hz U f).choose_spec.1 ψ

theorem subspaceResolvent_unique (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) (u : U)
    (hu : ∀ ψ : U, z * ⟪G.embed (ψ : V), G.embed (u : V)⟫_ℂ -
      P.shiftedForm q (u : V) (ψ : V) = f (ψ : V)) :
    u = P.subspaceResolvent q hz U f := by
  dsimp only [subspaceResolvent, subspaceResOfVar]
  exact (P.exists_unique_subspace_resolvent q hz U f).choose_spec.2 u hu

theorem subspaceResolvent_smul_complex (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] (c : ℂ) (g : H) :
    P.subspaceResolvent q hz U (G.pivot (c • g)) =
      c • P.subspaceResolvent q hz U (G.pivot g) := by
  refine (P.subspaceResolvent_unique q hz U (G.pivot (c • g)) _ fun ψ ↦ ?_).symm
  rw [Submodule.coe_smul, map_smul, inner_smul_right, map_smul, LinearMap.smul_apply, smul_eq_mul,
    GelfandTriple.pivot_apply, inner_smul_right]
  have hspec := P.subspaceResolvent_spec q hz U (G.pivot g) ψ
  rw [GelfandTriple.pivot_apply] at hspec
  linear_combination c * hspec

theorem subspaceResolvent_pivot_embed_zero (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle) (hz0 : z ≠ 0)
    (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) :
    z • P.subspaceResolvent q hz U
        (G.pivot (G.embed (P.subspaceZeroResolvent q U f : V))) =
      P.subspaceZeroResolvent q U f - P.subspaceResolvent q hz U f := by
  set u₀ := P.subspaceZeroResolvent q U f
  set u_z := P.subspaceResolvent q hz U f
  have h1 : z⁻¹ • (u₀ - u_z) = P.subspaceResolvent q hz U (G.pivot (G.embed (u₀ : V))) := by
    refine P.subspaceResolvent_unique q hz U (G.pivot (G.embed (u₀ : V))) _ fun ψ ↦ ?_
    rw [Submodule.coe_smul, Submodule.coe_sub, map_smul, map_sub, inner_smul_right,
      inner_sub_right, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul, GelfandTriple.pivot_apply]
    have h0 := P.subspaceZeroResolvent_spec q U f ψ
    have hz_eq := P.subspaceResolvent_spec q hz U f ψ
    have halg : z * (z⁻¹ * (⟪G.embed (ψ : V), G.embed (u₀ : V)⟫_ℂ -
        ⟪G.embed (ψ : V), G.embed (u_z : V)⟫_ℂ)) -
        z⁻¹ * (P.shiftedForm q (u₀ : V) (ψ : V) - P.shiftedForm q (u_z : V) (ψ : V)) =
        (z * ⟪G.embed (ψ : V), G.embed (u₀ : V)⟫_ℂ - P.shiftedForm q (u₀ : V) (ψ : V) -
          (z * ⟪G.embed (ψ : V), G.embed (u_z : V)⟫_ℂ -
            P.shiftedForm q (u_z : V) (ψ : V))) * z⁻¹ := by ring
    rw [halg, hz_eq]
    have h0' : -P.shiftedForm q (u₀ : V) (ψ : V) = f (ψ : V) := h0
    have h2 : z * ⟪G.embed (ψ : V), G.embed (u₀ : V)⟫_ℂ - P.shiftedForm q (u₀ : V) (ψ : V) -
        f (ψ : V) = z * ⟪G.embed (ψ : V), G.embed (u₀ : V)⟫_ℂ := by linear_combination h0'
    rw [h2]; field_simp [hz0]
  rw [← h1, smul_inv_smul₀ hz0]

theorem exists_uniform_subspaceResolvent_bounds (P : ParabolicFormFamily Q V H G ν)
    {θ : ℝ} (hωθ : P.sectorAngle < θ) (hθπ : θ < Real.pi) :
    ∃ K_V K_H K_HV : ℝ, 0 < K_V ∧ 0 < K_H ∧ 0 < K_HV ∧
      ∀ (q : Q) (U : Submodule ℂ V) [CompleteSpace U] {z : ℂ},
        z ∉ Complex.closedSector θ →
        ∀ (hz : z ∉ Complex.closedSector P.sectorAngle),
          (∀ f : Antidual V, ‖(P.subspaceResolvent q hz U f : V)‖ ≤ K_V * ‖f‖) ∧
          (∀ g : H, ‖G.embed (P.subspaceResolvent q hz U (G.pivot g) : V)‖ ≤
            K_H * ‖z‖⁻¹ * ‖g‖) ∧
          (∀ g : H, ‖(P.subspaceResolvent q hz U (G.pivot g) : V)‖ ≤
            K_HV * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖g‖) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hrot⟩ := P.exists_sector_rotation_of_angle hωθ hθπ
  refine ⟨c₁⁻¹, c₂⁻¹, (c₁ * c₂) ^ (-(1 / 2 : ℝ)), inv_pos.mpr hc₁, inv_pos.mpr hc₂,
    Real.rpow_pos_of_pos (mul_pos hc₁ hc₂) _, fun q U _ z hzθ hzω ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h0 ↦ hzθ (h0 ▸ Complex.zero_mem_closedSector _)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨ζ, hζ_norm, hζ_form, hζ_z⟩ := hrot q hzθ
  refine ⟨fun f ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · set u := P.subspaceResolvent q hzω U f
    have he := P.subspace_resolvent_energy_bound q hζ_norm hζ_form hζ_z
      (P.subspaceResolvent_spec q hzω U f)
    have h1 : c₁ * ‖(u : V)‖ ^ 2 ≤ ‖f‖ * ‖(u : V)‖ :=
      ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc₂.le (norm_nonneg z))
        (sq_nonneg _))).trans he).trans (f.le_opNorm _)
    rcases eq_or_lt_of_le (norm_nonneg (u : V)) with h0 | hpos
    · rw [← h0]; positivity
    · rw [inv_mul_eq_div, le_div_iff₀ hc₁]; nlinarith
  · set u := P.subspaceResolvent q hzω U (G.pivot g)
    have he := P.subspace_resolvent_energy_bound q hζ_norm hζ_form hζ_z
      (P.subspaceResolvent_spec q hzω U (G.pivot g))
    rw [GelfandTriple.pivot_apply] at he
    have h1 : c₂ * ‖z‖ * ‖G.embed (u : V)‖ ^ 2 ≤ ‖G.embed (u : V)‖ * ‖g‖ :=
      ((le_add_of_nonneg_left (mul_nonneg hc₁.le (sq_nonneg _))).trans he).trans
        (norm_inner_le_norm _ _)
    rcases eq_or_lt_of_le (norm_nonneg (G.embed (u : V))) with h0 | hpos
    · rw [← h0]; positivity
    · have h2 : c₂ * ‖z‖ * ‖G.embed (u : V)‖ ≤ ‖g‖ := by nlinarith
      calc ‖G.embed (u : V)‖ = (c₂ * ‖z‖)⁻¹ * (c₂ * ‖z‖ * ‖G.embed (u : V)‖) := by
            field_simp [hc₂.ne', hzn.ne']
        _ ≤ (c₂ * ‖z‖)⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c₂⁻¹ * ‖z‖⁻¹ * ‖g‖ := by rw [mul_inv]
  · set u := P.subspaceResolvent q hzω U (G.pivot g)
    have he := P.subspace_resolvent_energy_bound q hζ_norm hζ_form hζ_z
      (P.subspaceResolvent_spec q hzω U (G.pivot g))
    rw [GelfandTriple.pivot_apply] at he
    have hH : ‖G.embed (u : V)‖ ≤ c₂⁻¹ * ‖z‖⁻¹ * ‖g‖ := by
      have h1 : c₂ * ‖z‖ * ‖G.embed (u : V)‖ ^ 2 ≤ ‖G.embed (u : V)‖ * ‖g‖ :=
        ((le_add_of_nonneg_left (mul_nonneg hc₁.le (sq_nonneg _))).trans he).trans
          (norm_inner_le_norm _ _)
      rcases eq_or_lt_of_le (norm_nonneg (G.embed (u : V))) with h0 | hpos
      · rw [← h0]; positivity
      · have h2 : c₂ * ‖z‖ * ‖G.embed (u : V)‖ ≤ ‖g‖ := by nlinarith
        calc ‖G.embed (u : V)‖ = (c₂ * ‖z‖)⁻¹ * (c₂ * ‖z‖ * ‖G.embed (u : V)‖) := by
              field_simp [hc₂.ne', hzn.ne']
          _ ≤ (c₂ * ‖z‖)⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = c₂⁻¹ * ‖z‖⁻¹ * ‖g‖ := by rw [mul_inv]
    have hVsq : ‖(u : V)‖ ^ 2 ≤ (c₁ * c₂)⁻¹ * ‖z‖⁻¹ * ‖g‖ ^ 2 := by
      have h1 : c₁ * ‖(u : V)‖ ^ 2 ≤ ‖G.embed (u : V)‖ * ‖g‖ :=
        ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc₂.le hzn.le)
          (sq_nonneg _))).trans he).trans (norm_inner_le_norm _ _)
      have h2 : c₁ * ‖(u : V)‖ ^ 2 ≤ c₂⁻¹ * ‖z‖⁻¹ * ‖g‖ ^ 2 :=
        h1.trans ((mul_le_mul_of_nonneg_right hH (norm_nonneg g)).trans_eq (by ring))
      calc ‖(u : V)‖ ^ 2 = c₁⁻¹ * (c₁ * ‖(u : V)‖ ^ 2) := by field_simp [hc₁.ne']
        _ ≤ c₁⁻¹ * (c₂⁻¹ * ‖z‖⁻¹ * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc₁.le)
        _ = (c₁ * c₂)⁻¹ * ‖z‖⁻¹ * ‖g‖ ^ 2 := by rw [mul_inv]; ring
    have hrpow : ∀ x : ℝ, 0 < x → Real.sqrt x⁻¹ = x ^ (-(1 / 2 : ℝ)) := fun x hx ↦ by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hx.le, Real.rpow_neg hx.le]
    calc ‖(u : V)‖ = Real.sqrt (‖(u : V)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((c₁ * c₂)⁻¹ * ‖z‖⁻¹ * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hVsq
      _ = Real.sqrt (c₁ * c₂)⁻¹ * Real.sqrt ‖z‖⁻¹ * Real.sqrt (‖g‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = (c₁ * c₂) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖g‖ := by
          rw [hrpow (c₁ * c₂) (mul_pos hc₁ hc₂), hrpow ‖z‖ hzn, Real.sqrt_sq (norm_nonneg g)]

theorem subspaceResolvent_sub_param_of_angle (P : ParabolicFormFamily Q V H G ν)
    {θ : ℝ} (hωθ : P.sectorAngle < θ) (hθπ : θ < Real.pi) :
    ∃ L_V L_HV : ℝ, 0 < L_V ∧ 0 < L_HV ∧
      ∀ (q₁ q₂ : Q) (U : Submodule ℂ V) [CompleteSpace U] {z : ℂ},
        z ∉ Complex.closedSector θ →
        ∀ (hz : z ∉ Complex.closedSector P.sectorAngle),
          (∀ f : Antidual V,
            ‖(P.subspaceResolvent q₁ hz U f : V) - (P.subspaceResolvent q₂ hz U f : V)‖ ≤
              L_V * dist q₁ q₂ * ‖f‖) ∧
          (∀ g : H,
            ‖(P.subspaceResolvent q₁ hz U (G.pivot g) : V) -
              (P.subspaceResolvent q₂ hz U (G.pivot g) : V)‖ ≤
              L_HV * ‖z‖ ^ (-(1 / 2 : ℝ)) * dist q₁ q₂ * ‖g‖) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hrot⟩ := P.exists_sector_rotation_of_angle hωθ hθπ
  obtain ⟨K_V, _, K_HV, hKV, _, hKHV, hbounds⟩ :=
    P.exists_uniform_subspaceResolvent_bounds hωθ hθπ
  refine ⟨c₁⁻¹ * K_V, c₁⁻¹ * K_HV, mul_pos (inv_pos.mpr hc₁) hKV,
    mul_pos (inv_pos.mpr hc₁) hKHV, fun q₁ q₂ U _ z hzθ hzω ↦ ?_⟩
  obtain ⟨ζ, hζ_norm, hζ_form, hζ_z⟩ := hrot q₁ hzθ
  have hdiff : ∀ (f : Antidual V),
      ‖(P.subspaceResolvent q₁ hzω U f : V) - (P.subspaceResolvent q₂ hzω U f : V)‖ ≤
        c₁⁻¹ * dist q₁ q₂ * ‖(P.subspaceResolvent q₂ hzω U f : V)‖ := fun f ↦ by
    set u₁ := P.subspaceResolvent q₁ hzω U f
    set u₂ := P.subspaceResolvent q₂ hzω U f
    let diffF : Antidual V := LinearMap.mkContinuous
      { toFun := fun ψ ↦ P.shiftedForm q₁ (u₂ : V) ψ - P.shiftedForm q₂ (u₂ : V) ψ
        map_add' := fun ψ₁ ψ₂ ↦ by simp only [map_add]; abel
        map_smul' := fun c ψ ↦ by simp only [map_smulₛₗ, smul_sub] }
      (dist q₁ q₂ * ‖(u₂ : V)‖) (fun ψ ↦ P.shiftedForm_sub_param_le q₁ q₂ (u₂ : V) ψ)
    have hvar : ∀ ψ : U, z * ⟪G.embed (ψ : V), G.embed ((u₁ - u₂ : U) : V)⟫_ℂ -
        P.shiftedForm q₁ ((u₁ - u₂ : U) : V) (ψ : V) = diffF (ψ : V) := fun ψ ↦ by
      change z * ⟪G.embed (ψ : V), G.embed ((u₁ - u₂ : U) : V)⟫_ℂ -
        P.shiftedForm q₁ ((u₁ - u₂ : U) : V) (ψ : V) =
        P.shiftedForm q₁ (u₂ : V) (ψ : V) - P.shiftedForm q₂ (u₂ : V) (ψ : V)
      rw [Submodule.coe_sub, map_sub, inner_sub_right, map_sub, LinearMap.sub_apply]
      have e1 := P.subspaceResolvent_spec q₁ hzω U f ψ
      have e2 := P.subspaceResolvent_spec q₂ hzω U f ψ
      linear_combination e1 - e2
    have he := P.subspace_resolvent_energy_bound q₁ hζ_norm hζ_form hζ_z hvar
    have h1 : c₁ * ‖((u₁ - u₂ : U) : V)‖ ^ 2 ≤ dist q₁ q₂ * ‖(u₂ : V)‖ * ‖((u₁ - u₂ : U) : V)‖ :=
      ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc₂.le (norm_nonneg z))
        (sq_nonneg _))).trans he).trans (P.shiftedForm_sub_param_le q₁ q₂ _ _)
    change ‖((u₁ - u₂ : U) : V)‖ ≤ c₁⁻¹ * dist q₁ q₂ * ‖(u₂ : V)‖
    rcases eq_or_lt_of_le (norm_nonneg ((u₁ - u₂ : U) : V)) with h0 | hpos
    · rw [← h0]; positivity
    · rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hc₁]; nlinarith
  refine ⟨fun f ↦ (hdiff f).trans ?_, fun g ↦ (hdiff (G.pivot g)).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left ((hbounds q₂ U hzθ hzω).1 f) (by positivity)).trans_eq
      (by ring)
  · exact (mul_le_mul_of_nonneg_left ((hbounds q₂ U hzθ hzω).2.2 g) (by positivity)).trans_eq
      (by ring)

theorem subspaceResolvent_sub_z_of_angle (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {θ : ℝ} (hωθ : P.sectorAngle < θ) (hθπ : θ < Real.pi) :
    ∃ C_z > 0, ∀ (U : Submodule ℂ V) [CompleteSpace U] (f : Antidual V) {z₁ z₂ : ℂ},
      z₁ ∉ Complex.closedSector θ →
      ∀ (hz₁ω : z₁ ∉ Complex.closedSector P.sectorAngle)
        (hz₂ω : z₂ ∉ Complex.closedSector P.sectorAngle),
        ‖(P.subspaceResolvent q hz₁ω U f : V) - (P.subspaceResolvent q hz₂ω U f : V)‖ ≤
          C_z * ‖G.embed (P.subspaceResolvent q hz₂ω U f : V)‖ * ‖z₁ - z₂‖ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hrot⟩ := P.exists_sector_rotation_of_angle hωθ hθπ
  refine ⟨c₁⁻¹ * (‖G.embed‖ + 1), by positivity, fun U _ f z₁ z₂ hz₁θ hz₁ω hz₂ω ↦ ?_⟩
  obtain ⟨ζ, hζ_norm, hζ_form, hζ_z⟩ := hrot q hz₁θ
  set u₁ := P.subspaceResolvent q hz₁ω U f
  set u₂ := P.subspaceResolvent q hz₂ω U f
  have hvar : ∀ ψ : U, z₁ * ⟪G.embed (ψ : V), G.embed ((u₁ - u₂ : U) : V)⟫_ℂ -
      P.shiftedForm q ((u₁ - u₂ : U) : V) (ψ : V) =
      G.pivot ((z₂ - z₁) • G.embed (u₂ : V)) (ψ : V) := fun ψ ↦ by
    rw [Submodule.coe_sub, map_sub, inner_sub_right, map_sub, LinearMap.sub_apply,
      GelfandTriple.pivot_apply, inner_smul_right]
    have e1 := P.subspaceResolvent_spec q hz₁ω U f ψ
    have e2 := P.subspaceResolvent_spec q hz₂ω U f ψ
    linear_combination e1 - e2
  have he := P.subspace_resolvent_energy_bound q hζ_norm hζ_form hζ_z hvar
  have h1 : c₁ * ‖((u₁ - u₂ : U) : V)‖ ^ 2 ≤
      (‖G.embed‖ + 1) * ‖G.embed (u₂ : V)‖ * ‖z₁ - z₂‖ * ‖((u₁ - u₂ : U) : V)‖ := by
    calc c₁ * ‖((u₁ - u₂ : U) : V)‖ ^ 2
        ≤ ‖G.pivot ((z₂ - z₁) • G.embed (u₂ : V)) ((u₁ - u₂ : U) : V)‖ :=
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc₂.le (norm_nonneg z₁))
            (sq_nonneg _))).trans he
      _ ≤ ‖G.pivot ((z₂ - z₁) • G.embed (u₂ : V))‖ * ‖((u₁ - u₂ : U) : V)‖ :=
          (G.pivot _).le_opNorm _
      _ ≤ (‖G.embed‖ * ‖(z₂ - z₁) • G.embed (u₂ : V)‖) * ‖((u₁ - u₂ : U) : V)‖ :=
          mul_le_mul_of_nonneg_right (G.norm_pivot_le _) (norm_nonneg _)
      _ ≤ ((‖G.embed‖ + 1) * (‖z₁ - z₂‖ * ‖G.embed (u₂ : V)‖)) * ‖((u₁ - u₂ : U) : V)‖ := by
          rw [norm_smul, norm_sub_rev]
          gcongr; linarith
      _ = (‖G.embed‖ + 1) * ‖G.embed (u₂ : V)‖ * ‖z₁ - z₂‖ * ‖((u₁ - u₂ : U) : V)‖ := by ring
  change ‖((u₁ - u₂ : U) : V)‖ ≤ c₁⁻¹ * (‖G.embed‖ + 1) * ‖G.embed (u₂ : V)‖ * ‖z₁ - z₂‖
  rcases eq_or_lt_of_le (norm_nonneg ((u₁ - u₂ : U) : V)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [mul_assoc c₁⁻¹ _, mul_assoc c₁⁻¹ _, inv_mul_eq_div, le_div_iff₀ hc₁]; nlinarith

/-! ### Subspace part operator and $V$-level Lax–Milgram resolvents -/

private lemma subspace_inner_unique (G : GelfandTriple V H) {U : Submodule ℂ V} {g₁ g₂ : U}
    (h : ∀ ψ : U, ⟪G.embed (ψ : V), G.embed (g₁ : V)⟫_ℂ = ⟪G.embed (ψ : V), G.embed (g₂ : V)⟫_ℂ) :
    g₁ = g₂ := by
  have h0 : ⟪G.embed ((g₁ - g₂ : U) : V), G.embed ((g₁ - g₂ : U) : V)⟫_ℂ = 0 := by
    have hsub : G.embed ((g₁ - g₂ : U) : V) = G.embed (g₁ : V) - G.embed (g₂ : V) := by
      rw [Submodule.coe_sub, map_sub]
    calc ⟪G.embed ((g₁ - g₂ : U) : V), G.embed ((g₁ - g₂ : U) : V)⟫_ℂ
        = ⟪G.embed ((g₁ - g₂ : U) : V), G.embed (g₁ : V) - G.embed (g₂ : V)⟫_ℂ := by
            nth_rw 2 [hsub]
      _ = ⟪G.embed ((g₁ - g₂ : U) : V), G.embed (g₁ : V)⟫_ℂ -
            ⟪G.embed ((g₁ - g₂ : U) : V), G.embed (g₂ : V)⟫_ℂ := inner_sub_right _ _ _
      _ = 0 := sub_eq_zero.mpr (h (g₁ - g₂))
  have hnorm : ‖G.embed ((g₁ - g₂ : U) : V)‖ = 0 :=
    sq_eq_zero_iff.mp (by rw [← re_inner_self_eq_norm_sq, h0, Complex.zero_re])
  exact sub_eq_zero.mp (Subtype.ext (G.injective_embed
    ((norm_eq_zero.mp hnorm).trans G.embed.map_zero.symm)))

/-- Part operator $L_U(\mathbf{q}) : U \toₗ.[\mathbb{C}] U$ of $a_\kappa(\mathbf{q}; \cdot, \cdot)$
on a complete subspace $U \le V$. -/
def subspacePartOp (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) : U →ₗ.[ℂ] U where
  domain :=
    { carrier := { u : U | ∃ g : U, ∀ ψ : U,
        P.shiftedForm q (u : V) (ψ : V) = ⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ }
      zero_mem' := ⟨0, fun ψ ↦ by simp⟩
      add_mem' := fun {u₁ u₂} ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₁ + g₂, fun ψ ↦ by
        rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add, LinearMap.add_apply,
          inner_add_right, hg₁ ψ, hg₂ ψ]⟩
      smul_mem' := fun c {u} ⟨g, hg⟩ ↦ ⟨c • g, fun ψ ↦ by
        rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul, LinearMap.smul_apply,
          inner_smul_right, smul_eq_mul, hg ψ]⟩ }
  toFun :=
    { toFun := fun u ↦ Classical.choose u.2
      map_add' := fun u₁ u₂ ↦ by
        apply subspace_inner_unique G
        intro ψ
        have h1 := Classical.choose_spec u₁.2 ψ
        have h2 := Classical.choose_spec u₂.2 ψ
        have h12 := Classical.choose_spec (u₁ + u₂).2 ψ
        change P.shiftedForm q ((u₁ + u₂ : U) : V) (ψ : V) =
          ⟪G.embed (ψ : V), G.embed ((Classical.choose (u₁ + u₂).2 : U) : V)⟫_ℂ at h12
        exact h12.symm.trans (by
          rw [Submodule.coe_add, map_add, LinearMap.add_apply, h1, h2, Submodule.coe_add,
            map_add, inner_add_right])
      map_smul' := fun c u ↦ by
        apply subspace_inner_unique G
        intro ψ
        have h1 := Classical.choose_spec u.2 ψ
        have hc := Classical.choose_spec (c • u).2 ψ
        change P.shiftedForm q ((c • u : U) : V) (ψ : V) =
          ⟪G.embed (ψ : V), G.embed ((Classical.choose (c • u).2 : U) : V)⟫_ℂ at hc
        rw [RingHom.id_apply]
        exact hc.symm.trans (by
          rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, h1,
            Submodule.coe_smul, map_smul, inner_smul_right]) }

theorem subspacePartOp_apply_spec (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) (u : (P.subspacePartOp q U).domain) (ψ : U) :
    P.shiftedForm q ((u : U) : V) (ψ : V) =
      ⟪G.embed (ψ : V), G.embed ((P.subspacePartOp q U u : U) : V)⟫_ℂ := by
  change P.shiftedForm q ((u : U) : V) (ψ : V) =
    ⟪G.embed (ψ : V), G.embed ((Classical.choose u.2 : U) : V)⟫_ℂ
  exact Classical.choose_spec u.2 ψ

/-- Complex-linear resolvent $U \toL[\mathbb{C}] U$ of `subspacePartOp` at
$z \notin \Sigma_\omega$. -/
def subspaceHResolvent (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] : U →L[ℂ] U :=
  LinearMap.mkContinuous
    { toFun := fun g : U ↦ P.subspaceResolvent q hz U (G.pivot (G.embed (g : V)))
      map_add' := fun g₁ g₂ ↦ by
        have hpiv : G.pivot (G.embed ((g₁ + g₂ : U) : V)) =
            G.pivot (G.embed (g₁ : V)) + G.pivot (G.embed (g₂ : V)) := by
          ext ψ; simp [Submodule.coe_add, map_add, inner_add_right]
        rw [hpiv, map_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, Submodule.coe_smul, map_smul, P.subspaceResolvent_smul_complex] }
    (‖P.subspaceResolvent q hz U‖ * (‖G.embed‖ ^ 2))
    (fun g ↦ by
      change ‖P.subspaceResolvent q hz U (G.pivot (G.embed (g : V)))‖ ≤
        ‖P.subspaceResolvent q hz U‖ * ‖G.embed‖ ^ 2 * ‖(g : V)‖
      calc ‖P.subspaceResolvent q hz U (G.pivot (G.embed (g : V)))‖
          ≤ ‖P.subspaceResolvent q hz U‖ * ‖G.pivot (G.embed (g : V))‖ :=
            (P.subspaceResolvent q hz U).le_opNorm _
        _ ≤ ‖P.subspaceResolvent q hz U‖ * (‖G.embed‖ * ‖G.embed (g : V)‖) :=
            mul_le_mul_of_nonneg_left (G.norm_pivot_le _) (norm_nonneg _)
        _ ≤ ‖P.subspaceResolvent q hz U‖ * (‖G.embed‖ * (‖G.embed‖ * ‖(g : V)‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G.embed.le_opNorm _)
              (norm_nonneg _)) (norm_nonneg _)
        _ = ‖P.subspaceResolvent q hz U‖ * ‖G.embed‖ ^ 2 * ‖(g : V)‖ := by ring)

theorem subspaceHResolvent_apply (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] (g : U) :
    P.subspaceHResolvent q hz U g = P.subspaceResolvent q hz U (G.pivot (G.embed (g : V))) := by
  have h : P.subspaceHResolvent q hz U g =
      P.subspaceResolvent q hz U (G.pivot (G.embed (g : V))) := by
    dsimp only [subspaceHResolvent, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
  exact h

theorem subspacePartOp_isResolventAt (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle)
    (U : Submodule ℂ V) [CompleteSpace U] :
    LinearPMap.IsResolventAt (P.subspacePartOp q U) z (P.subspaceHResolvent q hz U) := by
  have hmem : ∀ g : U, P.subspaceHResolvent q hz U g ∈ (P.subspacePartOp q U).domain :=
    fun g ↦ ⟨z • P.subspaceHResolvent q hz U g - g, fun ψ ↦ by
      have hspec := P.subspaceResolvent_spec q hz U (G.pivot (G.embed (g : V))) ψ
      rw [GelfandTriple.pivot_apply] at hspec
      rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_right,
        inner_smul_right, subspaceHResolvent_apply]
      linear_combination -hspec⟩
  refine
    { mem_domain := hmem
      smul_sub_apply := fun g ↦ by
        apply subspace_inner_unique G
        intro ψ
        rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_right,
          inner_smul_right]
        have hdom := P.subspacePartOp_apply_spec q U ⟨P.subspaceHResolvent q hz U g, hmem g⟩ ψ
        have hspec := P.subspaceResolvent_spec q hz U (G.pivot (G.embed (g : V))) ψ
        rw [GelfandTriple.pivot_apply] at hspec
        rw [← hdom]
        change z * ⟪G.embed (ψ : V),
            G.embed (P.subspaceResolvent q hz U (G.pivot (G.embed (g : V))) : V)⟫_ℂ -
          P.shiftedForm q
            (P.subspaceResolvent q hz U (G.pivot (G.embed (g : V))) : V) (ψ : V) =
          ⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ
        exact hspec
      apply_smul_sub := fun u ↦ by
        symm
        rw [subspaceHResolvent_apply]
        apply P.subspaceResolvent_unique q hz U
        intro ψ
        rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, GelfandTriple.pivot_apply,
          inner_sub_right, inner_smul_right, ← P.subspacePartOp_apply_spec q U u ψ] }

theorem isSectorialOfAngle_subspacePartOp (P : ParabolicFormFamily Q V H G ν) (q : Q)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    (P.subspacePartOp q U).IsSectorialOfAngle P.sectorAngle := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let embU : U →ₗ[ℂ] H := G.embed.toLinearMap.comp U.subtype
  have hemb_inj : Function.Injective embU := G.injective_embed.comp U.injective_subtype
  let eU : U ≃ₗ[ℂ] LinearMap.range embU := LinearEquiv.ofInjective embU hemb_inj
  let eUC : U ≃L[ℂ] LinearMap.range embU := eU.toContinuousLinearEquiv
  set C_U : ℝ := ‖eUC.symm.toContinuousLinearMap‖ + 1
  have hCU : 0 < C_U := by dsimp only [C_U]; positivity
  have hu_norm : ∀ u : U, ‖u‖ ≤ C_U * ‖G.embed (u : V)‖ := fun u ↦ by
    have h1 : u = eUC.symm ⟨G.embed (u : V), ⟨u, rfl⟩⟩ := by
      apply eU.injective
      exact Subtype.ext (congrArg Subtype.val
        (eUC.apply_symm_apply ⟨G.embed (u : V), ⟨u, rfl⟩⟩)).symm
    calc ‖u‖ = ‖eUC.symm ⟨G.embed (u : V), ⟨u, rfl⟩⟩‖ := congrArg norm h1
      _ ≤ ‖eUC.symm.toContinuousLinearMap‖ * ‖(⟨G.embed (u : V), ⟨u, rfl⟩⟩ :
            LinearMap.range embU)‖ := eUC.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C_U * ‖G.embed (u : V)‖ := by
          dsimp only [C_U]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hdom_top : (P.subspacePartOp q U).domain = ⊤ := by
    rw [eq_top_iff]; intro u _
    let _ : InnerProductSpace ℝ U := InnerProductSpace.rclikeToReal ℂ U
    let BH : U →L[ℝ] U →L[ℝ] ℝ := LinearMap.mkContinuous₂
      ({ toFun := fun g : U ↦
          ({ toFun := fun ψ : U ↦ (⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re
             map_add' := fun ψ₁ ψ₂ ↦ by simp only [Submodule.coe_add, map_add, inner_add_left,
               Complex.add_re]
             map_smul' := fun (r : ℝ) (ψ : U) ↦ by
               change (⟪G.embed ((r : ℂ) • (ψ : V)), G.embed (g : V)⟫_ℂ).re = _
               simp only [map_smul, inner_smul_left, smul_eq_mul, Complex.conj_ofReal,
                 Complex.re_ofReal_mul, RingHom.id_apply] } : U →ₗ[ℝ] ℝ)
         map_add' := fun g₁ g₂ ↦ by
           ext ψ
           simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
             map_add, inner_add_right, Complex.add_re]
         map_smul' := fun (r : ℝ) (g : U) ↦ by
           ext ψ
           change (⟪G.embed (ψ : V), G.embed ((r : ℂ) • (g : V))⟫_ℂ).re =
             r * (⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re
           simp only [map_smul, inner_smul_right, Complex.re_ofReal_mul] } :
        U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
      (‖G.embed‖ ^ 2)
      (fun g ψ ↦ by
        change |(⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re| ≤ ‖G.embed‖ ^ 2 * ‖(g : V)‖ * ‖(ψ : V)‖
        calc |(⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ).re|
            ≤ ‖⟪G.embed (ψ : V), G.embed (g : V)⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ (‖G.embed‖ * ‖(ψ : V)‖) * (‖G.embed‖ * ‖(g : V)‖) :=
              (norm_inner_le_norm _ _).trans (mul_le_mul (G.embed.le_opNorm _)
                (G.embed.le_opNorm _) (norm_nonneg _) (by positivity))
          _ = ‖G.embed‖ ^ 2 * ‖(g : V)‖ * ‖(ψ : V)‖ := by ring)
    have hBH : _root_.IsCoercive BH := ⟨(C_U ^ 2)⁻¹, by positivity, fun g ↦ by
      dsimp only [BH, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
      change (C_U ^ 2)⁻¹ * ‖g‖ * ‖g‖ ≤ (⟪G.embed (g : V), G.embed (g : V)⟫_ℂ).re
      rw [mul_assoc, ← sq, re_inner_self_eq_norm_sq, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      calc ‖g‖ ^ 2 ≤ (C_U * ‖G.embed (g : V)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg g) (hu_norm g) 2
        _ = ‖G.embed (g : V)‖ ^ 2 * C_U ^ 2 := by ring⟩
    let ℓ : StrongDual ℝ U := LinearMap.mkContinuous
      ({ toFun := fun ψ : U ↦ (P.shiftedForm q (u : V) (ψ : V)).re
         map_add' := fun ψ₁ ψ₂ ↦ by simp only [Submodule.coe_add, map_add, Complex.add_re]
         map_smul' := fun (r : ℝ) (ψ : U) ↦ by
           change (P.shiftedForm q (u : V) ((r : ℂ) • (ψ : V))).re = _
           simp only [map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul,
             RingHom.id_apply] } : U →ₗ[ℝ] ℝ)
      (P.shiftedBoundConst * ‖(u : V)‖)
      (fun ψ ↦ by
        change |(P.shiftedForm q (u : V) (ψ : V)).re| ≤ P.shiftedBoundConst * ‖(u : V)‖ * ‖(ψ : V)‖
        exact (Complex.abs_re_le_norm _).trans (P.norm_shiftedForm_le q _ _))
    obtain ⟨g, hg, _⟩ := hBH.existsUnique_forall_eq ℓ
    refine ⟨g, fun ψ ↦ ?_⟩
    exact (complex_eq_of_conjLinear_re_eq
      (F := { toFun := fun φ : U ↦ P.shiftedForm q (u : V) (φ : V)
              map_add' := fun φ₁ φ₂ ↦ by simp only [Submodule.coe_add, map_add]
              map_smul' := fun c φ ↦ by simp only [Submodule.coe_smul, map_smulₛₗ] })
      (G := { toFun := fun φ : U ↦ ⟪G.embed (φ : V), G.embed (g : V)⟫_ℂ
              map_add' := fun φ₁ φ₂ ↦ by simp only [Submodule.coe_add, map_add, inner_add_left]
              map_smul' := fun c φ ↦ by
                simp only [Submodule.coe_smul, map_smul, inner_smul_left, smul_eq_mul] })
      (fun φ ↦ (hg φ).symm) ψ)
  rw [(P.subspacePartOp q U).isSectorialOfAngle_iff P.sectorAngle]
  have hneg1 : (-1 : ℂ) ∉ Complex.closedSector P.sectorAngle := by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    refine ⟨neg_ne_zero.mpr one_ne_zero, ?_⟩
    rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos]
    linarith [P.sectorAngle_lt_pi_div_two, Real.pi_pos]
  refine ⟨P.sectorAngle_pos.le, P.sectorAngle_lt_pi_div_two.trans (by linarith [Real.pi_pos]),
    (P.subspacePartOp_isResolventAt q hneg1 U).isClosed,
    by rw [hdom_top, Submodule.top_coe]; exact dense_univ,
    fun z hz ↦ by_contra fun hz' ↦
      ((P.subspacePartOp q U).mem_spectrum_iff z).mp hz
        (P.subspacePartOp_isResolventAt q hz' U).mem_resolventSet,
    fun θ hωθ hθπ ↦ ?_⟩
  obtain ⟨_, K_H, _, _, hKH, _, hbounds⟩ := P.exists_uniform_subspaceResolvent_bounds hωθ hθπ
  refine ⟨C_U * K_H * (‖G.embed‖ + 1), by positivity, fun z hzθ ↦ ?_⟩
  have hω_not : z ∉ Complex.closedSector P.sectorAngle := fun h ↦
    hzθ (Complex.closedSector_mono hωθ.le h)
  have hres_eq : (P.subspacePartOp q U).resolvent z = P.subspaceHResolvent q hω_not U :=
    (LinearPMap.isResolventAt_resolvent
      (P.subspacePartOp_isResolventAt q hω_not U).mem_resolventSet).unique
      (P.subspacePartOp_isResolventAt q hω_not U)
  rw [hres_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  set u := P.subspaceHResolvent q hω_not U g
  have hH := (hbounds q U hzθ hω_not).2.1 (G.embed (g : V))
  rw [FunLike.coe_smul, Pi.smul_apply, norm_smul]
  have hz0 : z ≠ 0 := fun h0 ↦ hzθ (h0 ▸ Complex.zero_mem_closedSector _)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  calc ‖z‖ * ‖u‖ ≤ ‖z‖ * (C_U * ‖G.embed (u : V)‖) :=
        mul_le_mul_of_nonneg_left (hu_norm u) (norm_nonneg z)
    _ ≤ ‖z‖ * (C_U * (K_H * ‖z‖⁻¹ * ‖G.embed (g : V)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hCU.le) (norm_nonneg z)
    _ = C_U * K_H * (‖z‖ * ‖z‖⁻¹) * ‖G.embed (g : V)‖ := by ring
    _ = C_U * K_H * ‖G.embed (g : V)‖ := by rw [mul_inv_cancel₀ hzpos.ne', mul_one]
    _ ≤ C_U * K_H * (‖G.embed‖ * ‖(g : V)‖) :=
        mul_le_mul_of_nonneg_left (G.embed.le_opNorm _) (by positivity)
    _ ≤ C_U * K_H * (‖G.embed‖ + 1) * ‖g‖ := by
        change C_U * K_H * (‖G.embed‖ * ‖(g : V)‖) ≤ C_U * K_H * (‖G.embed‖ + 1) * ‖(g : V)‖
        nlinarith [norm_nonneg (g : V), mul_pos hCU hKH]

/-- Isometric linear equivalence `(⊤ : Submodule ℂ V) ≃ₗᵢ[ℂ] V`. -/
def topEquiv : (⊤ : Submodule ℂ V) ≃ₗᵢ[ℂ] V where
  toLinearEquiv := Submodule.topEquiv
  norm_map' _ := rfl

omit [CompleteSpace V] in
@[simp]
theorem topEquiv_apply (x : (⊤ : Submodule ℂ V)) : topEquiv x = (x : V) := by
  dsimp only [topEquiv]; rfl

/-- Completeness of `(⊤ : Submodule ℂ V)` inherited from `[CompleteSpace V]`. -/
theorem completeSpace_top : CompleteSpace (⊤ : Submodule ℂ V) :=
  (completeSpace_congr (e := (topEquiv (V := V)).toLinearEquiv.toEquiv)
    (LinearEquiv.isUniformEmbedding (topEquiv (V := V)).toLinearEquiv
      (topEquiv (V := V)).toContinuousLinearEquiv.continuous_toFun
      (topEquiv (V := V)).toContinuousLinearEquiv.continuous_invFun)).mpr inferInstance

/-- Lax–Milgram resolvent $R_{LM}(\mathbf{q}, z) : V^* \to V$ solving
$z \langle \iota \psi, \iota u \rangle_H - a_\kappa(\mathbf{q}; u, \psi) = f(\psi)$ for all
$\psi \in V$ and $z \notin \Sigma_\omega$. -/
def laxMilgramResolvent (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle) : Antidual V →L[ℝ] V :=
  have := completeSpace_top (V := V)
  ((topEquiv (V := V)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    (P.subspaceResolvent q hz ⊤)

theorem laxMilgramResolvent_apply (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle) (f : Antidual V) :
    P.laxMilgramResolvent q hz f =
      have := completeSpace_top (V := V)
      (P.subspaceResolvent q hz ⊤ f : V) := by
  dsimp only [laxMilgramResolvent]; rfl

theorem laxMilgramResolvent_spec (P : ParabolicFormFamily Q V H G ν) (q : Q)
    {z : ℂ} (hz : z ∉ Complex.closedSector P.sectorAngle) (f : Antidual V) (ψ : V) :
    z * ⟪G.embed ψ, G.embed (P.laxMilgramResolvent q hz f)⟫_ℂ -
      P.shiftedForm q (P.laxMilgramResolvent q hz f) ψ = f ψ := by
  have := completeSpace_top (V := V)
  rw [P.laxMilgramResolvent_apply]
  exact P.subspaceResolvent_spec q hz ⊤ f ⟨ψ, Submodule.mem_top⟩

/-- Zero-frequency Lax–Milgram inverse $f \mapsto w_0 \in V$ solving
$-a_\kappa(\mathbf{q}; w_0, \psi) = f(\psi)$ for all $\psi \in V$. -/
def zeroResolvent (P : ParabolicFormFamily Q V H G ν) (q : Q) : Antidual V →L[ℝ] V :=
  have := completeSpace_top (V := V)
  ((topEquiv (V := V)).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    (P.subspaceZeroResolvent q ⊤)

theorem zeroResolvent_apply (P : ParabolicFormFamily Q V H G ν) (q : Q) (f : Antidual V) :
    P.zeroResolvent q f =
      have := completeSpace_top (V := V)
      (P.subspaceZeroResolvent q ⊤ f : V) := by
  dsimp only [zeroResolvent]; rfl

theorem zeroResolvent_spec (P : ParabolicFormFamily Q V H G ν) (q : Q) (f : Antidual V) (ψ : V) :
    -P.shiftedForm q (P.zeroResolvent q f) ψ = f ψ := by
  have := completeSpace_top (V := V)
  rw [P.zeroResolvent_apply]
  exact P.subspaceZeroResolvent_spec q ⊤ f ⟨ψ, Submodule.mem_top⟩

theorem norm_zeroResolvent_le (P : ParabolicFormFamily Q V H G ν) (q : Q) (f : Antidual V) :
    ‖P.zeroResolvent q f‖ ≤ P.μ₀⁻¹ * ‖f‖ := by
  have := completeSpace_top (V := V)
  rw [P.zeroResolvent_apply]
  exact P.norm_subspaceZeroResolvent_le q ⊤ f

theorem continuous_zeroResolvent_apply (P : ParabolicFormFamily Q V H G ν) (f : Antidual V) :
    Continuous (fun q : Q ↦ P.zeroResolvent q f) := by
  have := completeSpace_top (V := V)
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  by_cases hf : ‖f‖ = 0
  · refine ⟨1, zero_lt_one, fun q _ ↦ ?_⟩
    rw [dist_eq_norm, P.zeroResolvent_apply, P.zeroResolvent_apply]
    exact (P.subspaceZeroResolvent_sub_param q q₀ ⊤ f).trans_lt (by simpa [hf] using hε)
  · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    have hμ := P.μ₀_pos
    refine ⟨ε / (P.μ₀⁻¹ ^ 2 * ‖f‖), by positivity, fun q hq ↦ ?_⟩
    rw [dist_eq_norm, P.zeroResolvent_apply, P.zeroResolvent_apply]
    refine (P.subspaceZeroResolvent_sub_param q q₀ ⊤ f).trans_lt ?_
    calc P.μ₀⁻¹ ^ 2 * dist q q₀ * ‖f‖ = (P.μ₀⁻¹ ^ 2 * ‖f‖) * dist q q₀ := by ring
      _ < (P.μ₀⁻¹ ^ 2 * ‖f‖) * (ε / (P.μ₀⁻¹ ^ 2 * ‖f‖)) :=
          mul_lt_mul_of_pos_left hq (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

end ParabolicFormFamily

end Papers.arxiv_2304_12327
