module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2312_16872.GoverningEquations

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Quadratic Perturbation Calculus and Smooth Governing Solution Germ

Small-permanent-charge perturbation foundation for Section 3 of Hamid Mofidi, *"Ion Flow Dynamics
with Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`): quadratic asymptotic Taylor-jet
expansions $f(Q_0) = a_0 + a_1 Q_0 + a_2 Q_0^2 + O(Q_0^3)$ as $Q_0 \to 0$, the analytic interface
potential-jump function eliminating the boundary-layer charge balance at $x = a$ and $x = b$,
quadratic expansion predicates for the governing algebraic system, automatic lifting from the nine
primary expansions to all eleven governing unknowns, and existence of a real-analytic perturbed
governing solution germ around $Q_0 = 0$ for arbitrary regular channel geometries and physical
non-equilibrium baths ($L \neq R$, arbitrary applied voltage $V$).

## Main declarations

* `HasQuadExpansion` and its ring, field, `ContDiffAt` Taylor, composition, elementary-function
  (`exp`, `log`, `rpow`), uniqueness, and small-positive-charge comparison API
* `interfacePotentialJump`, `interfacePotentialJump_zero`, `contDiffAt_interfacePotentialJump`,
  `mul_interfacePotentialJump`, `hasQuadExpansion_interfacePotentialJump`,
  `governing_interface_jump_eq`
* `HasPrimaryExpansion`, `HasGoverningExpansion`,
  `exists_hasGoverningExpansion_of_hasPrimaryExpansion`
* `exists_smooth_governingSolution_germ`, `exists_isGoverningSolution_zero_any_voltage`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 2.3 (`\label{sec-Gov}`, `\eqref{Matching}`, `\eqref{Matching2}`):
  `interfacePotentialJump`, `governing_interface_jump_eq`,
  `exists_isGoverningSolution_zero_any_voltage`.
* Section 3 (`\label{sec-expansion}`, `\eqref{k0j_expan}`): `HasQuadExpansion`,
  `HasPrimaryExpansion`, `HasGoverningExpansion`,
  `exists_hasGoverningExpansion_of_hasPrimaryExpansion`, `exists_smooth_governingSolution_germ`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2312_16872

/-! ### Quadratic Asymptotic Taylor-Jet Calculus (`HasQuadExpansion`) -/

/-- Quadratic asymptotic expansion `f(q) = a₀ + a₁ * q + a₂ * q^2 + O(q^3)` as `q → 0`. -/
def HasQuadExpansion (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ) : Prop :=
  (fun q ↦ f q - (a₀ + a₁ * q + a₂ * q ^ 2)) =O[𝓝 0] (fun q ↦ q ^ 3)

theorem hasQuadExpansion_def (f : ℝ → ℝ) (a₀ a₁ a₂ : ℝ) :
    HasQuadExpansion f a₀ a₁ a₂ ↔
      (fun q ↦ f q - (a₀ + a₁ * q + a₂ * q ^ 2)) =O[𝓝 0] (fun q ↦ q ^ 3) := by rfl

private lemma isBigO_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun q : ℝ ↦ q ^ n) =O[𝓝 0] (fun q : ℝ ↦ q ^ m) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Asymptotics.isBigO_refl _ _
  · exact (Asymptotics.isLittleO_pow_pow hlt).isBigO

private lemma isBigO_pow_id {n : ℕ} (h : 1 ≤ n) :
    (fun q : ℝ ↦ q ^ n) =O[𝓝 0] (fun q ↦ q) := by simpa using isBigO_pow_of_le h

private lemma isBigO_one_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    g =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  hg.norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)

namespace HasQuadExpansion

/-- Evaluating a function with quadratic expansion `(a₀, a₁, a₂)` at `0` yields `a₀`. -/
theorem eval_zero {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) : f 0 = a₀ := by
  obtain ⟨C, hC⟩ := hf.bound
  have h0 := hC.self_of_nhds
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    norm_zero, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at h0
  exact h0

/-- Any function admitting a quadratic expansion at `0` is continuous at `0`. -/
theorem continuousAt_zero {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) :
    ContinuousAt f 0 := by
  have hrem :=
    hf.trans_tendsto (by simpa using (continuous_pow 3).continuousAt.tendsto (x := (0 : ℝ)))
  have hpoly : ContinuousAt (fun q : ℝ ↦ a₀ + a₁ * q + a₂ * q ^ 2) 0 := by fun_prop
  rw [ContinuousAt, hf.eval_zero]; simpa using hrem.add hpoly.tendsto

/-- Any function with quadratic expansion `(a₀, a₁, a₂)` has derivative `a₁` at `0`. -/
theorem hasDerivAt_zero {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) :
    HasDerivAt f a₁ 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, hf.eval_zero]
  refine ((hf.trans_isLittleO (Asymptotics.isLittleO_pow_id (by omega))).add
    ((Asymptotics.isLittleO_pow_id (n := 2) (by omega)).const_mul_left a₂)).congr'
    (Filter.Eventually.of_forall fun _ ↦ by simp only [zero_add, smul_eq_mul]; ring)
    Filter.EventuallyEq.rfl

/-- The derivative at `0` of a function with quadratic expansion `(a₀, a₁, a₂)` equals `a₁`. -/
theorem deriv_zero {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) :
    deriv f 0 = a₁ := hf.hasDerivAt_zero.deriv

/-- Congruence of `HasQuadExpansion` under eventual equality near `0`. -/
theorem congr {f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hfg : f₁ =ᶠ[𝓝 0] f₂)
    (hf₁ : HasQuadExpansion f₁ a₀ a₁ a₂) : HasQuadExpansion f₂ a₀ a₁ a₂ :=
  hf₁.congr' (hfg.mono fun _ hq ↦ by dsimp only; rw [hq]) Filter.EventuallyEq.rfl

/-- Quadratic expansion of a constant function. -/
theorem const (c : ℝ) : HasQuadExpansion (fun _ ↦ c) c 0 0 := by
  rw [hasQuadExpansion_def]; simpa using (Asymptotics.isBigO_zero (fun q : ℝ ↦ q ^ 3) (𝓝 0))

/-- Quadratic expansion of the identity function `q ↦ q`. -/
theorem id : HasQuadExpansion (fun q ↦ q) 0 1 0 := by
  rw [hasQuadExpansion_def]; simpa using (Asymptotics.isBigO_zero (fun q : ℝ ↦ q ^ 3) (𝓝 0))

/-- Pointwise sum of quadratic expansions. -/
theorem add {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadExpansion f a₀ a₁ a₂) (hg : HasQuadExpansion g b₀ b₁ b₂) :
    HasQuadExpansion (fun q ↦ f q + g q) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) :=
  (Asymptotics.IsBigO.add hf hg).congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
    Filter.EventuallyEq.rfl

/-- Pointwise difference of quadratic expansions. -/
theorem sub {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadExpansion f a₀ a₁ a₂) (hg : HasQuadExpansion g b₀ b₁ b₂) :
    HasQuadExpansion (fun q ↦ f q - g q) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) :=
  (Asymptotics.IsBigO.sub hf hg).congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
    Filter.EventuallyEq.rfl

/-- Pointwise negation of a quadratic expansion. -/
theorem neg {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) :
    HasQuadExpansion (fun q ↦ -f q) (-a₀) (-a₁) (-a₂) :=
  hf.neg_left.congr' (Filter.Eventually.of_forall fun _ ↦ by ring) Filter.EventuallyEq.rfl

/-- Left scalar multiplication of a quadratic expansion by a constant. -/
theorem const_mul {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (c : ℝ) (hf : HasQuadExpansion f a₀ a₁ a₂) :
    HasQuadExpansion (fun q ↦ c * f q) (c * a₀) (c * a₁) (c * a₂) :=
  (hf.const_mul_left c).congr' (Filter.Eventually.of_forall fun _ ↦ by ring) Filter.EventuallyEq.rfl

/-- Uniqueness of the coefficients `(a₀, a₁, a₂)` in `HasQuadExpansion`. -/
theorem unique {f : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha : HasQuadExpansion f a₀ a₁ a₂) (hb : HasQuadExpansion f b₀ b₁ b₂) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have h0 := ha.eval_zero.symm.trans hb.eval_zero
  have h1 := ha.deriv_zero.symm.trans hb.deriv_zero
  refine ⟨h0, h1, ?_⟩; subst h0 h1
  have hsub : (fun q ↦ (b₂ - a₂) * q ^ 2) =O[𝓝 0] (fun q ↦ q ^ 3) :=
    (Asymptotics.IsBigO.sub ha hb).congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
      Filter.EventuallyEq.rfl
  have ho := hsub.trans_isLittleO (Asymptotics.isLittleO_pow_pow (m := 2) (n := 3) (by omega))
  by_contra hne
  have hpos : 0 < |b₂ - a₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (ho.def hpos)
  have hq_pos : 0 < ε / 2 := half_pos hε
  have hle := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hq_pos]; exact half_lt_self hε)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow] at hle
  linarith [le_of_mul_le_mul_right hle (pow_pos (abs_pos.mpr hq_pos.ne') 2),
    abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))]

/-- Cauchy product of two quadratic expansions up to `O(q^3)`. -/
theorem mul {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadExpansion f a₀ a₁ a₂) (hg : HasQuadExpansion g b₀ b₁ b₂) :
    HasQuadExpansion (fun q ↦ f q * g q)
      (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
  have h1 : (fun q ↦ (f q - (a₀ + a₁ * q + a₂ * q ^ 2)) * g q) =O[𝓝 0] (fun q ↦ q ^ 3) := by
    simpa using Asymptotics.IsBigO.mul hf (isBigO_one_of_continuousAt hg.continuousAt_zero)
  have h2 : (fun q ↦ (a₀ + a₁ * q + a₂ * q ^ 2) *
      (g q - (b₀ + b₁ * q + b₂ * q ^ 2))) =O[𝓝 0] (fun q ↦ q ^ 3) := by
    simpa using Asymptotics.IsBigO.mul (isBigO_one_of_continuousAt (by fun_prop)) hg
  have h3 : (fun q ↦ ((a₁ * b₂ + a₂ * b₁) + a₂ * b₂ * q) * q ^ 3) =O[𝓝 0] (fun q ↦ q ^ 3) := by
    simpa using Asymptotics.IsBigO.mul (isBigO_one_of_continuousAt (by fun_prop))
      (Asymptotics.isBigO_refl (fun q : ℝ ↦ q ^ 3) (𝓝 0))
  exact (Asymptotics.IsBigO.add (Asymptotics.IsBigO.add h1 h2) h3).congr'
    (Filter.Eventually.of_forall fun _ ↦ by ring) Filter.EventuallyEq.rfl

/-- Pointwise square of a quadratic expansion. -/
theorem sq {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) :
    HasQuadExpansion (fun q ↦ f q ^ 2) (a₀ ^ 2) (2 * a₀ * a₁) (2 * a₀ * a₂ + a₁ ^ 2) :=
  (hf.mul hf).congr' (Filter.Eventually.of_forall fun _ ↦ by ring) Filter.EventuallyEq.rfl

/-- Pointwise reciprocal of a quadratic expansion with `a₀ ≠ 0`. -/
theorem inv {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) (ha₀ : a₀ ≠ 0) :
    HasQuadExpansion (fun q ↦ (f q)⁻¹)
      (1 / a₀) (-a₁ / a₀ ^ 2) ((a₁ ^ 2 - a₀ * a₂) / a₀ ^ 3) := by
  set b₀ := 1 / a₀; set b₁ := -a₁ / a₀ ^ 2; set b₂ := (a₁ ^ 2 - a₀ * a₂) / a₀ ^ 3
  have hP : HasQuadExpansion (fun q ↦ b₀ + b₁ * q + b₂ * q ^ 2) b₀ b₁ b₂ := by
    rw [hasQuadExpansion_def]; simpa using (Asymptotics.isBigO_zero (fun q : ℝ ↦ q ^ 3) (𝓝 0))
  have hprod : HasQuadExpansion (fun q ↦ f q * (b₀ + b₁ * q + b₂ * q ^ 2)) 1 0 0 := by
    have hm := hf.mul hP
    rw [show a₀ * b₀ = 1 by dsimp [b₀]; field_simp [ha₀],
      show a₀ * b₁ + a₁ * b₀ = 0 by dsimp [b₀, b₁]; field_simp [ha₀]; ring,
      show a₀ * b₂ + a₁ * b₁ + a₂ * b₀ = 0 by dsimp [b₀, b₁, b₂]; field_simp [ha₀]; ring] at hm
    exact hm
  rw [hasQuadExpansion_def] at hprod
  have hfinv_bdd := isBigO_one_of_continuousAt
    ((hf.continuousAt_zero.inv₀ (by rwa [hf.eval_zero])).neg)
  have hmul_O : (fun q ↦ -(f q)⁻¹ * (f q * (b₀ + b₁ * q + b₂ * q ^ 2) - 1)) =O[𝓝 0]
      (fun q ↦ q ^ 3) := by
    simpa using Asymptotics.IsBigO.mul hfinv_bdd (by simpa using hprod)
  refine hmul_O.congr' ((hf.continuousAt_zero.eventually_ne (by rwa [hf.eval_zero])).mono
    fun q hfq ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; field_simp [hfq]; ring

/-- Pointwise quotient of two quadratic expansions when `b₀ ≠ 0`. -/
theorem div {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasQuadExpansion f a₀ a₁ a₂) (hg : HasQuadExpansion g b₀ b₁ b₂) (hb₀ : b₀ ≠ 0) :
    HasQuadExpansion (fun q ↦ f q / g q) (a₀ / b₀) ((a₁ * b₀ - a₀ * b₁) / b₀ ^ 2)
      ((a₂ * b₀ ^ 2 - a₁ * b₀ * b₁ + a₀ * b₁ ^ 2 - a₀ * b₀ * b₂) / b₀ ^ 3) := by
  have hm := hf.mul (hg.inv hb₀)
  rw [show a₀ * (1 / b₀) = a₀ / b₀ by ring,
    show a₀ * (-b₁ / b₀ ^ 2) + a₁ * (1 / b₀) = (a₁ * b₀ - a₀ * b₁) / b₀ ^ 2 by
      field_simp [hb₀]; ring,
    show a₀ * ((b₁ ^ 2 - b₀ * b₂) / b₀ ^ 3) + a₁ * (-b₁ / b₀ ^ 2) + a₂ * (1 / b₀) =
      (a₂ * b₀ ^ 2 - a₁ * b₀ * b₁ + a₀ * b₁ ^ 2 - a₀ * b₀ * b₂) / b₀ ^ 3 by
      field_simp [hb₀]; ring] at hm
  exact hm.congr (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

/-- Any function `g` that is `C^3` at `x₀` admits a quadratic Taylor expansion in `q` around `x₀`
with coefficients `(g x₀, deriv g x₀, iteratedDeriv 2 g x₀ / 2)`. -/
theorem of_contDiffAt {g : ℝ → ℝ} {x₀ : ℝ} (hg : ContDiffAt ℝ 3 g x₀) :
    HasQuadExpansion (fun q ↦ g (x₀ + q)) (g x₀) (deriv g x₀) (iteratedDeriv 2 g x₀ / 2) := by
  obtain ⟨u, hu_nhds, hgu⟩ := hg.contDiffOn (m := (3 : ℕ)) le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let r := δ / 2; have hr : 0 < r := half_pos hδ
  let s := Set.Icc (x₀ - r) (x₀ + r)
  have hs_sub : s ⊆ u := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, show r = δ / 2 from rfl],
      by linarith [hy.2, show r = δ / 2 from rfl]⟩
  have hx₀s : x₀ ∈ s := ⟨by linarith, by linarith⟩
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have htay := taylor_isLittleO (convex_Icc _ _) hx₀s (hgu.mono hs_sub)
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith) (by linarith))] at htay
  have htend : Filter.Tendsto (fun q : ℝ ↦ x₀ + q) (𝓝 0) (𝓝 x₀) :=
    (continuous_const.add continuous_id).tendsto' (0 : ℝ) x₀ (add_zero x₀)
  have hrem_O :
      (fun q ↦ g (x₀ + q) - taylorWithinEval g 3 s x₀ (x₀ + q)) =O[𝓝 0] (fun q ↦ q ^ 3) :=
    (htay.comp_tendsto htend).isBigO.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Function.comp_apply]; ring)
  have hcub_O := (Asymptotics.isBigO_refl (fun q : ℝ ↦ q ^ 3) (𝓝 0)).const_mul_left
    (iteratedDerivWithin 3 g s x₀ / 6)
  have hd1 : iteratedDerivWithin 1 g s x₀ = deriv g x₀ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hg.of_le (by norm_num)) hx₀s,
      iteratedDeriv_one]
  have hd2 : iteratedDerivWithin 2 g s x₀ = iteratedDeriv 2 g x₀ :=
    iteratedDerivWithin_eq_iteratedDeriv hs_uniq (hg.of_le (by norm_num)) hx₀s
  refine (Asymptotics.IsBigO.add hrem_O hcub_O).congr' (Filter.Eventually.of_forall fun _ ↦ ?_)
    Filter.EventuallyEq.rfl
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, smul_eq_mul, hd1, hd2]; ring

/-- Specialization of `HasQuadExpansion.of_contDiffAt` at `x₀ = 0`. -/
theorem of_contDiffAt_zero {g : ℝ → ℝ} (hg : ContDiffAt ℝ 3 g 0) :
    HasQuadExpansion g (g 0) (deriv g 0) (iteratedDeriv 2 g 0 / 2) := by
  simpa using of_contDiffAt hg

/-- Composition of a `C^3` outer function `g` at `a₀` with `f` satisfying `HasQuadExpansion`. -/
theorem comp_contDiffAt {f g : ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (hg : ContDiffAt ℝ 3 g a₀) (hf : HasQuadExpansion f a₀ a₁ a₂) :
    HasQuadExpansion (fun q ↦ g (f q))
      (g a₀) (deriv g a₀ * a₁) (deriv g a₀ * a₂ + (iteratedDeriv 2 g a₀ / 2) * a₁ ^ 2) := by
  set u : ℝ → ℝ := fun q ↦ f q - a₀
  have hu : HasQuadExpansion u 0 a₁ a₂ := by simpa using hf.sub (const a₀)
  have hu_tend : Filter.Tendsto u (𝓝 0) (𝓝 0) := by
    have hc := hu.continuousAt_zero; simpa [ContinuousAt, hu.eval_zero] using hc
  have hu_O : u =O[𝓝 0] (fun q ↦ q) :=
    (Asymptotics.IsBigO.add (hu.trans (isBigO_pow_id (by omega)))
      (Asymptotics.IsBigO.add ((Asymptotics.isBigO_refl (fun q : ℝ ↦ q) (𝓝 0)).const_mul_left a₁)
        ((isBigO_pow_id (n := 2) (by omega)).const_mul_left a₂))).congr'
      (Filter.Eventually.of_forall fun _ ↦ by ring) Filter.EventuallyEq.rfl
  have hcomp_O :
      (fun q ↦ g (a₀ + u q) -
        (g a₀ + deriv g a₀ * u q + (iteratedDeriv 2 g a₀ / 2) * u q ^ 2)) =O[𝓝 0]
      (fun q ↦ q ^ 3) :=
    ((of_contDiffAt hg).comp_tendsto hu_tend).trans (hu_O.pow 3)
  have hpoly : HasQuadExpansion
      (fun q ↦ g a₀ + deriv g a₀ * u q + (iteratedDeriv 2 g a₀ / 2) * u q ^ 2)
      (g a₀) (deriv g a₀ * a₁) (deriv g a₀ * a₂ + (iteratedDeriv 2 g a₀ / 2) * a₁ ^ 2) := by
    have h := ((const (g a₀)).add (hu.const_mul (deriv g a₀))).add
      (hu.sq.const_mul (iteratedDeriv 2 g a₀ / 2))
    rw [show g a₀ + deriv g a₀ * 0 + iteratedDeriv 2 g a₀ / 2 * 0 ^ 2 = g a₀ by ring,
      show 0 + deriv g a₀ * a₁ + iteratedDeriv 2 g a₀ / 2 * (2 * 0 * a₁) = deriv g a₀ * a₁ by ring,
      show 0 + deriv g a₀ * a₂ + iteratedDeriv 2 g a₀ / 2 * (2 * 0 * a₂ + a₁ ^ 2) =
        deriv g a₀ * a₂ + (iteratedDeriv 2 g a₀ / 2) * a₁ ^ 2 by ring] at h
    exact h
  refine (Asymptotics.IsBigO.add hcomp_O hpoly).congr' (Filter.Eventually.of_forall fun q ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only; rw [add_sub_cancel a₀ (f q)]; ring

/-- Quadratic expansion of `q ↦ Real.exp (f q)`. -/
theorem exp {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) :
    HasQuadExpansion (fun q ↦ Real.exp (f q))
      (Real.exp a₀) (Real.exp a₀ * a₁) (Real.exp a₀ * (a₂ + a₁ ^ 2 / 2)) := by
  have hc := hf.comp_contDiffAt (Real.contDiff_exp.contDiffAt (x := a₀) (n := 3))
  rw [Real.deriv_exp, show iteratedDeriv 2 Real.exp a₀ = Real.exp a₀ by
    simp [iteratedDeriv_succ, Real.deriv_exp],
    show Real.exp a₀ * a₂ + Real.exp a₀ / 2 * a₁ ^ 2 = Real.exp a₀ * (a₂ + a₁ ^ 2 / 2) by ring]
    at hc
  exact hc

/-- Quadratic expansion of `q ↦ Real.log (f q)` when `0 < a₀`. -/
theorem log {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂) (ha₀ : 0 < a₀) :
    HasQuadExpansion (fun q ↦ Real.log (f q))
      (Real.log a₀) (a₁ / a₀) (a₂ / a₀ - a₁ ^ 2 / (2 * a₀ ^ 2)) := by
  have hc := hf.comp_contDiffAt ((analyticAt_log ha₀).contDiffAt (n := 3))
  have hd2 : iteratedDeriv 2 Real.log a₀ = -(a₀ ^ 2)⁻¹ := by
    have heq : deriv Real.log =ᶠ[𝓝 a₀] fun x : ℝ ↦ x⁻¹ := Filter.Eventually.of_forall Real.deriv_log
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, deriv_inv]
  rw [Real.deriv_log a₀, hd2, inv_mul_eq_div a₀ a₁,
    show a₀⁻¹ * a₂ + -(a₀ ^ 2)⁻¹ / 2 * a₁ ^ 2 = a₂ / a₀ - a₁ ^ 2 / (2 * a₀ ^ 2) by
      field_simp [ha₀.ne']; ring] at hc
  exact hc

/-- Quadratic expansion of `q ↦ f q ^ p` for `p : ℝ` when `0 < a₀`. -/
theorem rpow {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : HasQuadExpansion f a₀ a₁ a₂)
    (ha₀ : 0 < a₀) (p : ℝ) :
    HasQuadExpansion (fun q ↦ f q ^ p) (a₀ ^ p) (p * a₀ ^ (p - 1) * a₁)
      (p * a₀ ^ (p - 1) * a₂ + p * (p - 1) / 2 * a₀ ^ (p - 2) * a₁ ^ 2) := by
  have hexp := ((hf.log ha₀).const_mul p).exp
  have hfun : (fun q ↦ Real.exp (p * Real.log (f q))) =ᶠ[𝓝 0] (fun q ↦ f q ^ p) :=
    (hf.continuousAt_zero.eventually (lt_mem_nhds (hf.eval_zero ▸ ha₀))).mono fun q hfq ↦ by
      dsimp only; rw [Real.rpow_def_of_pos hfq, mul_comm]
  have hp1 : a₀ ^ p / a₀ = a₀ ^ (p - 1) := (Real.rpow_sub_one ha₀.ne' p).symm
  have hp2 : a₀ ^ p / a₀ ^ 2 = a₀ ^ (p - 2) := by
    simpa [Real.rpow_two] using (Real.rpow_sub ha₀ p 2).symm
  rw [show Real.exp (p * Real.log a₀) = a₀ ^ p by rw [Real.rpow_def_of_pos ha₀, mul_comm]] at hexp
  rw [show a₀ ^ p * (p * (a₁ / a₀)) = p * a₀ ^ (p - 1) * a₁ by rw [← hp1]; field_simp [ha₀.ne'],
    show a₀ ^ p * (p * (a₂ / a₀ - a₁ ^ 2 / (2 * a₀ ^ 2)) + (p * (a₁ / a₀)) ^ 2 / 2) =
      p * a₀ ^ (p - 1) * a₂ + p * (p - 1) / 2 * a₀ ^ (p - 2) * a₁ ^ 2 by
      rw [← hp1, ← hp2]; field_simp [ha₀.ne']; ring] at hexp
  exact hexp.congr hfun

/-- For small positive `q`, `|f q| < |a₀|` whenever `a₀ * a₁ < 0`. -/
theorem eventually_abs_lt_of_mul_neg {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (hf : HasQuadExpansion f a₀ a₁ a₂) (hneg : a₀ * a₁ < 0) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), |f q| < |a₀| := by
  filter_upwards [hf.sq.hasDerivAt_zero.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (by linarith : 2 * a₀ * a₁ < 0)), self_mem_nhdsWithin] with q hq hq_pos
  simp only [Set.mem_Ioi] at hq_pos
  simp only [zero_add, smul_eq_mul, inv_mul_lt_iff₀ hq_pos, mul_zero, hf.eval_zero] at hq
  exact sq_lt_sq.mp (by linarith)

/-- For small positive `q`, `|a₀| < |f q|` whenever `0 < a₀ * a₁`. -/
theorem eventually_abs_gt_of_mul_pos {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (hf : HasQuadExpansion f a₀ a₁ a₂) (hpos : 0 < a₀ * a₁) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), |a₀| < |f q| := by
  filter_upwards [hf.sq.hasDerivAt_zero.tendsto_slope_zero_right.eventually
    (lt_mem_nhds (by linarith : 0 < 2 * a₀ * a₁)), self_mem_nhdsWithin] with q hq hq_pos
  simp only [Set.mem_Ioi] at hq_pos
  simp only [zero_add, smul_eq_mul, lt_inv_mul_iff₀ hq_pos, mul_zero, hf.eval_zero] at hq
  exact sq_lt_sq.mp (by linarith)

end HasQuadExpansion

/-! ### Analytic Interface Potential-Jump Function (`interfacePotentialJump`) -/

/-- Analytic interface potential-jump function eliminating the boundary-layer charge balance at
`x = a` or `x = b` as a divided difference at `0` in the dimensionless ratio `t = Q₀ / X`. -/
def interfacePotentialJump (z₁ z₂ t : ℝ) : ℝ :=
  dslope (fun s ↦ ((z₁ - z₂) / (-z₁ * z₂)) *
    (Real.exp ((z₁ / (z₁ - z₂)) * Real.log (1 + s)) - 1) - s / (-z₂)) 0 t

theorem interfacePotentialJump_def (z₁ z₂ t : ℝ) :
    interfacePotentialJump z₁ z₂ t = dslope (fun s ↦ ((z₁ - z₂) / (-z₁ * z₂)) *
      (Real.exp ((z₁ / (z₁ - z₂)) * Real.log (1 + s)) - 1) - s / (-z₂)) 0 t := by rfl

private lemma hasDerivAt_interfaceJumpNumer {z₁ z₂ s : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hs : -1 < s) :
    HasDerivAt (fun u ↦ ((z₁ - z₂) / (-z₁ * z₂)) *
        (Real.exp ((z₁ / (z₁ - z₂)) * Real.log (1 + u)) - 1) - u / (-z₂))
      ((1 / (-z₂)) * (Real.exp ((z₂ / (z₁ - z₂)) * Real.log (1 + s)) - 1)) s := by
  have hs1 : 0 < 1 + s := by linarith
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  have hlog : HasDerivAt (fun u ↦ Real.log (1 + u)) ((1 + s)⁻¹) s := by
    simpa using ((hasDerivAt_id s).const_add 1).log hs1.ne'
  have hexp := ((Real.hasDerivAt_exp _).comp s (hlog.const_mul (z₁ / (z₁ - z₂)))).sub_const 1
  refine ((hexp.const_mul ((z₁ - z₂) / (-z₁ * z₂))).sub
    ((hasDerivAt_id s).div_const (-z₂))).congr_deriv ?_
  have hexp_sub : Real.exp ((z₂ / (z₁ - z₂)) * Real.log (1 + s)) =
      Real.exp ((z₁ / (z₁ - z₂)) * Real.log (1 + s)) * (1 + s)⁻¹ := by
    rw [show (z₂ / (z₁ - z₂)) * Real.log (1 + s) =
      (z₁ / (z₁ - z₂)) * Real.log (1 + s) - Real.log (1 + s) by field_simp [hdiff]; ring,
      Real.exp_sub, Real.exp_log hs1, div_eq_mul_inv]
  rw [hexp_sub]; field_simp [hdiff, hz₁.ne', hz₂.ne, hs1.ne']; ring

/-- At `t = 0` (`Q₀ = 0`), `interfacePotentialJump z₁ z₂ 0` vanishes for `z₂ < 0 < z₁`. -/
@[simp, grind =]
theorem interfacePotentialJump_zero {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) :
    interfacePotentialJump z₁ z₂ 0 = 0 := by
  rw [interfacePotentialJump_def, dslope_same,
    (hasDerivAt_interfaceJumpNumer hz₂ hz₁ (s := 0) (by norm_num)).deriv]; simp

/-- Real-analytic (`ContDiffAt ℝ ⊤`) regularity of `interfacePotentialJump z₁ z₂` at `0`. -/
theorem contDiffAt_interfacePotentialJump (z₁ z₂ : ℝ) :
    ContDiffAt ℝ ⊤ (interfacePotentialJump z₁ z₂) 0 := by
  unfold interfacePotentialJump
  have han : AnalyticAt ℝ (fun s : ℝ ↦ ((z₁ - z₂) / (-z₁ * z₂)) *
      (Real.exp ((z₁ / (z₁ - z₂)) * Real.log (1 + s)) - 1) - s / (-z₂)) 0 := by
    fun_prop (disch := norm_num)
  exact (han.dslope 0).contDiffAt

/-- Algebraic defining relation of `interfacePotentialJump z₁ z₂ t` for `-1 < t`. -/
theorem mul_interfacePotentialJump (z₁ z₂ : ℝ) {t : ℝ} (ht : -1 < t) :
    t * interfacePotentialJump z₁ z₂ t =
      ((z₁ - z₂) / (-z₁ * z₂)) * ((1 + t) ^ (z₁ / (z₁ - z₂)) - 1) - t / (-z₂) := by
  have ht1 : 0 < 1 + t := by linarith
  have hmul := sub_smul_dslope (fun s : ℝ ↦ ((z₁ - z₂) / (-z₁ * z₂)) *
    (Real.exp ((z₁ / (z₁ - z₂)) * Real.log (1 + s)) - 1) - s / (-z₂)) 0 t
  simp only [sub_zero, smul_eq_mul, add_zero, Real.log_one, mul_zero, Real.exp_zero,
    sub_self, zero_div] at hmul
  rw [interfacePotentialJump_def, hmul, Real.rpow_def_of_pos ht1, mul_comm (Real.log (1 + t))]

private lemma abs_le_of_mem_uIcc_zero {t q : ℝ} (ht : t ∈ Set.uIcc 0 q) : |t| ≤ |q| := by
  rcases le_total 0 q with h0q | hq0
  · rw [Set.uIcc_of_le h0q] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0q]; exact ht.2
  · rw [Set.uIcc_of_ge hq0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hq0]; linarith [ht.1]

/-- Quadratic expansion of `interfacePotentialJump z₁ z₂` at `0` for `z₂ < 0 < z₁`. -/
theorem hasQuadExpansion_interfacePotentialJump {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) :
    HasQuadExpansion (interfacePotentialJump z₁ z₂)
      0 (-1 / (2 * (z₁ - z₂))) ((z₁ - 2 * z₂) / (6 * (z₁ - z₂) ^ 2)) := by
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  set a₁ := -1 / (2 * (z₁ - z₂)); set a₂ := (z₁ - 2 * z₂) / (6 * (z₁ - z₂) ^ 2)
  set F : ℝ → ℝ := fun s ↦
    ((z₁ - z₂) / (-z₁ * z₂)) * (Real.exp ((z₁ / (z₁ - z₂)) * Real.log (1 + s)) - 1) - s / (-z₂)
  set g : ℝ → ℝ := fun s ↦ F s - (a₁ * s ^ 2 + a₂ * s ^ 3)
  set g' : ℝ → ℝ := fun s ↦
    (1 / (-z₂)) * (Real.exp ((z₂ / (z₁ - z₂)) * Real.log (1 + s)) - 1) -
      (2 * a₁ * s + 3 * a₂ * s ^ 2)
  have hg'_quad : HasQuadExpansion g' 0 0 0 := by
    have hlog1 := ((HasQuadExpansion.const 1).add HasQuadExpansion.id).log
      (by norm_num : (0 : ℝ) < 1 + 0)
    have hexp1 := ((hlog1.const_mul (z₂ / (z₁ - z₂))).exp.sub (HasQuadExpansion.const 1)).const_mul
      (1 / (-z₂))
    rw [show 1 / (-z₂) * (Real.exp (z₂ / (z₁ - z₂) * Real.log (1 + 0)) - 1) = 0 by simp,
      show 1 / (-z₂) * (Real.exp (z₂ / (z₁ - z₂) * Real.log (1 + 0)) *
        (z₂ / (z₁ - z₂) * ((0 + 1) / (1 + 0))) - 0) = 2 * a₁ by
        simp only [add_zero, zero_add, Real.log_one, mul_zero, Real.exp_zero, one_mul, div_one,
          sub_zero]; dsimp [a₁]; field_simp [hdiff, hz₂.ne],
      show 1 / (-z₂) * (Real.exp (z₂ / (z₁ - z₂) * Real.log (1 + 0)) *
        (z₂ / (z₁ - z₂) * ((0 + 0) / (1 + 0) - (0 + 1) ^ 2 / (2 * (1 + 0) ^ 2)) +
          (z₂ / (z₁ - z₂) * ((0 + 1) / (1 + 0))) ^ 2 / 2) - 0) = 3 * a₂ by
        simp only [add_zero, zero_add, Real.log_one, mul_zero, Real.exp_zero, one_mul, one_pow,
          mul_one, zero_sub, div_one, sub_zero]; dsimp [a₂]; field_simp [hdiff, hz₂.ne]; ring]
      at hexp1
    have hpoly : HasQuadExpansion (fun s ↦ 2 * a₁ * s + 3 * a₂ * s ^ 2) 0 (2 * a₁) (3 * a₂) := by
      rw [hasQuadExpansion_def]; simpa using (Asymptotics.isBigO_zero (fun q : ℝ ↦ q ^ 3) (𝓝 0))
    simpa [g'] using hexp1.sub hpoly
  obtain ⟨C, hC_pos, hC⟩ := hg'_quad.exists_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC.bound
  rw [hasQuadExpansion_def, Asymptotics.isBigO_iff]
  refine ⟨C, Metric.eventually_nhds_iff.mpr
    ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num), fun q hq ↦ ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at hq
  rcases eq_or_ne q 0 with rfl | hq_ne
  · simp [interfacePotentialJump_zero hz₂ hz₁]
  · have hseg_deriv : ∀ t ∈ Set.uIcc 0 q, HasDerivWithinAt g (g' t) (Set.uIcc 0 q) t := by
      intro t ht
      have hlt_half := (abs_le_of_mem_uIcc_zero ht).trans_lt (hq.trans_le (min_le_right _ _))
      have hF := hasDerivAt_interfaceJumpNumer hz₂ hz₁
        (by linarith [(abs_lt.mp hlt_half).1] : -1 < t)
      have hP := (((hasDerivAt_id t).pow 2).const_mul a₁).add
        (((hasDerivAt_id t).pow 3).const_mul a₂)
      exact (hF.sub (hP.congr_deriv (by dsimp; ring))).hasDerivWithinAt
    have hseg_bound : ∀ t ∈ Set.uIcc 0 q, ‖g' t‖ ≤ C * |q| ^ 3 := by
      intro t ht
      have ht_abs := abs_le_of_mem_uIcc_zero ht
      have ht_dist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact ht_abs.trans_lt (hq.trans_le ((min_le_left _ _).trans (half_le_self hδ.le)))
      have hbt := hball ht_dist
      simp only [zero_mul, add_zero, sub_zero, Real.norm_eq_abs, abs_pow] at hbt ⊢
      exact hbt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_abs 3)
        hC_pos.le)
    have hmvt := (convex_uIcc 0 q).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hseg_deriv t ht) hseg_bound Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show g 0 = 0 by simp [g, F], sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdsl : interfacePotentialJump z₁ z₂ q - (0 + a₁ * q + a₂ * q ^ 2) = g q / q := by
      rw [interfacePotentialJump_def, dslope_of_ne _ hq_ne, slope_def_field]
      simp only [add_zero, Real.log_one, mul_zero, Real.exp_zero, sub_self, zero_div, sub_zero]
      dsimp [g, F]; field_simp [hq_ne]; ring
    rw [hdsl, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
      div_le_iff₀ (abs_pos.mpr hq_ne)]
    simpa [pow_succ] using hmvt

private lemma rpow_exp_cancel {z₁ z₂ X Y Δ : ℝ} (hdiff : z₁ - z₂ ≠ 0) (hX : 0 < X) (hY : 0 < Y) :
    (X * Real.exp (-z₁ * Δ)) ^ (-z₂ / (z₁ - z₂)) *
      (Y * Real.exp (-z₂ * Δ)) ^ (z₁ / (z₁ - z₂)) =
      X ^ (-z₂ / (z₁ - z₂)) * Y ^ (z₁ / (z₁ - z₂)) := by
  rw [Real.rpow_def_of_pos (mul_pos hX (Real.exp_pos _)),
    Real.rpow_def_of_pos (mul_pos hY (Real.exp_pos _)), ← Real.exp_add,
    Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_mul hY.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp,
    show (Real.log X + -z₁ * Δ) * (-z₂ / (z₁ - z₂)) + (Real.log Y + -z₂ * Δ) * (z₁ / (z₁ - z₂)) =
      Real.log X * (-z₂ / (z₁ - z₂)) + Real.log Y * (z₁ / (z₁ - z₂)) by field_simp [hdiff]; ring,
    Real.exp_add, ← Real.rpow_def_of_pos hX, ← Real.rpow_def_of_pos hY]

/-- Elimination of the middle-layer concentration from the first and third governing equations at
`x = a` (or the second and fourth at `x = b`) expresses the potential jump `Δ` directly via
`interfacePotentialJump` whenever `Q₀ ≠ 0`. -/
theorem governing_interface_jump_eq {z₁ z₂ c₁ c₂ Q₀ Δ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hQ : Q₀ ≠ 0)
    (heq1 : z₁ * c₁ * Real.exp (z₁ * Δ) + z₂ * c₂ * Real.exp (z₂ * Δ) + Q₀ = 0)
    (heq3 : ((z₂ - z₁) / z₂) *
        ((1 / z₁) * (z₁ * c₁) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂) ^ (z₁ / (z₁ - z₂))) =
      c₁ * Real.exp (z₁ * Δ) + c₂ * Real.exp (z₂ * Δ) + Q₀ * Δ) :
    Δ = interfacePotentialJump z₁ z₂ (Q₀ / (z₁ * c₁ * Real.exp (z₁ * Δ))) := by
  set X := z₁ * c₁ * Real.exp (z₁ * Δ); set Y := -z₂ * c₂ * Real.exp (z₂ * Δ)
  have hX_pos : 0 < X := mul_pos (mul_pos hz₁ hc₁) (Real.exp_pos _)
  have hY_pos : 0 < Y := mul_pos (mul_pos (neg_pos.mpr hz₂) hc₂) (Real.exp_pos _)
  have hY_eq : Y = X + Q₀ := by dsimp [X, Y]; linarith
  set t := Q₀ / X
  have ht1_eq : 1 + t = Y / X := by dsimp [t]; rw [hY_eq]; field_simp [hX_pos.ne']
  have ht_gt : -1 < t := by linarith [ht1_eq ▸ div_pos hY_pos hX_pos]
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  have hrpow_prod : (z₁ * c₁) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂) ^ (z₁ / (z₁ - z₂)) =
      X * (1 + t) ^ (z₁ / (z₁ - z₂)) := by
    rw [show z₁ * c₁ = X * Real.exp (-z₁ * Δ) by dsimp [X]; rw [mul_assoc, ← Real.exp_add]; simp,
      show -z₂ * c₂ = Y * Real.exp (-z₂ * Δ) by dsimp [Y]; rw [mul_assoc, ← Real.exp_add]; simp,
      rpow_exp_cancel hdiff hX_pos hY_pos,
      show Y = X * (1 + t) by rw [ht1_eq]; field_simp [hX_pos.ne'],
      Real.mul_rpow hX_pos.le (by linarith), ← mul_assoc, ← Real.rpow_add hX_pos,
      show -z₂ / (z₁ - z₂) + z₁ / (z₁ - z₂) = 1 by field_simp [hdiff]; ring, Real.rpow_one]
  rw [mul_assoc (1 / z₁), hrpow_prod,
    show c₁ * Real.exp (z₁ * Δ) = X / z₁ by dsimp [X]; field_simp [hz₁.ne'],
    show c₂ * Real.exp (z₂ * Δ) = (X + Q₀) / (-z₂) by rw [← hY_eq]; dsimp [Y]; field_simp [hz₂.ne]]
    at heq3
  set P := (1 + t) ^ (z₁ / (z₁ - z₂))
  have ht_delta : t * Δ = ((z₁ - z₂) / (-z₁ * z₂)) * (P - 1) - t / (-z₂) := by
    dsimp [t]; field_simp [hX_pos.ne', hz₁.ne', hz₂.ne] at heq3 ⊢; linarith
  rw [← mul_interfacePotentialJump z₁ z₂ ht_gt] at ht_delta
  exact mul_left_cancel₀ (div_ne_zero hQ hX_pos.ne') ht_delta

/-! ### Governing Perturbation Expansion Predicates -/

/-- Quadratic expansion predicate for the nine primary governing unknowns
`(φ^a, φ^b, c₁^a, c₂^a, c₁^b, c₂^b, y, J₁, J₂)` in small permanent charge `Q₀`. -/
def HasPrimaryExpansion (u : ℝ → GoverningState) (u₀ u₁ u₂ : GoverningState) : Prop :=
  HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa ∧
    HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb ∧
    HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a ∧
    HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a ∧
    HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b ∧
    HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b ∧
    HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y ∧
    HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ ∧
    HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂

theorem hasPrimaryExpansion_def (u : ℝ → GoverningState) (u₀ u₁ u₂ : GoverningState) :
    HasPrimaryExpansion u u₀ u₁ u₂ ↔
      HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa ∧
        HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb ∧
        HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a ∧
        HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a ∧
        HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b ∧
        HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b ∧
        HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y ∧
        HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ ∧
        HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂ := by rfl

namespace HasPrimaryExpansion

variable {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState}

theorem φa (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa := h.1
theorem φb (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb := h.2.1
theorem c₁a (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a := h.2.2.1
theorem c₂a (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a := h.2.2.2.1
theorem c₁b (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b := h.2.2.2.2.1
theorem c₂b (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b := h.2.2.2.2.2.1
theorem y (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y := h.2.2.2.2.2.2.1
theorem J₁ (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ := h.2.2.2.2.2.2.2.1
theorem J₂ (h : HasPrimaryExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂ := h.2.2.2.2.2.2.2.2

end HasPrimaryExpansion

/-- Quadratic expansion predicate for all eleven fields of `GoverningState` in small permanent
charge `Q₀`. -/
def HasGoverningExpansion (u : ℝ → GoverningState) (u₀ u₁ u₂ : GoverningState) : Prop :=
  HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa ∧
    HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb ∧
    HasQuadExpansion (fun q ↦ (u q).φam) u₀.φam u₁.φam u₂.φam ∧
    HasQuadExpansion (fun q ↦ (u q).φbm) u₀.φbm u₁.φbm u₂.φbm ∧
    HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a ∧
    HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a ∧
    HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b ∧
    HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b ∧
    HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y ∧
    HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ ∧
    HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂

theorem hasGoverningExpansion_def (u : ℝ → GoverningState) (u₀ u₁ u₂ : GoverningState) :
    HasGoverningExpansion u u₀ u₁ u₂ ↔
      HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa ∧
        HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb ∧
        HasQuadExpansion (fun q ↦ (u q).φam) u₀.φam u₁.φam u₂.φam ∧
        HasQuadExpansion (fun q ↦ (u q).φbm) u₀.φbm u₁.φbm u₂.φbm ∧
        HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a ∧
        HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a ∧
        HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b ∧
        HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b ∧
        HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y ∧
        HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ ∧
        HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂ := by rfl

namespace HasGoverningExpansion

variable {u : ℝ → GoverningState} {u₀ u₁ u₂ v₀ v₁ v₂ : GoverningState}

theorem φa (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa := h.1
theorem φb (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb := h.2.1
theorem φam (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φam) u₀.φam u₁.φam u₂.φam := h.2.2.1
theorem φbm (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).φbm) u₀.φbm u₁.φbm u₂.φbm := h.2.2.2.1
theorem c₁a (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a := h.2.2.2.2.1
theorem c₂a (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a := h.2.2.2.2.2.1
theorem c₁b (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b := h.2.2.2.2.2.2.1
theorem c₂b (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b := h.2.2.2.2.2.2.2.1
theorem y (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y := h.2.2.2.2.2.2.2.2.1
theorem J₁ (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ := h.2.2.2.2.2.2.2.2.2.1
theorem J₂ (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂ := h.2.2.2.2.2.2.2.2.2.2

/-- Projection from `HasGoverningExpansion` to `HasPrimaryExpansion`. -/
theorem toHasPrimaryExpansion (h : HasGoverningExpansion u u₀ u₁ u₂) :
    HasPrimaryExpansion u u₀ u₁ u₂ :=
  ⟨h.φa, h.φb, h.c₁a, h.c₂a, h.c₁b, h.c₂b, h.y, h.J₁, h.J₂⟩

/-- Uniqueness of the coefficient states `(u₀, u₁, u₂)` in `HasGoverningExpansion`. -/
theorem unique (hu : HasGoverningExpansion u u₀ u₁ u₂) (hv : HasGoverningExpansion u v₀ v₁ v₂) :
    u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂ := by
  obtain ⟨hφa0, hφa1, hφa2⟩ := hu.φa.unique hv.φa
  obtain ⟨hφb0, hφb1, hφb2⟩ := hu.φb.unique hv.φb
  obtain ⟨hφam0, hφam1, hφam2⟩ := hu.φam.unique hv.φam
  obtain ⟨hφbm0, hφbm1, hφbm2⟩ := hu.φbm.unique hv.φbm
  obtain ⟨hc₁a0, hc₁a1, hc₁a2⟩ := hu.c₁a.unique hv.c₁a
  obtain ⟨hc₂a0, hc₂a1, hc₂a2⟩ := hu.c₂a.unique hv.c₂a
  obtain ⟨hc₁b0, hc₁b1, hc₁b2⟩ := hu.c₁b.unique hv.c₁b
  obtain ⟨hc₂b0, hc₂b1, hc₂b2⟩ := hu.c₂b.unique hv.c₂b
  obtain ⟨hy0, hy1, hy2⟩ := hu.y.unique hv.y
  obtain ⟨hJ₁0, hJ₁1, hJ₁2⟩ := hu.J₁.unique hv.J₁
  obtain ⟨hJ₂0, hJ₂1, hJ₂2⟩ := hu.J₂.unique hv.J₂
  exact ⟨GoverningState.ext hφa0 hφb0 hφam0 hφbm0 hc₁a0 hc₂a0 hc₁b0 hc₂b0 hy0 hJ₁0 hJ₂0,
    GoverningState.ext hφa1 hφb1 hφam1 hφbm1 hc₁a1 hc₂a1 hc₁b1 hc₂b1 hy1 hJ₁1 hJ₂1,
    GoverningState.ext hφa2 hφb2 hφam2 hφbm2 hc₁a2 hc₂a2 hc₁b2 hc₂b2 hy2 hJ₁2 hJ₂2⟩

/-- Any governing trajectory whose eleven components are `C^3` at `0` satisfies
`HasGoverningExpansion` with Taylor-jet states `(u 0, deriv · 0, iteratedDeriv 2 · 0 / 2)`. -/
theorem of_contDiffAt
    (hφa : ContDiffAt ℝ 3 (fun q ↦ (u q).φa) 0) (hφb : ContDiffAt ℝ 3 (fun q ↦ (u q).φb) 0)
    (hφam : ContDiffAt ℝ 3 (fun q ↦ (u q).φam) 0) (hφbm : ContDiffAt ℝ 3 (fun q ↦ (u q).φbm) 0)
    (hc₁a : ContDiffAt ℝ 3 (fun q ↦ (u q).c₁a) 0) (hc₂a : ContDiffAt ℝ 3 (fun q ↦ (u q).c₂a) 0)
    (hc₁b : ContDiffAt ℝ 3 (fun q ↦ (u q).c₁b) 0) (hc₂b : ContDiffAt ℝ 3 (fun q ↦ (u q).c₂b) 0)
    (hy : ContDiffAt ℝ 3 (fun q ↦ (u q).y) 0)
    (hJ₁ : ContDiffAt ℝ 3 (fun q ↦ (u q).J₁) 0) (hJ₂ : ContDiffAt ℝ 3 (fun q ↦ (u q).J₂) 0) :
    HasGoverningExpansion u (u 0)
      { φa := deriv (fun q ↦ (u q).φa) 0, φb := deriv (fun q ↦ (u q).φb) 0
        φam := deriv (fun q ↦ (u q).φam) 0, φbm := deriv (fun q ↦ (u q).φbm) 0
        c₁a := deriv (fun q ↦ (u q).c₁a) 0, c₂a := deriv (fun q ↦ (u q).c₂a) 0
        c₁b := deriv (fun q ↦ (u q).c₁b) 0, c₂b := deriv (fun q ↦ (u q).c₂b) 0
        y := deriv (fun q ↦ (u q).y) 0
        J₁ := deriv (fun q ↦ (u q).J₁) 0, J₂ := deriv (fun q ↦ (u q).J₂) 0 }
      { φa := iteratedDeriv 2 (fun q ↦ (u q).φa) 0 / 2
        φb := iteratedDeriv 2 (fun q ↦ (u q).φb) 0 / 2
        φam := iteratedDeriv 2 (fun q ↦ (u q).φam) 0 / 2
        φbm := iteratedDeriv 2 (fun q ↦ (u q).φbm) 0 / 2
        c₁a := iteratedDeriv 2 (fun q ↦ (u q).c₁a) 0 / 2
        c₂a := iteratedDeriv 2 (fun q ↦ (u q).c₂a) 0 / 2
        c₁b := iteratedDeriv 2 (fun q ↦ (u q).c₁b) 0 / 2
        c₂b := iteratedDeriv 2 (fun q ↦ (u q).c₂b) 0 / 2
        y := iteratedDeriv 2 (fun q ↦ (u q).y) 0 / 2
        J₁ := iteratedDeriv 2 (fun q ↦ (u q).J₁) 0 / 2
        J₂ := iteratedDeriv 2 (fun q ↦ (u q).J₂) 0 / 2 } :=
  ⟨HasQuadExpansion.of_contDiffAt_zero hφa, HasQuadExpansion.of_contDiffAt_zero hφb,
    HasQuadExpansion.of_contDiffAt_zero hφam, HasQuadExpansion.of_contDiffAt_zero hφbm,
    HasQuadExpansion.of_contDiffAt_zero hc₁a, HasQuadExpansion.of_contDiffAt_zero hc₂a,
    HasQuadExpansion.of_contDiffAt_zero hc₁b, HasQuadExpansion.of_contDiffAt_zero hc₂b,
    HasQuadExpansion.of_contDiffAt_zero hy, HasQuadExpansion.of_contDiffAt_zero hJ₁,
    HasQuadExpansion.of_contDiffAt_zero hJ₂⟩

end HasGoverningExpansion

private lemma strictMono_chargeBalance {z₁ z₂ c₁ c₂ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    StrictMono (fun d ↦ z₁ * c₁ * Real.exp (z₁ * d) + z₂ * c₂ * Real.exp (z₂ * d)) := fun _ _ hd ↦
  by linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hd hz₁))
      (mul_pos hz₁ hc₁),
    mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hd hz₂))
      (mul_neg_of_neg_of_pos hz₂ hc₂)]

private lemma quot_sub_isBigO_pow {A B : ℝ → ℝ} {k : ℕ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0) (hA0 : A 0 ≠ 0) (hB0 : B 0 ≠ 0)
    (hAB : (fun q ↦ A q - B q) =O[𝓝 0] (fun q ↦ q ^ k)) :
    (fun q ↦ q / A q - q / B q) =O[𝓝 0] (fun q ↦ q ^ (k + 1)) := by
  have hden := isBigO_one_of_continuousAt (((hA.mul hB).inv₀ (mul_ne_zero hA0 hB0)).neg)
  have hnum : (fun q ↦ q * (A q - B q)) =O[𝓝 0] (fun q ↦ q ^ (k + 1)) :=
    ((Asymptotics.isBigO_refl (fun q : ℝ ↦ q) (𝓝 0)).mul hAB).congr'
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hprod : (fun q ↦ -(A q * B q)⁻¹ * (q * (A q - B q))) =O[𝓝 0] (fun q ↦ q ^ (k + 1)) := by
    simpa using hden.mul hnum
  refine hprod.congr' (((hA.eventually_ne hA0).and (hB.eventually_ne hB0)).mono
    fun _ ⟨hAq, hBq⟩ ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; field_simp [hAq, hBq]; ring

private lemma hasQuadExpansion_interface_delta {z₁ z₂ : ℝ} (hz₂ : z₂ < 0) (hz₁ : 0 < z₁)
    {c₁ c₂ Δ : ℝ → ℝ} {c₁₀ c₁₁ c₁₂ c₂₀ c₂₁ c₂₂ : ℝ}
    (hc₁ : HasQuadExpansion c₁ c₁₀ c₁₁ c₁₂) (hc₂ : HasQuadExpansion c₂ c₂₀ c₂₁ c₂₂)
    (hgov : ∀ᶠ q in 𝓝 0, 0 < c₁ q ∧ 0 < c₂ q ∧
      z₁ * c₁ q * Real.exp (z₁ * Δ q) + z₂ * c₂ q * Real.exp (z₂ * Δ q) + q = 0 ∧
      ((z₂ - z₁) / z₂) *
          ((1 / z₁) * (z₁ * c₁ q) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂ q) ^ (z₁ / (z₁ - z₂))) =
        c₁ q * Real.exp (z₁ * Δ q) + c₂ q * Real.exp (z₂ * Δ q) + q * Δ q) :
    ∃ Δ₁ Δ₂ : ℝ, HasQuadExpansion Δ 0 Δ₁ Δ₂ := by
  obtain ⟨hc₁0_pos, hc₂0_pos, heq1_0, _⟩ := hgov.self_of_nhds
  have hcont_Δ : ContinuousAt Δ 0 := by
    rw [Metric.continuousAt_iff]; intro ε hε
    have hmono0 := strictMono_chargeBalance hz₂ hz₁ hc₁0_pos hc₂0_pos
    have hcont_at : ∀ d : ℝ, ContinuousAt
        (fun q ↦ z₁ * c₁ q * Real.exp (z₁ * d) + z₂ * c₂ q * Real.exp (z₂ * d) + q) 0 := fun _ ↦
      (((hc₁.continuousAt_zero.const_mul z₁).mul continuousAt_const).add
        ((hc₂.continuousAt_zero.const_mul z₂).mul continuousAt_const)).add continuousAt_id
    have hlow := (hcont_at (Δ 0 - ε)).eventually (gt_mem_nhds (by
      linarith [hmono0 (by linarith : Δ 0 - ε < Δ 0), heq1_0] :
      z₁ * c₁ 0 * Real.exp (z₁ * (Δ 0 - ε)) + z₂ * c₂ 0 * Real.exp (z₂ * (Δ 0 - ε)) + 0 < 0))
    have hhigh := (hcont_at (Δ 0 + ε)).eventually (lt_mem_nhds (by
      linarith [hmono0 (by linarith : Δ 0 < Δ 0 + ε), heq1_0] :
      0 < z₁ * c₁ 0 * Real.exp (z₁ * (Δ 0 + ε)) + z₂ * c₂ 0 * Real.exp (z₂ * (Δ 0 + ε)) + 0))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hgov.and (hlow.and hhigh))
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    obtain ⟨⟨hc₁q, hc₂q, heq1q, _⟩, hlt_q, hgt_q⟩ := hball hq
    have hmonoq := strictMono_chargeBalance hz₂ hz₁ hc₁q hc₂q
    rw [Real.dist_eq, abs_lt]
    exact ⟨by by_contra hle; linarith [hmonoq.monotone (by linarith : Δ q ≤ Δ 0 - ε)],
      by by_contra hge; linarith [hmonoq.monotone (by linarith : Δ 0 + ε ≤ Δ q)]⟩
  set X : ℝ → ℝ := fun q ↦ z₁ * c₁ q * Real.exp (z₁ * Δ q)
  set τ : ℝ → ℝ := fun q ↦ q / X q
  have hX0_pos : 0 < X 0 := mul_pos (mul_pos hz₁ hc₁0_pos) (Real.exp_pos _)
  have hcont_X : ContinuousAt X 0 :=
    (hc₁.continuousAt_zero.const_mul z₁).mul ((hcont_Δ.const_mul z₁).rexp)
  have hcont_τ : ContinuousAt τ 0 := continuousAt_id.div hcont_X hX0_pos.ne'
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_tend : Filter.Tendsto τ (𝓝 0) (𝓝 0) := by have h := hcont_τ.tendsto; rwa [hτ0] at h
  have hΔ0 : Δ 0 = 0 := by
    have hev_ne : Δ =ᶠ[𝓝[≠] 0] (fun q ↦ interfacePotentialJump z₁ z₂ (τ q)) := by
      filter_upwards [nhdsWithin_le_nhds hgov, self_mem_nhdsWithin] with q hq hq_ne
      exact governing_interface_jump_eq hz₂ hz₁ hq.1 hq.2.1 hq_ne hq.2.2.1 hq.2.2.2
    have hJ_tend : Filter.Tendsto (interfacePotentialJump z₁ z₂) (𝓝 0) (𝓝 0) := by
      simpa [interfacePotentialJump_zero hz₂ hz₁] using
        (contDiffAt_interfacePotentialJump z₁ z₂).continuousAt.tendsto
    exact tendsto_nhds_unique ((hcont_Δ.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_ne)
      ((hJ_tend.comp hτ_tend).mono_left nhdsWithin_le_nhds)
  have hΔ_eq : Δ =ᶠ[𝓝 0] (fun q ↦ interfacePotentialJump z₁ z₂ (τ q)) := by
    filter_upwards [hgov] with q hq
    rcases eq_or_ne q 0 with rfl | hq_ne
    · simp [hΔ0, hτ0, interfacePotentialJump_zero hz₂ hz₁]
    · exact governing_interface_jump_eq hz₂ hz₁ hq.1 hq.2.1 hq_ne hq.2.2.1 hq.2.2.2
  have hτ_O : τ =O[𝓝 0] (fun q ↦ q) :=
    ((Asymptotics.isBigO_refl (fun q : ℝ ↦ q) (𝓝 0)).mul
      (isBigO_one_of_continuousAt (hcont_X.inv₀ hX0_pos.ne'))).congr'
      (Filter.Eventually.of_forall fun q ↦ (div_eq_mul_inv q (X q)).symm)
      (Filter.Eventually.of_forall mul_one)
  have hJ_quad := hasQuadExpansion_interfacePotentialJump hz₂ hz₁
  have hJ_O : interfacePotentialJump z₁ z₂ =O[𝓝 0] (fun s ↦ s) := by
    simpa [interfacePotentialJump_zero hz₂ hz₁] using hJ_quad.hasDerivAt_zero.isBigO_sub
  have hΔ_O := ((hJ_O.comp_tendsto hτ_tend).trans hτ_O).congr' hΔ_eq.symm Filter.EventuallyEq.rfl
  set j₁ := -1 / (2 * (z₁ - z₂))
  have hJ_lin : (fun s ↦ interfacePotentialJump z₁ z₂ s - j₁ * s) =O[𝓝 0] (fun s ↦ s ^ 2) :=
    ((hJ_quad.trans (isBigO_pow_of_le (m := 2) (n := 3) (by omega))).add
      ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ 2) (𝓝 0)).const_mul_left
        ((z₁ - 2 * z₂) / (6 * (z₁ - z₂) ^ 2)))).congr'
      (Filter.Eventually.of_forall fun _ ↦ by ring) Filter.EventuallyEq.rfl
  have he0 : (fun u ↦ Real.exp u - 1) =O[𝓝 0] (fun u ↦ u) := by
    simpa using (Real.hasDerivAt_exp 0).isBigO_sub
  have hX_lip : (fun q ↦ X q - X 0) =O[𝓝 0] (fun q ↦ q) := by
    have hc₁_lip : (fun q ↦ c₁ q - c₁ 0) =O[𝓝 0] (fun q ↦ q) := by
      simpa using hc₁.hasDerivAt_zero.isBigO_sub
    have hzΔ_tend : Filter.Tendsto (fun q ↦ z₁ * Δ q) (𝓝 0) (𝓝 0) := by
      have h := (hcont_Δ.const_mul z₁).tendsto; rwa [hΔ0, mul_zero] at h
    have hpart1 : (fun q ↦ z₁ * c₁ q * (Real.exp (z₁ * Δ q) - 1)) =O[𝓝 0] (fun q ↦ q) := by
      simpa using (isBigO_one_of_continuousAt (hc₁.continuousAt_zero.const_mul z₁)).mul
        ((he0.comp_tendsto hzΔ_tend).trans (hΔ_O.const_mul_left z₁))
    refine (hpart1.add (hc₁_lip.const_mul_left z₁)).congr' (Filter.Eventually.of_forall fun _ ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp [X]; rw [hΔ0, mul_zero, Real.exp_zero, mul_one]; ring
  have hτ_lin : (fun q ↦ τ q - q / X 0) =O[𝓝 0] (fun q ↦ q ^ 2) := by
    simpa [pow_one] using quot_sub_isBigO_pow hcont_X continuousAt_const hX0_pos.ne' hX0_pos.ne'
      (by simpa [pow_one] using hX_lip)
  set Δ₁ := j₁ / X 0
  have hΔ_lin : (fun q ↦ Δ q - Δ₁ * q) =O[𝓝 0] (fun q ↦ q ^ 2) := by
    refine (((hJ_lin.comp_tendsto hτ_tend).trans (hτ_O.pow 2)).add
      (hτ_lin.const_mul_left j₁)).congr' (hΔ_eq.mono fun _ hq ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only at hq ⊢; rw [hq]; dsimp [Δ₁]; ring
  set X_ap : ℝ → ℝ := fun q ↦ z₁ * c₁ q * Real.exp (z₁ * (Δ₁ * q))
  have hXap_q : ∃ x₁ x₂ : ℝ, HasQuadExpansion X_ap (X 0) x₁ x₂ := by
    have h := (hc₁.const_mul z₁).mul ((HasQuadExpansion.id.const_mul Δ₁).const_mul z₁).exp
    rw [show z₁ * c₁₀ * Real.exp (z₁ * (Δ₁ * 0)) = X 0 by
      dsimp [X]; rw [hc₁.eval_zero, hΔ0]; simp] at h
    exact ⟨_, _, h⟩
  obtain ⟨x₁, x₂, hXap_quad⟩ := hXap_q
  have hX_diff2 : (fun q ↦ X q - X_ap q) =O[𝓝 0] (fun q ↦ q ^ 2) := by
    have hdiff_tend : Filter.Tendsto (fun q ↦ z₁ * (Δ q - Δ₁ * q)) (𝓝 0) (𝓝 0) := by
      have h : Filter.Tendsto (fun q ↦ z₁ * (Δ q - Δ₁ * q)) (𝓝 0) (𝓝 (z₁ * (Δ 0 - Δ₁ * 0))) :=
        ((hcont_Δ.sub (continuousAt_id.const_mul Δ₁)).const_mul z₁).tendsto
      rwa [hΔ0, mul_zero, sub_self, mul_zero] at h
    have hmul : (fun q ↦ X_ap q * (Real.exp (z₁ * (Δ q - Δ₁ * q)) - 1)) =O[𝓝 0]
        (fun q ↦ q ^ 2) := by
      simpa using (isBigO_one_of_continuousAt hXap_quad.continuousAt_zero).mul
        ((he0.comp_tendsto hdiff_tend).trans (hΔ_lin.const_mul_left z₁))
    refine hmul.congr' (Filter.Eventually.of_forall fun q ↦ ?_) Filter.EventuallyEq.rfl
    dsimp [X, X_ap]
    rw [show Real.exp (z₁ * Δ q) = Real.exp (z₁ * (Δ₁ * q)) * Real.exp (z₁ * (Δ q - Δ₁ * q)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  have hτ_diff3 := quot_sub_isBigO_pow hcont_X hXap_quad.continuousAt_zero hX0_pos.ne'
    (hXap_quad.eval_zero.symm ▸ hX0_pos.ne') hX_diff2
  obtain ⟨τ₁, τ₂, hτap_quad⟩ : ∃ τ₁ τ₂ : ℝ, HasQuadExpansion (fun q ↦ q / X_ap q) 0 τ₁ τ₂ :=
    ⟨_, _, by simpa [zero_div] using HasQuadExpansion.id.div hXap_quad hX0_pos.ne'⟩
  have hτ_quad : HasQuadExpansion τ 0 τ₁ τ₂ :=
    (hτ_diff3.add hτap_quad).congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
      Filter.EventuallyEq.rfl
  have hJ_comp := hτ_quad.comp_contDiffAt
    ((contDiffAt_interfacePotentialJump z₁ z₂).of_le (by norm_num))
  rw [interfacePotentialJump_zero hz₂ hz₁] at hJ_comp
  exact ⟨_, _, hJ_comp.congr hΔ_eq.symm⟩

/-- Any governing solution germ `u` whose nine primary unknowns admit a quadratic expansion
automatically admits a full eleven-component `HasGoverningExpansion` with zeroth-order potential
continuity `φ^{a,m}_0 = φ^a_0` and `φ^{b,m}_0 = φ^b_0`. -/
theorem exists_hasGoverningExpansion_of_hasPrimaryExpansion
    {G : ChannelGeometry} {B : TwoSpeciesBoundary} {u : ℝ → GoverningState}
    {u₀ u₁ u₂ : GoverningState} (hB : B.IsPhysical)
    (hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀))
    (hu_prim : HasPrimaryExpansion u u₀ u₁ u₂) :
    ∃ φam₀ φam₁ φam₂ φbm₀ φbm₁ φbm₂ : ℝ,
      HasGoverningExpansion u { u₀ with φam := φam₀, φbm := φbm₀ }
        { u₁ with φam := φam₁, φbm := φbm₁ } { u₂ with φam := φam₂, φbm := φbm₂ } ∧
      φam₀ = u₀.φa ∧ φbm₀ = u₀.φb := by
  obtain ⟨Δa₁, Δa₂, hΔa⟩ := hasQuadExpansion_interface_delta hB.z₂_neg hB.z₁_pos
    hu_prim.c₁a hu_prim.c₂a (hu_sol.mono fun q hq ↦ ⟨hq.c₁a_pos, hq.c₂a_pos, hq.charge_balance_a,
      by have hm := hq.matching_conc_a; rwa [(u q).c₁al_def] at hm⟩)
  obtain ⟨Δb₁, Δb₂, hΔb⟩ := hasQuadExpansion_interface_delta hB.z₂_neg hB.z₁_pos
    hu_prim.c₁b hu_prim.c₂b (hu_sol.mono fun q hq ↦ ⟨hq.c₁b_pos, hq.c₂b_pos, hq.charge_balance_b,
      by have hm := hq.matching_conc_b; rwa [(u q).c₁br_def] at hm⟩)
  have hφam : HasQuadExpansion (fun q ↦ (u q).φam) u₀.φa (u₁.φa - Δa₁) (u₂.φa - Δa₂) := by
    have h := hu_prim.φa.sub hΔa; rw [sub_zero] at h
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hφbm : HasQuadExpansion (fun q ↦ (u q).φbm) u₀.φb (u₁.φb - Δb₁) (u₂.φb - Δb₂) := by
    have h := hu_prim.φb.sub hΔb; rw [sub_zero] at h
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact ⟨u₀.φa, u₁.φa - Δa₁, u₂.φa - Δa₂, u₀.φb, u₁.φb - Δb₁, u₂.φb - Δb₂,
    ⟨hu_prim.φa, hu_prim.φb, hφam, hφbm, hu_prim.c₁a, hu_prim.c₂a, hu_prim.c₁b, hu_prim.c₂b,
      hu_prim.y, hu_prim.J₁, hu_prim.J₂⟩, rfl, rfl⟩

/-! ### Existence of Smooth Perturbed Governing Solution Germ -/

private lemma exists_smooth_interface_X {z₁ z₂ M₀ : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hM₀ : 0 < M₀) :
    ∃ X_imp : ℝ × ℝ → ℝ, X_imp (M₀, 0) = M₀ ∧ ContDiffAt ℝ ⊤ X_imp (M₀, 0) ∧
      (∀ᶠ M in 𝓝 M₀, X_imp (M, 0) = M) ∧
      (∀ᶠ p in 𝓝 (M₀, (0 : ℝ)), 0 < X_imp p ∧ 0 < X_imp p + p.2 ∧
        X_imp p ^ (-z₂ / (z₁ - z₂)) * (X_imp p + p.2) ^ (z₁ / (z₁ - z₂)) = p.1) := by
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  set α₁ := -z₂ / (z₁ - z₂); set α₂ := z₁ / (z₁ - z₂)
  have hα_sum : α₁ + α₂ = 1 := by dsimp [α₁, α₂]; field_simp [hdiff]; ring
  set g_if : (ℝ × ℝ) × ℝ → ℝ := fun u ↦
    Real.exp (α₁ * Real.log u.2 + α₂ * Real.log (u.2 + u.1.2)) - u.1.1
  set u₀ : (ℝ × ℝ) × ℝ := ((M₀, 0), M₀)
  have hcdf : ContDiffAt ℝ ⊤ g_if u₀ := by
    have h1 : u₀.2 ≠ 0 := hM₀.ne'; have h2 : u₀.2 + u₀.1.2 ≠ 0 := by dsimp [u₀]; linarith
    dsimp only [g_if]; fun_prop (disch := assumption)
  have hg_u0 : g_if u₀ = 0 := by
    dsimp [g_if, u₀]; rw [add_zero, ← add_mul, hα_sum, one_mul, Real.exp_log hM₀, sub_self]
  have hfderiv_id : fderiv ℝ g_if u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ =
      ContinuousLinearMap.id ℝ ℝ := by
    have hd1 := (hcdf.differentiableAt htop).hasFDerivAt.comp M₀
      (hasFDerivAt_prodMk_right (M₀, 0) M₀)
    have hev : (fun X : ℝ ↦ g_if ((M₀, 0), X)) =ᶠ[𝓝 M₀] (fun X : ℝ ↦ X - M₀) := by
      filter_upwards [lt_mem_nhds hM₀] with X hX
      dsimp [g_if]; rw [add_zero, ← add_mul, hα_sum, one_mul, Real.exp_log hX]
    exact hd1.unique (((hasFDerivAt_id M₀).sub_const M₀).congr_of_eventuallyEq hev)
  have hinv : (fderiv ℝ g_if u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hfderiv_id]; exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  set X_imp := hcdf.implicitFunction htop hinv
  have hX0 : X_imp (M₀, 0) = M₀ := hcdf.implicitFunction_apply_self htop hinv
  have hX_cd : ContDiffAt ℝ ⊤ X_imp (M₀, 0) := hcdf.contDiffAt_implicitFunction htop hinv
  have hX_M0 : ∀ᶠ M in 𝓝 M₀, X_imp (M, 0) = M := by
    have htend : Filter.Tendsto (fun M : ℝ ↦ ((M, (0 : ℝ)), M)) (𝓝 M₀) (𝓝 u₀) :=
      ((continuous_id.prodMk continuous_const).prodMk continuous_id).continuousAt.tendsto
    filter_upwards [htend.eventually (hcdf.eventually_apply_eq_iff_implicitFunction htop hinv),
      lt_mem_nhds hM₀] with M hiff hM
    refine hiff.mp ?_; rw [hg_u0]; dsimp [g_if]
    rw [add_zero, ← add_mul, hα_sum, one_mul, Real.exp_log hM, sub_self]
  have hX_pos : ∀ᶠ p : ℝ × ℝ in 𝓝 (M₀, 0), 0 < X_imp p :=
    hX_cd.continuousAt.eventually (lt_mem_nhds (hX0.symm ▸ hM₀))
  have hXq_pos : ∀ᶠ p : ℝ × ℝ in 𝓝 (M₀, 0), 0 < X_imp p + p.2 :=
    (hX_cd.continuousAt.add continuous_snd.continuousAt).eventually
      (lt_mem_nhds (by dsimp; rw [hX0, add_zero]; exact hM₀))
  refine ⟨X_imp, hX0, hX_cd, hX_M0, ?_⟩
  filter_upwards [hX_pos, hXq_pos, hcdf.eventually_apply_implicitFunction htop hinv]
    with p hp1 hp2 hp_eq
  refine ⟨hp1, hp2, ?_⟩; rw [hg_u0] at hp_eq; dsimp [g_if] at hp_eq
  rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp2, ← Real.exp_add,
    mul_comm (Real.log _), mul_comm (Real.log _)]; linarith

private lemma interface_algebraic_relations {z₁ z₂ M q X φ_out : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hX : 0 < X) (hXq : 0 < X + q)
    (hprod : X ^ (-z₂ / (z₁ - z₂)) * (X + q) ^ (z₁ / (z₁ - z₂)) = M) :
    let Δ := interfacePotentialJump z₁ z₂ (q / X)
    let c₁ := (X / z₁) * Real.exp (-z₁ * Δ); let c₂ := ((X + q) / (-z₂)) * Real.exp (-z₂ * Δ)
    let φm := φ_out + (1 / (z₁ - z₂)) * Real.log ((X + q) / X); let φ := φm + Δ
    0 < c₁ ∧ 0 < c₂ ∧
      z₁ * c₁ * Real.exp (z₁ * (φ - φm)) + z₂ * c₂ * Real.exp (z₂ * (φ - φm)) + q = 0 ∧
      (1 / z₁) * (z₁ * c₁) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂) ^ (z₁ / (z₁ - z₂)) = M / z₁ ∧
      -(1 / z₂) * (z₁ * c₁) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂) ^ (z₁ / (z₁ - z₂)) = -M / z₂ ∧
      ((z₂ - z₁) / z₂) * (M / z₁) =
        c₁ * Real.exp (z₁ * (φ - φm)) + c₂ * Real.exp (z₂ * (φ - φm)) + q * (φ - φm) ∧
      φ - (1 / (z₁ - z₂)) * Real.log ((-z₂ * c₂) / (z₁ * c₁)) = φ_out ∧
      Real.exp (z₁ * (φ - φm)) * c₁ = X / z₁ := by
  intro Δ c₁ c₂ φm φ
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  have hc₁_exp : c₁ * Real.exp (z₁ * Δ) = X / z₁ := by
    dsimp [c₁]; rw [mul_assoc, ← Real.exp_add]; simp
  have hc₂_exp : c₂ * Real.exp (z₂ * Δ) = (X + q) / (-z₂) := by
    dsimp [c₂]; rw [mul_assoc, ← Real.exp_add]; simp
  have heq1 : z₁ * c₁ * Real.exp (z₁ * Δ) + z₂ * c₂ * Real.exp (z₂ * Δ) + q = 0 := by
    rw [mul_assoc z₁, hc₁_exp, mul_assoc z₂, hc₂_exp]; field_simp [hz₁.ne', hz₂.ne]; ring
  have hrpow_M : (z₁ * c₁) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂) ^ (z₁ / (z₁ - z₂)) = M := by
    rw [show z₁ * c₁ = X * Real.exp (-z₁ * Δ) by dsimp [c₁]; field_simp [hz₁.ne'],
      show -z₂ * c₂ = (X + q) * Real.exp (-z₂ * Δ) by dsimp [c₂]; field_simp [hz₂.ne],
      rpow_exp_cancel hdiff hX hXq, hprod]
  have h1t_eq : 1 + q / X = (X + q) / X := by field_simp [hX.ne']
  have heq3 : ((z₂ - z₁) / z₂) * (M / z₁) =
      c₁ * Real.exp (z₁ * Δ) + c₂ * Real.exp (z₂ * Δ) + q * Δ := by
    have ht_gt : -1 < q / X := by linarith [h1t_eq ▸ div_pos hXq hX]
    have hmul := mul_interfacePotentialJump z₁ z₂ ht_gt
    have h1t : (1 + q / X) ^ (z₁ / (z₁ - z₂)) = M / X := by
      rw [eq_div_iff hX.ne', h1t_eq, Real.div_rpow hXq.le hX.le]
      have hX_split : X = X ^ (-z₂ / (z₁ - z₂)) * X ^ (z₁ / (z₁ - z₂)) := by
        rw [← Real.rpow_add hX, show -z₂ / (z₁ - z₂) + z₁ / (z₁ - z₂) = 1 by
          field_simp [hdiff]; ring, Real.rpow_one]
      conv_lhs => arg 2; rw [hX_split]
      rw [show (X + q) ^ (z₁ / (z₁ - z₂)) / X ^ (z₁ / (z₁ - z₂)) *
          (X ^ (-z₂ / (z₁ - z₂)) * X ^ (z₁ / (z₁ - z₂))) =
          X ^ (-z₂ / (z₁ - z₂)) * (X + q) ^ (z₁ / (z₁ - z₂)) by
        field_simp [(Real.rpow_pos_of_pos hX _).ne'], hprod]
    rw [h1t] at hmul; rw [hc₁_exp, hc₂_exp]
    field_simp [hX.ne', hz₁.ne', hz₂.ne] at hmul ⊢; linarith
  have hφ_out_eq : φ - (1 / (z₁ - z₂)) * Real.log ((-z₂ * c₂) / (z₁ * c₁)) = φ_out := by
    have hratio : (-z₂ * c₂) / (z₁ * c₁) = ((X + q) / X) * Real.exp ((z₁ - z₂) * Δ) := by
      dsimp [c₁, c₂]
      rw [show Real.exp ((z₁ - z₂) * Δ) = Real.exp (-z₂ * Δ) / Real.exp (-z₁ * Δ) by
        rw [← Real.exp_sub]; congr 1; ring]
      field_simp [hz₁.ne', hz₂.ne, hX.ne', (Real.exp_pos _).ne']
    rw [hratio, Real.log_mul (div_pos hXq hX).ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [φ, φm]; field_simp [hdiff]; ring
  rw [add_sub_cancel_left φm Δ]
  refine ⟨mul_pos (div_pos hX hz₁) (Real.exp_pos _),
    mul_pos (div_pos hXq (neg_pos.mpr hz₂)) (Real.exp_pos _),
    heq1, ?_, ?_, heq3, hφ_out_eq, by rw [mul_comm, hc₁_exp]⟩ <;> (rw [mul_assoc, hrpow_M]; ring)

private lemma isInvertible_lowerTriangular {a b d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).IsInvertible := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Linv : ℝ × ℝ →L[ℝ] ℝ × ℝ := (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((-b * a⁻¹ * d⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ + d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hleft : Function.LeftInverse Linv L := fun ⟨u, v⟩ ↦ by
    ext
    · simp [L, Linv]; field_simp [ha, hd]
    · simp [L, Linv]; field_simp [ha, hd]; ring
  have hright : Function.RightInverse Linv L := fun ⟨u, v⟩ ↦ by
    ext
    · simp [L, Linv]; field_simp [ha, hd]
    · simp [L, Linv]; field_simp [ha, hd]; ring
  exact ⟨ContinuousLinearEquiv.equivOfInverse L Linv hleft hright, rfl⟩

private lemma outer_flux_pair_identities {z₁ z₂ Lc H M T I φout : ℝ}
    (hz₂ : z₂ < 0) (hz₁ : 0 < z₁) (hH : 0 < H) (hLc : 0 < Lc) (hM : 0 < M)
    (hT : T ≠ 0) (hM_eq : Lc - M = -(z₁ * z₂ * H / (z₁ - z₂)) * T)
    (hφ_eq : φout = ((Real.log Lc - Real.log M) / (z₁ * z₂)) * (I / T)) :
    Real.log (Lc / z₁) ≠ Real.log (M / z₁) ∧ Real.log (-Lc / z₂) ≠ Real.log (-M / z₂) ∧
      (I - z₂ * T) / (z₁ - z₂) = ((Lc / z₁ - M / z₁) / H) *
        (1 + (-z₁ * φout) / (Real.log (Lc / z₁) - Real.log (M / z₁))) ∧
      (z₁ * T - I) / (z₁ - z₂) = ((-Lc / z₂ - (-M / z₂)) / H) *
        (1 + (-z₂ * φout) / (Real.log (-Lc / z₂) - Real.log (-M / z₂))) := by
  have hdiff : z₁ - z₂ ≠ 0 := (sub_pos.mpr (hz₂.trans hz₁)).ne'
  have hLc_ne_M : Lc ≠ M := fun heq ↦
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hz₁.ne' hz₂.ne)
      hH.ne') hdiff)) hT (hM_eq ▸ sub_eq_zero.mpr heq)
  have hsub_ne : Real.log Lc - Real.log M ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hLc_ne_M (Real.log_injOn_pos hLc hM h)
  have hlog1 : Real.log (Lc / z₁) - Real.log (M / z₁) = Real.log Lc - Real.log M := by
    rw [Real.log_div hLc.ne' hz₁.ne', Real.log_div hM.ne' hz₁.ne']; ring
  have hlog2 : Real.log (-Lc / z₂) - Real.log (-M / z₂) = Real.log Lc - Real.log M := by
    rw [show -Lc / z₂ = Lc / (-z₂) by ring, show -M / z₂ = M / (-z₂) by ring,
      Real.log_div hLc.ne' (neg_pos.mpr hz₂).ne', Real.log_div hM.ne' (neg_pos.mpr hz₂).ne']; ring
  refine ⟨sub_ne_zero.mp (hlog1.symm ▸ hsub_ne), sub_ne_zero.mp (hlog2.symm ▸ hsub_ne), ?_, ?_⟩
  · rw [hlog1, hφ_eq, show Lc / z₁ - M / z₁ = (Lc - M) / z₁ by ring, hM_eq]
    field_simp [hz₁.ne', hz₂.ne, hH.ne', hdiff, hT, hsub_ne]; ring
  · rw [hlog2, hφ_eq, show -Lc / z₂ - (-M / z₂) = -(Lc - M) / z₂ by ring, hM_eq]
    field_simp [hz₁.ne', hz₂.ne, hH.ne', hdiff, hT, hsub_ne]; ring

private lemma contDiffAt_interface_triple {z₁ z₂ : ℝ} {Xf : ℝ → ℝ}
    (hX_cd : ContDiffAt ℝ ⊤ Xf 0) (hX0 : Xf 0 ≠ 0) :
    let Δf := fun q ↦ interfacePotentialJump z₁ z₂ (q / Xf q)
    ContDiffAt ℝ ⊤ Δf 0 ∧
      ContDiffAt ℝ ⊤ (fun q ↦ (Xf q / z₁) * Real.exp (-z₁ * Δf q)) 0 ∧
      ContDiffAt ℝ ⊤ (fun q ↦ ((Xf q + q) / (-z₂)) * Real.exp (-z₂ * Δf q)) 0 := by
  intro Δf
  have hq_cd : ContDiffAt ℝ ⊤ (fun q ↦ q / Xf q) 0 := contDiffAt_id.div hX_cd hX0
  have hJ0 : ContDiffAt ℝ ⊤ (interfacePotentialJump z₁ z₂) ((fun q ↦ q / Xf q) 0) := by
    dsimp only; rw [zero_div]; exact contDiffAt_interfacePotentialJump z₁ z₂
  have hΔ_cd : ContDiffAt ℝ ⊤ Δf 0 := ContDiffAt.comp 0 hJ0 hq_cd
  exact ⟨hΔ_cd,
    (hX_cd.div_const z₁).mul (Real.contDiff_exp.contDiffAt.comp 0 (contDiffAt_const.mul hΔ_cd)),
    ((hX_cd.add contDiffAt_id).div_const (-z₂)).mul
      (Real.contDiff_exp.contDiffAt.comp 0 (contDiffAt_const.mul hΔ_cd))⟩

private def unchargedFlux₀ (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  -(B.z₁ - B.z₂) * (B.L - B.R) / (B.z₁ * B.z₂ * G.cumInvArea 1)

private def unchargedCurrent₀ (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  (B.z₁ - B.z₂) * (B.L - B.R) * B.V / (G.cumInvArea 1 * (Real.log B.L - Real.log B.R))

private def leftOuterStrength (G : ChannelGeometry) (B : TwoSpeciesBoundary) (T : ℝ) : ℝ :=
  B.L + (B.z₁ * B.z₂ * G.cumInvArea G.a / (B.z₁ - B.z₂)) * T

private def rightOuterStrength (G : ChannelGeometry) (B : TwoSpeciesBoundary) (T : ℝ) : ℝ :=
  B.R - (B.z₁ * B.z₂ * (G.cumInvArea 1 - G.cumInvArea G.b) / (B.z₁ - B.z₂)) * T

private def leftOuterPot (G : ChannelGeometry) (B : TwoSpeciesBoundary) (p : ℝ × ℝ) : ℝ :=
  B.V + ((Real.log B.L - Real.log (leftOuterStrength G B p.1)) / (B.z₁ * B.z₂)) * (p.2 / p.1)

private def rightOuterPot (G : ChannelGeometry) (B : TwoSpeciesBoundary) (p : ℝ × ℝ) : ℝ :=
  -((Real.log (rightOuterStrength G B p.1) - Real.log B.R) / (B.z₁ * B.z₂)) * (p.2 / p.1)

private lemma leftOuterStrength_zero {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) :
    leftOuterStrength G B (unchargedFlux₀ G B) = (1 - G.alpha) * B.L + G.alpha * B.R := by
  dsimp [leftOuterStrength, unchargedFlux₀]; rw [G.alpha_def]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (B.z₁_sub_z₂_pos hB).ne',
    (G.cumInvArea_one_pos hG).ne']; ring

private lemma rightOuterStrength_zero {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) :
    rightOuterStrength G B (unchargedFlux₀ G B) = (1 - G.beta) * B.L + G.beta * B.R := by
  dsimp [rightOuterStrength, unchargedFlux₀]; rw [G.beta_def]
  field_simp [hB.z₁_pos.ne', hB.z₂_neg.ne, (B.z₁_sub_z₂_pos hB).ne',
    (G.cumInvArea_one_pos hG).ne']; ring

private lemma unchargedFlux₀_ne_zero {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    unchargedFlux₀ G B ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (B.z₁_sub_z₂_pos hB).ne') (sub_ne_zero.mpr hLR))
    (mul_ne_zero (mul_ne_zero hB.z₁_pos.ne' hB.z₂_neg.ne) (G.cumInvArea_one_pos hG).ne')

private lemma exists_smooth_flux_current_germ {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) {Xa_imp Xb_imp : ℝ × ℝ → ℝ}
    (hXa0 : Xa_imp ((1 - G.alpha) * B.L + G.alpha * B.R, 0) = (1 - G.alpha) * B.L + G.alpha * B.R)
    (hXa_cd : ContDiffAt ℝ ⊤ Xa_imp ((1 - G.alpha) * B.L + G.alpha * B.R, 0))
    (hXa_M0 : ∀ᶠ M in 𝓝 ((1 - G.alpha) * B.L + G.alpha * B.R), Xa_imp (M, 0) = M)
    (hXb0 : Xb_imp ((1 - G.beta) * B.L + G.beta * B.R, 0) = (1 - G.beta) * B.L + G.beta * B.R)
    (hXb_cd : ContDiffAt ℝ ⊤ Xb_imp ((1 - G.beta) * B.L + G.beta * B.R, 0))
    (hXb_M0 : ∀ᶠ M in 𝓝 ((1 - G.beta) * B.L + G.beta * B.R), Xb_imp (M, 0) = M) :
    let w₀ : ℝ × (ℝ × ℝ) := (0, (unchargedFlux₀ G B, unchargedCurrent₀ G B))
    let Xa := fun w : ℝ × (ℝ × ℝ) ↦ Xa_imp (leftOuterStrength G B w.2.1, w.1)
    let Xb := fun w : ℝ × (ℝ × ℝ) ↦ Xb_imp (rightOuterStrength G B w.2.1, w.1)
    let φamf := fun w : ℝ × (ℝ × ℝ) ↦ leftOuterPot G B w.2 +
      (1 / (B.z₁ - B.z₂)) * Real.log ((Xa w + w.1) / Xa w)
    let φbmf := fun w : ℝ × (ℝ × ℝ) ↦ rightOuterPot G B w.2 +
      (1 / (B.z₁ - B.z₂)) * Real.log ((Xb w + w.1) / Xb w)
    let yf := fun w : ℝ × (ℝ × ℝ) ↦ (1 / (B.z₁ * B.z₂ * w.2.1)) *
      Real.log ((Xb w + w.1 * ((w.2.2 - B.z₂ * w.2.1) / (B.z₁ - B.z₂)) / w.2.1) /
        (Xa w + w.1 * ((w.2.2 - B.z₂ * w.2.1) / (B.z₁ - B.z₂)) / w.2.1))
    ContDiffAt ℝ ⊤ Xa w₀ ∧ ContDiffAt ℝ ⊤ Xb w₀ ∧ ContDiffAt ℝ ⊤ φamf w₀ ∧
      ContDiffAt ℝ ⊤ φbmf w₀ ∧ ContDiffAt ℝ ⊤ yf w₀ ∧
      ∃ TI : ℝ → ℝ × ℝ, TI 0 = w₀.2 ∧ ContDiffAt ℝ ⊤ TI 0 ∧ ∀ᶠ q in 𝓝 0,
        (TI q).1 + ((B.z₁ - B.z₂) * (Xa (q, TI q) / B.z₁ - Xb (q, TI q) / B.z₁) +
            B.z₂ * q * (φamf (q, TI q) - φbmf (q, TI q))) /
              (B.z₂ * (G.cumInvArea G.b - G.cumInvArea G.a)) = 0 ∧
          φamf (q, TI q) - φbmf (q, TI q) - (TI q).2 * yf (q, TI q) = 0 := by
  intro w₀ Xa Xb φamf φbmf yf
  have hz₁_ne := hB.z₁_pos.ne'; have hz₂_ne := hB.z₂_neg.ne
  have hdiff_ne := (B.z₁_sub_z₂_pos hB).ne'; have hH1_pos := G.cumInvArea_one_pos hG
  have hHba_pos : 0 < G.cumInvArea G.b - G.cumInvArea G.a := sub_pos.mpr (G.cumInvArea_a_lt_b hG)
  have hlogLR_ne : Real.log B.L - Real.log B.R ≠ 0 :=
    sub_ne_zero.mpr fun hlog ↦ hLR (Real.log_injOn_pos hB.L_pos hB.R_pos hlog)
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hCa_pos := add_pos (mul_pos (G.one_sub_alpha_pos hG) hB.L_pos)
    (mul_pos (G.alpha_pos hG) hB.R_pos)
  have hCb_pos := add_pos (mul_pos (G.one_sub_beta_pos hG) hB.L_pos)
    (mul_pos (G.beta_pos hG) hB.R_pos)
  have hT₀_ne := unchargedFlux₀_ne_zero hG hB hLR
  have hMa_T0 := leftOuterStrength_zero hG hB
  have hMb_T0 := rightOuterStrength_zero hG hB
  have hXa_w0 : Xa w₀ = (1 - G.alpha) * B.L + G.alpha * B.R := by
    dsimp [Xa, w₀]; rw [hMa_T0]; exact hXa0
  have hXb_w0 : Xb w₀ = (1 - G.beta) * B.L + G.beta * B.R := by
    dsimp [Xb, w₀]; rw [hMb_T0]; exact hXb0
  have hXa_w_cd : ContDiffAt ℝ ⊤ Xa w₀ := ContDiffAt.comp w₀
    (by simpa [w₀, hMa_T0] using hXa_cd) (by dsimp [leftOuterStrength]; fun_prop)
  have hXb_w_cd : ContDiffAt ℝ ⊤ Xb w₀ := ContDiffAt.comp w₀
    (by simpa [w₀, hMb_T0] using hXb_cd) (by dsimp [rightOuterStrength]; fun_prop)
  have hT_ne : w₀.2.1 ≠ 0 := hT₀_ne
  have hφamf_cd : ContDiffAt ℝ ⊤ φamf w₀ := by
    have hMa_ne : leftOuterStrength G B w₀.2.1 ≠ 0 := by dsimp [w₀]; rw [hMa_T0]; exact hCa_pos.ne'
    have hXa_ne : Xa w₀ ≠ 0 := hXa_w0.symm ▸ hCa_pos.ne'
    have hXaq_ne : (Xa w₀ + w₀.1) / Xa w₀ ≠ 0 := by
      dsimp [w₀]; rw [add_zero, hXa_w0, div_self hCa_pos.ne']; exact one_ne_zero
    dsimp only [φamf, leftOuterPot, leftOuterStrength] at *; fun_prop (disch := assumption)
  have hφbmf_cd : ContDiffAt ℝ ⊤ φbmf w₀ := by
    have hMb_ne : rightOuterStrength G B w₀.2.1 ≠ 0 := by dsimp [w₀]; rw [hMb_T0]; exact hCb_pos.ne'
    have hXb_ne : Xb w₀ ≠ 0 := hXb_w0.symm ▸ hCb_pos.ne'
    have hXbq_ne : (Xb w₀ + w₀.1) / Xb w₀ ≠ 0 := by
      dsimp [w₀]; rw [add_zero, hXb_w0, div_self hCb_pos.ne']; exact one_ne_zero
    dsimp only [φbmf, rightOuterPot, rightOuterStrength] at *; fun_prop (disch := assumption)
  have hyf_cd : ContDiffAt ℝ ⊤ yf w₀ := by
    have hzzT_ne : B.z₁ * B.z₂ * w₀.2.1 ≠ 0 := mul_ne_zero (mul_ne_zero hz₁_ne hz₂_ne) hT₀_ne
    have hden_ne : Xa w₀ + w₀.1 * ((w₀.2.2 - B.z₂ * w₀.2.1) / (B.z₁ - B.z₂)) / w₀.2.1 ≠ 0 := by
      dsimp [w₀]; rw [zero_mul, zero_div, add_zero, hXa_w0]; exact hCa_pos.ne'
    have harg_ne : (Xb w₀ + w₀.1 * ((w₀.2.2 - B.z₂ * w₀.2.1) / (B.z₁ - B.z₂)) / w₀.2.1) /
        (Xa w₀ + w₀.1 * ((w₀.2.2 - B.z₂ * w₀.2.1) / (B.z₁ - B.z₂)) / w₀.2.1) ≠ 0 := by
      dsimp [w₀]; rw [zero_mul, zero_div, add_zero, add_zero, hXa_w0, hXb_w0]
      exact (div_pos hCb_pos hCa_pos).ne'
    dsimp only [yf] at *; fun_prop (disch := assumption)
  set F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun w ↦
    (w.2.1 + ((B.z₁ - B.z₂) * (Xa w / B.z₁ - Xb w / B.z₁) +
        B.z₂ * w.1 * (φamf w - φbmf w)) / (B.z₂ * (G.cumInvArea G.b - G.cumInvArea G.a)),
      φamf w - φbmf w - w.2.2 * yf w)
  have hF_cd : ContDiffAt ℝ ⊤ F w₀ := by dsimp only [F]; fun_prop
  have hF0_eq : (fun p : ℝ × ℝ ↦ F (0, p)) =ᶠ[𝓝 w₀.2] fun p : ℝ × ℝ ↦
      ((G.cumInvArea 1 / (G.cumInvArea G.b - G.cumInvArea G.a)) * (p.1 - unchargedFlux₀ G B),
        B.V + ((Real.log B.L - Real.log B.R) / (B.z₁ * B.z₂)) * (p.2 * p.1⁻¹)) := by
    have htMa : Filter.Tendsto (fun p : ℝ × ℝ ↦ leftOuterStrength G B p.1) (𝓝 w₀.2)
        (𝓝 ((1 - G.alpha) * B.L + G.alpha * B.R)) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ leftOuterStrength G B p.1) := by
        dsimp [leftOuterStrength]; fun_prop
      simpa [w₀, hMa_T0] using (hc.continuousAt (x := w₀.2)).tendsto
    have htMb : Filter.Tendsto (fun p : ℝ × ℝ ↦ rightOuterStrength G B p.1) (𝓝 w₀.2)
        (𝓝 ((1 - G.beta) * B.L + G.beta * B.R)) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ rightOuterStrength G B p.1) := by
        dsimp [rightOuterStrength]; fun_prop
      simpa [w₀, hMb_T0] using (hc.continuousAt (x := w₀.2)).tendsto
    filter_upwards [htMa.eventually hXa_M0, htMb.eventually hXb_M0,
      htMa.eventually (lt_mem_nhds hCa_pos), htMb.eventually (lt_mem_nhds hCb_pos),
      continuous_fst.continuousAt.eventually_ne hT₀_ne] with p hpXa hpXb hpMa hpMb hpT
    have hXa_p : Xa (0, p) = leftOuterStrength G B p.1 := hpXa
    have hXb_p : Xb (0, p) = rightOuterStrength G B p.1 := hpXb
    ext
    · dsimp only [F]; rw [hXa_p, hXb_p]; simp only [mul_zero, zero_mul, add_zero]
      dsimp only [leftOuterStrength, rightOuterStrength, unchargedFlux₀]
      field_simp [hz₁_ne, hz₂_ne, hdiff_ne, hHba_pos.ne', hH1_pos.ne']; ring
    · dsimp only [F, φamf, φbmf, leftOuterPot, rightOuterPot, yf]; rw [hXa_p, hXb_p]
      simp only [add_zero, zero_mul, zero_div, div_self hpMa.ne', div_self hpMb.ne',
        Real.log_one, mul_zero]
      rw [Real.log_div hpMb.ne' hpMa.ne', div_eq_mul_inv p.2 p.1]
      field_simp [hz₁_ne, hz₂_ne, hpT]; ring
  have hF_w0 : F w₀ = (0, 0) := by
    rw [show F w₀ = (fun p ↦ F (0, p)) w₀.2 from rfl, hF0_eq.self_of_nhds]
    ext; · simp [w₀]
    · dsimp only [w₀, unchargedCurrent₀, unchargedFlux₀]
      field_simp [hz₁_ne, hz₂_ne, hdiff_ne, sub_ne_zero.mpr hLR, hH1_pos.ne', hlogLR_ne]; ring
  have hF_inv : (fderiv ℝ F w₀ ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    set a_diag := G.cumInvArea 1 / (G.cumInvArea G.b - G.cumInvArea G.a)
    set c_rat := (Real.log B.L - Real.log B.R) / (B.z₁ * B.z₂)
    have hd1 := (hF_cd.differentiableAt htop).hasFDerivAt.comp w₀.2
      (hasFDerivAt_prodMk_right 0 w₀.2)
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ a_diag * (p.1 - unchargedFlux₀ G B))
        (a_diag • ContinuousLinearMap.fst ℝ ℝ ℝ) w₀.2 := by
      simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w₀.2)).sub_const _).const_mul
        a_diag
    have hmul_p := hasFDerivAt_snd.mul ((hasDerivAt_inv hT₀_ne).comp_hasFDerivAt w₀.2
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w₀.2)))
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ B.V + c_rat * (p.2 * p.1⁻¹))
        ((c_rat * unchargedCurrent₀ G B * -(unchargedFlux₀ G B ^ 2)⁻¹) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (c_rat * (unchargedFlux₀ G B)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) w₀.2 := by
      refine ((hmul_p.const_mul c_rat).const_add B.V).congr_fderiv ?_
      ext; (· simp [w₀]; ring); (· simp [w₀])
    rw [hd1.unique ((hf1.prodMk hf2).congr_of_eventuallyEq hF0_eq)]
    exact isInvertible_lowerTriangular (div_ne_zero hH1_pos.ne' hHba_pos.ne')
      (mul_ne_zero (div_ne_zero hlogLR_ne (mul_ne_zero hz₁_ne hz₂_ne)) (inv_ne_zero hT₀_ne))
  refine ⟨hXa_w_cd, hXb_w_cd, hφamf_cd, hφbmf_cd, hyf_cd,
    hF_cd.implicitFunction htop hF_inv, hF_cd.implicitFunction_apply_self htop hF_inv,
    hF_cd.contDiffAt_implicitFunction htop hF_inv, ?_⟩
  filter_upwards [hF_cd.eventually_apply_implicitFunction htop hF_inv] with q hq
  rw [hF_w0] at hq; exact ⟨congr_arg Prod.fst hq, congr_arg Prod.snd hq⟩

private lemma unchargedTransit_pos {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    0 < (G.cumInvArea 1 / ((B.z₁ - B.z₂) * (B.L - B.R))) *
      Real.log (((1 - G.alpha) * B.L + G.alpha * B.R) / ((1 - G.beta) * B.L + G.beta * B.R)) := by
  set Ca := (1 - G.alpha) * B.L + G.alpha * B.R
  set Cb := (1 - G.beta) * B.L + G.beta * B.R
  have hCa := add_pos (mul_pos (G.one_sub_alpha_pos hG) hB.L_pos)
    (mul_pos (G.alpha_pos hG) hB.R_pos)
  have hCb := add_pos (mul_pos (G.one_sub_beta_pos hG) hB.L_pos) (mul_pos (G.beta_pos hG) hB.R_pos)
  have hsub : Ca - Cb = (G.beta - G.alpha) * (B.L - B.R) := by dsimp [Ca, Cb]; ring
  have hβα := G.beta_sub_alpha_pos hG; have hH1 := G.cumInvArea_one_pos hG
  have hz := B.z₁_sub_z₂_pos hB
  rcases lt_or_gt_of_ne hLR with hlt | hgt
  · have hLR_neg := sub_neg.mpr hlt
    exact mul_pos_of_neg_of_neg
      (div_neg_of_pos_of_neg hH1 (mul_neg_of_pos_of_neg hz hLR_neg))
      (Real.log_neg (div_pos hCa hCb)
        ((div_lt_one hCb).mpr (by linarith [mul_neg_of_pos_of_neg hβα hLR_neg])))
  · have hLR_pos := sub_pos.mpr hgt
    exact mul_pos (div_pos hH1 (mul_pos hz hLR_pos))
      (Real.log_pos ((one_lt_div hCb).mpr (by linarith [mul_pos hβα hLR_pos])))

/-- Existence of a real-analytic (`ContDiffAt ℝ ⊤`) perturbed governing solution germ `u` around
`Q₀ = 0` together with its quadratic expansion states `(u₀, u₁, u₂)` for any regular channel
geometry `G` and any physical two-species bath `B` with distinct bath strengths `B.L ≠ B.R` (and
arbitrary applied voltage `B.V`). -/
theorem exists_smooth_governingSolution_germ {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    ∃ (u : ℝ → GoverningState) (u₀ u₁ u₂ : GoverningState),
      (∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀)) ∧
        HasGoverningExpansion u u₀ u₁ u₂ ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).φa) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).φb) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).φam) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).φbm) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₁a) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₂a) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₁b) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).c₂b) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).y) 0 ∧ ContDiffAt ℝ ⊤ (fun q ↦ (u q).J₁) 0 ∧
        ContDiffAt ℝ ⊤ (fun q ↦ (u q).J₂) 0 := by
  have hz₁_ne := hB.z₁_pos.ne'; have hz₂_ne := hB.z₂_neg.ne
  have hdiff_ne := (B.z₁_sub_z₂_pos hB).ne'; have hH1_pos := G.cumInvArea_one_pos hG
  let Ca := (1 - G.alpha) * B.L + G.alpha * B.R
  let Cb := (1 - G.beta) * B.L + G.beta * B.R
  have hCa_pos := add_pos (mul_pos (G.one_sub_alpha_pos hG) hB.L_pos)
    (mul_pos (G.alpha_pos hG) hB.R_pos)
  have hCb_pos := add_pos (mul_pos (G.one_sub_beta_pos hG) hB.L_pos)
    (mul_pos (G.beta_pos hG) hB.R_pos)
  obtain ⟨Xa_imp, hXa0, hXa_cd, hXa_M0, hXa_spec⟩ :=
    exists_smooth_interface_X hB.z₂_neg hB.z₁_pos hCa_pos
  obtain ⟨Xb_imp, hXb0, hXb_cd, hXb_M0, hXb_spec⟩ :=
    exists_smooth_interface_X hB.z₂_neg hB.z₁_pos hCb_pos
  obtain ⟨hXa_w_cd, hXb_w_cd, hφamf_cd, hφbmf_cd, hyf_cd, TI, hTI0, hTI_cd, hTI_eq⟩ :=
    exists_smooth_flux_current_germ hG hB hLR hXa0 hXa_cd hXa_M0 hXb0 hXb_cd hXb_M0
  have hT₀_ne := unchargedFlux₀_ne_zero hG hB hLR
  have hMa_T0 := leftOuterStrength_zero hG hB; have hMb_T0 := rightOuterStrength_zero hG hB
  let J₁f := fun p : ℝ × ℝ ↦ (p.2 - B.z₂ * p.1) / (B.z₁ - B.z₂)
  let J₂f := fun p : ℝ × ℝ ↦ (B.z₁ * p.1 - p.2) / (B.z₁ - B.z₂)
  set Xa : ℝ × (ℝ × ℝ) → ℝ := fun w ↦ Xa_imp (leftOuterStrength G B w.2.1, w.1)
  set Xb : ℝ × (ℝ × ℝ) → ℝ := fun w ↦ Xb_imp (rightOuterStrength G B w.2.1, w.1)
  set φamf : ℝ × (ℝ × ℝ) → ℝ := fun w ↦ leftOuterPot G B w.2 +
    (1 / (B.z₁ - B.z₂)) * Real.log ((Xa w + w.1) / Xa w)
  set φbmf : ℝ × (ℝ × ℝ) → ℝ := fun w ↦ rightOuterPot G B w.2 +
    (1 / (B.z₁ - B.z₂)) * Real.log ((Xb w + w.1) / Xb w)
  set yf : ℝ × (ℝ × ℝ) → ℝ := fun w ↦ (1 / (B.z₁ * B.z₂ * w.2.1)) *
    Real.log ((Xb w + w.1 * J₁f w.2 / w.2.1) / (Xa w + w.1 * J₁f w.2 / w.2.1))
  set wq : ℝ → ℝ × (ℝ × ℝ) := fun q ↦ (q, TI q)
  have hwq0 : wq 0 = (0, (unchargedFlux₀ G B, unchargedCurrent₀ G B)) := by dsimp [wq]; rw [hTI0]
  have hwq_cd : ContDiffAt ℝ ⊤ wq 0 := contDiffAt_id.prodMk hTI_cd
  have hXa_w0 : Xa (wq 0) = Ca := by rw [hwq0]; dsimp [Xa]; rw [hMa_T0, hXa0]
  have hXb_w0 : Xb (wq 0) = Cb := by rw [hwq0]; dsimp [Xb]; rw [hMb_T0, hXb0]
  have hXaq_cd : ContDiffAt ℝ ⊤ (fun q ↦ Xa (wq q)) 0 :=
    ContDiffAt.comp (g := Xa) 0 (by rw [hwq0]; exact hXa_w_cd) hwq_cd
  have hXbq_cd : ContDiffAt ℝ ⊤ (fun q ↦ Xb (wq q)) 0 :=
    ContDiffAt.comp (g := Xb) 0 (by rw [hwq0]; exact hXb_w_cd) hwq_cd
  obtain ⟨hΔaq_cd, hc₁a_cd, hc₂a_cd⟩ :=
    contDiffAt_interface_triple (z₁ := B.z₁) (z₂ := B.z₂) hXaq_cd (hXa_w0.symm ▸ hCa_pos.ne')
  obtain ⟨hΔbq_cd, hc₁b_cd, hc₂b_cd⟩ :=
    contDiffAt_interface_triple (z₁ := B.z₁) (z₂ := B.z₂) hXbq_cd (hXb_w0.symm ▸ hCb_pos.ne')
  set Δaq : ℝ → ℝ := fun q ↦ interfacePotentialJump B.z₁ B.z₂ (q / Xa (wq q))
  set Δbq : ℝ → ℝ := fun q ↦ interfacePotentialJump B.z₁ B.z₂ (q / Xb (wq q))
  let u : ℝ → GoverningState := fun q ↦
    { φa := φamf (wq q) + Δaq q, φb := φbmf (wq q) + Δbq q
      φam := φamf (wq q), φbm := φbmf (wq q)
      c₁a := (Xa (wq q) / B.z₁) * Real.exp (-B.z₁ * Δaq q)
      c₂a := ((Xa (wq q) + q) / (-B.z₂)) * Real.exp (-B.z₂ * Δaq q)
      c₁b := (Xb (wq q) / B.z₁) * Real.exp (-B.z₁ * Δbq q)
      c₂b := ((Xb (wq q) + q) / (-B.z₂)) * Real.exp (-B.z₂ * Δbq q)
      y := yf (wq q), J₁ := J₁f (TI q), J₂ := J₂f (TI q) }
  have hφam_cd : ContDiffAt ℝ ⊤ (fun q ↦ (u q).φam) 0 :=
    ContDiffAt.comp (g := φamf) 0 (by rw [hwq0]; exact hφamf_cd) hwq_cd
  have hφbm_cd : ContDiffAt ℝ ⊤ (fun q ↦ (u q).φbm) 0 :=
    ContDiffAt.comp (g := φbmf) 0 (by rw [hwq0]; exact hφbmf_cd) hwq_cd
  have hφa_cd := hφam_cd.add hΔaq_cd; have hφb_cd := hφbm_cd.add hΔbq_cd
  have hy_cd : ContDiffAt ℝ ⊤ (fun q ↦ (u q).y) 0 :=
    ContDiffAt.comp (g := yf) 0 (by rw [hwq0]; exact hyf_cd) hwq_cd
  have hJ₁_cd : ContDiffAt ℝ ⊤ (fun q ↦ (u q).J₁) 0 := by
    change ContDiffAt ℝ ⊤ (fun q ↦ J₁f (TI q)) 0; dsimp only [J₁f]; fun_prop
  have hJ₂_cd : ContDiffAt ℝ ⊤ (fun q ↦ (u q).J₂) 0 := by
    change ContDiffAt ℝ ⊤ (fun q ↦ J₂f (TI q)) 0; dsimp only [J₂f]; fun_prop
  have hy0_pos : 0 < (u 0).y := by
    have hy0_eq : (u 0).y =
        (G.cumInvArea 1 / ((B.z₁ - B.z₂) * (B.L - B.R))) * Real.log (Ca / Cb) := by
      change yf (wq 0) = _; dsimp only [yf]
      rw [hXa_w0, hXb_w0, show (wq 0).1 = 0 from rfl,
        show (wq 0).2.1 = unchargedFlux₀ G B by rw [hwq0], zero_mul, zero_div, add_zero, add_zero,
        show Real.log (Cb / Ca) = -Real.log (Ca / Cb) by
          rw [show Cb / Ca = (Ca / Cb)⁻¹ by rw [inv_div], Real.log_inv]]
      dsimp only [unchargedFlux₀]
      field_simp [hz₁_ne, hz₂_ne, hdiff_ne, sub_ne_zero.mpr hLR, hH1_pos.ne']
    rw [hy0_eq]; exact unchargedTransit_pos hG hB hLR
  have ht_Ma_q : Filter.Tendsto (fun q : ℝ ↦ (leftOuterStrength G B (TI q).1, q))
      (𝓝 0) (𝓝 (Ca, 0)) := by
    have hc : ContinuousAt (fun q : ℝ ↦ (leftOuterStrength G B (TI q).1, q)) 0 := by
      dsimp [leftOuterStrength]; fun_prop
    have h := hc.tendsto; rwa [hTI0, hMa_T0] at h
  have ht_Mb_q : Filter.Tendsto (fun q : ℝ ↦ (rightOuterStrength G B (TI q).1, q))
      (𝓝 0) (𝓝 (Cb, 0)) := by
    have hc : ContinuousAt (fun q : ℝ ↦ (rightOuterStrength G B (TI q).1, q)) 0 := by
      dsimp [rightOuterStrength]; fun_prop
    have h := hc.tendsto; rwa [hTI0, hMb_T0] at h
  have hsh_cd : ContDiffAt ℝ ⊤ (fun q : ℝ ↦ q * J₁f (TI q) / (TI q).1) 0 :=
    (contDiffAt_id.mul hJ₁_cd).div hTI_cd.fst (by rw [hTI0]; exact hT₀_ne)
  have hu_sol : ∀ᶠ Q₀ in 𝓝 0, IsGoverningSolution G B Q₀ (u Q₀) := by
    filter_upwards [ht_Ma_q.eventually hXa_spec, ht_Mb_q.eventually hXb_spec,
      ht_Ma_q.eventually (continuous_fst.continuousAt.eventually (lt_mem_nhds hCa_pos)),
      ht_Mb_q.eventually (continuous_fst.continuousAt.eventually (lt_mem_nhds hCb_pos)),
      hTI_cd.fst.continuousAt.eventually_ne (by rw [hTI0]; exact hT₀_ne),
      hy_cd.continuousAt.eventually (lt_mem_nhds hy0_pos),
      (hXaq_cd.add hsh_cd).continuousAt.eventually (lt_mem_nhds
        (by dsimp; rw [zero_mul, zero_div, add_zero, hXa_w0]; exact hCa_pos)),
      (hXbq_cd.add hsh_cd).continuousAt.eventually (lt_mem_nhds
        (by dsimp; rw [zero_mul, zero_div, add_zero, hXb_w0]; exact hCb_pos)), hTI_eq]
      with q hXaq_s hXbq_s hMaq_pos hMbq_pos hTq_ne hyq_pos hXaq_sh hXbq_sh ⟨hF1_q, hF2_q⟩
    obtain ⟨hc₁a_p, hc₂a_p, heq1_a, hc₁al_q, hc₂al_q, heq3_a, hφal_q, hc₁am_q⟩ :=
      interface_algebraic_relations (φ_out := leftOuterPot G B (TI q)) hB.z₂_neg hB.z₁_pos
        hXaq_s.1 hXaq_s.2.1 hXaq_s.2.2
    obtain ⟨hc₁b_p, hc₂b_p, heq1_b, hc₁br_q, hc₂br_q, heq3_b, hφbr_q, hc₁bm_q⟩ :=
      interface_algebraic_relations (φ_out := rightOuterPot G B (TI q)) hB.z₂_neg hB.z₁_pos
        hXbq_s.1 hXbq_s.2.1 hXbq_s.2.2
    have huc₁al : (u q).c₁al B.z₁ B.z₂ = leftOuterStrength G B (TI q).1 / B.z₁ :=
      (u q).c₁al_def _ _ ▸ hc₁al_q
    have huc₂al : (u q).c₂al B.z₁ B.z₂ = -leftOuterStrength G B (TI q).1 / B.z₂ :=
      (u q).c₂al_def _ _ ▸ hc₂al_q
    have huc₁br : (u q).c₁br B.z₁ B.z₂ = rightOuterStrength G B (TI q).1 / B.z₁ :=
      (u q).c₁br_def _ _ ▸ hc₁br_q
    have huc₂br : (u q).c₂br B.z₁ B.z₂ = -rightOuterStrength G B (TI q).1 / B.z₂ :=
      (u q).c₂br_def _ _ ▸ hc₂br_q
    have huφal : (u q).φal B.z₁ B.z₂ = leftOuterPot G B (TI q) := (u q).φal_def _ _ ▸ hφal_q
    have huφbr : (u q).φbr B.z₁ B.z₂ = rightOuterPot G B (TI q) := (u q).φbr_def _ _ ▸ hφbr_q
    have huc₁am : (u q).c₁am B.z₁ = Xa (wq q) / B.z₁ := (u q).c₁am_def _ ▸ hc₁am_q
    have huc₁bm : (u q).c₁bm B.z₁ = Xb (wq q) / B.z₁ := (u q).c₁bm_def _ ▸ hc₁bm_q
    obtain ⟨hlog1L, hlog2L, hJ₁_L, hJ₂_L⟩ := outer_flux_pair_identities
      (Lc := B.L) (H := G.cumInvArea G.a) (M := leftOuterStrength G B (TI q).1)
      (T := (TI q).1) (I := (TI q).2) (φout := leftOuterPot G B (TI q) - B.V)
      hB.z₂_neg hB.z₁_pos (G.cumInvArea_a_pos hG) hB.L_pos hMaq_pos hTq_ne
      (by dsimp [leftOuterStrength]; ring) (by dsimp [leftOuterPot]; ring)
    obtain ⟨hlog1R, hlog2R, hJ₁_R, hJ₂_R⟩ := outer_flux_pair_identities
      (Lc := rightOuterStrength G B (TI q).1) (H := G.cumInvArea 1 - G.cumInvArea G.b) (M := B.R)
      (T := (TI q).1) (I := (TI q).2) (φout := -rightOuterPot G B (TI q))
      hB.z₂_neg hB.z₁_pos (sub_pos.mpr (G.cumInvArea_b_lt_one hG)) hMbq_pos hB.R_pos hTq_ne
      (by dsimp [rightOuterStrength]; ring) (by dsimp [rightOuterPot]; ring)
    have hJsum_q : (u q).J₁ + (u q).J₂ = (TI q).1 := by
      change J₁f (TI q) + J₂f (TI q) = (TI q).1; dsimp [J₁f, J₂f]; field_simp [hdiff_ne]; ring
    have hI_q : B.z₁ * (u q).J₁ + B.z₂ * (u q).J₂ = (TI q).2 := by
      change B.z₁ * J₁f (TI q) + B.z₂ * J₂f (TI q) = (TI q).2
      dsimp [J₁f, J₂f]; field_simp [hdiff_ne]; ring
    rw [isGoverningSolution_def]
    refine ⟨hc₁a_p, hc₂a_p, hc₁b_p, hc₂b_p, hyq_pos,
      by rwa [B.c₁L_def, huc₁al], by rwa [B.c₁R_def, huc₁br],
      by rwa [B.c₂L_def, huc₂al], by rwa [B.c₂R_def, huc₂br], hJsum_q ▸ hTq_ne,
      heq1_a, heq1_b, huc₁al ▸ heq3_a, huc₁br ▸ heq3_b,
      by rw [B.c₁L_def, huc₁al, B.φL_eq, huφal]; convert hJ₁_L using 3; ring,
      by rw [B.c₁R_def, huc₁br, B.φR_eq, huφbr]; convert hJ₁_R using 3; ring,
      by rw [B.c₂L_def, huc₂al, B.φL_eq, huφal]; convert hJ₂_L using 3; ring,
      by rw [B.c₂R_def, huc₂br, B.φR_eq, huφbr]; convert hJ₂_R using 3; ring, ?_, ?_, ?_⟩
    · rw [hI_q]; change φbmf (wq q) = φamf (wq q) - (TI q).2 * yf (wq q); linarith
    · rw [huc₁bm, huc₁am, hJsum_q]
      set S := q * J₁f (TI q) / (TI q).1
      have hXaS_pos : 0 < Xa (wq q) + S := hXaq_sh
      have hXbS_pos : 0 < Xb (wq q) + S := hXbq_sh
      have hexp_y : Real.exp (B.z₁ * B.z₂ * (TI q).1 * (u q).y) =
          (Xb (wq q) + S) / (Xa (wq q) + S) := by
        change Real.exp (B.z₁ * B.z₂ * (TI q).1 *
          ((1 / (B.z₁ * B.z₂ * (TI q).1)) * Real.log ((Xb (wq q) + S) / (Xa (wq q) + S)))) = _
        rw [show B.z₁ * B.z₂ * (TI q).1 *
            ((1 / (B.z₁ * B.z₂ * (TI q).1)) * Real.log ((Xb (wq q) + S) / (Xa (wq q) + S))) =
            Real.log ((Xb (wq q) + S) / (Xa (wq q) + S)) by field_simp [hz₁_ne, hz₂_ne, hTq_ne],
          Real.exp_log (div_pos hXbS_pos hXaS_pos)]
      rw [hexp_y, show q * (u q).J₁ / (B.z₁ * (TI q).1) = S / B.z₁ by
        change q * J₁f (TI q) / (B.z₁ * (TI q).1) = (q * J₁f (TI q) / (TI q).1) / B.z₁; ring]
      field_simp [hz₁_ne, hXaS_pos.ne']; ring
    · rw [hJsum_q, huc₁am, huc₁bm]
      change (TI q).1 = -(((B.z₁ - B.z₂) * (Xa (wq q) / B.z₁ - Xb (wq q) / B.z₁) +
        B.z₂ * q * (φamf (wq q) - φbmf (wq q))) / (B.z₂ * (G.cumInvArea G.b - G.cumInvArea G.a)))
      linarith
  exact ⟨u, _, _, _, hu_sol,
    HasGoverningExpansion.of_contDiffAt
      (hφa_cd.of_le le_top) (hφb_cd.of_le le_top) (hφam_cd.of_le le_top) (hφbm_cd.of_le le_top)
      (hc₁a_cd.of_le le_top) (hc₂a_cd.of_le le_top) (hc₁b_cd.of_le le_top) (hc₂b_cd.of_le le_top)
      (hy_cd.of_le le_top) (hJ₁_cd.of_le le_top) (hJ₂_cd.of_le le_top),
    hφa_cd, hφb_cd, hφam_cd, hφbm_cd, hc₁a_cd, hc₂a_cd, hc₁b_cd, hc₂b_cd,
    hy_cd, hJ₁_cd, hJ₂_cd⟩

/-- Uncharged (`Q₀ = 0`) existence of a positive governing solution for any regular channel
geometry `G` and any physical two-species bath `B` with distinct bath strengths `B.L ≠ B.R` and
arbitrary applied voltage `B.V : ℝ`. -/
theorem exists_isGoverningSolution_zero_any_voltage {G : ChannelGeometry} {B : TwoSpeciesBoundary}
    (hG : G.IsRegular) (hB : B.IsPhysical) (hLR : B.L ≠ B.R) :
    ∃ u : GoverningState, IsGoverningSolution G B 0 u := by
  obtain ⟨u, _, _, _, hu_sol, _⟩ := exists_smooth_governingSolution_germ hG hB hLR
  exact ⟨u 0, hu_sol.self_of_nhds⟩

@[simp, grind =]
theorem hasQuadExpansion_iff {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} :
    HasQuadExpansion f a₀ a₁ a₂ ↔
      (fun q ↦ f q - (a₀ + a₁ * q + a₂ * q ^ 2)) =O[𝓝 0] (fun q ↦ q ^ 3) := by rfl

@[simp, grind =]
theorem hasPrimaryExpansion_iff {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState} :
    HasPrimaryExpansion u u₀ u₁ u₂ ↔
      HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa ∧
        HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb ∧
        HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a ∧
        HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a ∧
        HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b ∧
        HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b ∧
        HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y ∧
        HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ ∧
        HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂ := by rfl

@[simp, grind =]
theorem hasGoverningExpansion_iff {u : ℝ → GoverningState} {u₀ u₁ u₂ : GoverningState} :
    HasGoverningExpansion u u₀ u₁ u₂ ↔
      HasQuadExpansion (fun q ↦ (u q).φa) u₀.φa u₁.φa u₂.φa ∧
        HasQuadExpansion (fun q ↦ (u q).φb) u₀.φb u₁.φb u₂.φb ∧
        HasQuadExpansion (fun q ↦ (u q).φam) u₀.φam u₁.φam u₂.φam ∧
        HasQuadExpansion (fun q ↦ (u q).φbm) u₀.φbm u₁.φbm u₂.φbm ∧
        HasQuadExpansion (fun q ↦ (u q).c₁a) u₀.c₁a u₁.c₁a u₂.c₁a ∧
        HasQuadExpansion (fun q ↦ (u q).c₂a) u₀.c₂a u₁.c₂a u₂.c₂a ∧
        HasQuadExpansion (fun q ↦ (u q).c₁b) u₀.c₁b u₁.c₁b u₂.c₁b ∧
        HasQuadExpansion (fun q ↦ (u q).c₂b) u₀.c₂b u₁.c₂b u₂.c₂b ∧
        HasQuadExpansion (fun q ↦ (u q).y) u₀.y u₁.y u₂.y ∧
        HasQuadExpansion (fun q ↦ (u q).J₁) u₀.J₁ u₁.J₁ u₂.J₁ ∧
        HasQuadExpansion (fun q ↦ (u q).J₂) u₀.J₂ u₁.J₂ u₂.J₂ := by rfl

end Papers.arxiv_2312_16872

end

end
