module

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import Papers.arxiv_2303_10061.NladDiffusion

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Bounded Shift and Second-Difference Operators for the NLAD Model

This module formalizes the bounded shift operators $B_{k,\pm}$, centered second-difference
operators $B_k$ ($k \in \{0, 1, 2\}$), and their operator exponentials on $X = L^1(-\infty, \infty)$
from Section 3.1 of Glenn Webb, *"The nonlocal advection diffusion equation and the two-slit
experiment in quantum mechanics"* (`arXiv:2303.10061v1`):

1. **Spatial shift and difference operators**:
   - $(B_{0,\pm} f)(x) = \beta_0 f(x \pm s)$,
   - $(B_{1,\pm} f)(x) = \beta_1 f(x \pm \frac{3s}{2b})$,
   - $(B_{2,\pm} f)(x) = \beta_2 f(x \pm \frac{5s}{2b})$,
   - $(B_k f)(x) = (B_{k,+} f)(x) - 2\beta_k f(x) + (B_{k,-} f)(x)$.
2. **Commutativity and exponential factorization**: all $B_{k,\pm}$ and $B_j$ pairwise commute
   and commute with the diffusion semigroup $T_\sigma(t)$, and each exponential factors as
   $$\exp(t B_k) = e^{-2\beta_k t} \exp(t B_{k,+}) \exp(t B_{k,-}).$$
3. **Positivity and vanishing higher-order integrals**: for $t \ge 0$ and $\beta_k \ge 0$,
   $\|\exp(t B_k)\| \le 1$ and $\exp(t B_k)$ preserves almost-everywhere nonnegativity;
   moreover $\int_{\mathbb{R}} (B_k^n f)(x)\,dx = 0$ for all $n \ge 1$, so
   $\int_{\mathbb{R}} (\exp(t B_k) f)(x)\,dx = \int_{\mathbb{R}} f(x)\,dx$.

## Main declarations

* `Papers.«arxiv-2303.10061».nladShiftOp`,
  `Papers.«arxiv-2303.10061».nladDiffOp`: general bounded shift and centered second-difference
  operators on $L^1(\mathbb{R})$.
* `Papers.«arxiv-2303.10061».nladShiftOp0Pos`,
  `Papers.«arxiv-2303.10061».nladShiftOp0Neg`,
  `Papers.«arxiv-2303.10061».nladShiftOp1Pos`,
  `Papers.«arxiv-2303.10061».nladShiftOp1Neg`,
  `Papers.«arxiv-2303.10061».nladShiftOp2Pos`,
  `Papers.«arxiv-2303.10061».nladShiftOp2Neg`,
  `Papers.«arxiv-2303.10061».nladDiffOp0`,
  `Papers.«arxiv-2303.10061».nladDiffOp1`,
  `Papers.«arxiv-2303.10061».nladDiffOp2`: the three-level NLAD shift and difference operators.
* `Papers.«arxiv-2303.10061».exp_smul_nladDiffOp`: exponential factorization
  $\exp(t B_k) = e^{-2\beta_k t}\exp(t B_{k,+})\exp(t B_{k,-})$.
* `Papers.«arxiv-2303.10061».integral_nladDiffOp_pow_eq_zero`,
  `Papers.«arxiv-2303.10061».integral_exp_smul_nladDiffOp`,
  `Papers.«arxiv-2303.10061».ae_nonneg_exp_smul_nladDiffOp`: vanishing higher-order integrals,
  mass conservation, and positivity preservation for $\exp(t B_k)$.
* `Papers.«arxiv-2303.10061».nladDiffusionSemigroup_commutesWith_nladShiftOp`,
  `Papers.«arxiv-2303.10061».nladDiffusionSemigroup_commutesWith_nladDiffOp`: commutation of the
  diffusion semigroup $T_\sigma(t)$ with all shift and difference operators.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 3.1, lines 279–293 (`B_{k,\pm}`, `B_k`, exponential factorization):
    `nladShiftOp`, `nladDiffOp`, `nladShiftOp0Pos`, `nladShiftOp0Neg`, `nladShiftOp1Pos`,
    `nladShiftOp1Neg`, `nladShiftOp2Pos`, `nladShiftOp2Neg`, `nladDiffOp0`, `nladDiffOp1`,
    `nladDiffOp2`, `exp_smul_nladDiffOp`.
  - Section 3.1, Proof of Theorem 3.1 (lines 317–350):
    `ae_nonneg_nladShiftOp_pow`, `ae_nonneg_exp_smul_nladShiftOp`,
    `ae_nonneg_exp_smul_nladDiffOp`, `integral_nladDiffOp_pow_eq_zero`,
    `integral_exp_smul_nladDiffOp`.
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal
open Filter Set ContinuousLinearMap MeasureTheory TauCeti TauCeti.Semigroups

namespace Papers.arxiv_2303_10061

/-! ### 1. General Shift and Centered Second-Difference Operators on `L¹(ℝ)` -/

/-- Bounded spatial shift operator `(nladShiftOp β h f)(x) = β * f(x + h)` on `L¹(ℝ)`. -/
def nladShiftOp (β h : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  β • (volume.translateLp (F := ℝ) 1 h).toContinuousLinearEquiv.toContinuousLinearMap

/-- Unfolding of `nladShiftOp`. -/
theorem nladShiftOp_def (β h : ℝ) :
    nladShiftOp β h =
      β • (volume.translateLp (F := ℝ) 1 h).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [nladShiftOp]

/-- Evaluation of `nladShiftOp β h` on `f : Lp ℝ 1 (volume : Measure ℝ)`. -/
@[simp, grind =]
theorem nladShiftOp_apply (β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp β h f = β • volume.translateLp 1 h f := by
  rw [nladShiftOp]; rfl

/-- Almost everywhere pointwise action of `nladShiftOp β h` on `L¹(ℝ)`. -/
theorem coeFn_nladShiftOp (β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp β h f =ᵐ[volume] fun x : ℝ ↦ β * f (x + h) := by
  rw [nladShiftOp_apply]
  refine (Lp.coeFn_smul β (volume.translateLp 1 h f)).trans ?_
  filter_upwards [Measure.coeFn_translateLp h f] with x hx
  simp only [Pi.smul_apply, smul_eq_mul, hx, Function.comp_apply]

/-- At shift `0` and rate `1`, `nladShiftOp 1 0` is the identity operator on `L¹(ℝ)`. -/
@[simp]
theorem nladShiftOp_one_zero :
    nladShiftOp 1 0 = ContinuousLinearMap.id ℝ (Lp ℝ 1 (volume : Measure ℝ)) := by
  ext f : 1; simp

/-- Composition of two shift operators multiplies their rates and adds their shifts. -/
theorem nladShiftOp_comp_nladShiftOp (β₁ h₁ β₂ h₂ : ℝ) :
    (nladShiftOp β₁ h₁).comp (nladShiftOp β₂ h₂) = nladShiftOp (β₁ * β₂) (h₁ + h₂) := by
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply, nladShiftOp_apply, map_smul, smul_smul,
    Measure.translateLp_add, LinearIsometryEquiv.trans_apply, mul_comm β₁ β₂]

/-- Any two shift operators `nladShiftOp β₁ h₁` and `nladShiftOp β₂ h₂` on `L¹(ℝ)` commute. -/
theorem commute_nladShiftOp (β₁ h₁ β₂ h₂ : ℝ) :
    Commute (nladShiftOp β₁ h₁) (nladShiftOp β₂ h₂) := by
  change (nladShiftOp β₁ h₁).comp (nladShiftOp β₂ h₂) =
    (nladShiftOp β₂ h₂).comp (nladShiftOp β₁ h₁)
  rw [nladShiftOp_comp_nladShiftOp, nladShiftOp_comp_nladShiftOp,
    mul_comm β₁ β₂, add_comm h₁ h₂]

/-- Iterated powers of `nladShiftOp β h` satisfy
`(nladShiftOp β h) ^ n = nladShiftOp (β ^ n) (n * h)`. -/
theorem nladShiftOp_pow (β h : ℝ) (n : ℕ) :
    (nladShiftOp β h) ^ n = nladShiftOp (β ^ n) ((n : ℝ) * h) := by
  induction n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, nladShiftOp_one_zero,
        ContinuousLinearMap.one_def]
  | succ m ih =>
      rw [pow_succ', ih, ContinuousLinearMap.mul_def, nladShiftOp_comp_nladShiftOp,
        pow_succ', Nat.cast_add, Nat.cast_one]
      ring_nf

/-- Almost everywhere pointwise action of the `n`-th power `(nladShiftOp β h) ^ n`:
`(((nladShiftOp β h) ^ n) f)(x) = β ^ n * f(x + n * h)`. -/
theorem coeFn_nladShiftOp_pow (β h : ℝ) (n : ℕ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ((nladShiftOp β h) ^ n) f =ᵐ[volume] fun x : ℝ ↦ β ^ n * f (x + (n : ℝ) * h) := by
  rw [nladShiftOp_pow]
  exact coeFn_nladShiftOp (β ^ n) ((n : ℝ) * h) f

/-- Total integral of `nladShiftOp β h f` over `ℝ`. -/
theorem l1IntegralCLM_nladShiftOp (β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    l1IntegralCLM (nladShiftOp β h f) = β * l1IntegralCLM f := by
  rw [nladShiftOp_apply, map_smul, l1IntegralCLM_translateLp, smul_eq_mul]

/-- Norm of `nladShiftOp β h f` in `L¹(ℝ)`. -/
theorem norm_nladShiftOp_apply (β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ‖nladShiftOp β h f‖ = |β| * ‖f‖ := by
  rw [nladShiftOp_apply, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]

/-- Operator norm bound `‖nladShiftOp β h‖ ≤ |β|`. -/
theorem norm_nladShiftOp_le (β h : ℝ) :
    ‖nladShiftOp β h‖ ≤ |β| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg β) fun f ↦
    (norm_nladShiftOp_apply β h f).le

/-- Positivity preservation of `nladShiftOp β h` for `0 ≤ β`. -/
theorem ae_nonneg_nladShiftOp {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] nladShiftOp β h f := by
  rw [ae_nonneg_Lp_one_iff_norm_eq_integral] at hf ⊢
  rw [norm_nladShiftOp_apply, abs_of_nonneg hβ, ← l1IntegralCLM_apply,
    l1IntegralCLM_nladShiftOp, l1IntegralCLM_apply, hf]

/-- Positivity preservation of all powers `(nladShiftOp β h) ^ n` for `0 ≤ β`. -/
theorem ae_nonneg_nladShiftOp_pow {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (n : ℕ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] ((nladShiftOp β h) ^ n) f := by
  rw [nladShiftOp_pow]
  exact ae_nonneg_nladShiftOp (pow_nonneg hβ n) ((n : ℝ) * h) hf

/-- Operator norm bound `‖exp (t • nladShiftOp β h)‖ ≤ exp (β * t)` for `0 ≤ t` and `0 ≤ β`. -/
theorem norm_exp_smul_nladShiftOp_le {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 ≤ β) (h : ℝ) :
    ‖NormedSpace.exp (t • nladShiftOp β h)‖ ≤ Real.exp (β * t) := by
  refine (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le (nladShiftOp β h) t).trans ?_
  rw [Real.exp_le_exp, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right ((norm_nladShiftOp_le β h).trans_eq (abs_of_nonneg hβ)) ht

/-- Positivity preservation of the exponential `exp (t • nladShiftOp β h)` on `L¹(ℝ)` for
`0 ≤ t` and `0 ≤ β`. -/
theorem ae_nonneg_exp_smul_nladShiftOp {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 ≤ β) (h : ℝ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] NormedSpace.exp (t • nladShiftOp β h) f := by
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • ((t • nladShiftOp β h) ^ n)) f)
      (NormedSpace.exp (t • nladShiftOp β h) f) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • nladShiftOp β h)).mapL
      (ContinuousLinearMap.apply ℝ _ f)
  have hterm (n : ℕ) : 0 ≤ᵐ[volume] (((n.factorial : ℝ)⁻¹ • ((t • nladShiftOp β h) ^ n)) f) := by
    rw [smul_apply, smul_pow, smul_apply]
    exact ae_nonneg_smul_Lp_one (by positivity)
      (ae_nonneg_smul_Lp_one (pow_nonneg ht n) (ae_nonneg_nladShiftOp_pow hβ h n hf))
  have hpartial (N : Finset ℕ) :
      0 ≤ᵐ[volume] ∑ n ∈ N, (((n.factorial : ℝ)⁻¹ • ((t • nladShiftOp β h) ^ n)) f) := by
    induction N using Finset.cons_induction with
    | empty =>
        rw [Finset.sum_empty, ae_nonneg_Lp_one_iff_norm_eq_integral, ← l1IntegralCLM_apply,
          map_zero, norm_zero]
    | cons a s has ih =>
        rw [Finset.sum_cons]
        exact ae_nonneg_add_Lp_one (hterm a) ih
  exact isClosed_ae_nonneg_Lp_one.mem_of_tendsto hsum (Eventually.of_forall hpartial)

/-- Bounded centered second-difference operator
`(nladDiffOp β h f)(x) = β * (f(x + h) - 2 * f(x) + f(x - h))` on `L¹(ℝ)`. -/
def nladDiffOp (β h : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladShiftOp β h - (2 * β) • ContinuousLinearMap.id ℝ _ + nladShiftOp β (-h)

/-- Unfolding of `nladDiffOp`. -/
theorem nladDiffOp_def (β h : ℝ) :
    nladDiffOp β h =
      nladShiftOp β h - (2 * β) • ContinuousLinearMap.id ℝ _ + nladShiftOp β (-h) := by
  rw [nladDiffOp]

/-- Pointwise evaluation of `nladDiffOp β h` on `f : Lp ℝ 1 (volume : Measure ℝ)`. -/
@[simp, grind =]
theorem nladDiffOp_apply (β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladDiffOp β h f =
      nladShiftOp β h f - (2 * β) • f + nladShiftOp β (-h) f := by
  rw [nladDiffOp, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply]

/-- Almost everywhere pointwise action of `nladDiffOp β h` on `L¹(ℝ)`. -/
theorem coeFn_nladDiffOp (β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladDiffOp β h f =ᵐ[volume] fun x : ℝ ↦ β * (f (x + h) - 2 * f x + f (x - h)) := by
  rw [nladDiffOp_apply]
  filter_upwards [Lp.coeFn_add (nladShiftOp β h f - (2 * β) • f) (nladShiftOp β (-h) f),
    Lp.coeFn_sub (nladShiftOp β h f) ((2 * β) • f),
    Lp.coeFn_smul (2 * β) f,
    coeFn_nladShiftOp β h f,
    coeFn_nladShiftOp β (-h) f] with x hadd hsub hsmul hpos hneg
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hpos, hneg,
    ← sub_eq_add_neg]
  ring

/-! ### 2. Three-Level NLAD Operators `B_{k,±}` and `B_k` -/

/-- The forward first-level shift operator `B_{0,+} = nladShiftOp β₀ s` on `L¹(ℝ)`. -/
def nladShiftOp0Pos (β₀ s : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladShiftOp β₀ s

/-- Unfolding of `nladShiftOp0Pos`. -/
theorem nladShiftOp0Pos_def (β₀ s : ℝ) :
    nladShiftOp0Pos β₀ s = nladShiftOp β₀ s := by rw [nladShiftOp0Pos]

/-- Evaluation of `nladShiftOp0Pos`. -/
@[simp, grind =]
theorem nladShiftOp0Pos_apply (β₀ s : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp0Pos β₀ s f = nladShiftOp β₀ s f := by rw [nladShiftOp0Pos]

/-- The backward first-level shift operator `B_{0,-} = nladShiftOp β₀ (-s)` on `L¹(ℝ)`. -/
def nladShiftOp0Neg (β₀ s : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladShiftOp β₀ (-s)

/-- Unfolding of `nladShiftOp0Neg`. -/
theorem nladShiftOp0Neg_def (β₀ s : ℝ) :
    nladShiftOp0Neg β₀ s = nladShiftOp β₀ (-s) := by rw [nladShiftOp0Neg]

/-- Evaluation of `nladShiftOp0Neg`. -/
@[simp, grind =]
theorem nladShiftOp0Neg_apply (β₀ s : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp0Neg β₀ s f = nladShiftOp β₀ (-s) f := by rw [nladShiftOp0Neg]

/-- The forward second-level shift operator `B_{1,+} = nladShiftOp β₁ (3 * s / (2 * b))`. -/
def nladShiftOp1Pos (β₁ s b : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladShiftOp β₁ (3 * s / (2 * b))

/-- Unfolding of `nladShiftOp1Pos`. -/
theorem nladShiftOp1Pos_def (β₁ s b : ℝ) :
    nladShiftOp1Pos β₁ s b = nladShiftOp β₁ (3 * s / (2 * b)) := by rw [nladShiftOp1Pos]

/-- Evaluation of `nladShiftOp1Pos`. -/
@[simp, grind =]
theorem nladShiftOp1Pos_apply (β₁ s b : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp1Pos β₁ s b f = nladShiftOp β₁ (3 * s / (2 * b)) f := by rw [nladShiftOp1Pos]

/-- The backward second-level shift operator `B_{1,-} = nladShiftOp β₁ (-(3 * s / (2 * b)))`. -/
def nladShiftOp1Neg (β₁ s b : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladShiftOp β₁ (-(3 * s / (2 * b)))

/-- Unfolding of `nladShiftOp1Neg`. -/
theorem nladShiftOp1Neg_def (β₁ s b : ℝ) :
    nladShiftOp1Neg β₁ s b = nladShiftOp β₁ (-(3 * s / (2 * b))) := by rw [nladShiftOp1Neg]

/-- Evaluation of `nladShiftOp1Neg`. -/
@[simp, grind =]
theorem nladShiftOp1Neg_apply (β₁ s b : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp1Neg β₁ s b f = nladShiftOp β₁ (-(3 * s / (2 * b))) f := by rw [nladShiftOp1Neg]

/-- The forward third-level shift operator `B_{2,+} = nladShiftOp β₂ (5 * s / (2 * b))`. -/
def nladShiftOp2Pos (β₂ s b : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladShiftOp β₂ (5 * s / (2 * b))

/-- Unfolding of `nladShiftOp2Pos`. -/
theorem nladShiftOp2Pos_def (β₂ s b : ℝ) :
    nladShiftOp2Pos β₂ s b = nladShiftOp β₂ (5 * s / (2 * b)) := by rw [nladShiftOp2Pos]

/-- Evaluation of `nladShiftOp2Pos`. -/
@[simp, grind =]
theorem nladShiftOp2Pos_apply (β₂ s b : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp2Pos β₂ s b f = nladShiftOp β₂ (5 * s / (2 * b)) f := by rw [nladShiftOp2Pos]

/-- The backward third-level shift operator `B_{2,-} = nladShiftOp β₂ (-(5 * s / (2 * b)))`. -/
def nladShiftOp2Neg (β₂ s b : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladShiftOp β₂ (-(5 * s / (2 * b)))

/-- Unfolding of `nladShiftOp2Neg`. -/
theorem nladShiftOp2Neg_def (β₂ s b : ℝ) :
    nladShiftOp2Neg β₂ s b = nladShiftOp β₂ (-(5 * s / (2 * b))) := by rw [nladShiftOp2Neg]

/-- Evaluation of `nladShiftOp2Neg`. -/
@[simp, grind =]
theorem nladShiftOp2Neg_apply (β₂ s b : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladShiftOp2Neg β₂ s b f = nladShiftOp β₂ (-(5 * s / (2 * b))) f := by rw [nladShiftOp2Neg]

/-- The first-level centered second-difference operator `B_0 = nladDiffOp β₀ s`. -/
def nladDiffOp0 (β₀ s : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladDiffOp β₀ s

/-- Unfolding of `nladDiffOp0`. -/
theorem nladDiffOp0_def (β₀ s : ℝ) :
    nladDiffOp0 β₀ s = nladDiffOp β₀ s := by rw [nladDiffOp0]

/-- Evaluation of `nladDiffOp0`. -/
@[simp, grind =]
theorem nladDiffOp0_apply (β₀ s : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladDiffOp0 β₀ s f = nladDiffOp β₀ s f := by rw [nladDiffOp0]

/-- The second-level centered second-difference operator
`B_1 = nladDiffOp β₁ (3 * s / (2 * b))`. -/
def nladDiffOp1 (β₁ s b : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladDiffOp β₁ (3 * s / (2 * b))

/-- Unfolding of `nladDiffOp1`. -/
theorem nladDiffOp1_def (β₁ s b : ℝ) :
    nladDiffOp1 β₁ s b = nladDiffOp β₁ (3 * s / (2 * b)) := by rw [nladDiffOp1]

/-- Evaluation of `nladDiffOp1`. -/
@[simp, grind =]
theorem nladDiffOp1_apply (β₁ s b : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladDiffOp1 β₁ s b f = nladDiffOp β₁ (3 * s / (2 * b)) f := by rw [nladDiffOp1]

/-- The third-level centered second-difference operator
`B_2 = nladDiffOp β₂ (5 * s / (2 * b))`. -/
def nladDiffOp2 (β₂ s b : ℝ) :
    Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
  nladDiffOp β₂ (5 * s / (2 * b))

/-- Unfolding of `nladDiffOp2`. -/
theorem nladDiffOp2_def (β₂ s b : ℝ) :
    nladDiffOp2 β₂ s b = nladDiffOp β₂ (5 * s / (2 * b)) := by rw [nladDiffOp2]

/-- Evaluation of `nladDiffOp2`. -/
@[simp, grind =]
theorem nladDiffOp2_apply (β₂ s b : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladDiffOp2 β₂ s b f = nladDiffOp β₂ (5 * s / (2 * b)) f := by rw [nladDiffOp2]

/-! ### 3. Commutativity, Exponential Factorization, and Integral Vanishing -/

/-- Every second-difference operator `nladDiffOp β₁ h₁` commutes with every shift operator
`nladShiftOp β₂ h₂`. -/
theorem commute_nladDiffOp_nladShiftOp (β₁ h₁ β₂ h₂ : ℝ) :
    Commute (nladDiffOp β₁ h₁) (nladShiftOp β₂ h₂) := by
  rw [nladDiffOp_def, ← ContinuousLinearMap.one_def]
  exact ((commute_nladShiftOp β₁ h₁ β₂ h₂).sub_left
    ((Commute.one_left _).smul_left (2 * β₁))).add_left
    (commute_nladShiftOp β₁ (-h₁) β₂ h₂)

/-- Any two second-difference operators `nladDiffOp β₁ h₁` and `nladDiffOp β₂ h₂` on `L¹(ℝ)`
commute. -/
theorem commute_nladDiffOp (β₁ h₁ β₂ h₂ : ℝ) :
    Commute (nladDiffOp β₁ h₁) (nladDiffOp β₂ h₂) := by
  rw [nladDiffOp_def β₂ h₂, ← ContinuousLinearMap.one_def]
  exact ((commute_nladDiffOp_nladShiftOp β₁ h₁ β₂ h₂).sub_right
    ((Commute.one_right _).smul_right (2 * β₂))).add_right
    (commute_nladDiffOp_nladShiftOp β₁ h₁ β₂ (-h₂))

/-- Exponential factorization of `nladDiffOp β h` into `exp (-2 * β * t)` and the product of the
forward and backward shift exponentials. -/
theorem exp_smul_nladDiffOp (t β h : ℝ) :
    NormedSpace.exp (t • nladDiffOp β h) =
      Real.exp (-2 * β * t) •
        (NormedSpace.exp (t • nladShiftOp β h) ∘L
          NormedSpace.exp (t • nladShiftOp β (-h))) := by
  let +nondep : NormedAlgebra ℚ (Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ)) :=
    .restrictScalars ℚ ℝ _
  have hdecomp : t • nladDiffOp β h =
      (t • nladShiftOp β h + t • nladShiftOp β (-h)) +
        (-2 * β * t) • (1 : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ)) := by
    rw [nladDiffOp_def, ← ContinuousLinearMap.one_def, smul_add, smul_sub, smul_smul]
    ext f : 1
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
    rw [show t * (2 * β) = 2 * β * t by ring, show -2 * β * t = -(2 * β * t) by ring, neg_smul]
    abel
  have hcomm1 : Commute (t • nladShiftOp β h) (t • nladShiftOp β (-h)) :=
    ((commute_nladShiftOp β h β (-h)).smul_left t).smul_right t
  have hcomm2 : Commute (t • nladShiftOp β h + t • nladShiftOp β (-h))
      ((-2 * β * t) • (1 : Lp ℝ 1 (volume : Measure ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure ℝ))) :=
    (Commute.one_right _).smul_right (-2 * β * t)
  rw [hdecomp, NormedSpace.exp_add_of_commute hcomm2, NormedSpace.exp_add_of_commute hcomm1,
    NormedSpace.exp_real_smul_one, mul_smul_comm, mul_one, ContinuousLinearMap.mul_def]

/-- Operator norm contraction bound `‖exp (t • nladDiffOp β h)‖ ≤ 1` for `0 ≤ t` and `0 ≤ β`. -/
theorem norm_exp_smul_nladDiffOp_le {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 ≤ β) (h : ℝ) :
    ‖NormedSpace.exp (t • nladDiffOp β h)‖ ≤ 1 := by
  rw [exp_smul_nladDiffOp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-2 * β * t) *
        ‖NormedSpace.exp (t • nladShiftOp β h) ∘L NormedSpace.exp (t • nladShiftOp β (-h))‖
      ≤ Real.exp (-2 * β * t) *
          (‖NormedSpace.exp (t • nladShiftOp β h)‖ *
            ‖NormedSpace.exp (t • nladShiftOp β (-h))‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (Real.exp_nonneg _)
    _ ≤ Real.exp (-2 * β * t) * (Real.exp (β * t) * Real.exp (β * t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_exp_smul_nladShiftOp_le ht hβ h)
            (norm_exp_smul_nladShiftOp_le ht hβ (-h)) (norm_nonneg _) (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ = 1 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show -2 * β * t + (β * t + β * t) = 0 by ring, Real.exp_zero]

/-- Positivity preservation of `exp (t • nladDiffOp β h)` on `L¹(ℝ)` for `0 ≤ t` and `0 ≤ β`. -/
theorem ae_nonneg_exp_smul_nladDiffOp {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 ≤ β) (h : ℝ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] NormedSpace.exp (t • nladDiffOp β h) f := by
  rw [exp_smul_nladDiffOp, smul_apply, ContinuousLinearMap.comp_apply]
  exact ae_nonneg_smul_Lp_one (Real.exp_nonneg _)
    (ae_nonneg_exp_smul_nladShiftOp ht hβ h (ae_nonneg_exp_smul_nladShiftOp ht hβ (-h) hf))

/-- The total integral of `nladDiffOp β h f` over `ℝ` vanishes for every `f ∈ L¹(ℝ)`. -/
theorem l1IntegralCLM_nladDiffOp (β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    l1IntegralCLM (nladDiffOp β h f) = 0 := by
  rw [nladDiffOp_apply, map_add, map_sub, map_smul, l1IntegralCLM_nladShiftOp,
    l1IntegralCLM_nladShiftOp, smul_eq_mul]
  ring

/-- For every `n ≥ 1` and `f ∈ L¹(ℝ)`, the total integral of `((nladDiffOp β h) ^ n) f` over `ℝ`
is zero. -/
theorem integral_nladDiffOp_pow_eq_zero (β h : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x : ℝ, (((nladDiffOp β h) ^ n) f) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, pow_succ', mul_apply_eq_comp, ← l1IntegralCLM_apply,
    l1IntegralCLM_nladDiffOp]

/-- Mass conservation for the exponential of a second-difference operator on `L¹(ℝ)`:
`∫ x : ℝ, (exp (t • nladDiffOp β h) f) x = ∫ x : ℝ, f x`. -/
@[simp]
theorem integral_exp_smul_nladDiffOp (t β h : ℝ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x : ℝ, (NormedSpace.exp (t • nladDiffOp β h) f) x = ∫ x : ℝ, f x := by
  rw [← l1IntegralCLM_apply, ← l1IntegralCLM_apply]
  have hsum : HasSum
      (fun n : ℕ ↦ l1IntegralCLM (((n.factorial : ℝ)⁻¹ • ((t • nladDiffOp β h) ^ n)) f))
      (l1IntegralCLM (NormedSpace.exp (t • nladDiffOp β h) f)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • nladDiffOp β h)).mapL
      (ContinuousLinearMap.apply ℝ _ f)).mapL l1IntegralCLM
  rw [← hsum.tsum_eq, tsum_eq_single 0]
  · simp
  · intro n hn
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [smul_apply, smul_pow, smul_apply, map_smul, map_smul, l1IntegralCLM_apply,
      integral_nladDiffOp_pow_eq_zero β h h1 f, smul_zero, smul_zero]

/-- The diffusion semigroup `nladDiffusionSemigroup σ` commutes with every shift operator
`nladShiftOp β h`. -/
theorem nladDiffusionSemigroup_commutesWith_nladShiftOp (σ : ℝ≥0) (β h : ℝ) :
    (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.CommutesWith (nladShiftOp β h) := by
  rw [StronglyContinuousSemigroup.commutesWith_iff]
  intro t
  ext f : 1
  change nladShiftOp β h (nladDiffusionSemigroup σ t f) =
    nladDiffusionSemigroup σ t (nladShiftOp β h f)
  rcases eq_or_ne (σ * t) 0 with h0 | hne
  · rw [nladDiffusionSemigroup_apply, h0, TauCeti.heatSemigroup_zero,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  · have hpos : 0 < ((σ * t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
    rw [nladDiffusionSemigroup_apply,
      TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hne f,
      TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hne (nladShiftOp β h f),
      ← (nladShiftOp β h).integral_comp_comm
        (TauCeti.integrable_smul_translateLp ENNReal.one_ne_top
          (TauCeti.integrable_heatKernel hpos) f)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [map_smul, nladShiftOp_apply, nladShiftOp_apply, map_smul,
      ← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.trans_apply,
      ← Measure.translateLp_add, ← Measure.translateLp_add, add_comm h (-y)]

/-- The diffusion semigroup `nladDiffusionSemigroup σ` commutes with every centered
second-difference operator `nladDiffOp β h`. -/
theorem nladDiffusionSemigroup_commutesWith_nladDiffOp (σ : ℝ≥0) (β h : ℝ) :
    (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.CommutesWith (nladDiffOp β h) := by
  rw [StronglyContinuousSemigroup.commutesWith_iff]
  intro t
  have h1 := (StronglyContinuousSemigroup.commutesWith_iff _ _).mp
    (nladDiffusionSemigroup_commutesWith_nladShiftOp σ β h) t
  have h2 := (StronglyContinuousSemigroup.commutesWith_iff _ _).mp
    (nladDiffusionSemigroup_commutesWith_nladShiftOp σ β (-h)) t
  ext f : 1
  simp only [ContinuousLinearMap.comp_apply, nladDiffOp_apply, map_add, map_sub, map_smul]
  have h1f := DFunLike.congr_fun h1 f
  have h2f := DFunLike.congr_fun h2 f
  simp only [ContinuousLinearMap.comp_apply] at h1f h2f
  rw [h1f, h2f]

end Papers.arxiv_2303_10061
