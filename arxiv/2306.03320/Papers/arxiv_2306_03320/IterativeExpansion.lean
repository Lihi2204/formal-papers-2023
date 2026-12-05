module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2306_03320.ConjugacyScheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-!
# Iterative Expansion and Taylor Cancellation for Phase Reduction

Formalization of the iterative inhomogeneities ${\bf G}_j$, explicit checks for $j = 1, 2$,
smoothness of ${\bf G}_j$ on the torus, and the order-$N$ Taylor-expansion cancellation theorem
from Section 2 of `arXiv:2306.03320v1` (proven under standard Lean axioms).

## Main declarations

* `iterInhomogeneity`: the $j$-th iterative inhomogeneity ${\bf G}_j$ defined via the $j$-th
  Taylor coefficient at $\varepsilon = 0$.
* `iterInhomogeneity_one`, `iterInhomogeneity_two`: explicit formulas for ${\bf G}_1$ and
  ${\bf G}_2$.
* `isSmoothOnTorus_iterInhomogeneity`: smoothness of ${\bf G}_j$ on `Torus2Pi m` when the vector
  field coefficients ${\bf F}_r$ ($r \le j$) and lower-order iterates $(e_r, {\bf f}_r)$
  ($r < j$) are smooth.
* `iteratedDeriv_conjugacyOp_truncated`, `linearizedConjugacyOp_add_eq_iteratedDeriv_conjugacyOp`,
  `conjugacyOp_truncated_isBigO`: the $j$-th Taylor coefficient of the truncated conjugacy residual
  $\mathfrak{C}(e_N(\varepsilon), {\bf f}_N(\varepsilon))$ and its $O(\varepsilon^{N+1})$
  cancellation.

## Source correspondence

* Equations `\eqref{iterativeeqns}`, `\eqref{Gjformula}`: `iterInhomogeneity`,
  `iterInhomogeneity_one`, `iterInhomogeneity_two`, `isSmoothOnTorus_iterInhomogeneity`.
* Equations `\eqref{formulalinearisationC}`, `\eqref{formulalinearisationCexplicit}` and the
  power-series substitution argument: `iteratedDeriv_conjugacyOp_truncated`,
  `linearizedConjugacyOp_add_eq_iteratedDeriv_conjugacyOp`, `conjugacyOp_truncated_isBigO`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2306_03320

/-! ### 1. Iterative inhomogeneities and explicit low-order formulas -/

/-- The $j$-th iterative inhomogeneity ${\bf G}_j$ defined by the $j$-th Taylor coefficient of
$({\bf F}_0 + \dots + \varepsilon^j {\bf F}_j)(e_0 + \dots + \varepsilon^{j-1} e_{j-1}) -
(e_0 + \dots + \varepsilon^{j-1} e_{j-1})' \cdot (\omega + \dots + \varepsilon^{j-1} {\bf f}_{j-1})$
at $\varepsilon = 0$. -/
@[expose]
noncomputable def iterInhomogeneity {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    (e_coeff : ℕ → Torus2Pi m → Vec M) (f_coeff : ℕ → Torus2Pi m → Vec m)
    (j : ℕ) (φ : Torus2Pi m) : Vec M :=
  ((j.factorial : ℝ)⁻¹) •
    iteratedDeriv j (fun ε : ℝ ↦
      (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r)
        (∑ r ∈ Finset.range j, ε ^ r • e_coeff r φ) -
      torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) φ
        (∑ r ∈ Finset.range j, ε ^ r • f_coeff r φ)) 0

theorem iterInhomogeneity_def {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    (e_coeff : ℕ → Torus2Pi m → Vec M) (f_coeff : ℕ → Torus2Pi m → Vec m)
    (j : ℕ) (φ : Torus2Pi m) :
    iterInhomogeneity F_coeff e_coeff f_coeff j φ =
      ((j.factorial : ℝ)⁻¹) •
        iteratedDeriv j (fun ε : ℝ ↦
          (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r)
            (∑ r ∈ Finset.range j, ε ^ r • e_coeff r φ) -
          torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) φ
            (∑ r ∈ Finset.range j, ε ^ r • f_coeff r φ)) 0 := rfl

/-- Explicit formula for the first iterative inhomogeneity:
${\bf G}_1(\phi) = {\bf F}_1(e_0(\phi))$. -/
theorem iterInhomogeneity_one {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    (e_coeff : ℕ → Torus2Pi m → Vec M) (f_coeff : ℕ → Torus2Pi m → Vec m)
    {e₀ : Torus2Pi m → Vec M} (he₀ : e_coeff 0 = e₀) (φ : Torus2Pi m) :
    iterInhomogeneity F_coeff e_coeff f_coeff 1 φ = F_coeff 1 (e₀ φ) := by
  rw [iterInhomogeneity_def]
  have hfun : (fun ε : ℝ ↦
      (∑ r ∈ Finset.range 2, ε ^ r • F_coeff r)
        (∑ r ∈ Finset.range 1, ε ^ r • e_coeff r φ) -
      torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range 1, ε ^ r • e_coeff r ψ) φ
        (∑ r ∈ Finset.range 1, ε ^ r • f_coeff r φ)) =
      fun ε : ℝ ↦ ε • F_coeff 1 (e₀ φ) +
        (F_coeff 0 (e₀ φ) - torusDeriv e₀ φ (f_coeff 0 φ)) := by
    funext ε; simp [Finset.sum_range_succ, he₀]; abel
  rw [hfun, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const (F_coeff 1 (e₀ φ))).add_const
    (F_coeff 0 (e₀ φ) - torusDeriv e₀ φ (f_coeff 0 φ))).congr_deriv (by simp) |>.deriv

private theorem hasDerivAt_zero_smul_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : ContinuousAt g 0) :
    HasDerivAt (fun ε : ℝ ↦ ε • g ε) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : (fun ε : ℝ ↦ slope (fun t ↦ t • g t) 0 ε) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [slope, sub_zero, zero_smul, vsub_eq_sub]
    rw [smul_smul, inv_mul_cancel₀ hε, one_smul]
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hslope.symm

/-- Explicit formula for the second iterative inhomogeneity ${\bf G}_2$. -/
theorem iterInhomogeneity_two {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    (e_coeff : ℕ → Torus2Pi m → Vec M) (f_coeff : ℕ → Torus2Pi m → Vec m)
    {e₀ : Torus2Pi m → Vec M} (he₀ : e_coeff 0 = e₀)
    (hF0 : ContDiff ℝ 2 (F_coeff 0)) (hF1 : ContDiff ℝ 1 (F_coeff 1))
    (hF2 : ContDiff ℝ 1 (F_coeff 2))
    (hde₀ : Differentiable ℝ (torusLift e₀)) (hde₁ : Differentiable ℝ (torusLift (e_coeff 1)))
    (φ : Torus2Pi m) :
    iterInhomogeneity F_coeff e_coeff f_coeff 2 φ =
      F_coeff 2 (e₀ φ) + fderiv ℝ (F_coeff 1) (e₀ φ) (e_coeff 1 φ) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (F_coeff 0)) (e₀ φ) (e_coeff 1 φ) (e_coeff 1 φ) -
        torusDeriv (e_coeff 1) φ (f_coeff 1 φ) := by
  let x₀ := e₀ φ; let v := e_coeff 1 φ
  let g₀ : ℝ → Vec M := fun ε ↦ F_coeff 0 (x₀ + ε • v)
  let g₁ : ℝ → Vec M := fun ε ↦ ε • F_coeff 1 (x₀ + ε • v)
  let g₂ : ℝ → Vec M := fun ε ↦ ε ^ 2 • F_coeff 2 (x₀ + ε • v)
  let p : ℝ → Vec M := fun ε ↦
    torusDeriv e₀ φ (f_coeff 0 φ) +
      ε • (torusDeriv e₀ φ (f_coeff 1 φ) + torusDeriv (e_coeff 1) φ (f_coeff 0 φ)) +
      ε ^ 2 • torusDeriv (e_coeff 1) φ (f_coeff 1 φ)
  have hlin_pt : ∀ ε, HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v ε := fun ε ↦
    (((hasDerivAt_id ε).smul_const v).const_add x₀).congr_deriv (one_smul ℝ v)
  have hline : ∀ ε : ℝ, ∑ r ∈ Finset.range 2, ε ^ r • e_coeff r φ = x₀ + ε • v := fun ε ↦ by
    simp [Finset.sum_range_succ, he₀, x₀, v]
  have hp : ∀ ε, torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range 2, ε ^ r • e_coeff r ψ) φ
      (∑ r ∈ Finset.range 2, ε ^ r • f_coeff r φ) = p ε := fun ε ↦ by
    rw [torusDeriv_sum_smul 2 e_coeff (fun r hr ↦ by
      rcases Finset.mem_range.1 hr with r | r <;>
        [exact hde₁; exact (Nat.lt_one_iff.1 ‹_›) ▸ he₀ ▸ hde₀]) φ ε]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      one_smul, pow_one, add_apply, smul_apply, map_add, map_smul, he₀, p, sq, smul_add, smul_smul]
    abel
  have hfun : (fun ε : ℝ ↦
      (∑ r ∈ Finset.range 3, ε ^ r • F_coeff r) (∑ r ∈ Finset.range 2, ε ^ r • e_coeff r φ) -
      torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range 2, ε ^ r • e_coeff r ψ) φ
        (∑ r ∈ Finset.range 2, ε ^ r • f_coeff r φ)) =
      fun ε ↦ g₀ ε + g₁ ε + g₂ ε - p ε := funext fun ε ↦ by
    rw [Finset.sum_apply, hline ε, hp ε]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      one_smul, pow_one, Pi.smul_apply, g₀, g₁, g₂]
  have hcd₀ : ContDiff ℝ 2 g₀ := hF0.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hcd₁ : ContDiff ℝ 1 (fun ε : ℝ ↦ F_coeff 1 (x₀ + ε • v)) :=
    hF1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hcd₂ : ContDiff ℝ 1 (fun ε : ℝ ↦ F_coeff 2 (x₀ + ε • v)) :=
    hF2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hderiv₀ : deriv g₀ = fun ε ↦ fderiv ℝ (F_coeff 0) (x₀ + ε • v) v := funext fun ε ↦
    ((hF0.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε (hlin_pt ε)).deriv
  have hderiv₁ : deriv g₁ = fun ε ↦ F_coeff 1 (x₀ + ε • v) +
      ε • fderiv ℝ (F_coeff 1) (x₀ + ε • v) v := funext fun ε ↦ by
    have hd := (hasDerivAt_id ε).smul
      ((hF1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε (hlin_pt ε))
    exact hd.deriv.trans (by simp only [Function.comp_def, id_eq, one_smul]; rw [add_comm])
  have hderiv₂ : deriv g₂ = fun ε ↦ (2 * ε) • F_coeff 2 (x₀ + ε • v) +
      ε ^ 2 • fderiv ℝ (F_coeff 2) (x₀ + ε • v) v := funext fun ε ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ε) ε :=
      (hasDerivAt_pow 2 ε).congr_deriv (by norm_num)
    have hd := hpow.smul
      ((hF2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε (hlin_pt ε))
    exact hd.deriv.trans (by simp only [Function.comp_def]; rw [add_comm])
  have hderiv_p : deriv p = fun ε ↦
      (torusDeriv e₀ φ (f_coeff 1 φ) + torusDeriv (e_coeff 1) φ (f_coeff 0 φ)) +
      (2 * ε) • torusDeriv (e_coeff 1) φ (f_coeff 1 φ) := funext fun ε ↦ by
    have h1 := ((hasDerivAt_id ε).smul_const
      (torusDeriv e₀ φ (f_coeff 1 φ) + torusDeriv (e_coeff 1) φ (f_coeff 0 φ))).const_add
      (torusDeriv e₀ φ (f_coeff 0 φ))
    have h2 := (hasDerivAt_pow 2 ε).smul_const (torusDeriv (e_coeff 1) φ (f_coeff 1 φ))
    have h12 := (h1.fun_add h2).deriv
    simp only [id_eq, one_smul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h12
    exact h12
  have hd_g₀ : HasDerivAt (deriv g₀) (fderiv ℝ (fderiv ℝ (F_coeff 0)) x₀ v v) 0 := by
    rw [hderiv₀]
    have hx0 : x₀ + (0 : ℝ) • v = x₀ := by rw [zero_smul, add_zero]
    have hfd : HasFDerivAt (fderiv ℝ (F_coeff 0))
        (fderiv ℝ (fderiv ℝ (F_coeff 0)) (x₀ + (0 : ℝ) • v)) (x₀ + (0 : ℝ) • v) :=
      ((((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1)).1 hF0).2.2.differentiable
        one_ne_zero) _).hasFDerivAt
    have hL : HasFDerivAt (fun A : Vec M →L[ℝ] Vec M ↦ A v)
        (ContinuousLinearMap.apply ℝ (Vec M) v) (fderiv ℝ (F_coeff 0) (x₀ + (0 : ℝ) • v)) :=
      (ContinuousLinearMap.apply ℝ (Vec M) v).hasFDerivAt
    have hc := (hL.comp (x₀ + (0 : ℝ) • v) hfd).comp_hasDerivAt 0 (hlin_pt 0)
    exact hc.congr_deriv (by rw [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, hx0])
  have hd_g₁ : HasDerivAt (deriv g₁) ((2 : ℝ) • fderiv ℝ (F_coeff 1) x₀ v) 0 := by
    rw [hderiv₁]
    have hx0 : x₀ + (0 : ℝ) • v = x₀ := by rw [zero_smul, add_zero]
    have hfd1 : HasFDerivAt (F_coeff 1) (fderiv ℝ (F_coeff 1) (x₀ + (0 : ℝ) • v))
        (x₀ + (0 : ℝ) • v) :=
      (hF1.differentiable one_ne_zero _).hasFDerivAt
    have h1 : HasDerivAt (fun ε : ℝ ↦ F_coeff 1 (x₀ + ε • v)) (fderiv ℝ (F_coeff 1) x₀ v) 0 :=
      (hfd1.comp_hasDerivAt 0 (hlin_pt 0)).congr_deriv (by rw [hx0])
    have hcont : ContinuousAt (fun ε : ℝ ↦ fderiv ℝ (F_coeff 1) (x₀ + ε • v) v) 0 :=
      ((hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε • fderiv ℝ (F_coeff 1) (x₀ + ε • v) v)
        (fderiv ℝ (F_coeff 1) x₀ v) 0 :=
      (hasDerivAt_zero_smul_continuousAt hcont).congr_deriv (by rw [zero_smul, add_zero])
    exact (h1.fun_add h2).congr_deriv (by rw [← two_smul ℝ])
  have hd_g₂ : HasDerivAt (deriv g₂) ((2 : ℝ) • F_coeff 2 x₀) 0 := by
    rw [hderiv₂]
    have ha : HasDerivAt (fun ε : ℝ ↦ (2 * ε) • F_coeff 2 (x₀ + ε • v))
        ((2 : ℝ) • F_coeff 2 x₀) 0 := by
      have heq : (fun ε : ℝ ↦ (2 * ε) • F_coeff 2 (x₀ + ε • v)) =
          fun ε : ℝ ↦ ε • ((2 : ℝ) • F_coeff 2 (x₀ + ε • v)) := funext fun ε ↦ by
        rw [smul_smul, mul_comm 2 ε, ← smul_smul]
      rw [heq]
      exact (hasDerivAt_zero_smul_continuousAt
        ((continuous_const_smul (2 : ℝ)).comp hcd₂.continuous).continuousAt).congr_deriv
        (by simp only [Function.comp_apply, zero_smul, add_zero])
    have hb : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 • fderiv ℝ (F_coeff 2) (x₀ + ε • v) v) 0 0 := by
      have heq : (fun ε : ℝ ↦ ε ^ 2 • fderiv ℝ (F_coeff 2) (x₀ + ε • v) v) =
          fun ε : ℝ ↦ ε • (ε • fderiv ℝ (F_coeff 2) (x₀ + ε • v) v) := funext fun ε ↦ by
        rw [sq, smul_smul]
      rw [heq]
      exact (hasDerivAt_zero_smul_continuousAt
        (continuous_id.smul (((hF2.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
          (continuous_const.add (continuous_id.smul continuous_const)))).continuousAt).congr_deriv
        (zero_smul ℝ _)
    exact (ha.fun_add hb).congr_deriv (add_zero _)
  have hd_p : HasDerivAt (deriv p) ((2 : ℝ) • torusDeriv (e_coeff 1) φ (f_coeff 1 φ)) 0 := by
    rw [hderiv_p]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const
      (torusDeriv (e_coeff 1) φ (f_coeff 1 φ))).const_add
      (torusDeriv e₀ φ (f_coeff 1 φ) + torusDeriv (e_coeff 1) φ (f_coeff 0 φ))).congr_deriv
      (by rw [mul_one])
  have hderiv_all : deriv (fun ε ↦ g₀ ε + g₁ ε + g₂ ε - p ε) =
      deriv g₀ + deriv g₁ + deriv g₂ - deriv p := by
    have h0 : Differentiable ℝ g₀ := hcd₀.differentiable (by simp)
    have h1 : Differentiable ℝ g₁ := differentiable_id.smul (hcd₁.differentiable one_ne_zero)
    have h2 : Differentiable ℝ g₂ :=
      (differentiable_id.pow 2).smul (hcd₂.differentiable one_ne_zero)
    have hp_d : Differentiable ℝ p :=
      (differentiable_const _ |>.add (differentiable_id.smul_const _)).add
        ((differentiable_id.pow 2).smul_const _)
    exact funext fun ε ↦ by
      rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply,
        deriv_fun_sub (((h0 ε).fun_add (h1 ε)).fun_add (h2 ε)) (hp_d ε),
        deriv_fun_add ((h0 ε).fun_add (h1 ε)) (h2 ε), deriv_fun_add (h0 ε) (h1 ε)]
  have hd2 : iteratedDeriv 2 (fun ε ↦ g₀ ε + g₁ ε + g₂ ε - p ε) 0 =
      fderiv ℝ (fderiv ℝ (F_coeff 0)) x₀ v v + (2 : ℝ) • fderiv ℝ (F_coeff 1) x₀ v +
        (2 : ℝ) • F_coeff 2 x₀ - (2 : ℝ) • torusDeriv (e_coeff 1) φ (f_coeff 1 φ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_all]
    exact (((hd_g₀.add hd_g₁).add hd_g₂).sub hd_p).deriv
  rw [iterInhomogeneity_def, hfun, hd2, show (Nat.factorial 2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
  simp only [x₀, v, smul_add, smul_sub, smul_smul]; norm_num; abel

/-! ### 2. Smoothness of the iterative inhomogeneities on the torus -/

/-- The $j$-th iterative inhomogeneity ${\bf G}_j$ is smooth on `Torus2Pi m` when the vector
field coefficients ${\bf F}_r$ ($r \le j$) are smooth and all lower-order iterates $e_r, {\bf f}_r$
($r < j$) are smooth on `Torus2Pi m`. -/
theorem isSmoothOnTorus_iterInhomogeneity {m M : ℕ} {F_coeff : ℕ → Vec M → Vec M}
    {e_coeff : ℕ → Torus2Pi m → Vec M} {f_coeff : ℕ → Torus2Pi m → Vec m} {j : ℕ}
    (hF : ∀ r ≤ j, ContDiff ℝ (⊤ : ℕ∞) (F_coeff r))
    (he : ∀ r < j, IsSmoothOnTorus (e_coeff r))
    (hf : ∀ r < j, IsSmoothOnTorus (f_coeff r)) :
    IsSmoothOnTorus (iterInhomogeneity F_coeff e_coeff f_coeff j) := by
  let Φ : Vec m × ℝ → Vec M := fun z ↦
    (∑ r ∈ Finset.range (j + 1), z.2 ^ r •
      F_coeff r (∑ s ∈ Finset.range j, z.2 ^ s • torusLift (e_coeff s) z.1)) -
    (∑ r ∈ Finset.range j, z.2 ^ r • fderiv ℝ (torusLift (e_coeff r)) z.1)
      (∑ s ∈ Finset.range j, z.2 ^ s • torusLift (f_coeff s) z.1)
  have he_poly : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec m × ℝ ↦ ∑ s ∈ Finset.range j, z.2 ^ s • torusLift (e_coeff s) z.1) :=
    ContDiff.sum fun s hs ↦
      (contDiff_snd.pow s).smul
        (((isSmoothOnTorus_def _).1 (he s (Finset.mem_range.1 hs))).comp contDiff_fst)
  have hf_poly : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec m × ℝ ↦ ∑ s ∈ Finset.range j, z.2 ^ s • torusLift (f_coeff s) z.1) :=
    ContDiff.sum fun s hs ↦
      (contDiff_snd.pow s).smul
        (((isSmoothOnTorus_def _).1 (hf s (Finset.mem_range.1 hs))).comp contDiff_fst)
  have hF_part : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec m × ℝ ↦
      ∑ r ∈ Finset.range (j + 1), z.2 ^ r •
        F_coeff r (∑ s ∈ Finset.range j, z.2 ^ s • torusLift (e_coeff s) z.1)) :=
    ContDiff.sum fun r hr ↦
      (contDiff_snd.pow r).smul
        ((hF r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))).comp he_poly)
  have hD_part : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec m × ℝ ↦
      ∑ r ∈ Finset.range j, z.2 ^ r • fderiv ℝ (torusLift (e_coeff r)) z.1) :=
    ContDiff.sum fun r hr ↦
      (contDiff_snd.pow r).smul
        (((contDiff_infty_iff_fderiv.1
          ((isSmoothOnTorus_def _).1 (he r (Finset.mem_range.1 hr)))).2).comp contDiff_fst)
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := hF_part.sub (hD_part.clm_apply hf_poly)
  have hslice (x : Vec m) :
      (fun ε : ℝ ↦
        (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r)
          (∑ r ∈ Finset.range j, ε ^ r • e_coeff r (torusCoe x)) -
        torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) (torusCoe x)
          (∑ r ∈ Finset.range j, ε ^ r • f_coeff r (torusCoe x))) =
        fun ε : ℝ ↦ Φ (x, ε) := funext fun ε ↦ by
    have hdiff : ∀ r ∈ Finset.range j, Differentiable ℝ (torusLift (e_coeff r)) := fun r hr ↦
      ((isSmoothOnTorus_def _).1 (he r (Finset.mem_range.1 hr))).differentiable (by simp)
    rw [torusDeriv_sum_smul j e_coeff hdiff (torusCoe x) ε]
    simp only [Φ, Finset.sum_apply, Pi.smul_apply, sum_apply, smul_apply, torusDeriv_torusCoe,
      torusLift_apply]
  have hderiv_eq (x : Vec m) :
      iteratedDeriv j (fun ε : ℝ ↦ Φ (x, ε)) 0 =
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ Vec m × ℝ) (Vec M)
          (fun _ ↦ ((0 : Vec m), (1 : ℝ))) (iteratedFDeriv ℝ j Φ (x, 0)) := by
    have hprod : iteratedFDeriv ℝ j (fun ε : ℝ ↦ Φ (x, ε)) 0 =
        (iteratedFDeriv ℝ j Φ (x, 0)).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inr ℝ (Vec m) ℝ) := by
      have h := (ContinuousLinearMap.inr ℝ (Vec m) ℝ).iteratedFDeriv_comp_right
        (hΦ.comp (contDiff_const.add contDiff_id) :
          ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec m × ℝ ↦ Φ ((x, 0) + z))) 0 (i := j) (mod_cast le_top)
      simpa only [Function.comp_def, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
        add_zero, zero_add, iteratedFDeriv_comp_add_left] using h
    rw [iteratedDeriv_eq_iteratedFDeriv, hprod]
    simp [ContinuousMultilinearMap.apply_apply, ContinuousLinearMap.inr_apply]
  have hlift : torusLift (iterInhomogeneity F_coeff e_coeff f_coeff j) =
      fun x : Vec m ↦ ((j.factorial : ℝ)⁻¹) •
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ Vec m × ℝ) (Vec M)
          (fun _ ↦ ((0 : Vec m), (1 : ℝ))) (iteratedFDeriv ℝ j Φ (x, 0)) := funext fun x ↦ by
    rw [torusLift_apply, iterInhomogeneity_def, hslice x, hderiv_eq x]
  rw [isSmoothOnTorus_def, hlift]
  have htop : (⊤ : ℕ∞) + (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_cast
  have hiter : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ j Φ) := hΦ.iteratedFDeriv_right htop
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ Vec m × ℝ) (Vec M)
    (fun _ ↦ ((0 : Vec m), (1 : ℝ)))).contDiff.comp
      (hiter.comp (contDiff_id.prodMk contDiff_const))).const_smul ((j.factorial : ℝ)⁻¹)

/-! ### 3. Asymptotics helpers and Taylor cancellation -/

private theorem sum_Ico_succ_left {E : Type*} [AddCommMonoid E] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → E) :
    ∑ k ∈ Finset.Ico a (b + 1), f k = f a + ∑ k ∈ Finset.Ico (a + 1) (b + 1), f k := by
  rw [← Finset.sum_Ico_consecutive f (Nat.le_succ a) (Nat.succ_le_succ hab),
    Nat.Ico_succ_singleton, Finset.sum_singleton]

private theorem pow_isLittleO_pow_of_lt {j m : ℕ} (hjm : j < m) :
    (fun ε : ℝ ↦ ε ^ m) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with ε hε
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε
  have hpow : |ε| ^ (m - j) ≤ |ε| := by
    simpa using pow_le_pow_of_le_one (abs_nonneg ε) (hε.trans_le (min_le_left _ _)).le
      (Nat.sub_pos_of_lt hjm)
  calc
    ‖ε ^ m‖ = |ε| ^ j * |ε| ^ (m - j) := by
      rw [Real.norm_eq_abs, abs_pow, ← pow_add, Nat.add_sub_cancel' hjm.le]
    _ ≤ |ε| ^ j * c := mul_le_mul_of_nonneg_left
      (hpow.trans (hε.trans_le (min_le_right _ _)).le) (pow_nonneg (abs_nonneg ε) j)
    _ = c * ‖ε ^ j‖ := by rw [Real.norm_eq_abs, abs_pow, mul_comm]

private theorem isLittleO_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → ℝ} (h : f =o[𝓝 (0 : ℝ)] g) (c : E) :
    (fun ε : ℝ ↦ f ε • c) =o[𝓝 (0 : ℝ)] g := by
  have h1 : (fun ε : ℝ ↦ f ε • c) =O[𝓝 (0 : ℝ)] fun ε ↦ ‖f ε‖ * ‖c‖ :=
    Asymptotics.isBigO_of_le _ fun ε ↦ by
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact h1.trans_isLittleO
    ((h.norm_left.mul_isBigO (Asymptotics.isBigO_const_one ℝ ‖c‖ _)).congr_right fun _ ↦
      mul_one _)

private theorem isBigO_smul_const_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ) (c : E) :
    (fun ε : ℝ ↦ g ε • c) =O[𝓝 (0 : ℝ)] g :=
  ((Asymptotics.isBigO_refl g (𝓝 0)).smul
    (Asymptotics.isBigO_const_one ℝ c (𝓝 0))).congr_right fun _ ↦ by simp

private theorem sum_Ico_pow_smul_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℕ) (h : a < b) (M : ℕ) (c : ℕ → E) :
    (fun ε : ℝ ↦ ∑ r ∈ Finset.Ico b (M + 1), ε ^ r • c r) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ a :=
  Asymptotics.IsLittleO.fun_sum fun r hr ↦
    isLittleO_smul_const (pow_isLittleO_pow_of_lt (h.trans_le (Finset.mem_Ico.1 hr).1)) (c r)

private theorem sum_range_pow_smul_sub_zero_isLittleO_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {j : ℕ} (hj : 1 ≤ j) (c : ℕ → E) :
    (fun ε : ℝ ↦ (∑ r ∈ Finset.range j, ε ^ r • c r) - c 0) =o[𝓝 (0 : ℝ)]
      fun _ : ℝ ↦ (1 : ℝ) := by
  rw [Asymptotics.isLittleO_one_iff]
  have hc : Continuous (fun ε : ℝ ↦ ∑ r ∈ Finset.range j, ε ^ r • c r) :=
    continuous_finsetSum _ fun r _ ↦ (continuous_pow r).smul continuous_const
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have h0 : (∑ r ∈ Finset.range j, (0 : ℝ) ^ r • c r) = c 0 := by simp [hk, Finset.sum_range_succ']
  simpa [h0] using (hc.tendsto 0).sub_const (c 0)

private theorem clm_apply_isLittleO_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ → (E →L[ℝ] F)} {v : ℝ → E} {g : ℝ → ℝ}
    (hT : T =o[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ)) (hv : v =O[𝓝 (0 : ℝ)] g) :
    (fun ε : ℝ ↦ T ε (v ε)) =o[𝓝 (0 : ℝ)] g :=
  (Asymptotics.isBigO_of_le (𝓝 (0 : ℝ)) fun ε ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      using ContinuousLinearMap.le_opNorm (T ε) (v ε)).trans_isLittleO
    ((hT.norm_left.mul_isBigO hv.norm_left).congr_right fun _ ↦ by simp)

private theorem clm_apply_isLittleO_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ → (E →L[ℝ] F)} {v : ℝ → E} {g : ℝ → ℝ}
    (hT : T =O[𝓝 (0 : ℝ)] g) (hv : v =o[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ)) :
    (fun ε : ℝ ↦ T ε (v ε)) =o[𝓝 (0 : ℝ)] g :=
  (Asymptotics.isBigO_of_le (𝓝 (0 : ℝ)) fun ε ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      using ContinuousLinearMap.le_opNorm (T ε) (v ε)).trans_isLittleO
    ((hT.norm_left.mul_isLittleO hv.norm_left).congr_right fun _ ↦ by simp)

private theorem polynomial_isLittleO_implies_coeff_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℕ → E} {n : ℕ}
    (h : (fun ε : ℝ ↦ ∑ k ∈ Finset.range (n + 1), ε ^ k • c k) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ n) :
    ∀ k ≤ n, c k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hsplit : ∀ ε : ℝ, ∑ m ∈ Finset.range (n + 1), ε ^ m • c m =
        ε ^ k • c k + ∑ m ∈ Finset.Ico (k + 1) (n + 1), ε ^ m • c m := fun ε ↦ by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hk), Finset.sum_range_succ,
        Finset.sum_eq_zero fun m hm ↦ by
          rw [ih m (Finset.mem_range.1 hm) ((Finset.mem_range.1 hm).le.trans hk), smul_zero],
        zero_add]
    have ho_k : (fun ε : ℝ ↦ ∑ m ∈ Finset.range (n + 1), ε ^ m • c m) =o[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ k := by
      refine h.trans_isBigO (Asymptotics.isBigO_iff.2 ⟨1, ?_⟩)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε
      simp only [Real.norm_eq_abs, norm_pow, one_mul]
      exact pow_le_pow_of_le_one (abs_nonneg ε) hε.le hk
    have ho_single : (fun ε : ℝ ↦ ε ^ k • c k) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ k :=
      (ho_k.sub (sum_Ico_pow_smul_isLittleO k (k + 1) (Nat.lt_succ_self k) n c)).congr_left
        fun ε ↦ by rw [hsplit ε, add_sub_cancel_right]
    have htend : Tendsto (fun ε : ℝ ↦ (ε ^ k)⁻¹ • (ε ^ k • c k)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      (ho_single.mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).tendsto_inv_smul_nhds_zero
    have hconst : Tendsto (fun ε : ℝ ↦ (ε ^ k)⁻¹ • (ε ^ k • c k)) (𝓝[≠] (0 : ℝ)) (𝓝 (c k)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero k hε), one_smul])
    exact tendsto_nhds_unique hconst htend

private theorem iteratedDeriv_eq_zero_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → E} {n : ℕ} (hψ : ContDiff ℝ n ψ)
    (ho : ψ =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ n) :
    ∀ k ≤ n, iteratedDeriv k ψ 0 = 0 := by
  have ht : (fun ε : ℝ ↦ ψ ε - taylorWithinEval ψ n Set.univ 0 ε) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ n :=
    by simpa using taylor_isLittleO_univ (x₀ := (0 : ℝ)) hψ
  have hp : (fun ε : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      ε ^ k • (((Nat.factorial k : ℝ)⁻¹) • iteratedDeriv k ψ 0)) =o[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ n := by
    refine (ho.sub ht).congr_left fun ε ↦ ?_
    rw [sub_sub_cancel, taylor_within_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [iteratedDerivWithin_univ, smul_smul, mul_comm]
  intro k hk
  exact (smul_eq_zero.1 (polynomial_isLittleO_implies_coeff_zero hp k hk)).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)))

private theorem contDiff_truncated_field_comp {m M : ℕ} (N K n : ℕ) (hKN : K ≤ N)
    (F_coeff : ℕ → Vec M → Vec M) (e_coeff : ℕ → Torus2Pi m → Vec M)
    (hF : ∀ r ≤ N, ContDiff ℝ n (F_coeff r)) (φ : Torus2Pi m) :
    ContDiff ℝ n (fun ε : ℝ ↦ ∑ r ∈ Finset.range (K + 1),
      ε ^ r • F_coeff r (∑ s ∈ Finset.range (K + 1), ε ^ s • e_coeff s φ)) := by
  refine ContDiff.sum fun r hr ↦ ?_
  have hepoly : ContDiff ℝ (n : WithTop ℕ∞)
      (fun ε : ℝ ↦ ∑ s ∈ Finset.range (K + 1), ε ^ s • e_coeff s φ) :=
    (ContDiff.sum fun s _ ↦ (contDiff_id.pow s).smul contDiff_const).of_le le_top
  exact ((contDiff_id.pow r).of_le le_top).smul
    ((hF r ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)).trans hKN)).comp hepoly)

private theorem contDiff_truncated_torusDeriv {m M : ℕ} (N K : ℕ) (hKN : K ≤ N + 1)
    (e_coeff : ℕ → Torus2Pi m → Vec M) (f_coeff : ℕ → Torus2Pi m → Vec m)
    (he : ∀ r ≤ N, Differentiable ℝ (torusLift (e_coeff r))) (φ : Torus2Pi m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ε : ℝ ↦
      torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range K, ε ^ r • e_coeff r ψ) φ
        (∑ s ∈ Finset.range K, ε ^ s • f_coeff s φ)) := by
  have heq : (fun ε : ℝ ↦
      torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range K, ε ^ r • e_coeff r ψ) φ
        (∑ s ∈ Finset.range K, ε ^ s • f_coeff s φ)) =
      fun ε : ℝ ↦ ∑ r ∈ Finset.range K, ∑ s ∈ Finset.range K,
        ε ^ (r + s) • torusDeriv (e_coeff r) φ (f_coeff s φ) := by
    funext ε
    rw [torusDeriv_sum_smul K e_coeff
      (fun r hr ↦ he r (Nat.lt_succ_iff.1 ((Finset.mem_range.1 hr).trans_le hKN))) φ ε]
    simp only [sum_apply, smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, pow_add]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm]
  rw [heq]
  exact ContDiff.sum fun r _ ↦ ContDiff.sum fun s _ ↦
    ((contDiff_id.pow _).smul contDiff_const).of_le le_top

/-- Exact $j$-th Taylor coefficient of the truncated conjugacy residual for $1 \le j \le N$:
$\left.\frac{d^j}{d\varepsilon^j}\right|_{\varepsilon=0} \mathfrak{C}(e_N(\varepsilon),
{\bf f}_N(\varepsilon))(\phi) = j! \, \bigl(\mathfrak{c}(e_j, {\bf f}_j)(\phi) -
{\bf G}_j(\phi)\bigr)$. -/
theorem iteratedDeriv_conjugacyOp_truncated {m M : ℕ} (N j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (F_coeff : ℕ → Vec M → Vec M) (e_coeff : ℕ → Torus2Pi m → Vec M)
    (f_coeff : ℕ → Torus2Pi m → Vec m) {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    (he₀ : e_coeff 0 = e₀) (hf₀ : f_coeff 0 = fun _ ↦ ω)
    (hF : ∀ r ≤ N, ContDiff ℝ j (F_coeff r))
    (he : ∀ r ≤ N, Differentiable ℝ (torusLift (e_coeff r))) (φ : Torus2Pi m) :
    iteratedDeriv j (fun ε : ℝ ↦
      conjugacyOp (fun x ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r x)
        (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ)
        (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • f_coeff r ψ) φ) 0 =
      (j.factorial : ℝ) •
        (linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) φ -
          iterInhomogeneity F_coeff e_coeff f_coeff j φ) := by
  let R : ℝ → Vec M := fun ε ↦
    conjugacyOp (fun x ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r x)
      (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ)
      (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • f_coeff r ψ) φ
  let expr : ℝ → Vec M := fun ε ↦
    (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r)
      (∑ r ∈ Finset.range j, ε ^ r • e_coeff r φ) -
    torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) φ
      (∑ r ∈ Finset.range j, ε ^ r • f_coeff r φ)
  let lin : ℝ → Vec M := fun ε ↦
    ε ^ j • linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) φ
  let ψ : ℝ → Vec M := fun ε ↦ (-R ε) - (expr ε - lin ε)
  have hR_cd : ContDiff ℝ j R :=
    ((contDiff_truncated_torusDeriv N (N + 1) le_rfl e_coeff f_coeff he φ).of_le
      (mod_cast le_top)).sub (contDiff_truncated_field_comp N N j le_rfl F_coeff e_coeff hF φ)
  have hexpr_cd : ContDiff ℝ j expr := by
    have hFpart : ContDiff ℝ j (fun ε : ℝ ↦ (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r)
        (∑ r ∈ Finset.range j, ε ^ r • e_coeff r φ)) := by
      simp only [Finset.sum_apply, Pi.smul_apply]
      refine ContDiff.sum fun r hr ↦ ?_
      have hepoly : ContDiff ℝ (j : WithTop ℕ∞)
          (fun ε : ℝ ↦ ∑ s ∈ Finset.range j, ε ^ s • e_coeff s φ) :=
        (ContDiff.sum fun s _ ↦ (contDiff_id.pow s).smul contDiff_const).of_le le_top
      exact ((contDiff_id.pow r).of_le le_top).smul
        ((hF r ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)).trans hjN)).comp hepoly)
    exact hFpart.sub ((contDiff_truncated_torusDeriv N j (hjN.trans (Nat.le_succ N))
      e_coeff f_coeff he φ).of_le (mod_cast le_top))
  have hlin_cd : ContDiff ℝ j lin := ((contDiff_id.pow j).smul contDiff_const).of_le le_top
  have hψ_cd : ContDiff ℝ j ψ := hR_cd.neg.sub (hexpr_cd.sub hlin_cd)
  have hψ_o : ψ =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j := by
    let eN : ℝ → Vec M := fun ε ↦ ∑ s ∈ Finset.range (N + 1), ε ^ s • e_coeff s φ
    let ej : ℝ → Vec M := fun ε ↦ ∑ s ∈ Finset.range j, ε ^ s • e_coeff s φ
    have hdiff_e : (fun ε : ℝ ↦ eN ε - ej ε - ε ^ j • e_coeff j φ) =o[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ j := by
      have heq : (fun ε : ℝ ↦ eN ε - ej ε - ε ^ j • e_coeff j φ) =
          fun ε : ℝ ↦ ∑ s ∈ Finset.Ico (j + 1) (N + 1), ε ^ s • e_coeff s φ := by
        funext ε; simp only [eN, ej]
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hjN), Finset.sum_range_succ]; abel
      rw [heq]
      exact sum_Ico_pow_smul_isLittleO j (j + 1) (Nat.lt_succ_self j) N (fun s ↦ e_coeff s φ)
    have hdiff_e_O : (fun ε : ℝ ↦ eN ε - ej ε) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j :=
      (hdiff_e.isBigO.add (isBigO_smul_const_self (fun ε : ℝ ↦ ε ^ j) _)).congr_left
        fun ε ↦ by abel
    have he_tend (K : ℕ) (hK : 1 ≤ K) :
        Tendsto (fun ε : ℝ ↦ ∑ s ∈ Finset.range K, ε ^ s • e_coeff s φ) (𝓝 (0 : ℝ)) (𝓝 (e₀ φ)) := by
      have hc : Continuous (fun ε : ℝ ↦ ∑ s ∈ Finset.range K, ε ^ s • e_coeff s φ) :=
        continuous_finsetSum _ fun s _ ↦ (continuous_pow s).smul continuous_const
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
      have h0 : (∑ s ∈ Finset.range K, (0 : ℝ) ^ s • e_coeff s φ) = e₀ φ := by
        simp [hk, Finset.sum_range_succ', he₀]
      simpa [h0] using hc.tendsto 0
    have heN_tend : Tendsto eN (𝓝 (0 : ℝ)) (𝓝 (e₀ φ)) := he_tend (N + 1) (Nat.succ_pos N)
    have hej_tend : Tendsto ej (𝓝 (0 : ℝ)) (𝓝 (e₀ φ)) := he_tend j hj1
    have hF0_diff : (fun ε : ℝ ↦ F_coeff 0 (eN ε) - F_coeff 0 (ej ε) -
        ε ^ j • fderiv ℝ (F_coeff 0) (e₀ φ) (e_coeff j φ)) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j := by
      have hstr : HasStrictFDerivAt (F_coeff 0) (fderiv ℝ (F_coeff 0) (e₀ φ)) (e₀ φ) :=
        (hF 0 (Nat.zero_le N)).hasStrictFDerivAt (by exact_mod_cast Nat.ne_of_gt hj1)
      have ho1 := (hstr.isLittleO.comp_tendsto (heN_tend.prodMk_nhds hej_tend)).trans_isBigO
        hdiff_e_O
      have ho2 : (fun ε : ℝ ↦ fderiv ℝ (F_coeff 0) (e₀ φ) (eN ε - ej ε) -
          ε ^ j • fderiv ℝ (F_coeff 0) (e₀ φ) (e_coeff j φ)) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j :=
        (((fderiv ℝ (F_coeff 0) (e₀ φ)).isBigO_comp _ _).trans_isLittleO hdiff_e).congr_left
          fun ε ↦ by simp [map_sub, map_smul]
      exact (ho1.add ho2).congr_left fun ε ↦ by simp only [Function.comp_apply]; abel
    have hFr_diff : ∀ r ∈ Finset.Ico 1 (j + 1),
        (fun ε : ℝ ↦ ε ^ r • F_coeff r (eN ε) - ε ^ r • F_coeff r (ej ε)) =o[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ j := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.1 hr).1
      obtain ⟨K, U, hU, hLip⟩ := (((hF r ((Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hr).2).trans
        hjN)).of_le (by exact_mod_cast hj1)).contDiffAt (x := e₀ φ)).exists_lipschitzOnWith
      have hOe : (fun ε : ℝ ↦ F_coeff r (eN ε) - F_coeff r (ej ε)) =O[𝓝 (0 : ℝ)]
          fun ε ↦ eN ε - ej ε := by
        rw [Asymptotics.isBigO_iff]; refine ⟨K, ?_⟩
        filter_upwards [heN_tend.eventually_mem hU, hej_tend.eventually_mem hU] with ε h1 h2
        simpa [dist_eq_norm] using hLip.norm_sub_le h1 h2
      have ho_eps : (fun ε : ℝ ↦ ε ^ r) =o[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        simpa [zero_pow (Nat.ne_of_gt hr1)] using (continuous_pow r).tendsto (0 : ℝ)
      exact (ho_eps.smul_isBigO (hOe.trans hdiff_e_O)).congr
        (fun ε ↦ by rw [smul_sub]) (fun _ ↦ by simp)
    have hF_high : ∀ r ∈ Finset.Ico (j + 1) (N + 1),
        (fun ε : ℝ ↦ ε ^ r • F_coeff r (eN ε)) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j := by
      intro r hr
      have hcont : ContinuousAt (F_coeff r) (e₀ φ) :=
        (hF r (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hr).2)).continuous.continuousAt
      have hO1 : (fun ε : ℝ ↦ F_coeff r (eN ε)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
        (hcont.tendsto.comp heN_tend).isBigO_one ℝ
      simpa using (pow_isLittleO_pow_of_lt (Finset.mem_Ico.1 hr).1).smul_isBigO hO1
    have hF_total : (fun ε : ℝ ↦ (∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r (eN ε)) -
        (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r (ej ε)) -
        ε ^ j • fderiv ℝ (F_coeff 0) (e₀ φ) (e_coeff j φ)) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j := by
      have heq : (fun ε : ℝ ↦ (∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r (eN ε)) -
          (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r (ej ε)) -
          ε ^ j • fderiv ℝ (F_coeff 0) (e₀ φ) (e_coeff j φ)) =
          fun ε : ℝ ↦ (F_coeff 0 (eN ε) - F_coeff 0 (ej ε) -
            ε ^ j • fderiv ℝ (F_coeff 0) (e₀ φ) (e_coeff j φ)) +
            (∑ r ∈ Finset.Ico 1 (j + 1), (ε ^ r • F_coeff r (eN ε) - ε ^ r • F_coeff r (ej ε))) +
            ∑ r ∈ Finset.Ico (j + 1) (N + 1), ε ^ r • F_coeff r (eN ε) := by
        funext ε
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hjN)]
        have hs (w : Vec M) : ∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r w =
            F_coeff 0 w + ∑ r ∈ Finset.Ico 1 (j + 1), ε ^ r • F_coeff r w := by
          rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos j), Finset.sum_range_one,
            pow_zero, one_smul]
        rw [hs (eN ε), hs (ej ε), Finset.sum_sub_distrib]; abel
      rw [heq]
      exact (hF0_diff.add (Asymptotics.IsLittleO.fun_sum hFr_diff)).add
        (Asymptotics.IsLittleO.fun_sum hF_high)
    have hD_total : (fun ε : ℝ ↦
        torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ) φ
          (∑ s ∈ Finset.range (N + 1), ε ^ s • f_coeff s φ) -
        torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) φ
          (∑ s ∈ Finset.range j, ε ^ s • f_coeff s φ) -
        ε ^ j • (torusDirDeriv ω (e_coeff j) φ + torusDeriv e₀ φ (f_coeff j φ))) =o[𝓝 (0 : ℝ)]
        fun ε ↦ ε ^ j := by
      let Xj : ℝ → (Vec m →L[ℝ] Vec M) := fun ε ↦
        ∑ r ∈ Finset.range j, ε ^ r • torusDeriv (e_coeff r) φ
      let dX : ℝ → (Vec m →L[ℝ] Vec M) := fun ε ↦
        ∑ r ∈ Finset.Ico j (N + 1), ε ^ r • torusDeriv (e_coeff r) φ
      let Yj : ℝ → Vec m := fun ε ↦ ∑ s ∈ Finset.range j, ε ^ s • f_coeff s φ
      let dY : ℝ → Vec m := fun ε ↦ ∑ s ∈ Finset.Ico j (N + 1), ε ^ s • f_coeff s φ
      have hX_split (ε : ℝ) :
          torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ) φ =
            Xj ε + dX ε := by
        rw [torusDeriv_sum_smul (N + 1) e_coeff
          (fun r hr ↦ he r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))) φ ε]
        exact (Finset.sum_range_add_sum_Ico _ (hjN.trans (Nat.le_succ N))).symm
      have hY_split (ε : ℝ) : ∑ s ∈ Finset.range (N + 1), ε ^ s • f_coeff s φ = Yj ε + dY ε :=
        (Finset.sum_range_add_sum_Ico _ (hjN.trans (Nat.le_succ N))).symm
      have hXj_eq (ε : ℝ) :
          torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) φ = Xj ε :=
        torusDeriv_sum_smul j e_coeff (fun r hr ↦ he r ((Finset.mem_range.1 hr).le.trans hjN))
          φ ε
      have hdX_tail : (fun ε : ℝ ↦ dX ε - ε ^ j • torusDeriv (e_coeff j) φ) =o[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ j := by
        have heq : (fun ε : ℝ ↦ dX ε - ε ^ j • torusDeriv (e_coeff j) φ) =
            fun ε : ℝ ↦ ∑ r ∈ Finset.Ico (j + 1) (N + 1), ε ^ r • torusDeriv (e_coeff r) φ := by
          funext ε
          simp only [dX, sum_Ico_succ_left hjN (fun r ↦ ε ^ r • torusDeriv (e_coeff r) φ),
            add_sub_cancel_left]
        rw [heq]
        exact sum_Ico_pow_smul_isLittleO j (j + 1) (Nat.lt_succ_self j) N
          (fun r ↦ torusDeriv (e_coeff r) φ)
      have hdY_tail : (fun ε : ℝ ↦ dY ε - ε ^ j • f_coeff j φ) =o[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j := by
        have heq : (fun ε : ℝ ↦ dY ε - ε ^ j • f_coeff j φ) =
            fun ε : ℝ ↦ ∑ s ∈ Finset.Ico (j + 1) (N + 1), ε ^ s • f_coeff s φ := by
          funext ε
          simp only [dY, sum_Ico_succ_left hjN (fun s ↦ ε ^ s • f_coeff s φ), add_sub_cancel_left]
        rw [heq]
        exact sum_Ico_pow_smul_isLittleO j (j + 1) (Nat.lt_succ_self j) N (fun s ↦ f_coeff s φ)
      have hdX_O : dX =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j :=
        (hdX_tail.isBigO.add (isBigO_smul_const_self (fun ε : ℝ ↦ ε ^ j) _)).congr_left
          fun ε ↦ by abel
      have hdY_O : dY =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ j :=
        (hdY_tail.isBigO.add (isBigO_smul_const_self (fun ε : ℝ ↦ ε ^ j) _)).congr_left
          fun ε ↦ by abel
      have hXj_o1 : (fun ε : ℝ ↦ Xj ε - torusDeriv e₀ φ) =o[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
        he₀ ▸ sum_range_pow_smul_sub_zero_isLittleO_one hj1 (fun r ↦ torusDeriv (e_coeff r) φ)
      have hYj_o1 : (fun ε : ℝ ↦ Yj ε - f_coeff 0 φ) =o[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
        sum_range_pow_smul_sub_zero_isLittleO_one hj1 (fun s ↦ f_coeff s φ)
      have hdX_o1 : dX =o[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hc : Continuous dX :=
          continuous_finsetSum _ fun r _ ↦ (continuous_pow r).smul continuous_const
        have h0 : dX 0 = 0 := Finset.sum_eq_zero fun r hr ↦ by
          have hrpos : r ≠ 0 := by have := (Finset.mem_Ico.1 hr).1; omega
          simp [zero_pow hrpos]
        simpa [h0] using hc.tendsto 0
      have ht1 := clm_apply_isLittleO_left hXj_o1 hdY_O
      have ht2 : (fun ε : ℝ ↦ torusDeriv e₀ φ (dY ε - ε ^ j • f_coeff j φ)) =o[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ j := ((torusDeriv e₀ φ).isBigO_comp _ _).trans_isLittleO hdY_tail
      have ht3 := clm_apply_isLittleO_right hdX_O hYj_o1
      have ht4' :
          (fun ε : ℝ ↦ (dX ε - ε ^ j • torusDeriv (e_coeff j) φ) (f_coeff 0 φ)) =o[𝓝 (0 : ℝ)]
            fun ε ↦ ε ^ j := by
        have hnorm :
            (fun ε : ℝ ↦ (dX ε - ε ^ j • torusDeriv (e_coeff j) φ) (f_coeff 0 φ)) =O[𝓝 (0 : ℝ)]
              fun ε ↦ ‖dX ε - ε ^ j • torusDeriv (e_coeff j) φ‖ * ‖f_coeff 0 φ‖ :=
          Asymptotics.isBigO_of_le _ fun ε ↦ by
            simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              using ContinuousLinearMap.le_opNorm (dX ε - ε ^ j • torusDeriv (e_coeff j) φ)
                (f_coeff 0 φ)
        exact hnorm.trans_isLittleO
          ((hdX_tail.norm_left.mul_isBigO (Asymptotics.isBigO_const_one ℝ _ _)).congr_right
            fun _ ↦ mul_one _)
      have ht5 := clm_apply_isLittleO_left hdX_o1 hdY_O
      refine ((((ht1.add ht2).add ht3).add ht4').add ht5).congr_left fun ε ↦ ?_
      rw [hX_split ε, hY_split ε, hXj_eq ε]
      have hdir : torusDirDeriv ω (e_coeff j) φ = torusDeriv (e_coeff j) φ (f_coeff 0 φ) := by
        rw [hf₀, torusDirDeriv_eq_torusDeriv_apply ω (he j hjN)]
      rw [hdir]
      simp only [add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul, smul_add]
      abel
    have hψ_eq : ψ = fun ε ↦
        ((∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r (eN ε)) -
          (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r (ej ε)) -
          ε ^ j • fderiv ℝ (F_coeff 0) (e₀ φ) (e_coeff j φ)) -
        (torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ) φ
          (∑ s ∈ Finset.range (N + 1), ε ^ s • f_coeff s φ) -
          torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) φ
            (∑ s ∈ Finset.range j, ε ^ s • f_coeff s φ) -
          ε ^ j • (torusDirDeriv ω (e_coeff j) φ + torusDeriv e₀ φ (f_coeff j φ))) := by
      funext ε
      simp only [ψ, R, expr, lin, conjugacyOp_apply, Finset.sum_apply,
        Pi.smul_apply, linearizedConjugacyOp_apply, eN, ej, smul_add, smul_sub]
      abel
    rw [hψ_eq]; exact hF_total.sub hD_total
  have hψ_deriv := iteratedDeriv_eq_zero_of_isLittleO hψ_cd hψ_o j le_rfl
  have hsplit1 :=
    iteratedDeriv_sub (hR_cd.neg.contDiffAt (x := 0))
      ((hexpr_cd.sub hlin_cd).contDiffAt (x := 0)) (n := j)
  have hsplit2 :=
    iteratedDeriv_sub (hexpr_cd.contDiffAt (x := 0)) (hlin_cd.contDiffAt (x := 0)) (n := j)
  have hlin_deriv : iteratedDeriv j lin 0 =
      (j.factorial : ℝ) • linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) φ := by
    simp only [lin]
    have hite : (if j = j then j.factorial else 0) = j.factorial :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [iteratedDeriv_smul_const (contDiff_id.pow j).contDiffAt, iteratedDeriv_fun_pow_zero,
      hite]
  have hψ_pi : ψ = (fun x ↦ -R x) - fun x ↦ expr x - lin x := rfl
  have hsub_pi : (fun x ↦ expr x - lin x) = expr - lin := rfl
  rw [hψ_pi, hsplit1, hsub_pi, hsplit2, iteratedDeriv_fun_neg] at hψ_deriv
  have hR_val : iteratedDeriv j R 0 = iteratedDeriv j lin 0 - iteratedDeriv j expr 0 :=
    eq_of_sub_eq_zero <| calc
      iteratedDeriv j R 0 - (iteratedDeriv j lin 0 - iteratedDeriv j expr 0)
        = -(-iteratedDeriv j R 0 - (iteratedDeriv j expr 0 - iteratedDeriv j lin 0)) := by abel
      _ = 0 := neg_eq_zero.2 hψ_deriv
  rw [hR_val, hlin_deriv, iterInhomogeneity_def]
  rw [show expr = fun ε : ℝ ↦
      (∑ r ∈ Finset.range (j + 1), ε ^ r • F_coeff r)
        (∑ r ∈ Finset.range j, ε ^ r • e_coeff r φ) -
      torusDeriv (fun ψ ↦ ∑ r ∈ Finset.range j, ε ^ r • e_coeff r ψ) φ
        (∑ r ∈ Finset.range j, ε ^ r • f_coeff r φ) from rfl, smul_sub, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)), one_smul]

/-- Order-$N$ Taylor cancellation for the iterative scheme: if $(e_0, \omega)$ solves the
unperturbed conjugacy equation and $(e_j, {\bf f}_j)$ solve the linearized equations
$\mathfrak{c}(e_j, {\bf f}_j) = {\bf G}_j$ for $1 \le j \le N$, then all derivatives of order
$0, \dots, N$ of the truncated conjugacy residual vanish at $\varepsilon = 0$. -/
theorem linearizedConjugacyOp_add_eq_iteratedDeriv_conjugacyOp {m M : ℕ} (N : ℕ)
    (F_coeff : ℕ → Vec M → Vec M) (e_coeff : ℕ → Torus2Pi m → Vec M)
    (f_coeff : ℕ → Torus2Pi m → Vec m) {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    (he₀ : e_coeff 0 = e₀) (hf₀ : f_coeff 0 = fun _ ↦ ω)
    (h0 : conjugacyOp (F_coeff 0) e₀ (fun _ ↦ ω) = 0)
    (hF : ∀ r ≤ N, ContDiff ℝ N (F_coeff r))
    (he : ∀ r ≤ N, Differentiable ℝ (torusLift (e_coeff r)))
    (hsol : ∀ j, 1 ≤ j → j ≤ N →
      linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
        iterInhomogeneity F_coeff e_coeff f_coeff j)
    (φ : Torus2Pi m) (k : ℕ) (hk : k ≤ N) :
    iteratedDeriv k (fun ε : ℝ ↦
      conjugacyOp (fun x ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r x)
        (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ)
        (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • f_coeff r ψ) φ) 0 = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hzeroF : (fun x : Vec M ↦ ∑ r ∈ Finset.range (N + 1), (0 : ℝ) ^ r • F_coeff r x) =
        F_coeff 0 := funext fun x ↦ by simp [Finset.sum_range_succ']
    have hzeroe : (fun ψ : Torus2Pi m ↦ ∑ r ∈ Finset.range (N + 1), (0 : ℝ) ^ r • e_coeff r ψ) =
        e₀ := funext fun ψ ↦ by simp [Finset.sum_range_succ', he₀]
    have hzerof : (fun ψ : Torus2Pi m ↦ ∑ r ∈ Finset.range (N + 1), (0 : ℝ) ^ r • f_coeff r ψ) =
        fun _ ↦ ω := funext fun ψ ↦ by simp [Finset.sum_range_succ', hf₀]
    rw [iteratedDeriv_zero, hzeroF, hzeroe, hzerof]
    exact congrFun h0 φ
  · have hFr : ∀ r ≤ N, ContDiff ℝ k (F_coeff r) := fun r hr ↦
      (hF r hr).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_conjugacyOp_truncated N k hkpos hk F_coeff e_coeff f_coeff he₀ hf₀ hFr he φ,
      hsol k hkpos hk, sub_self, smul_zero]

/-- Under the hypotheses of `linearizedConjugacyOp_add_eq_iteratedDeriv_conjugacyOp` with
$C^{N+1}$ vector fields, the truncated conjugacy residual is $O(\varepsilon^{N+1})$ as
$\varepsilon \to 0$. -/
theorem conjugacyOp_truncated_isBigO {m M : ℕ} (N : ℕ)
    (F_coeff : ℕ → Vec M → Vec M) (e_coeff : ℕ → Torus2Pi m → Vec M)
    (f_coeff : ℕ → Torus2Pi m → Vec m) {e₀ : Torus2Pi m → Vec M} {ω : Vec m}
    (he₀ : e_coeff 0 = e₀) (hf₀ : f_coeff 0 = fun _ ↦ ω)
    (h0 : conjugacyOp (F_coeff 0) e₀ (fun _ ↦ ω) = 0)
    (hF : ∀ r ≤ N, ContDiff ℝ (N + 1) (F_coeff r))
    (he : ∀ r ≤ N, Differentiable ℝ (torusLift (e_coeff r)))
    (hsol : ∀ j, 1 ≤ j → j ≤ N →
      linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
        iterInhomogeneity F_coeff e_coeff f_coeff j)
    (φ : Torus2Pi m) :
    (fun ε : ℝ ↦
      conjugacyOp (fun x ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r x)
        (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ)
        (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • f_coeff r ψ) φ) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ (N + 1) := by
  let R : ℝ → Vec M := fun ε ↦
    conjugacyOp (fun x ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • F_coeff r x)
      (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • e_coeff r ψ)
      (fun ψ ↦ ∑ r ∈ Finset.range (N + 1), ε ^ r • f_coeff r ψ) φ
  have hR_cd : ContDiff ℝ (N + 1) R :=
    ((contDiff_truncated_torusDeriv N (N + 1) le_rfl e_coeff f_coeff he φ).of_le
      (mod_cast le_top)).sub (contDiff_truncated_field_comp N N (N + 1) le_rfl F_coeff e_coeff
      hF φ)
  have hrem : (fun ε : ℝ ↦ R ε - taylorWithinEval R (N + 1) Set.univ 0 ε) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ (N + 1) :=
    (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hR_cd).isBigO.congr_right fun ε ↦ by simp
  have htaylor : (fun ε : ℝ ↦ taylorWithinEval R (N + 1) Set.univ 0 ε) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ (N + 1) := by
    have heq : (fun ε : ℝ ↦ taylorWithinEval R (N + 1) Set.univ 0 ε) =
        fun ε : ℝ ↦ ε ^ (N + 1) • (((N + 1).factorial : ℝ)⁻¹ •
          iteratedDeriv (N + 1) R 0) := by
      funext ε; rw [taylor_within_apply, Finset.sum_range_succ]
      have hzero : ∑ k ∈ Finset.range (N + 1),
          ((Nat.factorial k : ℝ)⁻¹ * (ε - 0) ^ k) • iteratedDerivWithin k R Set.univ 0 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hFN : ∀ r ≤ N, ContDiff ℝ N (F_coeff r) := fun r hr ↦
            (hF r hr).of_le (by exact_mod_cast Nat.le_succ N)
          rw [iteratedDerivWithin_univ,
            linearizedConjugacyOp_add_eq_iteratedDeriv_conjugacyOp N F_coeff e_coeff f_coeff
              he₀ hf₀ h0 hFN he hsol φ k hkN, smul_zero]
      rw [hzero, zero_add, iteratedDerivWithin_univ, sub_zero, mul_comm, ← smul_smul]
    rw [heq]
    exact isBigO_smul_const_self (fun ε : ℝ ↦ ε ^ (N + 1)) _
  exact (hrem.add htaylor).congr_left fun ε ↦ by abel

end Papers.arxiv_2306_03320

end
