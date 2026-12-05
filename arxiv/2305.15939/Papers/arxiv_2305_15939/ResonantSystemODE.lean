module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_15939.ResonantLattice

import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Infinite-Dimensional Resonant Frequency System ODE

This module formalizes the infinite-dimensional resonant frequency system $(\mathcal{RFS})$ as a
bounded skew-symmetric linear evolution equation on $\ell^2(\mathbb{Z}^2, \mathbb{C})$
(`lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2`) driven by a real-valued potential profile in
$\ell^1(\mathbb{Z}^2, \mathbb{R})$ (`lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1`):

* construction of the bounded linear operator `rfsOp v` on $\ell^2(\mathbb{Z}^2, \mathbb{C})$, its
  norm estimate $\| \mathrm{rfsOp}(v)(a) \|_{\ell^2} \le 2 \|v\|_{\ell^1} \|a\|_{\ell^2}$,
  linearity in $v$, joint continuity of $(v, a) \mapsto \mathrm{rfsOp}(v)(a)$, and skew-symmetry
  $\mathrm{Re}\,\langle a, \mathrm{rfsOp}(v)(a) \rangle = 0$ for even potentials $v(-z) = v(z)$;
* coordinatewise-to-strong Bochner integral and time-derivative lift on $[0, \infty)$, yielding
  exact $\ell^2$ norm conservation $\|a(t)\|_{\ell^2} = \|a(0)\|_{\ell^2}$ for all $t \ge 0$;
* infinite-dimensional support invariance on $\Lambda' \cup \Sigma$ via orthogonal complement
  projection and the linear Volterra Grönwall inequality, together with the exact reduction of
  $(\mathcal{RFS})$ to the scalar resonant chain ODE system and an explicit
  time-varying non-vacuity witness.

## Main declarations

* **Bounded $(\mathcal{RFS})$ operator**:
  `Papers.arxiv_2305_15939.summable_rfsTerm_plus`,
  `Papers.arxiv_2305_15939.summable_rfsTerm_minus`,
  `Papers.arxiv_2305_15939.rfsOp`, `Papers.arxiv_2305_15939.rfsOp_def`,
  `Papers.arxiv_2305_15939.rfsOp_apply`, `Papers.arxiv_2305_15939.norm_rfsOp_le`,
  `Papers.arxiv_2305_15939.opNorm_rfsOp_le`, `Papers.arxiv_2305_15939.rfsOp_zero`,
  `Papers.arxiv_2305_15939.rfsOp_add`, `Papers.arxiv_2305_15939.rfsOp_neg`,
  `Papers.arxiv_2305_15939.rfsOp_sub`, `Papers.arxiv_2305_15939.continuous_rfsOp_uncurry`,
  `Papers.arxiv_2305_15939.re_inner_rfsOp_eq_zero`.
* **Coordinatewise-to-strong Bochner lift and $\ell^2$ conservation**:
  `Papers.arxiv_2305_15939.continuousOn_rfsOp_comp`,
  `Papers.arxiv_2305_15939.intervalIntegrable_rfsOp`,
  `Papers.arxiv_2305_15939.rfs_eq_add_integral`,
  `Papers.arxiv_2305_15939.hasDerivWithinAt_rfs_lp2`,
  `Papers.arxiv_2305_15939.norm_rfs_eq_of_hasDerivWithinAt`.
* **Infinite-dimensional support invariance, chain reduction, and witness**:
  `Papers.arxiv_2305_15939.rfsOp_apply_eq_zero_of_notMem`,
  `Papers.arxiv_2305_15939.rfsOp_apply_m`,
  `Papers.arxiv_2305_15939.rfsOp_apply_m_sub_l`,
  `Papers.arxiv_2305_15939.rfs_eq_zero_outside_support`,
  `Papers.arxiv_2305_15939.rfs_hasDerivWithinAt_chain`,
  `Papers.arxiv_2305_15939.exists_nontrivial_rfs_chain_solution`.

## Source correspondence

* `main.tex`:
  * Section 2.1, $(\mathcal{RFS})$ definition and $\ell^2$ norm conservation (ll. 186–197):
    `Papers.arxiv_2305_15939.rfsOp`, `Papers.arxiv_2305_15939.re_inner_rfsOp_eq_zero`,
    `Papers.arxiv_2305_15939.rfs_eq_add_integral`,
    `Papers.arxiv_2305_15939.hasDerivWithinAt_rfs_lp2`,
    `Papers.arxiv_2305_15939.norm_rfs_eq_of_hasDerivWithinAt`.
  * Section 2.3, Lemma 2.3 support invariance and reduced chain `\label{eqchill}` (ll. 243–283):
    `Papers.arxiv_2305_15939.rfs_eq_zero_outside_support`,
    `Papers.arxiv_2305_15939.rfs_hasDerivWithinAt_chain`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped DiscreteConvolution ENNReal InnerProductSpace NNReal

/-! ### 1. Bounded $(\mathcal{RFS})$ Operator `rfsOp` on $\ell^2(\mathbb{Z}^2, \mathbb{C})$ -/

private lemma summable_norm_sub_left (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (n : Fin 2 → ℤ) :
    Summable fun m : Fin 2 → ℤ ↦ ‖v (n - m)‖ := by
  have hv : Summable fun z : Fin 2 → ℤ ↦ ‖v z‖ := by simpa using (lp.memℓp v).summable one_pos
  exact (Equiv.subLeft n).summable_iff.mpr hv

private lemma norm_rfsFilterTerm_le (P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop)
    [∀ n m, Decidable (P n m)] (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) (n m : Fin 2 → ℤ) :
    ‖if P n m then a m * (v (n - m) : ℂ) else 0‖ ≤ ‖a m‖ * ‖v (n - m)‖ := by
  split_ifs <;> [rw [norm_mul, Complex.norm_real]; (rw [norm_zero]; positivity)]

private lemma summable_norm_rfsFilterTerm (P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop)
    [∀ n m, Decidable (P n m)] (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) (n : Fin 2 → ℤ) :
    Summable fun m : Fin 2 → ℤ ↦ ‖if P n m then a m * (v (n - m) : ℂ) else 0‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ (norm_rfsFilterTerm_le P v a n m).trans
      (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm two_ne_zero a m) (norm_nonneg _)))
    ((summable_norm_sub_left v n).mul_left ‖a‖)

private lemma summable_rfsFilterTerm (P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop)
    [∀ n m, Decidable (P n m)] (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) (n : Fin 2 → ℤ) :
    Summable fun m : Fin 2 → ℤ ↦ if P n m then a m * (v (n - m) : ℂ) else 0 :=
  .of_norm (summable_norm_rfsFilterTerm P v a n)

/-- Absolute summability of the plus-resonant interaction series at mode `n` for
`a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2` and `v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1`. -/
theorem summable_rfsTerm_plus (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) (n : Fin 2 → ℤ) :
    Summable fun m : Fin 2 → ℤ ↦
      if m ∈ gammaResPlus n then
        (a : (Fin 2 → ℤ) → ℂ) m * ((v : (Fin 2 → ℤ) → ℝ) (n - m) : ℂ)
      else 0 :=
  summable_rfsFilterTerm (fun n m ↦ m ∈ gammaResPlus n) v a n

/-- Absolute summability of the minus-resonant interaction series at mode `n` for
`a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2` and `v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1`. -/
theorem summable_rfsTerm_minus (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) (n : Fin 2 → ℤ) :
    Summable fun m : Fin 2 → ℤ ↦
      if m ∈ gammaResMinus n then
        (a : (Fin 2 → ℤ) → ℂ) m * ((v : (Fin 2 → ℤ) → ℝ) (n - m) : ℂ)
      else 0 :=
  summable_rfsFilterTerm (fun n m ↦ m ∈ gammaResMinus n) v a n

private lemma sum_sq_rfsFilter_le (P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop)
    [∀ n m, Decidable (P n m)] (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) (s : Finset (Fin 2 → ℤ)) :
    ∑ n ∈ s, ‖∑' m : Fin 2 → ℤ, if P n m then a m * (v (n - m) : ℂ) else 0‖ ^ 2 ≤
      (‖v‖ * ‖a‖) ^ 2 := by
  let f : (Fin 2 → ℤ) → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ‖a m‖
  let g : (Fin 2 → ℤ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ‖v z‖
  have hpt (n : Fin 2 → ℤ) :
      ENNReal.ofReal ‖∑' m : Fin 2 → ℤ, if P n m then a m * (v (n - m) : ℂ) else 0‖ ≤
        (f ⋆ᵣ₊ g) n := by
    have hs := summable_norm_rfsFilterTerm P v a n
    calc ENNReal.ofReal ‖∑' m : Fin 2 → ℤ, _‖
        ≤ ENNReal.ofReal (∑' m, ‖if P n m then a m * (v (n - m) : ℂ) else 0‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
      _ = ∑' m, ENNReal.ofReal ‖if P n m then a m * (v (n - m) : ℂ) else 0‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs
      _ ≤ ∑' m, f m * g (n - m) := _root_.tsum_le_tsum fun m ↦ by
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_rfsFilterTerm_le P v a n m)
      _ = ∑' y, f (n - y) * g y := by
          rw [← (Equiv.subLeft n).tsum_eq]; exact tsum_congr fun y ↦ by simp [Equiv.subLeft_apply]
      _ = (f ⋆ᵣ₊ g) n := (DiscreteConvolution.addRingConvolution_eq_tsum_sub f g n).symm
  have hv_sum : HasSum (fun z : Fin 2 → ℤ ↦ ‖v z‖) ‖v‖ := by simpa using lp.hasSum_norm one_pos v
  have ha_sum : HasSum (fun m : Fin 2 → ℤ ↦ ‖a m‖ ^ 2) (‖a‖ ^ 2) := by
    simpa using lp.hasSum_norm two_pos a
  have hg_tsum : ∑' z, g z = ENNReal.ofReal ‖v‖ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hv_sum.summable, hv_sum.tsum_eq]
  have hf_tsum : ∑' m, f m ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
    have hpow : (fun m ↦ f m ^ 2) = fun m ↦ ENNReal.ofReal (‖a m‖ ^ 2) :=
      funext fun m ↦ (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    rw [hpow, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ha_sum.summable,
      ha_sum.tsum_eq]
  refine (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  calc ∑ n ∈ s, ENNReal.ofReal (‖∑' m : Fin 2 → ℤ, _‖ ^ 2)
      ≤ ∑ n ∈ s, (f ⋆ᵣ₊ g) n ^ 2 := Finset.sum_le_sum fun n _ ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg _) 2]; exact pow_le_pow_left' (hpt n) 2
    _ ≤ ∑' n, (f ⋆ᵣ₊ g) n ^ 2 := sum_le_tsum s
    _ ≤ (∑' z, g z) ^ 2 * ∑' m, f m ^ 2 := DiscreteConvolution.tsum_addRingConvolution_sq_le f g
    _ = ENNReal.ofReal ((‖v‖ * ‖a‖) ^ 2) := by
        rw [hg_tsum, hf_tsum, ← ENNReal.ofReal_pow (norm_nonneg v) 2,
          ← ENNReal.ofReal_mul (sq_nonneg ‖v‖), mul_pow]

private def rfsFilterCLM (P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop) [∀ n m, Decidable (P n m)]
    (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) :
    lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        ⟨fun n ↦ ∑' m : Fin 2 → ℤ, if P n m then a m * (v (n - m) : ℂ) else 0,
          memℓp_gen' (C := (‖v‖ * ‖a‖) ^ 2) fun s ↦ by
            simpa using sum_sq_rfsFilter_le P v a s⟩
      map_add' := fun a₁ a₂ ↦ by
        apply lp.ext
        conv_rhs => rw [lp.coeFn_add]
        ext n
        change (∑' m, if P n m then (a₁ + a₂) m * (v (n - m) : ℂ) else 0) =
          (∑' m, if P n m then a₁ m * (v (n - m) : ℂ) else 0) +
          (∑' m, if P n m then a₂ m * (v (n - m) : ℂ) else 0)
        rw [← (summable_rfsFilterTerm P v a₁ n).tsum_add (summable_rfsFilterTerm P v a₂ n)]
        exact tsum_congr fun m ↦ by rw [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp [add_mul]
      map_smul' := fun c a ↦ by
        apply lp.ext
        conv_rhs => dsimp only [RingHom.id_apply]; rw [lp.coeFn_smul]
        ext n
        change (∑' m, if P n m then (c • a) m * (v (n - m) : ℂ) else 0) =
          c * ∑' m, if P n m then a m * (v (n - m) : ℂ) else 0
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_assoc] }
    ‖v‖
    (fun a ↦ lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg (norm_nonneg v) (norm_nonneg a))
      fun s ↦ by simpa using sum_sq_rfsFilter_le P v a s)

private lemma norm_rfsFilterCLM_le (P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop)
    [∀ n m, Decidable (P n m)] (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    ‖rfsFilterCLM P v a‖ ≤ ‖v‖ * ‖a‖ :=
  (rfsFilterCLM P v).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _) a

/-- Bounded continuous linear operator on `lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2` associated with the
resonant frequency interaction potential `v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1`, mapping `a` at
mode `n` to the difference of its plus-resonant and minus-resonant convolution series. -/
def rfsOp (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) :
    lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  rfsFilterCLM (fun n m ↦ m ∈ gammaResPlus n) v -
    rfsFilterCLM (fun n m ↦ m ∈ gammaResMinus n) v

/-- Function-level defining equality for `rfsOp`. -/
theorem rfsOp_def (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    (rfsOp v a : (Fin 2 → ℤ) → ℂ) = fun n ↦
      (∑' m : Fin 2 → ℤ,
        if m ∈ gammaResPlus n then
          (a : (Fin 2 → ℤ) → ℂ) m * ((v : (Fin 2 → ℤ) → ℝ) (n - m) : ℂ)
        else 0) -
      (∑' m : Fin 2 → ℤ,
        if m ∈ gammaResMinus n then
          (a : (Fin 2 → ℤ) → ℂ) m * ((v : (Fin 2 → ℤ) → ℝ) (n - m) : ℂ)
        else 0) := by rfl

/-- Coordinate evaluation of `rfsOp v a` at lattice mode `n`. -/
@[simp, grind =]
theorem rfsOp_apply (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2)
    (n : Fin 2 → ℤ) :
    (rfsOp v a : (Fin 2 → ℤ) → ℂ) n =
      (∑' m : Fin 2 → ℤ,
        if m ∈ gammaResPlus n then
          (a : (Fin 2 → ℤ) → ℂ) m * ((v : (Fin 2 → ℤ) → ℝ) (n - m) : ℂ)
        else 0) -
      (∑' m : Fin 2 → ℤ,
        if m ∈ gammaResMinus n then
          (a : (Fin 2 → ℤ) → ℂ) m * ((v : (Fin 2 → ℤ) → ℝ) (n - m) : ℂ)
        else 0) := by rfl

/-- Pointwise $\ell^2$ norm bound `‖rfsOp v a‖ ≤ 2 * ‖v‖ * ‖a‖` for `rfsOp`. -/
theorem norm_rfsOp_le (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    ‖rfsOp v a‖ ≤ 2 * ‖v‖ * ‖a‖ := by
  have hp := norm_rfsFilterCLM_le (fun n m ↦ m ∈ gammaResPlus n) v a
  have hm := norm_rfsFilterCLM_le (fun n m ↦ m ∈ gammaResMinus n) v a
  rw [rfsOp, sub_apply]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Operator norm bound `‖rfsOp v‖ ≤ 2 * ‖v‖`. -/
theorem opNorm_rfsOp_le (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) :
    ‖rfsOp v‖ ≤ 2 * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_rfsOp_le v)

/-- Vanishing of `rfsOp` at zero potential. -/
@[simp, grind =]
theorem rfsOp_zero : rfsOp 0 = 0 := by
  ext a n; simp

/-- Additivity of `rfsOp` in the potential `v`. -/
theorem rfsOp_add (v₁ v₂ : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    rfsOp (v₁ + v₂) a = rfsOp v₁ a + rfsOp v₂ a := by
  ext n
  simp only [rfsOp_apply, lp.coeFn_add, Pi.add_apply, Complex.ofReal_add]
  have hsplit (P : (Fin 2 → ℤ) → Prop) [DecidablePred P]
      (hs₁ : Summable fun m : Fin 2 → ℤ ↦ if P m then a m * (v₁ (n - m) : ℂ) else 0)
      (hs₂ : Summable fun m : Fin 2 → ℤ ↦ if P m then a m * (v₂ (n - m) : ℂ) else 0) :
      (∑' m : Fin 2 → ℤ,
        if P m then a m * ((v₁ (n - m) : ℂ) + (v₂ (n - m) : ℂ)) else 0) =
      (∑' m : Fin 2 → ℤ, if P m then a m * (v₁ (n - m) : ℂ) else 0) +
      (∑' m : Fin 2 → ℤ, if P m then a m * (v₂ (n - m) : ℂ) else 0) := by
    rw [← hs₁.tsum_add hs₂]; exact tsum_congr fun m ↦ by split_ifs <;> simp [mul_add]
  rw [hsplit _ (summable_rfsTerm_plus v₁ a n) (summable_rfsTerm_plus v₂ a n),
    hsplit _ (summable_rfsTerm_minus v₁ a n) (summable_rfsTerm_minus v₂ a n)]
  ring

/-- Negation equivariance of `rfsOp` in the potential `v`. -/
@[simp, grind =]
theorem rfsOp_neg (v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    rfsOp (-v) a = -rfsOp v a := by
  rw [← sub_eq_zero, sub_neg_eq_add, ← rfsOp_add, neg_add_cancel, rfsOp_zero]; rfl

/-- Subtraction law `rfsOp (v₁ - v₂) a = rfsOp v₁ a - rfsOp v₂ a` in the potential `v`. -/
theorem rfsOp_sub (v₁ v₂ : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    rfsOp (v₁ - v₂) a = rfsOp v₁ a - rfsOp v₂ a := by
  rw [sub_eq_add_neg, rfsOp_add, rfsOp_neg, sub_eq_add_neg]

private lemma dist_rfsOp_lt {v₀ v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1}
    {a₀ a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2} {ε : ℝ} (hε : 0 < ε)
    (hv : dist v v₀ < min 1 (ε / (2 * (2 * (‖v₀‖ + 1 + ‖a₀‖)))))
    (ha : dist a a₀ < min 1 (ε / (2 * (2 * (‖v₀‖ + 1 + ‖a₀‖))))) :
    dist (rfsOp v a) (rfsOp v₀ a₀) < ε := by
  let M : ℝ := 2 * (‖v₀‖ + 1 + ‖a₀‖)
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  rw [dist_eq_norm] at hv ha ⊢
  have hv_le : ‖v‖ ≤ ‖v₀‖ + 1 := by
    linarith [norm_sub_norm_le v v₀, hv.trans_le (min_le_left _ _)]
  have hsplit : rfsOp v a - rfsOp v₀ a₀ = rfsOp v (a - a₀) + rfsOp (v - v₀) a₀ := by
    rw [map_sub, rfsOp_sub]; abel
  rw [hsplit]
  calc ‖rfsOp v (a - a₀) + rfsOp (v - v₀) a₀‖
      ≤ ‖rfsOp v (a - a₀)‖ + ‖rfsOp (v - v₀) a₀‖ := norm_add_le _ _
    _ ≤ 2 * ‖v‖ * ‖a - a₀‖ + 2 * ‖v - v₀‖ * ‖a₀‖ :=
        add_le_add (norm_rfsOp_le _ _) (norm_rfsOp_le _ _)
    _ ≤ 2 * (‖v₀‖ + 1) * δ + 2 * δ * ‖a₀‖ := by gcongr
    _ = M * δ := by dsimp only [M]; ring
    _ ≤ M * (ε / (2 * M)) := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

/-- Joint continuity of `(v, a) ↦ rfsOp v a` on
`lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1 × lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2`. -/
theorem continuous_rfsOp_uncurry :
    Continuous fun p : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1 × lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 ↦
      rfsOp p.1 p.2 := by
  rw [Metric.continuous_iff]
  intro ⟨v₀, a₀⟩ ε hε
  refine ⟨min 1 (ε / (2 * (2 * (‖v₀‖ + 1 + ‖a₀‖)))), lt_min zero_lt_one (by positivity),
    fun ⟨v, a⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  exact dist_rfsOp_lt hε hdist.1 hdist.2

/-- Skew-symmetry of `rfsOp v`: for every even potential `v` satisfying `v (-z) = v z`, the
inner product `⟪a, rfsOp v a⟫_ℂ` has zero real part for every `a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2`. -/
theorem re_inner_rfsOp_eq_zero {v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1}
    (hv : ∀ z : Fin 2 → ℤ, (v : (Fin 2 → ℤ) → ℝ) (-z) = (v : (Fin 2 → ℤ) → ℝ) z)
    (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    (⟪a, rfsOp v a⟫_ℂ).re = 0 := by
  let aFin : Finset (Fin 2 → ℤ) → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
    fun F ↦ ∑ i ∈ F, lp.single 2 i (a i)
  have htend : Tendsto aFin atTop (𝓝 a) :=
    lp.hasSum_single (ENNReal.ofNat_ne_top (n := 2)) a
  have hfin_apply (F : Finset (Fin 2 → ℤ)) (m : Fin 2 → ℤ) :
      aFin F m = if m ∈ F then a m else 0 := by
    simp only [aFin, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
  have htsum (F : Finset (Fin 2 → ℤ)) (n : Fin 2 → ℤ) (P : (Fin 2 → ℤ) → Prop) [DecidablePred P] :
      (∑' x : Fin 2 → ℤ, if P x then aFin F x * (v (n - x) : ℂ) else 0) =
        ∑ x ∈ F with P x, a x * (v (n - x) : ℂ) := by
    rw [tsum_eq_sum (s := F) fun x hx ↦ by simp [hfin_apply, hx], Finset.sum_filter]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [hfin_apply, hx]
  have hzero (F : Finset (Fin 2 → ℤ)) : (⟪aFin F, rfsOp v (aFin F)⟫_ℂ).re = 0 := by
    have hinner : ⟪aFin F, rfsOp v (aFin F)⟫_ℂ =
        ∑ n ∈ F, starRingEnd ℂ (a n) *
          ((∑ x ∈ F with x ∈ gammaResPlus n, a x * (v (n - x) : ℂ)) -
           (∑ x ∈ F with x ∈ gammaResMinus n, a x * (v (n - x) : ℂ))) := by
      conv_lhs => rw [show aFin F = ∑ n ∈ F, lp.single 2 n (a n) from rfl, sum_inner]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [lp.inner_single_left, RCLike.inner_apply, mul_comm, rfsOp_apply,
        htsum F n (· ∈ gammaResPlus n), htsum F n (· ∈ gammaResMinus n)]
    rw [hinner]
    exact re_sum_conj_mul_rfs_eq_zero F a v hv
  have hlim : Tendsto (fun F ↦ (⟪aFin F, rfsOp v (aFin F)⟫_ℂ).re) atTop
      (𝓝 (⟪a, rfsOp v a⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (htend.inner ((rfsOp v).continuous.tendsto a |>.comp htend))
  exact tendsto_nhds_unique hlim (by simpa only [hzero] using tendsto_const_nhds)

/-! ### 2. Coordinatewise-to-Strong Bochner Lift and Infinite-Dimensional $\ell^2$ Conservation -/

/-- Continuity of `t ↦ rfsOp (v t) (a t)` on a set `s` when `v` and `a` are continuous on `s`. -/
theorem continuousOn_rfsOp_comp {s : Set ℝ} {v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1}
    {a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2} (hv : ContinuousOn v s) (ha : ContinuousOn a s) :
    ContinuousOn (fun t ↦ rfsOp (v t) (a t)) s := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hδ : 0 < min 1 (ε / (2 * (2 * (‖v t‖ + 1 + ‖a t‖)))) :=
    lt_min zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁, hv'⟩ := Metric.continuousWithinAt_iff.mp (hv t ht) _ hδ
  obtain ⟨δ₂, hδ₂, ha'⟩ := Metric.continuousWithinAt_iff.mp (ha t ht) _ hδ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist ↦ ?_⟩
  rw [lt_min_iff] at hdist
  exact dist_rfsOp_lt hε (hv' hτ hdist.1) (ha' hτ hdist.2)

/-- Interval integrability of `s ↦ rfsOp (v s) (a s)` on `[0, t]` (`0 ≤ t`) for `v` and `a`
continuous on `Ici 0`. -/
theorem intervalIntegrable_rfsOp {v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1}
    {a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (hv : ContinuousOn v (Ici 0)) (ha : ContinuousOn a (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ rfsOp (v s) (a s)) volume 0 t := by
  refine ((continuousOn_rfsOp_comp hv ha).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le ht]
  exact fun x hx ↦ hx.1

/-- Bochner integral representation `a t = a 0 + ∫ s in 0..t, rfsOp (v s) (a s)` for any
continuous curves `v` and `a` on `[0, ∞)` satisfying the resonant frequency system
coordinatewise on `[0, ∞)`. -/
theorem rfs_eq_add_integral {v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1}
    {a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (hv : ContinuousOn v (Ici 0)) (ha : ContinuousOn a (Ici 0))
    (hderiv : ∀ (n : Fin 2 → ℤ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) n)
        ((rfsOp (v t) (a t) : (Fin 2 → ℤ) → ℂ) n) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    a t = a 0 + ∫ s in (0 : ℝ)..t, rfsOp (v s) (a s) := by
  have hint := intervalIntegrable_rfsOp hv ha ht
  have hF_cont := continuousOn_rfsOp_comp hv ha
  ext n
  let ev : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℝ] ℂ := lp.evalCLM ℝ (fun _ : Fin 2 → ℤ ↦ ℂ) 2 n
  have hev_apply (u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) : ev u = u n := rfl
  have hcomm : (∫ s in (0 : ℝ)..t, rfsOp (v s) (a s) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) n =
      ∫ s in (0 : ℝ)..t, rfsOp (v s) (a s) n := by
    rw [← hev_apply, ← ev.intervalIntegral_comp_comm hint]; rfl
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := fun x hx ↦ hx.1
  have hg_cont : ContinuousOn (fun τ ↦ a τ n) (Icc 0 t) :=
    (ev.continuous.comp_continuousOn ha).mono hsub
  have hg'_int : IntervalIntegrable (fun s ↦ rfsOp (v s) (a s) n) volume 0 t := by
    refine ((ev.continuous.comp_continuousOn hF_cont).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le ht]; exact hsub
  have hdiff : ∀ x ∈ Ioo 0 t, HasDerivAt (fun τ ↦ a τ n) (rfsOp (v x) (a x) n) x :=
    fun x hx ↦ (hderiv n x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hdiff hg'_int
  rw [lp.coeFn_add, Pi.add_apply, hcomm, hftc, add_sub_cancel]

/-- Strong Hilbert-space time differentiability `HasDerivWithinAt a (rfsOp (v t) (a t)) (Ici 0) t`
in `lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2` lifted from coordinatewise differentiability. -/
theorem hasDerivWithinAt_rfs_lp2 {v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1}
    {a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (hv : ContinuousOn v (Ici 0)) (ha : ContinuousOn a (Ici 0))
    (hderiv : ∀ (n : Fin 2 → ℤ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) n)
        ((rfsOp (v t) (a t) : (Fin 2 → ℤ) → ℂ) n) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt a (rfsOp (v t) (a t)) (Ici 0) t := by
  let T : ℝ := t + 1
  have htI : t ∈ Icc 0 T := ⟨ht, by dsimp only [T]; linarith⟩
  have : Fact (t ∈ Icc 0 T) := ⟨htI⟩
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := fun x hx ↦ hx.1
  have hF_cont : ContinuousOn (fun s ↦ rfsOp (v s) (a s)) (Icc 0 T) :=
    (continuousOn_rfsOp_comp hv ha).mono hsub
  have hmeas := hF_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
  have hint_der : HasDerivWithinAt (fun τ ↦ a 0 + ∫ s in (0 : ℝ)..τ, rfsOp (v s) (a s))
      (rfsOp (v t) (a t)) (Icc 0 T) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
      (intervalIntegrable_rfsOp hv ha ht) hmeas (hF_cont t htI)).const_add (a 0)
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio T, Iio_mem_nhds (by dsimp only [T]; linarith), fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hint_der.mono_of_mem_nhdsWithin hnhds).congr
    (fun τ hτ ↦ rfs_eq_add_integral hv ha hderiv hτ) (rfs_eq_add_integral hv ha hderiv ht)

/-- Exact infinite-dimensional $\ell^2$ norm conservation `‖a t‖ = ‖a 0‖` for all `t ≥ 0` when `a`
solves the resonant frequency system on `[0, ∞)` with an even real potential `v t (-z) = v t z`. -/
theorem norm_rfs_eq_of_hasDerivWithinAt {v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1}
    {a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (hv : ContinuousOn v (Ici 0)) (ha : ContinuousOn a (Ici 0))
    (hderiv : ∀ (n : Fin 2 → ℤ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) n)
        ((rfsOp (v t) (a t) : (Fin 2 → ℤ) → ℂ) n) (Ici 0) t)
    (hvsym : ∀ t ≥ 0, ∀ z : Fin 2 → ℤ,
      (v t : (Fin 2 → ℤ) → ℝ) (-z) = (v t : (Fin 2 → ℤ) → ℝ) z)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖a t‖ = ‖a 0‖ := by
  let φ : ℝ → ℝ := fun s ↦ ‖a s‖ ^ 2
  have hφ_eq (s : ℝ) : φ s = (⟪a s, a s⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) (a s)
  have hφ_der : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt φ 0 (Ici 0) τ := fun τ hτ ↦ by
    have hd := hasDerivWithinAt_rfs_lp2 hv ha hderiv hτ
    have hin := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ (hd.inner ℂ hd)
    have hzero : Complex.reCLM (⟪a τ, rfsOp (v τ) (a τ)⟫_ℂ + ⟪rfsOp (v τ) (a τ), a τ⟫_ℂ) = 0 := by
      rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (rfsOp (v τ) (a τ)) (a τ),
        Complex.conj_re, re_inner_rfsOp_eq_zero (hvsym τ hτ) (a τ), add_zero]
    exact (hin.congr (fun s _ ↦ hφ_eq s) (hφ_eq τ)).congr_deriv hzero
  have hφ_cont : ContinuousOn φ (Icc 0 t) := (ha.norm.pow 2).mono fun x hx ↦ hx.1
  have hφ_diff : ∀ x ∈ Ioo 0 t, HasDerivAt φ 0 x := fun x hx ↦
    (hφ_der x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hφ_cont hφ_diff
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hftc.symm)

/-! ### 3. Infinite-Dimensional ODE Support Invariance, Chain Reduction, and Witness -/

/-- Algebraic support invariance of `rfsOp`: if `a` vanishes outside
`lambdaPrimeSet m ∪ sigmaSet m l` and `v` vanishes outside `lambdaSet l`, then `rfsOp v a`
vanishes at every mode `n ∉ lambdaPrimeSet m ∪ sigmaSet m l`. -/
theorem rfsOp_apply_eq_zero_of_notMem {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l]
    {v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1} {a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (ha : ∀ x ∉ lambdaPrimeSet m ∪ sigmaSet m l, (a : (Fin 2 → ℤ) → ℂ) x = 0)
    (hv : ∀ z ∉ lambdaSet l, (v : (Fin 2 → ℤ) → ℝ) z = 0)
    {n : Fin 2 → ℤ} (hn : n ∉ lambdaPrimeSet m ∪ sigmaSet m l) :
    (rfsOp v a : (Fin 2 → ℤ) → ℂ) n = 0 := by
  have hvC : ∀ z ∉ lambdaSet l, (v z : ℂ) = 0 := fun z hz ↦ by rw [hv z hz, Complex.ofReal_zero]
  rw [rfsOp_apply]
  have hp : (∑' x : Fin 2 → ℤ, if x ∈ gammaResPlus n then a x * (v (n - x) : ℂ) else 0) = 0 := by
    convert tsum_zero with x
    split_ifs with hx <;> [exact rfsStepZeroOutside ha hvC hn x (Or.inl hx); rfl]
  have hm : (∑' x : Fin 2 → ℤ, if x ∈ gammaResMinus n then a x * (v (n - x) : ℂ) else 0) = 0 := by
    convert tsum_zero with x
    split_ifs with hx <;> [exact rfsStepZeroOutside ha hvC hn x (Or.inr hx); rfl]
  rw [hp, hm, sub_zero]

/-- Exact evaluation of `rfsOp v a` at a primary resonant mode `m k` when `a` vanishes outside
`lambdaPrimeSet m ∪ sigmaSet m l` and `v` is even and vanishes outside `lambdaSet l`. -/
theorem rfsOp_apply_m {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l]
    {v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1} {a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (ha : ∀ x ∉ lambdaPrimeSet m ∪ sigmaSet m l, (a : (Fin 2 → ℤ) → ℂ) x = 0)
    (hv : ∀ z ∉ lambdaSet l, (v : (Fin 2 → ℤ) → ℝ) z = 0)
    (hvsym : ∀ z : Fin 2 → ℤ, (v : (Fin 2 → ℤ) → ℝ) (-z) = (v : (Fin 2 → ℤ) → ℝ) z)
    (k : ℕ) :
    (rfsOp v a : (Fin 2 → ℤ) → ℂ) (m k) =
      (if k = 0 then 0 else
        (a : (Fin 2 → ℤ) → ℂ) (m (k - 1)) * ((v : (Fin 2 → ℤ) → ℝ) (l (k - 1)) : ℂ)) -
      (a : (Fin 2 → ℤ) → ℂ) (m (k + 1)) * ((v : (Fin 2 → ℤ) → ℝ) (l k) : ℂ) -
      (a : (Fin 2 → ℤ) → ℂ) (m k - l k) * ((v : (Fin 2 → ℤ) → ℝ) (l k) : ℂ) := by
  have hvC : ∀ z ∉ lambdaSet l, (v z : ℂ) = 0 := fun z hz ↦ by rw [hv z hz, Complex.ofReal_zero]
  have hvsymC : ∀ z : Fin 2 → ℤ, (v (-z) : ℂ) = (v z : ℂ) := fun z ↦ by rw [hvsym z]
  let F : Finset (Fin 2 → ℤ) := {m (k - 1), m (k + 1), m k - l k}
  rw [rfsOp_apply]
  have hp : (∑' x : Fin 2 → ℤ, if x ∈ gammaResPlus (m k) then a x * (v (m k - x) : ℂ) else 0) =
      ∑ x ∈ F with x ∈ gammaResPlus (m k), a x * (v (m k - x) : ℂ) := by
    rw [tsum_eq_sum (s := F) fun x hxF ↦ ?_, Finset.sum_filter]
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
    split_ifs with hx <;>
      [exact rfsTerm_gammaResPlus_m_eq_zero_of_ne ha hvC k hx (Or.inr hxF.1); rfl]
  have hm : (∑' x : Fin 2 → ℤ, if x ∈ gammaResMinus (m k) then a x * (v (m k - x) : ℂ) else 0) =
      ∑ x ∈ F with x ∈ gammaResMinus (m k), a x * (v (m k - x) : ℂ) := by
    rw [tsum_eq_sum (s := F) fun x hxF ↦ ?_, Finset.sum_filter]
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
    split_ifs with hx <;>
      [exact rfsTerm_gammaResMinus_m_eq_zero_of_ne ha hvC k hx hxF.2.1 hxF.2.2; rfl]
  rw [hp, hm]
  exact rfsSum_m_eq ha hvC hvsymC F k (fun _ ↦ by simp [F]) (by simp [F]) (by simp [F])

/-- Exact evaluation of `rfsOp v a` at a secondary resonant mode `m k - l k` when `a` vanishes
outside `lambdaPrimeSet m ∪ sigmaSet m l` and `v` is even and vanishes outside `lambdaSet l`. -/
theorem rfsOp_apply_m_sub_l {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l]
    {v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1} {a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (ha : ∀ x ∉ lambdaPrimeSet m ∪ sigmaSet m l, (a : (Fin 2 → ℤ) → ℂ) x = 0)
    (hv : ∀ z ∉ lambdaSet l, (v : (Fin 2 → ℤ) → ℝ) z = 0)
    (hvsym : ∀ z : Fin 2 → ℤ, (v : (Fin 2 → ℤ) → ℝ) (-z) = (v : (Fin 2 → ℤ) → ℝ) z)
    (k : ℕ) :
    (rfsOp v a : (Fin 2 → ℤ) → ℂ) (m k - l k) =
      (a : (Fin 2 → ℤ) → ℂ) (m k) * ((v : (Fin 2 → ℤ) → ℝ) (l k) : ℂ) := by
  have hvC : ∀ z ∉ lambdaSet l, (v z : ℂ) = 0 := fun z hz ↦ by rw [hv z hz, Complex.ofReal_zero]
  have hvsymC : ∀ z : Fin 2 → ℤ, (v (-z) : ℂ) = (v z : ℂ) := fun z ↦ by rw [hvsym z]
  let F : Finset (Fin 2 → ℤ) := {m k}
  rw [rfsOp_apply]
  have hp : (∑' x : Fin 2 → ℤ,
      if x ∈ gammaResPlus (m k - l k) then a x * (v (m k - l k - x) : ℂ) else 0) =
      ∑ x ∈ F with x ∈ gammaResPlus (m k - l k), a x * (v (m k - l k - x) : ℂ) := by
    rw [tsum_eq_sum (s := F) fun x hxF ↦ ?_, Finset.sum_filter]
    rw [Finset.mem_singleton] at hxF
    split_ifs with hx <;> [exact rfsTerm_gammaResPlus_m_sub_l_eq_zero_of_ne ha hvC k hx hxF; rfl]
  have hm : (∑' x : Fin 2 → ℤ,
      if x ∈ gammaResMinus (m k - l k) then a x * (v (m k - l k - x) : ℂ) else 0) =
      ∑ x ∈ F with x ∈ gammaResMinus (m k - l k), a x * (v (m k - l k - x) : ℂ) := by
    rw [tsum_eq_sum (s := F) fun x _ ↦ ?_, Finset.sum_filter]
    split_ifs with hx <;> [exact rfsTerm_gammaResMinus_m_sub_l_eq_zero hvC k x hx; rfl]
  rw [hp, hm]
  exact rfsSum_m_sub_l_eq ha hvC hvsymC F k (Finset.mem_singleton_self _)

private def projOutCLM (S : Set (Fin 2 → ℤ)) :
    lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := by
  classical
  exact LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ if n ∈ S then 0 else u n,
        (lp.memℓp u).mono' fun n ↦ by split_ifs <;> simp⟩
      map_add' := fun u₁ u₂ ↦ by
        apply lp.ext
        conv_rhs => rw [lp.coeFn_add]
        ext n
        change (if n ∈ S then 0 else (u₁ + u₂) n) =
          (if n ∈ S then 0 else u₁ n) + (if n ∈ S then 0 else u₂ n)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        apply lp.ext
        conv_rhs => dsimp only [RingHom.id_apply]; rw [lp.coeFn_smul]
        ext n
        change (if n ∈ S then 0 else (c • u) n) = c * (if n ∈ S then 0 else u n)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
    1
    (fun u ↦ by
      rw [one_mul]
      refine lp.norm_mono two_ne_zero fun n ↦ ?_
      change ‖if n ∈ S then (0 : ℂ) else u n‖ ≤ ‖u n‖
      split_ifs <;> simp)

private lemma projOutCLM_apply (S : Set (Fin 2 → ℤ)) (u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2)
    (n : Fin 2 → ℤ) :
    projOutCLM S u n = @ite _ (n ∈ S) (Classical.propDecidable _) 0 (u n) := by
  classical rfl

private lemma norm_projOutCLM_le (S : Set (Fin 2 → ℤ)) (u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    ‖projOutCLM S u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (projOutCLM S).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

private lemma projOutCLM_rfsOp_eq {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l]
    {v : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1} (hv : ∀ z ∉ lambdaSet l, v z = 0)
    (u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    projOutCLM (lambdaPrimeSet m ∪ sigmaSet m l) (rfsOp v u) =
      projOutCLM (lambdaPrimeSet m ∪ sigmaSet m l)
        (rfsOp v (projOutCLM (lambdaPrimeSet m ∪ sigmaSet m l) u)) := by
  classical
  set S := lambdaPrimeSet m ∪ sigmaSet m l
  have hsub_supp : ∀ x ∉ S, (u - projOutCLM S u) x = 0 := fun x hx ↦ by
    simp [projOutCLM_apply, hx]
  ext n
  by_cases hn : n ∈ S
  · simp [projOutCLM_apply, hn]
  · simp only [projOutCLM_apply, hn, ↓reduceIte]
    rw [← sub_eq_zero, ← Pi.sub_apply, ← lp.coeFn_sub, ← map_sub]
    exact rfsOp_apply_eq_zero_of_notMem hsub_supp hv hn

/-- Infinite-dimensional support invariance: if `v` is continuous on `[0, ∞)` and supported in
`lambdaSet l` for all `t ≥ 0`, and `a` is continuous on `[0, ∞)` and solves the resonant
frequency system coordinatewise on `[0, ∞)` with `a 0` supported in
`lambdaPrimeSet m ∪ sigmaSet m l`, then `a t` remains supported in
`lambdaPrimeSet m ∪ sigmaSet m l` for all `t ≥ 0`. -/
theorem rfs_eq_zero_outside_support {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l]
    {v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1} {a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (hv : ContinuousOn v (Ici 0)) (ha : ContinuousOn a (Ici 0))
    (hderiv : ∀ (n : Fin 2 → ℤ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) n)
        ((rfsOp (v t) (a t) : (Fin 2 → ℤ) → ℂ) n) (Ici 0) t)
    (ha0 : ∀ n ∉ lambdaPrimeSet m ∪ sigmaSet m l, (a 0 : (Fin 2 → ℤ) → ℂ) n = 0)
    (hv_supp : ∀ t ≥ 0, ∀ z ∉ lambdaSet l, (v t : (Fin 2 → ℤ) → ℝ) z = 0)
    {t : ℝ} (ht : 0 ≤ t) {n : Fin 2 → ℤ} (hn : n ∉ lambdaPrimeSet m ∪ sigmaSet m l) :
    (a t : (Fin 2 → ℤ) → ℂ) n = 0 := by
  set S := lambdaPrimeSet m ∪ sigmaSet m l
  let P : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℝ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
    (projOutCLM S).restrictScalars ℝ
  let w : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := fun τ ↦ projOutCLM S (a τ)
  have hw0 : w 0 = 0 := by
    ext x; classical simp only [w, projOutCLM_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hx <;> [rfl; exact ha0 x hx]
  have hw_cont : ContinuousOn w (Ici 0) :=
    (projOutCLM S).continuous.comp_continuousOn ha
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.mono (fun x hx ↦ hx.1 : Icc 0 t ⊆ Ici 0))
  let M : ℝ := 2 * max B 0
  have hM : 0 ≤ M := by positivity
  have hineq : ∀ r ∈ Icc 0 t, ‖w r‖ ≤ 0 + M * ∫ s in (0 : ℝ)..r, ‖w s‖ := fun r hr ↦ by
    have hsub_r : uIcc 0 r ⊆ Icc 0 t := by
      rw [Set.uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have hr_int := intervalIntegrable_rfsOp hv ha hr.1
    have hwr : w r = ∫ s in (0 : ℝ)..r, projOutCLM S (rfsOp (v s) (w s)) := by
      have hap := congrArg P (rfs_eq_add_integral hv ha hderiv hr.1)
      rw [map_add, ← P.intervalIntegral_comp_comm hr_int] at hap
      change w r = w 0 + ∫ s in (0 : ℝ)..r, projOutCLM S (rfsOp (v s) (a s)) at hap
      rw [hw0, zero_add] at hap
      exact hap.trans (intervalIntegral.integral_congr fun s hs ↦
        projOutCLM_rfsOp_eq (hv_supp s (hsub_r hs).1) (a s))
    have hPw_cont : ContinuousOn (fun s ↦ projOutCLM S (rfsOp (v s) (w s))) (Ici 0) :=
      Continuous.comp_continuousOn' (g := projOutCLM S) (f := fun s ↦ rfsOp (v s) (w s))
        (projOutCLM S).continuous (continuousOn_rfsOp_comp hv hw_cont)
    have hint_P : IntervalIntegrable (fun s ↦ projOutCLM S (rfsOp (v s) (w s))) volume 0 r :=
      (hPw_cont.mono (hsub_r.trans fun x hx ↦ hx.1)).intervalIntegrable
    have hint_w : IntervalIntegrable (fun s ↦ M * ‖w s‖) volume 0 r :=
      ((hw_cont.norm.const_mul M).mono (hsub_r.trans fun x hx ↦ hx.1)).intervalIntegrable
    rw [zero_add, hwr]
    calc ‖∫ s in (0 : ℝ)..r, projOutCLM S (rfsOp (v s) (w s))‖
        ≤ ∫ s in (0 : ℝ)..r, ‖projOutCLM S (rfsOp (v s) (w s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, M * ‖w s‖ :=
          intervalIntegral.integral_mono_on hr.1 hint_P.norm hint_w fun s hs ↦ by
            have hsI : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hr.2⟩
            calc ‖projOutCLM S (rfsOp (v s) (w s))‖
                ≤ ‖rfsOp (v s) (w s)‖ := norm_projOutCLM_le S _
              _ ≤ 2 * ‖v s‖ * ‖w s‖ := norm_rfsOp_le _ _
              _ ≤ 2 * max B 0 * ‖w s‖ := by gcongr; exact (hB s hsI).trans (le_max_left B 0)
      _ = M * ∫ s in (0 : ℝ)..r, ‖w s‖ := intervalIntegral.integral_const_mul M _
  have hw_zero : ‖w t‖ ≤ 0 := by
    simpa using PeriodicBox.norm_le_exp_of_volterra_ineq hM
      (hw_cont.norm.mono fun x hx ↦ hx.1) hineq ⟨ht, le_rfl⟩
  have hpt : w t n = 0 := by rw [norm_le_zero_iff.mp hw_zero]; rfl
  classical
  simpa [w, projOutCLM_apply, hn] using hpt

/-- Reduction of the full infinite-dimensional $\ell^2(\mathbb{Z}^2, \mathbb{C})$ resonant
frequency system on `[0, ∞)` to the scalar resonant chain ODEs for `a (m k)` and
`a (m k - l k)` when `a 0` is supported in `lambdaPrimeSet m ∪ sigmaSet m l` and `v` is even
and supported in `lambdaSet l`. -/
theorem rfs_hasDerivWithinAt_chain {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l]
    {v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1} {a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2}
    (hv : ContinuousOn v (Ici 0)) (ha : ContinuousOn a (Ici 0))
    (hderiv : ∀ (n : Fin 2 → ℤ), ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) n)
        ((rfsOp (v t) (a t) : (Fin 2 → ℤ) → ℂ) n) (Ici 0) t)
    (ha0 : ∀ n ∉ lambdaPrimeSet m ∪ sigmaSet m l, (a 0 : (Fin 2 → ℤ) → ℂ) n = 0)
    (hv_supp : ∀ t ≥ 0, ∀ z ∉ lambdaSet l, (v t : (Fin 2 → ℤ) → ℝ) z = 0)
    (hvsym : ∀ t ≥ 0, ∀ z : Fin 2 → ℤ,
      (v t : (Fin 2 → ℤ) → ℝ) (-z) = (v t : (Fin 2 → ℤ) → ℝ) z)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) (m k))
      ((if k = 0 then 0 else
          (a t : (Fin 2 → ℤ) → ℂ) (m (k - 1)) * ((v t : (Fin 2 → ℤ) → ℝ) (l (k - 1)) : ℂ)) -
        (a t : (Fin 2 → ℤ) → ℂ) (m (k + 1)) * ((v t : (Fin 2 → ℤ) → ℝ) (l k) : ℂ) -
        (a t : (Fin 2 → ℤ) → ℂ) (m k - l k) * ((v t : (Fin 2 → ℤ) → ℝ) (l k) : ℂ))
      (Ici 0) t ∧
    HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) (m k - l k))
      ((a t : (Fin 2 → ℤ) → ℂ) (m k) * ((v t : (Fin 2 → ℤ) → ℝ) (l k) : ℂ))
      (Ici 0) t := by
  have ha_t : ∀ x ∉ lambdaPrimeSet m ∪ sigmaSet m l, (a t) x = 0 :=
    fun _ hx ↦ rfs_eq_zero_outside_support hv ha hderiv ha0 hv_supp ht hx
  refine ⟨(hderiv (m k) t ht).congr_deriv (rfsOp_apply_m ha_t (hv_supp t ht) (hvsym t ht) k),
    (hderiv (m k - l k) t ht).congr_deriv
      (rfsOp_apply_m_sub_l ha_t (hv_supp t ht) (hvsym t ht) k)⟩

/-- Active non-vacuity witness: there exist continuous curves
`v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1` and `a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2` on `(resM, resL)`
with `0 < ‖a 0‖`, `0 < ‖v 0‖`, and `rfsOp (v 0) (a 0) ≠ 0` satisfying all hypotheses of
`norm_rfs_eq_of_hasDerivWithinAt`, `rfs_eq_zero_outside_support`, and
`rfs_hasDerivWithinAt_chain`. -/
theorem exists_nontrivial_rfs_chain_solution :
    ∃ (v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1) (a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2),
      0 < ‖a 0‖ ∧
      0 < ‖v 0‖ ∧
      rfsOp (v 0) (a 0) ≠ 0 ∧
      ContinuousOn v (Ici 0) ∧
      ContinuousOn a (Ici 0) ∧
      (∀ (n : Fin 2 → ℤ), ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ (a τ : (Fin 2 → ℤ) → ℂ) n)
          ((rfsOp (v t) (a t) : (Fin 2 → ℤ) → ℂ) n) (Ici 0) t) ∧
      (∀ n ∉ lambdaPrimeSet resM ∪ sigmaSet resM resL, (a 0 : (Fin 2 → ℤ) → ℂ) n = 0) ∧
      (∀ t ≥ 0, ∀ z ∉ lambdaSet resL, (v t : (Fin 2 → ℤ) → ℝ) z = 0) ∧
      (∀ t ≥ 0, ∀ z : Fin 2 → ℤ, (v t : (Fin 2 → ℤ) → ℝ) (-z) = (v t : (Fin 2 → ℤ) → ℝ) z) := by
  let v₀ : lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1 := lp.single 1 (resL 0) 1 + lp.single 1 (-resL 0) 1
  let v : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℝ) 1 := fun _ ↦ v₀
  let c : ℝ → ℂ := fun t ↦ (Real.cos (Real.sqrt 2 * t) : ℂ)
  let s : ℝ → ℂ := fun t ↦ ((Real.sin (Real.sqrt 2 * t) / Real.sqrt 2 : ℝ) : ℂ)
  let a : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := fun t ↦
    c t • lp.single 2 (resM 0) 1 + s t • lp.single 2 (resM 1) 1 +
      s t • lp.single 2 (resM 0 - resL 0) 1
  have hne01 : resM 0 ≠ resM 1 := resM_injective.ne zero_ne_one
  have hne0s : resM 0 ≠ resM 0 - resL 0 := resM_ne_resM_sub_resL 0 0
  have hne1s : resM 1 ≠ resM 0 - resL 0 := resM_ne_resM_sub_resL 1 0
  have ha_eval (t : ℝ) (n : Fin 2 → ℤ) :
      a t n = c t * Pi.single (M := fun _ ↦ ℂ) (resM 0) 1 n +
        s t * Pi.single (M := fun _ ↦ ℂ) (resM 1) 1 n +
        s t * Pi.single (M := fun _ ↦ ℂ) (resM 0 - resL 0) 1 n := by
    dsimp only [a]
    rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul,
      lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, lp.coeFn_single,
      lp.coeFn_single, lp.coeFn_single, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hv_l0 : v₀ (resL 0) = 1 := by
    simp [v₀, Pi.single_eq_same, Pi.single_eq_of_ne (resL_neg_ne 0 0)]
  have hv_lk {k : ℕ} (hk : k ≠ 0) : v₀ (resL k) = 0 := by
    simp [v₀, Pi.single_eq_of_ne (resL_injective.ne hk), Pi.single_eq_of_ne (resL_neg_ne k 0)]
  have hv_supp : ∀ z ∉ lambdaSet resL, v₀ z = 0 := fun z hz ↦ by
    have hz1 : z ≠ resL 0 := fun h ↦ hz (mem_lambdaSet_iff.mpr ⟨0, Or.inl h⟩)
    have hz2 : z ≠ -resL 0 := fun h ↦ hz (mem_lambdaSet_iff.mpr ⟨0, Or.inr h⟩)
    simp [v₀, Pi.single_eq_of_ne hz1, Pi.single_eq_of_ne hz2]
  have hv_sym : ∀ z : Fin 2 → ℤ, v₀ (-z) = v₀ z := fun z ↦ by
    simp only [v₀, lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_apply,
      neg_eq_iff_eq_neg, neg_neg]
    exact add_comm _ _
  have ha_m0 (t : ℝ) : a t (resM 0) = c t := by
    rw [ha_eval, Pi.single_eq_same, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne0s]; ring
  have ha_m1 (t : ℝ) : a t (resM 1) = s t := by
    rw [ha_eval, Pi.single_eq_of_ne hne01.symm, Pi.single_eq_same, Pi.single_eq_of_ne hne1s]; ring
  have ha_s0 (t : ℝ) : a t (resM 0 - resL 0) = s t := by
    rw [ha_eval, Pi.single_eq_of_ne hne0s.symm, Pi.single_eq_of_ne hne1s.symm, Pi.single_eq_same]
    ring
  have ha_other (t : ℝ) {n : Fin 2 → ℤ} (h0 : n ≠ resM 0) (h1 : n ≠ resM 1)
      (hs : n ≠ resM 0 - resL 0) : a t n = 0 := by
    rw [ha_eval, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hs]; ring
  have ha_supp (t : ℝ) : ∀ n ∉ lambdaPrimeSet resM ∪ sigmaSet resM resL, a t n = 0 :=
    fun n hn ↦ ha_other t
      (fun h ↦ hn (Or.inl (mem_lambdaPrimeSet_iff.mpr ⟨0, h⟩)))
      (fun h ↦ hn (Or.inl (mem_lambdaPrimeSet_iff.mpr ⟨1, h⟩)))
      (fun h ↦ hn (Or.inr (mem_sigmaSet_iff.mpr ⟨0, h⟩)))
  have ha0_eq : a 0 = lp.single 2 (resM 0) 1 := by simp [a, c, s]
  have hc_cont : Continuous c := Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hs_cont : Continuous s := Complex.continuous_ofReal.comp
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _)
  have ha_cont : Continuous a :=
    ((hc_cont.smul continuous_const).add (hs_cont.smul continuous_const)).add
      (hs_cont.smul continuous_const)
  have hc_der (t : ℝ) :
      HasDerivAt c ((-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t) : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.cos (Real.sqrt 2 * τ))
        (-Real.sin (Real.sqrt 2 * t) * Real.sqrt 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.sqrt 2)).cos
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    exact h2.congr_deriv (by rw [Complex.ofRealCLM_apply]; congr 1; ring)
  have hs_der (t : ℝ) : HasDerivAt s (c t) t := by
    have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2)
        (Real.cos (Real.sqrt 2 * t)) t := by
      simpa [mul_div_cancel_right₀ _ hsqrt] using
        (((hasDerivAt_id t).const_mul (Real.sqrt 2)).sin).div_const (Real.sqrt 2)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine ⟨v, a, ?_, ?_, ?_, continuousOn_const, ha_cont.continuousOn, ?_, ha_supp 0,
    fun _ _ ↦ hv_supp, fun _ _ ↦ hv_sym⟩
  · rw [ha0_eq, lp.norm_single two_pos, norm_one]; exact zero_lt_one
  · have hle : (1 : ℝ) ≤ ‖v₀‖ := by
      simpa [hv_l0] using lp.norm_apply_le_norm one_ne_zero v₀ (resL 0)
    linarith
  · intro hzero
    have h1 : rfsOp v₀ (a 0) (resM 1) = 1 := by
      rw [rfsOp_apply_m (ha_supp 0) hv_supp hv_sym 1]
      simp [ha_m0, hv_l0, hv_lk one_ne_zero, c]
    rw [hzero] at h1; exact one_ne_zero h1.symm
  · intro n t _
    by_cases hM : ∃ k : ℕ, n = resM k
    · obtain ⟨k, rfl⟩ := hM
      have hrhs := rfsOp_apply_m (ha_supp t) hv_supp hv_sym k
      match k with
      | 0 =>
        have hval : rfsOp v₀ (a t) (resM 0) =
            ((-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t) : ℝ) : ℂ) := by
          rw [hrhs]
          simp only [↓reduceIte, zero_sub, ha_m1, ha_s0, hv_l0, Complex.ofReal_one, mul_one]
          dsimp only [s]
          norm_cast
          have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
          field_simp [hne]
          rw [Real.sq_sqrt zero_le_two]
          ring
        rw [funext ha_m0, show v t = v₀ from rfl, hval]; exact (hc_der t).hasDerivWithinAt
      | 1 =>
        have hval : rfsOp v₀ (a t) (resM 1) = c t := by
          rw [hrhs]; simp [ha_m0, hv_l0, hv_lk one_ne_zero]
        rw [funext ha_m1, show v t = v₀ from rfl, hval]; exact (hs_der t).hasDerivWithinAt
      | k + 2 =>
        have h0 : (fun τ ↦ a τ (resM (k + 2))) = fun _ ↦ 0 :=
          funext fun τ ↦ ha_other τ (resM_injective.ne (by omega)) (resM_injective.ne (by omega))
            (resM_ne_resM_sub_resL (k + 2) 0)
        have hval : rfsOp v₀ (a t) (resM (k + 2)) = 0 := by
          rw [hrhs]; simp [hv_lk (by omega : k + 1 ≠ 0), hv_lk (by omega : k + 2 ≠ 0)]
        rw [h0, show v t = v₀ from rfl, hval]; exact hasDerivWithinAt_const t (Ici 0) 0
    · by_cases hS : ∃ k : ℕ, n = resM k - resL k
      · obtain ⟨k, rfl⟩ := hS
        have hrhs := rfsOp_apply_m_sub_l (ha_supp t) hv_supp hv_sym k
        cases k with
        | zero =>
          have hval : rfsOp v₀ (a t) (resM 0 - resL 0) = c t := by
            rw [hrhs]; simp [ha_m0, hv_l0]
          rw [funext ha_s0, show v t = v₀ from rfl, hval]; exact (hs_der t).hasDerivWithinAt
        | succ k =>
          have h0 : (fun τ ↦ a τ (resM (k + 1) - resL (k + 1))) = fun _ ↦ 0 :=
            funext fun τ ↦ ha_other τ (resM_ne_resM_sub_resL 0 (k + 1)).symm
              (resM_ne_resM_sub_resL 1 (k + 1)).symm (resM_sub_resL_injective.ne (by omega))
          have hval : rfsOp v₀ (a t) (resM (k + 1) - resL (k + 1)) = 0 := by
            rw [hrhs]; simp [hv_lk (Nat.succ_ne_zero k)]
          rw [h0, show v t = v₀ from rfl, hval]; exact hasDerivWithinAt_const t (Ici 0) 0
      · have hn_not : n ∉ lambdaPrimeSet resM ∪ sigmaSet resM resL :=
          fun h ↦ h.elim (hM ∘ mem_lambdaPrimeSet_iff.mp) (hS ∘ mem_sigmaSet_iff.mp)
        have h0 : (fun τ ↦ a τ n) = fun _ ↦ 0 := funext fun τ ↦ ha_supp τ n hn_not
        rw [h0, rfsOp_apply_eq_zero_of_notMem (ha_supp t) hv_supp hn_not]
        exact hasDerivWithinAt_const t (Ici 0) 0

end Papers.arxiv_2305_15939
