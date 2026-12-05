module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, "Simultaneous approximation by
   operators of exponential type", arXiv:2309.09099, https://arxiv.org/abs/2309.09099v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2309_09099.SimultaneousAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Intended-Domain Non-Vacuity and Formalization Counterexamples

Concrete verification on genuine approximation operators (`bernsteinExpTypeOp`, `stancuExpTypeOp`,
and constant-evaluation Holhoș operators on `Set.Ioo (0 : ℝ) 1`) of:

1. **Joint intended-domain non-vacuity (`joint_nonvacuity_holhos_and_exp_type`)**:
   simultaneous inhabitation of all hypotheses of `holhos_simultaneous_asymptotic`,
   `expTypeSeq_simultaneous_asymptotic`, `bernstein_voronovskaja`, and
   `bernstein_floater_voronovskaja_differentiated` on non-polynomial smooth functions (`Real.exp`)
   and non-`C^2` single-point differentiable oscillatory functions
   (`t ↦ Real.quarticOscillation (t - 1 / 2)`).
2. **Formalization counterexamples on genuine carriers (`README.md#formalization-notes` Items
   1–6)**:
   * `counterexample_holhos_without_mu1_decay`: constant-evaluation Holhoș sequence
     `(S_n f)(x) = f(1 / 2)` satisfying Eq. (`\ref{ODE-Holhos}`) with `φ(x) = x(1 - x)` and
     `λ_n = n`, where `μ_{n, 1}(1 / 4) = 1 / 4 ≠ O(n⁻¹)` and the `q = 1` asymptotic expansion
     fails for `f(t) = t^3` by `1 / 64 ≠ o(n⁻¹)` (`README.md#formalization-notes` Item 1).
   * `counterexample_cor_holhos_voro_missing_half`: failure of Corollary
     `\ref{cor-Holhos-Voro-differentiated}` without the `1 / 2` factor on `μ_{n, 2}(x) f''(x)`
     for `bernsteinExpTypeOp` and `f(t) = t^2` at `x = 1 / 2` (`README.md#formalization-notes` Item
     2).
   * `counterexample_cor_exp_type_voro_missing_second_deriv`: failure of Corollary
     `\ref{cor-exp-type-Voro-differentiated}` when `(φ(x) f(x))^(r)` replaces `(φ(x) f''(x))^(r)`
     for `bernsteinExpTypeOp` and `f = 1` at `x = 1 / 2` (`README.md#formalization-notes` Item 3).
   * `counterexample_sikkema_exponent_halving`: failure of Lemma `\ref{lemma-sikkema}` with
     `o(n^{-q})` and `O(n^{-(q + 1)})` (in place of `o(n^{-q / 2})` and `O(n^{-(q / 2 + 1)})`) for
     `bernsteinExpTypeOp` and `f(t) = (t - 1 / 2)^4` at `x = 1 / 2`, `q = 2`
     (`README.md#formalization-notes` Item 4).
   * `counterexample_lemma_deriv_psi_pow_f`: failure of Lemma `\ref{lemma-derivative L psi^m f}`
     with `(S_n f)(x)` in place of `(S_n(ψ_x^m f))(x)` for `stancuExpTypeOp 1 1` at
     `n = 1, m = 1, f = 1, x = 1 / 4` (`README.md#formalization-notes` Item 5).
   * `counterexample_leading_coeff_subscript`: vanishing of `g_{2s, 2s}(1 / 2) = 0` versus
     `g_{2s, s}(1 / 2) = 1 / 4` at `s = 1` for `φ(x) = x(1 - x)` (`README.md#formalization-notes`
     Item 6).

## Main declarations

* `Papers.arxiv_2309_09099.joint_nonvacuity_holhos_and_exp_type`: joint non-vacuity witness on
  `Set.Ioo (0 : ℝ) 1` for `Real.exp` and `t ↦ Real.quarticOscillation (t - 1 / 2)`.
* `Papers.arxiv_2309_09099.constEvalOp`,
  `Papers.arxiv_2309_09099.isHolhosExpTypeSeq_constEvalOp`,
  `Papers.arxiv_2309_09099.counterexample_holhos_without_mu1_decay`: Erratum 1 counterexample.
* `Papers.arxiv_2309_09099.counterexample_cor_holhos_voro_missing_half`: Erratum 2 counterexample.
* `Papers.arxiv_2309_09099.counterexample_cor_exp_type_voro_missing_second_deriv`: Erratum 3
  counterexample.
* `Papers.arxiv_2309_09099.counterexample_sikkema_exponent_halving`: Erratum 4 counterexample.
* `Papers.arxiv_2309_09099.counterexample_lemma_deriv_psi_pow_f`: Erratum 5 counterexample.
* `Papers.arxiv_2309_09099.counterexample_leading_coeff_subscript`: Erratum 6 counterexample.

## Source correspondence

* `main.tex` (`arXiv:2309.09099v1`):
  * Section 2 (`\ref{representation-mu-by-g}`): `counterexample_leading_coeff_subscript`.
  * Section 3 (`\ref{condition-central-moments-holhos}`) & Theorem `\ref{th-asymptotic-simultan}`:
    `joint_nonvacuity_holhos_and_exp_type`, `constEvalOp`, `isHolhosExpTypeSeq_constEvalOp`,
    `counterexample_holhos_without_mu1_decay`.
  * Corollary `\ref{cor-Holhos-Voro-differentiated}`:
    `counterexample_cor_holhos_voro_missing_half`.
  * Corollary `\ref{cor-exp-type-Voro-differentiated}`:
    `counterexample_cor_exp_type_voro_missing_second_deriv`.
  * Lemma `\ref{lemma-sikkema}`: `counterexample_sikkema_exponent_halving`.
  * Lemma `\ref{lemma-derivative L psi^m f}`: `counterexample_lemma_deriv_psi_pow_f`.

## Formalization Notes

* Formalizes compiling Lean counterexamples on genuine carriers for all six discrepancies recorded
  in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_09099

open Filter Set Asymptotics ContinuousMap PositiveLinearMap
open scoped ContDiff Nat Topology Polynomial

/-! ### 1. Joint Intended-Domain Non-Vacuity Witness -/

/-- The shifted quartic oscillation `t ↦ Real.quarticOscillation (t - 1 / 2)` is continuous on
`ℝ`, possesses a classical second derivative at `1 / 2`, and is not `C^2` at `1 / 2`. -/
noncomputable def shiftedQuarticOscillation (t : ℝ) : ℝ :=
  Real.quarticOscillation (t - 1 / 2)

private lemma continuous_shiftedQuarticOscillation : Continuous shiftedQuarticOscillation := by
  have hcont : Continuous Real.quarticOscillation := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact (Real.hasIteratedDerivOrderAt_two_quarticOscillation.continuousAt (by decide))
    · have h1 : ContinuousAt (fun t : ℝ ↦ t ^ 4 * Real.sin (1 / t)) y :=
        (continuous_pow 4).continuousAt.mul
          (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hy))
      exact h1.congr (Eventually.of_forall fun _ ↦ rfl)
  exact hcont.comp (continuous_id.sub continuous_const)

private lemma hasIteratedDerivOrderAt_two_shiftedQuarticOscillation :
    HasIteratedDerivOrderAt 2 shiftedQuarticOscillation (1 / 2) := by
  have h0 := Real.hasIteratedDerivOrderAt_two_quarticOscillation
  rw [hasIteratedDerivOrderAt_succ_succ, hasIteratedDerivOrderAt_one] at h0 ⊢
  obtain ⟨hdiff, hd1⟩ := h0
  have hmap : Tendsto (fun y : ℝ ↦ y - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ y - 1 / 2) (1 / 2) :=
      (continuous_id.sub continuous_const).continuousAt
    simpa using hcont.tendsto
  have hdiff_ev :
      ∀ᶠ y in 𝓝 (1 / 2 : ℝ), DifferentiableAt ℝ Real.quarticOscillation (y - 1 / 2) :=
    hmap hdiff
  have hderiv_ev :
      deriv shiftedQuarticOscillation =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun y ↦ deriv Real.quarticOscillation (y - 1 / 2) := by
    filter_upwards [hdiff_ev] with y hy
    have hg : HasDerivAt (fun z : ℝ ↦ z - 1 / 2) 1 y :=
      (hasDerivAt_id y).sub_const (1 / 2)
    have hc : HasDerivAt (Real.quarticOscillation ∘ fun z : ℝ ↦ z - 1 / 2)
        (deriv Real.quarticOscillation (y - 1 / 2) * 1) y :=
      hy.hasDerivAt.comp y hg
    have hc' : HasDerivAt shiftedQuarticOscillation
        (deriv Real.quarticOscillation (y - 1 / 2) * 1) y := hc
    simpa using hc'.deriv
  refine ⟨?_, ?_⟩
  · filter_upwards [hdiff_ev] with y hy
    have hg : DifferentiableAt ℝ (fun z : ℝ ↦ z - 1 / 2) y :=
      differentiableAt_id.sub (differentiableAt_const (1 / 2 : ℝ))
    exact hy.comp y hg
  · rw [hderiv_ev.differentiableAt_iff]
    let g : ℝ → ℝ := fun y ↦ y - 1 / 2
    have hd1' : DifferentiableAt ℝ (deriv Real.quarticOscillation) (g (1 / 2)) := by
      simpa [g] using hd1
    have hg0 : DifferentiableAt ℝ g (1 / 2) :=
      differentiableAt_id.sub (differentiableAt_const (1 / 2 : ℝ))
    exact DifferentiableAt.comp (1 / 2 : ℝ) hd1' hg0

/-- **Joint intended-domain non-vacuity witness** on `I = Set.Ioo (0 : ℝ) 1` at `x = 1 / 2`:
certifies jointly that the hypotheses and conclusions of:
1. `holhos_simultaneous_asymptotic` (`r = 1, q = 1`, Bernstein–Stancu operators `P_n^{(1, 2)}`,
   non-polynomial smooth test function `Real.exp`),
2. `expTypeSeq_simultaneous_asymptotic` (`r = 1, q = 1`, classical Bernstein operators `B_n`,
   `Real.exp`), and
3. `bernstein_voronovskaja` (classical Bernstein operators `B_n` on the non-`C^2` single-point
   twice-differentiable function `t ↦ Real.quarticOscillation (t - 1 / 2)`)
are simultaneously satisfied. -/
theorem joint_nonvacuity_holhos_and_exp_type :
    ∃ (hf_exp_cont : ContinuousOn Real.exp (closure (Set.Ioo (0 : ℝ) 1)))
      (hf_exp_bdd : Bornology.IsBounded (Real.exp '' closure (Set.Ioo (0 : ℝ) 1)))
      (hf_osc_cont : ContinuousOn shiftedQuarticOscillation (closure (Set.Ioo (0 : ℝ) 1)))
      (hf_osc_bdd :
        Bornology.IsBounded (shiftedQuarticOscillation '' closure (Set.Ioo (0 : ℝ) 1))),
      ((fun n : ℕ ↦
          iteratedDeriv 1
              ((stancuExpTypeOp 1 2 zero_le_one (by norm_num) n).evalOn
                (ofPolyGrowthOn hf_exp_cont
                  ((Real.isPolyGrowthOn_of_isBounded (s := 0)
                    (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr
                    hf_exp_bdd))) (1 / 2) -
            ∑ s ∈ Finset.range 3,
              iteratedDeriv 1
                (fun y ↦
                  (stancuExpTypeOp 1 2 zero_le_one (by norm_num) n).polyCentralMomentFun s y *
                    (iteratedDeriv s Real.exp y / (s.factorial : ℝ))) (1 / 2))
        =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) ∧
      ((fun n : ℕ ↦
          iteratedDeriv 1
              ((bernsteinExpTypeOp n).evalOn
                (ofPolyGrowthOn hf_exp_cont
                  ((Real.isPolyGrowthOn_of_isBounded (s := 0)
                    (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr
                    hf_exp_bdd))) (1 / 2) -
            ∑ s ∈ Finset.range 3,
              iteratedDeriv 1
                (fun y ↦ (bernsteinExpTypeOp n).polyCentralMomentFun s y *
                  (iteratedDeriv s Real.exp y / (s.factorial : ℝ))) (1 / 2))
        =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) ∧
      Tendsto
        (fun n : ℕ ↦
          (n : ℝ) *
            ((bernsteinExpTypeOp n).evalOn
                (ofPolyGrowthOn hf_osc_cont
                  ((Real.isPolyGrowthOn_of_isBounded (s := 0)
                    (by rw [closure_Ioo_zero_one]; exact isCompact_Icc.isBounded)).mpr
                    hf_osc_bdd)) (1 / 2) -
              shiftedQuarticOscillation (1 / 2)))
        atTop
        (𝓝 ((2 : ℝ)⁻¹ * ((1 / 2 : ℝ) * (1 - 1 / 2) *
          iteratedDeriv 2 shiftedQuarticOscillation (1 / 2)))) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hf_exp_cont : ContinuousOn Real.exp (closure (Set.Ioo (0 : ℝ) 1)) :=
    Real.continuous_exp.continuousOn
  have hf_exp_bdd : Bornology.IsBounded (Real.exp '' closure (Set.Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo_zero_one]; exact (isCompact_Icc.image Real.continuous_exp).isBounded
  have hf_osc_cont : ContinuousOn shiftedQuarticOscillation (closure (Set.Ioo (0 : ℝ) 1)) :=
    continuous_shiftedQuarticOscillation.continuousOn
  have hf_osc_bdd :
      Bornology.IsBounded (shiftedQuarticOscillation '' closure (Set.Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo_zero_one]
    exact (isCompact_Icc.image continuous_shiftedQuarticOscillation).isBounded
  refine ⟨hf_exp_cont, hf_exp_bdd, hf_osc_cont, hf_osc_bdd, ?_, ?_, ?_⟩
  · exact stancu_simultaneous_asymptotic 1 2 zero_le_one (by norm_num) hx 1 1
      hf_exp_cont hf_exp_bdd (HasIteratedDerivOrderAt.of_contDiff Real.contDiff_exp)
  · exact bernstein_simultaneous_asymptotic hx 1 1
      hf_exp_cont hf_exp_bdd (HasIteratedDerivOrderAt.of_contDiff Real.contDiff_exp)
  · exact bernstein_voronovskaja hx hf_osc_cont hf_osc_bdd
      hasIteratedDerivOrderAt_two_shiftedQuarticOscillation

/-! ### 2. Erratum 1 Counterexample: Holhoș Equation Without `μ_{n, 1}` Decay -/

private lemma half_mem_closure_Ioo_zero_one : (1 / 2 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
  rw [closure_Ioo_zero_one]; norm_num

/-- Constant-evaluation positive linear operator sequence `(S_n f)(x) = f(1 / 2)` on
`Set.Ioo (0 : ℝ) 1`. -/
noncomputable def constEvalOp (_n : ℕ) :
    polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)) →ₚ[ℝ] C(Set.Ioo (0 : ℝ) 1, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ⟨fun _ ↦ (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
          ⟨1 / 2, half_mem_closure_Ioo_zero_one⟩, continuous_const⟩
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
    fun _ hf ↦ ContinuousMap.le_def.mpr fun _ ↦ hf ⟨1 / 2, half_mem_closure_Ioo_zero_one⟩

/-- `constEvalOp` satisfies all defining conditions of `IsHolhosExpTypeSeq` on
`Set.Ioo (0 : ℝ) 1` with `φ(x) = x * (1 - x)` and `λ_n = n`, because both sides of Holhoș's
differential equation vanish identically (`0 = 0`). -/
theorem isHolhosExpTypeSeq_constEvalOp :
    IsHolhosExpTypeSeq (Set.Ioo (0 : ℝ) 1) (fun x ↦ x * (1 - x)) Nat.cast constEvalOp :=
  IsHolhosExpTypeSeq.of_hasDerivAt
    (fun _ _ ↦ by ext _; rfl)
    (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id))
    (fun _ hx ↦ mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne'))
    (fun _ hn ↦ Nat.cast_pos.mpr (by omega))
    tendsto_natCast_atTop_atTop
    fun n _ f x hx ↦ by
      have hconst : Set.EqOn ((constEvalOp n).evalOn f)
          (fun _ ↦ (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            ⟨1 / 2, half_mem_closure_Ioo_zero_one⟩)
          (Set.Ioo (0 : ℝ) 1) := fun y hy ↦ by
        rw [evalOn_of_mem _ _ hy]; rfl
      have hrhs : ((n : ℝ) / (x * (1 - x))) *
          ((constEvalOp n).evalOn (polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) x * f) x -
            (constEvalOp n).polyCentralMomentFun 1 x * (constEvalOp n).evalOn f x) = 0 := by
        rw [(constEvalOp n).polyCentralMomentFun_def, pow_one,
          evalOn_of_mem _ _ hx, evalOn_of_mem _ _ hx, evalOn_of_mem _ _ hx]
        change ((n : ℝ) / (x * (1 - x))) *
          (((1 / 2 : ℝ) - x) * (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              ⟨1 / 2, half_mem_closure_Ioo_zero_one⟩ -
            ((1 / 2 : ℝ) - x) * (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              ⟨1 / 2, half_mem_closure_Ioo_zero_one⟩) = 0
        ring
      rw [hrhs]
      exact ((hasDerivAt_const x _).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ hconst hy))

/-- **Erratum 1 counterexample (`README.md#formalization-notes` Item 1)**: `constEvalOp` satisfies
`IsHolhosExpTypeSeq` on `(0, 1)` with `φ(x) = x(1 - x)` and `λ_n = n` (`1/2 < λ_n / n < 2`), yet
its first central moment at `1 / 4` is identically `1 / 4 ≠ O(n⁻¹)`, and for `f(t) = t^3` at
`x = 1 / 4`, `q = 1`, `r = 0`, the asymptotic expansion fails by `1 / 64 ≠ o(n⁻¹)`. -/
theorem counterexample_holhos_without_mu1_decay :
    IsHolhosExpTypeSeq (Set.Ioo (0 : ℝ) 1) (fun x ↦ x * (1 - x)) Nat.cast constEvalOp ∧
      ¬ ((fun n : ℕ ↦ (constEvalOp n).polyCentralMomentFun 1 (1 / 4))
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) ∧
      ∃ (hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ 3) (closure (Set.Ioo (0 : ℝ) 1)))
        (hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 3 (fun t : ℝ ↦ t ^ 3)),
        ¬ ((fun n : ℕ ↦
            (constEvalOp n).evalOn (ofPolyGrowthOn hf_cont hf_growth) (1 / 4) -
              ∑ s ∈ Finset.range 3,
                (constEvalOp n).polyCentralMomentFun s (1 / 4) *
                  (iteratedDeriv s (fun t : ℝ ↦ t ^ 3) (1 / 4) / (s.factorial : ℝ)))
          =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) := by
  have hx : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hmu1 : ∀ n : ℕ, (constEvalOp n).polyCentralMomentFun 1 (1 / 4) = 1 / 4 := fun n ↦ by
    rw [(constEvalOp n).polyCentralMomentFun_def, pow_one, evalOn_of_mem _ _ hx]
    change (1 / 2 : ℝ) - 1 / 4 = 1 / 4; norm_num
  have hnot_mu1 : ¬ ((fun n : ℕ ↦ (constEvalOp n).polyCentralMomentFun 1 (1 / 4))
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) := by
    intro hbig
    obtain ⟨C, _, hC⟩ := hbig.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hC
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * C)
    obtain ⟨n, hn1, hn2⟩ := (hC.and (eventually_ge_atTop (max N 1))).exists
    have hn_ge1 : 1 ≤ n := (le_max_right N 1).trans hn2
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hmu1 n, Real.norm_eq_abs, Real.norm_eq_abs, pow_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (inv_pos.mpr hn_pos)] at hn1
    have hlt : 4 * C < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn2))
    have hle : (n : ℝ) ≤ 4 * C := by
      have := mul_le_mul_of_nonneg_right hn1 hn_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one] at this
      linarith
    linarith
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ 3) (closure (Set.Ioo (0 : ℝ) 1)) :=
    (continuous_pow 3).continuousOn
  have hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 3 (fun t : ℝ ↦ t ^ 3) :=
    Real.isPolyGrowthOn_pow _ 3
  refine ⟨isHolhosExpTypeSeq_constEvalOp, hnot_mu1, hf_cont, hf_growth, fun hlittle ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlittle.def (show (0 : ℝ) < 1 / 128 by norm_num))
  let n : ℕ := max N 1
  have hb := hN n (le_max_left N 1)
  have hval : (constEvalOp n).evalOn (ofPolyGrowthOn hf_cont hf_growth) (1 / 4) -
      ∑ s ∈ Finset.range 3,
        (constEvalOp n).polyCentralMomentFun s (1 / 4) *
          (iteratedDeriv s (fun t : ℝ ↦ t ^ 3) (1 / 4) / (s.factorial : ℝ)) = 1 / 64 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      evalOn_of_mem _ _ hx,
      (constEvalOp n).polyCentralMomentFun_def, (constEvalOp n).polyCentralMomentFun_def,
      (constEvalOp n).polyCentralMomentFun_def,
      evalOn_of_mem _ _ hx, evalOn_of_mem _ _ hx, evalOn_of_mem _ _ hx]
    have hd0 : iteratedDeriv 0 (fun t : ℝ ↦ t ^ 3) (1 / 4) = (1 / 4 : ℝ) ^ 3 := by simp
    have hd1 : iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) (1 / 4) = 3 * (1 / 4 : ℝ) ^ 2 := by
      rw [iteratedDeriv_one, (hasDerivAt_pow 3 (1 / 4 : ℝ)).deriv]; norm_num
    have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3) (1 / 4) = 6 * (1 / 4 : ℝ) := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
      have hderiv : deriv (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ 3 * t ^ 2 :=
        funext fun t ↦ (hasDerivAt_pow 3 t).deriv
      rw [hderiv, ((hasDerivAt_pow 2 (1 / 4 : ℝ)).const_mul 3).deriv]; norm_num
    have hev_const : ∀ (g : polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)))
        (y : Set.Ioo (0 : ℝ) 1),
        (constEvalOp n g) y = (g : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
          ⟨1 / 2, half_mem_closure_Ioo_zero_one⟩ := fun _ _ ↦ rfl
    rw [hd0, hd1, hd2, hev_const, hev_const, hev_const, hev_const]
    simp
    norm_num
  rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, pow_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)] at hb
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := le_max_right N 1; omega)
  have hinv_le : ((n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (Nat.one_le_cast.mpr (le_max_right N 1))
  rw [abs_of_pos (inv_pos.mpr hn_pos)] at hb
  have hmul : (1 / 128 : ℝ) * ((n : ℝ))⁻¹ ≤ (1 / 128 : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hinv_le (by norm_num)
  have hle := hb.trans hmul
  norm_num at hle

/-! ### 3. Errata 2–6 Counterexamples on Bernstein and Bernstein–Stancu Operators -/

/-- **Erratum 2 counterexample (`README.md#formalization-notes` Item 2)**: omitting the `1 / 2`
factor on
`μ_{n, 2}(x) f''(x)` in Corollary `\ref{cor-Holhos-Voro-differentiated}` fails for
`bernsteinExpTypeOp` at `x = 1 / 2`, `r = 0`, and `f(t) = t^2` (the true expansion has
`f(1 / 2) + (1 / 2) μ_{n, 2}(1 / 2) f''(1 / 2) = 1 / 4 + 1 / (4 n)`, whereas omitting `1 / 2`
leaves an error `-1 / (4 n) ≠ o(n⁻¹)`). -/
theorem counterexample_cor_holhos_voro_missing_half :
    ∃ (hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (closure (Set.Ioo (0 : ℝ) 1)))
      (hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 2 (fun t : ℝ ↦ t ^ 2)),
      ¬ ((fun n : ℕ ↦
          (bernsteinExpTypeOp n).evalOn (ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
            ((1 / 2 : ℝ) ^ 2 +
              (bernsteinExpTypeOp n).polyCentralMomentFun 1 (1 / 2) *
                deriv (fun t : ℝ ↦ t ^ 2) (1 / 2) +
              (bernsteinExpTypeOp n).polyCentralMomentFun 2 (1 / 2) *
                iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) (1 / 2)))
        =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (closure (Set.Ioo (0 : ℝ) 1)) :=
    (continuous_pow 2).continuousOn
  have hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 2 (fun t : ℝ ↦ t ^ 2) :=
    Real.isPolyGrowthOn_pow _ 2
  refine ⟨hf_cont, hf_growth, fun hlittle ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlittle.def (show (0 : ℝ) < 1 / 8 by norm_num))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hb := hN n (le_max_left N 1)
  have hf_eq : ofPolyGrowthOn hf_cont hf_growth =
      polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) 2 := by
    apply Subtype.ext; ext t; simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) (1 / 2) = 2 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hderiv : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t :=
      funext fun t ↦ by simp
    rw [hderiv]; simp
  rw [hf_eq, bernsteinExpTypeOp_evalOn_monomial_two hn1 hx,
    bernsteinExpTypeOp_polyCentralMomentFun_one hn1 hx,
    bernsteinExpTypeOp_polyCentralMomentFun_two hn1 hx, hd2] at hb
  have hdiff : ((1 / 2 : ℝ) ^ 2 + 1 / 2 * (1 - 1 / 2) / (n : ℝ) -
      ((1 / 2) ^ 2 + 0 * deriv (fun t : ℝ ↦ t ^ 2) (1 / 2) +
        1 / 2 * (1 - 1 / 2) / (n : ℝ) * 2)) = -((4 * (n : ℝ))⁻¹) := by
    field_simp; ring
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, pow_one,
    abs_of_neg (neg_lt_zero.mpr (inv_pos.mpr (by positivity))),
    abs_of_pos (inv_pos.mpr hn_pos)] at hb
  have hmul := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ 8 * (n : ℝ) by positivity)
  field_simp at hmul
  linarith

/-- **Erratum 3 counterexample (`README.md#formalization-notes` Item 3)**: replacing
`(φ(x) f''(x))^(r)` by
`(φ(x) f(x))^(r)` in Corollary `\ref{cor-exp-type-Voro-differentiated}` fails for
`bernsteinExpTypeOp` at `x = 1 / 2`, `r = 0`, and `f = 1` (`lim_{n → ∞} n (B_n 1 - 1) = 0`,
whereas `(1 / 2) φ(1 / 2) f(1 / 2) = 1 / 8 ≠ 0`). -/
theorem counterexample_cor_exp_type_voro_missing_second_deriv :
    ¬ Tendsto
        (fun n : ℕ ↦ (n : ℝ) * ((bernsteinExpTypeOp n).evalOn 1 (1 / 2) - (1 : ℝ)))
        atTop
        (𝓝 ((2 : ℝ)⁻¹ * (((1 / 2 : ℝ) * (1 - 1 / 2)) * (1 : ℝ)))) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hzero : (fun n : ℕ ↦ (n : ℝ) * ((bernsteinExpTypeOp n).evalOn 1 (1 / 2) - (1 : ℝ))) =
      fun _ ↦ 0 := by
    ext n
    rw [evalOn_of_mem _ _ hx, bernsteinExpTypeOp_one]
    simp
  rw [hzero]
  intro hlim
  have huniq := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at huniq

/-- **Erratum 4 counterexample (`README.md#formalization-notes` Item 4)**: in Lemma
`\ref{lemma-sikkema}` for even
`q = 2`, the remainder for `bernsteinExpTypeOp` at `x = 1 / 2` and `f(t) = (t - 1 / 2)^4` is
`3 / (16 n^2) - 1 / (8 n^3)`, which is neither `=o[atTop] (n ^ 2)⁻¹` (`o(n^{-q})`) nor
`=O[atTop] (n ^ 3)⁻¹` (`O(n^{-(q + 1)})`). -/
theorem counterexample_sikkema_exponent_halving :
    ∃ (hf_cont : ContinuousOn (fun t : ℝ ↦ (t - 1 / 2) ^ 4) (closure (Set.Ioo (0 : ℝ) 1)))
      (hf_growth : Real.IsPolyGrowthOn (closure (Set.Ioo (0 : ℝ) 1)) 2
        (fun t : ℝ ↦ (t - 1 / 2) ^ 4)),
      ¬ ((fun n : ℕ ↦
          (bernsteinExpTypeOp n).evalOn (ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
            ∑ s ∈ Finset.range 3,
              (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
                (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
                (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2))
        =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ¬ ((fun n : ℕ ↦
          (bernsteinExpTypeOp n).evalOn (ofPolyGrowthOn hf_cont hf_growth) (1 / 2) -
            ∑ s ∈ Finset.range 3,
              (iteratedDerivWithin s (fun t : ℝ ↦ (t - 1 / 2) ^ 4)
                (closure (Set.Ioo (0 : ℝ) 1)) (1 / 2) / (s.factorial : ℝ)) *
                (bernsteinExpTypeOp n).polyCentralMomentFun s (1 / 2))
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) := by
  obtain ⟨hf_cont, hf_growth, _, hnot_o⟩ := bernsteinExpTypeOp_quartic_sikkema_sharpness
  refine ⟨hf_cont, hf_growth, hnot_o, fun hbig3 ↦ hnot_o ?_⟩
  exact isLittleO_of_isBigO_succ hbig3

/-- **Erratum 5 counterexample (`README.md#formalization-notes` Item 5)**: for `stancuExpTypeOp 1 1`
(`n = 1`, `m = 1`,
`f = 1`, `x = 1 / 4`), the true derivative of `y ↦ (P_1^{(1, 1)} ψ_y)(y)` at `1 / 4` is `-1 / 2`,
whereas the formula printed in Lemma `\ref{lemma-derivative L psi^m f}` with `(S_1 1)(1 / 4)` in
place of `(S_1 ψ_{1 / 4})(1 / 4)` evaluates to `-3 ≠ -1 / 2`. -/
theorem counterexample_lemma_deriv_psi_pow_f :
    let S := stancuExpTypeOp 1 1 zero_le_one le_rfl
    let phi : ℝ → ℝ := fun x ↦ x * (1 - x)
    let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let x : ℝ := 1 / 4
    derivWithin
        (fun y ↦ (S 1).evalOn (polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) y ^ 1 * 1) y)
        (Set.Ioo (0 : ℝ) 1) x = -1 / 2 ∧
      (lam 1 / phi x) *
          ((S 1).evalOn (polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) x ^ 2 * 1) x -
            (S 1).polyCentralMomentFun 1 x * (S 1).evalOn 1 x) -
        (1 : ℝ) * (S 1).evalOn (polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) x ^ 0 * 1) x =
        -3 := by
  dsimp only
  set S := stancuExpTypeOp 1 1 zero_le_one le_rfl
  set phi : ℝ → ℝ := fun x ↦ x * (1 - x)
  set lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  set x : ℝ := 1 / 4
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [x]; norm_num
  have hS : IsHolhosExpTypeSeq (Set.Ioo (0 : ℝ) 1) phi lam S :=
    isHolhosExpTypeSeq_stancuExpTypeOp 1 1 zero_le_one le_rfl
  have hmu1_fn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      (S 1).polyCentralMomentFun 1 y = (1 - y) / 2 := fun y hy ↦ by
    have h := stancuExpTypeOp_polyCentralMomentFun_one 1 1 zero_le_one le_rfl le_rfl hy
    dsimp [S] at *; rw [h]; norm_num
  have hmu2_val : (S 1).polyCentralMomentFun 2 x = 3 / 16 := by
    rw [hS.polyCentralMomentFun_succ_eq isOpen_Ioo.uniqueDiffOn le_rfl 1 hx]
    have hderiv_mu1 :
        derivWithin ((S 1).polyCentralMomentFun 1) (Set.Ioo (0 : ℝ) 1) x = -1 / 2 := by
      have hd : HasDerivAt (fun y : ℝ ↦ (1 - y) / 2) (-1 / 2) x := by
        simpa using (((hasDerivAt_id x).const_sub (1 : ℝ)).div_const (2 : ℝ))
      exact ((hd.hasDerivWithinAt).congr hmu1_fn (hmu1_fn x hx)).derivWithin
        (isOpen_Ioo.uniqueDiffOn x hx)
    rw [hmu1_fn x hx, Nat.sub_self, polyCentralMomentFun_zero _ hx (stancuExpTypeOp_one 1 1 _ _ 1),
      hderiv_mu1]
    dsimp [phi, lam, x]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hS.derivWithin_centerShift_pow_mul isOpen_Ioo.uniqueDiffOn le_rfl 1 1 hx]
    simp only [mul_one, ← (S 1).polyCentralMomentFun_def]
    rw [hmu2_val, hmu1_fn x hx, polyCentralMomentFun_zero _ hx (stancuExpTypeOp_one 1 1 _ _ 1)]
    dsimp [phi, lam, x]; norm_num
  · simp only [mul_one, ← (S 1).polyCentralMomentFun_def]
    rw [hmu2_val, hmu1_fn x hx, evalOn_of_mem _ _ hx, stancuExpTypeOp_one,
      ContinuousMap.one_apply, polyCentralMomentFun_zero _ hx (stancuExpTypeOp_one 1 1 _ _ 1)]
    dsimp [phi, lam, x]; norm_num

/-- **Erratum 6 counterexample (`README.md#formalization-notes` Item 6)**: for `φ(x) = x(1 - x)` and
`s = 1`, the
diagonal coefficient `g_{2s, 2s}(1 / 2) = g_{2, 2}(1 / 2)` vanishes (`0`), whereas the leading
coefficient `g_{2s, s}(1 / 2) = g_{2, 1}(1 / 2)` equals
`((2 * 1)! / (2 ^ 1 * 1!)) * φ(1 / 2)^1 = 1 / 4`. -/
theorem counterexample_leading_coeff_subscript :
    let phi : ℝ → ℝ := fun x ↦ x * (1 - x)
    expTypeMomentCoeff (Set.Ioo (0 : ℝ) 1) phi 2 2 (1 / 2) = 0 ∧
      expTypeMomentCoeff (Set.Ioo (0 : ℝ) 1) phi 2 1 (1 / 2) = 1 / 4 := by
  dsimp only
  rw [expTypeMomentCoeff_self_eq_zero _ _ (by decide), expTypeMomentCoeff_two_one]
  norm_num

end Papers.arxiv_2309_09099
