module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionis Totsila, Konstantinos
   Chatzilygeroudis, Denis Hadjivelichkov, Valerio Modugno, Ioannis Hatzilygeroudis, Dimitrios
   Kanoulas, "End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies",
   arXiv:2305.12886 (v1), https://arxiv.org/abs/2305.12886. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2305_12886.LyapunovStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples to Unrepaired Theorem 1 Preconditions

This module provides explicit, compiling Lean 4 counterexamples demonstrating why each additional
hypothesis in the repaired stability theorems of `Papers/arxiv-2305.12886/LyapunovStability.lean`
is mathematically necessary for Theorem 1 (`\label{eq:ds_theorem}`) and Eq. `\label{eq:precond}`
of Totsila et al., *"End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies"*
(`arXiv:2305.12886v1`):

1. **Unbounded non-controllable trajectory with smooth strictly positive weights
   (`counterexample_unbounded_noncontrollable`, `not_literal_theorem_one`)**: with `d_c = 1`,
   `d_nc = 1`, `N = 1`, `A_0 = [1]` (`A_0 + A_0ᵀ = [2] ≻ 0`), `C^∞` smooth positive weight
   `w_0(x_c, x_nc) = exp(-x_nc) > 0`, and `x_nc(t) = t`, every trajectory starting at
   `x_c(0) = c ≠ 0` satisfies `x_c(t) = c * exp(exp(-t) - 1) → c * exp(-1) ≠ 0`, so both global
   asymptotic stability and local attractivity fail, refuting the literal statement of Theorem 1.
2. **Unnormalized exponential neural network weight (`unnormalizedExpNet`,
   `counterexample_unnormalized_exp_ann`)**: a 1-layer feedforward network `ℝ² → ℝ¹` projecting
   `(x_c, x_nc) ↦ -x_nc` with unnormalized exponential output `w_0(x) = exp(-x_nc)` is `C^∞`
   smooth and strictly positive everywhere yet fails asymptotic stability, explaining why Section
   4.1
   line 224 applies `softmax` normalization.
3. **Discontinuous strictly positive weight in the autonomous `d_nc = 0` case
   (`counterexample_discontinuous_weight_autonomous`)**: with `d_c = 1`, `d_nc = 0`, `N = 1`,
   `A_0 = [1]`, and `w_0(x) = (x - 1)^2 / x` for `x > 1` (`1` for `x ≤ 1`), we have
   `w_0(x) > 0` everywhere on `ℝ`, yet `x_c(t) = 1 + (t + 1)⁻¹` is a global trajectory converging
   to `1 ≠ 0`.
4. **Positive semidefinite vs. positive definite symmetric part
   (`counterexample_psd_not_pd_one_dim`, `counterexample_psd_not_pd_rotation`,
   `not_theorem_one_of_posSemidef`)**: under the prose phrasing *"the symmetric part of A is psd"*
   (`A + Aᵀ ⪰ 0`), constant weights `w_0 ≡ 1` admit stationary non-attractor trajectories
   (`A = 0` in 1D) and persistent circular orbits (`A = [[0, 1], [-1, 0]]` in 2D with
   `‖x_c(t)‖ = 1` for all `t`).

## Main declarations

* `Papers.«arxiv-2305.12886».unitVecOne`
* `Papers.«arxiv-2305.12886».counterexample_unbounded_noncontrollable`
* `Papers.«arxiv-2305.12886».unnormalizedExpNet`
* `Papers.«arxiv-2305.12886».counterexample_unnormalized_exp_ann`
* `Papers.«arxiv-2305.12886».not_literal_theorem_one`
* `Papers.«arxiv-2305.12886».counterexample_discontinuous_weight_autonomous`
* `Papers.«arxiv-2305.12886».counterexample_psd_not_pd_one_dim`
* `Papers.«arxiv-2305.12886».counterexample_psd_not_pd_rotation`
* `Papers.«arxiv-2305.12886».not_theorem_one_of_posSemidef`

## Source correspondence

* Section 4 (`\label{sec:andps}`, Theorem 1 `\label{eq:ds_theorem}`, Eq. `\label{eq:precond}`) and
  Section 4.1 (`softmax` weight normalization, line 224): discrepancy counterexamples documented
  in `Papers/arxiv-2305.12886/README.md` (`## Formalization Notes`).

## Formalization notes

See `Papers/arxiv-2305.12886/README.md` (`## Formalization Notes`, Items 1 and 2).
-/

@[expose] public section

namespace Papers.arxiv_2305_12886

open Filter Topology
open scoped ContDiff Matrix

/-- Standard unit basis vector `(1)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitVecOne : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

@[simp]
lemma unitVecOne_apply (i : Fin 1) : unitVecOne i = 1 := rfl

lemma unitVecOne_ne_zero : unitVecOne ≠ 0 := by
  intro h
  have h0 : unitVecOne 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v ↦ v 0) h
  simp at h0

private lemma norm_unitVecOne : ‖unitVecOne‖ = 1 := by
  have hsq : ‖unitVecOne‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  nlinarith [norm_nonneg unitVecOne]

private lemma one_add_one_posDef_one :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h)
    simp [dotProduct, Matrix.mulVec]
    nlinarith [sq_pos_of_ne_zero hx0]

private noncomputable def expDecayPolicy : AndpPolicy 1 1 1 where
  matrices := fun _ ↦ 1
  weights := fun _ x ↦ Real.exp (-x.2 0)
  attractor := 0

private lemma expDecayPolicy_posDef :
    ∀ i : Fin 1, (expDecayPolicy.matrices i + (expDecayPolicy.matrices i)ᵀ).PosDef :=
  fun _ ↦ one_add_one_posDef_one

private lemma expDecayPolicy_contDiff :
    ∀ i : Fin 1, ContDiff ℝ ⊤ (expDecayPolicy.weights i) := by
  intro _
  have hproj : ContDiff ℝ ⊤ (fun x : StateSplit 1 1 ↦ x.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd
  exact hproj.neg.exp

private lemma expDecayPolicy_pos :
    ∀ (i : Fin 1) (x : StateSplit 1 1), 0 < expDecayPolicy.weights i x :=
  fun _ x ↦ Real.exp_pos (-x.2 0)

private lemma expDecayPolicy_traj (c : ℝ) :
    let xnc : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • unitVecOne
    let xc : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (c * Real.exp (Real.exp (-t) - 1)) • unitVecOne
    IsAndpTrajectory expDecayPolicy xc xnc ∧ xc 0 = c • unitVecOne ∧
      Tendsto xc atTop (𝓝 ((c * Real.exp (-1)) • unitVecOne)) := by
  dsimp only
  refine ⟨IsAndpTrajectory.of_hasDerivAt fun t _ ↦ ?_, ?_, ?_⟩
  · have hscalar : HasDerivAt (fun u : ℝ ↦ c * Real.exp (Real.exp (-u) - 1))
        (c * (Real.exp (Real.exp (-t) - 1) * (Real.exp (-t) * -1))) t :=
      (((hasDerivAt_neg t).exp.sub_const 1).exp).const_mul c
    have hvec : HasDerivAt (fun u : ℝ ↦ (c * Real.exp (Real.exp (-u) - 1)) • unitVecOne)
        ((c * (Real.exp (Real.exp (-t) - 1) * (Real.exp (-t) * -1))) • unitVecOne) t :=
      hscalar.smul_const unitVecOne
    refine hvec.congr_deriv ?_
    ext i
    fin_cases i
    simp [expDecayPolicy, AndpPolicy.field_def]
    ring
  · simp
  · have htend_neg : Tendsto (fun t : ℝ ↦ -t) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_id
    have htend_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp htend_neg
    have htend_outer : Tendsto (fun t : ℝ ↦ Real.exp (Real.exp (-t) - 1))
        atTop (𝓝 (Real.exp (0 - 1))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (htend_exp.sub_const 1)
    have htend_scalar : Tendsto (fun t : ℝ ↦ c * Real.exp (Real.exp (-t) - 1))
        atTop (𝓝 (c * Real.exp (-1))) := by
      simpa using htend_outer.const_mul c
    exact htend_scalar.smul_const unitVecOne

private lemma expDecayPolicy_not_tendsto {c : ℝ} (hc : c ≠ 0) :
    ¬ Tendsto (fun t : ℝ ↦ (c * Real.exp (Real.exp (-t) - 1)) • unitVecOne)
        atTop (𝓝 expDecayPolicy.attractor) := by
  intro hlim
  have heq : (c * Real.exp (-1)) • unitVecOne = expDecayPolicy.attractor :=
    tendsto_nhds_unique (expDecayPolicy_traj c).2.2 hlim
  have hzero : c * Real.exp (-1) = 0 := by
    simpa [expDecayPolicy, smul_eq_zero, unitVecOne_ne_zero] using heq
  rcases mul_eq_zero.mp hzero with rfl | hexp0
  · exact hc rfl
  · exact Real.exp_ne_zero (-1) hexp0

private lemma expDecayPolicy_not_asymp :
    ¬ IsAsymptoticallyStable expDecayPolicy.attractor
        (IsAndpTrajectory expDecayPolicy · (fun t : ℝ ↦ t • unitVecOne)) :=
  fun hasymp ↦
    expDecayPolicy_not_tendsto one_ne_zero
      (hasymp.2 _ (expDecayPolicy_traj 1).1)

/-- **Counterexample 1 (Unbounded Non-Controllable State with `C^∞` Positive Weights)**:
There exist an ANDP `P : AndpPolicy 1 1 1` with `(P.matrices 0 + (P.matrices 0)ᵀ).PosDef`,
`C^∞` smooth strictly positive weights `∀ x, 0 < P.weights 0 x`, and a smooth non-controllable
trajectory `xnc` such that for every `c ≠ 0`, there is a smooth trajectory `xc` starting at
`c • unitVecOne` that converges to `(c * Real.exp (-1)) • unitVecOne ≠ P.attractor`. Consequently,
both global asymptotic stability and local attractivity fail. -/
theorem counterexample_unbounded_noncontrollable :
    ∃ (P : AndpPolicy 1 1 1) (xnc : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ i : Fin 1, (P.matrices i + (P.matrices i)ᵀ).PosDef) ∧
      (∀ i : Fin 1, ContDiff ℝ ⊤ (P.weights i)) ∧
      (∀ (i : Fin 1) (x : StateSplit 1 1), 0 < P.weights i x) ∧
      (∀ c : ℝ, c ≠ 0 →
        ∃ xc : ℝ → EuclideanSpace ℝ (Fin 1),
          IsAndpTrajectory P xc xnc ∧
          xc 0 = c • unitVecOne ∧
          ¬ Tendsto xc atTop (𝓝 P.attractor)) ∧
      ¬ IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc) ∧
      ¬ (∃ δ > 0, ∀ xc : ℝ → EuclideanSpace ℝ (Fin 1),
          IsAndpTrajectory P xc xnc → ‖xc 0 - P.attractor‖ < δ →
            Tendsto xc atTop (𝓝 P.attractor)) := by
  let xnc : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • unitVecOne
  have hnonzero : ∀ c : ℝ, c ≠ 0 →
      ∃ xc : ℝ → EuclideanSpace ℝ (Fin 1),
        IsAndpTrajectory expDecayPolicy xc xnc ∧
        xc 0 = c • unitVecOne ∧
        ¬ Tendsto xc atTop (𝓝 expDecayPolicy.attractor) := fun c hc ↦
    ⟨_, (expDecayPolicy_traj c).1, (expDecayPolicy_traj c).2.1, expDecayPolicy_not_tendsto hc⟩
  refine ⟨expDecayPolicy, xnc, expDecayPolicy_posDef, expDecayPolicy_contDiff,
    expDecayPolicy_pos, hnonzero, expDecayPolicy_not_asymp, ?_⟩
  rintro ⟨δ, hδ, hloc⟩
  have hpos : 0 < δ / 2 := half_pos hδ
  obtain ⟨xc, hxc, hxc0, hnlim⟩ := hnonzero (δ / 2) hpos.ne'
  refine hnlim (hloc xc hxc ?_)
  rw [hxc0, show expDecayPolicy.attractor = 0 from rfl, sub_zero, norm_smul,
    Real.norm_of_nonneg hpos.le, norm_unitVecOne, mul_one]
  exact half_lt_self hδ

/-- Explicit 1-layer feedforward neural network `ℝ² → ℝ¹` with linear readout
`(x_c, x_nc) ↦ -x_nc`, used to show why Section 4.1 line 224 must apply `softmax` normalization
rather than unnormalized exponential weights. -/
def unnormalizedExpNet : NeuralNetwork.ANN where
  inDim := 2
  outDim := 1
  chain := NeuralNetwork.ANNChain.single
    { weight := Matrix.of fun _ j ↦ if j.1 = 1 then -1 else 0
      bias := 0 }

private lemma unnormalizedExpNet_weight_eq (x : StateSplit 1 1) :
    Real.exp
        (unnormalizedExpNet.realizeAt id rfl rfl (stateSplitEquiv 1 1 x).ofLp (0 : Fin 1)) =
      Real.exp (-x.2 0) := by
  congr 1
  dsimp only [unnormalizedExpNet]
  rw [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.isValue, Matrix.of_apply, Nat.reduceAdd, ite_mul,
    neg_mul, one_mul, zero_mul, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_ne_one,
    ↓reduceIte, Nat.mod_succ, zero_add, Pi.zero_apply, add_zero, neg_inj]
  exact stateSplitEquiv_apply_natAdd 1 1 x 0

/-- **Counterexample 1b (Unnormalized Exponential Neural Network Weight)**:
For the 1-layer network `unnormalizedExpNet`, the unnormalized exponential weight
`w₀(x) = exp (unnormalizedExpNet.realizeAt id rfl rfl (stateSplitEquiv 1 1 x).ofLp (0 : Fin 1))`
equals `exp (-x.2 0)`, is `ContDiff ℝ ⊤`, and is strictly positive everywhere (`0 < w₀ x`), yet
`¬ IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc)`—confirming why Section 4.1
line 224 requires `softmax` normalization. -/
theorem counterexample_unnormalized_exp_ann :
    let w₀ : StateSplit 1 1 → ℝ := fun x ↦
      Real.exp
        (unnormalizedExpNet.realizeAt id rfl rfl (stateSplitEquiv 1 1 x).ofLp (0 : Fin 1))
    ∃ (P : AndpPolicy 1 1 1) (xnc : ℝ → EuclideanSpace ℝ (Fin 1)),
      P.weights = (fun _ ↦ w₀) ∧
      (∀ x : StateSplit 1 1, w₀ x = Real.exp (-x.2 0)) ∧
      (∀ i : Fin 1, (P.matrices i + (P.matrices i)ᵀ).PosDef) ∧
      ContDiff ℝ ⊤ w₀ ∧
      (∀ x : StateSplit 1 1, 0 < w₀ x) ∧
      (∀ i : Fin 1, ContDiff ℝ ⊤ (P.weights i)) ∧
      (∀ (i : Fin 1) (x : StateSplit 1 1), 0 < P.weights i x) ∧
      ¬ IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc) := by
  dsimp only
  let w₀ : StateSplit 1 1 → ℝ := fun x ↦
    Real.exp (unnormalizedExpNet.realizeAt id rfl rfl (stateSplitEquiv 1 1 x).ofLp (0 : Fin 1))
  have hw₀_fun : w₀ = expDecayPolicy.weights 0 := funext unnormalizedExpNet_weight_eq
  let P : AndpPolicy 1 1 1 :=
    { matrices := fun _ ↦ 1
      weights := fun _ ↦ w₀
      attractor := 0 }
  have hP_eq : P = expDecayPolicy := by
    ext <;> simp [P, expDecayPolicy, hw₀_fun]
  refine ⟨P, fun t ↦ t • unitVecOne, rfl, unnormalizedExpNet_weight_eq,
    hP_eq ▸ expDecayPolicy_posDef, ?_, ?_, hP_eq ▸ expDecayPolicy_contDiff,
    hP_eq ▸ expDecayPolicy_pos, hP_eq ▸ expDecayPolicy_not_asymp⟩
  · change ContDiff ℝ ⊤ w₀
    rw [hw₀_fun]
    exact expDecayPolicy_contDiff 0
  · intro x
    change 0 < w₀ x
    rw [hw₀_fun]
    exact expDecayPolicy_pos 0 x

/-- **Refutation of Literal Theorem 1**: the literal statement of Theorem 1
(`\label{eq:ds_theorem}`) in `arXiv:2305.12886v1`—assuming only `0 < N`, `0 < d_c`,
`(A_i + A_iᵀ).PosDef`, `C^∞` smoothness of `w_i`, and pointwise positivity `0 < w_i(x)`
without a uniform positive lower bound on `∑_i w_i(x)` or boundedness of `x_nc`—is false. -/
theorem not_literal_theorem_one :
    ¬ (∀ (N d_c d_nc : ℕ) (P : AndpPolicy N d_c d_nc),
      0 < N → 0 < d_c →
      (∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef) →
      (∀ i : Fin N, ContDiff ℝ ⊤ (P.weights i)) →
      (∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 < P.weights i x) →
      ∀ xnc : ℝ → EuclideanSpace ℝ (Fin d_nc),
        IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc)) := by
  intro h
  obtain ⟨P, xnc, hA, hw_smooth, hw_pos, _, hnot_asymp, _⟩ :=
    counterexample_unbounded_noncontrollable
  exact hnot_asymp (h 1 1 1 P zero_lt_one zero_lt_one hA hw_smooth hw_pos xnc)

/-- **Counterexample 2 (Discontinuous Strictly Positive Weight in the Autonomous `d_nc = 0` Case)**:
Even with `d_nc = 0` (no non-controllable state), there exist `P : AndpPolicy 1 1 0` with
`(P.matrices 0 + (P.matrices 0)ᵀ).PosDef` and `∀ x, 0 < P.weights 0 x` (omitting continuity)
admitting a smooth trajectory on `[0, ∞)` that converges to `unitVecOne ≠ P.attractor`. -/
theorem counterexample_discontinuous_weight_autonomous :
    ∃ (P : AndpPolicy 1 1 0) (xc : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ i : Fin 1, (P.matrices i + (P.matrices i)ᵀ).PosDef) ∧
      (∀ (i : Fin 1) (x : StateSplit 1 0), 0 < P.weights i x) ∧
      IsAndpTrajectory P xc 0 ∧
      Tendsto xc atTop (𝓝 unitVecOne) ∧
      unitVecOne ≠ P.attractor ∧
      ¬ IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · 0) := by
  let P : AndpPolicy 1 1 0 :=
    { matrices := fun _ ↦ 1
      weights := fun _ x ↦ if 1 < x.1 0 then (x.1 0 - 1) ^ 2 / x.1 0 else 1
      attractor := 0 }
  let xc : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 + (t + 1)⁻¹) • unitVecOne
  have hA : ∀ i : Fin 1, (P.matrices i + (P.matrices i)ᵀ).PosDef :=
    fun _ ↦ one_add_one_posDef_one
  have hw_pos : ∀ (i : Fin 1) (x : StateSplit 1 0), 0 < P.weights i x := by
    intro _ x
    dsimp only [P]
    split_ifs with hx
    · have hx1 : 0 < (x.1 0 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx)
      have hx0 : 0 < x.1 0 := zero_lt_one.trans hx
      exact div_pos hx1 hx0
    · exact zero_lt_one
  have htraj : IsAndpTrajectory P xc 0 := by
    refine IsAndpTrajectory.of_hasDerivAt fun t (ht : 0 ≤ t) ↦ ?_
    have ht1 : 0 < t + 1 := by linarith
    have hinv : HasDerivAt (fun u : ℝ ↦ 1 + (u + 1)⁻¹) (-1 / (t + 1) ^ 2) t :=
      (((hasDerivAt_id t).add_const 1).inv ht1.ne').const_add 1
    have hvec : HasDerivAt xc ((-1 / (t + 1) ^ 2) • unitVecOne) t :=
      hinv.smul_const unitVecOne
    refine hvec.congr_deriv ?_
    have hgt1 : 1 < (xc t).1 0 := by
      simp only [xc, PiLp.smul_apply, unitVecOne_apply, smul_eq_mul, mul_one]
      exact lt_add_of_pos_right 1 (inv_pos.mpr ht1)
    ext i
    fin_cases i
    simp only [P, AndpPolicy.field_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, zero_sub,
      PiLp.neg_apply, PiLp.smul_apply, unitVecOne_apply, smul_eq_mul, mul_one, Matrix.one_mulVec]
    rw [ite_eq_left hgt1]
    simp only [xc, PiLp.smul_apply, unitVecOne_apply, smul_eq_mul, mul_one]
    field_simp [ht1.ne']
    ring
  have hlim : Tendsto xc atTop (𝓝 unitVecOne) := by
    have ht1 : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    have hinv : Tendsto (fun t : ℝ ↦ (1 : ℝ) + (t + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht1)
    simpa [xc] using hinv.smul_const unitVecOne
  have hne : unitVecOne ≠ P.attractor := unitVecOne_ne_zero
  refine ⟨P, xc, hA, hw_pos, htraj, hlim, hne, fun hasymp ↦ ?_⟩
  exact hne (tendsto_nhds_unique hlim (hasymp.2 xc htraj))

private noncomputable def psdOneDimPolicy : AndpPolicy 1 1 0 where
  matrices := fun _ ↦ 0
  weights := fun _ _ ↦ 1
  attractor := 0

private lemma psdOneDimPolicy_posSemidef :
    ∀ i : Fin 1, (psdOneDimPolicy.matrices i + (psdOneDimPolicy.matrices i)ᵀ).PosSemidef := by
  intro _
  simpa [psdOneDimPolicy] using
    (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix (Fin 1) (Fin 1) ℝ))

private lemma psdOneDimPolicy_traj :
    IsAndpTrajectory psdOneDimPolicy (fun _ ↦ unitVecOne) 0 := by
  refine IsAndpTrajectory.of_hasDerivAt fun t _ ↦ ?_
  have hzero : psdOneDimPolicy.field (unitVecOne, (0 : ℝ → EuclideanSpace ℝ (Fin 0)) t) = 0 := by
    simp [psdOneDimPolicy, AndpPolicy.field_def]
  rw [hzero]
  exact hasDerivAt_const t unitVecOne

private lemma psdOneDimPolicy_not_tendsto :
    ¬ Tendsto (fun _ : ℝ ↦ unitVecOne) atTop (𝓝 psdOneDimPolicy.attractor) :=
  fun hlim ↦ unitVecOne_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Counterexample 3a (Positive Semidefinite vs. Positive Definite Symmetric Part, 1D)**:
If `A_0 + A_0ᵀ` is only positive semidefinite (`PosSemidef`) rather than positive definite
(`PosDef`), taking `A_0 = 0` and `w_0 ≡ 1` yields a constant nonzero trajectory `xc t = unitVecOne`
that does not converge to `P.attractor = 0`. -/
theorem counterexample_psd_not_pd_one_dim :
    ∃ (P : AndpPolicy 1 1 0),
      (∀ i : Fin 1, (P.matrices i + (P.matrices i)ᵀ).PosSemidef) ∧
      (∀ (i : Fin 1) (x : StateSplit 1 0), 0 < P.weights i x) ∧
      IsAndpTrajectory P (fun _ ↦ unitVecOne) 0 ∧
      ¬ Tendsto (fun _ : ℝ ↦ unitVecOne) atTop (𝓝 P.attractor) :=
  ⟨psdOneDimPolicy, psdOneDimPolicy_posSemidef, fun _ _ ↦ zero_lt_one,
    psdOneDimPolicy_traj, psdOneDimPolicy_not_tendsto⟩

/-- **Counterexample 3b (Positive Semidefinite Skew-Symmetric Rotation in 2D)**:
For the `2 × 2` skew-symmetric matrix `A_0 = [[0, 1], [-1, 0]]`, we have `A_0 + A_0ᵀ = 0`
(positive semidefinite) and `w_0 ≡ 1 > 0`, yet the circular trajectory `t ↦ (cos t, sin t)`
satisfies `‖xc t‖ = 1` for all `t` and never converges to the attractor `(0, 0)`. -/
theorem counterexample_psd_not_pd_rotation :
    ∃ (P : AndpPolicy 1 2 0) (xc : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 1, (P.matrices i + (P.matrices i)ᵀ).PosSemidef) ∧
      (∀ (i : Fin 1) (x : StateSplit 2 0), 0 < P.weights i x) ∧
      IsAndpTrajectory P xc 0 ∧
      (∀ t : ℝ, ‖xc t‖ = 1) ∧
      ¬ Tendsto xc atTop (𝓝 P.attractor) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let P : AndpPolicy 1 2 0 :=
    { matrices := fun _ ↦ A₀
      weights := fun _ _ ↦ 1
      attractor := 0 }
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let xc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
  have hsum0 : A₀ + A₀ᵀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, Function.swap]
  have hpsd : ∀ i : Fin 1, (P.matrices i + (P.matrices i)ᵀ).PosSemidef := by
    intro _
    simpa [P, hsum0] using
      (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix (Fin 2) (Fin 2) ℝ))
  have htraj : IsAndpTrajectory P xc 0 := by
    refine IsAndpTrajectory.of_hasDerivAt fun t _ ↦ ?_
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos u • e₀) ((-Real.sin t) • e₀) t :=
      (Real.hasDerivAt_cos t).smul_const e₀
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin u • e₁) ((Real.cos t) • e₁) t :=
      (Real.hasDerivAt_sin t).smul_const e₁
    refine (hcos.add hsin).congr_deriv ?_
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, AndpPolicy.field_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp only [P, one_smul, zero_sub, map_neg, PiLp.neg_apply, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [A₀, xc, e₀, e₁]
  have hnorm : ∀ t : ℝ, ‖xc t‖ = 1 := by
    intro t
    have hsq : ‖xc t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [xc, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      exact Real.cos_sq_add_sin_sq t
    nlinarith [norm_nonneg (xc t)]
  refine ⟨P, xc, hpsd, fun _ _ ↦ zero_lt_one, htraj, hnorm, fun hlim ↦ ?_⟩
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖xc t‖) atTop (𝓝 ‖P.attractor‖) := hlim.norm
  simp only [P, norm_zero, hnorm] at hnorm_lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm_lim)

/-- **Refutation of Theorem 1 under Positive Semidefiniteness**: replacing strict positive
definiteness `(A_i + A_iᵀ).PosDef` in Theorem 1 by positive semidefiniteness
`(A_i + A_iᵀ).PosSemidef` (the inline prose annotation *"psd"* in Eq. (4)) fails even for
`N = 1`, `d_c = 1`, `d_nc = 0`, and constant `C^∞` weights `w_0 ≡ 1 > 0`. -/
theorem not_theorem_one_of_posSemidef :
    ¬ (∀ (N d_c d_nc : ℕ) (P : AndpPolicy N d_c d_nc),
      0 < N → 0 < d_c →
      (∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosSemidef) →
      (∀ i : Fin N, ContDiff ℝ ⊤ (P.weights i)) →
      (∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 < P.weights i x) →
      ∀ xnc : ℝ → EuclideanSpace ℝ (Fin d_nc),
        IsAsymptoticallyStable P.attractor (IsAndpTrajectory P · xnc)) := by
  intro h
  have hasymp := h 1 1 0 psdOneDimPolicy zero_lt_one zero_lt_one
    psdOneDimPolicy_posSemidef (fun _ ↦ contDiff_const) (fun _ _ ↦ zero_lt_one) 0
  exact psdOneDimPolicy_not_tendsto (hasymp.2 (fun _ ↦ unitVecOne) psdOneDimPolicy_traj)

end Papers.arxiv_2305_12886
