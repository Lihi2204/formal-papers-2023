module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "On sparse solution of
   tensor complementarity problem", arXiv:2304.11986 (v1), https://arxiv.org/abs/2304.11986.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2304_11986.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness of the Fischer–Burmeister Merit Function and Entry Lower Bounds

Formalization of Lemma 3.1 (`\label{facchini lemma}`, Facchinei–Pang 2007), Remark 3.2, and
Theorem 3.8 of `arXiv:2304.11986v1` (*On sparse solution of tensor complementarity problem*,
R. Deb and A. K. Das, 2023) on canonical `Complementarity.fischerBurmeister`,
`Complementarity.fischerBurmeisterVec`, `Complementarity.tensorMulVec`, `psiFB`, `regObj`, and
`IsLocalMinimizer`.

## Source correspondence (`main.tex`)

* Lemma 3.1 (`main.tex:438-453`): `fbScalarDerivA`, `fbScalarDerivB`, `fbGradV`, `fbGradZ`,
  `genGradPsiFB`, `abs_fbGradV_le_two`, `abs_fbGradZ_le_two`, `contDiff_psiFB`,
  `hasFDerivAt_psiFB`.
* Remark 3.2 (`main.tex:456-461`): `gradPsiFB`, `hasFDerivAt_tensorMulVec_of_isSemiSymmetric`,
  `hasFDerivAt_contract_of_isSemiSymmetric`, `hasFDerivAt_psiFB_of_isSemiSymmetric`.
* Theorem 3.8 (`main.tex:465-519`): `entryLowerBound`,
  `gradPsiFB_add_reg_eq_zero_of_isLocalMinimizer_of_ne_zero`,
  `norm_gradPsiFB_eq_of_isLocalMinimizer_of_ne_zero`, `abs_eq_zero_of_lt_entryLowerBound`,
  `abs_eq_zero_of_lt_entryLowerBound_of_isSymmetric`, `l0Norm_mul_entryLowerBound_rpow_le`,
  `l0Norm_le_of_isLocalMinimizer`, `l0Norm_le_of_isLocalMinimizer_of_isSymmetric`. Note that
  `entryLowerBound` includes `√(f(u_0))` from `main.tex:508` (see
  `Papers/arxiv_2304_11986/README.md`, `## Formalization Notes`).
-/

open Filter
open scoped Topology

namespace Papers.arxiv_2304_11986

/-! ### Generalized Gradient Definitions -/

public section

/-- First partial derivative coefficient `v_i` of `ϕ_FB(a, b)` with subgradient parameter `ρ`. -/
noncomputable def fbScalarDerivA (ρ a b : ℝ) : ℝ :=
  if a = 0 ∧ b = 0 then ρ - 1 else a / Real.sqrt (a ^ 2 + b ^ 2) - 1

/-- Definitional expansion of `fbScalarDerivA`. -/
theorem fbScalarDerivA_def (ρ a b : ℝ) :
    fbScalarDerivA ρ a b =
      if a = 0 ∧ b = 0 then ρ - 1 else a / Real.sqrt (a ^ 2 + b ^ 2) - 1 := by
  unfold fbScalarDerivA; rfl

/-- Second partial derivative coefficient `z_i` of `ϕ_FB(a, b)` with subgradient parameter `ξ`. -/
noncomputable def fbScalarDerivB (ξ a b : ℝ) : ℝ :=
  if a = 0 ∧ b = 0 then ξ - 1 else b / Real.sqrt (a ^ 2 + b ^ 2) - 1

/-- Definitional expansion of `fbScalarDerivB`. -/
theorem fbScalarDerivB_def (ξ a b : ℝ) :
    fbScalarDerivB ξ a b =
      if a = 0 ∧ b = 0 then ξ - 1 else b / Real.sqrt (a ^ 2 + b ^ 2) - 1 := by
  unfold fbScalarDerivB; rfl

/-- Diagonal entry `v_i(u)` of `D_v(u)` in Lemma 3.1 (`main.tex:444-447`). -/
noncomputable def fbGradV {m : ℕ} {V : Type*} [Fintype V]
    (ρ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) : ℝ :=
  fbScalarDerivA (ρ i) (u i) (tcpMap A q u i)

/-- Coordinate evaluation of `fbGradV`. -/
@[simp]
theorem fbGradV_apply {m : ℕ} {V : Type*} [Fintype V]
    (ρ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) :
    fbGradV ρ A q u i = fbScalarDerivA (ρ i) (u i) (tcpMap A q u i) := by
  unfold fbGradV; rfl

/-- Diagonal entry `z_i(u)` of `D_z(u)` in Lemma 3.1 (`main.tex:448-451`). -/
noncomputable def fbGradZ {m : ℕ} {V : Type*} [Fintype V]
    (ξ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) : ℝ :=
  fbScalarDerivB (ξ i) (u i) (tcpMap A q u i)

/-- Coordinate evaluation of `fbGradZ`. -/
@[simp]
theorem fbGradZ_apply {m : ℕ} {V : Type*} [Fintype V]
    (ξ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) :
    fbGradZ ξ A q u i = fbScalarDerivB (ξ i) (u i) (tcpMap A q u i) := by
  unfold fbGradZ; rfl

/-- General gradient `[D_v(u) + (∇ (𝒜 u^{m-1}))^T D_z(u)] Φ_FB(u)` (`main.tex:441`). -/
noncomputable def genGradPsiFB {m : ℕ} {V : Type*} [Fintype V]
    (ρ ξ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) : ℝ := by
  classical
  exact fbGradV ρ A q u i * Complementarity.fischerBurmeisterVec u (tcpMap A q u) i +
    ∑ j : V, fderiv ℝ (Complementarity.tensorMulVec A) u (Pi.single i 1) j *
      fbGradZ ξ A q u j * Complementarity.fischerBurmeisterVec u (tcpMap A q u) j

/-- Definitional expansion of `genGradPsiFB`. -/
theorem genGradPsiFB_def {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (ρ ξ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) :
    genGradPsiFB ρ ξ A q u i =
      fbGradV ρ A q u i * Complementarity.fischerBurmeisterVec u (tcpMap A q u) i +
        ∑ j : V, fderiv ℝ (Complementarity.tensorMulVec A) u (Pi.single i 1) j *
          fbGradZ ξ A q u j * Complementarity.fischerBurmeisterVec u (tcpMap A q u) j := by
  unfold genGradPsiFB
  congr!

/-- Semi-symmetric gradient `[D_v(u) + (m - 1) (𝒜 u^{m-2})^T D_z(u)] Φ_FB(u)` (`main.tex:459`). -/
noncomputable def gradPsiFB {m : ℕ} {V : Type*} [Fintype V]
    (ρ ξ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) : ℝ :=
  fbGradV ρ A q u i * Complementarity.fischerBurmeisterVec u (tcpMap A q u) i +
    ∑ j : V, ((m : ℝ) - 1) * contractMat A u j i * fbGradZ ξ A q u j *
      Complementarity.fischerBurmeisterVec u (tcpMap A q u) j

/-- Definitional expansion of `gradPsiFB`. -/
theorem gradPsiFB_def {m : ℕ} {V : Type*} [Fintype V]
    (ρ ξ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) (i : V) :
    gradPsiFB ρ ξ A q u i =
      fbGradV ρ A q u i * Complementarity.fischerBurmeisterVec u (tcpMap A q u) i +
        ∑ j : V, ((m : ℝ) - 1) * contractMat A u j i * fbGradZ ξ A q u j *
          Complementarity.fischerBurmeisterVec u (tcpMap A q u) j := by
  unfold gradPsiFB; rfl

end

/-! ### Private Calculus and Semi-Symmetry Helpers -/

section PrivateCalculusHelpers

private lemma fbScalarDerivB_eq_swap (ξ a b : ℝ) :
    fbScalarDerivB ξ a b = fbScalarDerivA ξ b a := by
  rw [fbScalarDerivB_def, fbScalarDerivA_def]
  have hiff : (a = 0 ∧ b = 0) ↔ (b = 0 ∧ a = 0) := and_comm
  simp [hiff, add_comm]

private lemma abs_fbScalarDerivA_le_two {ρ ξ : ℝ} (hρξ : ρ ^ 2 + ξ ^ 2 ≤ 1) (a b : ℝ) :
    |fbScalarDerivA ρ a b| ≤ 2 := by
  rw [fbScalarDerivA_def]
  split_ifs with h0
  · have hρ : |ρ| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg ρ, sq_nonneg ξ], by nlinarith [sq_nonneg ρ, sq_nonneg ξ]⟩
    linarith [abs_sub ρ 1, abs_one (α := ℝ)]
  · have ha_le : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
    have hdiv : |a / Real.sqrt (a ^ 2 + b ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (a ^ 2 + b ^ 2)) with hs | hs
      · rw [← hs, div_zero]; exact zero_le_one
      · exact (div_le_one hs).mpr ha_le
    linarith [abs_sub (a / Real.sqrt (a ^ 2 + b ^ 2)) 1, abs_one (α := ℝ)]

private lemma half_fb_sq_le_norm_sq (p : ℝ × ℝ) :
    (1 / 2 : ℝ) * Complementarity.fischerBurmeister p.1 p.2 ^ 2 ≤ 6 * ‖p‖ ^ 2 := by
  have ha2 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le p) 2
  have hb2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le p) 2
  have hsqrt_sq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [Complementarity.fischerBurmeister_def]
  nlinarith [sq_nonneg (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + (p.1 + p.2)), sq_nonneg (p.1 - p.2)]

private lemma hasFDerivAt_half_fb_sq (ρ ξ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * Complementarity.fischerBurmeister x.1 x.2 ^ 2)
      ((fbScalarDerivA ρ p.1 p.2 * Complementarity.fischerBurmeister p.1 p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (fbScalarDerivB ξ p.1 p.2 * Complementarity.fischerBurmeister p.1 p.2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  by_cases hp0 : p.1 = 0 ∧ p.2 = 0
  · obtain rfl : p = (0, 0) := Prod.ext hp0.1 hp0.2
    simp only [Complementarity.fischerBurmeister_zero_zero, mul_zero, zero_smul, add_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [sub_zero, zero_apply, Prod.fst_add, Prod.snd_add, zero_add,
      Complementarity.fischerBurmeister_zero_zero, mul_zero, zero_pow two_ne_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c / 6, div_pos hc (by norm_num), fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    have h6 : 6 * ‖h‖ ≤ c := by linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mp hh]
    calc
      (1 / 2 : ℝ) * Complementarity.fischerBurmeister h.1 h.2 ^ 2
        ≤ 6 * ‖h‖ ^ 2 := half_fb_sq_le_norm_sq h
      _ = (6 * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
  · have hsum_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle; push Not at hle
      exact hp0 ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])⟩
    have hf1 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have hg : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      convert (hf1.pow 2).add (hf2.pow 2) using 1
      ext <;> simp
    have hsqrt := (Real.hasDerivAt_sqrt hsum_pos.ne').comp_hasFDerivAt p hg
    have hfb : HasFDerivAt (fun x : ℝ × ℝ ↦ Complementarity.fischerBurmeister x.1 x.2)
        ((fbScalarDerivA ρ p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (fbScalarDerivB ξ p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hsub := hsqrt.sub (hf1.add hf2)
      have hdef_fb : (fun x : ℝ × ℝ ↦ Complementarity.fischerBurmeister x.1 x.2) =
          (fun x : ℝ × ℝ ↦ Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) -
            ((fun x : ℝ × ℝ ↦ x.1) + (fun x : ℝ × ℝ ↦ x.2)) :=
        funext fun x ↦ Complementarity.fischerBurmeister_def x.1 x.2
      rw [hdef_fb]
      refine hsub.congr_fderiv ?_
      ext <;> simp [fbScalarDerivA_def, fbScalarDerivB_def, hp0] <;> field_simp [hsum_pos.ne']
    convert (hfb.pow 2).const_mul (1 / 2 : ℝ) using 1
    ext <;> simp <;> ring

private lemma contDiff_half_fb_sq :
    ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * Complementarity.fischerBurmeister x.1 x.2 ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_half_fb_sq 0 0 x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun x : ℝ × ℝ ↦ (1 / 2 : ℝ) * Complementarity.fischerBurmeister x.1 x.2 ^ 2) =
      fun p : ℝ × ℝ ↦
        (fbScalarDerivA 0 p.1 p.2 * Complementarity.fischerBurmeister p.1 p.2) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (fbScalarDerivB 0 p.1 p.2 * Complementarity.fischerBurmeister p.1 p.2) •
            ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext fun p ↦ (hasFDerivAt_half_fb_sq 0 0 p).fderiv]
  have hcontA : Continuous fun p : ℝ × ℝ ↦
      fbScalarDerivA 0 p.1 p.2 * Complementarity.fischerBurmeister p.1 p.2 := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp0 : p.1 = 0 ∧ p.2 = 0
    · obtain rfl : p = (0, 0) := Prod.ext hp0.1 hp0.2
      rw [ContinuousAt, show fbScalarDerivA 0 0 0 *
        Complementarity.fischerBurmeister 0 0 = 0 by simp]
      have hfb_tend :
          Tendsto (fun x : ℝ × ℝ ↦ Complementarity.fischerBurmeister x.1 x.2)
            (𝓝 (0, 0)) (𝓝 0) := by
        simpa using Complementarity.continuous_fischerBurmeister.tendsto (0, 0)
      refine squeeze_zero_norm'
        (a := fun x : ℝ × ℝ ↦ 2 * |Complementarity.fischerBurmeister x.1 x.2|)
        (Filter.Eventually.of_forall fun x ↦ ?_) (by simpa using hfb_tend.abs.const_mul 2)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_fbScalarDerivA_le_two (by norm_num : (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1) x.1 x.2)
        (abs_nonneg _)
    · have hne : p ≠ (0, 0) := fun h ↦ hp0 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have hcont_on : ContinuousOn
          (fun x : ℝ × ℝ ↦ (x.1 / Real.sqrt (x.1 ^ 2 + x.2 ^ 2) - 1) *
            Complementarity.fischerBurmeister x.1 x.2)
          {x : ℝ × ℝ | x ≠ (0, 0)} := by
        intro x hx
        have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 := by
          by_contra hle; push Not at hle
          exact hx (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))
            (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])))
        exact (((continuous_fst.continuousWithinAt.div
          ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.continuousWithinAt
          (Real.sqrt_ne_zero'.mpr hpos)).sub continuousWithinAt_const).mul
            Complementarity.continuous_fischerBurmeister.continuousWithinAt)
      have hev : (fun x : ℝ × ℝ ↦ fbScalarDerivA 0 x.1 x.2 *
            Complementarity.fischerBurmeister x.1 x.2) =ᶠ[𝓝 p]
          (fun x : ℝ × ℝ ↦ (x.1 / Real.sqrt (x.1 ^ 2 + x.2 ^ 2) - 1) *
            Complementarity.fischerBurmeister x.1 x.2) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with x hx
        simp [fbScalarDerivA_def, show ¬ (x.1 = 0 ∧ x.2 = 0) from fun h ↦ hx (Prod.ext h.1 h.2)]
      exact (hcont_on.continuousAt (isOpen_ne.mem_nhds hne)).congr_of_eventuallyEq hev
  have hcontB : Continuous fun p : ℝ × ℝ ↦
      fbScalarDerivB 0 p.1 p.2 * Complementarity.fischerBurmeister p.1 p.2 := by
    have hswap : (fun p : ℝ × ℝ ↦
        fbScalarDerivB 0 p.1 p.2 * Complementarity.fischerBurmeister p.1 p.2) =
        (fun p : ℝ × ℝ ↦ fbScalarDerivA 0 p.1 p.2 *
          Complementarity.fischerBurmeister p.1 p.2) ∘ Prod.swap :=
      funext fun p ↦ by simp [fbScalarDerivB_eq_swap, Complementarity.fischerBurmeister_comm]
    rw [hswap]
    exact hcontA.comp continuous_swap
  exact (hcontA.smul continuous_const).add (hcontB.smul continuous_const)

private lemma hasFDerivAt_fin_prod {r : ℕ} {V : Type*} [Finite V] (α : Fin r → V) (u : V → ℝ) :
    HasFDerivAt (fun x : V → ℝ ↦ ∏ l : Fin r, x (α l))
      (∑ s : Fin r, (∏ l ∈ Finset.univ.erase s, u (α l)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (α s)) u := by
  let _ : Fintype V := Fintype.ofFinite V
  have hgen : ∀ S : Finset (Fin r),
      HasFDerivAt (fun x : V → ℝ ↦ ∏ l ∈ S, x (α l))
        (∑ s ∈ S, (∏ l ∈ S.erase s, u (α l)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (α s)) u := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (1 : ℝ) u
    | insert a S ha ih =>
      have hfun : (fun x : V → ℝ ↦ ∏ l ∈ insert a S, x (α l)) =
          (fun x : V → ℝ ↦ x (α a)) • (fun x : V → ℝ ↦ ∏ l ∈ S, x (α l)) :=
        funext fun x ↦ by simp [Finset.prod_insert ha, smul_eq_mul]
      rw [hfun]
      convert HasFDerivAt.smul (E := V → ℝ) (𝕜 := ℝ) (F := ℝ) (hasFDerivAt_apply (α a) u) ih using 1
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsa : s ≠ a := fun h ↦ ha (h ▸ hs)
        rw [smul_smul, Finset.erase_insert_of_ne hsa.symm, Finset.prod_insert (by simp [ha])]
      · ext h; simp [mul_comm]
  exact hgen Finset.univ

private lemma semiSymmetric_slot_sum {r' : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A)
    (u h : V → ℝ) (j : V) (s : Fin (r' + 1)) :
    (∑ α : Fin (r' + 1) → V, A (Fin.cons j α) *
      ((∏ l ∈ Finset.univ.erase s, u (α l)) * h (α s))) =
    ∑ i : V, contractMat A u j i * h i := by
  let σ : Equiv.Perm (Fin (r' + 1)) := Equiv.swap 0 s
  rw [← Equiv.sum_comp (Equiv.piCongrLeft (fun _ : Fin (r' + 1) ↦ V) σ)]
  have hterm : ∀ β : Fin (r' + 1) → V,
      A (Fin.cons j (β ∘ σ.symm)) *
        ((∏ l ∈ Finset.univ.erase s, u ((β ∘ σ.symm) l)) * h ((β ∘ σ.symm) s)) =
      A (Fin.cons j (Fin.cons (β 0) (fun k : Fin r' ↦ β k.succ))) *
        ((∏ k : Fin r', u (β k.succ)) * h (β 0)) := by
    intro β
    have hβ_eq : Fin.cons (β 0) (fun k : Fin r' ↦ β k.succ) = β :=
      funext fun idx ↦ Fin.cases rfl (fun _ ↦ rfl) idx
    have hprod_eq : ∏ l ∈ Finset.univ.erase s, u ((β ∘ σ.symm) l) =
        ∏ k : Fin r', u (β k.succ) := by
      have himg : Finset.image Fin.succ Finset.univ = Finset.univ.erase (0 : Fin (r' + 1)) := by
        ext idx; exact Fin.cases (by simp) (fun _ ↦ by simp) idx
      have hprod_succ : ∏ k : Fin r', u (β k.succ) =
          ∏ idx ∈ Finset.univ.erase (0 : Fin (r' + 1)), u (β idx) := by
        rw [← himg, Finset.prod_image (fun a _ b _ hab ↦ Fin.succ_injective _ hab)]
      rw [hprod_succ]
      refine Finset.prod_bij (fun l _ ↦ σ.symm l)
        (fun l hl ↦ ?_) (fun _ _ _ _ hab ↦ σ.symm.injective hab)
        (fun idx hidx ↦ ⟨σ idx, ?_, by simp⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl ⊢
        exact fun h0 ↦ hl (by simpa [σ] using σ.symm_apply_eq.mp h0)
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hidx ⊢
        exact fun hs ↦ hidx (σ.injective (by simpa [σ] using hs))
    have hA_eq : A (Fin.cons j (β ∘ σ.symm)) = A (Fin.cons j β) := hA j σ.symm β
    have hs_eq : (β ∘ σ.symm) s = β 0 := by simp [σ]
    rw [hA_eq, hβ_eq, hs_eq, hprod_eq]
  have hpi_eq : ∀ β : Fin (r' + 1) → V,
      (Equiv.piCongrLeft (fun _ : Fin (r' + 1) ↦ V) σ) β = β ∘ σ.symm := fun β ↦
    funext fun idx ↦ by simp [Equiv.piCongrLeft_apply]
  simp_rw [hpi_eq, hterm]
  rw [← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [contractMat_apply_add_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Hypermatrix.equivCons_apply, Hypermatrix.consIdx_zero, Hypermatrix.consIdx_succ]
  ring

private lemma eq_zero_of_regObj_nonpos {m : ℕ} {V : Type*} [Fintype V] {p t : ℝ}
    (hp0 : 0 < p) (ht : 0 < t) {A : Hypermatrix m V ℝ} {q u0 uStar : V → ℝ}
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0)
    (hf0 : regObj p t A q u0 ≤ 0) : uStar = 0 := by
  have htlp : t * lpPowNorm p uStar ≤ 0 := by
    have := psiFB_nonneg A q uStar; rw [regObj_def] at hobj_le; linarith
  exact (lpPowNorm_eq_zero_iff hp0).mp
    (le_antisymm (nonpos_of_mul_nonpos_right htlp ht) (lpPowNorm_nonneg p uStar))

end PrivateCalculusHelpers

/-! ### Lemma 3.1 and Remark 3.2 -/

public section

section Lemma31AndRemark32

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Uniform bound `|fbGradV ρ A q u i| ≤ 2` whenever `ρ i ^ 2 + ξ i ^ 2 ≤ 1`. -/
theorem abs_fbGradV_le_two {ρ ξ : V → ℝ} {A : Hypermatrix m V ℝ} {q u : V → ℝ} {i : V}
    (hρξ : ρ i ^ 2 + ξ i ^ 2 ≤ 1) :
    |fbGradV ρ A q u i| ≤ 2 :=
  abs_fbScalarDerivA_le_two hρξ (u i) (tcpMap A q u i)

/-- Uniform bound `|fbGradZ ξ A q u i| ≤ 2` whenever `ρ i ^ 2 + ξ i ^ 2 ≤ 1`. -/
theorem abs_fbGradZ_le_two {ρ ξ : V → ℝ} {A : Hypermatrix m V ℝ} {q u : V → ℝ} {i : V}
    (hρξ : ρ i ^ 2 + ξ i ^ 2 ≤ 1) :
    |fbGradZ ξ A q u i| ≤ 2 := by
  rw [fbGradZ_apply, fbScalarDerivB_eq_swap]
  exact abs_fbScalarDerivA_le_two (ξ := ρ i) (by linarith) (tcpMap A q u i) (u i)

/-- Smoothness (`ContDiff ℝ 1`) of `Complementarity.tensorMulVec A`. -/
theorem contDiff_tensorMulVec (A : Hypermatrix m V ℝ) :
    ContDiff ℝ 1 (Complementarity.tensorMulVec A) := by
  rw [funext (tensorMulVec_eq_contract A)]
  cases m with
  | zero =>
    rw [show Hypermatrix.contract A = fun _ : V → ℝ ↦ (0 : V → ℝ) by ext u i; simp]
    exact contDiff_const
  | succ r =>
    rw [contDiff_pi]; intro i; simp only [Hypermatrix.contract_apply_succ]; fun_prop

/-- Smoothness (`ContDiff ℝ 1`) of `tcpMap A q`. -/
theorem contDiff_tcpMap (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    ContDiff ℝ 1 (tcpMap A q) :=
  (contDiff_tensorMulVec A).add contDiff_const

/-- **Lemma 3.1 (Smoothness, Facchinei–Pang 2007)**:
`Ψ_FB(u) = (1/2) ‖Φ_FB(u)‖_2^2` is continuously differentiable (`C¹`) everywhere on `ℝ^V`. -/
theorem contDiff_psiFB (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    ContDiff ℝ 1 (psiFB A q) := by
  have hdef : psiFB A q = fun u : V → ℝ ↦
      ∑ i : V, (1 / 2 : ℝ) * Complementarity.fischerBurmeister (u i) (tcpMap A q u i) ^ 2 := by
    ext u
    rw [psiFB_def, Finset.mul_sum]
  rw [hdef]
  refine ContDiff.sum fun i _ ↦ ?_
  have h1 : ContDiff ℝ 1 (fun u : V → ℝ ↦ u i) := contDiff_apply ℝ (fun _ : V ↦ ℝ) i
  have h2 : ContDiff ℝ 1 (fun u : V → ℝ ↦ tcpMap A q u i) :=
    (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).comp (contDiff_tcpMap A q)
  exact contDiff_half_fb_sq.comp (h1.prodMk h2)

/-- **Lemma 3.1 (Gradient formula, Facchinei–Pang 2007)**:
The Fréchet derivative of `Ψ_FB` at `u` is represented by `genGradPsiFB ρ ξ A q u`. -/
theorem hasFDerivAt_psiFB (ρ ξ : V → ℝ) (A : Hypermatrix m V ℝ) (q u : V → ℝ) :
    HasFDerivAt (psiFB A q)
      (∑ i : V, genGradPsiFB ρ ξ A q u i •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i : (V → ℝ) →L[ℝ] ℝ)) u := by
  classical
  have hdiff_c : DifferentiableAt ℝ (Complementarity.tensorMulVec A) u :=
    ((contDiff_tensorMulVec A).differentiable one_ne_zero).differentiableAt
  let f : V → (V → ℝ) → ℝ := fun j x ↦
    (1 / 2 : ℝ) * Complementarity.fischerBurmeister (x j) (tcpMap A q x j) ^ 2
  let f' : V → (V → ℝ) →L[ℝ] ℝ := fun j ↦
    ((fbScalarDerivA (ρ j) (u j) (tcpMap A q u j) *
          Complementarity.fischerBurmeister (u j) (tcpMap A q u j)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (fbScalarDerivB (ξ j) (u j) (tcpMap A q u j) *
          Complementarity.fischerBurmeister (u j) (tcpMap A q u j)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j : (V → ℝ) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j : (V → ℝ) →L[ℝ] ℝ).comp
          (fderiv ℝ (Complementarity.tensorMulVec A) u)))
  have hterm : ∀ j ∈ (Finset.univ : Finset V), HasFDerivAt (f j) (f' j) u := by
    intro j _
    have hcoord_c : HasFDerivAt (fun w : V → ℝ ↦ w j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j : (V → ℝ) →L[ℝ] ℝ)
        (Complementarity.tensorMulVec A u) :=
      hasFDerivAt_apply j (Complementarity.tensorMulVec A u)
    have hcoord_u : HasFDerivAt (fun x : V → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j : (V → ℝ) →L[ℝ] ℝ) u :=
      hasFDerivAt_apply j u
    have htcp_deriv : HasFDerivAt (fun x : V → ℝ ↦ tcpMap A q x j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j : (V → ℝ) →L[ℝ] ℝ).comp
          (fderiv ℝ (Complementarity.tensorMulVec A) u)) u :=
      (hcoord_c.comp u hdiff_c.hasFDerivAt).add_const (q j)
    exact (hasFDerivAt_half_fb_sq (ρ j) (ξ j) (u j, tcpMap A q u j)).comp u
      (hcoord_u.prodMk htcp_deriv)
  have hsum : HasFDerivAt (∑ j : V, f j) (∑ j : V, f' j) u :=
    HasFDerivAt.sum hterm
  have hfun_eq : psiFB A q = ∑ j : V, f j := by
    ext x
    rw [psiFB_def, Finset.mul_sum]
    simp [f]
  have hderiv_eq :
      (∑ i : V, genGradPsiFB ρ ξ A q u i •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i : (V → ℝ) →L[ℝ] ℝ)) =
      ∑ j : V, f' j := by
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hL_eval : ∀ j : V,
        fderiv ℝ (Complementarity.tensorMulVec A) u h j =
          ∑ i : V, h i * fderiv ℝ (Complementarity.tensorMulVec A) u (Pi.single i 1) j := by
      intro j
      have hh : h = ∑ i : V, h i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hh]
      simp [map_sum, map_smul, smul_eq_mul]
    simp only [f', genGradPsiFB_def, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, fbGradV_apply, fbGradZ_apply,
      Complementarity.fischerBurmeisterVec_apply]
    congr 1
    simp_rw [Finset.sum_mul, hL_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun_eq, hderiv_eq]
  exact hsum

/-- **Remark 3.2 (Derivative of semi-symmetric contraction)**: For semi-symmetric `A` of order
`r' + 2 ≥ 2`, `D(𝒜 u^{r'+1}) h` has `j`-th entry `∑ i, (r' + 1) (𝒜 u^{r'})_{j, i} h_i`. -/
theorem hasFDerivAt_tensorMulVec_of_isSemiSymmetric {r' : ℕ}
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) (u : V → ℝ) :
    HasFDerivAt (Complementarity.tensorMulVec A)
      (ContinuousLinearMap.pi fun j : V ↦
        ∑ i : V, ((((r' + 2 : ℕ) : ℝ) - 1) * contractMat A u j i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) u := by
  rw [funext (tensorMulVec_eq_contract A), hasFDerivAt_pi]
  intro j
  rw [show (fun x : V → ℝ ↦ Hypermatrix.contract A x j) =
      ∑ α : Fin (r' + 1) → V, fun x : V → ℝ ↦
        A (Fin.cons j α) * ∏ l : Fin (r' + 1), x (α l) by
    ext x; simp [Hypermatrix.contract_apply_succ]]
  have hsum_deriv := HasFDerivAt.sum fun α (_ : α ∈ Finset.univ) ↦
    (hasFDerivAt_fin_prod α u).const_mul (A (Fin.cons j α))
  convert hsum_deriv using 1
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, semiSymmetric_slot_sum hA u h j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [show (((r' + 2 : ℕ) : ℝ) - 1) = ((r' + 1 : ℕ) : ℝ) by push_cast; ring]

/-- Equivalent form of `hasFDerivAt_tensorMulVec_of_isSemiSymmetric` on `Hypermatrix.contract A`. -/
theorem hasFDerivAt_contract_of_isSemiSymmetric {r' : ℕ}
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) (u : V → ℝ) :
    HasFDerivAt (Hypermatrix.contract A)
      (ContinuousLinearMap.pi fun j : V ↦
        ∑ i : V, ((((r' + 2 : ℕ) : ℝ) - 1) * contractMat A u j i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) u := by
  rw [← funext (tensorMulVec_eq_contract A)]
  exact hasFDerivAt_tensorMulVec_of_isSemiSymmetric hA u

/-- For semi-symmetric `A` of order `r' + 2 ≥ 2`, `genGradPsiFB` equals `gradPsiFB`. -/
theorem genGradPsiFB_eq_gradPsiFB_of_isSemiSymmetric {r' : ℕ}
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A)
    (ρ ξ : V → ℝ) (q u : V → ℝ) (i : V) :
    genGradPsiFB ρ ξ A q u i = gradPsiFB ρ ξ A q u i := by
  classical
  rw [genGradPsiFB_def, gradPsiFB_def, (hasFDerivAt_tensorMulVec_of_isSemiSymmetric hA u).fderiv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- **Remark 3.2 (Gradient of `Ψ_FB` for semi-symmetric tensors, `main.tex:459`)**:
When `A` is semi-symmetric of order `r' + 2 ≥ 2`, the Fréchet derivative of `Ψ_FB` at `u` is
represented by `gradPsiFB ρ ξ A q u`. -/
theorem hasFDerivAt_psiFB_of_isSemiSymmetric {r' : ℕ}
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A)
    (ρ ξ : V → ℝ) (q u : V → ℝ) :
    HasFDerivAt (psiFB A q)
      (∑ i : V, gradPsiFB ρ ξ A q u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) u := by
  convert hasFDerivAt_psiFB ρ ξ A q u using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [genGradPsiFB_eq_gradPsiFB_of_isSemiSymmetric hA]

end Lemma31AndRemark32

/-! ### Theorem 3.8: Entry Lower Bound and Sparsity Upper Bound -/

section Theorem38

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Entry lower bound `L` from Theorem 3.8 (`main.tex:467, 508`), with `√f₀` in denominator. -/
noncomputable def entryLowerBound (p t : ℝ) (m : ℕ) (normA mu f0 : ℝ) : ℝ :=
  (t * p /
    (2 * Real.sqrt 2 * (1 + ((m : ℝ) - 1) * normA * mu ^ (m - 2)) * Real.sqrt f0)) ^
    ((1 : ℝ) / (1 - p))

/-- Definitional expansion of `entryLowerBound`. -/
theorem entryLowerBound_def (p t : ℝ) (m : ℕ) (normA mu f0 : ℝ) :
    entryLowerBound p t m normA mu f0 =
      (t * p /
        (2 * Real.sqrt 2 * (1 + ((m : ℝ) - 1) * normA * mu ^ (m - 2)) * Real.sqrt f0)) ^
        ((1 : ℝ) / (1 - p)) := by
  unfold entryLowerBound; rfl

/-- Positivity of `entryLowerBound` for `2 ≤ m`, `p > 0`, `t > 0`, `normA ≥ 0`, `mu ≥ 0`, and
`f0 > 0`. -/
theorem entryLowerBound_pos (hm : 2 ≤ m) {p t normA mu f0 : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hnorm : 0 ≤ normA) (hmu : 0 ≤ mu) (hf0 : 0 < f0) :
    0 < entryLowerBound p t m normA mu f0 := by
  rw [entryLowerBound_def]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have h1 : 0 < 1 + ((m : ℝ) - 1) * normA * mu ^ (m - 2) := by positivity
  exact Real.rpow_pos_of_pos (div_pos (mul_pos ht hp) (by positivity)) _

/-- Cauchy–Schwarz bound (`main.tex:504-505`) on the `i`-th coordinate of `∇ Ψ_FB(u*)`:
`|(∇ Ψ_FB(u*))_i| ≤ 2 √2 (1 + (m - 1) ‖𝒜‖_F μ^{m-2}) √(f(u₀))`. -/
private lemma abs_gradPsiFB_coord_le {p t : ℝ} (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} {q u0 uStar : V → ℝ} {ρ ξ : V → ℝ}
    (hρξ : ∀ j : V, ρ j ^ 2 + ξ j ^ 2 ≤ 1)
    {mu : ℝ} (hmu : 0 ≤ mu) (hu_norm : ‖WithLp.toLp 2 uStar‖ ≤ mu)
    (hpsi_le : psiFB A q uStar ≤ regObj p t A q u0) (i : V) :
    |gradPsiFB ρ ξ A q uStar i| ≤
      2 * Real.sqrt 2 * (1 + ((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2)) *
        Real.sqrt (regObj p t A q u0) := by
  classical
  let a : V → ℝ := fun j ↦ if j = i then fbGradV ρ A q uStar i else 0
  let b : V → ℝ := fun j ↦ ((m : ℝ) - 1) * contractMat A uStar j i * fbGradZ ξ A q uStar j
  let Φ : V → ℝ := Complementarity.fischerBurmeisterVec uStar (tcpMap A q uStar)
  have hgrad_eq : gradPsiFB ρ ξ A q uStar i = ∑ j : V, (a + b) j * Φ j := by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [gradPsiFB_def]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [a, hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [a, Φ]
  have hcs : |gradPsiFB ρ ξ A q uStar i| ≤ ‖WithLp.toLp 2 (a + b)‖ * ‖WithLp.toLp 2 Φ‖ := by
    rw [hgrad_eq]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a + b) Φ
    rw [← sq_euclideanNorm_eq_sum_sq (a + b), ← sq_euclideanNorm_eq_sum_sq Φ, ← mul_pow] at hsq
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  have hfb_norm : ‖WithLp.toLp 2 Φ‖ ≤ Real.sqrt 2 * Real.sqrt (regObj p t A q u0) := by
    rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq (norm_nonneg _), sq_euclideanNorm_eq_sum_sq]
    refine Real.sqrt_le_sqrt ?_
    rw [psiFB_def] at hpsi_le
    simp only [Φ, Complementarity.fischerBurmeisterVec_apply]
    linarith
  have ha_norm : ‖WithLp.toLp 2 a‖ ≤ 2 := by
    rw [euclideanNorm_le_iff_sum_sq_le zero_le_two]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [a, hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    have hv : |fbGradV ρ A q uStar i| ≤ 2 := abs_fbGradV_le_two (hρξ i)
    simpa [a, ← sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by linarith
  have hb_norm : ‖WithLp.toLp 2 b‖ ≤ 2 * (((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2)) := by
    have hB_nonneg : 0 ≤ 2 * (((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2)) :=
      mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hm1_nonneg (tensorFrobNorm_nonneg A))
        (pow_nonneg hmu _))
    rw [euclideanNorm_le_iff_sum_sq_le hB_nonneg]
    have hterm_le : ∀ j : V, b j ^ 2 ≤ (2 * ((m : ℝ) - 1)) ^ 2 * contractMat A uStar j i ^ 2 := by
      intro j
      have hz : |fbGradZ ξ A q uStar j| ≤ 2 := abs_fbGradZ_le_two (hρξ j)
      have hz_sq : fbGradZ ξ A q uStar j ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (fbGradZ ξ A q uStar j)]
      calc
        b j ^ 2 = (((m : ℝ) - 1) * contractMat A uStar j i) ^ 2 * fbGradZ ξ A q uStar j ^ 2 := by
          dsimp only [b]; ring
        _ ≤ (((m : ℝ) - 1) * contractMat A uStar j i) ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left hz_sq (sq_nonneg _)
        _ = (2 * ((m : ℝ) - 1)) ^ 2 * contractMat A uStar j i ^ 2 := by ring
    have hcol_le : ∑ j : V, contractMat A uStar j i ^ 2 ≤
        ∑ k : V, ∑ j : V, contractMat A uStar k j ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hpow_le : (‖WithLp.toLp 2 uStar‖ ^ (m - 2)) ^ 2 ≤ (mu ^ (m - 2)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _)
        (pow_le_pow_left₀ (norm_nonneg _) hu_norm (m - 2)) 2
    have hfrob_le := (sum_sq_contractMat_le hm A uStar).trans
      (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
    calc
      ∑ j : V, b j ^ 2 ≤ ∑ j : V, (2 * ((m : ℝ) - 1)) ^ 2 * contractMat A uStar j i ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (2 * ((m : ℝ) - 1)) ^ 2 * ∑ j : V, contractMat A uStar j i ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (2 * ((m : ℝ) - 1)) ^ 2 * (tensorFrobNorm A ^ 2 * (mu ^ (m - 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hcol_le.trans hfrob_le) (sq_nonneg _)
      _ = (2 * (((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2))) ^ 2 := by ring
  have htri : ‖WithLp.toLp 2 (a + b)‖ ≤ 2 * (1 + ((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2)) :=
    (norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)).trans (by linarith)
  have h1_nonneg : 0 ≤ 1 + ((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2) :=
    add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg hm1_nonneg (tensorFrobNorm_nonneg A)) (pow_nonneg hmu _))
  calc
    |gradPsiFB ρ ξ A q uStar i| ≤ ‖WithLp.toLp 2 (a + b)‖ * ‖WithLp.toLp 2 Φ‖ := hcs
    _ ≤ (2 * (1 + ((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2))) *
          (Real.sqrt 2 * Real.sqrt (regObj p t A q u0)) :=
      mul_le_mul htri hfb_norm (norm_nonneg _) (by positivity)
    _ = 2 * Real.sqrt 2 * (1 + ((m : ℝ) - 1) * tensorFrobNorm A * mu ^ (m - 2)) *
          Real.sqrt (regObj p t A q u0) := by ring

/-- **First-order stationarity at nonzero entries (`main.tex:495`, signed form)**: If `u*` is a
local minimizer of `regObj p t A q` for a semi-symmetric tensor `A` of order `r' + 2 ≥ 2` and
`u* i ≠ 0`, then `gradPsiFB 0 0 A q u* i + t * p * |u* i|^{p - 1} * sign(u* i) = 0`. -/
theorem gradPsiFB_add_reg_eq_zero_of_isLocalMinimizer_of_ne_zero {r' : ℕ} {p t : ℝ}
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q uStar : V → ℝ}
    (hloc : IsLocalMinimizer (regObj p t A q) uStar) {i : V} (hi_ne : uStar i ≠ 0) :
    gradPsiFB 0 0 A q uStar i +
      t * p * |uStar i| ^ (p - 1) * (if 0 < uStar i then (1 : ℝ) else -1) = 0 := by
  classical
  let e : V → ℝ := Pi.single i 1
  let g : ℝ → ℝ := fun s ↦ regObj p t A q (uStar + s • e)
  have hmin : IsLocalMin g 0 := by
    have hcont : Continuous fun s : ℝ ↦ uStar + s • e :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend :
        Tendsto (fun s : ℝ ↦ uStar + s • e) (𝓝 (0 : ℝ)) (𝓝 (uStar + (0 : ℝ) • e)) :=
      hcont.continuousAt.tendsto
    have hloc0 : IsLocalMin (regObj p t A q) (uStar + (0 : ℝ) • e) := by simpa using hloc
    exact IsMinFilter.comp_of_tendsto (g := fun s : ℝ ↦ uStar + s • e) hloc0 htend
  have hline : HasDerivAt (fun s : ℝ ↦ uStar + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add uStar
  have hpsi_deriv : HasDerivAt (fun s : ℝ ↦ psiFB A q (uStar + s • e))
      (gradPsiFB 0 0 A q uStar i) 0 := by
    have hpsi_at0 : HasFDerivAt (psiFB A q)
        (∑ j : V, gradPsiFB 0 0 A q uStar j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) (uStar + (0 : ℝ) • e) := by
      simpa using hasFDerivAt_psiFB_of_isSemiSymmetric hA 0 0 q uStar
    have heval :
        (∑ j : V, gradPsiFB 0 0 A q uStar j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) e =
        gradPsiFB 0 0 A q uStar i := by
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    exact (heval ▸ hpsi_at0.comp_hasDerivAt 0 hline :
      HasDerivAt (psiFB A q ∘ fun s : ℝ ↦ uStar + s • e) (gradPsiFB 0 0 A q uStar i) 0)
  let σ : ℝ := if 0 < uStar i then 1 else -1
  have habs_coord : HasDerivAt (fun s : ℝ ↦ |(uStar + s • e) i| ^ p)
      (p * |uStar i| ^ (p - 1) * σ) 0 := by
    rcases lt_trichotomy (uStar i) 0 with hneg | hzero | hpos
    · have hev : (fun s : ℝ ↦ |(uStar + s • e) i| ^ p) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ (-(uStar i + s)) ^ p := by
        filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds
          (by simpa using hneg)] with s hs
        simp only [Pi.add_apply, id_eq] at hs
        rw [show (uStar + s • e) i = uStar i + s by simp [e], abs_of_neg hs]
      have hcomp := (Real.hasDerivAt_rpow_const (p := p) (x := -(uStar i + 0))
        (Or.inl (by linarith))).comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_add (uStar i)).neg)
      refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
      simp [σ, not_lt.mpr hneg.le, abs_of_neg hneg]
    · exact absurd hzero hi_ne
    · have hev : (fun s : ℝ ↦ |(uStar + s • e) i| ^ p) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ ↦ (uStar i + s) ^ p := by
        filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
          (by simpa using hpos)] with s hs
        simp only [Pi.add_apply, id_eq] at hs
        rw [show (uStar + s • e) i = uStar i + s by simp [e], abs_of_pos hs]
      have hcomp := (Real.hasDerivAt_rpow_const (p := p) (x := uStar i + 0)
        (Or.inl (by linarith))).comp (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (uStar i))
      refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
      simp [σ, hpos, abs_of_pos hpos]
  have hlp_deriv : HasDerivAt (fun s : ℝ ↦ lpPowNorm p (uStar + s • e))
      (p * |uStar i| ^ (p - 1) * σ) 0 := by
    rw [show (fun s : ℝ ↦ lpPowNorm p (uStar + s • e)) =
        fun s : ℝ ↦ |(uStar + s • e) i| ^ p + ∑ j ∈ Finset.univ.erase i, |uStar j| ^ p by
      ext s
      rw [lpPowNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ by simp [e, (Finset.mem_erase.mp hj).1]]
    exact habs_coord.add_const _
  have hstat := hmin.hasDerivAt_eq_zero (hpsi_deriv.add (hlp_deriv.const_mul t))
  linarith

/-- **First-order stationarity at nonzero entries (`main.tex:495`, magnitude form)**: If `u*` is a
local minimizer of `regObj p t A q` for a semi-symmetric tensor `A` of order `r' + 2 ≥ 2` and
`u* i ≠ 0`, then `t p |u* i|^{p - 1} = |gradPsiFB 0 0 A q u* i|`. -/
theorem norm_gradPsiFB_eq_of_isLocalMinimizer_of_ne_zero {r' : ℕ} {p t : ℝ}
    (hp0 : 0 < p) (ht : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q uStar : V → ℝ}
    (hloc : IsLocalMinimizer (regObj p t A q) uStar) {i : V} (hi_ne : uStar i ≠ 0) :
    t * p * |uStar i| ^ (p - 1) = |gradPsiFB 0 0 A q uStar i| := by
  have hstat := gradPsiFB_add_reg_eq_zero_of_isLocalMinimizer_of_ne_zero hA hloc hi_ne
  let σ : ℝ := if 0 < uStar i then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hpos_factor : 0 ≤ t * p * |uStar i| ^ (p - 1) :=
    mul_nonneg (mul_nonneg ht.le hp0.le) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    t * p * |uStar i| ^ (p - 1)
      = |t * p * |uStar i| ^ (p - 1) * σ| := by
        rw [abs_mul, abs_of_nonneg hpos_factor, hσ_abs, mul_one]
    _ = |-gradPsiFB 0 0 A q uStar i| := by congr 1; linarith
    _ = |gradPsiFB 0 0 A q uStar i| := abs_neg _

/-- **Theorem 3.8 (Entry lower bound, `main.tex:465-509`)**:
For a semi-symmetric tensor `A` of order `r' + 2 ≥ 2`, `0 < p < 1`, `t > 0`, local minimizer
norm bound `mu`, and local minimizer `u*` with `f(u*) ≤ f(u₀)`, every coordinate `i` with
`|u* i| < entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0)` satisfies
`u* i = 0`. -/
theorem abs_eq_zero_of_lt_entryLowerBound {r' : ℕ} {p t mu : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0)
    {i : V}
    (hlt : |uStar i| <
      entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0)) :
    uStar i = 0 := by
  by_cases hf0 : regObj p t A q u0 ≤ 0
  · exact congrFun (eq_zero_of_regObj_nonpos hp0 ht hobj_le hf0) i
  · push Not at hf0
    by_contra hi_ne
    have hm : 2 ≤ r' + 2 := Nat.le_add_left 2 r'
    have hu_norm : ‖WithLp.toLp 2 uStar‖ ≤ mu := hmu uStar hloc
    have hmu0 : 0 ≤ mu := (norm_nonneg _).trans hu_norm
    have hpsi_le : psiFB A q uStar ≤ regObj p t A q u0 := by
      have := mul_nonneg ht.le (lpPowNorm_nonneg p uStar); rw [regObj_def] at hobj_le; linarith
    have hstat := norm_gradPsiFB_eq_of_isLocalMinimizer_of_ne_zero hp0 ht hA hloc hi_ne
    have hgrad_le := abs_gradPsiFB_coord_le (ρ := 0) (ξ := 0) hm (fun _ ↦ by norm_num)
      hmu0 hu_norm hpsi_le i
    set D : ℝ :=
      2 * Real.sqrt 2 *
        (1 + (((r' + 2 : ℕ) : ℝ) - 1) * tensorFrobNorm A * mu ^ (r' + 2 - 2)) *
        Real.sqrt (regObj p t A q u0)
    have hmul_le : t * p * |uStar i| ^ (p - 1) ≤ D := hstat ▸ hgrad_le
    have hD_pos : 0 < D := by
      have hmR : (2 : ℝ) ≤ ((r' + 2 : ℕ) : ℝ) := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ ((r' + 2 : ℕ) : ℝ) - 1 := by linarith
      have := tensorFrobNorm_nonneg A
      have h1 : 0 < 1 + (((r' + 2 : ℕ) : ℝ) - 1) * tensorFrobNorm A * mu ^ (r' + 2 - 2) := by
        positivity
      positivity
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    have hpos_pow : 0 < |uStar i| ^ (1 - p) := Real.rpow_pos_of_pos (abs_pos.mpr hi_ne) _
    have hdiv_le : t * p / D ≤ |uStar i| ^ (1 - p) := by
      rw [div_le_iff₀ hD_pos]
      rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg (abs_nonneg _)] at hmul_le
      have h1 := mul_le_mul_of_nonneg_right hmul_le hpos_pow.le
      rw [mul_assoc, inv_mul_cancel₀ hpos_pow.ne', mul_one] at h1
      linarith
    have hL_le :
        entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ≤ |uStar i| := by
      rw [entryLowerBound_def]
      calc
        (t * p / D) ^ ((1 : ℝ) / (1 - p))
          ≤ (|uStar i| ^ (1 - p)) ^ ((1 : ℝ) / (1 - p)) :=
            Real.rpow_le_rpow (div_nonneg (mul_pos ht hp0).le hD_pos.le) hdiv_le (by positivity)
        _ = |uStar i| := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel h1p_pos.ne', Real.rpow_one]
    linarith

/-- **Theorem 3.8 (Entry lower bound for symmetric tensors, `main.tex:465-509`)**:
Specialization of `abs_eq_zero_of_lt_entryLowerBound` to `A.IsSymmetric`. -/
theorem abs_eq_zero_of_lt_entryLowerBound_of_isSymmetric {r' : ℕ} {p t mu : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : A.IsSymmetric) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0)
    {i : V}
    (hlt : |uStar i| <
      entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0)) :
    uStar i = 0 :=
  abs_eq_zero_of_lt_entryLowerBound hp0 hp1 ht (isSemiSymmetric_of_isSymmetric hA)
    hmu hloc hobj_le hlt

/-- Lower bound `‖u*‖_0 L^p ≤ ‖u*‖_p^p` from Theorem 3.8 (`main.tex:513`). -/
theorem l0Norm_mul_entryLowerBound_rpow_le {r' : ℕ} {p t mu : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0) :
    (l0Norm uStar : ℝ) *
      entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p ≤
      lpPowNorm p uStar := by
  classical
  by_cases hf0 : regObj p t A q u0 ≤ 0
  · simp [eq_zero_of_regObj_nonpos hp0 ht hobj_le hf0, lpPowNorm_zero hp0]
  · push Not at hf0
    have hL_pos : 0 < entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) :=
      entryLowerBound_pos (Nat.le_add_left 2 r') hp0 ht (tensorFrobNorm_nonneg A)
        ((norm_nonneg _).trans (hmu uStar hloc)) hf0
    let I : Finset V := Finset.univ.filter fun i ↦ uStar i ≠ 0
    have hcoord_ge : ∀ i ∈ I,
        entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p ≤
          |uStar i| ^ p := by
      intro i hi
      have hL_le :
          entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ≤ |uStar i| := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_filter.mp hi).2
          (abs_eq_zero_of_lt_entryLowerBound hp0 hp1 ht hA hmu hloc hobj_le hlt)
      exact Real.rpow_le_rpow hL_pos.le hL_le hp0.le
    rw [show (l0Norm uStar : ℝ) = (I.card : ℝ) by simp [I, l0Norm], lpPowNorm_def]
    calc
      (I.card : ℝ) * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p
        = ∑ _i ∈ I, entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p := by
          simp
      _ ≤ ∑ i ∈ I, |uStar i| ^ p := Finset.sum_le_sum hcoord_ge
      _ ≤ ∑ i : V, |uStar i| ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- **Theorem 3.8 (Sparsity upper bound, `main.tex:511-518`)**:
Under the hypotheses of Theorem 3.8, `‖u*‖_0 ≤ f(u₀) / (t L^p)`. -/
theorem l0Norm_le_of_isLocalMinimizer {r' : ℕ} {p t mu : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : IsSemiSymmetric A) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0) :
    (l0Norm uStar : ℝ) ≤
      regObj p t A q u0 /
        (t * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p) := by
  by_cases hf0 : regObj p t A q u0 ≤ 0
  · have hf0_eq : regObj p t A q u0 = 0 :=
      le_antisymm hf0 ((regObj_nonneg p ht.le A q uStar).trans hobj_le)
    simp [eq_zero_of_regObj_nonpos hp0 ht hobj_le hf0, hf0_eq]
  · push Not at hf0
    have hL_pos : 0 < entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) :=
      entryLowerBound_pos (Nat.le_add_left 2 r') hp0 ht (tensorFrobNorm_nonneg A)
        ((norm_nonneg _).trans (hmu uStar hloc)) hf0
    have hlp_ge := l0Norm_mul_entryLowerBound_rpow_le hp0 hp1 ht hA hmu hloc hobj_le
    have htlp_le : t * lpPowNorm p uStar ≤ regObj p t A q u0 := by
      have := psiFB_nonneg A q uStar; rw [regObj_def] at hobj_le; linarith
    rw [le_div_iff₀ (mul_pos ht (Real.rpow_pos_of_pos hL_pos p))]
    calc
      (l0Norm uStar : ℝ) *
          (t * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p)
        = t * ((l0Norm uStar : ℝ) *
            entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p) := by ring
      _ ≤ t * lpPowNorm p uStar := mul_le_mul_of_nonneg_left hlp_ge ht.le
      _ ≤ regObj p t A q u0 := htlp_le

/-- **Theorem 3.8 (Sparsity upper bound for symmetric tensors, `main.tex:511-518`)**:
Specialization of `l0Norm_le_of_isLocalMinimizer` to `A.IsSymmetric`. -/
theorem l0Norm_le_of_isLocalMinimizer_of_isSymmetric {r' : ℕ} {p t mu : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t)
    {A : Hypermatrix (r' + 2) V ℝ} (hA : A.IsSymmetric) {q u0 uStar : V → ℝ}
    (hmu : ∀ u : V → ℝ, IsLocalMinimizer (regObj p t A q) u → ‖WithLp.toLp 2 u‖ ≤ mu)
    (hloc : IsLocalMinimizer (regObj p t A q) uStar)
    (hobj_le : regObj p t A q uStar ≤ regObj p t A q u0) :
    (l0Norm uStar : ℝ) ≤
      regObj p t A q u0 /
        (t * entryLowerBound p t (r' + 2) (tensorFrobNorm A) mu (regObj p t A q u0) ^ p) :=
  l0Norm_le_of_isLocalMinimizer hp0 hp1 ht (isSemiSymmetric_of_isSymmetric hA) hmu hloc hobj_le

end Theorem38

end

end Papers.arxiv_2304_11986
