module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.KernelBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Local Lagrangian Flow, Characteristics, and Pushforward Density for `arXiv:2311.14528`

This module constructs the local-in-time Lagrangian characteristic flow and pushforward density on
`[0, T₀]`, where `T₀` depends solely on `K_V`, `kernelBound η`, and `ε`:

* `invFun_expanding_and_lipschitz` and `invFun_joint_lipschitz`: global inverse and joint
  Lipschitz continuity for uniformly expanding continuous maps on `ℝ`.
* `picardTimeStep`, `picardVelBound`: uniform contraction time step `T₀ > 0` and velocity bound
  `M_V > 0`.
* `exists_local_lagrangian_step`: Banach fixed-point existence of `(X, w, u)` on `[0, T₀]`
  solving the characteristic ODE `X(t, y) = y + ∫_0^t V(w(τ, X(τ, y))) dτ`, satisfying the
  pushforward mass relation `∫_a^b u(t, x) dx = ∫_{X⁻¹(t,a)}^{X⁻¹(t,b)} u₀(y) dy`,
  `nonlocalConv ε η (u t) x = w t x`, joint measurability of `u`, joint Lipschitz continuity
  of `w`, and preservation of right-constant tails `u₀(z) = u₊` for a.e. `z > R`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped Topology

section ExpandingInverse

/-- A continuous `c`-expanding map (`c > 0`) on `ℝ` is bijective onto `ℝ`. -/
private lemma expanding_bijective {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hg_cont : Continuous g)
    (hg_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁) :
    Function.Bijective g := by
  have hstrict : StrictMono g := fun y₁ y₂ hlt ↦ by
    have h := hg_exp y₁ y₂ hlt.le
    have hpos : 0 < c * (y₂ - y₁) := mul_pos hc (sub_pos.mpr hlt)
    linarith
  refine ⟨hstrict.injective, fun x ↦ ?_⟩
  let R : ℝ := (|x - g 0| + 1) / c
  have hR_nn : 0 ≤ R := by positivity
  have ha : g (-R) ≤ x := by
    have h := hg_exp (-R) 0 (neg_nonpos.mpr hR_nn)
    have hcR : c * R = |x - g 0| + 1 := mul_div_cancel₀ _ hc.ne'
    have hle : g 0 - x ≤ |x - g 0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hb : x ≤ g R := by
    have h := hg_exp 0 R hR_nn
    have hcR : c * R = |x - g 0| + 1 := mul_div_cancel₀ _ hc.ne'
    have hle : x - g 0 ≤ |x - g 0| := le_abs_self _
    linarith
  exact intermediate_value_univ (-R) R hg_cont ⟨ha, hb⟩

/-- Global inverse of a continuous `c`-expanding map on `ℝ`: exact left/right inverse,
strict monotonicity, and `(1 / c)`-Lipschitz continuity. -/
theorem invFun_expanding_and_lipschitz {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg_cont : Continuous g)
    (hg_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁) :
    (∀ x : ℝ, g (Function.invFun g x) = x) ∧
    (∀ y : ℝ, Function.invFun g (g y) = y) ∧
    StrictMono (Function.invFun g) ∧
    (∀ x₁ x₂ : ℝ, |Function.invFun g x₁ - Function.invFun g x₂| ≤ (1 / c) * |x₁ - x₂|) := by
  have hbij := expanding_bijective hc hg_cont hg_exp
  have hright : ∀ x : ℝ, g (Function.invFun g x) = x :=
    fun x ↦ Function.rightInverse_invFun hbij.surjective x
  have hleft : ∀ y : ℝ, Function.invFun g (g y) = y :=
    fun y ↦ Function.leftInverse_invFun hbij.injective y
  have hstrict : StrictMono g := fun y₁ y₂ hlt ↦ by
    have h := hg_exp y₁ y₂ hlt.le
    have hpos : 0 < c * (y₂ - y₁) := mul_pos hc (sub_pos.mpr hlt)
    linarith
  have hinv_strict : StrictMono (Function.invFun g) := fun x₁ x₂ hx ↦ by
    by_contra hle
    push Not at hle
    have hmono := hstrict.monotone hle
    rw [hright x₁, hright x₂] at hmono
    linarith
  refine ⟨hright, hleft, hinv_strict, fun x₁ x₂ ↦ ?_⟩
  rcases le_total x₁ x₂ with h12 | h21
  · have hy : Function.invFun g x₁ ≤ Function.invFun g x₂ := hinv_strict.monotone h12
    have hex := hg_exp (Function.invFun g x₁) (Function.invFun g x₂) hy
    rw [hright x₁, hright x₂] at hex
    rw [abs_sub_comm (Function.invFun g x₁), abs_sub_comm x₁,
      abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr h12), one_div_mul_eq_div]
    exact (le_div_iff₀ hc).mpr (by linarith)
  · have hy : Function.invFun g x₂ ≤ Function.invFun g x₁ := hinv_strict.monotone h21
    have hex := hg_exp (Function.invFun g x₂) (Function.invFun g x₁) hy
    rw [hright x₁, hright x₂] at hex
    rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr h21), one_div_mul_eq_div]
    exact (le_div_iff₀ hc).mpr (by linarith)

/-- Joint Lipschitz bound and continuity of `(t, x) ↦ Function.invFun (G t) x` for a family
of `c`-expanding maps Lipschitz in `t`. -/
theorem invFun_joint_lipschitz {G : ℝ → ℝ → ℝ} {c M_t : ℝ} (hc : 0 < c)
    (hG_cont : ∀ t : ℝ, Continuous (G t))
    (hG_exp : ∀ t y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ G t y₂ - G t y₁)
    (hG_time : ∀ t₁ t₂ y : ℝ, |G t₁ y - G t₂ y| ≤ M_t * |t₁ - t₂|) :
    (∀ t₁ t₂ x₁ x₂ : ℝ,
      |Function.invFun (G t₁) x₁ - Function.invFun (G t₂) x₂| ≤
        (M_t / c) * |t₁ - t₂| + (1 / c) * |x₁ - x₂|) ∧
    Continuous (fun p : ℝ × ℝ ↦ Function.invFun (G p.1) p.2) := by
  have hinv_t : ∀ t : ℝ, (∀ x : ℝ, G t (Function.invFun (G t) x) = x) := fun t ↦
    (invFun_expanding_and_lipschitz hc (hG_cont t) (hG_exp t)).1
  have hjoint : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |Function.invFun (G t₁) x₁ - Function.invFun (G t₂) x₂| ≤
        (M_t / c) * |t₁ - t₂| + (1 / c) * |x₁ - x₂| := by
    intro t₁ t₂ x₁ x₂
    set y₁ := Function.invFun (G t₁) x₁
    set y₂ := Function.invFun (G t₂) x₂
    have hdiff : c * |y₁ - y₂| ≤ |G t₁ y₁ - G t₁ y₂| := by
      rcases le_total y₁ y₂ with h12 | h21
      · rw [abs_sub_comm y₁, abs_sub_comm (G t₁ y₁), abs_of_nonneg (sub_nonneg.mpr h12)]
        exact (hG_exp t₁ y₁ y₂ h12).trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
        exact (hG_exp t₁ y₂ y₁ h21).trans (le_abs_self _)
    have hrhs : |G t₁ y₁ - G t₁ y₂| ≤ M_t * |t₁ - t₂| + |x₁ - x₂| := by
      have h1 : G t₁ y₁ = x₁ := hinv_t t₁ x₁
      have h2 : G t₂ y₂ = x₂ := hinv_t t₂ x₂
      calc |G t₁ y₁ - G t₁ y₂| = |(x₁ - x₂) + (G t₂ y₂ - G t₁ y₂)| := by
            rw [h1, h2]; ring_nf
        _ ≤ |x₁ - x₂| + |G t₂ y₂ - G t₁ y₂| := abs_add_le _ _
        _ ≤ |x₁ - x₂| + M_t * |t₁ - t₂| := by
            gcongr; rw [abs_sub_comm]; exact hG_time t₁ t₂ y₂
        _ = M_t * |t₁ - t₂| + |x₁ - x₂| := add_comm _ _
    have hdiv : |y₁ - y₂| ≤ (M_t * |t₁ - t₂| + |x₁ - x₂|) / c :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hdiff.trans hrhs)
    refine hdiv.trans_eq ?_
    ring
  refine ⟨hjoint, Metric.continuous_iff.mpr fun (t₀, x₀) δ hδ ↦ ?_⟩
  have hM_nn : 0 ≤ M_t := (abs_nonneg (G 0 0 - G 1 0)).trans (by simpa using hG_time 0 1 0)
  let C : ℝ := M_t / c + 1 / c + 1
  have hC : 0 < C := by positivity
  refine ⟨δ / C, div_pos hδ hC, fun (t, x) hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  rw [Real.dist_eq]
  calc |Function.invFun (G t) x - Function.invFun (G t₀) x₀|
      ≤ (M_t / c) * |t - t₀| + (1 / c) * |x - x₀| := hjoint t t₀ x x₀
    _ ≤ (M_t / c) * (δ / C) + (1 / c) * (δ / C) := by
        gcongr
        · exact hdist.1.le
        · exact hdist.2.le
    _ = (M_t / c + 1 / c) * (δ / C) := by ring
    _ < C * (δ / C) := by gcongr; linarith
    _ = δ := mul_div_cancel₀ δ hC.ne'

end ExpandingInverse

section LocalPicard

/-- Uniform local Picard time step `T₀ > 0` depending only on `K_V`, `M_η`, and `ε`. -/
def picardTimeStep (K_V : NNReal) (M_η ε : ℝ) : ℝ :=
  1 / (8 * ((K_V : ℝ) * (8 * M_η / ε) + 1))

/-- Uniform velocity bound `|V 0| + 2 K_V + 1 > 0` on characteristics with `0 ≤ w ≤ 2`. -/
def picardVelBound (V : ℝ → ℝ) (K_V : NNReal) : ℝ :=
  |V 0| + 2 * (K_V : ℝ) + 1

/-- Definitional unfolding of `picardTimeStep`. -/
theorem picardTimeStep_def (K_V : NNReal) (M_η ε : ℝ) :
    picardTimeStep K_V M_η ε = 1 / (8 * ((K_V : ℝ) * (8 * M_η / ε) + 1)) := by rfl

/-- Definitional unfolding of `picardVelBound`. -/
theorem picardVelBound_def (V : ℝ → ℝ) (K_V : NNReal) :
    picardVelBound V K_V = |V 0| + 2 * (K_V : ℝ) + 1 := by rfl

/-- Positivity of `picardTimeStep` when `0 < ε` and `0 ≤ M_η`. -/
theorem picardTimeStep_pos (K_V : NNReal) {M_η ε : ℝ} (hM : 0 ≤ M_η) (hε : 0 < ε) :
    0 < picardTimeStep K_V M_η ε := by
  rw [picardTimeStep_def]
  have hden : 0 < 8 * ((K_V : ℝ) * (8 * M_η / ε) + 1) := by positivity
  exact one_div_pos.mpr hden

/-- Positivity of `picardVelBound`. -/
theorem picardVelBound_pos (V : ℝ → ℝ) (K_V : NNReal) : 0 < picardVelBound V K_V := by
  rw [picardVelBound_def]; positivity

private def clampIcc (T₀ : ℝ) (hT₀ : 0 ≤ T₀) (t : ℝ) : ↥(Icc 0 T₀) :=
  ⟨max 0 (min T₀ t), le_max_left _ _, max_le hT₀ (min_le_left _ _)⟩

private lemma clampIcc_of_mem {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    (clampIcc T₀ hT₀ t : ℝ) = t := by
  simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private lemma clampIcc_lipschitz {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (t₁ t₂ : ℝ) :
    |(clampIcc T₀ hT₀ t₁ : ℝ) - (clampIcc T₀ hT₀ t₂ : ℝ)| ≤ |t₁ - t₂| := by
  simp only [clampIcc, min_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]

private lemma continuous_clampIcc {T₀ : ℝ} (hT₀ : 0 ≤ T₀) : Continuous (clampIcc T₀ hT₀) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min continuous_id)

private lemma shift_expanding_of_space_lip {T₀ : ℝ}
    (Y : BoundedContinuousFunction (↥(Icc 0 T₀) × ℝ) ℝ)
    (hSpace : ∀ t : ↥(Icc 0 T₀), ∀ y₁ y₂ : ℝ, |Y (t, y₁) - Y (t, y₂)| ≤ (1 / 2 : ℝ) * |y₁ - y₂|)
    (t : ↥(Icc 0 T₀)) :
    (∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      (1 / 2 : ℝ) * (y₂ - y₁) ≤ (y₂ + Y (t, y₂)) - (y₁ + Y (t, y₁)) ∧
      (y₂ + Y (t, y₂)) - (y₁ + Y (t, y₁)) ≤ (3 / 2 : ℝ) * (y₂ - y₁)) ∧
    LipschitzWith (3 / 2 : NNReal) (fun y : ℝ ↦ y + Y (t, y)) := by
  have hexp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      (1 / 2 : ℝ) * (y₂ - y₁) ≤ (y₂ + Y (t, y₂)) - (y₁ + Y (t, y₁)) ∧
      (y₂ + Y (t, y₂)) - (y₁ + Y (t, y₁)) ≤ (3 / 2 : ℝ) * (y₂ - y₁) := by
    intro y₁ y₂ h12
    have hbd := abs_le.mp (hSpace t y₂ y₁)
    rw [abs_of_nonneg (sub_nonneg.mpr h12)] at hbd
    constructor <;> linarith
  refine ⟨hexp, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total y₁ y₂ with h12 | h21
  · have h := hexp y₁ y₂ h12
    have hnn : 0 ≤ (y₂ + Y (t, y₂)) - (y₁ + Y (t, y₁)) := by
      have : 0 ≤ (1 / 2 : ℝ) * (y₂ - y₁) := by linarith
      linarith
    rw [abs_sub_comm (y₁ + _), abs_of_nonneg hnn, abs_sub_comm y₁,
      abs_of_nonneg (sub_nonneg.mpr h12)]
    exact h.2.trans_eq (by norm_num)
  · have h := hexp y₂ y₁ h21
    have hnn : 0 ≤ (y₁ + Y (t, y₁)) - (y₂ + Y (t, y₂)) := by
      have : 0 ≤ (1 / 2 : ℝ) * (y₁ - y₂) := by linarith
      linarith
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact h.2.trans_eq (by norm_num)

/-- Local Lagrangian fixed-point existence on `[0, T₀]`
(`T₀ = picardTimeStep K_V (kernelBound η) ε`) for any measurable initial datum `u₀ : ℝ → [0, 1]`
a.e. -/
theorem exists_local_lagrangian_step {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) :
    let T₀ : ℝ := picardTimeStep K_V (kernelBound η) ε
    let M_V : ℝ := picardVelBound V K_V
    ∃ X w u : ℝ → ℝ → ℝ,
      (∀ t ∈ Icc 0 T₀, ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
        (1 / 2 : ℝ) * (y₂ - y₁) ≤ X t y₂ - X t y₁ ∧
        X t y₂ - X t y₁ ≤ (3 / 2 : ℝ) * (y₂ - y₁)) ∧
      (∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, ∀ y : ℝ,
        |X t₁ y - X t₂ y| ≤ M_V * |t₁ - t₂|) ∧
      (∀ y : ℝ, X 0 y = y) ∧
      (∀ t ∈ Icc 0 T₀, ∀ x : ℝ,
        w t x = ∫ z : ℝ, nonlocalKernel ε η (x - X t z) * u₀ z) ∧
      (∀ t ∈ Icc 0 T₀, ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 2) ∧
      (∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, ∀ x₁ x₂ : ℝ,
        |w t₁ x₁ - w t₂ x₂| ≤ (8 * kernelBound η / ε) * (|x₁ - x₂| + M_V * |t₁ - t₂|)) ∧
      (∀ y : ℝ, ∀ t ∈ Icc 0 T₀, X t y = y + ∫ τ in (0 : ℝ)..t, V (w τ (X τ y))) ∧
      AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Icc 0 T₀ ×ˢ univ)) ∧
      (∀ t ∈ Icc 0 T₀, AEStronglyMeasurable (u t) volume ∧
        (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 2) ∧
        (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
        (∀ a b : ℝ, a ≤ b →
          ∫ x in a..b, u t x = ∫ y in (Function.invFun (X t) a)..(Function.invFun (X t) b), u₀ y)) ∧
      u 0 =ᵐ[volume] u₀ ∧
      (∀ uPlus R : ℝ, (0 ≤ uPlus ∧ uPlus ≤ 1) → (∀ᵐ z ∂volume, R < z → u₀ z = uPlus) →
        (∀ t ∈ Icc 0 T₀, ∀ y : ℝ, R ≤ y → X t y = y + V uPlus * t) ∧
        (∀ t ∈ Icc 0 T₀, ∀ x : ℝ, R + V uPlus * t ≤ x → w t x = uPlus) ∧
        (∀ t ∈ Icc 0 T₀, ∀ᵐ x ∂volume, R + V uPlus * t < x → u t x = uPlus)) := by
  intro T₀ M_V
  have hM_η : 0 ≤ kernelBound η := kernelBound_nonneg η
  have hT₀ : 0 < T₀ := picardTimeStep_pos K_V hM_η hε
  have hM_V : 0 < M_V := picardVelBound_pos V K_V
  let L_w : ℝ := 8 * kernelBound η / ε
  have hLw_nn : 0 ≤ L_w := by dsimp [L_w]; positivity
  have hKL_time : (K_V : ℝ) * L_w * T₀ ≤ 1 / 8 := by
    have hden : 0 < 8 * ((K_V : ℝ) * L_w + 1) := by positivity
    change (K_V : ℝ) * L_w * (1 / (8 * ((K_V : ℝ) * L_w + 1))) ≤ 1 / 8
    calc (K_V : ℝ) * L_w * (1 / (8 * ((K_V : ℝ) * L_w + 1)))
        ≤ ((K_V : ℝ) * L_w + 1) * (1 / (8 * ((K_V : ℝ) * L_w + 1))) := by gcongr; linarith
      _ = 1 / 8 := by field_simp
  let Dom : Type := BoundedContinuousFunction (↥(Icc 0 T₀) × ℝ) ℝ
  let ShiftDom : Set Dom := { Y : Dom |
    (∀ y : ℝ, Y (⟨0, left_mem_Icc.mpr hT₀.le⟩, y) = 0) ∧
    (∀ t₁ t₂ : ↥(Icc 0 T₀), ∀ y : ℝ, |Y (t₁, y) - Y (t₂, y)| ≤ M_V * |(t₁ : ℝ) - t₂|) ∧
    (∀ t : ↥(Icc 0 T₀), ∀ y₁ y₂ : ℝ, |Y (t, y₁) - Y (t, y₂)| ≤ (1 / 2 : ℝ) * |y₁ - y₂|) }
  have hShift_closed : IsClosed ShiftDom := by
    let tZero : ↥(Icc 0 T₀) := ⟨0, left_mem_Icc.mpr hT₀.le⟩
    have h1 : IsClosed {Y : Dom | ∀ y : ℝ, Y (tZero, y) = 0} := by
      rw [show {Y : Dom | ∀ y : ℝ, Y (tZero, y) = 0} =
          ⋂ y : ℝ, {Y : Dom | Y (tZero, y) = 0} by
            ext Y; simp only [mem_iInter, mem_ofPred_eq]]
      exact isClosed_iInter fun y ↦ isClosed_eq
        (BoundedContinuousFunction.evalCLM ℝ (tZero, y)).continuous continuous_const
    have h2 : IsClosed {Y : Dom | ∀ t₁ t₂ : ↥(Icc 0 T₀), ∀ y : ℝ,
        |Y (t₁, y) - Y (t₂, y)| ≤ M_V * |(t₁ : ℝ) - t₂|} := by
      rw [show {Y : Dom | ∀ t₁ t₂ : ↥(Icc 0 T₀), ∀ y : ℝ,
            |Y (t₁, y) - Y (t₂, y)| ≤ M_V * |(t₁ : ℝ) - t₂|} =
          ⋂ (t₁ : ↥(Icc 0 T₀)) (t₂ : ↥(Icc 0 T₀)) (y : ℝ),
            {Y : Dom | |Y (t₁, y) - Y (t₂, y)| ≤ M_V * |(t₁ : ℝ) - t₂|} by
              ext Y; simp only [mem_iInter, mem_ofPred_eq]]
      refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ isClosed_iInter fun y ↦ ?_
      exact isClosed_le
        (((BoundedContinuousFunction.evalCLM ℝ (t₁, y)).continuous.sub
          (BoundedContinuousFunction.evalCLM ℝ (t₂, y)).continuous).abs)
        continuous_const
    have h3 : IsClosed {Y : Dom | ∀ t : ↥(Icc 0 T₀), ∀ y₁ y₂ : ℝ,
        |Y (t, y₁) - Y (t, y₂)| ≤ (1 / 2 : ℝ) * |y₁ - y₂|} := by
      rw [show {Y : Dom | ∀ t : ↥(Icc 0 T₀), ∀ y₁ y₂ : ℝ,
            |Y (t, y₁) - Y (t, y₂)| ≤ (1 / 2 : ℝ) * |y₁ - y₂|} =
          ⋂ (t : ↥(Icc 0 T₀)) (y₁ : ℝ) (y₂ : ℝ),
            {Y : Dom | |Y (t, y₁) - Y (t, y₂)| ≤ (1 / 2 : ℝ) * |y₁ - y₂|} by
              ext Y; simp only [mem_iInter, mem_ofPred_eq]]
      refine isClosed_iInter fun t ↦ isClosed_iInter fun y₁ ↦ isClosed_iInter fun y₂ ↦ ?_
      exact isClosed_le
        (((BoundedContinuousFunction.evalCLM ℝ (t, y₁)).continuous.sub
          (BoundedContinuousFunction.evalCLM ℝ (t, y₂)).continuous).abs)
        continuous_const
    exact h1.inter (h2.inter h3)
  have hShift_nonempty : ShiftDom.Nonempty := by
    refine ⟨0, fun _ ↦ rfl, fun t₁ t₂ y ↦ ?_, fun t y₁ y₂ ↦ ?_⟩
    · change |(0 : ℝ) - 0| ≤ M_V * |(t₁ : ℝ) - t₂|
      rw [sub_self, abs_zero]; positivity
    · change |(0 : ℝ) - 0| ≤ (1 / 2 : ℝ) * |y₁ - y₂|
      rw [sub_self, abs_zero]; positivity
  have : CompleteSpace ↥ShiftDom := hShift_closed.isComplete.completeSpace_coe
  let wOf (Y : Dom) (t : ↥(Icc 0 T₀)) (x : ℝ) : ℝ :=
    ∫ z : ℝ, nonlocalKernel ε η (x - (z + Y (t, z))) * u₀ z
  have hwOf_props : ∀ Y ∈ ShiftDom,
      (∀ t : ↥(Icc 0 T₀), ∀ x : ℝ, 0 ≤ wOf Y t x ∧ wOf Y t x ≤ 2) ∧
      (∀ t : ↥(Icc 0 T₀), ∀ x₁ x₂ : ℝ, |wOf Y t x₁ - wOf Y t x₂| ≤ L_w * |x₁ - x₂|) ∧
      (∀ t₁ t₂ : ↥(Icc 0 T₀), ∀ x : ℝ,
        |wOf Y t₁ x - wOf Y t₂ x| ≤ L_w * M_V * |(t₁ : ℝ) - t₂|) := by
    intro Y hY
    have hexp_lip := fun t ↦ shift_expanding_of_space_lip Y hY.2.2 t
    refine ⟨fun t x ↦ ?_, fun t x₁ x₂ ↦ ?_, fun t₁ t₂ x ↦ ?_⟩
    · have hb := hη.integral_nonlocalKernel_comp_bounds_of_expanding hε (c := 1 / 2)
        (by norm_num) (hexp_lip t).2 (fun y₁ y₂ h12 ↦ ((hexp_lip t).1 y₁ y₂ h12).1)
        hu₀_meas hu₀_bd x
      refine ⟨hb.2.1, hb.2.2.trans_eq (by norm_num)⟩
    · have hl := (hη.nonlocalConv_comp_lipschitz_and_diff_le hε hu₀_meas hu₀_bd).1
        (c := 1 / 2) (by norm_num) (hexp_lip t).2
        (fun y₁ y₂ h12 ↦ ((hexp_lip t).1 y₁ y₂ h12).1) x₁ x₂
      refine hl.trans_eq ?_
      dsimp [L_w]; ring
    · have hg₁_exp := fun y₁ y₂ h12 ↦ ((hexp_lip t₁).1 y₁ y₂ h12).1
      have hg₂_strict : StrictMono (fun z : ℝ ↦ z + Y (t₂, z)) := fun z₁ z₂ hlt ↦ by
        have h := ((hexp_lip t₂).1 z₁ z₂ hlt.le).1
        linarith
      have hg₂_cont : Continuous (fun z : ℝ ↦ z + Y (t₂, z)) := (hexp_lip t₂).2.continuous
      have hdist : ∀ z : ℝ, |(z + Y (t₂, z)) - (z + Y (t₁, z))| ≤ M_V * |(t₁ : ℝ) - t₂| := by
        intro z
        simpa [add_sub_add_left_eq_sub, abs_sub_comm] using hY.2.1 t₁ t₂ z
      have hd := (hη.nonlocalConv_comp_lipschitz_and_diff_le hε hu₀_meas hu₀_bd).2
        (c := 1 / 2) (by norm_num) (hexp_lip t₁).2 hg₁_exp hg₂_strict hg₂_cont
        (mul_nonneg hM_V.le (abs_nonneg _)) hdist x
      refine hd.trans_eq ?_
      dsimp [L_w]; ring
  have hwOf_diff : ∀ Y₁ ∈ ShiftDom, ∀ Y₂ ∈ ShiftDom, ∀ t : ↥(Icc 0 T₀), ∀ x : ℝ,
      |wOf Y₁ t x - wOf Y₂ t x| ≤ L_w * dist Y₁ Y₂ := by
    intro Y₁ hY₁ Y₂ hY₂ t x
    have hexp₁ := shift_expanding_of_space_lip Y₁ hY₁.2.2 t
    have hexp₂ := shift_expanding_of_space_lip Y₂ hY₂.2.2 t
    have hg₂_strict : StrictMono (fun z : ℝ ↦ z + Y₂ (t, z)) := fun z₁ z₂ hlt ↦ by
      have h := (hexp₂.1 z₁ z₂ hlt.le).1; linarith
    have hdist : ∀ z : ℝ, |(z + Y₂ (t, z)) - (z + Y₁ (t, z))| ≤ dist Y₁ Y₂ := fun z ↦ by
      rw [add_sub_add_left_eq_sub, abs_sub_comm, ← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (t, z)
    have hd := (hη.nonlocalConv_comp_lipschitz_and_diff_le hε hu₀_meas hu₀_bd).2
      (c := 1 / 2) (by norm_num) hexp₁.2 (fun y₁ y₂ h12 ↦ (hexp₁.1 y₁ y₂ h12).1)
      hg₂_strict hexp₂.2.continuous dist_nonneg hdist x
    refine hd.trans_eq ?_
    dsimp [L_w]; ring
  let integrand (Y : Dom) (y : ℝ) (τ : ℝ) : ℝ :=
    V (wOf Y (clampIcc T₀ hT₀.le τ) (y + Y (clampIcc T₀ hT₀.le τ, y)))
  have hintegrand_props : ∀ Y ∈ ShiftDom, ∀ y : ℝ,
      Continuous (integrand Y y) ∧
      (∀ τ : ℝ, |integrand Y y τ| ≤ |V 0| + 2 * (K_V : ℝ)) ∧
      (∀ y₁ y₂ τ : ℝ,
        |integrand Y y₁ τ - integrand Y y₂ τ| ≤ (3 / 2 : ℝ) * (K_V : ℝ) * L_w * |y₁ - y₂|) := by
    intro Y hY
    obtain ⟨hw_bd, hw_space, hw_time⟩ := hwOf_props Y hY
    have hlip_all : ∀ y₁ y₂ τ₁ τ₂ : ℝ,
        |integrand Y y₁ τ₁ - integrand Y y₂ τ₂| ≤
          (K_V : ℝ) * (L_w * ((3 / 2 : ℝ) * |y₁ - y₂| + M_V * |τ₁ - τ₂|) +
            L_w * M_V * |τ₁ - τ₂|) := by
      intro y₁ y₂ τ₁ τ₂
      set t₁ := clampIcc T₀ hT₀.le τ₁
      set t₂ := clampIcc T₀ hT₀.le τ₂
      set x₁ := y₁ + Y (t₁, y₁)
      set x₂ := y₂ + Y (t₂, y₂)
      have ht_cl : |(t₁ : ℝ) - t₂| ≤ |τ₁ - τ₂| := clampIcc_lipschitz hT₀.le τ₁ τ₂
      have hx_diff : |x₁ - x₂| ≤ (3 / 2 : ℝ) * |y₁ - y₂| + M_V * |τ₁ - τ₂| := by
        have hs := hY.2.2 t₁ y₁ y₂
        have ht := hY.2.1 t₁ t₂ y₂
        calc |x₁ - x₂| = |(y₁ - y₂) + (Y (t₁, y₁) - Y (t₁, y₂)) + (Y (t₁, y₂) - Y (t₂, y₂))| := by
              dsimp [x₁, x₂]; ring_nf
          _ ≤ |y₁ - y₂ + (Y (t₁, y₁) - Y (t₁, y₂))| + |Y (t₁, y₂) - Y (t₂, y₂)| :=
              abs_add_le _ _
          _ ≤ |y₁ - y₂| + |Y (t₁, y₁) - Y (t₁, y₂)| + |Y (t₁, y₂) - Y (t₂, y₂)| := by
              linarith [abs_add_le (y₁ - y₂) (Y (t₁, y₁) - Y (t₁, y₂))]
          _ ≤ |y₁ - y₂| + (1 / 2 : ℝ) * |y₁ - y₂| + M_V * |(t₁ : ℝ) - t₂| := by gcongr
          _ ≤ (3 / 2 : ℝ) * |y₁ - y₂| + M_V * |τ₁ - τ₂| := by
              nlinarith [ht_cl]
      have hw_diff : |wOf Y t₁ x₁ - wOf Y t₂ x₂| ≤
          L_w * ((3 / 2 : ℝ) * |y₁ - y₂| + M_V * |τ₁ - τ₂|) + L_w * M_V * |τ₁ - τ₂| := by
        calc |wOf Y t₁ x₁ - wOf Y t₂ x₂|
            ≤ |wOf Y t₁ x₁ - wOf Y t₁ x₂| + |wOf Y t₁ x₂ - wOf Y t₂ x₂| := abs_sub_le _ _ _
          _ ≤ L_w * |x₁ - x₂| + L_w * M_V * |(t₁ : ℝ) - t₂| :=
              add_le_add (hw_space t₁ x₁ x₂) (hw_time t₁ t₂ x₂)
          _ ≤ L_w * ((3 / 2 : ℝ) * |y₁ - y₂| + M_V * |τ₁ - τ₂|) + L_w * M_V * |τ₁ - τ₂| := by
              gcongr
      have hV_d := hV_lip.dist_le_mul (wOf Y t₁ x₁) (wOf Y t₂ x₂)
      rw [Real.dist_eq, Real.dist_eq] at hV_d
      exact hV_d.trans (mul_le_mul_of_nonneg_left hw_diff K_V.coe_nonneg)
    refine fun y ↦ ⟨Metric.continuous_iff.mpr fun τ₀ δ hδ ↦ ?_, fun τ ↦ ?_, fun y₁ y₂ τ ↦ ?_⟩
    · set C : ℝ := (K_V : ℝ) * (2 * L_w * M_V) + 1
      have hC : 0 < C := by positivity
      refine ⟨δ / C, div_pos hδ hC, fun τ hτ ↦ ?_⟩
      rw [Real.dist_eq] at hτ ⊢
      have h := hlip_all y y τ τ₀
      simp only [sub_self, abs_zero, mul_zero, zero_add] at h
      have hle_c : (K_V : ℝ) * (2 * L_w * M_V) * |τ - τ₀| ≤ C * |τ - τ₀| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      exact lt_of_le_of_lt (by linarith [h])
        (hle_c.trans_lt ((mul_lt_mul_of_pos_left hτ hC).trans_eq (mul_div_cancel₀ δ hC.ne')))
    · have hbd := hw_bd (clampIcc T₀ hT₀.le τ) (y + Y (clampIcc T₀ hT₀.le τ, y))
      have hV_d := hV_lip.dist_le_mul (wOf Y (clampIcc T₀ hT₀.le τ)
        (y + Y (clampIcc T₀ hT₀.le τ, y))) 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero] at hV_d
      have habs : |wOf Y (clampIcc T₀ hT₀.le τ) (y + Y (clampIcc T₀ hT₀.le τ, y))| ≤ 2 := by
        rw [abs_of_nonneg hbd.1]; exact hbd.2
      calc |integrand Y y τ|
          = |(integrand Y y τ - V 0) + V 0| := by ring_nf
        _ ≤ |integrand Y y τ - V 0| + |V 0| := abs_add_le _ _
        _ ≤ (K_V : ℝ) * 2 + |V 0| := by
            gcongr; exact hV_d.trans (mul_le_mul_of_nonneg_left habs K_V.coe_nonneg)
        _ = |V 0| + 2 * (K_V : ℝ) := by ring
    · have h := hlip_all y₁ y₂ τ τ
      simp only [sub_self, abs_zero, mul_zero, add_zero] at h
      exact h.trans_eq (by ring)
  let phiRaw (Y : Dom) (p : ↥(Icc 0 T₀) × ℝ) : ℝ :=
    ∫ τ in (0 : ℝ)..(p.1 : ℝ), integrand Y p.2 τ
  have hphi_lip : ∀ Y ∈ ShiftDom, ∀ p₁ p₂ : ↥(Icc 0 T₀) × ℝ,
      |phiRaw Y p₁ - phiRaw Y p₂| ≤ M_V * |(p₁.1 : ℝ) - p₂.1| + (1 / 2 : ℝ) * |p₁.2 - p₂.2| := by
    intro Y hY ⟨t₁, y₁⟩ ⟨t₂, y₂⟩
    obtain ⟨hc1, hbd1, hsp1⟩ := hintegrand_props Y hY y₁
    obtain ⟨hc2, _, _⟩ := hintegrand_props Y hY y₂
    have htime : |phiRaw Y (t₁, y₁) - phiRaw Y (t₂, y₁)| ≤ M_V * |(t₁ : ℝ) - t₂| := by
      dsimp [phiRaw]
      rw [intervalIntegral.integral_interval_sub_left
        (hc1.intervalIntegrable 0 t₁) (hc1.intervalIntegrable 0 t₂)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t₂ : ℝ)) (b := t₁)
        (C := |V 0| + 2 * (K_V : ℝ)) fun τ _ ↦ by rw [Real.norm_eq_abs]; exact hbd1 τ
      rw [Real.norm_eq_abs] at hnorm
      have hMV : |V 0| + 2 * (K_V : ℝ) ≤ M_V := by dsimp [M_V]; rw [picardVelBound_def]; linarith
      exact hnorm.trans (mul_le_mul_of_nonneg_right hMV (abs_nonneg _))
    have hspace : |phiRaw Y (t₂, y₁) - phiRaw Y (t₂, y₂)| ≤ (1 / 2 : ℝ) * |y₁ - y₂| := by
      dsimp [phiRaw]
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t₂)
        (hc2.intervalIntegrable 0 t₂)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t₂)
        (C := (3 / 2 : ℝ) * (K_V : ℝ) * L_w * |y₁ - y₂|)
        fun τ _ ↦ by rw [Real.norm_eq_abs]; exact hsp1 y₁ y₂ τ
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t₂.2.1] at hnorm
      refine hnorm.trans ?_
      calc (3 / 2 : ℝ) * (K_V : ℝ) * L_w * |y₁ - y₂| * (t₂ : ℝ)
          ≤ (3 / 2 : ℝ) * (K_V : ℝ) * L_w * |y₁ - y₂| * T₀ := by
            gcongr; exact t₂.2.2
        _ = (3 / 2 : ℝ) * ((K_V : ℝ) * L_w * T₀) * |y₁ - y₂| := by ring
        _ ≤ (3 / 2 : ℝ) * (1 / 8 : ℝ) * |y₁ - y₂| := by gcongr
        _ ≤ (1 / 2 : ℝ) * |y₁ - y₂| := by gcongr; norm_num
    exact (abs_sub_le _ _ _).trans (add_le_add htime hspace)
  have hphi_cont : ∀ Y ∈ ShiftDom, Continuous (phiRaw Y) := fun Y hY ↦ by
    refine Metric.continuous_iff.mpr fun (t₀, y₀) δ hδ ↦ ?_
    let C : ℝ := M_V + 1 / 2 + 1
    have hC : 0 < C := by positivity
    refine ⟨δ / C, div_pos hδ hC, fun (t, y) hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    rw [Real.dist_eq]
    have h1 : M_V * |(t : ℝ) - t₀| + (1 / 2 : ℝ) * |y - y₀| ≤
        (M_V + 1 / 2) * max |(t : ℝ) - t₀| |y - y₀| := by
      have hm1 := le_max_left |(t : ℝ) - t₀| |y - y₀|
      have hm2 := le_max_right |(t : ℝ) - t₀| |y - y₀|
      nlinarith [hM_V]
    have hmax : max |(t : ℝ) - t₀| |y - y₀| < δ / C := max_lt hdist.1 hdist.2
    have h2 : (M_V + 1 / 2) * max |(t : ℝ) - t₀| |y - y₀| ≤ C * max |(t : ℝ) - t₀| |y - y₀| := by
      gcongr; dsimp [C]; linarith
    exact lt_of_le_of_lt ((hphi_lip Y hY (t, y) (t₀, y₀)).trans (h1.trans h2))
      ((mul_lt_mul_of_pos_left hmax hC).trans_eq (mul_div_cancel₀ δ hC.ne'))
  have hphi_bd : ∀ Y ∈ ShiftDom, ∀ p₁ p₂ : ↥(Icc 0 T₀) × ℝ,
      dist (phiRaw Y p₁) (phiRaw Y p₂) ≤ 2 * M_V * T₀ := fun Y hY (t₁, y₁) (t₂, y₂) ↦ by
    have hbnd : ∀ p : ↥(Icc 0 T₀) × ℝ, |phiRaw Y p| ≤ M_V * T₀ := fun (t, y) ↦ by
      have h0 : phiRaw Y (⟨0, left_mem_Icc.mpr hT₀.le⟩, y) = 0 := by
        dsimp [phiRaw]; exact intervalIntegral.integral_same
      have h := hphi_lip Y hY (t, y) (⟨0, left_mem_Icc.mpr hT₀.le⟩, y)
      rw [h0, sub_zero, sub_self, abs_zero, mul_zero, add_zero] at h
      have hts : |(t : ℝ) - 0| ≤ T₀ := by
        rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
      exact h.trans (mul_le_mul_of_nonneg_left hts hM_V.le)
    rw [Real.dist_eq]
    calc |phiRaw Y (t₁, y₁) - phiRaw Y (t₂, y₂)|
        ≤ |phiRaw Y (t₁, y₁)| + |phiRaw Y (t₂, y₂)| := abs_sub _ _
      _ ≤ M_V * T₀ + M_V * T₀ := add_le_add (hbnd _) (hbnd _)
      _ = 2 * M_V * T₀ := by ring
  let phiFun (Y : ↥ShiftDom) : Dom :=
    BoundedContinuousFunction.mkOfBound ⟨phiRaw Y.1, hphi_cont Y.1 Y.2⟩ (2 * M_V * T₀)
      (hphi_bd Y.1 Y.2)
  have hphi_mem : ∀ Y : ↥ShiftDom, phiFun Y ∈ ShiftDom := fun Y ↦ by
    refine ⟨fun y ↦ ?_, fun t₁ t₂ y ↦ ?_, fun t y₁ y₂ ↦ ?_⟩
    · change phiRaw Y.1 (⟨0, left_mem_Icc.mpr hT₀.le⟩, y) = 0
      exact intervalIntegral.integral_same
    · change |phiRaw Y.1 (t₁, y) - phiRaw Y.1 (t₂, y)| ≤ M_V * |(t₁ : ℝ) - t₂|
      have h := hphi_lip Y.1 Y.2 (t₁, y) (t₂, y)
      simpa only [sub_self, abs_zero, mul_zero, add_zero] using h
    · change |phiRaw Y.1 (t, y₁) - phiRaw Y.1 (t, y₂)| ≤ (1 / 2 : ℝ) * |y₁ - y₂|
      have h := hphi_lip Y.1 Y.2 (t, y₁) (t, y₂)
      simpa only [sub_self, abs_zero, mul_zero, zero_add] using h
  let phiMap : ↥ShiftDom → ↥ShiftDom := fun Y ↦ ⟨phiFun Y, hphi_mem Y⟩
  have hContr : ContractingWith (1 / 2 : NNReal) phiMap := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro (t, y)
    rw [Real.dist_eq]
    change |phiRaw Y₁.1 (t, y) - phiRaw Y₂.1 (t, y)| ≤ (1 / 2 : ℝ) * dist Y₁.1 Y₂.1
    obtain ⟨hc1, _, _⟩ := hintegrand_props Y₁.1 Y₁.2 y
    obtain ⟨hc2, _, _⟩ := hintegrand_props Y₂.1 Y₂.2 y
    dsimp [phiRaw]
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := (K_V : ℝ) * (2 * L_w * dist Y₁.1 Y₂.1)) fun τ _ ↦ by
        rw [Real.norm_eq_abs]
        set tτ := clampIcc T₀ hT₀.le τ
        have hV := hV_lip.dist_le_mul
          (wOf Y₁.1 tτ (y + Y₁.1 (tτ, y))) (wOf Y₂.1 tτ (y + Y₂.1 (tτ, y)))
        rw [Real.dist_eq, Real.dist_eq] at hV
        refine hV.trans (mul_le_mul_of_nonneg_left ?_ K_V.coe_nonneg)
        have h1 : |wOf Y₁.1 tτ (y + Y₁.1 (tτ, y)) - wOf Y₁.1 tτ (y + Y₂.1 (tτ, y))| ≤
            L_w * dist Y₁.1 Y₂.1 := by
          refine ((hwOf_props Y₁.1 Y₁.2).2.1 tτ _ _).trans (mul_le_mul_of_nonneg_left ?_ hLw_nn)
          rw [add_sub_add_left_eq_sub, ← Real.dist_eq]
          exact BoundedContinuousFunction.dist_coe_le_dist (tτ, y)
        have h2 : |wOf Y₁.1 tτ (y + Y₂.1 (tτ, y)) - wOf Y₂.1 tτ (y + Y₂.1 (tτ, y))| ≤
            L_w * dist Y₁.1 Y₂.1 := hwOf_diff Y₁.1 Y₁.2 Y₂.1 Y₂.2 tτ _
        calc |wOf Y₁.1 tτ (y + Y₁.1 (tτ, y)) - wOf Y₂.1 tτ (y + Y₂.1 (tτ, y))|
            ≤ |wOf Y₁.1 tτ (y + Y₁.1 (tτ, y)) - wOf Y₁.1 tτ (y + Y₂.1 (tτ, y))| +
                |wOf Y₁.1 tτ (y + Y₂.1 (tτ, y)) - wOf Y₂.1 tτ (y + Y₂.1 (tτ, y))| :=
              abs_sub_le _ _ _
          _ ≤ L_w * dist Y₁.1 Y₂.1 + L_w * dist Y₁.1 Y₂.1 := add_le_add h1 h2
          _ = 2 * L_w * dist Y₁.1 Y₂.1 := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.2.1] at hnorm
    refine hnorm.trans ?_
    calc (K_V : ℝ) * (2 * L_w * dist Y₁.1 Y₂.1) * (t : ℝ)
        ≤ (K_V : ℝ) * (2 * L_w * dist Y₁.1 Y₂.1) * T₀ := by gcongr; exact t.2.2
      _ = 2 * ((K_V : ℝ) * L_w * T₀) * dist Y₁.1 Y₂.1 := by ring
      _ ≤ 2 * (1 / 8 : ℝ) * dist Y₁.1 Y₂.1 := by gcongr
      _ ≤ (1 / 2 : ℝ) * dist Y₁.1 Y₂.1 := by gcongr; norm_num
  obtain ⟨Y₀_elem, hY₀_elem⟩ := hShift_nonempty
  have : Nonempty ↥ShiftDom := ⟨⟨Y₀_elem, hY₀_elem⟩⟩
  let Y_fix : ↥ShiftDom := hContr.fixedPoint phiMap
  have hY_fix_eq : phiMap Y_fix = Y_fix := hContr.fixedPoint_isFixedPt
  let Ys : Dom := Y_fix.1
  have hYs_mem : Ys ∈ ShiftDom := Y_fix.2
  let X : ℝ → ℝ → ℝ := fun t y ↦ y + Ys (clampIcc T₀ hT₀.le t, y)
  let w : ℝ → ℝ → ℝ := fun t x ↦ ∫ z : ℝ, nonlocalKernel ε η (x - X t z) * u₀ z
  let uInitClamped : ℝ → ℝ := fun z ↦ max 0 (min 1 (hu₀_meas.mk u₀ z))
  have hu₀_cl_ae : u₀ =ᵐ[volume] uInitClamped := by
    filter_upwards [hu₀_meas.ae_eq_mk, hu₀_bd] with z hz hbd
    dsimp [uInitClamped]
    rw [← hz, min_eq_right hbd.2, max_eq_right hbd.1]
  have hu₀_cl_meas : Measurable uInitClamped :=
    measurable_const.max (measurable_const.min hu₀_meas.stronglyMeasurable_mk.measurable)
  have hu₀_cl_bd : ∀ z : ℝ, 0 ≤ uInitClamped z ∧ uInitClamped z ≤ 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let gInv : ℝ → ℝ → ℝ := fun t x ↦ Function.invFun (X t) x
  let u : ℝ → ℝ → ℝ := fun t x ↦ uInitClamped (gInv t x) * deriv (gInv t) x
  have hX_exp : ∀ t : ℝ, ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      (1 / 2 : ℝ) * (y₂ - y₁) ≤ X t y₂ - X t y₁ ∧ X t y₂ - X t y₁ ≤ (3 / 2 : ℝ) * (y₂ - y₁) :=
    fun t ↦ (shift_expanding_of_space_lip Ys hYs_mem.2.2 (clampIcc T₀ hT₀.le t)).1
  have hX_lip : ∀ t : ℝ, LipschitzWith (3 / 2 : NNReal) (X t) :=
    fun t ↦ (shift_expanding_of_space_lip Ys hYs_mem.2.2 (clampIcc T₀ hT₀.le t)).2
  have hX_time : ∀ t₁ t₂ y : ℝ, |X t₁ y - X t₂ y| ≤ M_V * |t₁ - t₂| := fun t₁ t₂ y ↦ by
    dsimp [X]
    rw [add_sub_add_left_eq_sub]
    exact (hYs_mem.2.1 _ _ y).trans
      (mul_le_mul_of_nonneg_left (clampIcc_lipschitz hT₀.le t₁ t₂) hM_V.le)
  obtain ⟨hgInv_lip, hgInv_cont⟩ :=
    invFun_joint_lipschitz (G := X) (c := 1 / 2) (M_t := M_V) (by norm_num)
      (fun t ↦ (hX_lip t).continuous) (fun t y₁ y₂ h12 ↦ (hX_exp t y₁ y₂ h12).1) hX_time
  have hgInv_props : ∀ t : ℝ,
      (∀ x : ℝ, X t (gInv t x) = x) ∧ (∀ y : ℝ, gInv t (X t y) = y) ∧
      StrictMono (gInv t) ∧ LipschitzWith 2 (gInv t) := fun t ↦ by
    have hp := invFun_expanding_and_lipschitz (g := X t) (c := 1 / 2) (by norm_num)
      (hX_lip t).continuous (fun y₁ y₂ h12 ↦ (hX_exp t y₁ y₂ h12).1)
    refine ⟨hp.1, hp.2.1, hp.2.2.1, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact (hp.2.2.2 x₁ x₂).trans_eq (by norm_num)
  have hu_pt_bd : ∀ t x : ℝ, 0 ≤ u t x ∧ u t x ≤ 2 := fun t x ↦ by
    have hd_nn : 0 ≤ deriv (gInv t) x := (hgInv_props t).2.2.1.monotone.deriv_nonneg
    have hd_le : deriv (gInv t) x ≤ 2 := by
      have hn := norm_deriv_le_of_lipschitz (hgInv_props t).2.2.2 (x₀ := x)
      rw [Real.norm_eq_abs, abs_of_nonneg hd_nn] at hn
      simpa using hn
    have hcl := hu₀_cl_bd (gInv t x)
    exact ⟨mul_nonneg hcl.1 hd_nn, (mul_le_mul hcl.2 hd_le hd_nn zero_le_one).trans_eq (one_mul _)⟩
  have hu_joint_meas : AEStronglyMeasurable (Function.uncurry u)
      (volume.restrict (Icc 0 T₀ ×ˢ univ)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ uInitClamped (gInv p.1 p.2)) :=
      hu₀_cl_meas.comp hgInv_cont.measurable
    have hm2 : StronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (gInv p.1) p.2) :=
      stronglyMeasurable_deriv_with_param hgInv_cont
    exact (hm1.stronglyMeasurable.mul hm2).aestronglyMeasurable.restrict
  have hu_slice_meas : ∀ t : ℝ, AEStronglyMeasurable (u t) volume := fun t ↦
    ((hu₀_cl_meas.comp ((hgInv_props t).2.2.2.continuous.measurable)).mul
      (measurable_deriv (gInv t))).aestronglyMeasurable
  have hu_int_id : ∀ t : ℝ, ∀ a b : ℝ, a ≤ b →
      ∫ x in a..b, u t x = ∫ y in (gInv t a)..(gInv t b), u₀ y := by
    intro t a b hab
    have hAC : AbsolutelyContinuousOnInterval (gInv t) a b :=
      ((hgInv_props t).2.2.2.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    have hu_on : IntegrableOn uInitClamped (uIcc (gInv t a) (gInv t b)) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) isCompact_uIcc.measure_lt_top.ne).mono'
        hu₀_cl_meas.aestronglyMeasurable.restrict (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_cl_bd y).1]
      exact (hu₀_cl_bd y).2
    have hu_ii : IntervalIntegrable uInitClamped volume (gInv t a) (gInv t b) :=
      hu_on.intervalIntegrable
    have hsub := hAC.integral_deriv_smul_comp_of_monotoneOn hab
      ((hgInv_props t).2.2.1.monotone.monotoneOn _) hu_ii
    simp only [smul_eq_mul] at hsub
    have hcomm : ∫ x in a..b, u t x = ∫ x in a..b, deriv (gInv t) x * uInitClamped (gInv t x) :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcomm, hsub]
    exact intervalIntegral.integral_congr_ae (hu₀_cl_ae.symm.mono fun _ h _ ↦ h)
  have hu_conv : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, nonlocalConv ε η (u t) x = w t x := by
    intro t _ x
    obtain ⟨hkm_int, _, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
    have hk_int : Integrable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ)) volume := by
      simpa [sub_eq_add_neg] using Integrable.comp_sub_left hkm_int x
    have hne_x : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ x := ae_iff.mpr (by simp)
    have hae_lhs : (fun ξ : ℝ ↦ nonlocalKernel ε η (x - ξ) * u t ξ) =ᵐ[volume]
        (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ) * u t ξ) := by
      filter_upwards [hne_x] with ξ hξ
      rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hξ))]
    have hsub_ae : (fun z : ℝ ↦ kernelMeasRep ε η (x - X t z) * uInitClamped z) =ᵐ[volume]
        (fun z : ℝ ↦ nonlocalKernel ε η (x - X t z) * u₀ z) := by
      have hne_X : ∀ᵐ z : ℝ ∂volume, X t z ≠ x := by
        have hsub : ({z : ℝ | X t z = x} : Set ℝ).Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦ by
          have hs : StrictMono (X t) := fun a b hab ↦ by
            have h := (hX_exp t a b hab.le).1; linarith
          exact hs.injective (hz₁.trans hz₂.symm)
        simp only [ae_iff, not_not]; exact hsub.measure_zero volume
      filter_upwards [hne_X, hu₀_cl_ae] with z hz hzu
      rw [← hzu, hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hz))]
    have hint_rhs : Integrable (fun z : ℝ ↦ nonlocalKernel ε η (x - X t z) * u₀ z) volume :=
      (hη.integral_nonlocalKernel_comp_bounds_of_expanding hε (c := 1 / 2) (by norm_num)
        (hX_lip t) (fun y₁ y₂ h12 ↦ (hX_exp t y₁ y₂ h12).1) hu₀_meas hu₀_bd x).1
    have hint_rhs_cl : Integrable (fun z : ℝ ↦ kernelMeasRep ε η (x - X t z) * uInitClamped z)
        volume := hint_rhs.congr hsub_ae.symm
    have hint_lhs_rep : Integrable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ) * u t ξ) volume := by
      have hm_rep : AEStronglyMeasurable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ)) volume :=
        ((hη.measurable_kernelMeasRep ε).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      refine (hk_int.const_mul 2).mono' (hm_rep.mul (hu_slice_meas t))
        (Eventually.of_forall fun ξ ↦ ?_)
      have hbd := hu_pt_bd t ξ
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _), abs_of_nonneg hbd.1]
      nlinarith [hkm_nn (x - ξ)]
    have hstep_n : ∀ n : ℕ,
        ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u t ξ =
        ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
          kernelMeasRep ε η (x - X t z) * uInitClamped z := by
      intro n
      have hAC : AbsolutelyContinuousOnInterval (gInv t) (-(n : ℝ)) n :=
        ((hgInv_props t).2.2.2.lipschitzOnWith
          (s := uIcc (-(n : ℝ)) n)).absolutelyContinuousOnInterval
      have hsub := hAC.integral_deriv_smul_comp_of_monotoneOn (neg_le_self (Nat.cast_nonneg n))
        ((hgInv_props t).2.2.1.monotone.monotoneOn _) hint_rhs_cl.intervalIntegrable
      simp only [smul_eq_mul] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [(hgInv_props t).1 ξ]
      dsimp [u]
      ring
    have htend_lhs : Tendsto (fun n : ℕ ↦
        ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u t ξ) atTop
        (𝓝 (∫ ξ : ℝ, kernelMeasRep ε η (x - ξ) * u t ξ)) := by
      have hrew : (fun n : ℕ ↦ ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u t ξ) =
          fun n : ℕ ↦ ∫ ξ : ℝ,
            (Ioc (-(n : ℝ)) n).indicator (fun ξ ↦ kernelMeasRep ε η (x - ξ) * u t ξ) ξ := by
        ext n
        rw [intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg n)),
          integral_indicator measurableSet_Ioc]
      rw [hrew]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ ↦ |kernelMeasRep ε η (x - ξ) * u t ξ|)
        (Eventually.of_forall fun n ↦
          (hint_lhs_rep.indicator measurableSet_Ioc).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs]
          by_cases h : ξ ∈ Ioc (-(n : ℝ)) n
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, abs_zero]; positivity)
        hint_lhs_rep.norm (Eventually.of_forall fun ξ ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt |ξ|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
      have hmem : ξ ∈ Ioc (-(n : ℝ)) n := by
        have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
        exact ⟨by linarith [neg_le_abs ξ], (le_abs_self ξ).trans (by linarith)⟩
      dsimp only
      rw [Set.indicator_of_mem hmem]
    have htend_rhs : Tendsto (fun n : ℕ ↦
        ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
          kernelMeasRep ε η (x - X t z) * uInitClamped z) atTop
        (𝓝 (∫ z : ℝ, kernelMeasRep ε η (x - X t z) * uInitClamped z)) := by
      have hrew : (fun n : ℕ ↦
          ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
            kernelMeasRep ε η (x - X t z) * uInitClamped z) =
          fun n : ℕ ↦ ∫ z : ℝ,
            (Ioc (gInv t (-(n : ℝ))) (gInv t n)).indicator
              (fun z ↦ kernelMeasRep ε η (x - X t z) * uInitClamped z) z := by
        ext n
        rw [intervalIntegral.integral_of_le
            ((hgInv_props t).2.2.1.monotone (neg_le_self (Nat.cast_nonneg n))),
          integral_indicator measurableSet_Ioc]
      rw [hrew]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ |kernelMeasRep ε η (x - X t z) * uInitClamped z|)
        (Eventually.of_forall fun n ↦
          (hint_rhs_cl.indicator measurableSet_Ioc).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]
          by_cases h : z ∈ Ioc (gInv t (-(n : ℝ))) (gInv t n)
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, abs_zero]; positivity)
        hint_rhs_cl.norm (Eventually.of_forall fun z ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt |X t z|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
      have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have hlt1 : -(n : ℝ) < X t z := by linarith [neg_le_abs (X t z)]
      have hle2 : X t z ≤ (n : ℝ) := (le_abs_self (X t z)).trans (by linarith)
      have hmem : z ∈ Ioc (gInv t (-(n : ℝ))) (gInv t n) := by
        rw [mem_Ioc]
        refine ⟨?_, ?_⟩
        · have hs := (hgInv_props t).2.2.1 hlt1
          rwa [(hgInv_props t).2.1 z] at hs
        · have hs := (hgInv_props t).2.2.1.monotone hle2
          rwa [(hgInv_props t).2.1 z] at hs
      dsimp only
      rw [Set.indicator_of_mem hmem]
    have heq_step : (fun n : ℕ ↦ ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u t ξ) =
        fun n : ℕ ↦ ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
          kernelMeasRep ε η (x - X t z) * uInitClamped z := funext hstep_n
    rw [heq_step] at htend_lhs
    have hlim_eq := tendsto_nhds_unique htend_lhs htend_rhs
    rw [nonlocalConv_apply, integral_congr_ae hae_lhs, hlim_eq]
    exact integral_congr_ae hsub_ae
  have hw_eq : ∀ t (ht : t ∈ Icc 0 T₀) (x : ℝ), w t x = wOf Ys ⟨t, ht⟩ x := by
    intro t ht x
    have hcl : clampIcc T₀ hT₀.le t = ⟨t, ht⟩ := by
      ext; exact clampIcc_of_mem hT₀.le ht
    simp only [w, wOf, X, hcl]
  refine ⟨X, w, u, fun t _ ↦ hX_exp t, fun t₁ _ t₂ _ y ↦ hX_time t₁ t₂ y,
    fun y ↦ ?_, fun _ _ _ ↦ rfl, fun t ht x ↦ ?_, fun t₁ ht₁ t₂ ht₂ x₁ x₂ ↦ ?_,
    fun y t ht ↦ ?_, hu_joint_meas, fun t ht ↦ ⟨hu_slice_meas t,
      Eventually.of_forall (hu_pt_bd t), hu_conv t ht, hu_int_id t⟩, ?_, ?_⟩
  · dsimp [X]
    rw [show clampIcc T₀ hT₀.le 0 = ⟨0, left_mem_Icc.mpr hT₀.le⟩ by ext; simp [clampIcc, hT₀.le],
      hYs_mem.1 y, add_zero]
  · rw [hw_eq t ht x]
    exact (hwOf_props Ys hYs_mem).1 ⟨t, ht⟩ x
  · calc |w t₁ x₁ - w t₂ x₂|
        ≤ |w t₁ x₁ - w t₁ x₂| + |w t₁ x₂ - w t₂ x₂| := abs_sub_le _ _ _
      _ ≤ L_w * |x₁ - x₂| + L_w * M_V * |t₁ - t₂| := by
          rw [hw_eq t₁ ht₁ x₁, hw_eq t₁ ht₁ x₂, hw_eq t₂ ht₂ x₂]
          exact add_le_add ((hwOf_props Ys hYs_mem).2.1 ⟨t₁, ht₁⟩ x₁ x₂)
            ((hwOf_props Ys hYs_mem).2.2 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ x₂)
      _ = L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|) := by ring
  · have hfix := congrArg (fun Z : ↥ShiftDom ↦ Z.1 (⟨t, ht⟩, y)) hY_fix_eq
    dsimp [phiMap, phiRaw, Y_fix] at hfix
    have hcl_t : (⟨t, ht⟩ : ↥(Icc 0 T₀)) = clampIcc T₀ hT₀.le t := by
      ext; simp [clampIcc_of_mem hT₀.le ht]
    have hcongr : ∫ τ in (0 : ℝ)..t, integrand Ys y τ =
        ∫ τ in (0 : ℝ)..t, V (w τ (X τ y)) := rfl
    dsimp [X]
    rw [← hcl_t, ← hfix, BoundedContinuousFunction.mkOfBound_coe]
    change y + phiRaw Ys (⟨t, ht⟩, y) = y + ∫ τ in (0 : ℝ)..t, V (w τ (X τ y))
    rfl
  · have hg0 : gInv 0 = id := by
      ext x
      change Function.invFun (X 0) x = x
      have hX0 : X 0 = id := funext fun y ↦ by
        dsimp [X]
        rw [show clampIcc T₀ hT₀.le 0 = ⟨0, left_mem_Icc.mpr hT₀.le⟩ by
            ext; simp [clampIcc, hT₀.le],
          hYs_mem.1 y, add_zero]
      rw [hX0]
      exact Function.leftInverse_invFun Function.injective_id x
    filter_upwards [hu₀_cl_ae] with x hx
    dsimp [u]
    rw [hg0, id_eq, deriv_id', mul_one, ← hx]
  · intro uPlus R ⟨huP0, huP1⟩ htail
    let RegDom : Set Dom := { Y ∈ ShiftDom |
      ∀ t : ↥(Icc 0 T₀), ∀ y : ℝ, R ≤ y → Y (t, y) = V uPlus * (t : ℝ) }
    have hReg_nonempty : RegDom.Nonempty := by
      have hVuP_bd : |V uPlus| ≤ M_V := by
        have hV := hV_lip.dist_le_mul uPlus 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg huP0] at hV
        dsimp [M_V, picardVelBound_def]
        calc |V uPlus| = |(V uPlus - V 0) + V 0| := by ring_nf
          _ ≤ |V uPlus - V 0| + |V 0| := abs_add_le _ _
          _ ≤ (K_V : ℝ) * 1 + |V 0| := by
              gcongr; exact hV.trans (by nlinarith [K_V.coe_nonneg])
          _ ≤ |V 0| + 2 * (K_V : ℝ) + 1 := by linarith [K_V.coe_nonneg]
      let Yreg : Dom := BoundedContinuousFunction.mkOfBound
        ⟨fun p ↦ V uPlus * (p.1 : ℝ),
          continuous_const.mul (continuous_subtype_val.comp continuous_fst)⟩
        (2 * M_V * T₀) fun (t₁, _) (t₂, _) ↦ by
          simp only [ContinuousMap.coe_mk, Real.dist_eq, ← mul_sub, abs_mul]
          calc |V uPlus| * |(t₁ : ℝ) - t₂| ≤ M_V * |(t₁ : ℝ) - t₂| :=
                mul_le_mul_of_nonneg_right hVuP_bd (abs_nonneg _)
            _ ≤ M_V * (T₀ + T₀) := by
                gcongr
                calc |(t₁ : ℝ) - t₂| ≤ |(t₁ : ℝ)| + |(t₂ : ℝ)| := abs_sub _ _
                  _ ≤ T₀ + T₀ := add_le_add
                      ((abs_of_nonneg t₁.2.1).trans_le t₁.2.2)
                      ((abs_of_nonneg t₂.2.1).trans_le t₂.2.2)
            _ = 2 * M_V * T₀ := by ring
      have hYreg_eval : ∀ p : ↥(Icc 0 T₀) × ℝ, Yreg p = V uPlus * (p.1 : ℝ) := fun _ ↦ rfl
      refine ⟨Yreg, ⟨fun y ↦ by simp [hYreg_eval], fun t₁ t₂ y ↦ ?_, fun t y₁ y₂ ↦ ?_⟩,
        fun t y _ ↦ hYreg_eval (t, y)⟩
      · rw [hYreg_eval, hYreg_eval, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right hVuP_bd (abs_nonneg _)
      · rw [hYreg_eval, hYreg_eval, sub_self, abs_zero]
        positivity
    have hReg_closed : IsClosed RegDom := by
      have h4 : IsClosed {Y : Dom |
          ∀ t : ↥(Icc 0 T₀), ∀ y : ℝ, R ≤ y → Y (t, y) = V uPlus * (t : ℝ)} := by
        rw [show {Y : Dom | ∀ t : ↥(Icc 0 T₀), ∀ y : ℝ, R ≤ y → Y (t, y) = V uPlus * (t : ℝ)} =
            ⋂ (t : ↥(Icc 0 T₀)) (y : ℝ) (_ : R ≤ y),
              {Y : Dom | Y (t, y) = V uPlus * (t : ℝ)} by
                ext Y; simp only [mem_iInter, mem_ofPred_eq]]
        refine isClosed_iInter fun t ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
        exact isClosed_eq (BoundedContinuousFunction.evalCLM ℝ (t, y)).continuous continuous_const
      exact hShift_closed.inter h4
    have hwOf_reg : ∀ Y ∈ RegDom, ∀ t : ↥(Icc 0 T₀), ∀ x : ℝ,
        R + V uPlus * (t : ℝ) ≤ x → wOf Y t x = uPlus := by
      intro Y ⟨hY_s, hY_r⟩ t x hx
      have hneR : ∀ᵐ z : ℝ ∂volume, z ≠ R := ae_iff.mpr (by simp)
      have hae : (fun z : ℝ ↦ nonlocalKernel ε η (x - (z + Y (t, z))) * u₀ z) =ᵐ[volume]
          (fun z : ℝ ↦ nonlocalKernel ε η ((x - V uPlus * (t : ℝ)) - z) * uPlus) := by
        filter_upwards [hneR, htail] with z hzR hztail
        rcases lt_or_gt_of_ne hzR with hlt | hgt
        · have hexp_t := (shift_expanding_of_space_lip Y hY_s.2.2 t).1 z R hlt.le
          have hpos1 : 0 < (x - (z + Y (t, z))) / ε := by
            have h1 : (1 / 2 : ℝ) * (R - z) > 0 := by linarith
            have hYR : Y (t, R) = V uPlus * (t : ℝ) := hY_r t R le_rfl
            have hltX : z + Y (t, z) < x := by linarith
            exact div_pos (sub_pos.mpr hltX) hε
          have hpos2 : 0 < ((x - V uPlus * (t : ℝ)) - z) / ε :=
            div_pos (by linarith) hε
          have hz1 : η ((x - (z + Y (t, z))) / ε) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              by linarith [mem_Iic.mp (hη.tsupport_subset hm)]
          have hz2 : η (((x - V uPlus * (t : ℝ)) - z) / ε) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              by linarith [mem_Iic.mp (hη.tsupport_subset hm)]
          simp [nonlocalKernel_apply, hz1, hz2]
        · rw [hY_r t z hgt.le, hztail hgt]
          ring_nf
      dsimp [wOf]
      rw [integral_congr_ae hae, integral_mul_const]
      have hsub : ∫ z : ℝ, nonlocalKernel ε η ((x - V uPlus * (t : ℝ)) - z) = 1 := by
        simpa [sub_eq_add_neg] using
          (integral_sub_left_eq_self (nonlocalKernel ε η) volume
            (x - V uPlus * (t : ℝ))).trans (hη.integral_nonlocalKernel hε)
      rw [hsub, one_mul]
    have hReg_map : ∀ Y : ↥RegDom, (phiMap ⟨Y.1, Y.2.1⟩).1 ∈ RegDom := by
      intro ⟨Y, hY⟩
      refine ⟨(phiMap ⟨Y, hY.1⟩).2, fun t y hyR ↦ ?_⟩
      change phiRaw Y (t, y) = V uPlus * (t : ℝ)
      dsimp [phiRaw]
      have hcongr : ∫ τ in (0 : ℝ)..(t : ℝ), integrand Y y τ =
          ∫ _ in (0 : ℝ)..(t : ℝ), V uPlus := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        have hτ_mem : τ ∈ Icc 0 T₀ := uIcc_subset_Icc (left_mem_Icc.mpr hT₀.le) t.2 hτ
        have hcl : (clampIcc T₀ hT₀.le τ : ℝ) = τ := clampIcc_of_mem hT₀.le hτ_mem
        have hY_eq : Y (clampIcc T₀ hT₀.le τ, y) = V uPlus * τ := by
          rw [hY.2 _ y hyR, hcl]
        have hw_eq : wOf Y (clampIcc T₀ hT₀.le τ) (y + Y (clampIcc T₀ hT₀.le τ, y)) = uPlus := by
          apply hwOf_reg Y hY
          rw [hcl, hY_eq]
          linarith
        dsimp [integrand]
        rw [hw_eq]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have : CompleteSpace ↥RegDom := hReg_closed.isComplete.completeSpace_coe
    let phiReg : ↥RegDom → ↥RegDom := fun Y ↦ ⟨(phiMap ⟨Y.1, Y.2.1⟩).1, hReg_map Y⟩
    have hContrReg : ContractingWith (1 / 2 : NNReal) phiReg := by
      refine ⟨hContr.1, LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_⟩
      simpa [phiReg, Subtype.dist_eq] using hContr.2.dist_le_mul ⟨Y₁.1, Y₁.2.1⟩ ⟨Y₂.1, Y₂.2.1⟩
    obtain ⟨Y_r0, hY_r0⟩ := hReg_nonempty
    have : Nonempty ↥RegDom := ⟨⟨Y_r0, hY_r0⟩⟩
    let Y_rfix : ↥RegDom := hContrReg.fixedPoint phiReg
    have hY_rfix_eq : phiReg Y_rfix = Y_rfix := hContrReg.fixedPoint_isFixedPt
    have hIsFixed : IsFixedPt phiMap ⟨Y_rfix.1, Y_rfix.2.1⟩ := by
      ext p
      exact congrArg (fun Z : ↥RegDom ↦ Z.1 p) hY_rfix_eq
    have hY_eq : (⟨Y_rfix.1, Y_rfix.2.1⟩ : ↥ShiftDom) = Y_fix :=
      hContr.fixedPoint_unique hIsFixed
    have hYs_reg : Ys ∈ RegDom := by
      change Y_fix.1 ∈ RegDom
      rw [← hY_eq]
      exact Y_rfix.2
    have hX_reg : ∀ t ∈ Icc 0 T₀, ∀ y : ℝ, R ≤ y → X t y = y + V uPlus * t := by
      intro t ht y hy
      dsimp [X]
      have hcl : clampIcc T₀ hT₀.le t = ⟨t, ht⟩ := by
        ext; exact clampIcc_of_mem hT₀.le ht
      rw [hcl, hYs_reg.2 ⟨t, ht⟩ y hy]
    have hw_reg : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, R + V uPlus * t ≤ x → w t x = uPlus := by
      intro t ht x hx
      have hcl : clampIcc T₀ hT₀.le t = ⟨t, ht⟩ := by
        ext; exact clampIcc_of_mem hT₀.le ht
      change wOf Ys (clampIcc T₀ hT₀.le t) x = uPlus
      rw [hcl]
      exact hwOf_reg Ys hYs_reg ⟨t, ht⟩ x hx
    refine ⟨hX_reg, hw_reg, fun t ht ↦ ?_⟩
    have hcl_ae : ∀ᵐ z : ℝ ∂volume, R < z → uInitClamped z = uPlus := by
      filter_upwards [hu₀_cl_ae, htail] with z hz hzt hRz
      rw [← hz, hzt hRz]
    have hshift_ae : ∀ᵐ x : ℝ ∂volume, R + V uPlus * t < x →
        uInitClamped (x - V uPlus * t) = uPlus := by
      have hmp := (measurePreserving_sub_right (volume : Measure ℝ)
        (V uPlus * t)).quasiMeasurePreserving.ae hcl_ae
      filter_upwards [hmp] with x hx hRx
      exact hx (by linarith)
    filter_upwards [hshift_ae] with x hx hRx
    have hgInv_eq : ∀ ξ : ℝ, R + V uPlus * t < ξ → gInv t ξ = ξ - V uPlus * t := by
      intro ξ hξ
      have hyR : R ≤ ξ - V uPlus * t := by linarith
      have hXξ : X t (ξ - V uPlus * t) = ξ := by
        rw [hX_reg t ht _ hyR]; ring
      conv_lhs => rw [← hXξ]
      exact (hgInv_props t).2.1 (ξ - V uPlus * t)
    have hderiv : deriv (gInv t) x = 1 := by
      have hd : HasDerivAt (fun ξ : ℝ ↦ ξ - V uPlus * t) 1 x :=
        (hasDerivAt_id x).sub_const (V uPlus * t)
      have hev : gInv t =ᶠ[𝓝 x] fun ξ : ℝ ↦ ξ - V uPlus * t :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hRx) fun ξ hξ ↦ hgInv_eq ξ hξ
      exact (hd.congr_of_eventuallyEq hev).deriv
    dsimp [u]
    rw [hgInv_eq x hRx, hderiv, mul_one, hx hRx]

end LocalPicard

end Papers.arxiv_2311_14528

