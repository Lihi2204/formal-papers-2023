module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.RiccatiExistence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Uniform Complete Observability (UCO) Reconstructability Gramian Estimate

Lean 4 formalization of the sliding-window Uniform Complete Observability (UCO) reconstructability
Gramian lower bound of Appendix A.1(a) for the time-varying observer linearization
$(A(\hat{x}(t), t), H)$ in Nicola Mimmo and Matteo Zanzi, *High-Performance Motorbike Lean
Angle Estimation* (`arXiv:2302.06265`), proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2302.06265».uco_gramian_lower_bound`: Appendix A.1(a) UCO reconstructability
  bound $\|z(b)\|_2^2 \le C_1 \int_a^b \|H z(t)\|_2^2\,dt + C_2 \int_a^b \|w(t)\|_2^2\,dt$
  along forced trajectories $\dot{z} = A(\hat{x}, t) z + w$.

## Source correspondence

- Theorem 1 (`\label{Theorem:DREBounds}`, lines 385–390) and Appendix A.1(a)
  (`\label{sec:ProofOfTheorem1}`, lines 1243–1245): `uco_gramian_lower_bound`.

## Formalization Notes

- None in the mathematical statements formalized in this module; see
  `Papers/arxiv-2302.06265/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix

private lemma continuousOn_vecEntry {ι : Type*} {f : ℝ → ι → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (i : ι) : ContinuousOn (fun t => f t i) s :=
  (continuous_apply i).comp_continuousOn hf

private lemma dot_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma symm_dotProduct_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

private lemma two_mul_dot_le_add_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (u - v) := dot_self_nonneg (u - v)
  have hid : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
    simp only [dotProduct, Pi.sub_apply]
    have hsum : ∑ i : ι, (u i - v i) * (u i - v i) =
        ∑ i : ι, (u i * u i + v i * v i - 2 * (u i * v i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith


private lemma intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hδ : 0 < b - a := sub_pos.mpr hlt
    let I : ℝ := ∫ t in a..b, f t
    let J : ℝ := ∫ t in a..b, (f t) ^ 2
    let c : ℝ := I / (b - a)
    have hf_u : ContinuousOn f (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
    have hint_f : IntervalIntegrable f MeasureTheory.volume a b := hf_u.intervalIntegrable
    have hint_f2 : IntervalIntegrable (fun t => (f t) ^ 2) MeasureTheory.volume a b :=
      (hf_u.pow 2).intervalIntegrable
    have hint_c : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume a b :=
      intervalIntegrable_const
    have hint_fc : IntervalIntegrable (fun t => 2 * c * f t) MeasureTheory.volume a b :=
      hint_f.const_mul (2 * c)
    have hint_c2 : IntervalIntegrable (fun _ : ℝ => c ^ 2) MeasureTheory.volume a b :=
      intervalIntegrable_const
    have hnn : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : (∫ t in a..b, (f t - c) ^ 2) = J - 2 * c * I + c ^ 2 * (b - a) := by
      have hfn : (fun t => (f t - c) ^ 2) = fun t => ((f t) ^ 2 - 2 * c * f t) + c ^ 2 := by
        ext t; ring
      rw [hfn, intervalIntegral.integral_add (hint_f2.sub hint_fc) hint_c2,
        intervalIntegral.integral_sub hint_f2 hint_fc,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [I, J, smul_eq_mul]; ring
    rw [hexp] at hnn
    have hmul : 0 ≤ (b - a) * (J - 2 * c * I + c ^ 2 * (b - a)) := mul_nonneg hδ.le hnn
    have hsimp : (b - a) * (J - 2 * c * I + c ^ 2 * (b - a)) = (b - a) * J - I ^ 2 := by
      dsimp [c]; field_simp [hδ.ne']; ring
    linarith

private lemma intervalIntegral_mono_subinterval {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    ∫ t in s..b, f t ≤ ∫ t in a..b, f t := by
  have hu1 : ContinuousOn f (Set.uIcc a s) := by
    rw [Set.uIcc_of_le has]; exact hf.mono (Set.Icc_subset_Icc_right hsb)
  have hu2 : ContinuousOn f (Set.uIcc s b) := by
    rw [Set.uIcc_of_le hsb]; exact hf.mono (Set.Icc_subset_Icc_left has)
  have h1 : IntervalIntegrable f MeasureTheory.volume a s := hu1.intervalIntegrable
  have h2 : IntervalIntegrable f MeasureTheory.volume s b := hu2.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnonneg : 0 ≤ ∫ t in a..s, f t :=
    intervalIntegral.integral_nonneg has fun t ht => hf_nn t ⟨ht.1, ht.2.trans hsb⟩
  linarith

private lemma intervalIntegral_fin3_dot_self {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → Fin 3 → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∑ i : Fin 3, ∫ s in a..b, (f s i) ^ 2 = ∫ s in a..b, f s ⬝ᵥ f s := by
  have hi (i : Fin 3) : IntervalIntegrable (fun s => (f s i) ^ 2) MeasureTheory.volume a b := by
    rw [← Set.uIcc_of_le hab] at hf
    exact ((continuousOn_vecEntry hf i).pow 2).intervalIntegrable
  rw [Fin.sum_univ_three, ← intervalIntegral.integral_add (hi 0) (hi 1),
    ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [dotProduct, Fin.sum_univ_three, sq]

private lemma intervalIntegral_fin4_dot_self {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → Fin 4 → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∑ i : Fin 4, ∫ s in a..b, (f s i) ^ 2 = ∫ s in a..b, f s ⬝ᵥ f s := by
  have hi (i : Fin 4) : IntervalIntegrable (fun s => (f s i) ^ 2) MeasureTheory.volume a b := by
    rw [← Set.uIcc_of_le hab] at hf
    exact ((continuousOn_vecEntry hf i).pow 2).intervalIntegrable
  rw [Fin.sum_univ_four, ← intervalIntegral.integral_add (hi 0) (hi 1),
    ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
    ← intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [dotProduct, Fin.sum_univ_four, sq]

private lemma quatKinMat_add (q₁ q₂ : Fin 4 → ℝ) :
    quatKinMat (q₁ + q₂) = quatKinMat q₁ + quatKinMat q₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatKinMat_apply] <;> ring

private lemma bump_integral_one (a b : ℝ) :
    ∫ s in a..b, (s - a) * (b - s) = (b - a) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun s => -(s - a) ^ 3 / 3 + (b - a) * (s - a) ^ 2 / 2
  have hF : ∀ s ∈ Set.uIcc a b, HasDerivAt F ((s - a) * (b - s)) s := fun s _ => by
    have h1 : HasDerivAt (fun x => x - a) 1 s := (hasDerivAt_id s).sub_const a
    have h3 := ((h1.fun_pow 3).neg).div_const 3
    have h2 := ((h1.fun_pow 2).const_mul (b - a)).div_const 2
    exact (h3.add h2).congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).intervalIntegrable a b)]
  dsimp [F]; ring

private lemma bump_integral_sq (a b : ℝ) :
    ∫ s in a..b, ((s - a) * (b - s)) ^ 2 = (b - a) ^ 5 / 30 := by
  let F : ℝ → ℝ := fun s =>
    (b - a) ^ 2 * (s - a) ^ 3 / 3 - (b - a) * (s - a) ^ 4 / 2 + (s - a) ^ 5 / 5
  have hF : ∀ s ∈ Set.uIcc a b, HasDerivAt F (((s - a) * (b - s)) ^ 2) s := fun s _ => by
    have h1 : HasDerivAt (fun x => x - a) 1 s := (hasDerivAt_id s).sub_const a
    have hc3 := ((h1.fun_pow 3).const_mul ((b - a) ^ 2)).div_const 3
    have hc4 := ((h1.fun_pow 4).const_mul (b - a)).div_const 2
    have hc5 := (h1.fun_pow 5).div_const 5
    exact ((hc3.sub hc4).add hc5).congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).pow 2).intervalIntegrable a b)]
  dsimp [F]; ring

private lemma bump_sq_le {a b s : ℝ} (hs : s ∈ Set.Icc a b) :
    ((s - a) * (b - s)) ^ 2 ≤ (b - a) ^ 4 / 16 := by
  have hsa : 0 ≤ s - a := sub_nonneg.mpr hs.1
  have hbs : 0 ≤ b - s := sub_nonneg.mpr hs.2
  have hprod : 4 * ((s - a) * (b - s)) ≤ (b - a) ^ 2 := by
    nlinarith [sq_nonneg (2 * s - (a + b))]
  have h1 : 0 ≤ (s - a) * (b - s) := mul_nonneg hsa hbs
  have h2 : (s - a) * (b - s) ≤ (b - a) ^ 2 / 4 := by linarith
  calc ((s - a) * (b - s)) ^ 2 ≤ ((b - a) ^ 2 / 4) ^ 2 := by nlinarith
    _ = (b - a) ^ 4 / 16 := by ring

private lemma bump_deriv_sq_le {a b s : ℝ} (hs : s ∈ Set.Icc a b) :
    (a + b - 2 * s) ^ 2 ≤ (b - a) ^ 2 := by
  have h1 : -(b - a) ≤ a + b - 2 * s := by linarith [hs.2]
  have h2 : a + b - 2 * s ≤ b - a := by linarith [hs.1]
  nlinarith

private lemma dot_omegaQuatMat_mulVec_self (ω : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    q ⬝ᵥ (omegaQuatMat ω *ᵥ q) = 0 := by
  have h1 : q ⬝ᵥ (omegaQuatMat ω *ᵥ q) = -(q ⬝ᵥ (omegaQuatMat ω *ᵥ q)) := by
    calc q ⬝ᵥ (omegaQuatMat ω *ᵥ q)
        = (q ᵥ* omegaQuatMat ω) ⬝ᵥ q := Matrix.dotProduct_mulVec q (omegaQuatMat ω) q
      _ = ((omegaQuatMat ω)ᵀ *ᵥ q) ⬝ᵥ q := by rw [← Matrix.mulVec_transpose]
      _ = (-omegaQuatMat ω *ᵥ q) ⬝ᵥ q := by rw [omegaQuatMat_transpose]
      _ = -(q ⬝ᵥ (omegaQuatMat ω *ᵥ q)) := by
          rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private lemma four_way_dot_le {ι : Type*} [Fintype ι] (u₁ u₂ u₃ u₄ : ι → ℝ) :
    (((u₁ + u₂) + u₃) + u₄) ⬝ᵥ (((u₁ + u₂) + u₃) + u₄) ≤
      4 * (u₁ ⬝ᵥ u₁ + u₂ ⬝ᵥ u₂ + u₃ ⬝ᵥ u₃ + u₄ ⬝ᵥ u₄) := by
  have heq : ∀ x y : ι → ℝ, (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + y ⬝ᵥ y + 2 * (x ⬝ᵥ y) := fun x y => by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
  have hadd : ((u₁ + u₂) + u₃) + u₄ = (u₁ + u₂) + (u₃ + u₄) := by abel
  have h12_34 := two_mul_dot_le_add_sq (u₁ + u₂) (u₃ + u₄)
  have h1_2 := two_mul_dot_le_add_sq u₁ u₂
  have h3_4 := two_mul_dot_le_add_sq u₃ u₄
  rw [heq u₁ u₂, heq u₃ u₄] at h12_34
  rw [hadd, heq (u₁ + u₂) (u₃ + u₄), heq u₁ u₂, heq u₃ u₄]
  linarith

private lemma uco_delta_zb_bound {a b : ℝ} (hab : a < b)
    {zb wb : ℝ → Fin 3 → ℝ}
    (hwb : ContinuousOn wb (Set.Icc a b))
    (hzb : ∀ s ∈ Set.Icc a b, HasDerivWithinAt zb (wb s) (Set.Icc a b) s)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (zb b - zb s) ⬝ᵥ (zb b - zb s) ≤ (b - a) * ∫ τ in a..b, wb τ ⬝ᵥ wb τ := by
  have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1
  have hzb_cont : ContinuousOn zb (Set.Icc a b) := fun τ hτ => (hzb τ hτ).continuousWithinAt
  have hwb_sub : ContinuousOn wb (Set.uIcc s b) := by
    rw [Set.uIcc_of_le hs.2]; exact hwb.mono hsub
  have hftc (j : Fin 3) : zb b j - zb s j = ∫ τ in s..b, wb τ j :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
      ((continuousOn_vecEntry hzb_cont j).mono hsub)
      (fun τ hτ =>
        (hasDerivWithinAt_pi.mp (hzb τ ⟨hs.1.trans hτ.1.le, hτ.2.le⟩) j).hasDerivAt
          (Icc_mem_nhds (hs.1.trans_lt hτ.1) hτ.2))
      (continuousOn_vecEntry hwb_sub j).intervalIntegrable).symm
  have hwb_sq_cont : ContinuousOn (fun τ => wb τ ⬝ᵥ wb τ) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun j _ =>
      (continuousOn_vecEntry hwb j).mul (continuousOn_vecEntry hwb j)
  calc (zb b - zb s) ⬝ᵥ (zb b - zb s)
      = ∑ j : Fin 3, (∫ τ in s..b, wb τ j) ^ 2 := by
        simp [dotProduct, Pi.sub_apply, hftc, sq]
    _ ≤ ∑ j : Fin 3, (b - s) * ∫ τ in s..b, (wb τ j) ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          intervalIntegral_sq_le hs.2 ((continuousOn_vecEntry hwb j).mono hsub)
    _ = (b - s) * ∫ τ in s..b, wb τ ⬝ᵥ wb τ := by
        rw [← Finset.mul_sum, intervalIntegral_fin3_dot_self hs.2 (hwb.mono hsub)]
    _ ≤ (b - a) * ∫ τ in a..b, wb τ ⬝ᵥ wb τ := by
        have h1 : ∫ τ in s..b, wb τ ⬝ᵥ wb τ ≤ ∫ τ in a..b, wb τ ⬝ᵥ wb τ :=
          intervalIntegral_mono_subinterval hs.1 hs.2 hwb_sq_cont fun _ _ => dot_self_nonneg _
        have h2 : 0 ≤ ∫ τ in s..b, wb τ ⬝ᵥ wb τ :=
          intervalIntegral.integral_nonneg hs.2 fun _ _ => dot_self_nonneg _
        exact mul_le_mul (by linarith [hs.1]) h1 h2 (sub_pos.mpr hab).le

private lemma uco_bump_zb_bound {a b qMin qMax ωMax : ℝ}
    (hab : a < b) (hqMin : 0 < qMin) (_hqMax : qMin ≤ qMax) (_hωMax : 0 ≤ ωMax)
    {qHat zq wq : ℝ → Fin 4 → ℝ} {ωHat zb wb : ℝ → Fin 3 → ℝ}
    (hqHat : ContinuousOn qHat (Set.Icc a b))
    (hωHat : ContinuousOn ωHat (Set.Icc a b))
    (hzb : ContinuousOn zb (Set.Icc a b))
    (hzq : ContinuousOn zq (Set.Icc a b))
    (hwb : ContinuousOn wb (Set.Icc a b))
    (hwq : ContinuousOn wq (Set.Icc a b))
    (hzb_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt zb (wb s) (Set.Icc a b) s)
    (hzq_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt zq
        (-quatKinMat (qHat s) *ᵥ zb s + omegaQuatMat (ωHat s) *ᵥ zq s + wq s) (Set.Icc a b) s)
    (hq_lo : qMin ^ 2 ≤ qHat b ⬝ᵥ qHat b)
    (hq_hi : ∀ s ∈ Set.Icc a b, qHat s ⬝ᵥ qHat s ≤ qMax ^ 2)
    (hω_hi : ∀ s ∈ Set.Icc a b, ωHat s ⬝ᵥ ωHat s ≤ ωMax ^ 2)
    (hq_var : ∀ s ∈ Set.Icc a b, (qHat s - qHat b) ⬝ᵥ (qHat s - qHat b) ≤ (qMin / 2) ^ 2) :
    let δ := b - a
    let C_by := (8 * (δ ^ 3 + δ ^ 5 * ωMax ^ 2 / 64)) / (δ ^ 6 * qMin ^ 2 / 360)
    let C_bw := (8 * (δ ^ 7 * qMax ^ 2 / 120 + δ ^ 5 / 16)) / (δ ^ 6 * qMin ^ 2 / 360)
    zb b ⬝ᵥ zb b ≤
      C_by * (∫ s in a..b, zq s ⬝ᵥ zq s) +
      C_bw * ((∫ s in a..b, wb s ⬝ᵥ wb s) + (∫ s in a..b, wq s ⬝ᵥ wq s)) := by
  intro δ C_by C_bw
  have hδ : 0 < δ := sub_pos.mpr hab
  let Iy := ∫ s in a..b, zq s ⬝ᵥ zq s
  let Iwb := ∫ s in a..b, wb s ⬝ᵥ wb s
  let Iwq := ∫ s in a..b, wq s ⬝ᵥ wq s
  let Iw := Iwb + Iwq
  have hIwb_le : Iwb ≤ Iw := le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hab.le fun _ _ => dot_self_nonneg _)
  have hIwq_le : Iwq ≤ Iw := le_add_of_nonneg_left
    (intervalIntegral.integral_nonneg hab.le fun _ _ => dot_self_nonneg _)
  let ψ : ℝ → ℝ := fun s => (s - a) * (b - s)
  let ψ' : ℝ → ℝ := fun s => a + b - 2 * s
  let Δzb : ℝ → Fin 3 → ℝ := fun s => zb b - zb s
  let T1 : ℝ → Fin 4 → ℝ := fun s => (-ψ s) • (quatKinMat (qHat s - qHat b) *ᵥ zb b)
  let T2 : ℝ → Fin 4 → ℝ := fun s => (ψ s) • (quatKinMat (qHat s) *ᵥ Δzb s)
  let T3 : ℝ → Fin 4 → ℝ := fun s => (ψ' s) • zq s
  let T4 : ℝ → Fin 4 → ℝ := fun s => (ψ s) • (omegaQuatMat (ωHat s) *ᵥ zq s)
  let T5 : ℝ → Fin 4 → ℝ := fun s => (ψ s) • wq s
  let v1 : Fin 4 → ℝ := fun i => ∫ s in a..b, T1 s i
  let v2 : Fin 4 → ℝ := fun i => ∫ s in a..b, T2 s i
  let v3 : Fin 4 → ℝ := fun i => ∫ s in a..b, T3 s i
  let v4 : Fin 4 → ℝ := fun i => ∫ s in a..b, T4 s i
  let v5 : Fin 4 → ℝ := fun i => ∫ s in a..b, T5 s i
  let lhsVec : Fin 4 → ℝ := (δ ^ 3 / 6) • (quatKinMat (qHat b) *ᵥ zb b)
  have hqKin_cont : ∀ {q : ℝ → Fin 4 → ℝ}, ContinuousOn q (Set.Icc a b) →
      ∀ i j, ContinuousOn (fun s => quatKinMat (q s) i j) (Set.Icc a b) := fun hq i j => by
    fin_cases i <;> fin_cases j <;> simp only [quatKinMat_apply] <;> fun_prop
  have hωMat_cont : ∀ i j, ContinuousOn (fun s => omegaQuatMat (ωHat s) i j) (Set.Icc a b) :=
    fun i j => by fin_cases i <;> fin_cases j <;> simp only [omegaQuatMat_apply] <;> fun_prop
  have hΔzb_cont : ContinuousOn Δzb (Set.Icc a b) := continuousOn_const.sub hzb
  have hT1_cont : ContinuousOn T1 (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i
    simp only [T1, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact (by fun_prop : ContinuousOn (fun s => -ψ s) (Set.Icc a b)).mul
      (continuousOn_finsetSum _ fun j _ =>
        (hqKin_cont (hqHat.sub continuousOn_const) i j).mul continuousOn_const)
  have hT2_cont : ContinuousOn T2 (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i
    simp only [T2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact (by fun_prop : ContinuousOn ψ (Set.Icc a b)).mul
      (continuousOn_finsetSum _ fun j _ =>
        (hqKin_cont hqHat i j).mul (continuousOn_vecEntry hΔzb_cont j))
  have hT3_cont : ContinuousOn T3 (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i
    exact (by fun_prop : ContinuousOn ψ' (Set.Icc a b)).mul (continuousOn_vecEntry hzq i)
  have hT4_cont : ContinuousOn T4 (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i
    simp only [T4, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact (by fun_prop : ContinuousOn ψ (Set.Icc a b)).mul
      (continuousOn_finsetSum _ fun j _ => (hωMat_cont i j).mul (continuousOn_vecEntry hzq j))
  have hT5_cont : ContinuousOn T5 (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i
    exact (by fun_prop : ContinuousOn ψ (Set.Icc a b)).mul (continuousOn_vecEntry hwq i)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s =>
    (((hasDerivAt_id s).sub_const a).mul ((hasDerivAt_const s b).sub (hasDerivAt_id s))).congr_deriv
      (by dsimp [ψ']; ring)
  have hlhs_eq : lhsVec = v1 + (((v2 + v3) + v4) + v5) := by
    ext i
    let rhs_i : ℝ → ℝ := fun s =>
      ψ' s * zq s i +
        ψ s * (-quatKinMat (qHat s) *ᵥ zb s + omegaQuatMat (ωHat s) *ᵥ zq s + wq s) i
    have hrhs_cont : ContinuousOn rhs_i (Set.Icc a b) := by
      dsimp [rhs_i]
      refine ((by fun_prop : ContinuousOn ψ' (Set.Icc a b)).mul
        (continuousOn_vecEntry hzq i)).add
        ((by fun_prop : ContinuousOn ψ (Set.Icc a b)).mul ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact ((continuousOn_finsetSum _ fun j _ =>
          (hqKin_cont hqHat i j).neg.mul (continuousOn_vecEntry hzb j)).add
        (continuousOn_finsetSum _ fun j _ =>
          (hωMat_cont i j).mul (continuousOn_vecEntry hzq j))).add (continuousOn_vecEntry hwq i)
    have hrhs_u : ContinuousOn rhs_i (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]; exact hrhs_cont
    have hzero : ∫ s in a..b, rhs_i s = 0 := by
      have hψ_cont : ContinuousOn ψ (Set.Icc a b) := by dsimp [ψ]; fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
        (hψ_cont.mul (continuousOn_vecEntry hzq i))
        (fun s hs => (hψ_deriv s).mul
          ((hasDerivWithinAt_pi.mp (hzq_deriv s (Set.Ioo_subset_Icc_self hs)) i).hasDerivAt
            (Icc_mem_nhds hs.1 hs.2)))
        hrhs_u.intervalIntegrable
      rw [Pi.mul_apply, Pi.mul_apply] at hftc
      dsimp only [ψ] at hftc
      rw [show (b - a) * (b - b) * zq b i - (a - a) * (b - a) * zq a i = 0 by ring] at hftc
      exact hftc
    have hpt : ∀ s ∈ Set.Icc a b,
        ψ s * (quatKinMat (qHat b) *ᵥ zb b) i =
          (T1 s i + (((T2 s i + T3 s i) + T4 s i) + T5 s i)) - rhs_i s := by
      intro s _
      have hq_split : quatKinMat (qHat s) = quatKinMat (qHat b) + quatKinMat (qHat s - qHat b) := by
        rw [← quatKinMat_add]; congr 1; ext k; simp
      have hzb_eq : zb s = zb b - Δzb s := by dsimp [Δzb]; ext k; simp
      have hmat : (quatKinMat (qHat s) *ᵥ zb s) i =
          (quatKinMat (qHat b) *ᵥ zb b) i + (quatKinMat (qHat s - qHat b) *ᵥ zb b) i -
            (quatKinMat (qHat s) *ᵥ Δzb s) i := by
        rw [hzb_eq, Matrix.mulVec_sub, Pi.sub_apply, hq_split, Matrix.add_mulVec, Pi.add_apply]
      simp only [T1, T2, T3, T4, T5, rhs_i, Pi.smul_apply, Pi.add_apply, Matrix.neg_mulVec,
        Pi.neg_apply, smul_eq_mul]
      have hmat' : ψ s * (quatKinMat (qHat s) *ᵥ zb s) i =
          ψ s * (quatKinMat (qHat b) *ᵥ zb b) i +
            ψ s * (quatKinMat (qHat s - qHat b) *ᵥ zb b) i -
            ψ s * (quatKinMat (qHat s) *ᵥ Δzb s) i := by
        rw [hmat]; ring
      linarith [hmat']
    have hlhs_i : lhsVec i = ∫ s in a..b, ψ s * (quatKinMat (qHat b) *ᵥ zb b) i := by
      simp only [lhsVec, Pi.smul_apply, smul_eq_mul,
        intervalIntegral.integral_mul_const, ψ, bump_integral_one a b]
      ring
    have hi (k : ℝ → ℝ) (hk : ContinuousOn k (Set.Icc a b)) :
        IntervalIntegrable k MeasureTheory.volume a b := by
      rw [← Set.uIcc_of_le hab.le] at hk; exact hk.intervalIntegrable
    have hi1 := hi _ (continuousOn_vecEntry hT1_cont i)
    have hi2 := hi _ (continuousOn_vecEntry hT2_cont i)
    have hi3 := hi _ (continuousOn_vecEntry hT3_cont i)
    have hi4 := hi _ (continuousOn_vecEntry hT4_cont i)
    have hi5 := hi _ (continuousOn_vecEntry hT5_cont i)
    rw [hlhs_i, intervalIntegral.integral_congr
        (fun s hs => hpt s (by rwa [Set.uIcc_of_le hab.le] at hs)),
      intervalIntegral.integral_sub (hi1.add (((hi2.add hi3).add hi4).add hi5))
        (hi _ hrhs_cont),
      hzero, sub_zero,
      intervalIntegral.integral_add hi1 (((hi2.add hi3).add hi4).add hi5),
      intervalIntegral.integral_add ((hi2.add hi3).add hi4) hi5,
      intervalIntegral.integral_add (hi2.add hi3) hi4,
      intervalIntegral.integral_add hi2 hi3]
    rfl
  have h_cs_vec : ∀ {T : ℝ → Fin 4 → ℝ} {B : ℝ},
      ContinuousOn T (Set.Icc a b) →
      (∀ s ∈ Set.Icc a b, T s ⬝ᵥ T s ≤ B) →
      (fun i => ∫ s in a..b, T s i) ⬝ᵥ (fun i => ∫ s in a..b, T s i) ≤ δ ^ 2 * B := by
    intro T B hT hTB
    have hT_sq_cont : ContinuousOn (fun s => T s ⬝ᵥ T s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hT i).mul (continuousOn_vecEntry hT i)
    calc (fun i => ∫ s in a..b, T s i) ⬝ᵥ (fun i => ∫ s in a..b, T s i)
        = ∑ i : Fin 4, (∫ s in a..b, T s i) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ i : Fin 4, δ * ∫ s in a..b, (T s i) ^ 2 :=
          Finset.sum_le_sum fun i _ => intervalIntegral_sq_le hab.le (continuousOn_vecEntry hT i)
      _ = δ * ∫ s in a..b, T s ⬝ᵥ T s := by
          rw [← Finset.mul_sum, intervalIntegral_fin4_dot_self hab.le hT]
      _ ≤ δ * ∫ _ in a..b, B := by
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hab.le ?_ intervalIntegrable_const hTB) hδ.le
          rw [← Set.uIcc_of_le hab.le] at hT_sq_cont; exact hT_sq_cont.intervalIntegrable
      _ = δ ^ 2 * B := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [δ]; ring
  have h_cs_bump : ∀ {T : ℝ → Fin 4 → ℝ} {K : ℝ},
      ContinuousOn T (Set.Icc a b) →
      (∀ s ∈ Set.Icc a b, T s ⬝ᵥ T s ≤ (ψ s) ^ 2 * K) →
      (fun i => ∫ s in a..b, T s i) ⬝ᵥ (fun i => ∫ s in a..b, T s i) ≤ (δ ^ 6 / 30) * K := by
    intro T K hT hTK
    have hT_sq_cont : ContinuousOn (fun s => T s ⬝ᵥ T s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hT i).mul (continuousOn_vecEntry hT i)
    have hψK_cont : ContinuousOn (fun s => (ψ s) ^ 2 * K) (Set.Icc a b) := by
      dsimp [ψ]; fun_prop
    calc (fun i => ∫ s in a..b, T s i) ⬝ᵥ (fun i => ∫ s in a..b, T s i)
        = ∑ i : Fin 4, (∫ s in a..b, T s i) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ i : Fin 4, δ * ∫ s in a..b, (T s i) ^ 2 :=
          Finset.sum_le_sum fun i _ => intervalIntegral_sq_le hab.le (continuousOn_vecEntry hT i)
      _ = δ * ∫ s in a..b, T s ⬝ᵥ T s := by
          rw [← Finset.mul_sum, intervalIntegral_fin4_dot_self hab.le hT]
      _ ≤ δ * ∫ s in a..b, (ψ s) ^ 2 * K := by
          refine mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hab.le ?_ ?_ hTK) hδ.le
          · rw [← Set.uIcc_of_le hab.le] at hT_sq_cont; exact hT_sq_cont.intervalIntegrable
          · rw [← Set.uIcc_of_le hab.le] at hψK_cont; exact hψK_cont.intervalIntegrable
      _ = (δ ^ 6 / 30) * K := by
          rw [intervalIntegral.integral_mul_const]
          simp only [ψ, bump_integral_sq a b]
          dsimp [δ]; ring
  have hv1 : v1 ⬝ᵥ v1 ≤ (δ ^ 6 * qMin ^ 2 / 480) * (zb b ⬝ᵥ zb b) := by
    have h := h_cs_bump hT1_cont (K := (qMin ^ 2 / 16) * (zb b ⬝ᵥ zb b)) fun s hs => by
      have h1 : T1 s ⬝ᵥ T1 s =
          (ψ s) ^ 2 * ((((qHat s - qHat b) ⬝ᵥ (qHat s - qHat b)) / 4) * (zb b ⬝ᵥ zb b)) := by
        simp only [T1, smul_dotProduct, dotProduct_smul, smul_eq_mul, quatKinMat_mulVec_dot_self]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [hq_var s hs]) (dot_self_nonneg _)) (sq_nonneg _)
    linarith [show (δ ^ 6 / 30) * ((qMin ^ 2 / 16) * (zb b ⬝ᵥ zb b)) =
      (δ ^ 6 * qMin ^ 2 / 480) * (zb b ⬝ᵥ zb b) by ring]
  have hv2 : v2 ⬝ᵥ v2 ≤ (δ ^ 7 * qMax ^ 2 / 120) * Iwb := by
    have h := h_cs_bump hT2_cont (K := (qMax ^ 2 / 4) * (δ * Iwb)) fun s hs => by
      have h1 : T2 s ⬝ᵥ T2 s = (ψ s) ^ 2 * (((qHat s ⬝ᵥ qHat s) / 4) * (Δzb s ⬝ᵥ Δzb s)) := by
        simp only [T2, smul_dotProduct, dotProduct_smul, smul_eq_mul, quatKinMat_mulVec_dot_self]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith [hq_hi s hs])
          (uco_delta_zb_bound hab hwb hzb_deriv hs) (dot_self_nonneg _) (by positivity))
        (sq_nonneg _)
    linarith [show (δ ^ 6 / 30) * ((qMax ^ 2 / 4) * (δ * Iwb)) =
      (δ ^ 7 * qMax ^ 2 / 120) * Iwb by ring]
  have hv3 : v3 ⬝ᵥ v3 ≤ δ ^ 3 * Iy := by
    have hzq_sq_cont : ContinuousOn (fun s => zq s ⬝ᵥ zq s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hzq i).mul (continuousOn_vecEntry hzq i)
    have hT3_sq_cont : ContinuousOn (fun s => T3 s ⬝ᵥ T3 s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hT3_cont i).mul (continuousOn_vecEntry hT3_cont i)
    calc v3 ⬝ᵥ v3
        = ∑ i : Fin 4, (∫ s in a..b, T3 s i) ^ 2 := by simp [dotProduct, v3, sq]
      _ ≤ ∑ i : Fin 4, δ * ∫ s in a..b, (T3 s i) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            intervalIntegral_sq_le hab.le (continuousOn_vecEntry hT3_cont i)
      _ = δ * ∫ s in a..b, T3 s ⬝ᵥ T3 s := by
          rw [← Finset.mul_sum, intervalIntegral_fin4_dot_self hab.le hT3_cont]
      _ ≤ δ * ∫ s in a..b, δ ^ 2 * (zq s ⬝ᵥ zq s) := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le ?_ ?_
            fun s hs => ?_) hδ.le
          · rw [← Set.uIcc_of_le hab.le] at hT3_sq_cont; exact hT3_sq_cont.intervalIntegrable
          · rw [← Set.uIcc_of_le hab.le] at hzq_sq_cont
            exact (hzq_sq_cont.const_mul (δ ^ 2)).intervalIntegrable
          · have h1 : T3 s ⬝ᵥ T3 s = (ψ' s) ^ 2 * (zq s ⬝ᵥ zq s) := by
              simp only [T3, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
            rw [h1]; exact mul_le_mul_of_nonneg_right (bump_deriv_sq_le hs) (dot_self_nonneg _)
      _ = δ ^ 3 * Iy := by
          rw [intervalIntegral.integral_const_mul]; dsimp [Iy]; ring
  have hv4 : v4 ⬝ᵥ v4 ≤ (δ ^ 5 * ωMax ^ 2 / 64) * Iy := by
    have hzq_sq_cont : ContinuousOn (fun s => zq s ⬝ᵥ zq s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hzq i).mul (continuousOn_vecEntry hzq i)
    have hT4_sq_cont : ContinuousOn (fun s => T4 s ⬝ᵥ T4 s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hT4_cont i).mul (continuousOn_vecEntry hT4_cont i)
    calc v4 ⬝ᵥ v4
        = ∑ i : Fin 4, (∫ s in a..b, T4 s i) ^ 2 := by simp [dotProduct, v4, sq]
      _ ≤ ∑ i : Fin 4, δ * ∫ s in a..b, (T4 s i) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            intervalIntegral_sq_le hab.le (continuousOn_vecEntry hT4_cont i)
      _ = δ * ∫ s in a..b, T4 s ⬝ᵥ T4 s := by
          rw [← Finset.mul_sum, intervalIntegral_fin4_dot_self hab.le hT4_cont]
      _ ≤ δ * ∫ s in a..b, ((δ ^ 4 / 16) * (ωMax ^ 2 / 4)) * (zq s ⬝ᵥ zq s) := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le ?_ ?_
            fun s hs => ?_) hδ.le
          · rw [← Set.uIcc_of_le hab.le] at hT4_sq_cont; exact hT4_sq_cont.intervalIntegrable
          · rw [← Set.uIcc_of_le hab.le] at hzq_sq_cont
            exact (hzq_sq_cont.const_mul _).intervalIntegrable
          · have h1 : T4 s ⬝ᵥ T4 s =
                (ψ s) ^ 2 * (((zq s ⬝ᵥ zq s) / 4) * (ωHat s ⬝ᵥ ωHat s)) := by
              simp only [T4, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                ← quatKinMat_mulVec_eq_omegaQuatMat_mulVec, quatKinMat_mulVec_dot_self]
              ring
            rw [h1]
            have hω := hω_hi s hs
            have hmul : ((zq s ⬝ᵥ zq s) / 4) * (ωHat s ⬝ᵥ ωHat s) ≤
                (ωMax ^ 2 / 4) * (zq s ⬝ᵥ zq s) := by
              calc ((zq s ⬝ᵥ zq s) / 4) * (ωHat s ⬝ᵥ ωHat s)
                  ≤ ((zq s ⬝ᵥ zq s) / 4) * ωMax ^ 2 :=
                    mul_le_mul_of_nonneg_left hω (div_nonneg (dot_self_nonneg _) (by norm_num))
                _ = (ωMax ^ 2 / 4) * (zq s ⬝ᵥ zq s) := by ring
            calc (ψ s) ^ 2 * (((zq s ⬝ᵥ zq s) / 4) * (ωHat s ⬝ᵥ ωHat s))
                ≤ (δ ^ 4 / 16) * ((ωMax ^ 2 / 4) * (zq s ⬝ᵥ zq s)) :=
                  mul_le_mul (bump_sq_le hs) hmul
                    (mul_nonneg (div_nonneg (dot_self_nonneg _) (by norm_num)) (dot_self_nonneg _))
                    (by positivity)
              _ = ((δ ^ 4 / 16) * (ωMax ^ 2 / 4)) * (zq s ⬝ᵥ zq s) := by ring
      _ = (δ ^ 5 * ωMax ^ 2 / 64) * Iy := by
          rw [intervalIntegral.integral_const_mul]; dsimp [Iy]; ring
  have hv5 : v5 ⬝ᵥ v5 ≤ (δ ^ 5 / 16) * Iwq := by
    have hwq_sq_cont : ContinuousOn (fun s => wq s ⬝ᵥ wq s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hwq i).mul (continuousOn_vecEntry hwq i)
    have hT5_sq_cont : ContinuousOn (fun s => T5 s ⬝ᵥ T5 s) (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hT5_cont i).mul (continuousOn_vecEntry hT5_cont i)
    calc v5 ⬝ᵥ v5
        = ∑ i : Fin 4, (∫ s in a..b, T5 s i) ^ 2 := by simp [dotProduct, v5, sq]
      _ ≤ ∑ i : Fin 4, δ * ∫ s in a..b, (T5 s i) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            intervalIntegral_sq_le hab.le (continuousOn_vecEntry hT5_cont i)
      _ = δ * ∫ s in a..b, T5 s ⬝ᵥ T5 s := by
          rw [← Finset.mul_sum, intervalIntegral_fin4_dot_self hab.le hT5_cont]
      _ ≤ δ * ∫ s in a..b, (δ ^ 4 / 16) * (wq s ⬝ᵥ wq s) := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le ?_ ?_
            fun s hs => ?_) hδ.le
          · rw [← Set.uIcc_of_le hab.le] at hT5_sq_cont; exact hT5_sq_cont.intervalIntegrable
          · rw [← Set.uIcc_of_le hab.le] at hwq_sq_cont
            exact (hwq_sq_cont.const_mul _).intervalIntegrable
          · have h1 : T5 s ⬝ᵥ T5 s = (ψ s) ^ 2 * (wq s ⬝ᵥ wq s) := by
              simp only [T5, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
            rw [h1]; exact mul_le_mul_of_nonneg_right (bump_sq_le hs) (dot_self_nonneg _)
      _ = (δ ^ 5 / 16) * Iwq := by
          rw [intervalIntegral.integral_const_mul]; dsimp [Iwq]; ring
  have hlhs_lo : (δ ^ 6 * qMin ^ 2 / 144) * (zb b ⬝ᵥ zb b) ≤ lhsVec ⬝ᵥ lhsVec := by
    have h1 : lhsVec ⬝ᵥ lhsVec = (δ ^ 6 / 36) * (((qHat b ⬝ᵥ qHat b) / 4) * (zb b ⬝ᵥ zb b)) := by
      simp only [lhsVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, quatKinMat_mulVec_dot_self]
      ring
    rw [h1]
    calc (δ ^ 6 * qMin ^ 2 / 144) * (zb b ⬝ᵥ zb b)
        = (δ ^ 6 / 36) * ((qMin ^ 2 / 4) * (zb b ⬝ᵥ zb b)) := by ring
      _ ≤ (δ ^ 6 / 36) * (((qHat b ⬝ᵥ qHat b) / 4) * (zb b ⬝ᵥ zb b)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (dot_self_nonneg _)) (by positivity)
  have hlhs_up : lhsVec ⬝ᵥ lhsVec ≤
      2 * (v1 ⬝ᵥ v1) + 8 * (v2 ⬝ᵥ v2 + v3 ⬝ᵥ v3 + v4 ⬝ᵥ v4 + v5 ⬝ᵥ v5) := by
    have heq : ∀ x y : Fin 4 → ℝ, (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + y ⬝ᵥ y + 2 * (x ⬝ᵥ y) :=
      fun x y => by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
    have h2 := two_mul_dot_le_add_sq v1 (((v2 + v3) + v4) + v5)
    have h4 := four_way_dot_le v2 v3 v4 v5
    rw [hlhs_eq, heq v1 (((v2 + v3) + v4) + v5)]
    linarith
  have hcomb : (δ ^ 6 * qMin ^ 2 / 360) * (zb b ⬝ᵥ zb b) ≤
      8 * ((δ ^ 3 + δ ^ 5 * ωMax ^ 2 / 64) * Iy +
        (δ ^ 7 * qMax ^ 2 / 120 + δ ^ 5 / 16) * Iw) := by
    have h2 : (δ ^ 7 * qMax ^ 2 / 120) * Iwb ≤ (δ ^ 7 * qMax ^ 2 / 120) * Iw :=
      mul_le_mul_of_nonneg_left hIwb_le (by positivity)
    have h3 : (δ ^ 5 / 16) * Iwq ≤ (δ ^ 5 / 16) * Iw :=
      mul_le_mul_of_nonneg_left hIwq_le (by positivity)
    linarith
  have hden : 0 < δ ^ 6 * qMin ^ 2 / 360 := by positivity
  rw [← le_div_iff₀' hden] at hcomb
  calc zb b ⬝ᵥ zb b
      ≤ 8 * ((δ ^ 3 + δ ^ 5 * ωMax ^ 2 / 64) * Iy +
          (δ ^ 7 * qMax ^ 2 / 120 + δ ^ 5 / 16) * Iw) / (δ ^ 6 * qMin ^ 2 / 360) := hcomb
    _ = C_by * Iy + C_bw * Iw := by dsimp [C_by, C_bw]; ring

private lemma uco_zq_bound {a b qMax : ℝ} (hab : a < b) (_hqMax : 0 ≤ qMax)
    {qHat zq wq : ℝ → Fin 4 → ℝ} {ωHat zb wb : ℝ → Fin 3 → ℝ}
    (hqHat : ContinuousOn qHat (Set.Icc a b))
    (hzb : ContinuousOn zb (Set.Icc a b))
    (hzq : ContinuousOn zq (Set.Icc a b))
    (hwb : ContinuousOn wb (Set.Icc a b))
    (hwq : ContinuousOn wq (Set.Icc a b))
    (hzb_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt zb (wb s) (Set.Icc a b) s)
    (hzq_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt zq
        (-quatKinMat (qHat s) *ᵥ zb s + omegaQuatMat (ωHat s) *ᵥ zq s + wq s) (Set.Icc a b) s)
    (hq_hi : ∀ s ∈ Set.Icc a b, qHat s ⬝ᵥ qHat s ≤ qMax ^ 2) :
    let δ := b - a
    let Iy := ∫ s in a..b, zq s ⬝ᵥ zq s
    let Iw := (∫ s in a..b, wb s ⬝ᵥ wb s) + (∫ s in a..b, wq s ⬝ᵥ wq s)
    zq b ⬝ᵥ zq b ≤
      (1 / δ + 2) * Iy + δ * (qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b) +
      (δ ^ 2 * (qMax ^ 2 / 2) + 1) * Iw := by
  intro δ Iy Iw
  have hδ : 0 < δ := sub_pos.mpr hab
  let Iwb := ∫ s in a..b, wb s ⬝ᵥ wb s
  let Iwq := ∫ s in a..b, wq s ⬝ᵥ wq s
  have hIwb_le : Iwb ≤ Iw := le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hab.le fun _ _ => dot_self_nonneg _)
  have hIwq_le : Iwq ≤ Iw := le_add_of_nonneg_left
    (intervalIntegral.integral_nonneg hab.le fun _ _ => dot_self_nonneg _)
  have hqKin_cont : ∀ i j, ContinuousOn (fun s => quatKinMat (qHat s) i j) (Set.Icc a b) :=
    fun i j => by fin_cases i <;> fin_cases j <;> simp only [quatKinMat_apply] <;> fun_prop
  let g' : ℝ → ℝ := fun τ =>
    -2 * (zq τ ⬝ᵥ (quatKinMat (qHat τ) *ᵥ zb τ)) + 2 * (zq τ ⬝ᵥ wq τ)
  let rhs : ℝ → ℝ := fun τ =>
    2 * (zq τ ⬝ᵥ zq τ) + (qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b) +
      δ * (qMax ^ 2 / 2) * Iwb + wq τ ⬝ᵥ wq τ
  have hzq_sq_cont : ContinuousOn (fun τ => zq τ ⬝ᵥ zq τ) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_vecEntry hzq i).mul (continuousOn_vecEntry hzq i)
  have hwq_sq_cont : ContinuousOn (fun τ => wq τ ⬝ᵥ wq τ) (Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_vecEntry hwq i).mul (continuousOn_vecEntry hwq i)
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := by
    dsimp [g']
    simp only [dotProduct, Matrix.mulVec]
    exact (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_vecEntry hzq i).mul (continuousOn_finsetSum _ fun j _ =>
        (hqKin_cont i j).mul (continuousOn_vecEntry hzb j)))).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hzq i).mul (continuousOn_vecEntry hwq i)))
  have hrhs_cont : ContinuousOn rhs (Set.Icc a b) := by
    dsimp [rhs]
    exact (((hzq_sq_cont.const_mul 2).add continuousOn_const).add continuousOn_const).add
      hwq_sq_cont
  have hzq_deriv_sq : ∀ τ ∈ Set.Icc a b,
      HasDerivWithinAt (fun σ => zq σ ⬝ᵥ zq σ) (g' τ) (Set.Icc a b) τ := fun τ hτ => by
    have hd := hasDerivWithinAt_dotProduct_mulVec
      (S := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ))
      (S' := 0)
      ((hasDerivAt_const τ (fun i j => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).hasDerivWithinAt)
      Matrix.isSymm_one (hzq_deriv τ hτ)
    simp only [Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hd
    refine hd.congr_deriv ?_
    dsimp [g']
    rw [dotProduct_add, dotProduct_add, Matrix.neg_mulVec, dotProduct_neg,
      dot_omegaQuatMat_mulVec_self, add_zero]
    ring
  have hs_bound : ∀ s ∈ Set.Icc a b,
      zq b ⬝ᵥ zq b ≤ zq s ⬝ᵥ zq s +
        (2 * Iy + δ * (qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b) + δ ^ 2 * (qMax ^ 2 / 2) * Iw + Iw) := by
    intro s hs
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1
    have hg'_u : ContinuousOn g' (Set.uIcc s b) := by
      rw [Set.uIcc_of_le hs.2]; exact hg'_cont.mono hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
      (hzq_sq_cont.mono hsub)
      (fun τ hτ => (hzq_deriv_sq τ ⟨hs.1.trans hτ.1.le, hτ.2.le⟩).hasDerivAt
        (Icc_mem_nhds (hs.1.trans_lt hτ.1) hτ.2))
      hg'_u.intervalIntegrable
    have hg'_le : ∀ τ ∈ Set.Icc s b, g' τ ≤ rhs τ := fun τ hτ => by
      have hτab := hsub hτ
      have h1 : -2 * (zq τ ⬝ᵥ (quatKinMat (qHat τ) *ᵥ zb τ)) ≤
          zq τ ⬝ᵥ zq τ + (quatKinMat (qHat τ) *ᵥ zb τ) ⬝ᵥ (quatKinMat (qHat τ) *ᵥ zb τ) := by
        have h := two_mul_dot_le_add_sq (-zq τ) (quatKinMat (qHat τ) *ᵥ zb τ)
        simp only [neg_dotProduct, dotProduct_neg, neg_neg] at h
        linarith
      have h2 := two_mul_dot_le_add_sq (zq τ) (wq τ)
      have hzbτ : zb τ ⬝ᵥ zb τ ≤ 2 * (zb b ⬝ᵥ zb b) + 2 * δ * Iwb := by
        have h := two_mul_dot_le_add_sq (zb b) (-(zb b - zb τ))
        have hzb_id : zb τ ⬝ᵥ zb τ =
            zb b ⬝ᵥ zb b + (zb b - zb τ) ⬝ᵥ (zb b - zb τ) - 2 * (zb b ⬝ᵥ (zb b - zb τ)) := by
          simp only [dotProduct, Pi.sub_apply]
          have hs_eq : ∑ k : Fin 3, zb τ k * zb τ k =
              ∑ k : Fin 3, (zb b k * zb b k + (zb b k - zb τ k) * (zb b k - zb τ k) -
                2 * (zb b k * (zb b k - zb τ k))) :=
            Finset.sum_congr rfl fun k _ => by ring
          rw [hs_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        simp only [neg_dotProduct, dotProduct_neg, neg_neg] at h
        have hd := uco_delta_zb_bound hab hwb hzb_deriv hτab
        dsimp [δ, Iwb]
        linarith [h, hzb_id, hd]
      have hM : (quatKinMat (qHat τ) *ᵥ zb τ) ⬝ᵥ (quatKinMat (qHat τ) *ᵥ zb τ) ≤
          (qMax ^ 2 / 4) * (2 * (zb b ⬝ᵥ zb b) + 2 * δ * Iwb) := by
        rw [quatKinMat_mulVec_dot_self]
        exact mul_le_mul (by linarith [hq_hi τ hτab]) hzbτ (dot_self_nonneg _) (by positivity)
      dsimp [g', rhs]; linarith
    have hrhs_u : ContinuousOn rhs (Set.uIcc s b) := by
      rw [Set.uIcc_of_le hs.2]; exact hrhs_cont.mono hsub
    have hint_le : ∫ τ in s..b, g' τ ≤ ∫ τ in s..b, rhs τ :=
      intervalIntegral.integral_mono_on hs.2 hg'_u.intervalIntegrable hrhs_u.intervalIntegrable
        hg'_le
    have hrhs_int : ∫ τ in s..b, rhs τ ≤
        2 * Iy + δ * (qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b) + δ ^ 2 * (qMax ^ 2 / 2) * Iw + Iw := by
      have hzq_u : ContinuousOn (fun τ => 2 * (zq τ ⬝ᵥ zq τ)) (Set.uIcc s b) := by
        rw [Set.uIcc_of_le hs.2]; exact (hzq_sq_cont.mono hsub).const_mul 2
      have hwq_u : ContinuousOn (fun τ => wq τ ⬝ᵥ wq τ) (Set.uIcc s b) := by
        rw [Set.uIcc_of_le hs.2]; exact hwq_sq_cont.mono hsub
      have i1 : IntervalIntegrable (fun τ => 2 * (zq τ ⬝ᵥ zq τ)) MeasureTheory.volume s b :=
        hzq_u.intervalIntegrable
      have i2 : IntervalIntegrable (fun _ : ℝ => (qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b))
          MeasureTheory.volume s b := intervalIntegrable_const
      have i3 : IntervalIntegrable (fun _ : ℝ => δ * (qMax ^ 2 / 2) * Iwb)
          MeasureTheory.volume s b := intervalIntegrable_const
      have i4 : IntervalIntegrable (fun τ => wq τ ⬝ᵥ wq τ) MeasureTheory.volume s b :=
        hwq_u.intervalIntegrable
      dsimp [rhs]
      rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      have hsub1 : ∫ τ in s..b, zq τ ⬝ᵥ zq τ ≤ Iy :=
        intervalIntegral_mono_subinterval hs.1 hs.2 hzq_sq_cont fun _ _ => dot_self_nonneg _
      have hsub2 : ∫ τ in s..b, wq τ ⬝ᵥ wq τ ≤ Iwq :=
        intervalIntegral_mono_subinterval hs.1 hs.2 hwq_sq_cont fun _ _ => dot_self_nonneg _
      have hbs : b - s ≤ δ := by dsimp [δ]; linarith [hs.1]
      have hc1 : (b - s) * ((qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b)) ≤
          δ * ((qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b)) :=
        mul_le_mul_of_nonneg_right hbs (mul_nonneg (by positivity) (dot_self_nonneg _))
      have hIwb_nn : 0 ≤ Iwb :=
        intervalIntegral.integral_nonneg hab.le fun _ _ => dot_self_nonneg _
      have hc2 : (b - s) * (δ * (qMax ^ 2 / 2) * Iwb) ≤ δ * (δ * (qMax ^ 2 / 2) * Iw) :=
        mul_le_mul hbs (mul_le_mul_of_nonneg_left hIwb_le (by positivity))
          (mul_nonneg (by positivity) hIwb_nn) hδ.le
      linarith [hIwq_le]
    linarith
  let K : ℝ := 2 * Iy + δ * (qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b) + δ ^ 2 * (qMax ^ 2 / 2) * Iw + Iw
  have hint_rhs : ContinuousOn (fun s => zq s ⬝ᵥ zq s + K) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    exact hzq_sq_cont.add continuousOn_const
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun _ => zq b ⬝ᵥ zq b) (g := fun s => zq s ⬝ᵥ zq s + K) hab.le
    intervalIntegrable_const hint_rhs.intervalIntegrable hs_bound
  have hzq_u_ab : ContinuousOn (fun s => zq s ⬝ᵥ zq s) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]; exact hzq_sq_cont
  have hzq_int : IntervalIntegrable (fun s => zq s ⬝ᵥ zq s) MeasureTheory.volume a b :=
    hzq_u_ab.intervalIntegrable
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hzq_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  have hint' : (b - a) * (zq b ⬝ᵥ zq b) ≤ Iy + (b - a) * K := hint
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [← le_div_iff₀' hba] at hint'
  calc zq b ⬝ᵥ zq b
      ≤ (Iy + (b - a) * K) / (b - a) := hint'
    _ = (1 / δ + 2) * Iy + δ * (qMax ^ 2 / 2) * (zb b ⬝ᵥ zb b) +
        (δ ^ 2 * (qMax ^ 2 / 2) + 1) * Iw := by
        dsimp [K, δ]; field_simp [hba.ne']; ring

private def ucoC1 (δ qMin qMax ωMax : ℝ) : ℝ :=
  let C_by := (8 * (δ ^ 3 + δ ^ 5 * ωMax ^ 2 / 64)) / (δ ^ 6 * qMin ^ 2 / 360)
  C_by + 1 / δ + 2 + δ * (qMax ^ 2 / 2) * C_by

private def ucoC2 (δ qMin qMax : ℝ) : ℝ :=
  let C_bw := (8 * (δ ^ 7 * qMax ^ 2 / 120 + δ ^ 5 / 16)) / (δ ^ 6 * qMin ^ 2 / 360)
  C_bw + δ * (qMax ^ 2 / 2) * C_bw + δ ^ 2 * (qMax ^ 2 / 2) + 1

private lemma uco_gramian_lower_bound_explicit {a b qMin qMax ωMax : ℝ}
    (hab : a < b) (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax) (hωMax : 0 ≤ ωMax)
    {yg : ℝ → Fin 3 → ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {w z : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    (hyg : ContinuousOn yg (Set.Icc a b))
    (hxHat : ContinuousOn xHat (Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc a b))
    (hz : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt z (observerJacobian (yg t) (xHat t) *ᵥ z t + w t) (Set.Icc a b) t)
    (hq_lo : ∀ t ∈ Set.Icc a b, qMin ^ 2 ≤ (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr))
    (hq_hi : ∀ t ∈ Set.Icc a b, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2)
    (hω_hi : ∀ t ∈ Set.Icc a b,
      (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2)
    (hq_var : ∀ t ∈ Set.Icc a b,
      ((xHat t ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ⬝ᵥ
        ((xHat t ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ≤ (qMin / 2) ^ 2) :
    0 < ucoC1 (b - a) qMin qMax ωMax ∧
      0 < ucoC2 (b - a) qMin qMax ∧
      z b ⬝ᵥ z b ≤
        ucoC1 (b - a) qMin qMax ωMax *
          (∫ t in a..b, (observerOutputMatrix *ᵥ z t) ⬝ᵥ (observerOutputMatrix *ᵥ z t)) +
        ucoC2 (b - a) qMin qMax * (∫ t in a..b, w t ⬝ᵥ w t) := by
  let δ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  have hqMax0 : 0 ≤ qMax := hqMin.le.trans hqMax
  have hC1 : 0 < ucoC1 δ qMin qMax ωMax := by dsimp [ucoC1]; positivity
  have hC2 : 0 < ucoC2 δ qMin qMax := by dsimp [ucoC2]; positivity
  refine ⟨hC1, hC2, ?_⟩
  let zb : ℝ → Fin 3 → ℝ := fun s => z s ∘ Sum.inl
  let zq : ℝ → Fin 4 → ℝ := fun s => z s ∘ Sum.inr
  let wb : ℝ → Fin 3 → ℝ := fun s => w s ∘ Sum.inl
  let wq : ℝ → Fin 4 → ℝ := fun s => w s ∘ Sum.inr
  let qHat : ℝ → Fin 4 → ℝ := fun s => xHat s ∘ Sum.inr
  let ωHat : ℝ → Fin 3 → ℝ := fun s => yg s - xHat s ∘ Sum.inl
  have hz_cont : ContinuousOn z (Set.Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hzb_cont : ContinuousOn zb (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i; exact continuousOn_vecEntry hz_cont (Sum.inl i)
  have hzq_cont : ContinuousOn zq (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i; exact continuousOn_vecEntry hz_cont (Sum.inr i)
  have hwb_cont : ContinuousOn wb (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i; exact continuousOn_vecEntry hw (Sum.inl i)
  have hwq_cont : ContinuousOn wq (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i; exact continuousOn_vecEntry hw (Sum.inr i)
  have hqHat_cont : ContinuousOn qHat (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i; exact continuousOn_vecEntry hxHat (Sum.inr i)
  have hωHat_cont : ContinuousOn ωHat (Set.Icc a b) := by
    rw [continuousOn_pi]; intro i
    exact (continuousOn_vecEntry hyg i).sub (continuousOn_vecEntry hxHat (Sum.inl i))
  have hzb_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt zb (wb s) (Set.Icc a b) s := fun s hs => by
    rw [hasDerivWithinAt_pi]; intro i
    refine ((ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)).hasFDerivAt.comp_hasDerivWithinAt
      s (hz s hs)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, wb]
  have hzq_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt zq
        (-quatKinMat (qHat s) *ᵥ zb s + omegaQuatMat (ωHat s) *ᵥ zq s + wq s) (Set.Icc a b) s :=
    fun s hs => by
      rw [hasDerivWithinAt_pi]; intro i
      refine ((ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)).hasFDerivAt.comp_hasDerivWithinAt
        s (hz s hs)).congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, zb, zq, wq, qHat, ωHat]
  have hzb_bnd := uco_bump_zb_bound hab hqMin hqMax hωMax hqHat_cont hωHat_cont
    hzb_cont hzq_cont hwb_cont hwq_cont hzb_deriv hzq_deriv
    (hq_lo b ⟨hab.le, le_rfl⟩) hq_hi hω_hi hq_var
  have hzq_bnd := uco_zq_bound hab hqMax0 hqHat_cont hzb_cont hzq_cont hwb_cont hwq_cont
    hzb_deriv hzq_deriv hq_hi
  have hIw_eq : (∫ s in a..b, wb s ⬝ᵥ wb s) + (∫ s in a..b, wq s ⬝ᵥ wq s) =
      ∫ t in a..b, w t ⬝ᵥ w t := by
    have h1 : IntervalIntegrable (fun s => wb s ⬝ᵥ wb s) MeasureTheory.volume a b := by
      rw [← Set.uIcc_of_le hab.le] at hwb_cont
      exact (continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hwb_cont i).mul
          (continuousOn_vecEntry hwb_cont i)).intervalIntegrable
    have h2 : IntervalIntegrable (fun s => wq s ⬝ᵥ wq s) MeasureTheory.volume a b := by
      rw [← Set.uIcc_of_le hab.le] at hwq_cont
      exact (continuousOn_finsetSum _ fun i _ =>
        (continuousOn_vecEntry hwq_cont i).mul
          (continuousOn_vecEntry hwq_cont i)).intervalIntegrable
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [dotProduct, Fintype.sum_sum_type, wb, wq]
  have hIy_eq : (∫ t in a..b, (observerOutputMatrix *ᵥ z t) ⬝ᵥ (observerOutputMatrix *ᵥ z t)) =
      ∫ s in a..b, zq s ⬝ᵥ zq s := by simp [zq]
  have hzbq : z b ⬝ᵥ z b = zb b ⬝ᵥ zb b + zq b ⬝ᵥ zq b := by
    simp [dotProduct, Fintype.sum_sum_type, zb, zq]
  have hzb_scaled := mul_le_mul_of_nonneg_left hzb_bnd
    (show 0 ≤ 1 + (b - a) * (qMax ^ 2 / 2) by positivity)
  rw [hzbq, hIy_eq, ← hIw_eq]
  dsimp [ucoC1, ucoC2, δ] at hzb_scaled hzq_bnd ⊢
  let Iy' := ∫ s in a..b, zq s ⬝ᵥ zq s
  let Iw' := (∫ s in a..b, wb s ⬝ᵥ wb s) + ∫ s in a..b, wq s ⬝ᵥ wq s
  let C_by := (8 * ((b - a) ^ 3 + (b - a) ^ 5 * ωMax ^ 2 / 64)) /
    ((b - a) ^ 6 * qMin ^ 2 / 360)
  let C_bw := (8 * ((b - a) ^ 7 * qMax ^ 2 / 120 + (b - a) ^ 5 / 16)) /
    ((b - a) ^ 6 * qMin ^ 2 / 360)
  have hstep1 : zb b ⬝ᵥ zb b + zq b ⬝ᵥ zq b ≤
      (1 + (b - a) * (qMax ^ 2 / 2)) * (zb b ⬝ᵥ zb b) +
        (1 / (b - a) + 2) * Iy' + ((b - a) ^ 2 * (qMax ^ 2 / 2) + 1) * Iw' := by
    linarith [hzq_bnd]
  have hstep2 : (1 + (b - a) * (qMax ^ 2 / 2)) * (zb b ⬝ᵥ zb b) ≤
      (1 + (b - a) * (qMax ^ 2 / 2)) * (C_by * Iy' + C_bw * Iw') := hzb_scaled
  calc zb b ⬝ᵥ zb b + zq b ⬝ᵥ zq b
      ≤ (1 + (b - a) * (qMax ^ 2 / 2)) * (C_by * Iy' + C_bw * Iw') +
          (1 / (b - a) + 2) * Iy' + ((b - a) ^ 2 * (qMax ^ 2 / 2) + 1) * Iw' := by
          linarith [hstep1, hstep2]
    _ = (C_by + 1 / (b - a) + 2 + (b - a) * (qMax ^ 2 / 2) * C_by) * Iy' +
          (C_bw + (b - a) * (qMax ^ 2 / 2) * C_bw +
            (b - a) ^ 2 * (qMax ^ 2 / 2) + 1) * Iw' := by ring

/-- **Appendix A.1(a) UCO reconstructability estimate**: for any window length $\delta > 0$ and
bounds $0 < q_{\min} \le q_{\max}$, $\omega_{\max} \ge 0$, there exist uniform positive constants
$C_1, C_2 > 0$ depending only on $(\delta, q_{\min}, q_{\max}, \omega_{\max})$ such that on every
interval $[a, b]$ with $b - a = \delta$ where $\|\hat{q}(t)\|_2 \in [q_{\min}, q_{\max}]$,
$\|y_g(t) - \hat{\bar{b}}_g(t)\|_2 \le \omega_{\max}$, and
$\|\hat{q}(t) - \hat{q}(b)\|_2 \le q_{\min}/2$, every trajectory $z$ of
$\dot{z} = A(\hat{x}, t) z + w$ satisfies
$\|z(b)\|_2^2 \le C_1 \int_a^b \|H z(t)\|_2^2\,dt + C_2 \int_a^b \|w(t)\|_2^2\,dt$. -/
theorem uco_gramian_lower_bound {δ qMin qMax ωMax : ℝ}
    (hδ : 0 < δ) (hqMin : 0 < qMin) (hqMax : qMin ≤ qMax) (hωMax : 0 ≤ ωMax) :
    ∃ C1 > 0, ∃ C2 > 0,
      ∀ {a b : ℝ} {yg : ℝ → Fin 3 → ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
        {w z : ℝ → Fin 3 ⊕ Fin 4 → ℝ},
        b - a = δ →
        ContinuousOn yg (Set.Icc a b) →
        ContinuousOn xHat (Set.Icc a b) →
        ContinuousOn w (Set.Icc a b) →
        (∀ t ∈ Set.Icc a b,
          HasDerivWithinAt z (observerJacobian (yg t) (xHat t) *ᵥ z t + w t) (Set.Icc a b) t) →
        (∀ t ∈ Set.Icc a b, qMin ^ 2 ≤ (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr)) →
        (∀ t ∈ Set.Icc a b, (xHat t ∘ Sum.inr) ⬝ᵥ (xHat t ∘ Sum.inr) ≤ qMax ^ 2) →
        (∀ t ∈ Set.Icc a b,
          (yg t - xHat t ∘ Sum.inl) ⬝ᵥ (yg t - xHat t ∘ Sum.inl) ≤ ωMax ^ 2) →
        (∀ t ∈ Set.Icc a b,
          ((xHat t ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ⬝ᵥ
            ((xHat t ∘ Sum.inr) - (xHat b ∘ Sum.inr)) ≤ (qMin / 2) ^ 2) →
        z b ⬝ᵥ z b ≤
          C1 * (∫ t in a..b, (observerOutputMatrix *ᵥ z t) ⬝ᵥ (observerOutputMatrix *ᵥ z t)) +
          C2 * (∫ t in a..b, w t ⬝ᵥ w t) := by
  have hqMax0 : 0 ≤ qMax := hqMin.le.trans hqMax
  refine ⟨ucoC1 δ qMin qMax ωMax, by dsimp [ucoC1]; positivity,
    ucoC2 δ qMin qMax, by dsimp [ucoC2]; positivity, ?_⟩
  intro a b yg xHat w z hba hyg hxHat hw hz hq_lo hq_hi hω_hi hq_var
  have hab : a < b := by linarith
  simpa [hba] using (uco_gramian_lower_bound_explicit hab hqMin hqMax hωMax hyg hxHat hw hz
    hq_lo hq_hi hω_hi hq_var).2.2


end

end Papers.arxiv_2302_06265

end
