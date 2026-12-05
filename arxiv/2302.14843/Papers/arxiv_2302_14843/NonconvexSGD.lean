module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2302_14843.CondSubgaussianMartingale

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Non-Convex Stochastic Gradient Descent: High-Probability Convergence

This module formalizes Section 4.1 (`sec:sgd`) and the corresponding appendix proofs of
`arXiv:2302.14843`, establishing high-probability convergence guarantees for non-convex
Stochastic Gradient Descent (`alg:sgd`) on an `L`-smooth objective over a real Hilbert space
under conditionally sub-Gaussian noise.

## Main declarations

- `Papers.arxiv_2302_14843.sgd_smooth_quad_bound`: quadratic descent upper bound
  (`eq:smoothness`).
- `Papers.arxiv_2302_14843.sgd_basic_inequality`: one-step stochastic descent inequality
  (`lem:sgd-basic-inequality`).
- `Papers.arxiv_2302_14843.sgd_moment_inequality`: backward-inductive conditional MGF bound
  (`thm:sgd-moment-inequality`).
- `Papers.arxiv_2302_14843.sgd_general_guarantee`: general high-probability weighted gradient
  bound (`cor:sgd-general-guarantee`).
- `Papers.arxiv_2302_14843.sgd_convergence_const_step`,
  `Papers.arxiv_2302_14843.sgd_convergence_decay_step`,
  `Papers.arxiv_2302_14843.sgd_convergence`: high-probability convergence rates for constant
  and `1 / (L √t)` step sizes (`thm:sgd-convergence`, parts (1) and (2)).
- `Papers.arxiv_2302_14843.sgd_convergence_rademacher_witness`: non-vacuity witness on a
  quadratic objective with Rademacher noise.

## Source correspondence

- `nonconvex.tex:21-28` (`eq:smoothness`): `sgd_smooth_quad_bound`.
- `nonconvex.tex:84-90`, `appendix.tex:743-757` (`lem:sgd-basic-inequality`):
  `sgd_basic_inequality`.
- `nonconvex.tex:106-113`, `appendix.tex:759-786` (`thm:sgd-moment-inequality`):
  `sgd_moment_inequality`.
- `nonconvex.tex:116-125`, `appendix.tex:788-808` (`cor:sgd-general-guarantee`):
  `sgd_general_guarantee`.
- `nonconvex.tex:46-62`, `appendix.tex:810-865` (`thm:sgd-convergence`):
  `sgd_convergence_const_step`, `sgd_convergence_decay_step`, `sgd_convergence`.

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### Smoothness and One-Step Descent Inequalities -/

section DeterministicSGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Any map satisfying a norm-Lipschitz inequality `‖g x - g y‖ ≤ L * ‖x - y‖` is continuous. -/
private lemma continuous_of_norm_sub_le {L : ℝ} {g : H → H}
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) : Continuous g := by
  by_cases hL0 : 0 ≤ L
  · let K : NNReal := ⟨L, hL0⟩
    have hlip : LipschitzWith K g :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact hL x y
    exact hlip.continuous
  · push Not at hL0
    have : Subsingleton H := ⟨fun x y ↦ by
      by_contra hne
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hle := hL x y
      have hneg : L * ‖x - y‖ < 0 := mul_neg_of_neg_of_pos hL0 hpos
      linarith [norm_nonneg (g x - g y)]⟩
    exact continuous_of_discreteTopology

/-- **Smoothness quadratic upper bound** (`eq:smoothness` in `nonconvex.tex:26-28`): if `f` has
gradient `gradf` satisfying `‖gradf x - gradf y‖ ≤ L * ‖x - y‖`, then for all `x, y ∈ H`,
`f y - f x ≤ ⟪gradf x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem sgd_smooth_quad_bound {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf' : ∀ x, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hL : ∀ x y, ‖gradf x - gradf y‖ ≤ L * ‖x - y‖) (x y : H) :
    f y - f x ≤ ⟪gradf x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  have hdesc := le_add_fderiv_add_div_two (s := Set.univ) convex_univ
    (f := f) (f' := fun z ↦ innerSL ℝ (gradf z))
    (fun z _ ↦ (hf' z).hasFDerivWithinAt)
    (fun u _ v _ ↦ by
      have hsub : innerSL ℝ (gradf u) - innerSL ℝ (gradf v) =
          innerSL ℝ (gradf u - gradf v) := by
        ext w; simp
      rw [hsub, innerSL_apply_norm]
      exact hL u v)
    (Set.mem_univ y) (Set.mem_univ x)
  rw [innerSL_apply_apply] at hdesc
  linarith

/-- **Lemma `lem:sgd-basic-inequality`** (`nonconvex.tex:84-90`, `appendix.tex:743-757`):
for one SGD step `x_next = x - η • hn` with noise `ξ = hn - gradf x` and optimality gaps
`Δ = f x - fStar`, `Δ_next = f x_next - fStar`,
`η (1 - L η / 2) ‖gradf x‖ ^ 2 + Δ_next - Δ ≤ (L η ^ 2 - η) ⟪gradf x, ξ⟫ + (L η ^ 2 / 2) ‖ξ‖ ^ 2`.
-/
theorem sgd_basic_inequality {L : ℝ} {f : H → ℝ} {gradf : H → H}
    (hf' : ∀ x, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hL : ∀ x y, ‖gradf x - gradf y‖ ≤ L * ‖x - y‖)
    {x x_next hn : H} {η fStar : ℝ}
    (hstep : x_next = x - η • hn) :
    let ξ : H := hn - gradf x
    let Δ : ℝ := f x - fStar
    let Δ_next : ℝ := f x_next - fStar
    η * (1 - L * η / 2) * ‖gradf x‖ ^ 2 + Δ_next - Δ ≤
      (L * η ^ 2 - η) * ⟪gradf x, ξ⟫_ℝ + L * η ^ 2 / 2 * ‖ξ‖ ^ 2 := by
  intro ξ Δ Δ_next
  have hsmooth := sgd_smooth_quad_bound hf' hL x x_next
  have hdiff : x_next - x = -(η • hn) := by rw [hstep]; abel
  have hhn : hn = ξ + gradf x := by dsimp [ξ]; abel
  have hinner : ⟪gradf x, x_next - x⟫_ℝ = -η * ‖gradf x‖ ^ 2 - η * ⟪gradf x, ξ⟫_ℝ := by
    rw [hdiff, inner_neg_right, inner_smul_right, hhn, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖x_next - x‖ ^ 2 =
      η ^ 2 * (‖ξ‖ ^ 2 + ‖gradf x‖ ^ 2 + 2 * ⟪gradf x, ξ⟫_ℝ) := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hhn,
      norm_add_sq_real, real_inner_comm]
    ring
  have hgap : Δ_next - Δ = f x_next - f x := by dsimp [Δ, Δ_next]; ring
  rw [hinner, hnorm] at hsmooth
  linarith

/-- Summation-by-parts identity for weighted gap differences over `Finset.Icc 1 T` (`1 ≤ T`). -/
private lemma sum_Icc_mul_gap_sub {T : ℕ} (hT : 1 ≤ T) (w Δ : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, w t * (Δ (t + 1) - Δ t) =
      w T * Δ (T + 1) - w 1 * Δ 1 - ∑ t ∈ Finset.Icc 2 T, (w t - w (t - 1)) * Δ t := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp; ring
  | succ k hk ih =>
    have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hIcc2 : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Harmonic sum bound `∑ t ∈ Icc 1 T, (1 / t) ≤ 1 + log T` for `1 ≤ T`, derived from
`Optimization.sum_inv_succ_le_log`. -/
private lemma sum_Icc_inv_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  have hsplit : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hshift : ∑ t ∈ Finset.Icc 2 T, (1 : ℝ) / (t : ℝ) =
      ∑ s ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / ((s : ℝ) + 1) := by
    refine Finset.sum_nbij (fun t ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro s hs
      have hs' : 1 ≤ s ∧ s ≤ T - 1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hs)
      exact ⟨s + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Nat.add_sub_cancel s 1⟩
    · intro t ht
      have ht' : 2 ≤ t ∧ t ≤ T := Finset.mem_Icc.mp ht
      have hcast : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        ring
      rw [hcast]
  rw [hshift]
  have hlog := Optimization.sum_inv_succ_le_log (T - 1)
  have hcastT : (((T - 1 : ℕ) : ℝ) + 1) = (T : ℝ) := by
    rw [Nat.cast_sub hT, Nat.cast_one]; ring
  rw [hcastT] at hlog
  simp only [Nat.cast_one, div_one]
  linarith

end DeterministicSGD

/-! ### Conditional MGF Bound and High-Probability Guarantees -/

section ProbabilisticSGD

variable {Ω H : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [StandardBorelSpace Ω] [CompleteSpace H] in
/-- Inductive measurability of SGD iterates: if `x 1` is `ℱ 1`-measurable and each `hn t`
(`1 ≤ t ≤ T`) is `ℱ (t + 1)`-measurable, then `x t` is `ℱ t`-measurable for all
`1 ≤ t ≤ T + 1`. -/
private lemma stronglyMeasurable_sgd_iter (ℱ : Filtration ℕ m0) (T : ℕ)
    {x hn : ℕ → Ω → H} {η : ℕ → ℝ}
    (hx1 : StronglyMeasurable[ℱ 1] (x 1))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω, x (t + 1) ω = x t ω - η t • hn t ω) :
    ∀ t ∈ Finset.Icc 1 (T + 1), StronglyMeasurable[ℱ t] (x t) := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, htT⟩ := ht
  induction t, ht1 using Nat.le_induction with
  | base => exact hx1
  | succ k hk ih =>
    have hk_mem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk, by omega⟩
    have hx_k : StronglyMeasurable[ℱ k] (x k) := ih (by omega)
    have hfun : x (k + 1) = fun ω ↦ x k ω - η k • hn k ω := by
      ext ω; exact hstep k hk_mem ω
    rw [hfun]
    exact (hx_k.mono (ℱ.mono (Nat.le_succ k))).sub ((hhnm k hk_mem).const_smul (η k))

/-- **Theorem `thm:sgd-moment-inequality`** (`nonconvex.tex:106-113`, `appendix.tex:759-786`):
for non-convex SGD on an `L`-smooth objective under conditionally `σ`-sub-Gaussian zero-mean
gradient noise, if `0 ≤ w t` and `0 ≤ w t * η t ^ 2 * L ≤ 1 / (2 * σ ^ 2)` for `1 ≤ t ≤ T`, then
for every `1 ≤ t ≤ T + 1`, `exp (S_t)` is `P`-integrable and
`P[exp (S_t) | ℱ t] ≤ᵐ[P] exp (3 * σ ^ 2 * ∑ s ∈ Icc t T, w s * η s ^ 2 * L / 2)`. -/
theorem sgd_moment_inequality [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    {L σ fStar : ℝ} {f : H → ℝ} {gradf : H → H}
    {x hn : ℕ → Ω → H} {η w : ℕ → ℝ}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hx1 : StronglyMeasurable[ℱ 1] (x 1))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω, x (t + 1) ω = x t ω - η t • hn t ω)
    (hmean : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hw_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hcond_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t * η t ^ 2 * L)
    (hcond_le : ∀ t ∈ Finset.Icc 1 T, w t * η t ^ 2 * L ≤ 1 / (2 * σ ^ 2)) :
    let Δ : ℕ → Ω → ℝ := fun t ω ↦ f (x t ω) - fStar
    let C : ℕ → Ω → ℝ := fun t ω ↦
      η t * (1 - L * η t / 2) * ‖gradf (x t ω)‖ ^ 2 + Δ (t + 1) ω - Δ t ω
    let v : ℕ → ℝ := fun t ↦ 3 * σ ^ 2 * w t ^ 2 * η t ^ 2 * (η t * L - 1) ^ 2
    let Z : ℕ → Ω → ℝ := fun t ω ↦ w t * C t ω - v t * ‖gradf (x t ω)‖ ^ 2
    ∀ t ∈ Finset.Icc 1 (T + 1),
      Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω)) P ∧
        P[fun ω ↦ Real.exp (∑ i ∈ Finset.Icc t T, Z i ω) | ℱ t] ≤ᵐ[P]
          fun _ ↦ Real.exp (3 * σ ^ 2 * ∑ s ∈ Finset.Icc t T, w s * η s ^ 2 * L / 2) := by
  intro Δ C v Z
  have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf' z).continuousAt
  have hcont_g : Continuous gradf := continuous_of_norm_sub_le hL
  have hxm : ∀ t ∈ Finset.Icc 1 (T + 1), StronglyMeasurable[ℱ t] (x t) :=
    stronglyMeasurable_sgd_iter ℱ T hx1 hhnm hstep
  have hZm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Z t) := by
    intro t ht
    have ht_le : t ∈ Finset.Icc 1 (T + 1) := by
      rw [Finset.mem_Icc] at ht ⊢; omega
    have ht1_le : t + 1 ∈ Finset.Icc 1 (T + 1) := by
      rw [Finset.mem_Icc] at ht ⊢; omega
    have hxt : StronglyMeasurable[ℱ (t + 1)] (x t) :=
      (hxm t ht_le).mono (ℱ.mono (Nat.le_succ t))
    have hxt1 : StronglyMeasurable[ℱ (t + 1)] (x (t + 1)) := hxm (t + 1) ht1_le
    have hgt : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ gradf (x t ω)) :=
      hcont_g.comp_stronglyMeasurable hxt
    have hΔt : StronglyMeasurable[ℱ (t + 1)] (Δ t) :=
      (hcont_f.comp_stronglyMeasurable hxt).sub stronglyMeasurable_const
    have hΔt1 : StronglyMeasurable[ℱ (t + 1)] (Δ (t + 1)) :=
      (hcont_f.comp_stronglyMeasurable hxt1).sub stronglyMeasurable_const
    have hCt : StronglyMeasurable[ℱ (t + 1)] (C t) :=
      (((hgt.norm.pow 2).const_mul (η t * (1 - L * η t / 2))).add hΔt1).sub hΔt
    exact (hCt.const_mul (w t)).sub ((hgt.norm.pow 2).const_mul (v t))
  let c : ℕ → ℝ := fun t ↦ 3 * σ ^ 2 * (w t * η t ^ 2 * L / 2)
  have hstep_mgf : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ Real.exp (Z t ω)) P ∧
        P[fun ω ↦ Real.exp (Z t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (c t) := by
    intro t ht
    have hσ_pos : 0 < σ := (hsg t ht).pos
    have ht_le : t ∈ Finset.Icc 1 (T + 1) := by
      rw [Finset.mem_Icc] at ht ⊢; omega
    have hxt : StronglyMeasurable[ℱ t] (x t) := hxm t ht_le
    have hgt : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x t ω)) :=
      hcont_g.comp_stronglyMeasurable hxt
    let ξt : Ω → H := fun ω ↦ hn t ω - gradf (x t ω)
    have hξm : AEStronglyMeasurable ξt P :=
      (((hhnm t ht).mono (ℱ.le (t + 1))).sub ((hgt.mono (ℱ.le t)))).aestronglyMeasurable
    let a : Ω → H := fun ω ↦ (w t * η t * (η t * L - 1)) • gradf (x t ω)
    have ha : StronglyMeasurable[ℱ t] a := hgt.const_smul _
    let b : ℝ := Real.sqrt (w t * η t ^ 2 * L / 2)
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hb_sq : b ^ 2 = w t * η t ^ 2 * L / 2 :=
      Real.sq_sqrt (div_nonneg (hcond_nn t ht) (by norm_num))
    have hb1 : b ≤ 1 / (2 * σ) := by
      have hsq : b ^ 2 ≤ (1 / (2 * σ)) ^ 2 := by
        rw [hb_sq]
        have hle := hcond_le t ht
        have hEq : (1 / (2 * σ)) ^ 2 = 1 / (2 * σ ^ 2) / 2 := by field_simp [hσ_pos.ne']
        rw [hEq]
        linarith
      have hpos : 0 ≤ 1 / (2 * σ) := by positivity
      nlinarith [sq_nonneg (b - 1 / (2 * σ))]
    let vt : Ω → ℝ := fun ω ↦ v t * ‖gradf (x t ω)‖ ^ 2
    have hvt : StronglyMeasurable[ℱ t] vt := (hgt.norm.pow 2).const_mul (v t)
    have hbound_eq : ∀ ω, 3 * (‖a ω‖ ^ 2 + b ^ 2) * σ ^ 2 - vt ω = c t := by
      intro ω
      dsimp only [a, vt, v, c]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb_sq]
      ring
    have hZ_le : Z t ≤ᵐ[P] fun ω ↦ ⟪a ω, ξt ω⟫_ℝ + b ^ 2 * ‖ξt ω‖ ^ 2 - vt ω := by
      refine ae_of_all _ fun ω ↦ ?_
      have hbasic := sgd_basic_inequality hf' hL (fStar := fStar) (hstep t ht ω)
      have hmul := mul_le_mul_of_nonneg_left hbasic (hw_nn t ht)
      dsimp only [Z, C, Δ, a, ξt, vt]
      rw [inner_smul_left, RCLike.conj_to_real, hb_sq]
      linarith
    have hres := condExp_exp_inner_le (ℱ.le t) hξm (hmean t ht) (hsg t ht)
      ha hb0 hb1 hvt (ae_of_all _ fun ω ↦ (hbound_eq ω).le)
      ((hZm t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable hZ_le
    refine ⟨hres.1, ?_⟩
    filter_upwards [hres.2] with ω hω
    simpa only [hbound_eq ω] using hω
  have hcomb := condExp_exp_sum_Icc_le ℱ T Z c hZm
    (fun t ht ↦ (hstep_mgf t ht).1) (fun t ht ↦ (hstep_mgf t ht).2)
  intro t ht
  have hsum_c : ∑ s ∈ Finset.Icc t T, c s =
      3 * σ ^ 2 * ∑ s ∈ Finset.Icc t T, w s * η s ^ 2 * L / 2 := by
    dsimp only [c]
    rw [← Finset.mul_sum]
  simpa only [hsum_c] using hcomb t ht

/-- **Corollary `cor:sgd-general-guarantee`** (`nonconvex.tex:116-125`, `appendix.tex:788-808`):
applying Markov's inequality to `sgd_moment_inequality` at `t = 1` and summing by parts over
`1 ≤ t ≤ T` yields the general weighted high-probability bound for non-convex SGD. -/
theorem sgd_general_guarantee [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {L σ fStar δ : ℝ} {f : H → ℝ} {gradf : H → H}
    {x hn : ℕ → Ω → H} {η w : ℕ → ℝ}
    (hδ : 0 < δ)
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hx1 : StronglyMeasurable[ℱ 1] (x 1))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω, x (t + 1) ω = x t ω - η t • hn t ω)
    (hmean : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P)
    (hw_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hcond_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t * η t ^ 2 * L)
    (hcond_le : ∀ t ∈ Finset.Icc 1 T, w t * η t ^ 2 * L ≤ 1 / (2 * σ ^ 2)) :
    let Δ : ℕ → Ω → ℝ := fun t ω ↦ f (x t ω) - fStar
    let v : ℕ → ℝ := fun t ↦ 3 * σ ^ 2 * w t ^ 2 * η t ^ 2 * (η t * L - 1) ^ 2
    1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.Icc 1 T,
        (w t * η t * (1 - η t * L / 2) - v t) * ‖gradf (x t ω)‖ ^ 2 +
        w T * Δ (T + 1) ω ≤
      w 1 * Δ 1 ω +
        (∑ t ∈ Finset.Icc 2 T, (w t - w (t - 1)) * Δ t ω +
          3 * σ ^ 2 * ∑ t ∈ Finset.Icc 1 T, w t * η t ^ 2 * L / 2) +
        Real.log (1 / δ)} := by
  intro Δ v
  let C : ℕ → Ω → ℝ := fun t ω ↦
    η t * (1 - L * η t / 2) * ‖gradf (x t ω)‖ ^ 2 + Δ (t + 1) ω - Δ t ω
  let Z : ℕ → Ω → ℝ := fun t ω ↦ w t * C t ω - v t * ‖gradf (x t ω)‖ ^ 2
  have hmom := sgd_moment_inequality ℱ T (fStar := fStar) hf' hL hx1 hhnm hstep hmean hsg
    hw_nn hcond_nn hcond_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 T⟩)
  have hint_S1 : Integrable (fun ω ↦ Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω)) P := hmom.1
  let B : ℝ := 3 * σ ^ 2 * ∑ s ∈ Finset.Icc 1 T, w s * η s ^ 2 * L / 2
  have hmgf_S1 : ∫ ω, Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω) ∂P ≤ Real.exp B := by
    calc
      ∫ ω, Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω) ∂P
          = ∫ ω, P[fun y ↦ Real.exp (∑ i ∈ Finset.Icc 1 T, Z i y) | ℱ 1] ω ∂P :=
            (integral_condExp (μ := P) (m := ℱ 1) (ℱ.le 1)).symm
      _ ≤ ∫ _ω, Real.exp B ∂P :=
            integral_mono_ae integrable_condExp (integrable_const _) hmom.2
      _ = Real.exp B := by
            rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_mul]
  let K : ℝ := B + Real.log (1 / δ)
  let bad : Set Ω := {ω | Real.exp K ≤ Real.exp (∑ i ∈ Finset.Icc 1 T, Z i ω)}
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hint_S1 (Real.exp K)
  have hbad_le : P.real bad ≤ δ := by
    have h1 : Real.exp K * P.real bad ≤ Real.exp B := hmarkov.trans hmgf_S1
    have hK_eq : Real.exp K = Real.exp B / δ := by
      dsimp [K]
      rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hδ), mul_one_div]
    rw [hK_eq, div_mul_eq_mul_div, div_le_iff₀ hδ] at h1
    exact le_of_mul_le_mul_left h1 (Real.exp_pos B)
  have hsub : badᶜ ⊆ {ω |
      ∑ t ∈ Finset.Icc 1 T,
        (w t * η t * (1 - η t * L / 2) - v t) * ‖gradf (x t ω)‖ ^ 2 +
        w T * Δ (T + 1) ω ≤
      w 1 * Δ 1 ω +
        (∑ t ∈ Finset.Icc 2 T, (w t - w (t - 1)) * Δ t ω + B) +
        Real.log (1 / δ)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, bad, Real.exp_lt_exp] at hω ⊢
    have hZ_sum : ∑ t ∈ Finset.Icc 1 T, Z t ω =
        ∑ t ∈ Finset.Icc 1 T,
          (w t * η t * (1 - η t * L / 2) - v t) * ‖gradf (x t ω)‖ ^ 2 +
        ∑ t ∈ Finset.Icc 1 T, w t * (Δ (t + 1) ω - Δ t ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [Z, C]
      ring
    have hsbp := sum_Icc_mul_gap_sub hT w (fun t ↦ Δ t ω)
    rw [hZ_sum, hsbp] at hω
    dsimp only [K] at hω
    linarith
  have hunion : (1 : ℝ) ≤ P.real bad + P.real badᶜ := by
    have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
    rw [← huniv, ← Set.union_compl_self bad]
    exact measureReal_union_le _ _
  exact (by linarith : 1 - δ ≤ P.real badᶜ).trans (measureReal_mono hsub)

/-- Elementary quadratic lower bound `1 - u / 2 - (u - 1) ^ 2 / 2 ≥ 1 / 2` for `0 ≤ u ≤ 1`. -/
private lemma one_sub_half_sub_half_sq_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 / 2 : ℝ) ≤ 1 - u / 2 - (1 / 2 : ℝ) * (u - 1) ^ 2 := by
  nlinarith

/-- **Theorem `thm:sgd-convergence`, part (1)** (`nonconvex.tex:46-55`, `appendix.tex:812-835`):
constant step size `η_t = min (1 / L) √(Δ₁ / (σ ^ 2 * L * T))`. -/
theorem sgd_convergence_const_step [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {L σ fStar δ : ℝ} (hL_pos : 0 < L) (hδ : 0 < δ)
    {f : H → ℝ} {gradf : H → H} {x₁ : H}
    {x hn : ℕ → Ω → H}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hfStar : ∀ z, fStar ≤ f z)
    (hx1 : ∀ ω, x 1 ω = x₁)
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω -
        min (1 / L) (Real.sqrt ((f x₁ - fStar) / (σ ^ 2 * L * T))) • hn t ω)
    (hmean : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    let Δ₁ : ℝ := f x₁ - fStar
    1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
        2 * Δ₁ * L / T + 5 * σ * Real.sqrt (Δ₁ * L / T) +
          12 * σ ^ 2 * Real.log (1 / δ) / T} := by
  intro Δ₁
  by_cases hδ1 : δ ≤ 1
  · have hσ_pos : 0 < σ := (hsg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hΔ₁_nn : 0 ≤ Δ₁ := sub_nonneg.mpr (hfStar x₁)
    let η : ℝ := min (1 / L) (Real.sqrt (Δ₁ / (σ ^ 2 * L * T)))
    by_cases hΔ₁_zero : Δ₁ = 0
    · have hfx1_eq : f x₁ = fStar := by dsimp [Δ₁] at hΔ₁_zero; linarith
      have hmin : IsLocalMin f x₁ :=
        Filter.Eventually.of_forall fun z ↦ by rw [hfx1_eq]; exact hfStar z
      have hderiv0 : innerSL ℝ (gradf x₁) = 0 := hmin.hasFDerivAt_eq_zero (hf' x₁)
      have hgx1 : gradf x₁ = 0 := by
        have h0 : ⟪gradf x₁, gradf x₁⟫_ℝ = 0 := by
          have h := congrArg (fun φ : StrongDual ℝ H ↦ φ (gradf x₁)) hderiv0
          simpa only [innerSL_apply_apply, zero_apply] using h
        exact inner_self_eq_zero.mp h0
      have hη0 : η = 0 := by
        dsimp [η]
        rw [hΔ₁_zero, zero_div, Real.sqrt_zero, min_eq_right (one_div_nonneg.mpr hL_pos.le)]
      have hx_const : ∀ t ∈ Finset.Icc 1 T, ∀ ω, x t ω = x₁ := by
        intro t ht ω
        rw [Finset.mem_Icc] at ht
        obtain ⟨ht1, htT⟩ := ht
        induction t, ht1 using Nat.le_induction with
        | base => exact hx1 ω
        | succ k hk ih =>
          have hst := hstep k (Finset.mem_Icc.mpr ⟨hk, by omega⟩) ω
          change x (k + 1) ω = x k ω - η • hn k ω at hst
          rw [hst, hη0, zero_smul, sub_zero, ih (by omega)]
      have huniv : {ω |
          (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
            2 * Δ₁ * L / T + 5 * σ * Real.sqrt (Δ₁ * L / T) +
              12 * σ ^ 2 * Real.log (1 / δ) / T} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hsum0 : ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          rw [hx_const t ht ω, hgx1, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        rw [hsum0, mul_zero, hΔ₁_zero]
        simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero, add_zero, zero_add]
        have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
        positivity
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    · have hΔ₁_pos : 0 < Δ₁ := lt_of_le_of_ne hΔ₁_nn (Ne.symm hΔ₁_zero)
      have hη_pos : 0 < η := lt_min (one_div_pos.mpr hL_pos) (Real.sqrt_pos.mpr (by positivity))
      have hηL_le : η * L ≤ 1 := by
        have h1 : η ≤ 1 / L := min_le_left _ _
        rwa [le_div_iff₀ hL_pos] at h1
      have hη_le_sqrt : η ≤ Real.sqrt (Δ₁ / (σ ^ 2 * L * T)) := min_le_right _ _
      let w : ℝ := 1 / (6 * σ ^ 2 * η)
      have hw_pos : 0 < w := by positivity
      have hwη : w * η = 1 / (6 * σ ^ 2) := by
        dsimp [w]; field_simp [hσ_pos.ne', hη_pos.ne']
      have hcond_le : w * η ^ 2 * L ≤ 1 / (2 * σ ^ 2) := by
        have heq : w * η ^ 2 * L = (η * L) / (6 * σ ^ 2) := by
          calc
            w * η ^ 2 * L = (w * η) * (η * L) := by ring
            _ = (1 / (6 * σ ^ 2)) * (η * L) := by rw [hwη]
            _ = (η * L) / (6 * σ ^ 2) := by ring
        rw [heq]
        calc
          (η * L) / (6 * σ ^ 2) ≤ 1 / (6 * σ ^ 2) := by gcongr
          _ ≤ 1 / (2 * σ ^ 2) := by gcongr; norm_num
      have hx1_sm : StronglyMeasurable[ℱ 1] (x 1) := by
        have heq : x 1 = fun _ ↦ x₁ := funext hx1
        rw [heq]; exact stronglyMeasurable_const
      have hgen := sgd_general_guarantee ℱ hT (L := L) (σ := σ) (fStar := fStar)
        (η := fun _ ↦ η) (w := fun _ ↦ w) hδ hf' hL hx1_sm hhnm hstep hmean hsg
        (fun _ _ ↦ hw_pos.le) (fun _ _ ↦ by positivity) (fun _ _ ↦ hcond_le)
      refine hgen.trans (measureReal_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcoeff : ∀ t ∈ Finset.Icc 1 T,
          w * η / 2 * ‖gradf (x t ω)‖ ^ 2 ≤
            (w * η * (1 - η * L / 2) -
              3 * σ ^ 2 * w ^ 2 * η ^ 2 * (η * L - 1) ^ 2) * ‖gradf (x t ω)‖ ^ 2 := by
        intro t _
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hfac : w * η * (1 - η * L / 2) - 3 * σ ^ 2 * w ^ 2 * η ^ 2 * (η * L - 1) ^ 2 =
            w * η * (1 - η * L / 2 - (1 / 2 : ℝ) * (η * L - 1) ^ 2) := by
          have h3 : 3 * σ ^ 2 * w * η = 1 / 2 := by
            rw [mul_assoc, hwη]; field_simp [hσ_pos.ne']; ring
          calc
            w * η * (1 - η * L / 2) - 3 * σ ^ 2 * w ^ 2 * η ^ 2 * (η * L - 1) ^ 2
                = w * η * (1 - η * L / 2 - (3 * σ ^ 2 * w * η) * (η * L - 1) ^ 2) := by ring
            _ = w * η * (1 - η * L / 2 - (1 / 2 : ℝ) * (η * L - 1) ^ 2) := by rw [h3]
        rw [hfac]
        have hq := one_sub_half_sub_half_sq_ge (mul_nonneg hη_pos.le hL_pos.le) hηL_le
        nlinarith [mul_pos hw_pos hη_pos]
      have hlhs : w * η / 2 * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
          ∑ t ∈ Finset.Icc 1 T,
            (w * η * (1 - η * L / 2) -
              3 * σ ^ 2 * w ^ 2 * η ^ 2 * (η * L - 1) ^ 2) * ‖gradf (x t ω)‖ ^ 2 +
            w * (f (x (T + 1) ω) - fStar) := by
        rw [Finset.mul_sum]
        have hsum := Finset.sum_le_sum hcoeff
        have hΔT1 : 0 ≤ w * (f (x (T + 1) ω) - fStar) :=
          mul_nonneg hw_pos.le (sub_nonneg.mpr (hfStar _))
        linarith
      have hdiff0 : ∑ t ∈ Finset.Icc 2 T, (w - w) * (f (x t ω) - fStar) = 0 := by simp
      have hsum_const : ∑ _t ∈ Finset.Icc 1 T, w * η ^ 2 * L / 2 =
          (T : ℝ) * (w * η ^ 2 * L / 2) := by
        simp [Nat.card_Icc]
      rw [hx1 ω, hdiff0, zero_add, hsum_const] at hω
      have hcomb : w * η / 2 * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
          w * Δ₁ + 3 * σ ^ 2 * ((T : ℝ) * (w * η ^ 2 * L / 2)) + Real.log (1 / δ) :=
        hlhs.trans hω
      have hdiv : ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
          2 * Δ₁ / η + 3 * σ ^ 2 * η * L * T + 12 * σ ^ 2 * Real.log (1 / δ) := by
        have hwη_pos : 0 < w * η / 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (mul_pos hw_pos hη_pos).le)
        have hleft : 2 / (w * η) * (w * η / 2 * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2) =
            ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 := by
          field_simp [hw_pos.ne', hη_pos.ne']
        have hright : 2 / (w * η) *
              (w * Δ₁ + 3 * σ ^ 2 * ((T : ℝ) * (w * η ^ 2 * L / 2)) + Real.log (1 / δ)) =
            2 * Δ₁ / η + 3 * σ ^ 2 * η * L * T + 12 * σ ^ 2 * Real.log (1 / δ) := by
          have h2wη : 2 / (w * η) = 12 * σ ^ 2 := by
            rw [hwη]; field_simp [hσ_pos.ne']; ring
          have h1 : 2 / (w * η) * (w * Δ₁) = 2 * Δ₁ / η := by
            field_simp [hw_pos.ne', hη_pos.ne']
          have h2 : 2 / (w * η) * (3 * σ ^ 2 * ((T : ℝ) * (w * η ^ 2 * L / 2))) =
              3 * σ ^ 2 * η * L * T := by
            field_simp [hw_pos.ne', hη_pos.ne']
          calc
            2 / (w * η) *
                (w * Δ₁ + 3 * σ ^ 2 * ((T : ℝ) * (w * η ^ 2 * L / 2)) + Real.log (1 / δ))
                = 2 / (w * η) * (w * Δ₁) +
                  2 / (w * η) * (3 * σ ^ 2 * ((T : ℝ) * (w * η ^ 2 * L / 2))) +
                  2 / (w * η) * Real.log (1 / δ) := by ring
            _ = 2 * Δ₁ / η + 3 * σ ^ 2 * η * L * T + 12 * σ ^ 2 * Real.log (1 / δ) := by
              rw [h1, h2, h2wη]
        linarith
      have hdivT : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
          2 * Δ₁ / (η * T) + 3 * σ ^ 2 * η * L + 12 * σ ^ 2 * Real.log (1 / δ) / T := by
        have h := mul_le_mul_of_nonneg_left hdiv (one_div_nonneg.mpr hT_pos.le)
        refine h.trans_eq ?_
        field_simp [hT_pos.ne', hη_pos.ne']
      have hterm2 : 3 * σ ^ 2 * η * L ≤ 3 * σ * Real.sqrt (Δ₁ * L / T) := by
        have h1 := mul_le_mul_of_nonneg_left hη_le_sqrt (by positivity : 0 ≤ 3 * σ ^ 2 * L)
        have hsq_eq : 3 * σ ^ 2 * L * Real.sqrt (Δ₁ / (σ ^ 2 * L * T)) =
            3 * σ * Real.sqrt (Δ₁ * L / T) := by
          have hsqrt_pos : 0 < σ * L := mul_pos hσ_pos hL_pos
          have heq : (σ * L) ^ 2 * (Δ₁ / (σ ^ 2 * L * T)) = Δ₁ * L / T := by
            field_simp [hσ_pos.ne', hL_pos.ne', hT_pos.ne']
          calc
            3 * σ ^ 2 * L * Real.sqrt (Δ₁ / (σ ^ 2 * L * T))
                = 3 * σ * ((σ * L) * Real.sqrt (Δ₁ / (σ ^ 2 * L * T))) := by ring
            _ = 3 * σ * Real.sqrt ((σ * L) ^ 2 * (Δ₁ / (σ ^ 2 * L * T))) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsqrt_pos.le]
            _ = 3 * σ * Real.sqrt (Δ₁ * L / T) := by rw [heq]
        linarith
      have hterm1 : 2 * Δ₁ / (η * T) ≤
          2 * Δ₁ * L / T + 2 * σ * Real.sqrt (Δ₁ * L / T) := by
        by_cases hcase : 1 / L ≤ Real.sqrt (Δ₁ / (σ ^ 2 * L * T))
        · have hη_eq : η = 1 / L := min_eq_left hcase
          rw [hη_eq]
          have h1 : 2 * Δ₁ / (1 / L * T) = 2 * Δ₁ * L / T := by
            field_simp [hL_pos.ne', hT_pos.ne']
          rw [h1]
          have hnn : 0 ≤ 2 * σ * Real.sqrt (Δ₁ * L / T) := by positivity
          linarith
        · push Not at hcase
          have hη_eq : η = Real.sqrt (Δ₁ / (σ ^ 2 * L * T)) := min_eq_right hcase.le
          rw [hη_eq]
          have hsqrt_pos : 0 < Real.sqrt (Δ₁ / (σ ^ 2 * L * T)) :=
            Real.sqrt_pos.mpr (by positivity)
          have h2 : 2 * Δ₁ / (Real.sqrt (Δ₁ / (σ ^ 2 * L * T)) * T) =
              2 * σ * Real.sqrt (Δ₁ * L / T) := by
            rw [div_eq_iff (mul_pos hsqrt_pos hT_pos).ne']
            have hmul_sq : Real.sqrt (Δ₁ * L / T) * Real.sqrt (Δ₁ / (σ ^ 2 * L * T)) =
                Δ₁ / (σ * T) := by
              rw [← Real.sqrt_mul (by positivity)]
              have heq : Δ₁ * L / T * (Δ₁ / (σ ^ 2 * L * T)) = (Δ₁ / (σ * T)) ^ 2 := by
                field_simp [hσ_pos.ne', hL_pos.ne', hT_pos.ne']
              rw [heq, Real.sqrt_sq (by positivity)]
            calc
              2 * Δ₁ = 2 * σ * (Δ₁ / (σ * T)) * T := by field_simp [hσ_pos.ne', hT_pos.ne']
              _ = 2 * σ * (Real.sqrt (Δ₁ * L / T) * Real.sqrt (Δ₁ / (σ ^ 2 * L * T))) * T := by
                rw [hmul_sq]
              _ = 2 * σ * Real.sqrt (Δ₁ * L / T) *
                    (Real.sqrt (Δ₁ / (σ ^ 2 * L * T)) * T) := by ring
          rw [h2]
          have hnn : 0 ≤ 2 * Δ₁ * L / T := by positivity
          linarith
      linarith
  · push Not at hδ1
    exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg

/-- **Theorem `thm:sgd-convergence`, part (2)** (`nonconvex.tex:57-60`, `appendix.tex:837-865`):
diminishing step size `η_t = 1 / (L * √t)`. -/
theorem sgd_convergence_decay_step [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {L σ fStar δ : ℝ} (hL_pos : 0 < L) (hδ : 0 < δ)
    {f : H → ℝ} {gradf : H → H} {x₁ : H}
    {x hn : ℕ → Ω → H}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hfStar : ∀ z, fStar ≤ f z)
    (hx1 : ∀ ω, x 1 ω = x₁)
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (1 / (L * Real.sqrt (t : ℝ))) • hn t ω)
    (hmean : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    let Δ₁ : ℝ := f x₁ - fStar
    1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
        (2 * Δ₁ * L + 3 * σ ^ 2 * (1 + Real.log (T : ℝ)) +
          12 * σ ^ 2 * Real.log (1 / δ)) / Real.sqrt (T : ℝ)} := by
  intro Δ₁
  have hσ_pos : 0 < σ := (hsg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let η : ℕ → ℝ := fun t ↦ 1 / (L * Real.sqrt (t : ℝ))
  let w : ℝ := L / (6 * σ ^ 2)
  have hw_pos : 0 < w := by positivity
  have hcond_le : ∀ t ∈ Finset.Icc 1 T, w * η t ^ 2 * L ≤ 1 / (2 * σ ^ 2) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_ge1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht.1
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hEq : w * η t ^ 2 * L = 1 / (6 * σ ^ 2 * t) := by
      dsimp [w, η]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ht_pos.le]
      field_simp [hL_pos.ne', hσ_pos.ne', ht_pos.ne']
    rw [hEq]
    calc
      1 / (6 * σ ^ 2 * (t : ℝ)) ≤ 1 / (6 * σ ^ 2 * 1) := by gcongr
      _ ≤ 1 / (2 * σ ^ 2) := by rw [mul_one]; gcongr; norm_num
  have hx1_sm : StronglyMeasurable[ℱ 1] (x 1) := by
    have heq : x 1 = fun _ ↦ x₁ := funext hx1
    rw [heq]; exact stronglyMeasurable_const
  have hgen := sgd_general_guarantee ℱ hT (L := L) (σ := σ) (fStar := fStar)
    (η := η) (w := fun _ ↦ w) hδ hf' hL hx1_sm hhnm hstep hmean hsg
    (fun _ _ ↦ hw_pos.le) (fun t _ ↦ by dsimp [w, η]; positivity) hcond_le
  refine hgen.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hcoeff : ∀ t ∈ Finset.Icc 1 T,
      1 / (12 * σ ^ 2 * Real.sqrt (T : ℝ)) * ‖gradf (x t ω)‖ ^ 2 ≤
        (w * η t * (1 - η t * L / 2) -
          3 * σ ^ 2 * w ^ 2 * η t ^ 2 * (η t * L - 1) ^ 2) * ‖gradf (x t ω)‖ ^ 2 := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_ge1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht.1
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hst_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hst_ge1 : 1 ≤ Real.sqrt (t : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht_ge1
    have hst_le : Real.sqrt (t : ℝ) ≤ Real.sqrt (T : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr ht.2)
    have hwηt : w * η t = 1 / (6 * σ ^ 2 * Real.sqrt (t : ℝ)) := by
      dsimp [w, η]; field_simp [hL_pos.ne', hσ_pos.ne', hst_pos.ne']
    have hηtL : η t * L = 1 / Real.sqrt (t : ℝ) := by
      dsimp [η]; field_simp [hL_pos.ne', hst_pos.ne']
    have hηtL_le1 : η t * L ≤ 1 := by
      rw [hηtL]; exact (div_le_one hst_pos).mpr hst_ge1
    have hηtL_nn : 0 ≤ η t * L := by rw [hηtL]; positivity
    have h3wη : 3 * σ ^ 2 * w * η t ≤ 1 / 2 := by
      rw [mul_assoc, hwηt]
      have h1 : 3 * σ ^ 2 * (1 / (6 * σ ^ 2 * Real.sqrt (t : ℝ))) =
          1 / (2 * Real.sqrt (t : ℝ)) := by
        field_simp [hσ_pos.ne', hst_pos.ne']; ring
      rw [h1]
      calc
        1 / (2 * Real.sqrt (t : ℝ)) ≤ 1 / (2 * 1) := by gcongr
        _ = 1 / 2 := by norm_num
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : w * η t * (1 - η t * L / 2) -
          3 * σ ^ 2 * w ^ 2 * η t ^ 2 * (η t * L - 1) ^ 2 =
        w * η t * (1 - η t * L / 2 - (3 * σ ^ 2 * w * η t) * (η t * L - 1) ^ 2) := by ring
    have h2 : (1 / 2 : ℝ) ≤ 1 - η t * L / 2 - (3 * σ ^ 2 * w * η t) * (η t * L - 1) ^ 2 := by
      have hq := one_sub_half_sub_half_sq_ge hηtL_nn hηtL_le1
      nlinarith [sq_nonneg (η t * L - 1)]
    have h3 : 1 / (12 * σ ^ 2 * Real.sqrt (T : ℝ)) ≤ w * η t * (1 / 2) := by
      rw [hwηt]
      have heq : 1 / (6 * σ ^ 2 * Real.sqrt (t : ℝ)) * (1 / 2) =
          1 / (12 * σ ^ 2 * Real.sqrt (t : ℝ)) := by ring
      rw [heq]
      gcongr
    have hwηt_pos : 0 < w * η t := by rw [hwηt]; positivity
    nlinarith
  have hlhs : 1 / (12 * σ ^ 2 * Real.sqrt (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 T,
        (w * η t * (1 - η t * L / 2) -
          3 * σ ^ 2 * w ^ 2 * η t ^ 2 * (η t * L - 1) ^ 2) * ‖gradf (x t ω)‖ ^ 2 +
        w * (f (x (T + 1) ω) - fStar) := by
    rw [Finset.mul_sum]
    have hsum := Finset.sum_le_sum hcoeff
    have hΔT1 : 0 ≤ w * (f (x (T + 1) ω) - fStar) :=
      mul_nonneg hw_pos.le (sub_nonneg.mpr (hfStar _))
    linarith
  have hdiff0 : ∑ t ∈ Finset.Icc 2 T, (w - w) * (f (x t ω) - fStar) = 0 := by simp
  have hsum_rhs : 3 * σ ^ 2 * ∑ t ∈ Finset.Icc 1 T, w * η t ^ 2 * L / 2 ≤
      (1 / 4 : ℝ) * (1 + Real.log (T : ℝ)) := by
    have hterm : ∀ t ∈ Finset.Icc 1 T, w * η t ^ 2 * L / 2 =
        1 / (12 * σ ^ 2) * ((1 : ℝ) / (t : ℝ)) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht.1
      dsimp [w, η]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ht_pos.le]
      field_simp [hL_pos.ne', hσ_pos.ne', ht_pos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hfac : 3 * σ ^ 2 * (1 / (12 * σ ^ 2) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ)) =
        (1 / 4 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) := by
      field_simp [hσ_pos.ne']; ring
    rw [hfac]
    have hharm := sum_Icc_inv_le_one_add_log hT
    linarith
  rw [hx1 ω, hdiff0, zero_add] at hω
  have hcomb : 1 / (12 * σ ^ 2 * Real.sqrt (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
      w * Δ₁ + (1 / 4 : ℝ) * (1 + Real.log (T : ℝ)) + Real.log (1 / δ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (by positivity : 0 ≤ 12 * σ ^ 2 * Real.sqrt (T : ℝ) / (T : ℝ))
  have hleft : 12 * σ ^ 2 * Real.sqrt (T : ℝ) / (T : ℝ) *
        (1 / (12 * σ ^ 2 * Real.sqrt (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 := by
    field_simp [hσ_pos.ne', hsqrtT_pos.ne', hT_pos.ne']
  have hright : 12 * σ ^ 2 * Real.sqrt (T : ℝ) / (T : ℝ) *
        (w * Δ₁ + (1 / 4 : ℝ) * (1 + Real.log (T : ℝ)) + Real.log (1 / δ)) =
      (2 * Δ₁ * L + 3 * σ ^ 2 * (1 + Real.log (T : ℝ)) +
        12 * σ ^ 2 * Real.log (1 / δ)) / Real.sqrt (T : ℝ) := by
    have hfrac : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
      rw [div_eq_div_iff hT_pos.ne' hsqrtT_pos.ne', one_mul, Real.mul_self_sqrt hT_pos.le]
    have hcoeff_eq : 12 * σ ^ 2 * Real.sqrt (T : ℝ) / (T : ℝ) =
        12 * σ ^ 2 / Real.sqrt (T : ℝ) := by
      rw [mul_div_assoc, hfrac, mul_one_div]
    rw [hcoeff_eq]
    dsimp [w]
    field_simp [hσ_pos.ne', hsqrtT_pos.ne']
    ring
  linarith

/-- **Theorem `thm:sgd-convergence`** (`nonconvex.tex:46-62`): combined statement of parts (1)
and (2) for constant and `1 / (L √t)` step sizes. -/
theorem sgd_convergence [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {L σ fStar δ : ℝ} (hL_pos : 0 < L) (hδ : 0 < δ)
    {f : H → ℝ} {gradf : H → H} {x₁ : H}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hfStar : ∀ z, fStar ≤ f z)
    {x_const hn_const x_decay hn_decay : ℕ → Ω → H}
    (hx1_c : ∀ ω, x_const 1 ω = x₁)
    (hhnm_c : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn_const t))
    (hstep_c : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x_const (t + 1) ω = x_const t ω -
        min (1 / L) (Real.sqrt ((f x₁ - fStar) / (σ ^ 2 * L * T))) • hn_const t ω)
    (hmean_c : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn_const t ω - gradf (x_const t ω) | ℱ t] =ᵐ[P] 0)
    (hsg_c : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn_const t ω - gradf (x_const t ω)‖) σ (ℱ t) P)
    (hx1_d : ∀ ω, x_decay 1 ω = x₁)
    (hhnm_d : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn_decay t))
    (hstep_d : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x_decay (t + 1) ω = x_decay t ω - (1 / (L * Real.sqrt (t : ℝ))) • hn_decay t ω)
    (hmean_d : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn_decay t ω - gradf (x_decay t ω) | ℱ t] =ᵐ[P] 0)
    (hsg_d : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn_decay t ω - gradf (x_decay t ω)‖) σ (ℱ t) P) :
    let Δ₁ : ℝ := f x₁ - fStar
    (1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x_const t ω)‖ ^ 2 ≤
        2 * Δ₁ * L / T + 5 * σ * Real.sqrt (Δ₁ * L / T) +
          12 * σ ^ 2 * Real.log (1 / δ) / T}) ∧
    (1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x_decay t ω)‖ ^ 2 ≤
        (2 * Δ₁ * L + 3 * σ ^ 2 * (1 + Real.log (T : ℝ)) +
          12 * σ ^ 2 * Real.log (1 / δ)) / Real.sqrt (T : ℝ)}) :=
  ⟨sgd_convergence_const_step ℱ hT hL_pos hδ hf' hL hfStar hx1_c hhnm_c hstep_c hmean_c hsg_c,
   sgd_convergence_decay_step ℱ hT hL_pos hδ hf' hL hfStar hx1_d hhnm_d hstep_d hmean_d hsg_d⟩

end ProbabilisticSGD

/-! ### Non-Vacuity Witness on Quadratic Objective with Rademacher Noise -/

section NonVacuity

/-- Recursive scalar SGD iterate sequence for `f x = (L / 2) * x ^ 2` starting at `x 1 = x₁` with
step-size schedule `η` and additive Rademacher noise `rademacherNoise T σ t`. -/
private noncomputable def sgdQuadIter (T : ℕ) (L σ x₁ : ℝ) (η : ℕ → ℝ) :
    ℕ → (Fin T → Bool) → ℝ
  | 0, _ => x₁
  | 1, _ => x₁
  | t + 1, ω =>
      let prev := sgdQuadIter T L σ x₁ η t ω
      prev - η t * (L * prev + rademacherNoise T σ t ω)

private lemma sgdQuadIter_one (T : ℕ) (L σ x₁ : ℝ) (η : ℕ → ℝ) (ω : Fin T → Bool) :
    sgdQuadIter T L σ x₁ η 1 ω = x₁ := rfl

private lemma sgdQuadIter_succ (T : ℕ) (L σ x₁ : ℝ) (η : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Fin T → Bool) :
    sgdQuadIter T L σ x₁ η (t + 1) ω =
      sgdQuadIter T L σ x₁ η t ω -
        η t * (L * sgdQuadIter T L σ x₁ η t ω + rademacherNoise T σ t ω) := by
  cases t with
  | zero => omega
  | succ k => rfl

private lemma stronglyMeasurable_sgdQuadIter (T : ℕ) (L σ x₁ : ℝ) (η : ℕ → ℝ) :
    ∀ t ∈ Finset.Icc 1 (T + 1),
      StronglyMeasurable[rademacherFiltration T t] (sgdQuadIter T L σ x₁ η t) := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, htT⟩ := ht
  induction t, ht1 using Nat.le_induction with
  | base =>
    have heq : sgdQuadIter T L σ x₁ η 1 = fun _ ↦ x₁ := funext (sgdQuadIter_one T L σ x₁ η)
    rw [heq]; exact stronglyMeasurable_const
  | succ k hk ih =>
    have hk_mem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk, by omega⟩
    have hprev : StronglyMeasurable[rademacherFiltration T (k + 1)]
        (sgdQuadIter T L σ x₁ η k) :=
      (ih (by omega)).mono ((rademacherFiltration T).mono (Nat.le_succ k))
    have hnoise := stronglyMeasurable_rademacherNoise T σ hk_mem
    have heq : sgdQuadIter T L σ x₁ η (k + 1) =
        fun ω ↦ sgdQuadIter T L σ x₁ η k ω -
          η k * (L * sgdQuadIter T L σ x₁ η k ω + rademacherNoise T σ k ω) :=
      funext (sgdQuadIter_succ T L σ x₁ η hk)
    rw [heq]
    exact hprev.sub (((hprev.const_mul L).add hnoise).const_mul (η k))

/-- Non-vacuity witness for `sgd_convergence`: on `H = ℝ` with `f x = (L / 2) * x ^ 2`,
`gradf x = L * x`, `fStar = 0`, `x₁ = 1`, and `rademacherProdMeasure T`, every hypothesis of both
parts of `sgd_convergence` is jointly satisfied for any `1 ≤ T`, `0 < L`, `0 < σ`, `0 < δ`. -/
theorem sgd_convergence_rademacher_witness {T : ℕ} (hT : 1 ≤ T)
    {L σ δ : ℝ} (hL_pos : 0 < L) (hσ_pos : 0 < σ) (hδ : 0 < δ) :
    let f : ℝ → ℝ := fun z ↦ (L / 2) * z ^ 2
    let gradf : ℝ → ℝ := fun z ↦ L * z
    let Δ₁ : ℝ := f 1 - 0
    ∃ (x_c hn_c x_d hn_d : ℕ → (Fin T → Bool) → ℝ),
      (∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      (∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖) ∧
      (∀ z, (0 : ℝ) ≤ f z) ∧
      (∀ ω, x_c 1 ω = 1) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω,
        x_c (t + 1) ω = x_c t ω -
          min (1 / L) (Real.sqrt (Δ₁ / (σ ^ 2 * L * T))) • hn_c t ω) ∧
      (∀ ω, x_d 1 ω = 1) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω,
        x_d (t + 1) ω = x_d t ω - (1 / (L * Real.sqrt (t : ℝ))) • hn_d t ω) ∧
      (1 - δ ≤ (rademacherProdMeasure T).real {ω |
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x_c t ω)‖ ^ 2 ≤
          2 * Δ₁ * L / T + 5 * σ * Real.sqrt (Δ₁ * L / T) +
            12 * σ ^ 2 * Real.log (1 / δ) / T}) ∧
      (1 - δ ≤ (rademacherProdMeasure T).real {ω |
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x_d t ω)‖ ^ 2 ≤
          (2 * Δ₁ * L + 3 * σ ^ 2 * (1 + Real.log (T : ℝ)) +
            12 * σ ^ 2 * Real.log (1 / δ)) / Real.sqrt (T : ℝ)}) := by
  intro f gradf Δ₁
  let η_c : ℕ → ℝ := fun _ ↦ min (1 / L) (Real.sqrt (Δ₁ / (σ ^ 2 * L * T)))
  let η_d : ℕ → ℝ := fun t ↦ 1 / (L * Real.sqrt (t : ℝ))
  let x_c := sgdQuadIter T L σ 1 η_c
  let x_d := sgdQuadIter T L σ 1 η_d
  let hn_c : ℕ → (Fin T → Bool) → ℝ := fun t ω ↦ gradf (x_c t ω) + rademacherNoise T σ t ω
  let hn_d : ℕ → (Fin T → Bool) → ℝ := fun t ω ↦ gradf (x_d t ω) + rademacherNoise T σ t ω
  have hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z := by
    intro z
    have hd : HasDerivAt f (L * z) z := by
      have h1 := ((hasDerivAt_pow 2 z).const_mul (L / 2))
      convert h1 using 1
      ring
    convert hd.hasFDerivAt using 1
    ext
    simp [gradf, innerSL_apply_apply]
  have hL_lip : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖ := by
    intro u v
    dsimp [gradf]
    rw [← mul_sub, abs_mul, abs_of_pos hL_pos]
  have hfStar : ∀ z, (0 : ℝ) ≤ f z := fun z ↦ by dsimp [f]; positivity
  have hhnm_c : ∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[rademacherFiltration T (t + 1)] (hn_c t) := by
    intro t ht
    have hxt := (stronglyMeasurable_sgdQuadIter T L σ 1 η_c t
      (by rw [Finset.mem_Icc] at ht ⊢; omega)).mono
      ((rademacherFiltration T).mono (Nat.le_succ t))
    exact (hxt.const_mul L).add (stronglyMeasurable_rademacherNoise T σ ht)
  have hhnm_d : ∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[rademacherFiltration T (t + 1)] (hn_d t) := by
    intro t ht
    have hxt := (stronglyMeasurable_sgdQuadIter T L σ 1 η_d t
      (by rw [Finset.mem_Icc] at ht ⊢; omega)).mono
      ((rademacherFiltration T).mono (Nat.le_succ t))
    exact (hxt.const_mul L).add (stronglyMeasurable_rademacherNoise T σ ht)
  have hstep_c : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x_c (t + 1) ω = x_c t ω - η_c t • hn_c t ω := fun t ht ω ↦ by
    simpa [x_c, hn_c, gradf, smul_eq_mul] using
      sgdQuadIter_succ T L σ 1 η_c (Finset.mem_Icc.mp ht).1 ω
  have hstep_d : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x_d (t + 1) ω = x_d t ω - η_d t • hn_d t ω := fun t ht ω ↦ by
    simpa [x_d, hn_d, gradf, smul_eq_mul] using
      sgdQuadIter_succ T L σ 1 η_d (Finset.mem_Icc.mp ht).1 ω
  have hmean_c : ∀ t ∈ Finset.Icc 1 T,
      (rademacherProdMeasure T)[fun ω ↦ hn_c t ω - gradf (x_c t ω) |
        rademacherFiltration T t] =ᵐ[rademacherProdMeasure T] 0 := by
    intro t ht
    simpa [hn_c] using (isCondSubgaussian_rademacherNoise hσ_pos ht).2
  have hsg_c : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn_c t ω - gradf (x_c t ω)‖) σ
        (rademacherFiltration T t) (rademacherProdMeasure T) := by
    intro t ht
    have h := (isCondSubgaussian_rademacherNoise hσ_pos ht).1
    simpa only [hn_c, add_sub_cancel_left, isCondSubgaussian_iff, Real.norm_eq_abs,
      sq_abs] using h
  have hmean_d : ∀ t ∈ Finset.Icc 1 T,
      (rademacherProdMeasure T)[fun ω ↦ hn_d t ω - gradf (x_d t ω) |
        rademacherFiltration T t] =ᵐ[rademacherProdMeasure T] 0 := by
    intro t ht
    simpa [hn_d] using (isCondSubgaussian_rademacherNoise hσ_pos ht).2
  have hsg_d : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn_d t ω - gradf (x_d t ω)‖) σ
        (rademacherFiltration T t) (rademacherProdMeasure T) := by
    intro t ht
    have h := (isCondSubgaussian_rademacherNoise hσ_pos ht).1
    simpa only [hn_d, add_sub_cancel_left, isCondSubgaussian_iff, Real.norm_eq_abs,
      sq_abs] using h
  have hres := sgd_convergence (rademacherFiltration T) hT hL_pos hδ hf' hL_lip hfStar
    (sgdQuadIter_one T L σ 1 η_c) hhnm_c hstep_c hmean_c hsg_c
    (sgdQuadIter_one T L σ 1 η_d) hhnm_d hstep_d hmean_d hsg_d
  exact ⟨x_c, hn_c, x_d, hn_d, hf', hL_lip, hfStar, sgdQuadIter_one T L σ 1 η_c, hstep_c,
    sgdQuadIter_one T L σ 1 η_d, hstep_d, hres.1, hres.2⟩

end NonVacuity

end Papers.arxiv_2302_14843
