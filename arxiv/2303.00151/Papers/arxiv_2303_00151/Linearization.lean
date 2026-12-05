module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00151.GreenKernels
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Global Topological Linearization under Exponential Trichotomy

This module formalizes the global $C^0$ linearization theorem of Pan, Pinto, and Xia for
non-autonomous differential equations `x'(t) = A(t) x(t) + f(t, x(t))` on Banach spaces under
bounded globally Lipschitz perturbations (`3 β γ α⁻¹ < 1`, Theorem 3.1), together with the
exponential dichotomy specialization (Remark 3.1), scalar Example 5.1, and shared Green-integral
and closed-subset fixed-point helpers.

## Main declarations

* `Papers.arxiv_2303_00151.norm_integral_trichotomyGreen_le`,
  `Papers.arxiv_2303_00151.decomp_projections_eq`,
  `Papers.arxiv_2303_00151.integral_decompGreen_eq_trichotomyGreen_of_split`,
  `Papers.arxiv_2303_00151.norm_integral_decompGreen_le_of_integrable_bound`,
  `Papers.arxiv_2303_00151.eq_of_csSup_norm_sub_le`,
  `Papers.arxiv_2303_00151.fixedPoint_mem_of_isClosed`: shared Green integral estimates,
  projection splittings, and fixed-point invariance lemmas.
* `Papers.arxiv_2303_00151.trichotomyOp`,
  `Papers.arxiv_2303_00151.trichotomyOp_apply`,
  `Papers.arxiv_2303_00151.contractingWith_trichotomyOp`,
  `Papers.arxiv_2303_00151.trichotomyFixedPoint`,
  `Papers.arxiv_2303_00151.trichotomyFixedPoint_eq_fixedPoint`,
  `Papers.arxiv_2303_00151.trichotomyFixedPoint_apply`,
  `Papers.arxiv_2303_00151.norm_trichotomyFixedPoint_le`,
  `Papers.arxiv_2303_00151.trichotomyFixedPoint_zero_eq`,
  `Papers.arxiv_2303_00151.trichotomyConjH`,
  `Papers.arxiv_2303_00151.trichotomyConjL`,
  `Papers.arxiv_2303_00151.isEquivalentFunctionPair_trichotomyConj`,
  `Papers.arxiv_2303_00151.areTopologicallyConjugated_of_isExpTrichotomyWith`,
  `Papers.arxiv_2303_00151.areTopologicallyConjugated_of_hasExpTrichotomy`: global topological
  linearization for bounded, globally Lipschitz nonlinearities (Theorem 3.1).
* `Papers.arxiv_2303_00151.areTopologicallyConjugated_of_isExpDichotomyWith`,
  `Papers.arxiv_2303_00151.areTopologicallyConjugated_of_hasExpDichotomy`: specialization from
  exponential trichotomy to exponential dichotomy (Remark 3.1).
* `Papers.arxiv_2303_00151.continuous_negTanhGen`,
  `Papers.arxiv_2303_00151.areTopologicallyConjugated_negTanh_sin_sin`: scalar linearization
  example `x' = -tanh(t) x + δ sin(t) sin(x)` (Example 5.1).

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* Theorem 3.1: `trichotomyOp`, `trichotomyFixedPoint`,
  `trichotomyFixedPoint_apply`, `norm_trichotomyFixedPoint_le`, `trichotomyFixedPoint_zero_eq`,
  `trichotomyConjH`, `trichotomyConjL`, `isEquivalentFunctionPair_trichotomyConj`,
  `areTopologicallyConjugated_of_isExpTrichotomyWith`,
  `areTopologicallyConjugated_of_hasExpTrichotomy`.
* Remark 3.1: `areTopologicallyConjugated_of_isExpDichotomyWith`,
  `areTopologicallyConjugated_of_hasExpDichotomy`.
* Example 5.1:
  `areTopologicallyConjugated_negTanh_sin_sin`.

## Formalization Notes

None in Theorem 3.1, Remark 3.1, and Example 5.1 formalized in this module
(note that `\label{thm2.6}` corresponds to Definition 2.1 with `ℋ` and `ℒ` mapped to
`trichotomyConjL` and `trichotomyConjH` respectively).
-/

public section

open Filter Function MeasureTheory Set BoundedContinuousFunction
open scoped Topology Interval NNReal

namespace Papers.arxiv_2303_00151

/-! ### 1. Shared Integral and Contraction Estimates -/

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Uniform norm bound on the whole-line Green integral for continuous bounded `g`. -/
theorem norm_integral_trichotomyGreen_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α M : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α) {g : ℝ → X} (hg_cont : Continuous g)
    (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ M) (t : ℝ) :
    ‖∫ s : ℝ, trichotomyGreen U P Q t s (g s)‖ ≤ (2 * β * α⁻¹) * M := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hα : 0 < α := hT.2.2.2.2.1
  have hint_maj : Integrable (fun s : ℝ ↦ (β * Real.exp (-α * |t - s|)) * M) volume :=
    ((integrable_exp_neg_mul_abs hα t).const_mul β).mul_const M
  calc ‖∫ s : ℝ, trichotomyGreen U P Q t s (g s)‖
    _ ≤ ∫ s : ℝ, ‖trichotomyGreen U P Q t s (g s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (β * Real.exp (-α * |t - s|)) * M := by
        refine integral_mono
          (integrable_trichotomyGreen_apply_of_bounded hA hT hg_cont ⟨M, hg_bdd⟩ t).norm
          hint_maj fun s ↦ ?_
        calc ‖trichotomyGreen U P Q t s (g s)‖
          _ ≤ ‖trichotomyGreen U P Q t s‖ * ‖g s‖ :=
              (trichotomyGreen U P Q t s).le_opNorm (g s)
          _ ≤ (β * Real.exp (-α * |t - s|)) * M :=
              mul_le_mul (norm_trichotomyGreen_le hT t s) (hg_bdd s) (norm_nonneg _)
                (by positivity)
    _ = (∫ s : ℝ, β * Real.exp (-α * |t - s|)) * M := integral_mul_const _ _
    _ = (2 * β * α⁻¹) * M := by rw [integral_exp_neg_mul_abs hα β t]

omit [CompleteSpace X] in
/-- Algebraic identification of decomposed projections `P₁, P₂₃, P₄` with `1 - Q`, `P * Q`, and
`1 - P` under `P₁ + P₂₃ = P`, `P₂₃ + P₄ = Q`, and `P₁ + P₂₃ + P₄ = 1`. -/
theorem decomp_projections_eq {A : ℝ → X →L[ℝ] X} {U : ℝ → X ≃L[ℝ] X}
    {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1) :
    P₁ = 1 - Q ∧ P₂₃ = P * Q ∧ P₄ = 1 - P := by
  have hP₄ : P₄ = 1 - P := eq_sub_of_add_eq' (by rw [← hP_eq, hsum_eq])
  have hP₁ : P₁ = 1 - Q := eq_sub_of_add_eq (by rw [← hQ_eq, ← add_assoc, hsum_eq])
  have hP₂₃ : P₂₃ = P * Q := by
    have h1 : (1 - Q) + P₂₃ = P := by rwa [← hP₁]
    have h2 : P + Q - P * Q = 1 := hT.2.2.2.2.2.2.1
    calc P₂₃ = P - (1 - Q) := eq_sub_of_add_eq' h1
      _ = P + Q - 1 := by abel
      _ = P * Q := by rw [← h2]; abel
  exact ⟨hP₁, hP₂₃, hP₄⟩

omit [CompleteSpace X] in
/-- Whole-line Bochner integral equivalence between `decompGreen` and `trichotomyGreen` under any
valid trichotomy projection decomposition. -/
theorem integral_decompGreen_eq_trichotomyGreen_of_split {A : ℝ → X →L[ℝ] X}
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (g : ℝ → X) (t : ℝ) :
    (∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g s)) =
      ∫ s : ℝ, trichotomyGreen U P Q t s (g s) := by
  rcases decomp_projections_eq hT hP_eq hQ_eq hsum_eq with ⟨rfl, rfl, rfl⟩
  exact integral_decompGreen_eq_integral_trichotomyGreen U hT.2.2.2.2.2.2.1 g t

/-- Norm bound on the whole-line decomposed Green integral for an $L^1$-dominated integrand. -/
theorem norm_integral_decompGreen_le_of_integrable_bound {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X}
    {β α κ₁ κ₂ : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {g : ℝ → X} (hg_cont : Continuous g) {ϕ : ℝ → ℝ} (hϕ : Integrable ϕ volume)
    (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ ϕ s) (t : ℝ) :
    ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g s)‖ ≤
      (β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, ϕ s := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hK_nn : 0 ≤ β + 2 * κ₁ + 2 * κ₂ := by linarith
  rcases decomp_projections_eq hT hP_eq hQ_eq hsum_eq with ⟨hP₁, hP₂₃, hP₄⟩
  have hae : (fun s : ℝ ↦ decompGreen U P₁ P₂₃ P₄ t s (g s)) =ᶠ[ae volume]
      fun s : ℝ ↦ trichotomyGreen U P Q t s (g s) := by
    rw [hP₁, hP₂₃, hP₄]
    exact (decompGreen_ae_eq_trichotomyGreen U hT.2.2.2.2.2.2.1 t).mono fun s hs ↦
      congrArg (· (g s)) hs
  have hint_g : Integrable (fun s : ℝ ↦ decompGreen U P₁ P₂₃ P₄ t s (g s)) volume :=
    (integrable_trichotomyGreen_apply_of_integrable_bound hA hT hg_cont ⟨ϕ, hϕ, hg_bdd⟩ t).congr
      hae.symm
  calc ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (g s)‖
    _ ≤ ∫ s : ℝ, ‖decompGreen U P₁ P₂₃ P₄ t s (g s)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (β + 2 * κ₁ + 2 * κ₂) * ϕ s := by
        refine integral_mono hint_g.norm (hϕ.const_mul _) fun s ↦ ?_
        calc ‖decompGreen U P₁ P₂₃ P₄ t s (g s)‖
          _ ≤ ‖decompGreen U P₁ P₂₃ P₄ t s‖ * ‖g s‖ :=
              (decompGreen U P₁ P₂₃ P₄ t s).le_opNorm (g s)
          _ ≤ (β + 2 * κ₁ + 2 * κ₂) * ϕ s :=
              mul_le_mul (norm_decompGreen_le hT hP_eq hQ_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ t s)
                (hg_bdd s) (norm_nonneg _) hK_nn
    _ = (β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, ϕ s := integral_const_mul _ _

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Uniform contraction uniqueness lemma: bounded whole-line maps satisfying `‖u t - v t‖ ≤ ρ M`
with `ρ < 1` and `M = sup_s ‖u s - v s‖` coincide everywhere. -/
theorem eq_of_csSup_norm_sub_le {u v : ℝ → X} {C ρ : ℝ}
    (huv_bdd : ∀ t : ℝ, ‖u t - v t‖ ≤ C) (hρ : ρ < 1)
    (hstep : ∀ t : ℝ, ‖u t - v t‖ ≤ ρ * sSup (Set.range fun s : ℝ ↦ ‖u s - v s‖)) :
    ∀ t : ℝ, u t = v t := by
  let S : Set ℝ := Set.range fun s : ℝ ↦ ‖u s - v s‖
  let M : ℝ := sSup S
  have hne : S.Nonempty := ⟨‖u 0 - v 0‖, 0, rfl⟩
  have hbdd : BddAbove S := ⟨C, by rintro _ ⟨s, rfl⟩; exact huv_bdd s⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0 - v 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hM_le : M ≤ ρ * M := csSup_le hne (by rintro _ ⟨t, rfl⟩; exact hstep t)
  have hM_zero : M = 0 := le_antisymm (by nlinarith) hM_nn
  intro t
  have ht_le : ‖u t - v t‖ ≤ 0 := hM_zero ▸ le_csSup hbdd ⟨t, rfl⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht_le)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
/-- Closed invariant-subset invariance for Banach fixed points: if `S` is closed, `x₀ ∈ S`, and
`T` maps `S` into `S`, then `hT.fixedPoint T ∈ S`. -/
theorem fixedPoint_mem_of_isClosed {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {K : ℝ≥0} {T : α → α} (hT : ContractingWith K T) {S : Set α}
    (hS_closed : IsClosed S) (x₀ : α) (hx₀ : x₀ ∈ S) (hS_inv : MapsTo T S S) :
    hT.fixedPoint T ∈ S := by
  have hiter : ∀ n : ℕ, T^[n] x₀ ∈ S := fun n ↦ by
    induction n with
    | zero => simpa using hx₀
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hS_inv ih
  exact hS_closed.mem_of_tendsto (hT.tendsto_iterate_fixedPoint x₀) (Eventually.of_forall hiter)

end Helpers

/-! ### 2. Global Linearization for Bounded Lipschitz Perturbations (Theorem 3.1) -/

section BoundedLinearization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuous_trichotomyOp_fun {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (w : (ℝ × X) →ᵇ X) :
    Continuous (fun p : ℝ × X ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s
      (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2)))) := by
  have hflow : Continuous (fun q : ℝ × (ℝ × X) ↦ linearFlow A q.1 q.2.1 q.2.2) :=
    (continuous_linearFlow hA).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))
  have harg : Continuous (fun q : ℝ × (ℝ × X) ↦
      linearFlow A q.1 q.2.1 q.2.2 + w (q.1, linearFlow A q.1 q.2.1 q.2.2)) :=
    hflow.add (w.continuous.comp (continuous_fst.prodMk hflow))
  have hF : Continuous (fun q : ℝ × (ℝ × X) ↦
      f q.1 (linearFlow A q.1 q.2.1 q.2.2 + w (q.1, linearFlow A q.1 q.2.1 q.2.2))) :=
    hf.comp (continuous_fst.prodMk harg)
  exact continuous_integral_trichotomyGreen_of_bounded hA hT
    (fun t η ↦ (hF.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
      (continuous_const (y := (t, η))))).aestronglyMeasurable)
    (fun s t₀ η₀ ↦ (hF.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousAt)
    (fun s t η ↦ hf_bdd s _)

/-- Green integral operator `w ↦ ((t, η) ↦ ∫ s, G(t, s) f(s, y(s, t, η) + w(s, y(s, t, η))))`
on `(ℝ × X) →ᵇ X` in Theorem 3.1. -/
noncomputable def trichotomyOp {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (w : (ℝ × X) →ᵇ X) : (ℝ × X) →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℝ × X ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s
      (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2))))
    (continuous_trichotomyOp_fun hA hT hf hf_bdd w)
    (3 * β * μ * α⁻¹)
    (fun ⟨t, η⟩ ↦ by
      have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
      have hα : 0 < α := hT.2.2.2.2.1
      have hμ : 0 ≤ μ := (norm_nonneg (f 0 0)).trans (hf_bdd 0 0)
      have hflow_s : Continuous (fun s : ℝ ↦ linearFlow A s t η) :=
        (continuous_linearFlow hA).comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
          (continuous_const (y := (t, η))))
      have hg_cont : Continuous (fun s : ℝ ↦
          f s (linearFlow A s t η + w (s, linearFlow A s t η))) :=
        hf.comp (continuous_id.prodMk (hflow_s.add (w.continuous.comp
          (continuous_id.prodMk hflow_s))))
      calc ‖∫ s : ℝ, trichotomyGreen U P Q t s
              (f s (linearFlow A s t η + w (s, linearFlow A s t η)))‖
        _ ≤ (2 * β * α⁻¹) * μ :=
            norm_integral_trichotomyGreen_le hA hT hg_cont (fun s ↦ hf_bdd s _) t
        _ ≤ 3 * β * μ * α⁻¹ := by
            have : 0 ≤ β * μ * α⁻¹ := by positivity
            linarith)

/-- Pointwise evaluation formula for `trichotomyOp`. -/
@[simp]
theorem trichotomyOp_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (w : (ℝ × X) →ᵇ X) (p : ℝ × X) :
    trichotomyOp hA hT hf hf_bdd w p =
      ∫ s : ℝ, trichotomyGreen U P Q p.1 s
        (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2))) := by
  simp only [trichotomyOp, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Contraction property of `trichotomyOp` on `(ℝ × X) →ᵇ X` when `3 β γ α⁻¹ < 1`. -/
theorem contractingWith_trichotomyOp {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) :
    ContractingWith ⟨3 * β * max γ 0 * α⁻¹, by
      have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
      have hα : 0 < α := hT.2.2.2.2.1
      positivity⟩ (trichotomyOp hA hT hf hf_bdd) := by
  have hβ : 0 < β := by linarith [hT.2.2.2.1]
  have hα : 0 < α := hT.2.2.2.2.1
  set γ' : ℝ := max γ 0
  have hγ' : 0 ≤ γ' := le_max_right γ 0
  have hK_lt : 3 * β * γ' * α⁻¹ < 1 := by
    rcases le_total γ 0 with hγ | hγ
    · simp only [γ', max_eq_right hγ]; norm_num
    · simpa only [γ', max_eq_left hγ] using hsmall
  refine ⟨NNReal.coe_lt_coe.mp hK_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  refine (BoundedContinuousFunction.dist_le
    (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr fun ⟨t, η⟩ ↦ ?_
  have hflow_s : Continuous (fun s : ℝ ↦ linearFlow A s t η) :=
    (continuous_linearFlow hA).comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
      (continuous_const (y := (t, η))))
  have hg_cont : ∀ w : (ℝ × X) →ᵇ X, Continuous (fun s : ℝ ↦
      f s (linearFlow A s t η + w (s, linearFlow A s t η))) := fun w ↦
    hf.comp (continuous_id.prodMk (hflow_s.add (w.continuous.comp
      (continuous_id.prodMk hflow_s))))
  have hint₁ := integrable_trichotomyGreen_apply_of_bounded hA hT (hg_cont w₁)
    ⟨μ, fun s ↦ hf_bdd s _⟩ t
  have hint₂ := integrable_trichotomyGreen_apply_of_bounded hA hT (hg_cont w₂)
    ⟨μ, fun s ↦ hf_bdd s _⟩ t
  have hsub_eq : trichotomyOp hA hT hf hf_bdd w₁ (t, η) - trichotomyOp hA hT hf hf_bdd w₂ (t, η) =
      ∫ s : ℝ, trichotomyGreen U P Q t s
        (f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
          f s (linearFlow A s t η + w₂ (s, linearFlow A s t η))) := by
    simp only [trichotomyOp, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    exact ((trichotomyGreen U P Q t s).map_sub _ _).symm
  rw [dist_eq_norm, hsub_eq]
  have hdiff_bdd : ∀ s : ℝ,
      ‖f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
        f s (linearFlow A s t η + w₂ (s, linearFlow A s t η))‖ ≤ γ' * dist w₁ w₂ := by
    intro s
    calc ‖f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
            f s (linearFlow A s t η + w₂ (s, linearFlow A s t η))‖
      _ ≤ γ * ‖(linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
              (linearFlow A s t η + w₂ (s, linearFlow A s t η))‖ := hf_lip s _ _
      _ = γ * ‖w₁ (s, linearFlow A s t η) - w₂ (s, linearFlow A s t η)‖ := by
          rw [add_sub_add_left_eq_sub]
      _ ≤ γ' * dist w₁ w₂ := by
          rw [← dist_eq_norm]
          exact mul_le_mul (le_max_left γ 0)
            (BoundedContinuousFunction.dist_coe_le_dist (s, linearFlow A s t η))
            dist_nonneg hγ'
  calc ‖∫ s : ℝ, trichotomyGreen U P Q t s
          (f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
            f s (linearFlow A s t η + w₂ (s, linearFlow A s t η)))‖
    _ ≤ (2 * β * α⁻¹) * (γ' * dist w₁ w₂) :=
        norm_integral_trichotomyGreen_le hA hT ((hg_cont w₁).sub (hg_cont w₂)) hdiff_bdd t
    _ ≤ (3 * β * γ' * α⁻¹) * dist w₁ w₂ := by
        have : 0 ≤ β * γ' * α⁻¹ * dist w₁ w₂ := by positivity
        linarith

/-- Unique fixed point `h : (ℝ × X) →ᵇ X` of the trichotomy Green integral contraction
`w ↦ ((t, η) ↦ ∫ s, G(t, s) f(s, y(s, t, η) + w(s, y(s, t, η))))` in Theorem 3.1. -/
noncomputable def trichotomyFixedPoint {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) : (ℝ × X) →ᵇ X :=
  ContractingWith.fixedPoint _
    (contractingWith_trichotomyOp hA hT hf hf_bdd hf_lip hsmall)

/-- Characterization of `trichotomyFixedPoint` as `ContractingWith.fixedPoint` of
`trichotomyOp`. -/
theorem trichotomyFixedPoint_eq_fixedPoint {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) :
    trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall =
      (contractingWith_trichotomyOp hA hT hf hf_bdd hf_lip hsmall).fixedPoint
        (trichotomyOp hA hT hf hf_bdd) := by
  rfl

/-- Integral fixed-point identity satisfied by `trichotomyFixedPoint`. -/
theorem trichotomyFixedPoint_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) (t : ℝ) (η : X) :
    trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, η) =
      ∫ s : ℝ, trichotomyGreen U P Q t s
        (f s (linearFlow A s t η +
          trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (s, linearFlow A s t η))) := by
  have hfix := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_trichotomyOp hA hT hf hf_bdd hf_lip hsmall)
  have happ := DFunLike.congr_fun hfix (t, η)
  simpa only [trichotomyFixedPoint, trichotomyOp,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup] using happ.symm

/-- Uniform bound `‖trichotomyFixedPoint ... (t, η)‖ ≤ 3 * β * μ * α⁻¹`. -/
theorem norm_trichotomyFixedPoint_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) (t : ℝ) (η : X) :
    ‖trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, η)‖ ≤ 3 * β * μ * α⁻¹ := by
  have hfix := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_trichotomyOp hA hT hf hf_bdd hf_lip hsmall)
  have happ := DFunLike.congr_fun hfix (t, η)
  rw [← show trichotomyOp hA hT hf hf_bdd
      (trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall) (t, η) =
      trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, η) from happ]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ (t, η)).trans
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by
      have hβ : 0 < β := by linarith [hT.2.2.2.1]
      have hα : 0 < α := hT.2.2.2.2.1
      have hμ : 0 ≤ μ := (norm_nonneg (f 0 0)).trans (hf_bdd 0 0)
      positivity) _)

/-- Interface matching at `t = 0` (Step 3 of Theorem 3.1): both half-line
branches of `trichotomyGreen` coincide at `t = 0`. -/
theorem trichotomyFixedPoint_zero_eq {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) (η : X) :
    trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (0, η) =
      (∫ s in Iic (0 : ℝ), ((U 0 : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X))
        (f s (linearFlow A s 0 η +
          trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (s, linearFlow A s 0 η)))) -
      ∫ s in Ioi (0 : ℝ), ((U 0 : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X))
        (f s (linearFlow A s 0 η +
          trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (s, linearFlow A s 0 η))) := by
  let h := trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall
  let g : ℝ → X := fun s ↦ f s (linearFlow A s 0 η + h (s, linearFlow A s 0 η))
  have hflow_s : Continuous (fun s : ℝ ↦ linearFlow A s 0 η) :=
    (continuous_linearFlow hA).comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
      (continuous_const (y := ((0 : ℝ), η))))
  have hg_cont : Continuous g :=
    hf.comp (continuous_id.prodMk (hflow_s.add (h.continuous.comp
      (continuous_id.prodMk hflow_s))))
  have hg_int := integrable_norm_mul_exp_of_bounded hT.2.2.2.2.1 hg_cont.aestronglyMeasurable
    (fun s ↦ hf_bdd s _)
  have hU0 : (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) = 1 := by ext; simp
  rw [trichotomyFixedPoint_apply hA hT hf hf_bdd hf_lip hsmall 0 η,
    integral_trichotomyGreen_eq_evol_add_intervalIntegral hA hT hg_cont hg_int 0,
    hU0, one_apply_eq_self, intervalIntegral.integral_same, add_zero]

/-- Forward conjugacy map `ℋ(t, y) = y + h(t, y)` carrying solutions of `y' = A(t) y` to
solutions of `x' = A(t) x + f(t, x)` in Theorem 3.1. -/
@[expose] noncomputable def trichotomyConjH {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) (t : ℝ) (y : X) : X :=
  y + trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, y)

lemma trichotomyConjH_def {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) (t : ℝ) (y : X) :
    trichotomyConjH hA hT hf hf_bdd hf_lip hsmall t y =
      y + trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, y) := rfl

@[simp]
lemma trichotomyConjH_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) (t : ℝ) (y : X) :
    trichotomyConjH hA hT hf hf_bdd hf_lip hsmall t y =
      y + trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall (t, y) := rfl

omit [CompleteSpace X] in
/-- Inverse conjugacy map `ℒ(t, x) = x - ∫ s, G(t, s) f(s, x(s, t, x))` carrying solutions of
`x' = A(t) x + f(t, x)` to solutions of `y' = A(t) y` in Theorem 3.1. -/
@[expose] noncomputable def trichotomyConjL (U : ℝ → X ≃L[ℝ] X) (P Q : X →L[ℝ] X)
    (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) : X :=
  x - ∫ s : ℝ, trichotomyGreen U P Q t s (f s (nonlinearFlow A f s t x))

omit [CompleteSpace X] in
lemma trichotomyConjL_def (U : ℝ → X ≃L[ℝ] X) (P Q : X →L[ℝ] X)
    (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) :
    trichotomyConjL U P Q A f t x =
      x - ∫ s : ℝ, trichotomyGreen U P Q t s (f s (nonlinearFlow A f s t x)) := rfl

omit [CompleteSpace X] in
@[simp]
lemma trichotomyConjL_apply (U : ℝ → X ≃L[ℝ] X) (P Q : X →L[ℝ] X)
    (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) :
    trichotomyConjL U P Q A f t x =
      x - ∫ s : ℝ, trichotomyGreen U P Q t s (f s (nonlinearFlow A f s t x)) := rfl

/-- `(trichotomyConjL, trichotomyConjH)` is an equivalent function pair between
`x' = A(t) x + f(t, x)` and `y' = A(t) y` under Theorem 3.1. -/
theorem isEquivalentFunctionPair_trichotomyConj {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) :
    IsEquivalentFunctionPair A f
      (trichotomyConjL U P Q A f)
      (trichotomyConjH hA hT hf hf_bdd hf_lip hsmall) := by
  have hβ : 0 < β := by linarith [hT.2.2.2.1]
  have hα : 0 < α := hT.2.2.2.2.1
  have hμ : 0 ≤ μ := (norm_nonneg (f 0 0)).trans (hf_bdd 0 0)
  let γ' : ℝ := max γ 0
  have hγ' : 0 ≤ γ' := le_max_right γ 0
  have hlip' : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ' * ‖x₁ - x₂‖ := fun t x₁ x₂ ↦
    (hf_lip t x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left γ 0) (norm_nonneg _))
  have hsmall' : 3 * β * γ' * α⁻¹ < 1 := by
    rcases le_total γ 0 with hγ | hγ
    · simp only [γ', max_eq_right hγ]; norm_num
    · simpa only [γ', max_eq_left hγ] using hsmall
  have hnl_cont := continuous_nonlinearFlow hA hf (locallyIntegrable_const γ')
    (fun _ ↦ hγ') hlip'
  let h := trichotomyFixedPoint hA hT hf hf_bdd hf_lip hsmall
  let H := trichotomyConjH hA hT hf hf_bdd hf_lip hsmall
  let L := trichotomyConjL U P Q A f
  have hH_cont : ∀ t : ℝ, Continuous (H t) := fun t ↦
    continuous_id.add (h.continuous.comp (continuous_const.prodMk continuous_id))
  have hL_cont : ∀ t : ℝ, Continuous (L t) := by
    intro t
    have hF : Continuous (fun q : ℝ × (ℝ × X) ↦
        f q.1 (nonlinearFlow A f q.1 q.2.1 q.2.2)) :=
      hf.comp (continuous_fst.prodMk (hnl_cont.comp
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))))
    have hint_cont : Continuous (fun p : ℝ × X ↦
        ∫ s : ℝ, trichotomyGreen U P Q p.1 s (f s (nonlinearFlow A f s p.1 p.2))) :=
      continuous_integral_trichotomyGreen_of_bounded hA hT
        (fun τ x ↦ (hF.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
          (continuous_const (y := (τ, x))))).aestronglyMeasurable)
        (fun s τ₀ x₀ ↦ (hF.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousAt)
        (fun s τ x ↦ hf_bdd s _)
    exact continuous_id.sub (hint_cont.comp (continuous_const.prodMk continuous_id))
  have hH_bdd : ∀ t : ℝ, ∀ x : X, ‖H t x - x‖ ≤ 3 * β * μ * α⁻¹ := fun t x ↦ by
    simpa only [H, trichotomyConjH_apply, add_sub_cancel_left] using
      norm_trichotomyFixedPoint_le hA hT hf hf_bdd hf_lip hsmall t x
  have hL_bdd : ∀ t : ℝ, ∀ y : X, ‖L t y - y‖ ≤ 3 * β * μ * α⁻¹ := by
    intro t y
    have hnl_s : Continuous (fun s : ℝ ↦ nonlinearFlow A f s t y) :=
      hnl_cont.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const (y := (t, y))))
    have hg_cont : Continuous (fun s : ℝ ↦ f s (nonlinearFlow A f s t y)) :=
      hf.comp (continuous_id.prodMk hnl_s)
    simp only [L, trichotomyConjL_apply, sub_sub_cancel_left, norm_neg]
    calc ‖∫ s : ℝ, trichotomyGreen U P Q t s (f s (nonlinearFlow A f s t y))‖
      _ ≤ (2 * β * α⁻¹) * μ :=
          norm_integral_trichotomyGreen_le hA hT hg_cont (fun s ↦ hf_bdd s _) t
      _ ≤ 3 * β * μ * α⁻¹ := by
          have : 0 ≤ β * μ * α⁻¹ := by positivity
          linarith
  have hH_sol : ∀ y : ℝ → X, IsLinearSol A y → IsNonlinearSol A f (fun t ↦ H t (y t)) := by
    intro y hy
    have hH_int : ∀ t : ℝ, H t (y t) =
        y t + ∫ s : ℝ, trichotomyGreen U P Q t s (f s (H s (y s))) := by
      intro t
      dsimp only [H]
      rw [trichotomyConjH_apply, trichotomyFixedPoint_apply]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hys : linearFlow A s t (y t) = y s := (eq_linearFlow_of_isLinearSol hA hy s t).symm
      rw [hys]; rfl
    let g : ℝ → X := fun s ↦ f s (H s (y s))
    have hg_cont : Continuous g := hf.comp (continuous_id.prodMk
      (hy.continuous.add (h.continuous.comp (continuous_id.prodMk hy.continuous))))
    intro t
    have hd_int := hasDerivAt_integral_trichotomyGreen_of_bounded hA hT hg_cont
      ⟨μ, fun s ↦ hf_bdd s _⟩ t
    have hsub_eq : (fun τ ↦ ∫ s : ℝ, trichotomyGreen U P Q τ s (g s)) =
        fun τ ↦ H τ (y τ) - y τ := funext fun τ ↦ by
      rw [hH_int τ]; abel
    rw [hsub_eq] at hd_int
    have hd_sum : HasDerivAt (fun τ ↦ H τ (y τ))
        (A t (y t) + (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)) t :=
      ((hy t).add hd_int).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (add_sub_cancel (y τ) (H τ (y τ))).symm)
    refine hd_sum.congr_deriv ?_
    calc A t (y t) + (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)
      _ = A t (y t) + (A t (H t (y t) - y t) + g t) := by rw [congrFun hsub_eq t]
      _ = A t (y t + (H t (y t) - y t)) + g t := by rw [(A t).map_add, add_assoc]
      _ = A t (H t (y t)) + f t (H t (y t)) := by rw [add_sub_cancel]
  have hL_sol : ∀ x : ℝ → X, IsNonlinearSol A f x → IsLinearSol A (fun t ↦ L t (x t)) := by
    intro x hx
    have hL_int : ∀ t : ℝ, L t (x t) = x t - ∫ s : ℝ, trichotomyGreen U P Q t s (f s (x s)) := by
      intro t
      dsimp only [L]
      rw [trichotomyConjL_apply]
      congr 2
      funext s
      have hxs : nonlinearFlow A f s t (x t) = x s :=
        (eq_nonlinearFlow_of_isNonlinearSol hA hf (locallyIntegrable_const γ')
          (fun _ ↦ hγ') hlip' hx s t).symm
      rw [hxs]
    let g : ℝ → X := fun s ↦ f s (x s)
    have hg_cont : Continuous g := hf.comp (continuous_id.prodMk hx.continuous)
    intro t
    have hd_int := hasDerivAt_integral_trichotomyGreen_of_bounded hA hT hg_cont
      ⟨μ, fun s ↦ hf_bdd s _⟩ t
    have hd_sub : HasDerivAt (fun τ ↦ L τ (x τ))
        ((A t (x t) + f t (x t)) - (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)) t :=
      ((hx t).sub hd_int).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ hL_int τ)
    refine hd_sub.congr_deriv ?_
    calc (A t (x t) + f t (x t)) - (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)
      _ = A t (x t - ∫ s : ℝ, trichotomyGreen U P Q t s (g s)) := by
          rw [(A t).map_sub]; dsimp only [g]; abel
      _ = A t (L t (x t)) := by rw [← hL_int t]
  have hLH : ∀ t : ℝ, ∀ y₀ : X, L t (H t y₀) = y₀ := by
    intro t₀ y₀
    let y : ℝ → X := fun t ↦ linearFlow A t t₀ y₀
    have hy : IsLinearSol A y := isLinearSol_linearFlow hA t₀ y₀
    let x : ℝ → X := fun t ↦ H t (y t)
    have hx : IsNonlinearSol A f x := hH_sol y hy
    have hxt₀ : x t₀ = H t₀ y₀ := by simp only [x, y, linearFlow_self hA t₀ y₀]
    have hL_xt₀ : L t₀ (x t₀) = x t₀ - ∫ s : ℝ, trichotomyGreen U P Q t₀ s (f s (x s)) := by
      dsimp only [L]
      rw [trichotomyConjL_apply]
      congr 2
      funext s
      rw [(eq_nonlinearFlow_of_isNonlinearSol hA hf (locallyIntegrable_const γ')
        (fun _ ↦ hγ') hlip' hx s t₀).symm]
    have hH_yt₀ : x t₀ = y₀ + ∫ s : ℝ, trichotomyGreen U P Q t₀ s (f s (x s)) := by
      rw [hxt₀]
      dsimp only [H]
      rw [trichotomyConjH_apply, trichotomyFixedPoint_apply]
      rfl
    rw [← hxt₀, hL_xt₀, hH_yt₀, add_sub_cancel_right]
  have hHL : ∀ t : ℝ, ∀ x₀ : X, H t (L t x₀) = x₀ := by
    intro t₀ x₀
    let x : ℝ → X := fun t ↦ nonlinearFlow A f t t₀ x₀
    have hx : IsNonlinearSol A f x :=
      isNonlinearSol_nonlinearFlow hA hf (locallyIntegrable_const γ') (fun _ ↦ hγ') hlip' t₀ x₀
    let w : ℝ → X := fun t ↦ L t (x t)
    have hw : IsLinearSol A w := hL_sol x hx
    let g : ℝ → X := fun t ↦ H t (w t)
    have hg : IsNonlinearSol A f g := hH_sol w hw
    have hw_int : ∀ t : ℝ, w t = x t - ∫ s : ℝ, trichotomyGreen U P Q t s (f s (x s)) := by
      intro t
      dsimp only [w, L]
      rw [trichotomyConjL_apply]
      congr 2
      funext s
      rw [(eq_nonlinearFlow_of_isNonlinearSol hA hf (locallyIntegrable_const γ')
        (fun _ ↦ hγ') hlip' hx s t).symm]
    have hg_int : ∀ t : ℝ, g t = w t + ∫ s : ℝ, trichotomyGreen U P Q t s (f s (g s)) := by
      intro t
      dsimp only [g, H]
      rw [trichotomyConjH_apply, trichotomyFixedPoint_apply]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hws : linearFlow A s t (w t) = w s := (eq_linearFlow_of_isLinearSol hA hw s t).symm
      rw [hws]; rfl
    have hgx_bdd : ∀ t : ℝ, ‖g t - x t‖ ≤ 6 * β * μ * α⁻¹ := fun t ↦ by
      calc ‖g t - x t‖ = ‖(g t - w t) + (w t - x t)‖ := by abel_nf
        _ ≤ ‖g t - w t‖ + ‖w t - x t‖ := norm_add_le _ _
        _ ≤ 3 * β * μ * α⁻¹ + 3 * β * μ * α⁻¹ := add_le_add (hH_bdd t (w t)) (hL_bdd t (x t))
        _ = 6 * β * μ * α⁻¹ := by ring
    have heq : ∀ t : ℝ, g t = x t := by
      refine eq_of_csSup_norm_sub_le hgx_bdd hsmall' fun t ↦ ?_
      let M : ℝ := sSup (Set.range fun s : ℝ ↦ ‖g s - x s‖)
      have hne : (Set.range fun s : ℝ ↦ ‖g s - x s‖).Nonempty := ⟨‖g 0 - x 0‖, 0, rfl⟩
      have hbdd : BddAbove (Set.range fun s : ℝ ↦ ‖g s - x s‖) :=
        ⟨6 * β * μ * α⁻¹, by rintro _ ⟨s, rfl⟩; exact hgx_bdd s⟩
      have hM_nn : 0 ≤ M := (norm_nonneg (g 0 - x 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
      have hint_g : Integrable (fun s : ℝ ↦ trichotomyGreen U P Q t s (f s (g s))) volume :=
        integrable_trichotomyGreen_apply_of_bounded hA hT
          (hf.comp (continuous_id.prodMk hg.continuous)) ⟨μ, fun s ↦ hf_bdd s _⟩ t
      have hint_x : Integrable (fun s : ℝ ↦ trichotomyGreen U P Q t s (f s (x s))) volume :=
        integrable_trichotomyGreen_apply_of_bounded hA hT
          (hf.comp (continuous_id.prodMk hx.continuous)) ⟨μ, fun s ↦ hf_bdd s _⟩ t
      have hsub_t : g t - x t =
          ∫ s : ℝ, trichotomyGreen U P Q t s (f s (g s) - f s (x s)) := by
        rw [hg_int t, hw_int t]
        trans ((∫ s : ℝ, trichotomyGreen U P Q t s (f s (g s))) -
          ∫ s : ℝ, trichotomyGreen U P Q t s (f s (x s)))
        · abel
        · rw [← integral_sub hint_g hint_x]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          exact ((trichotomyGreen U P Q t s).map_sub _ _).symm
      rw [hsub_t]
      calc ‖∫ s : ℝ, trichotomyGreen U P Q t s (f s (g s) - f s (x s))‖
        _ ≤ (2 * β * α⁻¹) * (γ' * M) :=
            norm_integral_trichotomyGreen_le hA hT
              ((hf.comp (continuous_id.prodMk hg.continuous)).sub
                (hf.comp (continuous_id.prodMk hx.continuous)))
              (fun s ↦ (hlip' s (g s) (x s)).trans
                (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, rfl⟩) hγ')) t
        _ ≤ (3 * β * γ' * α⁻¹) * M := by
            have : 0 ≤ β * γ' * α⁻¹ * M := by positivity
            linarith
    have hgt₀ := heq t₀
    simpa only [g, w, x, nonlinearFlow_self A f t₀ x₀] using hgt₀
  exact ⟨fun t ↦ ⟨hL_cont t, hH_cont t, hHL t, hLH t⟩,
    ⟨3 * β * μ * α⁻¹, hL_bdd⟩, ⟨3 * β * μ * α⁻¹, hH_bdd⟩, hL_sol, hH_sol⟩

/-- Theorem 3.1: if `y' = A(t) y` admits an exponential
trichotomy `(U, P, Q, β, α)` and `f` satisfies `‖f(t, x)‖ ≤ μ`,
`‖f(t, x₁) - f(t, x₂)‖ ≤ γ ‖x₁ - x₂‖`, and `3 β γ α⁻¹ < 1`, then `x' = A(t) x + f(t, x)` is
topologically conjugated to `y' = A(t) y`. -/
theorem areTopologicallyConjugated_of_isExpTrichotomyWith {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) :
    AreTopologicallyConjugated A f :=
  ⟨trichotomyConjL U P Q A f,
    trichotomyConjH hA hT hf hf_bdd hf_lip hsmall,
    isEquivalentFunctionPair_trichotomyConj hA hT hf hf_bdd hf_lip hsmall⟩

/-- Existence-level version of Theorem 3.1 for bounded perturbations
independent of the state variable (`γ = 0`). -/
theorem areTopologicallyConjugated_of_hasExpTrichotomy {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    (hT : HasExpTrichotomy A) {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_indep : ∀ t : ℝ, ∀ x₁ x₂ : X, f t x₁ = f t x₂) :
    AreTopologicallyConjugated A f := by
  rcases hT with ⟨U, P, Q, β, α, hT⟩
  exact areTopologicallyConjugated_of_isExpTrichotomyWith (γ := 0) hA hT hf hf_bdd
    (fun t x₁ x₂ ↦ by simp [hf_indep t x₁ x₂]) (by norm_num : 3 * β * (0 : ℝ) * α⁻¹ < 1)

end BoundedLinearization

/-! ### 3. Exponential Dichotomy Specialization (Remark 3.1) -/

section DichotomySpecialization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Remark 3.1 (Palmer's linearization theorem from exponential trichotomy): if `y' = A(t) y`
admits an exponential dichotomy `(U, P, β, α)` and `f` satisfies `‖f(t, x)‖ ≤ μ`,
`‖f(t, x₁) - f(t, x₂)‖ ≤ γ ‖x₁ - x₂‖`, and `3 β γ α⁻¹ < 1`, then `x' = A(t) x + f(t, x)` is
topologically conjugated to `y' = A(t) y`. -/
theorem areTopologicallyConjugated_of_isExpDichotomyWith {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P : X →L[ℝ] X} {β α : ℝ} (hD : IsExpDichotomyWith A U P β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) :
    AreTopologicallyConjugated A f :=
  areTopologicallyConjugated_of_isExpTrichotomyWith hA
    (isExpTrichotomyWith_sub_iff_isExpDichotomyWith.mpr hD) hf hf_bdd hf_lip hsmall

/-- Existence-level version of Remark 3.1 for bounded perturbations independent of the state
variable (`γ = 0`) under an exponential dichotomy. -/
theorem areTopologicallyConjugated_of_hasExpDichotomy {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    (hD : HasExpDichotomy A) {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_indep : ∀ t : ℝ, ∀ x₁ x₂ : X, f t x₁ = f t x₂) :
    AreTopologicallyConjugated A f :=
  areTopologicallyConjugated_of_hasExpTrichotomy hA hD.hasExpTrichotomy hf hf_bdd hf_indep

end DichotomySpecialization

/-! ### 4. Scalar Linearization Example (Example 5.1) -/

section Example51

/-- Continuity of the scalar linear generator `negTanhGen t = -tanh(t) • id`. -/
theorem continuous_negTanhGen : Continuous negTanhGen :=
  ((show Continuous negTanhCoeff from by
    rw [funext negTanhCoeff_eq_neg_tanh]; exact Real.continuous_tanh.neg)).smul continuous_const

/-- Example 5.1: for `0 ≤ δ < 1 / 6`, the scalar
equation `x' = -tanh(t) x + δ sin(t) sin(x)` is topologically conjugated to `x' = -tanh(t) x`. -/
theorem areTopologicallyConjugated_negTanh_sin_sin {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1 / 6) :
    AreTopologicallyConjugated negTanhGen (fun t x ↦ δ * Real.sin t * Real.sin x) := by
  refine areTopologicallyConjugated_of_isExpTrichotomyWith (μ := δ) (γ := δ)
    continuous_negTanhGen isExpTrichotomyWith_negTanh ?_ ?_ ?_ (by linarith)
  · exact (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul
      (Real.continuous_sin.comp continuous_snd)
  · intro t x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hδ₀]
    calc δ * |Real.sin t| * |Real.sin x|
      _ ≤ δ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) hδ₀)
          (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity)
      _ = δ := by ring
  · intro t x₁ x₂
    have hsub : δ * Real.sin t * Real.sin x₁ - δ * Real.sin t * Real.sin x₂ =
        (δ * Real.sin t) * (Real.sin x₁ - Real.sin x₂) := by ring
    rw [Real.norm_eq_abs, hsub, abs_mul, abs_mul, abs_of_nonneg hδ₀, Real.norm_eq_abs]
    calc δ * |Real.sin t| * |Real.sin x₁ - Real.sin x₂|
      _ ≤ (δ * 1) * |x₁ - x₂| := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) hδ₀)
          (Real.abs_sin_sub_sin_le x₁ x₂) (abs_nonneg _) (by positivity)
      _ = δ * |x₁ - x₂| := by ring

end Example51

end Papers.arxiv_2303_00151
