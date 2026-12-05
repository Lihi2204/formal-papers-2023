module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Mafakheri, Jonathan H. Manton, Iman
   Shames, "On Distributed Nonconvex Optimisation Via Modified ADMM", arXiv:2312.03958,
   https://arxiv.org/abs/2312.03958. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03958.Algorithm

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Section 4: Augmented Lagrangian and Convergence Analysis (`arXiv:2312.03958`)

Formalization of Section 4 (`Proof of the main result`) and Theorem 7
of Behnam Mafakheri, Jonathan H. Manton, and Iman Shames, *"On Distributed Nonconvex Optimisation
Via Modified ADMM"* (`arXiv:2312.03958`).

## Main declarations

- **Augmented Lagrangian**: `localAugLag`, `augLagrangian`, `augLagrangianReal`,
  `augLagrangian_eq_coe_augLagrangianReal`.
- **Lower boundedness (repaired Lemma 11)**: `aug_lag_bdd_of_consensus`,
  `aug_lag_bdd_of_bounded`, `aug_lag_real_bdd_of_bounded`.
- **Consecutive difference descent (Lemma 12)**: `mem_subdifferential_of_mem_innerLimitingSubdiff`,
  `aug_lag_consecutive_change_with_g`, `aug_lag_consecutive_change_ge_one`.
- **Asymptotic stationarity & cluster points (Lemma 13)**: `asymtotically_fixed_vars`,
  `asymtotically_fixed_vars_of_graph`.
- **Main convergence theorem (repaired Theorem 7)**: `main_theorem_sync`,
  `main_theorem_sync_subseq`, `exists_kkt_clusterPt_of_bounded`, `main_theorem_sync_of_graph`.

## Source correspondence

Corresponds to `root.tex`, Section `\label{proof}` (lines 236–421)
and Theorem `\label{main_theorem_sync}` (lines 211–221):

- `\eqref{aug-lag-case2}`: `localAugLag`, `augLagrangian`, `augLagrangianReal`,
  `augLagrangian_eq_coe_augLagrangianReal`.
- `\label{aug-lag-bdd}` (Lemma 11): `aug_lag_bdd_of_consensus`, `aug_lag_bdd_of_bounded`,
  `aug_lag_real_bdd_of_bounded`.
- `\label{aug-lag-consecutive-change_with_g}` (Lemma 12):
  `mem_subdifferential_of_mem_innerLimitingSubdiff`, `aug_lag_consecutive_change_with_g`,
  `aug_lag_consecutive_change_ge_one`.
- `\label{asymtotically_fixed_vars}` (Lemma 13): `asymtotically_fixed_vars`,
  `asymtotically_fixed_vars_of_graph`.
- `\label{main_theorem_sync}` (Theorem 7): `main_theorem_sync`, `main_theorem_sync_subseq`,
  `exists_kkt_clusterPt_of_bounded`, `main_theorem_sync_of_graph`.

## Formalization Notes

See `README.md#formalization-notes`:
- `aug_lag_bdd_of_consensus` and `aug_lag_bdd_of_bounded` repair Lemma 11,
  which requires exact consensus `x_{0,i} = x_0` (or bounded iterates with closed convex proper
  `g`).
- `main_theorem_sync` repairs Theorem 7 by restoring the missing
  penalty condition `(β - L) / 2 - L ^ 2 / β > 0`, lower semicontinuity of `g`, and boundedness of
  iterates.
-/

@[expose] public section

open Filter Set
open scoped Matrix NNReal Topology InnerProductSpace RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_03958

/-! ### 1. Augmented Lagrangian -/

section AugmentedLagrangian

/-- Local augmented Lagrangian term
`lᵢ^β(x, λ, x₀) = f x + ⟪λ, x - x₀⟫_ℝ + (β / 2) * ‖x - x₀‖ ^ 2`. -/
noncomputable def localAugLag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (β : ℝ) (x lam x0 : E) : ℝ :=
  f x + ⟪lam, x - x0⟫_ℝ + (β / 2) * ‖x - x0‖ ^ 2

/-- Definitional unfolding of `localAugLag`. -/
theorem localAugLag_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (β : ℝ) :
    localAugLag f β = fun x lam x0 ↦ f x + ⟪lam, x - x0⟫_ℝ + (β / 2) * ‖x - x0‖ ^ 2 := rfl

/-- Evaluation formula for `localAugLag`. -/
@[simp, grind =]
theorem localAugLag_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (β : ℝ) (x lam x0 : E) :
    localAugLag f β x lam x0 = f x + ⟪lam, x - x0⟫_ℝ + (β / 2) * ‖x - x0‖ ^ 2 := rfl

/-- Extended-real distributed augmented Lagrangian
`∑ i, (lᵢ^β(xᵢ, λᵢ, x_{0,i}) + (card V)⁻¹ * g(x_{0,i}))`. -/
noncomputable def augLagrangian {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ) (x lam x0 : V → E) : EReal :=
  ∑ i : V,
    (((localAugLag (fᵢ i) β (x i) (lam i) (x0 i) : ℝ) : EReal) +
      (((Fintype.card V : ℝ)⁻¹ : ℝ) : EReal) * g (x0 i))

/-- Definitional unfolding of `augLagrangian`. -/
theorem augLagrangian_def {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ) :
    augLagrangian fᵢ g β = fun x lam x0 ↦
      ∑ i : V,
        (((localAugLag (fᵢ i) β (x i) (lam i) (x0 i) : ℝ) : EReal) +
          (((Fintype.card V : ℝ)⁻¹ : ℝ) : EReal) * g (x0 i)) := rfl

/-- Evaluation formula for `augLagrangian`. -/
@[simp, grind =]
theorem augLagrangian_apply {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ) (x lam x0 : V → E) :
    augLagrangian fᵢ g β x lam x0 =
      ∑ i : V,
        (((localAugLag (fᵢ i) β (x i) (lam i) (x0 i) : ℝ) : EReal) +
          (((Fintype.card V : ℝ)⁻¹ : ℝ) : EReal) * g (x0 i)) := rfl

/-- Real-valued distributed augmented Lagrangian using `(g (x0 i)).toReal`. -/
noncomputable def augLagrangianReal {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ) (x lam x0 : V → E) : ℝ :=
  ∑ i : V,
    (localAugLag (fᵢ i) β (x i) (lam i) (x0 i) +
      (Fintype.card V : ℝ)⁻¹ * (g (x0 i)).toReal)

/-- Definitional unfolding of `augLagrangianReal`. -/
theorem augLagrangianReal_def {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ) :
    augLagrangianReal fᵢ g β = fun x lam x0 ↦
      ∑ i : V,
        (localAugLag (fᵢ i) β (x i) (lam i) (x0 i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 i)).toReal) := rfl

/-- Evaluation formula for `augLagrangianReal`. -/
@[simp, grind =]
theorem augLagrangianReal_apply {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (fᵢ : V → E → ℝ) (g : E → EReal) (β : ℝ) (x lam x0 : V → E) :
    augLagrangianReal fᵢ g β x lam x0 =
      ∑ i : V,
        (localAugLag (fᵢ i) β (x i) (lam i) (x0 i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 i)).toReal) := rfl

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- When `g (x0 i)` is finite for all `i : V`, `augLagrangian` equals the coerced
`augLagrangianReal`. -/
theorem augLagrangian_eq_coe_augLagrangianReal {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {fᵢ : V → E → ℝ} {g : E → EReal} {β : ℝ} {x lam x0 : V → E}
    (hg : ∀ i : V, g (x0 i) ≠ ⊥ ∧ g (x0 i) ≠ ⊤) :
    augLagrangian fᵢ g β x lam x0 = (augLagrangianReal fᵢ g β x lam x0 : EReal) := by
  rw [augLagrangian_apply, augLagrangianReal_apply, ereal_coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← EReal.coe_toReal (hg i).2 (hg i).1, ← EReal.coe_mul, ← EReal.coe_add]

end AugmentedLagrangian

/-! ### 2. Lower Boundedness of the Augmented Lagrangian (Repaired Lemma 11) -/

section LowerBoundedness

/-- Uniform exact-consensus augmented Lagrangian lower bound: if all `fᵢ` are `L`-smooth,
`totalObj fᵢ g` is lower bounded and `g` is proper, and `L ≤ β`, then there exists a uniform
scalar `m : ℝ` such that `(m : EReal) ≤ augLagrangian fᵢ g β x lam x0` for every `(x, lam, x0)`
satisfying `gradient (fᵢ i) (x i) + lam i = 0` for all `i` and exact consensus
`∃ x₀, ∀ i, x0 i = x₀`. -/
theorem aug_lag_bdd_of_consensus {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hLβ : L ≤ β) :
    ∃ m : ℝ, ∀ (x lam x0 : V → E),
      (∀ i : V, gradient (fᵢ i) (x i) + lam i = 0) →
      (∃ x₀ : E, ∀ i : V, x0 i = x₀) →
      (m : EReal) ≤ augLagrangian fᵢ g β x lam x0 := by
  obtain ⟨m, hm⟩ := hproper.exists_lowerBound
  refine ⟨m, fun x lam x0 hgrad hcons ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hcons
  have hloc : ∀ i : V, fᵢ i x₀ ≤ localAugLag (fᵢ i) β (x i) (lam i) (x0 i) := fun i ↦ by
    have hlam : lam i = -gradient (fᵢ i) (x i) := eq_neg_of_add_eq_zero_right (hgrad i)
    have hdesc := descent_lemma_1 (hL.hasLipschitzGrad i) (x i) x₀
    have hinner : ⟪lam i, x i - x0 i⟫_ℝ = ⟪gradient (fᵢ i) (x i), x₀ - x i⟫_ℝ := by
      rw [hlam, hx₀ i, inner_neg_left, ← inner_neg_right, neg_sub]
    have hnorm : ‖x i - x0 i‖ ^ 2 = ‖x₀ - x i‖ ^ 2 := by rw [hx₀ i, norm_sub_rev]
    have hquad : (L / 2) * ‖x₀ - x i‖ ^ 2 ≤ (β / 2) * ‖x₀ - x i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLβ zero_le_two) (sq_nonneg _)
    rw [localAugLag_apply, hinner, hnorm]
    linarith
  have hsum_loc : (∑ i : V, fᵢ i x₀) ≤ ∑ i : V, localAugLag (fᵢ i) β (x i) (lam i) (x0 i) :=
    Finset.sum_le_sum fun i _ ↦ hloc i
  have hinv_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  rcases eq_or_ne (g x₀) ⊤ with htop | htop
  · have hterm_top : ∀ i : V,
        (((localAugLag (fᵢ i) β (x i) (lam i) (x0 i) : ℝ) : EReal) +
          (((Fintype.card V : ℝ)⁻¹ : ℝ) : EReal) * g (x0 i)) = ⊤ := fun i ↦ by
      rw [hx₀ i, htop, EReal.coe_mul_top_of_pos hinv_pos,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [augLagrangian_apply]
    simp_rw [hterm_top]
    have hsum_top : ∀ s : Finset V, s.Nonempty → (∑ _i ∈ s, (⊤ : EReal)) = ⊤ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simp
      | cons a s ha hs ih => rw [Finset.sum_cons, ih, EReal.top_add_top]
    rw [hsum_top Finset.univ Finset.univ_nonempty]
    exact le_top
  · have hbot : g x₀ ≠ ⊥ := hproper.isProperPotential_g.ne_bot x₀
    have hg_fin : ∀ i : V, g (x0 i) ≠ ⊥ ∧ g (x0 i) ≠ ⊤ := fun i ↦ by
      rw [hx₀ i]; exact ⟨hbot, htop⟩
    rw [augLagrangian_eq_coe_augLagrangianReal hg_fin, augLagrangianReal_apply]
    have hsum_g : ∑ i : V, (Fintype.card V : ℝ)⁻¹ * (g (x0 i)).toReal = (g x₀).toReal := by
      simp_rw [hx₀]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]
    have hreal : m ≤ augLagrangianReal fᵢ g β x lam x0 := by
      have hm0 := hm x₀
      rw [totalObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hm0
      rw [augLagrangianReal_apply, Finset.sum_add_distrib, hsum_g]
      linarith
    exact EReal.coe_le_coe_iff.2 hreal

/-- Uniform lower bound on the extended-real distributed augmented Lagrangian along any bounded
sequence `(x, lam, x0)` when all `fᵢ` are `L`-smooth, `g` is proper, convex, and lower
semicontinuous, `totalObj fᵢ g` is lower bounded, and `0 ≤ β`. -/
theorem aug_lag_bdd_of_bounded {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hconv : ConvexRegularizer g) (hlsc : LowerSemicontinuous g) (hβ : 0 ≤ β)
    {x lam x0 : ℕ → V → E}
    (hbdd : ∃ R : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ R ∧ ‖lam r i‖ ≤ R ∧ ‖x0 r i‖ ≤ R) :
    ∃ M : ℝ, ∀ r : ℕ, (M : EReal) ≤ augLagrangian fᵢ g β (x r) (lam r) (x0 r) := by
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hR_nn : 0 ≤ R := (norm_nonneg (x 0 i₀)).trans (hR 0 i₀).1
  obtain ⟨z₀, hz₀⟩ := hproper.isProperPotential_g.exists_ne_top
  have hbot : ∀ z : E, g z ≠ ⊥ := hproper.isProperPotential_g.ne_bot
  have hlt : (((g z₀).toReal - 1 : ℝ) : EReal) < g z₀ := by
    conv_rhs => rw [← EReal.coe_toReal hz₀ (hbot z₀)]
    exact EReal.coe_lt_coe_iff.2 (sub_one_lt _)
  obtain ⟨ℓ, c, hminor, -⟩ :=
    TauCeti.exists_affine_le_of_lt hconv.convex_epigraph hlsc hbot hlt
  let c₀ : ℝ := -‖ℓ‖ * R + c
  let mᵢ : V → ℝ := fun i ↦
    (fᵢ i 0 - ‖gradient (fᵢ i) 0‖ * R - (L / 2) * R ^ 2) - R * (2 * R) +
      (Fintype.card V : ℝ)⁻¹ * c₀
  let M : ℝ := ∑ i : V, mᵢ i
  refine ⟨M, fun r ↦ ?_⟩
  rw [augLagrangian_apply, ereal_coe_finset_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxr := (hR r i).1
  have hlr := (hR r i).2.1
  have hx0r := (hR r i).2.2
  have hdesc := (abs_le.1 (descent_lemma_abs (hL.hasLipschitzGrad i) 0 (x r i))).1
  rw [sub_zero] at hdesc
  have hgrad_le : |⟪gradient (fᵢ i) 0, x r i⟫_ℝ| ≤ ‖gradient (fᵢ i) 0‖ * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxr (norm_nonneg _))
  have hf_low : fᵢ i 0 - ‖gradient (fᵢ i) 0‖ * R - (L / 2) * R ^ 2 ≤ fᵢ i (x r i) := by
    have hL_nn : 0 ≤ L := (hL.hasLipschitzGrad i).nonneg
    have hsq : ‖x r i‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x r i)]) hxr
    have hLsq : (L / 2) * ‖x r i‖ ^ 2 ≤ (L / 2) * R ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hL_nn zero_le_two)
    linarith [(abs_le.1 hgrad_le).1]
  have hinner_low : -(R * (2 * R)) ≤ ⟪lam r i, x r i - x0 r i⟫_ℝ := by
    have hdiff : ‖x r i - x0 r i‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith)
    have hcs : |⟪lam r i, x r i - x0 r i⟫_ℝ| ≤ R * (2 * R) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hlr hdiff (norm_nonneg _) hR_nn)
    linarith [(abs_le.1 hcs).1]
  have hquad_nn : 0 ≤ (β / 2) * ‖x r i - x0 r i‖ ^ 2 :=
    mul_nonneg (div_nonneg hβ zero_le_two) (sq_nonneg _)
  have hloc_low : (fᵢ i 0 - ‖gradient (fᵢ i) 0‖ * R - (L / 2) * R ^ 2) - R * (2 * R) ≤
      localAugLag (fᵢ i) β (x r i) (lam r i) (x0 r i) := by
    rw [localAugLag_apply]
    linarith
  have hg_low : (c₀ : EReal) ≤ g (x0 r i) := by
    have hℓ_abs : |ℓ (x0 r i)| ≤ ‖ℓ‖ * R :=
      (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx0r (norm_nonneg _))
    have hc₀ : c₀ ≤ ℓ (x0 r i) + c := by
      dsimp only [c₀]
      linarith [(abs_le.1 hℓ_abs).1]
    exact (EReal.coe_le_coe_iff.2 hc₀).trans (hminor (x0 r i))
  have hinv_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hinv_g : (((Fintype.card V : ℝ)⁻¹ * c₀ : ℝ) : EReal) ≤
      (((Fintype.card V : ℝ)⁻¹ : ℝ) : EReal) * g (x0 r i) := by
    cases hgx : g (x0 r i) with
    | bot => exact False.elim (hbot (x0 r i) hgx)
    | top =>
      rw [EReal.coe_mul_top_of_pos hinv_pos]
      exact le_top
    | coe s =>
      rw [hgx, EReal.coe_le_coe_iff] at hg_low
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left hg_low hinv_pos.le
  exact (EReal.coe_add _ _ ▸ EReal.coe_le_coe_iff.2 le_rfl).trans
    (add_le_add (EReal.coe_le_coe_iff.2 hloc_low) hinv_g)

/-- Real-valued lower bound from `aug_lag_bdd_of_bounded` at all finite steps `r`. -/
theorem aug_lag_real_bdd_of_bounded {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hconv : ConvexRegularizer g) (hlsc : LowerSemicontinuous g) (hβ : 0 ≤ β)
    {x lam x0 : ℕ → V → E}
    (hbdd : ∃ R : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ R ∧ ‖lam r i‖ ≤ R ∧ ‖x0 r i‖ ≤ R) :
    ∃ M : ℝ, ∀ r : ℕ, (∀ i : V, g (x0 r i) ≠ ⊥ ∧ g (x0 r i) ≠ ⊤) →
      M ≤ augLagrangianReal fᵢ g β (x r) (lam r) (x0 r) := by
  obtain ⟨M, hM⟩ := aug_lag_bdd_of_bounded hL hproper hconv hlsc hβ hbdd
  refine ⟨M, fun r hfin ↦ ?_⟩
  have hr := hM r
  rwa [augLagrangian_eq_coe_augLagrangianReal hfin, EReal.coe_le_coe_iff] at hr

end LowerBoundedness

/-! ### 3. Consecutive Augmented-Lagrangian Descent (Lemma 12) -/

section ConsecutiveDifference

/-- For a convex regularizer `g`, any primal limiting subgradient
`s ∈ VariationalAnalysis.innerLimitingSubdiff g u` belongs to
`TauCeti.subdifferential (innerₗ E) g u`. -/
theorem mem_subdifferential_of_mem_innerLimitingSubdiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → EReal} (hconv : ConvexRegularizer g) {u s : E}
    (hs : s ∈ VariationalAnalysis.innerLimitingSubdiff g u) :
    s ∈ TauCeti.subdifferential (innerₗ E) g u := by
  have heval : innerSL ℝ s ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E) g u := by
    rw [← VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph
      hconv.convex_epigraph]
    exact hs
  rw [TauCeti.mem_subdifferential_iff] at heval ⊢
  refine ⟨heval.1, heval.2.1, fun z ↦ ?_⟩
  simpa [VariationalAnalysis.evalPairing_apply, innerₗ_apply_apply, real_inner_comm] using
    heval.2.2 z

/-- Real-valued subgradient inequality for `s ∈ innerLimitingSubdiff g u` when `g` is convex and
`g z ≠ ⊤`. -/
theorem toReal_add_inner_le_toReal_of_mem_innerLimitingSubdiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → EReal} (hconv : ConvexRegularizer g) {u s z : E}
    (hs : s ∈ VariationalAnalysis.innerLimitingSubdiff g u) (hz : g z ≠ ⊤) :
    (g u).toReal + ⟪s, z - u⟫_ℝ ≤ (g z).toReal := by
  have hsub := mem_subdifferential_of_mem_innerLimitingSubdiff hconv hs
  have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub hz
  rw [innerₗ_apply_apply, real_inner_comm] at h
  exact h

/-- One-step consecutive difference upper bound for the real distributed augmented Lagrangian at
step `r` along a distributed ADMM trajectory when `L < β`, given `∇fᵢ(x r i) + λ r i = 0`,
`g (x0 r i) ≠ ⊤`, and limiting subgradients `t0 i ∈ innerLimitingSubdiff g (x0 (r + 1) i)`. -/
theorem aug_lag_consecutive_change_with_g {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    {x lam x0 : ℕ → V → E}
    (hL : SmoothLocalObjectives L fᵢ)
    (hconv : ConvexRegularizer g) (hLβ : L < β)
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0) (r : ℕ)
    (hgrad_r : ∀ i : V, gradient (fᵢ i) (x r i) + lam r i = 0)
    (hg_r : ∀ i : V, g (x0 r i) ≠ ⊤)
    (t0 : V → E)
    (ht0 : ∀ i : V, t0 i ∈ VariationalAnalysis.innerLimitingSubdiff g (x0 (r + 1) i)) :
    augLagrangianReal fᵢ g β (x (r + 1)) (lam (r + 1)) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x r) (lam r) (x0 r) ≤
      ∑ i : V, -(((β - L) / 2 - L ^ 2 / β) * ‖x (r + 1) i - x r i‖ ^ 2) -
        ∑ i : V, (β / 2) * ‖x0 (r + 1) i - x0 r i‖ ^ 2 +
        ∑ i : V,
          ⟪lam r i - β • (x0 (r + 1) i - x r i) - (Fintype.card V : ℝ)⁻¹ • t0 i,
            x0 r i - x0 (r + 1) i⟫_ℝ := by
  have hdecomp :
      augLagrangianReal fᵢ g β (x (r + 1)) (lam (r + 1)) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x r) (lam r) (x0 r) =
      (augLagrangianReal fᵢ g β (x (r + 1)) (lam (r + 1)) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x (r + 1)) (lam r) (x0 (r + 1))) +
      (augLagrangianReal fᵢ g β (x (r + 1)) (lam r) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x r) (lam r) (x0 (r + 1))) +
      (augLagrangianReal fᵢ g β (x r) (lam r) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x r) (lam r) (x0 r)) := by ring
  have hterm1 :
      augLagrangianReal fᵢ g β (x (r + 1)) (lam (r + 1)) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x (r + 1)) (lam r) (x0 (r + 1)) ≤
      ∑ i : V, (L ^ 2 / β) * ‖x (r + 1) i - x r i‖ ^ 2 := by
    simp only [augLagrangianReal_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hβ : 0 < β := (hL.hasLipschitzGrad i).nonneg.trans_lt hLβ
    have hdiff :
        (localAugLag (fᵢ i) β (x (r + 1) i) (lam (r + 1) i) (x0 (r + 1) i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 (r + 1) i)).toReal) -
        (localAugLag (fᵢ i) β (x (r + 1) i) (lam r i) (x0 (r + 1) i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 (r + 1) i)).toReal) =
        ⟪lam (r + 1) i - lam r i, x (r + 1) i - x0 (r + 1) i⟫_ℝ := by
      simp only [localAugLag_apply, inner_sub_left]
      ring
    have hdual := htraj.dual_update r i
    have hstep : x (r + 1) i - x0 (r + 1) i = β⁻¹ • (lam (r + 1) i - lam r i) := by
      rw [hdual, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
    have hnorm_sq : ⟪lam (r + 1) i - lam r i, x (r + 1) i - x0 (r + 1) i⟫_ℝ =
        β⁻¹ * ‖lam (r + 1) i - lam r i‖ ^ 2 := by
      rw [hstep, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hgrad_next := htraj.grad_add_dual_eq_zero hL r i
    have hlam_diff : lam (r + 1) i - lam r i =
        gradient (fᵢ i) (x r i) - gradient (fᵢ i) (x (r + 1) i) := by
      rw [eq_neg_of_add_eq_zero_right hgrad_next, eq_neg_of_add_eq_zero_right (hgrad_r i)]
      abel
    have hlip : ‖lam (r + 1) i - lam r i‖ ≤ L * ‖x (r + 1) i - x r i‖ := by
      rw [hlam_diff, norm_sub_rev (x (r + 1) i) (x r i)]
      exact (hL.hasLipschitzGrad i).lipschitz (x r i) (x (r + 1) i)
    have hsq : ‖lam (r + 1) i - lam r i‖ ^ 2 ≤ (L * ‖x (r + 1) i - x r i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [hdiff, hnorm_sq]
    calc β⁻¹ * ‖lam (r + 1) i - lam r i‖ ^ 2
        ≤ β⁻¹ * (L * ‖x (r + 1) i - x r i‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hβ.le)
      _ = (L ^ 2 / β) * ‖x (r + 1) i - x r i‖ ^ 2 := by ring
  have hterm2 :
      augLagrangianReal fᵢ g β (x (r + 1)) (lam r) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x r) (lam r) (x0 (r + 1)) ≤
      ∑ i : V, -(((β - L) / 2) * ‖x (r + 1) i - x r i‖ ^ 2) := by
    simp only [augLagrangianReal_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub_eq :
        (localAugLag (fᵢ i) β (x (r + 1) i) (lam r i) (x0 (r + 1) i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 (r + 1) i)).toReal) -
        (localAugLag (fᵢ i) β (x r i) (lam r i) (x0 (r + 1) i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 (r + 1) i)).toReal) =
        (fᵢ i (x (r + 1) i) - fᵢ i (x r i)) +
          ⟪lam r i, x (r + 1) i - x r i⟫_ℝ +
          (β / 2) * (‖x (r + 1) i - x0 (r + 1) i‖ ^ 2 - ‖x r i - x0 (r + 1) i‖ ^ 2) := by
      simp only [localAugLag_apply, inner_sub_right]
      ring
    have hnorm_id : ‖x (r + 1) i - x0 (r + 1) i‖ ^ 2 - ‖x r i - x0 (r + 1) i‖ ^ 2 =
        2 * ⟪x (r + 1) i - x0 (r + 1) i, x (r + 1) i - x r i⟫_ℝ -
          ‖x (r + 1) i - x r i‖ ^ 2 := by
      have hid := norm_add_sq_real (x (r + 1) i - x0 (r + 1) i) (x r i - x (r + 1) i)
      rw [show (x (r + 1) i - x0 (r + 1) i) + (x r i - x (r + 1) i) =
          x r i - x0 (r + 1) i by abel,
        norm_sub_rev (x r i) (x (r + 1) i),
        show x r i - x (r + 1) i = -(x (r + 1) i - x r i) by abel, inner_neg_right] at hid
      linarith
    have hdesc := (abs_le.1 (descent_lemma_abs (hL.hasLipschitzGrad i) (x (r + 1) i) (x r i))).1
    have hf_diff : fᵢ i (x (r + 1) i) - fᵢ i (x r i) ≤
        ⟪gradient (fᵢ i) (x (r + 1) i), x (r + 1) i - x r i⟫_ℝ +
          (L / 2) * ‖x (r + 1) i - x r i‖ ^ 2 := by
      rw [show x r i - x (r + 1) i = -(x (r + 1) i - x r i) by abel, inner_neg_right,
        norm_neg] at hdesc
      linarith
    have hopt : gradient (fᵢ i) (x (r + 1) i) + lam r i +
        β • (x (r + 1) i - x0 (r + 1) i) = 0 := by
      have hgrad_next := htraj.grad_add_dual_eq_zero hL r i
      rw [htraj.dual_update r i] at hgrad_next
      simpa only [add_assoc] using hgrad_next
    have hinner0 : ⟪gradient (fᵢ i) (x (r + 1) i), x (r + 1) i - x r i⟫_ℝ +
        ⟪lam r i, x (r + 1) i - x r i⟫_ℝ +
        β * ⟪x (r + 1) i - x0 (r + 1) i, x (r + 1) i - x r i⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, ← inner_add_left, ← inner_add_left, hopt, inner_zero_left]
    rw [hsub_eq, hnorm_id]
    have hgamma_nonneg : 0 ≤ (β - L) / 2 := div_nonneg (sub_pos.2 hLβ).le zero_le_two
    nlinarith [sq_nonneg ‖x (r + 1) i - x r i‖]
  have hterm3 :
      augLagrangianReal fᵢ g β (x r) (lam r) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x r) (lam r) (x0 r) ≤
      -(∑ i : V, (β / 2) * ‖x0 (r + 1) i - x0 r i‖ ^ 2) +
        ∑ i : V,
          ⟪lam r i - β • (x0 (r + 1) i - x r i) - (Fintype.card V : ℝ)⁻¹ • t0 i,
            x0 r i - x0 (r + 1) i⟫_ℝ := by
    simp only [augLagrangianReal_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub_eq :
        (localAugLag (fᵢ i) β (x r i) (lam r i) (x0 (r + 1) i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 (r + 1) i)).toReal) -
        (localAugLag (fᵢ i) β (x r i) (lam r i) (x0 r i) +
          (Fintype.card V : ℝ)⁻¹ * (g (x0 r i)).toReal) =
        ⟪lam r i, x0 r i - x0 (r + 1) i⟫_ℝ +
          (β / 2) * (‖x r i - x0 (r + 1) i‖ ^ 2 - ‖x r i - x0 r i‖ ^ 2) +
          (Fintype.card V : ℝ)⁻¹ * ((g (x0 (r + 1) i)).toReal - (g (x0 r i)).toReal) := by
      simp only [localAugLag_apply, inner_sub_right]
      ring
    have hnorm_id : ‖x r i - x0 (r + 1) i‖ ^ 2 - ‖x r i - x0 r i‖ ^ 2 =
        -(2 * ⟪x0 (r + 1) i - x r i, x0 r i - x0 (r + 1) i⟫_ℝ) -
          ‖x0 (r + 1) i - x0 r i‖ ^ 2 := by
      have hid := norm_sub_sq_real (x r i - x0 (r + 1) i) (x0 r i - x0 (r + 1) i)
      rw [show (x r i - x0 (r + 1) i) - (x0 r i - x0 (r + 1) i) = x r i - x0 r i by abel,
        norm_sub_rev (x0 r i) (x0 (r + 1) i),
        show x r i - x0 (r + 1) i = -(x0 (r + 1) i - x r i) by abel, inner_neg_left,
        norm_neg, norm_sub_rev (x0 (r + 1) i) (x r i)] at hid
      linarith
    have hg_ineq := toReal_add_inner_le_toReal_of_mem_innerLimitingSubdiff hconv (ht0 i) (hg_r i)
    have hinv_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have hg_scaled : (Fintype.card V : ℝ)⁻¹ * ((g (x0 (r + 1) i)).toReal - (g (x0 r i)).toReal) ≤
        -((Fintype.card V : ℝ)⁻¹ * ⟪t0 i, x0 r i - x0 (r + 1) i⟫_ℝ) := by
      have h1 : (g (x0 (r + 1) i)).toReal - (g (x0 r i)).toReal ≤
          -⟪t0 i, x0 r i - x0 (r + 1) i⟫_ℝ := by linarith
      linarith [mul_le_mul_of_nonneg_left h1 hinv_nn]
    have hinner_expand :
        ⟪lam r i - β • (x0 (r + 1) i - x r i) - (Fintype.card V : ℝ)⁻¹ • t0 i,
          x0 r i - x0 (r + 1) i⟫_ℝ =
        ⟪lam r i, x0 r i - x0 (r + 1) i⟫_ℝ -
          β * ⟪x0 (r + 1) i - x r i, x0 r i - x0 (r + 1) i⟫_ℝ -
          (Fintype.card V : ℝ)⁻¹ * ⟪t0 i, x0 r i - x0 (r + 1) i⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [hsub_eq, hnorm_id, hinner_expand]
    linarith
  have hcomb :
      (∑ i : V, (L ^ 2 / β) * ‖x (r + 1) i - x r i‖ ^ 2) +
        ∑ i : V, -(((β - L) / 2) * ‖x (r + 1) i - x r i‖ ^ 2) =
      ∑ i : V, -(((β - L) / 2 - L ^ 2 / β) * ‖x (r + 1) i - x r i‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- One-step consecutive difference upper bound for the real distributed augmented Lagrangian at
any index `r ≥ 1`, where `∇fᵢ(x r i) + λ r i = 0` and `g (x0 r i) ≠ ⊤` hold along a distributed
ADMM trajectory. -/
theorem aug_lag_consecutive_change_ge_one {V E : Type*} [Fintype V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : Matrix V V ℝ} {t : ℕ → ℕ} {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    {x lam x0 : ℕ → V → E}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hconv : ConvexRegularizer g) (hLβ : L < β)
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0) {r : ℕ} (hr : 1 ≤ r)
    (t0 : V → E)
    (ht0 : ∀ i : V, t0 i ∈ VariationalAnalysis.innerLimitingSubdiff g (x0 (r + 1) i)) :
    augLagrangianReal fᵢ g β (x (r + 1)) (lam (r + 1)) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x r) (lam r) (x0 r) ≤
      ∑ i : V, -(((β - L) / 2 - L ^ 2 / β) * ‖x (r + 1) i - x r i‖ ^ 2) -
        ∑ i : V, (β / 2) * ‖x0 (r + 1) i - x0 r i‖ ^ 2 +
        ∑ i : V,
          ⟪lam r i - β • (x0 (r + 1) i - x r i) - (Fintype.card V : ℝ)⁻¹ • t0 i,
            x0 r i - x0 (r + 1) i⟫_ℝ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hβ : 0 < β := hL.nonneg.trans_lt hLβ
  have hgrad_r : ∀ i : V, gradient (fᵢ i) (x (k + 1) i) + lam (k + 1) i = 0 :=
    htraj.grad_add_dual_eq_zero hL k
  have hg_r : ∀ i : V, g (x0 (k + 1) i) ≠ ⊤ := fun i ↦
    (apply_ne_top_of_mem_moreauYosidaResolvent_of_proper hproper.isProperPotential_g
      (inv_pos.2 (nnrealParam_pos hβ)) (htraj.x0_mem_resolvent k i)).2
  exact aug_lag_consecutive_change_with_g hL hconv hLβ htraj (k + 1) hgrad_r hg_r t0 ht0

end ConsecutiveDifference

/-! ### 4. Asymptotic Stationarity and Cluster-Point Set (Lemma 13) -/

section AsymptoticConvergence

private lemma norm_toLp_le_sqrt_card_mul {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] {v : V → E} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i : V, ‖v i‖ ≤ M) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card V) * M := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Real.sqrt (Fintype.card V) * M) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : V, ‖v i‖ ^ 2
        ≤ ∑ _i : V, M ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ sq_le_sq' (by linarith [norm_nonneg (v i)]) (hv i)
      _ = (Fintype.card V : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma isClosed_setOf_mapClusterPt {α X : Type*} [TopologicalSpace X]
    (l : Filter α) (u : α → X) :
    IsClosed {z : X | MapClusterPt z l u} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  simp only [mem_compl_iff, mem_ofPred_eq, mapClusterPt_iff_frequently, not_forall,
    not_frequently] at hz
  obtain ⟨U, hUz, hUev⟩ := hz
  obtain ⟨V, hVU, hVopen, hzV⟩ := mem_nhds_iff.1 hUz
  refine mem_of_superset (hVopen.mem_nhds hzV) fun w hw hcl ↦ ?_
  have hfreq := (mapClusterPt_iff_frequently.1 hcl) V (hVopen.mem_nhds hw)
  exact (hfreq.and_eventually (hUev.mono fun _ ha hV ↦ ha (hVU hV))).exists.elim
    fun _ ⟨h1, h2⟩ ↦ h2 h1

/-- Asymptotic regularity and cluster-point convergence: when all `fᵢ` are `L`-smooth, `g` is
proper, convex, and lower semicontinuous, `totalObj fᵢ g` is lower bounded, `0 < β`,
`(β - L) / 2 - L ^ 2 / β > 0`, iterates `(x, lam, x0)` are bounded, and `W` satisfies a geometric
consensus rate `(c, ρ)` with a matching logarithmic schedule, successive iterate differences and
primal-auxiliary gaps vanish, and the cluster-point set `Λstar` is nonempty, compact, and
approached by `(x r, lam r, x0 r)`. -/
theorem asymtotically_fixed_vars {V E : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {W : Matrix V V ℝ} {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hconv : ConvexRegularizer g) (hlsc : LowerSemicontinuous g)
    (hβ : 0 < β) (hα : 0 < (β - L) / 2 - L ^ 2 / β)
    {t : ℕ → ℕ} {x lam x0 : ℕ → V → E}
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (hbdd : ∃ M : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ M ∧ ‖lam r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M)
    {c ρ ζ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hW_rate : ∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m)
    (hζ : 0 < ζ) (ht : IsLogConsensusSchedule c ρ ζ t) :
    (∀ i : V, Tendsto (fun r ↦ x (r + 1) i - x r i) atTop (𝓝 0)) ∧
      (∀ i : V, Tendsto (fun r ↦ x0 (r + 1) i - x0 r i) atTop (𝓝 0)) ∧
      (∀ i : V, Tendsto (fun r ↦ lam (r + 1) i - lam r i) atTop (𝓝 0)) ∧
      (∀ i : V, Tendsto (fun r ↦ x0 r i - x r i) atTop (𝓝 0)) ∧
      let Λstar : Set ((V → E) × (V → E) × (V → E)) :=
        {z | MapClusterPt z atTop (fun r ↦ (x r, lam r, x0 r))}
      Λstar.Nonempty ∧ IsCompact Λstar ∧
        Tendsto (fun r ↦ Metric.infDist (x r, lam r, x0 r) Λstar) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hM_nn : 0 ≤ M := (norm_nonneg (x 0 i₀)).trans (hM 0 i₀).1
  have hL_nn : 0 ≤ L := hL.nonneg
  have hLβ : L < β := by
    have hdiv : 0 ≤ L ^ 2 / β := div_nonneg (sq_nonneg L) hβ.le
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  have hparam : 0 < (nnrealParam V β)⁻¹ := inv_pos.2 (nnrealParam_pos hβ)
  have hg_lsc_conv : IsProperLscConvex g := isProperLscConvex_of_assumptions hproper hconv hlsc
  have hbdd_lp : ∃ M' : ℝ, ∀ r : ℕ, ‖WithLp.toLp 2 (x r)‖ ≤ M' ∧ ‖WithLp.toLp 2 (lam r)‖ ≤ M' :=
    ⟨Real.sqrt (Fintype.card V) * M, fun r ↦
      ⟨norm_toLp_le_sqrt_card_mul hM_nn fun i ↦ (hM r i).1,
       norm_toLp_le_sqrt_card_mul hM_nn fun i ↦ (hM r i).2.1⟩⟩
  have heps_sum : ∀ i : V, Summable (fun r : ℕ ↦ ‖distAdmmEps W t β x lam r i‖) :=
    fun i ↦ summable_norm_distAdmmEps_of_bounded hc hρ hW_rate hζ ht hβ hbdd_lp i
  have heps_lim : ∀ i : V, Tendsto (fun r : ℕ ↦ ‖distAdmmEps W t β x lam r i‖) atTop (𝓝 0) :=
    fun i ↦ (heps_sum i).tendsto_atTop_zero
  have heps_bdd : ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ (r : ℕ) (i : V), ‖distAdmmEps W t β x lam r i‖ ≤ E₀ := by
    have hle : ∀ i : V, ∃ Eᵢ : ℝ, ∀ r : ℕ, ‖distAdmmEps W t β x lam r i‖ ≤ Eᵢ := fun i ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((heps_lim i).eventually (Iic_mem_nhds zero_lt_one))
      refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun r ↦
        ‖distAdmmEps W t β x lam r i‖), fun r ↦ ?_⟩
      by_cases hr : r ≤ N
      · exact (Finset.le_sup' (fun s ↦ ‖distAdmmEps W t β x lam s i‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hr))).trans (le_max_right _ _)
      · exact (hN r (not_le.1 hr).le).trans (le_max_left _ _)
    choose Eᵢ hEᵢ using hle
    refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty Eᵢ), le_max_left _ _, fun r i ↦ ?_⟩
    exact (hEᵢ i r).trans ((Finset.le_sup' Eᵢ (Finset.mem_univ i)).trans (le_max_right _ _))
  obtain ⟨E₀, hE₀_nn, hE₀⟩ := heps_bdd
  let τ : ℝ≥0 := (nnrealParam V β)⁻¹
  let x0Ex : ℕ → E := fun m ↦ VariationalAnalysis.proximalOp g τ (centralAvg (x m) (lam m) β)
  let eta : ℕ → V → E := fun m i ↦ x0 (m + 1) i - x0Ex m
  have hx0_eq : ∀ (m : ℕ) (i : V),
      x0 (m + 1) i = VariationalAnalysis.proximalOp g τ (distAdmmY0 W t β x lam m i) := by
    intro m i
    have hmem := htraj.x0_mem_resolvent m i
    rwa [moreauYosidaResolvent_eq_singleton_of_isProperLscConvex hg_lsc_conv hparam,
      mem_singleton_iff] at hmem
  have heta_bound : ∀ (m : ℕ) (i : V), ‖eta m i‖ ≤ ‖distAdmmEps W t β x lam m i‖ := by
    intro m i
    have hlip := lipschitzWith_one_proximalOp_of_isProperLscConvex hg_lsc_conv hparam
    have hd := hlip.dist_le_mul (distAdmmY0 W t β x lam m i) (centralAvg (x m) (lam m) β)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hx0_eq m i] at hd
    simpa only [eta, x0Ex, distAdmmEps_apply] using hd
  have havg_bound : ∀ m : ℕ, ‖centralAvg (x m) (lam m) β‖ ≤ (1 + β⁻¹) * M := fun m ↦ by
    have hnode : ∀ v : V → E, (∀ i : V, ‖v i‖ ≤ M) → ‖nodeAvg v‖ ≤ M := fun v hv ↦ by
      rw [nodeAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcard_pos.le)]
      calc (Fintype.card V : ℝ)⁻¹ * ‖∑ j : V, v j‖
          ≤ (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ‖v j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hcard_pos.le)
        _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _j : V, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hv j)
              (inv_nonneg.2 hcard_pos.le)
        _ = M := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard_ne, one_mul]
    rw [centralAvg_def]
    calc ‖nodeAvg (x m) + β⁻¹ • nodeAvg (lam m)‖
        ≤ ‖nodeAvg (x m)‖ + ‖β⁻¹ • nodeAvg (lam m)‖ := norm_add_le _ _
      _ = ‖nodeAvg (x m)‖ + β⁻¹ * ‖nodeAvg (lam m)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hβ.le)]
      _ ≤ M + β⁻¹ * M := add_le_add (hnode (x m) fun i ↦ (hM m i).1)
          (mul_le_mul_of_nonneg_left (hnode (lam m) fun i ↦ (hM m i).2.1) (inv_nonneg.2 hβ.le))
      _ = (1 + β⁻¹) * M := by ring
  let C_x0 : ℝ := ‖VariationalAnalysis.proximalOp g τ 0‖ + (1 + β⁻¹) * M
  have hC_x0_nn : 0 ≤ C_x0 := by positivity
  have hx0Ex_bound : ∀ m : ℕ, ‖x0Ex m‖ ≤ C_x0 := fun m ↦ by
    have hlip := lipschitzWith_one_proximalOp_of_isProperLscConvex hg_lsc_conv hparam
    have hd := hlip.dist_le_mul (centralAvg (x m) (lam m) β) 0
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, sub_zero] at hd
    have htri : ‖x0Ex m‖ ≤ ‖x0Ex m - VariationalAnalysis.proximalOp g τ 0‖ +
        ‖VariationalAnalysis.proximalOp g τ 0‖ := by
      simpa using norm_add_le (x0Ex m - VariationalAnalysis.proximalOp g τ 0)
        (VariationalAnalysis.proximalOp g τ 0)
    linarith [havg_bound m]
  let C_a0 : ℝ := 2 * M + 2 * β * M + 2 * β * E₀
  have hC_a0_nn : 0 ≤ C_a0 := by positivity
  let C_step : ℝ := 4 * β * C_x0 + C_a0 + 2 * β * M
  have hC_step_nn : 0 ≤ C_step := by positivity
  let α : ℝ := (β - L) / 2 - L ^ 2 / β
  have hstep_desc : ∀ r : ℕ,
      ∑ i : V, (α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 +
        (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2) ≤
      (augLagrangianReal fᵢ g β (x (r + 1)) (lam (r + 1)) (x0 (r + 1)) -
        augLagrangianReal fᵢ g β (x (r + 2)) (lam (r + 2)) (x0 (r + 2))) +
      ∑ i : V, C_step * (‖distAdmmEps W t β x lam r i‖ +
        ‖distAdmmEps W t β x lam (r + 1) i‖) := by
    intro r
    let t0 : V → E := fun i ↦ (τ : ℝ)⁻¹ • (distAdmmY0 W t β x lam (r + 1) i - x0 (r + 2) i)
    have ht0 : ∀ i : V, t0 i ∈ VariationalAnalysis.innerLimitingSubdiff g (x0 (r + 2) i) :=
      fun i ↦ (prox_map_optimality_cond hproper.isProperPotential_g hparam
        (htraj.x0_mem_resolvent (r + 1) i)).2
    have hlem9 := aug_lag_consecutive_change_ge_one hL hproper hconv hLβ htraj
      (Nat.succ_le_succ (Nat.zero_le r)) t0 ht0
    have htau_inv : (τ : ℝ)⁻¹ = (Fintype.card V : ℝ) * β := by
      dsimp only [τ]
      rw [NNReal.coe_inv, inv_inv, coe_nnrealParam hβ.le]
    have ht0_scaled : ∀ i : V, (Fintype.card V : ℝ)⁻¹ • t0 i =
        β • (distAdmmY0 W t β x lam (r + 1) i - x0 (r + 2) i) := fun i ↦ by
      dsimp only [t0]
      rw [smul_smul, htau_inv, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    let a₀ : V → E := fun i ↦
      lam (r + 1) i + β • x (r + 1) i - β • x0Ex (r + 1) - (Fintype.card V : ℝ)⁻¹ • t0 i
    have ha₀_alt : ∀ i : V, a₀ i =
        (lam (r + 1) i + β • x (r + 1) i - β • centralAvg (x (r + 1)) (lam (r + 1)) β) +
          β • (eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i) := fun i ↦ by
      dsimp only [a₀]
      rw [ht0_scaled i]
      have hy0 : distAdmmY0 W t β x lam (r + 1) i =
          centralAvg (x (r + 1)) (lam (r + 1)) β + distAdmmEps W t β x lam (r + 1) i := by
        rw [distAdmmEps_apply, add_sub_cancel]
      have hx02 : x0 (r + 2) i = x0Ex (r + 1) + eta (r + 1) i := by
        dsimp only [eta]; abel
      rw [hy0, hx02]
      module
    have hsum_a₀ : ∑ i : V, a₀ i =
        β • ∑ i : V, (eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i) := by
      simp_rw [ha₀_alt]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum]
      have hzero : ∑ i : V,
          (lam (r + 1) i + β • x (r + 1) i - β • centralAvg (x (r + 1)) (lam (r + 1)) β) =
          0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
          Finset.sum_const, Finset.card_univ]
        have havg_eq : (Fintype.card V : ℝ) • (β • centralAvg (x (r + 1)) (lam (r + 1)) β) =
            ∑ i : V, lam (r + 1) i + β • ∑ i : V, x (r + 1) i := by
          rw [centralAvg_def, nodeAvg_def]
          simp only [smul_add, smul_smul]
          have hc1 : (Fintype.card V : ℝ) * (β * (Fintype.card V : ℝ)⁻¹) = β := by field_simp
          have hc2 : (Fintype.card V : ℝ) * (β * (β⁻¹ * (Fintype.card V : ℝ)⁻¹)) = 1 := by
            field_simp
          rw [hc1, hc2, one_smul, add_comm]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_comm β (Fintype.card V : ℝ), havg_eq, sub_self]
      rw [hzero, zero_add]
    have ha₀_bound : ∀ i : V, ‖a₀ i‖ ≤ C_a0 := fun i ↦ by
      rw [ha₀_alt i]
      have h1 : ‖lam (r + 1) i‖ ≤ M := (hM (r + 1) i).2.1
      have h2 : ‖β • x (r + 1) i‖ ≤ β * M := by
        rw [norm_smul, Real.norm_of_nonneg hβ.le]
        exact mul_le_mul_of_nonneg_left (hM (r + 1) i).1 hβ.le
      have h3 : ‖β • centralAvg (x (r + 1)) (lam (r + 1)) β‖ ≤ β * ((1 + β⁻¹) * M) := by
        rw [norm_smul, Real.norm_of_nonneg hβ.le]
        exact mul_le_mul_of_nonneg_left (havg_bound (r + 1)) hβ.le
      have h4 : ‖β • (eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i)‖ ≤
          β * (2 * E₀) := by
        rw [norm_smul, Real.norm_of_nonneg hβ.le]
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        calc ‖eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i‖
            ≤ ‖eta (r + 1) i‖ + ‖distAdmmEps W t β x lam (r + 1) i‖ := norm_sub_le _ _
          _ ≤ 2 * ‖distAdmmEps W t β x lam (r + 1) i‖ := by linarith [heta_bound (r + 1) i]
          _ ≤ 2 * E₀ := mul_le_mul_of_nonneg_left (hE₀ (r + 1) i) zero_le_two
      have htri : ‖(lam (r + 1) i + β • x (r + 1) i -
          β • centralAvg (x (r + 1)) (lam (r + 1)) β) +
          β • (eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i)‖ ≤
          (‖lam (r + 1) i‖ + ‖β • x (r + 1) i‖ +
            ‖β • centralAvg (x (r + 1)) (lam (r + 1)) β‖) +
          ‖β • (eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsimp : β * ((1 + β⁻¹) * M) = β * M + M := by
        field_simp [hβ.ne']
      dsimp only [C_a0]
      linarith [htri, hsimp]
    have hsplit :
        ∑ i : V,
          ⟪lam (r + 1) i - β • (x0 (r + 2) i - x (r + 1) i) - (Fintype.card V : ℝ)⁻¹ • t0 i,
            x0 (r + 1) i - x0 (r + 2) i⟫_ℝ =
        ⟪∑ i : V, a₀ i, x0Ex r - x0Ex (r + 1)⟫_ℝ +
          ∑ i : V, ⟪a₀ i, eta r i - eta (r + 1) i⟫_ℝ +
          ∑ i : V, ⟪-(β • eta (r + 1) i), x0 (r + 1) i - x0 (r + 2) i⟫_ℝ := by
      have hid_i : ∀ i : V,
          ⟪lam (r + 1) i - β • (x0 (r + 2) i - x (r + 1) i) - (Fintype.card V : ℝ)⁻¹ • t0 i,
            x0 (r + 1) i - x0 (r + 2) i⟫_ℝ =
          ⟪a₀ i, x0Ex r - x0Ex (r + 1)⟫_ℝ + ⟪a₀ i, eta r i - eta (r + 1) i⟫_ℝ +
            ⟪-(β • eta (r + 1) i), x0 (r + 1) i - x0 (r + 2) i⟫_ℝ := fun i ↦ by
        have hleft :
            lam (r + 1) i - β • (x0 (r + 2) i - x (r + 1) i) - (Fintype.card V : ℝ)⁻¹ • t0 i =
            a₀ i + -(β • eta (r + 1) i) := by
          dsimp only [a₀, eta]; module
        have hright : x0 (r + 1) i - x0 (r + 2) i =
            (x0Ex r - x0Ex (r + 1)) + (eta r i - eta (r + 1) i) := by
          dsimp only [eta]; module
        rw [hleft, inner_add_left]
        conv_lhs => arg 1; rw [hright, inner_add_right]
      simp_rw [hid_i, Finset.sum_add_distrib]
      conv_lhs => arg 1; arg 1; rw [← sum_inner]
    have hK1 : ⟪∑ i : V, a₀ i, x0Ex r - x0Ex (r + 1)⟫_ℝ ≤
        ∑ i : V, (4 * β * C_x0) * ‖distAdmmEps W t β x lam (r + 1) i‖ := by
      have hnorm_sum :
          ‖∑ i : V, a₀ i‖ ≤ ∑ i : V, 2 * β * ‖distAdmmEps W t β x lam (r + 1) i‖ := by
        rw [hsum_a₀, norm_smul, Real.norm_of_nonneg hβ.le]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hβ.le).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnd : ‖eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i‖ ≤
            2 * ‖distAdmmEps W t β x lam (r + 1) i‖ :=
          (norm_sub_le _ _).trans (by linarith [heta_bound (r + 1) i])
        calc β * ‖eta (r + 1) i - distAdmmEps W t β x lam (r + 1) i‖
            ≤ β * (2 * ‖distAdmmEps W t β x lam (r + 1) i‖) :=
              mul_le_mul_of_nonneg_left hnd hβ.le
          _ = 2 * β * ‖distAdmmEps W t β x lam (r + 1) i‖ := by ring
      have hx0_diff : ‖x0Ex r - x0Ex (r + 1)‖ ≤ 2 * C_x0 :=
        (norm_sub_le _ _).trans (by linarith [hx0Ex_bound r, hx0Ex_bound (r + 1)])
      calc ⟪∑ i : V, a₀ i, x0Ex r - x0Ex (r + 1)⟫_ℝ
          ≤ ‖∑ i : V, a₀ i‖ * ‖x0Ex r - x0Ex (r + 1)‖ := real_inner_le_norm _ _
        _ ≤ (∑ i : V, 2 * β * ‖distAdmmEps W t β x lam (r + 1) i‖) * (2 * C_x0) :=
            mul_le_mul hnorm_sum hx0_diff (norm_nonneg _) (by positivity)
        _ = ∑ i : V, (4 * β * C_x0) * ‖distAdmmEps W t β x lam (r + 1) i‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hK2 : ∑ i : V, ⟪a₀ i, eta r i - eta (r + 1) i⟫_ℝ ≤
        ∑ i : V, C_a0 * (‖distAdmmEps W t β x lam r i‖ +
          ‖distAdmmEps W t β x lam (r + 1) i‖) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heta_diff : ‖eta r i - eta (r + 1) i‖ ≤
          ‖distAdmmEps W t β x lam r i‖ + ‖distAdmmEps W t β x lam (r + 1) i‖ :=
        (norm_sub_le _ _).trans (add_le_add (heta_bound r i) (heta_bound (r + 1) i))
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul (ha₀_bound i) heta_diff (norm_nonneg _) hC_a0_nn)
    have hK3 : ∑ i : V, ⟪-(β • eta (r + 1) i), x0 (r + 1) i - x0 (r + 2) i⟫_ℝ ≤
        ∑ i : V, (2 * β * M) * ‖distAdmmEps W t β x lam (r + 1) i‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖-(β • eta (r + 1) i)‖ ≤ β * ‖distAdmmEps W t β x lam (r + 1) i‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hβ.le]
        exact mul_le_mul_of_nonneg_left (heta_bound (r + 1) i) hβ.le
      have h2 : ‖x0 (r + 1) i - x0 (r + 2) i‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [(hM (r + 1) i).2.2, (hM (r + 2) i).2.2])
      calc ⟪-(β • eta (r + 1) i), x0 (r + 1) i - x0 (r + 2) i⟫_ℝ
          ≤ ‖-(β • eta (r + 1) i)‖ * ‖x0 (r + 1) i - x0 (r + 2) i‖ := real_inner_le_norm _ _
        _ ≤ (β * ‖distAdmmEps W t β x lam (r + 1) i‖) * (2 * M) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (2 * β * M) * ‖distAdmmEps W t β x lam (r + 1) i‖ := by ring
    have hzeta_le :
        ∑ i : V,
          ⟪lam (r + 1) i - β • (x0 (r + 2) i - x (r + 1) i) - (Fintype.card V : ℝ)⁻¹ • t0 i,
            x0 (r + 1) i - x0 (r + 2) i⟫_ℝ ≤
        ∑ i : V, C_step * (‖distAdmmEps W t β x lam r i‖ +
          ‖distAdmmEps W t β x lam (r + 1) i‖) := by
      rw [hsplit]
      have hadd := add_le_add (add_le_add hK1 hK2) hK3
      refine hadd.trans ?_
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb1 : (4 * β * C_x0) * ‖distAdmmEps W t β x lam (r + 1) i‖ ≤
          (4 * β * C_x0) *
            (‖distAdmmEps W t β x lam r i‖ + ‖distAdmmEps W t β x lam (r + 1) i‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
      have hb3 : (2 * β * M) * ‖distAdmmEps W t β x lam (r + 1) i‖ ≤
          (2 * β * M) *
            (‖distAdmmEps W t β x lam r i‖ + ‖distAdmmEps W t β x lam (r + 1) i‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
      dsimp only [C_step]
      linarith
    have hsum_lhs :
        ∑ i : V, (α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 +
          (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2) =
        -(∑ i : V, -(α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2) -
          ∑ i : V, (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    rw [hsum_lhs]
    linarith [hlem9, hzeta_le]
  let gamma : ℕ → ℝ := fun r ↦
    ∑ i : V, C_step * (‖distAdmmEps W t β x lam r i‖ + ‖distAdmmEps W t β x lam (r + 1) i‖)
  have hgamma_nn : ∀ r : ℕ, 0 ≤ gamma r := fun r ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg hC_step_nn
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hgamma_sum : Summable gamma := by
    refine summable_sum fun i _ ↦ ?_
    exact (((heps_sum i).add ((summable_nat_add_iff 1).2 (heps_sum i)))).mul_left C_step
  obtain ⟨L_low, hL_low⟩ := aug_lag_real_bdd_of_bounded hL hproper hconv hlsc hβ.le ⟨M, hM⟩
  have hx0_fin : ∀ (m : ℕ) (i : V), g (x0 (m + 1) i) ≠ ⊥ ∧ g (x0 (m + 1) i) ≠ ⊤ := fun m i ↦
    apply_ne_top_of_mem_moreauYosidaResolvent_of_proper hproper.isProperPotential_g hparam
      (htraj.x0_mem_resolvent m i)
  let term : ℕ → ℝ := fun r ↦
    ∑ i : V, (α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 +
      (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2)
  have hterm_nn : ∀ r : ℕ, 0 ≤ term r := fun r ↦
    Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg hα.le (sq_nonneg _))
      (mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _))
  have hterm_sum : Summable term := by
    refine summable_of_sum_range_le hterm_nn (c :=
      augLagrangianReal fᵢ g β (x 1) (lam 1) (x0 1) - L_low + ∑' r : ℕ, gamma r) fun T ↦ ?_
    have htele :
        ∑ r ∈ Finset.range T,
          (augLagrangianReal fᵢ g β (x (r + 1)) (lam (r + 1)) (x0 (r + 1)) -
            augLagrangianReal fᵢ g β (x (r + 2)) (lam (r + 2)) (x0 (r + 2))) =
        augLagrangianReal fᵢ g β (x 1) (lam 1) (x0 1) -
          augLagrangianReal fᵢ g β (x (T + 1)) (lam (T + 1)) (x0 (T + 1)) := by
      induction T with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hsum_le :
        ∑ r ∈ Finset.range T, term r ≤
          (augLagrangianReal fᵢ g β (x 1) (lam 1) (x0 1) -
            augLagrangianReal fᵢ g β (x (T + 1)) (lam (T + 1)) (x0 (T + 1))) +
          ∑ r ∈ Finset.range T, gamma r := by
      rw [← htele, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ ↦ hstep_desc r
    have hlow_T : L_low ≤ augLagrangianReal fᵢ g β (x (T + 1)) (lam (T + 1)) (x0 (T + 1)) :=
      hL_low (T + 1) (hx0_fin T)
    have hgamma_le : ∑ r ∈ Finset.range T, gamma r ≤ ∑' r : ℕ, gamma r :=
      hgamma_sum.sum_le_tsum (Finset.range T) (fun r _ ↦ hgamma_nn r)
    linarith
  have hterm_lim : Tendsto term atTop (𝓝 0) := hterm_sum.tendsto_atTop_zero
  have hlim_x : ∀ i : V, Tendsto (fun r ↦ x (r + 1) i - x r i) atTop (𝓝 0) := fun i ↦ by
    have hsq_lim : Tendsto (fun r ↦ ‖x (r + 2) i - x (r + 1) i‖ ^ 2) atTop (𝓝 0) := by
      have h0 : ∀ r : ℕ, 0 ≤ ‖x (r + 2) i - x (r + 1) i‖ ^ 2 := fun _ ↦ sq_nonneg _
      have hle : ∀ r : ℕ, ‖x (r + 2) i - x (r + 1) i‖ ^ 2 ≤ α⁻¹ * term r := fun r ↦ by
        have hsingle : α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 ≤ term r := by
          have h1 : α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 ≤
              α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 +
                (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _))
          have h2 : α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 +
              (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 ≤
              ∑ j : V, (α * ‖x (r + 2) j - x (r + 1) j‖ ^ 2 +
                (β / 2) * ‖x0 (r + 2) j - x0 (r + 1) j‖ ^ 2) :=
            Finset.single_le_sum
              (f := fun j : V ↦ α * ‖x (r + 2) j - x (r + 1) j‖ ^ 2 +
                (β / 2) * ‖x0 (r + 2) j - x0 (r + 1) j‖ ^ 2)
              (fun j _ ↦ add_nonneg (mul_nonneg hα.le (sq_nonneg _))
                (mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)))
              (Finset.mem_univ i)
          exact h1.trans h2
        rw [← mul_le_mul_iff_right₀ (inv_pos.2 hα)] at hsingle
        have hinv : α⁻¹ * (α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2) =
            ‖x (r + 2) i - x (r + 1) i‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
        rw [hinv] at hsingle
        exact hsingle
      exact squeeze_zero h0 hle (by simpa [mul_zero] using hterm_lim.const_mul α⁻¹)
    have hnorm_lim : Tendsto (fun r ↦ ‖x (r + 2) i - x (r + 1) i‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hlim_shift : Tendsto (fun r ↦ x (r + 2) i - x (r + 1) i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim
    exact (tendsto_add_atTop_iff_nat 1).1 hlim_shift
  have hlim_x0 : ∀ i : V, Tendsto (fun r ↦ x0 (r + 1) i - x0 r i) atTop (𝓝 0) := fun i ↦ by
    have hsq_lim : Tendsto (fun r ↦ ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2) atTop (𝓝 0) := by
      have h0 : ∀ r : ℕ, 0 ≤ ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 := fun _ ↦ sq_nonneg _
      have hle : ∀ r : ℕ, ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 ≤ (β / 2)⁻¹ * term r := fun r ↦ by
        have hsingle : (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 ≤ term r := by
          have h1 : (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 ≤
              α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 +
                (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 :=
            le_add_of_nonneg_left (mul_nonneg hα.le (sq_nonneg _))
          have h2 : α * ‖x (r + 2) i - x (r + 1) i‖ ^ 2 +
              (β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 ≤
              ∑ j : V, (α * ‖x (r + 2) j - x (r + 1) j‖ ^ 2 +
                (β / 2) * ‖x0 (r + 2) j - x0 (r + 1) j‖ ^ 2) :=
            Finset.single_le_sum
              (f := fun j : V ↦ α * ‖x (r + 2) j - x (r + 1) j‖ ^ 2 +
                (β / 2) * ‖x0 (r + 2) j - x0 (r + 1) j‖ ^ 2)
              (fun j _ ↦ add_nonneg (mul_nonneg hα.le (sq_nonneg _))
                (mul_nonneg (div_nonneg hβ.le zero_le_two) (sq_nonneg _)))
              (Finset.mem_univ i)
          exact h1.trans h2
        have hβ2 : 0 < β / 2 := half_pos hβ
        have hmul := mul_le_mul_of_nonneg_left hsingle (inv_pos.2 hβ2).le
        have hinv : (β / 2)⁻¹ * ((β / 2) * ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2) =
            ‖x0 (r + 2) i - x0 (r + 1) i‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hβ2.ne', one_mul]
        linarith
      exact squeeze_zero h0 hle (by simpa [mul_zero] using hterm_lim.const_mul (β / 2)⁻¹)
    have hnorm_lim : Tendsto (fun r ↦ ‖x0 (r + 2) i - x0 (r + 1) i‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hlim_shift : Tendsto (fun r ↦ x0 (r + 2) i - x0 (r + 1) i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim
    exact (tendsto_add_atTop_iff_nat 1).1 hlim_shift
  have hlim_lam : ∀ i : V, Tendsto (fun r ↦ lam (r + 1) i - lam r i) atTop (𝓝 0) := fun i ↦ by
    have hnorm_lim : Tendsto (fun r ↦ ‖lam (r + 2) i - lam (r + 1) i‖) atTop (𝓝 0) := by
      have hle : ∀ r : ℕ, ‖lam (r + 2) i - lam (r + 1) i‖ ≤ L * ‖x (r + 2) i - x (r + 1) i‖ :=
        fun r ↦ by
        have hg1 := htraj.grad_add_dual_eq_zero hL r i
        have hg2 := htraj.grad_add_dual_eq_zero hL (r + 1) i
        rw [eq_neg_of_add_eq_zero_right hg2, eq_neg_of_add_eq_zero_right hg1, neg_sub_neg,
          norm_sub_rev (x (r + 2) i) (x (r + 1) i)]
        exact (hL.hasLipschitzGrad i).lipschitz (x (r + 1) i) (x (r + 2) i)
      have hx_norm := tendsto_zero_iff_norm_tendsto_zero.1
        ((tendsto_add_atTop_iff_nat 1).2 (hlim_x i))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
        (by simpa [mul_zero] using hx_norm.const_mul L)
    have hlim_shift : Tendsto (fun r ↦ lam (r + 2) i - lam (r + 1) i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim
    exact (tendsto_add_atTop_iff_nat 1).1 hlim_shift
  have hlim_gap : ∀ i : V, Tendsto (fun r ↦ x0 r i - x r i) atTop (𝓝 0) := fun i ↦ by
    have heq : (fun r ↦ x0 (r + 1) i - x (r + 1) i) =
        fun r ↦ -(β⁻¹ • (lam (r + 1) i - lam r i)) := funext fun r ↦ by
      have hdual := htraj.dual_update r i
      rw [hdual, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, neg_sub]
    have hshift : Tendsto (fun r ↦ x0 (r + 1) i - x (r + 1) i) atTop (𝓝 0) := by
      rw [heq]
      simpa using ((hlim_lam i).const_smul β⁻¹).neg
    exact (tendsto_add_atTop_iff_nat 1).1 hshift
  refine ⟨hlim_x, hlim_x0, hlim_lam, hlim_gap, ?_⟩
  let seq : ℕ → (V → E) × (V → E) × (V → E) := fun r ↦ (x r, lam r, x0 r)
  let Λstar : Set ((V → E) × (V → E) × (V → E)) := {z | MapClusterPt z atTop seq}
  let K : Set ((V → E) × (V → E) × (V → E)) := Metric.closedBall 0 M
  have hK : IsCompact K := isCompact_closedBall _ _
  have hseq_K : ∀ r : ℕ, seq r ∈ K := fun r ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg hM_nn).2 fun i ↦ (hM r i).1)
      (max_le ((pi_norm_le_iff_of_nonneg hM_nn).2 fun i ↦ (hM r i).2.1)
        ((pi_norm_le_iff_of_nonneg hM_nn).2 fun i ↦ (hM r i).2.2))
  have hΛ_ne : Λstar.Nonempty := by
    obtain ⟨z, _, hz⟩ :=
      hK.exists_mapClusterPt (f := atTop) (Filter.tendsto_principal.2 (Eventually.of_forall hseq_K))
    exact ⟨z, hz⟩
  have hΛ_sub : Λstar ⊆ K := fun z hz ↦
    Metric.isClosed_closedBall.mem_of_mapClusterPt hz (Eventually.of_forall hseq_K)
  have hΛ_cpt : IsCompact Λstar :=
    hK.of_isClosed_subset (isClosed_setOf_mapClusterPt atTop seq) hΛ_sub
  have hnhds : Tendsto seq atTop (𝓝ˢ Λstar) :=
    hK.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall hseq_K) fun _ _ hz ↦ hz
  have hdist_lim : Tendsto (fun r ↦ Metric.infDist (seq r) Λstar) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun _ ha ↦ Eventually.of_forall fun r ↦ ha.trans_le Metric.infDist_nonneg,
      fun ε hε ↦ ?_⟩
    have hU : {z | Metric.infDist z Λstar < ε} ∈ 𝓝ˢ Λstar :=
      (isOpen_lt (Metric.continuous_infDist_pt Λstar) continuous_const).mem_nhdsSet.2
        fun z hz ↦ by simpa [Metric.infDist_zero_of_mem hz] using hε
    exact hnhds hU
  exact ⟨hΛ_ne, hΛ_cpt, hdist_lim⟩

/-- Graph-rate form of asymptotic stationarity: for any connected graph `G` and doubly stochastic
graph weight matrix `W`, there exist geometric rate constants `(c, ρ)` such that every bounded
distributed ADMM trajectory under a matching logarithmic schedule has vanishing successive iterate
differences and approaches its nonempty compact cluster-point set. -/
theorem asymtotically_fixed_vars_of_graph {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {G : SimpleGraph V} (hG : G.Connected) {W : Matrix V V ℝ}
    (hW_ds : W ∈ doublyStochastic ℝ V) (hW_wt : IsGraphWeightMatrix G W) :
    ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m) ∧
      ∀ {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal},
        SmoothLocalObjectives L fᵢ → ProperAndLowerBounded fᵢ g →
        ConvexRegularizer g → LowerSemicontinuous g →
        0 < β → 0 < (β - L) / 2 - L ^ 2 / β →
        ∀ {ζ : ℝ} {t : ℕ → ℕ} {x lam x0 : ℕ → V → E},
          0 < ζ → IsLogConsensusSchedule c ρ ζ t →
          IsDistributedAdmmTraj W t fᵢ g β x lam x0 →
          (∃ M : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ M ∧ ‖lam r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M) →
          (∀ i : V, Tendsto (fun r ↦ x (r + 1) i - x r i) atTop (𝓝 0)) ∧
            (∀ i : V, Tendsto (fun r ↦ x0 (r + 1) i - x0 r i) atTop (𝓝 0)) ∧
            (∀ i : V, Tendsto (fun r ↦ lam (r + 1) i - lam r i) atTop (𝓝 0)) ∧
            (∀ i : V, Tendsto (fun r ↦ x0 r i - x r i) atTop (𝓝 0)) ∧
            let Λstar : Set ((V → E) × (V → E) × (V → E)) :=
              {z | MapClusterPt z atTop (fun r ↦ (x r, lam r, x0 r))}
            Λstar.Nonempty ∧ IsCompact Λstar ∧
              Tendsto (fun r ↦ Metric.infDist (x r, lam r, x0 r) Λstar) atTop (𝓝 0) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨c, hc, ρ, hρ, hW_rate⟩ := fix_graph_consensus_rate hG hW_ds hW_wt
  refine ⟨c, hc, ρ, hρ, hW_rate, ?_⟩
  intro L β fᵢ g hL hproper hconv hlsc hβ hα ζ t x lam x0 hζ ht htraj hbdd
  exact asymtotically_fixed_vars hL hproper hconv hlsc hβ hα htraj hbdd hc hρ hW_rate hζ ht

end AsymptoticConvergence

/-! ### 5. Main Convergence Theorem (Repaired Theorem 7) -/

section MainConvergenceTheorem

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-- Distributed ADMM KKT convergence: when all `fᵢ` are `L`-smooth, `g` is proper, convex, and
lower semicontinuous, `totalObj fᵢ g` is lower bounded, `0 < β`, `(β - L) / 2 - L ^ 2 / β > 0`,
`(x, lam, x0)` is a bounded distributed ADMM trajectory, and `W` satisfies a geometric consensus
rate `(c, ρ)` with a matching logarithmic schedule, every cluster point `(xStar, lamStar, x0Star)`
satisfies `IsKKTPoint fᵢ g xStar lamStar x0Star`. -/
theorem main_theorem_sync {V E : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {W : Matrix V V ℝ} {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hconv : ConvexRegularizer g) (hlsc : LowerSemicontinuous g)
    (hβ : 0 < β) (hα : 0 < (β - L) / 2 - L ^ 2 / β)
    {t : ℕ → ℕ} {x lam x0 : ℕ → V → E}
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (hbdd : ∃ M : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ M ∧ ‖lam r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M)
    {c ρ ζ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hW_rate : ∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m)
    (hζ : 0 < ζ) (ht : IsLogConsensusSchedule c ρ ζ t)
    {xStar lamStar x0Star : V → E}
    (hcluster : MapClusterPt (xStar, lamStar, x0Star) atTop (fun r ↦ (x r, lam r, x0 r))) :
    IsKKTPoint fᵢ g xStar lamStar x0Star := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hM_nn : 0 ≤ M := (norm_nonneg (x 0 i₀)).trans (hM 0 i₀).1
  have hparam : 0 < (nnrealParam V β)⁻¹ := inv_pos.2 (nnrealParam_pos hβ)
  have hg_lsc_conv : IsProperLscConvex g := isProperLscConvex_of_assumptions hproper hconv hlsc
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  obtain ⟨hlim_x, _, hlim_lam, hlim_gap, -⟩ :=
    asymtotically_fixed_vars hL hproper hconv hlsc hβ hα htraj ⟨M, hM⟩
      hc hρ hW_rate hζ ht
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcluster.tendsto_subseq
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1) - 1
  have hψ_succ : ∀ k : ℕ, ψ k + 1 = φ (k + 1) := fun k ↦ by
    have hpos : 1 ≤ φ (k + 1) := (Nat.zero_le (φ 0)).trans_lt (hφ_mono (Nat.succ_pos k))
    exact Nat.sub_add_cancel hpos
  have hψ_top : Tendsto ψ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.1 (hφ_mono.tendsto_atTop)) (N + 1)
    exact ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK (k + 1) (Nat.le_add_right_of_le hk))⟩
  have hsub_lim :
      Tendsto (fun k ↦ (x (ψ k + 1), lam (ψ k + 1), x0 (ψ k + 1))) atTop
        (𝓝 (xStar, lamStar, x0Star)) := by
    simpa only [Function.comp_def, hψ_succ] using hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hx1_lim : ∀ i : V, Tendsto (fun k ↦ x (ψ k + 1) i) atTop (𝓝 (xStar i)) := fun i ↦
    ((continuous_apply i).tendsto xStar).comp ((continuous_fst.tendsto _).comp hsub_lim)
  have hlam1_lim : ∀ i : V, Tendsto (fun k ↦ lam (ψ k + 1) i) atTop (𝓝 (lamStar i)) := fun i ↦
    ((continuous_apply i).tendsto lamStar).comp
      ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hsub_lim))
  have hx01_lim : ∀ i : V, Tendsto (fun k ↦ x0 (ψ k + 1) i) atTop (𝓝 (x0Star i)) := fun i ↦
    ((continuous_apply i).tendsto x0Star).comp
      ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hsub_lim))
  have hx0_lim : ∀ i : V, Tendsto (fun k ↦ x (ψ k) i) atTop (𝓝 (xStar i)) := fun i ↦ by
    have hdiff := (hlim_x i).comp hψ_top
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using (hx1_lim i).sub hdiff
  have hlam0_lim : ∀ i : V, Tendsto (fun k ↦ lam (ψ k) i) atTop (𝓝 (lamStar i)) := fun i ↦ by
    have hdiff := (hlim_lam i).comp hψ_top
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using (hlam1_lim i).sub hdiff
  have hKKT1 : ∀ i : V, gradient (fᵢ i) (xStar i) + lamStar i = 0 := fun i ↦ by
    have hgrad_cont := (hL.hasLipschitzGrad i).continuous_grad
    have hlim := ((hgrad_cont.tendsto (xStar i)).comp (hx1_lim i)).add (hlam1_lim i)
    have hzero : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 (gradient (fᵢ i) (xStar i) + lamStar i)) :=
      hlim.congr fun k ↦ htraj.grad_add_dual_eq_zero hL (ψ k) i
    exact (tendsto_nhds_unique tendsto_const_nhds hzero).symm
  have hx0_eq_x : ∀ i : V, x0Star i = xStar i := fun i ↦ by
    have hdiff_lim : Tendsto (fun k ↦ x0 (ψ k + 1) i - x (ψ k + 1) i) atTop
        (𝓝 (x0Star i - xStar i)) := (hx01_lim i).sub (hx1_lim i)
    have hgap1 : Tendsto (fun k ↦ x0 (ψ k + 1) i - x (ψ k + 1) i) atTop (𝓝 0) :=
      ((hlim_gap i).comp (tendsto_add_atTop_nat 1)).comp hψ_top
    exact sub_eq_zero.1 (tendsto_nhds_unique hdiff_lim hgap1)
  have hbdd_lp : ∃ M' : ℝ, ∀ r : ℕ, ‖WithLp.toLp 2 (x r)‖ ≤ M' ∧ ‖WithLp.toLp 2 (lam r)‖ ≤ M' :=
    ⟨Real.sqrt (Fintype.card V) * M, fun r ↦
      ⟨norm_toLp_le_sqrt_card_mul hM_nn fun i ↦ (hM r i).1,
       norm_toLp_le_sqrt_card_mul hM_nn fun i ↦ (hM r i).2.1⟩⟩
  have heps_lim : ∀ i : V, Tendsto (fun k ↦ distAdmmEps W t β x lam (ψ k) i) atTop (𝓝 0) :=
    fun i ↦ tendsto_zero_iff_norm_tendsto_zero.2
      ((tendsto_norm_distAdmmEps_zero_of_bounded hc hρ hW_rate hζ ht hβ hbdd_lp i).comp hψ_top)
  let τ : ℝ≥0 := (nnrealParam V β)⁻¹
  let x0Lim : E := VariationalAnalysis.proximalOp g τ (centralAvg xStar lamStar β)
  have hx0Star_eq : ∀ i : V, x0Star i = x0Lim := fun i ↦ by
    have havg_lim :
        Tendsto (fun k ↦ centralAvg (x (ψ k)) (lam (ψ k)) β) atTop
          (𝓝 (centralAvg xStar lamStar β)) := by
      have hxsum : Tendsto (fun k ↦ ∑ j : V, x (ψ k) j) atTop (𝓝 (∑ j : V, xStar j)) :=
        tendsto_finset_sum_nhds Finset.univ fun j _ ↦ hx0_lim j
      have hlsum : Tendsto (fun k ↦ ∑ j : V, lam (ψ k) j) atTop (𝓝 (∑ j : V, lamStar j)) :=
        tendsto_finset_sum_nhds Finset.univ fun j _ ↦ hlam0_lim j
      simpa only [centralAvg_def, nodeAvg_def] using
        (hxsum.const_smul (Fintype.card V : ℝ)⁻¹).add
          ((hlsum.const_smul (Fintype.card V : ℝ)⁻¹).const_smul β⁻¹)
    have hy0_lim :
        Tendsto (fun k ↦ distAdmmY0 W t β x lam (ψ k) i) atTop
          (𝓝 (centralAvg xStar lamStar β)) := by
      have heq : (fun k ↦ distAdmmY0 W t β x lam (ψ k) i) =
          fun k ↦ centralAvg (x (ψ k)) (lam (ψ k)) β + distAdmmEps W t β x lam (ψ k) i :=
        funext fun k ↦ by rw [distAdmmEps_apply, add_sub_cancel]
      rw [heq]
      simpa using havg_lim.add (heps_lim i)
    have hprox_cont := continuous_proximalOp_of_isProperLscConvex hg_lsc_conv hparam
    have hprox_lim : Tendsto (fun k ↦ x0 (ψ k + 1) i) atTop (𝓝 x0Lim) := by
      refine ((hprox_cont.tendsto (centralAvg xStar lamStar β)).comp hy0_lim).congr fun k ↦ ?_
      have hmem := htraj.x0_mem_resolvent (ψ k) i
      rw [moreauYosidaResolvent_eq_singleton_of_isProperLscConvex hg_lsc_conv hparam,
        mem_singleton_iff] at hmem
      exact hmem.symm
    exact tendsto_nhds_unique (hx01_lim i) hprox_lim
  have hKKT3 : ∀ i j : V, x0Star i = xStar i ∧ xStar i = xStar j := fun i j ↦
    ⟨hx0_eq_x i, by rw [← hx0_eq_x i, ← hx0_eq_x j, hx0Star_eq i, hx0Star_eq j]⟩
  have hKKT2 : ∀ i : V,
      (∑ j : V, lamStar j) ∈ VariationalAnalysis.innerLimitingSubdiff g (x0Star i) := fun i ↦ by
    have hmem_res : x0Star i ∈ TauCeti.moreauYosidaResolvent g τ (centralAvg xStar lamStar β) := by
      rw [moreauYosidaResolvent_eq_singleton_of_isProperLscConvex hg_lsc_conv hparam,
        mem_singleton_iff]
      exact hx0Star_eq i
    have hsub := (prox_map_optimality_cond hproper.isProperPotential_g hparam hmem_res).2
    have hxStar_const : nodeAvg xStar = x0Star i := by
      have heq : xStar = fun _ : V ↦ x0Star i := funext fun j ↦ by
        rw [← (hKKT3 i j).2, ← hx0_eq_x i]
      rw [heq, nodeAvg_const]
    have hscaled : (τ : ℝ)⁻¹ • (centralAvg xStar lamStar β - x0Star i) = ∑ j : V, lamStar j := by
      dsimp only [τ]
      rw [NNReal.coe_inv, inv_inv, coe_nnrealParam hβ.le, centralAvg_def, hxStar_const,
        add_sub_cancel_left, smul_smul, mul_assoc, mul_inv_cancel₀ hβ.ne', mul_one, nodeAvg_def,
        smul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
    rwa [hscaled] at hsub
  exact isKKTPoint_iff_sum_dual_mem.2 ⟨hKKT1, hKKT2, hKKT3⟩

/-- Subsequence formulation of KKT convergence along any `StrictMono φ` subsequence under the
smoothness, convexity, lower semicontinuity, penalty, boundedness, and logarithmic schedule
hypotheses. -/
theorem main_theorem_sync_subseq {V E : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {W : Matrix V V ℝ} {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hconv : ConvexRegularizer g) (hlsc : LowerSemicontinuous g)
    (hβ : 0 < β) (hα : 0 < (β - L) / 2 - L ^ 2 / β)
    {t : ℕ → ℕ} {x lam x0 : ℕ → V → E}
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (hbdd : ∃ M : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ M ∧ ‖lam r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M)
    {c ρ ζ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hW_rate : ∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m)
    (hζ : 0 < ζ) (ht : IsLogConsensusSchedule c ρ ζ t)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar lamStar x0Star : V → E}
    (hlim : Tendsto (fun k ↦ (x (φ k), lam (φ k), x0 (φ k))) atTop
      (𝓝 (xStar, lamStar, x0Star))) :
    IsKKTPoint fᵢ g xStar lamStar x0Star :=
  main_theorem_sync hL hproper hconv hlsc hβ hα htraj hbdd hc hρ hW_rate hζ ht
    (hlim.mapClusterPt.of_comp hφ.tendsto_atTop)

/-- Existence of a KKT cluster point along any bounded distributed ADMM trajectory under the
smoothness, convexity, lower semicontinuity, penalty, and logarithmic schedule hypotheses. -/
theorem exists_kkt_clusterPt_of_bounded {V E : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {W : Matrix V V ℝ} {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal}
    (hL : SmoothLocalObjectives L fᵢ) (hproper : ProperAndLowerBounded fᵢ g)
    (hconv : ConvexRegularizer g) (hlsc : LowerSemicontinuous g)
    (hβ : 0 < β) (hα : 0 < (β - L) / 2 - L ^ 2 / β)
    {t : ℕ → ℕ} {x lam x0 : ℕ → V → E}
    (htraj : IsDistributedAdmmTraj W t fᵢ g β x lam x0)
    (hbdd : ∃ M : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ M ∧ ‖lam r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M)
    {c ρ ζ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hW_rate : ∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m)
    (hζ : 0 < ζ) (ht : IsLogConsensusSchedule c ρ ζ t) :
    ∃ xStar lamStar x0Star : V → E,
      MapClusterPt (xStar, lamStar, x0Star) atTop (fun r ↦ (x r, lam r, x0 r)) ∧
        IsKKTPoint fᵢ g xStar lamStar x0Star := by
  obtain ⟨_, _, _, _, ⟨⟨xStar, lamStar, x0Star⟩, hz⟩, _, _⟩ :=
    asymtotically_fixed_vars hL hproper hconv hlsc hβ hα htraj hbdd
      hc hρ hW_rate hζ ht
  exact ⟨xStar, lamStar, x0Star, hz,
    main_theorem_sync hL hproper hconv hlsc hβ hα htraj hbdd
      hc hρ hW_rate hζ ht hz⟩

/-- Graph-rate form of distributed ADMM KKT convergence: for any connected graph `G` and doubly
stochastic graph weight matrix `W`, `fix_graph_consensus_rate` supplies geometric rate constants
`(c, ρ)` for which any matching logarithmic schedule ensures every cluster point of a bounded
trajectory `(x r, lam r, x0 r)` is a KKT point. -/
theorem main_theorem_sync_of_graph {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {G : SimpleGraph V} (hG : G.Connected) {W : Matrix V V ℝ}
    (hW_ds : W ∈ doublyStochastic ℝ V) (hW_wt : IsGraphWeightMatrix G W) :
    ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ m ≥ 1, ‖W ^ m - Matrix.completeConsensus V‖ ≤ c * ρ ^ m) ∧
      ∀ {L β : ℝ} {fᵢ : V → E → ℝ} {g : E → EReal},
        SmoothLocalObjectives L fᵢ → ProperAndLowerBounded fᵢ g →
        ConvexRegularizer g → LowerSemicontinuous g →
        0 < β → 0 < (β - L) / 2 - L ^ 2 / β →
        ∀ {ζ : ℝ} {t : ℕ → ℕ} {x lam x0 : ℕ → V → E},
          0 < ζ → IsLogConsensusSchedule c ρ ζ t →
          IsDistributedAdmmTraj W t fᵢ g β x lam x0 →
          (∃ M : ℝ, ∀ (r : ℕ) (i : V), ‖x r i‖ ≤ M ∧ ‖lam r i‖ ≤ M ∧ ‖x0 r i‖ ≤ M) →
          ∀ {xStar lamStar x0Star : V → E},
            MapClusterPt (xStar, lamStar, x0Star) atTop (fun r ↦ (x r, lam r, x0 r)) →
            IsKKTPoint fᵢ g xStar lamStar x0Star := by
  have : Nonempty V := hG.nonempty
  obtain ⟨c, hc, ρ, hρ, hW_rate⟩ := fix_graph_consensus_rate hG hW_ds hW_wt
  refine ⟨c, hc, ρ, hρ, hW_rate, ?_⟩
  intro L β fᵢ g hL hproper hconv hlsc hβ hα ζ t x lam x0 hζ ht htraj hbdd xStar lamStar x0Star hcl
  exact main_theorem_sync hL hproper hconv hlsc hβ hα htraj hbdd hc hρ hW_rate hζ ht hcl

end MainConvergenceTheorem

end Papers.arxiv_2312_03958
