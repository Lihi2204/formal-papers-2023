module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.WithBot
public import Papers.arxiv_2305_00232.AprioriEstimates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Discrepancy Principle, Sequential Parameter Choice, and Main Convergence Theorem

Formalizes Section 4, the sequential discrepancy principle of
Section 6, and Section 7.5 of
`arXiv:2305.00232v1`. All proofs use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_00232.withTopRpowNeg`, `Papers.arxiv_2305_00232.discrepancyApprox`,
  `Papers.arxiv_2305_00232.IsDiscrepancyParam`
* `Papers.arxiv_2305_00232.sequentialDiscrepancy`,
  `Papers.arxiv_2305_00232.sequentialDiscrepancy_spec`,
  `Papers.arxiv_2305_00232.exists_isDiscrepancyParam`
* `Papers.arxiv_2305_00232.upardel_norma_lemma`
* `Papers.arxiv_2305_00232.upardel_cor_noSmoothness`, `upardel_cor_holder`,
  `upardel_cor_lowOrder`
* `Papers.arxiv_2305_00232.upardel_cor_b_noSmoothness`, `upardel_cor_b_holder`,
  `upardel_cor_b_lowOrder`
* `Papers.arxiv_2305_00232.discrepancy_main_result_noSmoothness`,
  `discrepancy_main_result_holder`, `discrepancy_main_result_lowOrder`, `discrepancy_main_result`

## Formalization notes

* Feasibility of Algorithm `\ref{th:discrepancy-def}` (`exists_isDiscrepancyParam`, Remark 9(b))
  and termination/correctness of the Section 6 sequential discrepancy rule
  (`sequentialDiscrepancy_spec`) depend on the `lim_{α → 0⁺} ‖F(u_α^δ) - fδ‖ ≤ e_r δ` bound of
  Proposition `\ref{th:misfit-behavior}`, which requires `u† ∈ closure (range G)` (omitted from
  Assumption `\ref{th:main_assump}`; counterexamples in `Papers.arxiv_2305_00232.ErrataNonDense`,
  and see `Papers/arxiv_2305_00232/README.md`, Formalization Notes, Item 3).
-/

public section
noncomputable section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2305_00232

/-! ### 1. Discrepancy Principle Definitions and API -/

section DiscrepancyDefs

/-- Extension of `α ↦ α ^ (-q)` to `WithTop ℝ`, taking the value `0` at `⊤` (`∞ ^ (-q) = 0`). -/
def withTopRpowNeg (x : WithTop ℝ) (q : ℝ) : ℝ :=
  match x with
  | ⊤ => 0
  | (a : ℝ) => a ^ (-q)

/-- Definitional unfolding of `withTopRpowNeg`. -/
theorem withTopRpowNeg_def (x : WithTop ℝ) (q : ℝ) :
    withTopRpowNeg x q = match x with | ⊤ => 0 | (a : ℝ) => a ^ (-q) := by
  rw [withTopRpowNeg.eq_def]; cases x <;> rfl

/-- Evaluation of `withTopRpowNeg` at `⊤`. -/
@[simp, grind =]
theorem withTopRpowNeg_top (q : ℝ) : withTopRpowNeg ⊤ q = 0 := by rw [withTopRpowNeg_def]

/-- Evaluation of `withTopRpowNeg` at a finite real parameter `(a : WithTop ℝ)`. -/
@[simp, grind =]
theorem withTopRpowNeg_coe (a q : ℝ) : withTopRpowNeg (a : WithTop ℝ) q = a ^ (-q) := by
  rw [withTopRpowNeg_def]

/-- Nonnegativity of `withTopRpowNeg x q` whenever `0 ≤ x` in `WithTop ℝ`. -/
theorem withTopRpowNeg_nonneg {x : WithTop ℝ} (hx : 0 ≤ x) (q : ℝ) :
    0 ≤ withTopRpowNeg x q := by
  cases x with
  | top => simp
  | coe a =>
    rw [withTopRpowNeg_coe]
    have ha : 0 ≤ a := by rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hx; exact hx
    exact Real.rpow_nonneg ha (-q)

/-- Regularized approximation `u_{α_*}^δ`: equals `ubar` at `⊤` and `u α` at `(α : WithTop ℝ)`. -/
def discrepancyApprox {X : Type*} (ubar : X) (u : ℝ → X) (αstar : WithTop ℝ) : X :=
  match αstar with
  | ⊤ => ubar
  | (α : ℝ) => u α

/-- Definitional unfolding of `discrepancyApprox`. -/
theorem discrepancyApprox_def {X : Type*} (ubar : X) (u : ℝ → X) (αstar : WithTop ℝ) :
    discrepancyApprox ubar u αstar = match αstar with | ⊤ => ubar | (α : ℝ) => u α := by
  rw [discrepancyApprox.eq_def]; cases αstar <;> rfl

/-- Evaluation of `discrepancyApprox` at `⊤`. -/
@[simp, grind =]
theorem discrepancyApprox_top {X : Type*} (ubar : X) (u : ℝ → X) :
    discrepancyApprox ubar u ⊤ = ubar := by rw [discrepancyApprox_def]

/-- Evaluation of `discrepancyApprox` at a finite real parameter `(α : WithTop ℝ)`. -/
@[simp, grind =]
theorem discrepancyApprox_coe {X : Type*} (ubar : X) (u : ℝ → X) (α : ℝ) :
    discrepancyApprox ubar u (α : WithTop ℝ) = u α := by rw [discrepancyApprox_def]

section Predicate

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

/-- Selection predicate for Algorithm `\ref{th:discrepancy-def}` (`arXiv:2305.00232v1`,
Section 4): either `‖F ubar - fδ‖ ≤ b * δ` with `α_* = ⊤` and `u_* = ubar`, or
`b * δ < ‖F ubar - fδ‖` and there exist `0 < α ≤ αbar ≤ c * α` with `α_* = (α : WithTop ℝ)` and
Tikhonov minimizers `u_* = uα` at `α`, `uαbar` at `αbar` such that
`‖F uα - fδ‖ ≤ b * δ ≤ ‖F uαbar - fδ‖`. -/
def IsDiscrepancyParam (G : X →L[ℝ] X) (F : X → Y) (DF : Set X) (r : ℝ) (ubar : X)
    (fδ : Y) (δ b c : ℝ) (αstar : WithTop ℝ) (ustar : X) : Prop :=
  (‖F ubar - fδ‖ ≤ b * δ ∧ αstar = ⊤ ∧ ustar = ubar) ∨
  (b * δ < ‖F ubar - fδ‖ ∧ ∃ α αbar : ℝ, αstar = (α : WithTop ℝ) ∧ 0 < α ∧
    α ≤ αbar ∧ αbar ≤ c * α ∧
    ∃ uα uαbar : X, uα = ustar ∧
      IsTikhonovMinimizer G F DF r α ubar fδ uα ∧
      IsTikhonovMinimizer G F DF r αbar ubar fδ uαbar ∧
      ‖F uα - fδ‖ ≤ b * δ ∧ b * δ ≤ ‖F uαbar - fδ‖)

/-- Definitional characterization of `IsDiscrepancyParam`. -/
theorem isDiscrepancyParam_iff {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c : ℝ} {αstar : WithTop ℝ} {ustar : X} :
    IsDiscrepancyParam G F DF r ubar fδ δ b c αstar ustar ↔
      (‖F ubar - fδ‖ ≤ b * δ ∧ αstar = ⊤ ∧ ustar = ubar) ∨
      (b * δ < ‖F ubar - fδ‖ ∧ ∃ α αbar : ℝ, αstar = (α : WithTop ℝ) ∧ 0 < α ∧
        α ≤ αbar ∧ αbar ≤ c * α ∧
        ∃ uα uαbar : X, uα = ustar ∧
          IsTikhonovMinimizer G F DF r α ubar fδ uα ∧
          IsTikhonovMinimizer G F DF r αbar ubar fδ uαbar ∧
          ‖F uα - fδ‖ ≤ b * δ ∧ b * δ ≤ ‖F uαbar - fδ‖) :=
  Iff.rfl

/-- Constructor for the degenerate branch `α_* = ⊤` of `IsDiscrepancyParam`. -/
theorem IsDiscrepancyParam.of_top {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c : ℝ} (hle : ‖F ubar - fδ‖ ≤ b * δ) :
    IsDiscrepancyParam G F DF r ubar fδ δ b c ⊤ ubar :=
  isDiscrepancyParam_iff.mpr (Or.inl ⟨hle, rfl, rfl⟩)

/-- Constructor for the finite branch `α_* = (α : WithTop ℝ)` of `IsDiscrepancyParam`. -/
theorem IsDiscrepancyParam.of_coe {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c α αbar : ℝ} {uα uαbar : X} (hlt : b * δ < ‖F ubar - fδ‖)
    (hα : 0 < α) (hle : α ≤ αbar) (hc : αbar ≤ c * α)
    (huα : IsTikhonovMinimizer G F DF r α ubar fδ uα)
    (huαbar : IsTikhonovMinimizer G F DF r αbar ubar fδ uαbar)
    (hmis_lo : ‖F uα - fδ‖ ≤ b * δ) (hmis_hi : b * δ ≤ ‖F uαbar - fδ‖) :
    IsDiscrepancyParam G F DF r ubar fδ δ b c (α : WithTop ℝ) uα :=
  isDiscrepancyParam_iff.mpr
    (Or.inr ⟨hlt, α, αbar, rfl, hα, hle, hc, uα, uαbar, rfl, huα, huαbar, hmis_lo, hmis_hi⟩)

/-- Every discrepancy-principle approximation satisfies `‖F ustar - fδ‖ ≤ b * δ`. -/
theorem IsDiscrepancyParam.misfit_le {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c : ℝ} {αstar : WithTop ℝ} {ustar : X}
    (h : IsDiscrepancyParam G F DF r ubar fδ δ b c αstar ustar) : ‖F ustar - fδ‖ ≤ b * δ := by
  rcases isDiscrepancyParam_iff.mp h with ⟨hle, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, uα, _, rfl, _, _, hmis, _⟩ <;> assumption

/-- Every discrepancy-principle parameter satisfies `0 ≤ αstar` in `WithTop ℝ`. -/
theorem IsDiscrepancyParam.nonneg {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c : ℝ} {αstar : WithTop ℝ} {ustar : X}
    (h : IsDiscrepancyParam G F DF r ubar fδ δ b c αstar ustar) : 0 ≤ αstar := by
  rcases isDiscrepancyParam_iff.mp h with ⟨_, rfl, _⟩ | ⟨_, α, _, rfl, hα, _⟩
  · exact le_top
  · rw [← WithTop.coe_zero, WithTop.coe_le_coe]; exact hα.le

/-- Every discrepancy-principle approximation lies in `DF` when `ubar ∈ DF`. -/
theorem IsDiscrepancyParam.mem_DF {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c : ℝ} {αstar : WithTop ℝ} {ustar : X}
    (h : IsDiscrepancyParam G F DF r ubar fδ δ b c αstar ustar) (hubar_DF : ubar ∈ DF) :
    ustar ∈ DF := by
  rcases isDiscrepancyParam_iff.mp h with ⟨_, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, uα, _, rfl, huα, _⟩
  exacts [hubar_DF, (isTikhonovMinimizer_iff.mp huα).1]

/-- Every discrepancy-principle approximation satisfies `ustar - ubar ∈ range G`. -/
theorem IsDiscrepancyParam.sub_mem_range {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ}
    {ubar : X} {fδ : Y} {δ b c : ℝ} {αstar : WithTop ℝ} {ustar : X}
    (h : IsDiscrepancyParam G F DF r ubar fδ δ b c αstar ustar)
    (hG : Function.Injective G) (hr : 0 < r) (hubar_DF : ubar ∈ DF) :
    ustar - ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
  rcases isDiscrepancyParam_iff.mp h with ⟨_, _, rfl⟩ |
    ⟨_, α, _, _, hα, _, _, uα, _, rfl, huα, _⟩
  · rw [sub_self]; exact Submodule.zero_mem _
  · exact huα.sub_mem_range hG hr hα hubar_DF

/-- Every discrepancy-principle approximation belongs to `range G` when `ubar ∈ DF ∩ range G`. -/
theorem IsDiscrepancyParam.mem_range {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c : ℝ} {αstar : WithTop ℝ} {ustar : X}
    (h : IsDiscrepancyParam G F DF r ubar fδ δ b c αstar ustar)
    (hG : Function.Injective G) (hr : 0 < r) (hubar_DF : ubar ∈ DF)
    (hubar_range : ubar ∈ LinearMap.range (G : X →ₗ[ℝ] X)) :
    ustar ∈ LinearMap.range (G : X →ₗ[ℝ] X) := by
  rw [show ustar = (ustar - ubar) + ubar by abel]
  exact Submodule.add_mem _ (h.sub_mem_range hG hr hubar_DF) hubar_range

/-- In the degenerate case `αstar = ⊤`, the approximation equals `ubar`. -/
theorem IsDiscrepancyParam.ustar_eq_of_top {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ}
    {ubar : X} {fδ : Y} {δ b c : ℝ} {αstar : WithTop ℝ} {ustar : X}
    (h : IsDiscrepancyParam G F DF r ubar fδ δ b c αstar ustar) (htop : αstar = ⊤) :
    ustar = ubar := by
  rcases isDiscrepancyParam_iff.mp h with ⟨_, _, rfl⟩ | ⟨_, _, _, hcoe, _⟩
  exacts [rfl, absurd (hcoe.symm.trans htop) WithTop.coe_ne_top]

/-- Destructuring of `IsDiscrepancyParam` in the finite branch `αstar = (α : WithTop ℝ)`. -/
theorem IsDiscrepancyParam.elim_coe {G : X →L[ℝ] X} {F : X → Y} {DF : Set X} {r : ℝ} {ubar : X}
    {fδ : Y} {δ b c α : ℝ} {ustar : X}
    (h : IsDiscrepancyParam G F DF r ubar fδ δ b c (α : WithTop ℝ) ustar) :
    b * δ < ‖F ubar - fδ‖ ∧ 0 < α ∧ IsTikhonovMinimizer G F DF r α ubar fδ ustar ∧
      ∃ αbar uαbar, α ≤ αbar ∧ αbar ≤ c * α ∧
        IsTikhonovMinimizer G F DF r αbar ubar fδ uαbar ∧
        ‖F ustar - fδ‖ ≤ b * δ ∧ b * δ ≤ ‖F uαbar - fδ‖ := by
  rcases isDiscrepancyParam_iff.mp h with ⟨_, htop, _⟩ |
      ⟨hlt, α', αbar, hcoe, hα', hle, hc, uα, uαbar, rfl, huα, huαbar, hmis_lo, hmis_hi⟩
  · exact absurd htop WithTop.coe_ne_top
  · obtain rfl := WithTop.coe_inj.mp hcoe
    exact ⟨hlt, hα', huα, αbar, uαbar, hle, hc, huαbar, hmis_lo, hmis_hi⟩

end Predicate

end DiscrepancyDefs

/-! ### 2. Sequential Discrepancy Principle and Remark 9(b) Feasibility -/

section SequentialAndFeasibility

/-- Two-branch sequential discrepancy principle from Section 6 of `arXiv:2305.00232v1`. -/
def sequentialDiscrepancy {X Y : Type*} [NormedAddCommGroup Y] (F : X → Y) (ubar : X)
    (fδ : Y) (δ b θ α₀ : ℝ) (u : ℝ → X) : WithTop ℝ :=
  @ite _ (‖F ubar - fδ‖ ≤ b * δ) (Classical.propDecidable _) ⊤ <|
    @ite _ (b * δ ≤ ‖F (u α₀) - fδ‖) (Classical.propDecidable _)
      (@dite _ (∃ k : ℕ, 1 ≤ k ∧ ‖F (u (θ⁻¹ ^ k * α₀)) - fδ‖ ≤ b * δ)
        (Classical.propDecidable _)
        (fun h ↦ ((θ⁻¹ ^ Nat.find h * α₀ : ℝ) : WithTop ℝ)) (fun _ ↦ ⊤))
      (@dite _ (∃ k : ℕ, 1 ≤ k ∧ b * δ ≤ ‖F (u (θ ^ k * α₀)) - fδ‖)
        (Classical.propDecidable _)
        (fun h ↦ ((θ ^ (Nat.find h - 1) * α₀ : ℝ) : WithTop ℝ)) (fun _ ↦ ⊤))

/-- Definitional unfolding of `sequentialDiscrepancy`. -/
theorem sequentialDiscrepancy_def {X Y : Type*} [NormedAddCommGroup Y] (F : X → Y) (ubar : X)
    (fδ : Y) (δ b θ α₀ : ℝ) (u : ℝ → X) :
    sequentialDiscrepancy F ubar fδ δ b θ α₀ u =
      @ite _ (‖F ubar - fδ‖ ≤ b * δ) (Classical.propDecidable _) ⊤
        (@ite _ (b * δ ≤ ‖F (u α₀) - fδ‖) (Classical.propDecidable _)
          (@dite _ (∃ k : ℕ, 1 ≤ k ∧ ‖F (u (θ⁻¹ ^ k * α₀)) - fδ‖ ≤ b * δ)
            (Classical.propDecidable _)
            (fun h ↦ ((θ⁻¹ ^ Nat.find h * α₀ : ℝ) : WithTop ℝ)) (fun _ ↦ ⊤))
          (@dite _ (∃ k : ℕ, 1 ≤ k ∧ b * δ ≤ ‖F (u (θ ^ k * α₀)) - fδ‖)
            (Classical.propDecidable _)
            (fun h ↦ ((θ ^ (Nat.find h - 1) * α₀ : ℝ) : WithTop ℝ)) (fun _ ↦ ⊤))) := by
  rw [sequentialDiscrepancy]

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

/-- Correctness and termination of the Section 6 sequential discrepancy principle with `c = θ`
(see `Papers/arxiv_2305_00232/README.md`, Formalization Notes, Item 3 for
`u† ∈ closure (range G)`). -/
theorem sequentialDiscrepancy_spec (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {δ b θ α₀ : ℝ} (hδ : 0 < δ) (hb : erConst A.r < b) (hθ : 1 < θ) (hα₀ : 0 < α₀)
    {fδ : Y} (hfδ : ‖fδ - A.f_dag‖ ≤ δ)
    {u : ℝ → X} (hu : ∀ α > 0, IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ (u α)) :
    let αstar := sequentialDiscrepancy A.F A.ubar fδ δ b θ α₀ u
    IsDiscrepancyParam A.G A.F A.DF A.r A.ubar fδ δ b θ αstar
      (discrepancyApprox A.ubar u αstar) := by
  classical
  dsimp only; rw [sequentialDiscrepancy_def]
  by_cases h1 : ‖A.F A.ubar - fδ‖ ≤ b * δ
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h1 nh, discrepancyApprox_top]
    exact IsDiscrepancyParam.of_top h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    have h1' : b * δ < ‖A.F A.ubar - fδ‖ := lt_of_not_ge h1
    obtain ⟨_, ⟨L, hL_tend, hL_le⟩, htop_tend, _⟩ := misfit_behavior A hu_dag hδ hfδ hu
    have hθ_pos : 0 < θ := zero_lt_one.trans hθ
    by_cases h2 : b * δ ≤ ‖A.F (u α₀) - fδ‖
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h2 nh]
      have hseq_lim : Tendsto (fun k : ℕ ↦ θ⁻¹ ^ k * α₀) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (inv_nonneg.mpr hθ_pos.le) (inv_lt_one_of_one_lt₀ hθ)).mul_const α₀)
          (Eventually.of_forall fun k ↦ mul_pos (pow_pos (inv_pos.mpr hθ_pos) k) hα₀)
      have hex : ∃ k : ℕ, 1 ≤ k ∧ ‖A.F (u (θ⁻¹ ^ k * α₀)) - fδ‖ ≤ b * δ := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hseq_lim.eventually
          (hL_tend.eventually (gt_mem_nhds (hL_le.trans_lt (mul_lt_mul_of_pos_right hb hδ)))))
        exact ⟨max N 1, le_max_right _ _, (hN (max N 1) (le_max_left _ _)).le⟩
      rw [dite_eq_left hex, discrepancyApprox_coe]
      let k₁ := Nat.find hex; have hk₁ := Nat.find_spec hex
      let α := θ⁻¹ ^ k₁ * α₀; let αbar := θ⁻¹ ^ (k₁ - 1) * α₀
      have hα_pos : 0 < α := mul_pos (pow_pos (inv_pos.mpr hθ_pos) k₁) hα₀
      have hαbar_pos : 0 < αbar := mul_pos (pow_pos (inv_pos.mpr hθ_pos) (k₁ - 1)) hα₀
      have hαbar_eq : αbar = θ * α := by
        dsimp only [α, αbar]
        have hk₁_ge : 1 ≤ k₁ := hk₁.1
        calc θ⁻¹ ^ (k₁ - 1) * α₀
            = (θ * θ⁻¹) * (θ⁻¹ ^ (k₁ - 1) * α₀) := by
              rw [mul_inv_cancel₀ hθ_pos.ne', one_mul]
          _ = θ * (θ⁻¹ ^ (k₁ - 1 + 1) * α₀) := by rw [pow_succ]; ring
          _ = θ * (θ⁻¹ ^ k₁ * α₀) := by rw [Nat.sub_add_cancel hk₁_ge]
      have hmis_hi : b * δ ≤ ‖A.F (u αbar) - fδ‖ := by
        rcases eq_or_ne (k₁ - 1) 0 with hm | hm_ne
        · simpa only [αbar, hm, pow_zero, one_mul] using h2
        · exact le_of_not_ge fun hle_m ↦ Nat.find_min hex (Nat.sub_lt hk₁.1 zero_lt_one)
            ⟨Nat.one_le_iff_ne_zero.mpr hm_ne, hle_m⟩
      exact IsDiscrepancyParam.of_coe h1' hα_pos
        (hαbar_eq.symm ▸ le_mul_of_one_le_left hα_pos.le hθ.le) hαbar_eq.le
        (hu α hα_pos) (hu αbar hαbar_pos) hk₁.2 hmis_hi
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have h2' : ‖A.F (u α₀) - fδ‖ < b * δ := lt_of_not_ge h2
      have hseq_lim : Tendsto (fun k : ℕ ↦ θ ^ k * α₀) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hθ).atTop_mul_const hα₀
      have hex : ∃ k : ℕ, 1 ≤ k ∧ b * δ ≤ ‖A.F (u (θ ^ k * α₀)) - fδ‖ := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (hseq_lim.eventually (htop_tend.eventually (lt_mem_nhds h1')))
        exact ⟨max N 1, le_max_right _ _, (hN (max N 1) (le_max_left _ _)).le⟩
      rw [dite_eq_left hex, discrepancyApprox_coe]
      let k₂ := Nat.find hex; have hk₂ := Nat.find_spec hex
      let α := θ ^ (k₂ - 1) * α₀; let αbar := θ ^ k₂ * α₀
      have hα_pos : 0 < α := mul_pos (pow_pos hθ_pos (k₂ - 1)) hα₀
      have hαbar_pos : 0 < αbar := mul_pos (pow_pos hθ_pos k₂) hα₀
      have hαbar_eq : αbar = θ * α := by
        dsimp only [α, αbar]
        have hk₂_ge : 1 ≤ k₂ := hk₂.1
        conv_lhs => rw [← Nat.sub_add_cancel hk₂_ge, pow_succ]
        ring
      have hmis_lo : ‖A.F (u α) - fδ‖ ≤ b * δ := by
        rcases eq_or_ne (k₂ - 1) 0 with hm | hm_ne
        · simpa only [α, hm, pow_zero, one_mul] using h2'.le
        · exact le_of_not_ge fun hle_m ↦ Nat.find_min hex (Nat.sub_lt hk₂.1 zero_lt_one)
            ⟨Nat.one_le_iff_ne_zero.mpr hm_ne, hle_m⟩
      exact IsDiscrepancyParam.of_coe h1' hα_pos
        (hαbar_eq.symm ▸ le_mul_of_one_le_left hα_pos.le hθ.le) hαbar_eq.le
        (hu α hα_pos) (hu αbar hαbar_pos) hmis_lo hk₂.2

/-- **Remark 9(b) (feasibility of Algorithm `\ref{th:discrepancy-def}`)** (`arXiv:2305.00232v1`,
Section 4; see `Papers/arxiv_2305_00232/README.md`, Formalization Notes, Item 3 for
`u† ∈ closure (range G)`):
for `b > erConst A.r`, `c > 1`, `δ > 0`, and `‖fδ - f†‖ ≤ δ`, there exist `αstar : WithTop ℝ` and
`ustar : X` satisfying `IsDiscrepancyParam`. -/
theorem exists_isDiscrepancyParam (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {δ b c : ℝ} (hδ : 0 < δ) (hb : erConst A.r < b) (hc : 1 < c)
    {fδ : Y} (hfδ : ‖fδ - A.f_dag‖ ≤ δ) :
    ∃ (αstar : WithTop ℝ) (ustar : X),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar fδ δ b c αstar ustar := by
  classical
  let u : ℝ → X := fun α ↦
    if hα : 0 < α then (A.exists_tikhonovMinimizer hα fδ).choose else A.ubar
  have hu : ∀ α > 0, IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ (u α) := fun α hα ↦ by
    dsimp only [u]; rw [dite_eq_left hα]
    exact (A.exists_tikhonovMinimizer hα fδ).choose_spec.2.2
  exact ⟨_, _, sequentialDiscrepancy_spec A hu_dag hδ hb hc one_pos hfδ hu⟩

end SequentialAndFeasibility

/-! ### 3. Pure Algebraic & Asymptotic Helpers -/

section PureHelpers

private lemma inv_rpow_le_of_upardel (r q c δ b fαbar α αbar : ℝ) (hb : erConst r < b)
    (hc : 0 < c) (hq : 0 < q) (hδ : 0 < δ) (hα : 0 < α) (hαbar : 0 < αbar) (hf_nn : 0 ≤ fαbar)
    (hbar_c : αbar ≤ c * α) (hup : b * δ ≤ fαbar * αbar ^ q + erConst r * δ) :
    α ^ (-q) ≤ (b - erConst r)⁻¹ * fαbar * c ^ q * δ⁻¹ := by
  have hbe : 0 < b - erConst r := sub_pos.mpr hb
  have hbar_pow : αbar ^ q ≤ c ^ q * α ^ q := by
    rw [← Real.mul_rpow hc.le hα.le]; exact Real.rpow_le_rpow hαbar.le hbar_c hq.le
  have hcomb : (b - erConst r) * δ ≤ fαbar * c ^ q * α ^ q :=
    (show (b - erConst r) * δ ≤ fαbar * αbar ^ q by linarith).trans
      ((mul_le_mul_of_nonneg_left hbar_pow hf_nn).trans_eq (by ring))
  rw [Real.rpow_neg hα.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hα q)]
  calc (1 : ℝ) = ((b - erConst r) * δ) / ((b - erConst r) * δ) :=
        (div_self (mul_pos hbe hδ).ne').symm
    _ ≤ (fαbar * c ^ q * α ^ q) / ((b - erConst r) * δ) :=
        div_le_div_of_nonneg_right hcomb (mul_pos hbe hδ).le
    _ = (b - erConst r)⁻¹ * fαbar * c ^ q * δ⁻¹ * α ^ q := by field_simp [hbe.ne', hδ.ne']

private lemma scaleNorm_one_le_of_upardel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X →L[ℝ] X} {r a α δ rhs : ℝ} {u ubar : X} (hr : 0 < r) (ha : 0 < a) (hα : 0 < α)
    (hpen : α ^ (1 / r) * G.posTypeScaleNorm 1 (u - ubar) ≤ rhs * α ^ (kappaParam r a * a) +
      erConst r * δ) :
    G.posTypeScaleNorm 1 (u - ubar) ≤
      rhs * α ^ (-kappaParam r a) + erConst r * (δ * α ^ (-(1 / r))) := by
  have hexp : α ^ (kappaParam r a * a) / α ^ (1 / r) = α ^ (-kappaParam r a) := by
    rw [← Real.rpow_sub hα, kappaParam_mul_a_sub_inv hr ha]
  calc G.posTypeScaleNorm 1 (u - ubar)
      ≤ (rhs * α ^ (kappaParam r a * a) + erConst r * δ) / α ^ (1 / r) :=
        (le_div_iff₀' (Real.rpow_pos_of_pos hα (1 / r))).mpr hpen
    _ = rhs * (α ^ (kappaParam r a * a) / α ^ (1 / r)) +
          erConst r * (δ * (α ^ (1 / r))⁻¹) := by ring
    _ = rhs * α ^ (-kappaParam r a) + erConst r * (δ * α ^ (-(1 / r))) := by
        rw [hexp, Real.rpow_neg hα.le (1 / r)]

private lemma const_mul_inv_rpow {C δ e : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    (C * δ⁻¹) ^ e = C ^ e * δ ^ (-e) := by
  rw [Real.mul_rpow hC (inv_nonneg.mpr hδ.le), ← Real.rpow_neg_one δ, ← Real.rpow_mul hδ.le,
    neg_one_mul]

private lemma delta_mul_rpow_neg_inv_r_le {r a p α δ B : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hp : 0 ≤ p) (hα : 0 < α) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hcor : α ^ (-(kappaParam r a * (p + a))) ≤ B * δ⁻¹) :
    δ * α ^ (-(1 / r)) ≤ B ^ ((a + 1) / (p + a)) * δ ^ (-(1 - p) / (p + a)) := by
  have hpa : p + a ≠ 0 := by linarith
  have he : 0 ≤ (a + 1) / (p + a) := div_nonneg (by linarith) (add_nonneg hp ha.le)
  have hrpow : α ^ (-(1 / r)) = (α ^ (-(kappaParam r a * (p + a)))) ^ ((a + 1) / (p + a)) := by
    rw [← Real.rpow_mul hα.le]; congr 1
    calc -(1 / r) = -(kappaParam r a * (a + 1)) := by rw [kappaParam_mul_add_one hr ha]
      _ = -(kappaParam r a * (p + a)) * ((a + 1) / (p + a)) := by field_simp [hpa]
  have hdel : δ * δ ^ (-((a + 1) / (p + a))) = δ ^ (-(1 - p) / (p + a)) := by
    have h1 : δ * δ ^ (-((a + 1) / (p + a))) = δ ^ (1 : ℝ) * δ ^ (-((a + 1) / (p + a))) := by
      rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hδ]; congr 1; field_simp [hpa]; ring
  rw [hrpow]
  calc δ * (α ^ (-(kappaParam r a * (p + a)))) ^ ((a + 1) / (p + a))
      ≤ δ * (B * δ⁻¹) ^ ((a + 1) / (p + a)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hα.le _) hcor he) hδ.le
    _ = B ^ ((a + 1) / (p + a)) * (δ * δ ^ (-((a + 1) / (p + a)))) := by
        rw [const_mul_inv_rpow hB hδ]; ring
    _ = B ^ ((a + 1) / (p + a)) * δ ^ (-(1 - p) / (p + a)) := by rw [hdel]

private lemma rpow_neg_mul_lowOrderPhi_ge_one {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hchi : lowOrderChiNeg (1 / (a + 1)) δ ≤ 1) :
    1 ≤ δ ^ (-(1 / a)) * lowOrderPhi δ ^ (1 + 1 / a) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hphi : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ0 hδ1
  have hle1 : δ ^ (1 / a) * lowOrderPhi δ ^ (-(1 + 1 / a)) ≤ 1 := by
    have heq : δ ^ (1 / a) * lowOrderPhi δ ^ (-(1 + 1 / a)) =
        (lowOrderChiNeg (1 / (a + 1)) δ) ^ (1 + 1 / a) := by
      rw [lowOrderChiNeg_eq_rpow_div_lowOrderPhi, Real.div_rpow (Real.rpow_nonneg hδ0.le _) hphi.le,
        ← Real.rpow_mul hδ0.le, show 1 / (a + 1) * (1 + 1 / a) = 1 / a by field_simp [ha.ne', ha1],
        Real.rpow_neg hphi.le (1 + 1 / a), ← div_eq_mul_inv]
    exact heq ▸ Real.rpow_le_one (lowOrderChiNeg_pos hδ0 hδ1).le hchi (by positivity)
  have hinv : (δ ^ (1 / a) * lowOrderPhi δ ^ (-(1 + 1 / a)))⁻¹ =
      δ ^ (-(1 / a)) * lowOrderPhi δ ^ (1 + 1 / a) := by
    rw [mul_inv, ← Real.rpow_neg hδ0.le, ← Real.rpow_neg hphi.le, neg_neg]
  rw [← hinv]; exact (one_le_inv₀ (by positivity)).mpr hle1

private lemma isBigO_interp_sum {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    {err S₁ S₂ G₁ F_pen F_main : ℝ → ℝ}
    (herr_nn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ err δ)
    (herr : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      err δ ≤ K * δ ^ (1 / (1 + a)) * (S₁ δ + S₂ δ) ^ (a / (1 + a)) + G₁ δ)
    (hS_nn : ∀ δ, 0 ≤ S₁ δ + S₂ δ) (hG₁_nn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ G₁ δ)
    (hF_pen_nn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ F_pen δ)
    (hF_main_nn : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ F_main δ)
    (hS_O : (fun δ ↦ S₁ δ + S₂ δ) =O[𝓝[>] 0] F_pen) (hG₁_O : G₁ =O[𝓝[>] 0] F_main)
    (hF_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ (1 / (1 + a)) * F_pen δ ^ (a / (1 + a)) ≤ F_main δ) :
    err =O[𝓝[>] 0] F_main := by
  obtain ⟨C_S, hC_S, hS_ev⟩ := hS_O.exists_pos
  obtain ⟨C_a, _, hCa_ev⟩ := hG₁_O.exists_pos
  have ha1 : 0 < 1 + a := by linarith
  refine IsBigO.of_bound (K * C_S ^ (a / (1 + a)) + C_a) ?_
  filter_upwards [self_mem_nhdsWithin, herr_nn, herr, hG₁_nn, hS_ev.bound, hCa_ev.bound,
    hF_pen_nn, hF_main_nn, hF_eq]
    with δ (hδ : 0 < δ) herr0 herr_δ hG₁0 hS_δ hCa_δ hFp_nn hFm_nn hFeq_δ
  rw [Real.norm_of_nonneg herr0, Real.norm_of_nonneg hFm_nn]
  rw [Real.norm_of_nonneg (hS_nn δ), Real.norm_of_nonneg hFp_nn] at hS_δ
  rw [Real.norm_of_nonneg hG₁0, Real.norm_of_nonneg hFm_nn] at hCa_δ
  have hpow_le : (S₁ δ + S₂ δ) ^ (a / (1 + a)) ≤ C_S ^ (a / (1 + a)) * F_pen δ ^ (a / (1 + a)) :=
    (Real.rpow_le_rpow (hS_nn δ) hS_δ (div_nonneg ha.le ha1.le)).trans_eq
      (Real.mul_rpow hC_S.le hFp_nn)
  have h1 : K * δ ^ (1 / (1 + a)) * (S₁ δ + S₂ δ) ^ (a / (1 + a)) ≤
      K * C_S ^ (a / (1 + a)) * F_main δ :=
    calc K * δ ^ (1 / (1 + a)) * (S₁ δ + S₂ δ) ^ (a / (1 + a))
        ≤ K * δ ^ (1 / (1 + a)) * (C_S ^ (a / (1 + a)) * F_pen δ ^ (a / (1 + a))) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hK.le (Real.rpow_nonneg hδ.le _))
      _ = K * C_S ^ (a / (1 + a)) * (δ ^ (1 / (1 + a)) * F_pen δ ^ (a / (1 + a))) := by ring
      _ ≤ K * C_S ^ (a / (1 + a)) * F_main δ :=
          mul_le_mul_of_nonneg_left hFeq_δ (mul_nonneg hK.le (Real.rpow_nonneg hC_S.le _))
  calc err δ
      ≤ K * δ ^ (1 / (1 + a)) * (S₁ δ + S₂ δ) ^ (a / (1 + a)) + G₁ δ := herr_δ
    _ ≤ K * C_S ^ (a / (1 + a)) * F_main δ + C_a * F_main δ := add_le_add h1 hCa_δ
    _ = (K * C_S ^ (a / (1 + a)) + C_a) * F_main δ := by ring

end PureHelpers

/-! ### 4. Lemma `\ref{th:upardel_norma_lemma}` and Corollaries `\ref{th:upardel_cor}`/`_b` -/

section DiscrepancyEstimates

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

private lemma eventually_nonneg_of_isDiscrepancyParam
    (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {b c : ℝ} {fδ : ℝ → Y} {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    0 ≤ b := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ_pos, hδ_disc⟩ := (hmem.and hdisc).exists
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hδ_disc.misfit_le) hδ_pos

/-- **Lemma `\ref{th:upardel_norma_lemma}`** (`arXiv:2305.00232v1`, Section 7.5):
`‖u_{α_*}^δ - u†‖_{-a} = O(δ)` as `δ → 0⁺`. -/
theorem upardel_norma_lemma (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {b c : ℝ} {fδ : ℝ → Y} {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a) (ustar δ - A.u_dag)) =O[𝓝[>] 0] id := by
  have hb0 : 0 ≤ b := eventually_nonneg_of_isDiscrepancyParam A hdisc
  have hb1 : 0 < b + 1 := by linarith
  refine IsBigO.of_bound ((b + 1) / A.c_a) ?_
  filter_upwards [Ioc_mem_nhdsGT (div_pos A.c₁_pos hb1), hfδ, hdisc]
    with δ hδ hfδ_le hδ_disc
  have hF_le : ‖A.F (ustar δ) - A.f_dag‖ ≤ (b + 1) * δ := by
    have htri : ‖A.F (ustar δ) - A.f_dag‖ ≤ ‖A.F (ustar δ) - fδ δ‖ + ‖fδ δ - A.f_dag‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (A.F (ustar δ) - fδ δ) (fδ δ - A.f_dag)
    linarith [hδ_disc.misfit_le]
  have hF_c₁ : ‖A.F (ustar δ) - A.f_dag‖ ≤ A.c₁ :=
    hF_le.trans ((mul_le_mul_of_nonneg_left hδ.2 hb1.le).trans_eq (mul_div_cancel₀ _ hb1.ne'))
  have hlow := A.lower_le_norm_sub (ustar δ) (hδ_disc.mem_DF A.ubar_mem_DF)
    (hδ_disc.mem_range A.injective_G A.r_pos A.ubar_mem_DF A.ubar_mem_range) hF_c₁
  rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg (-A.a) _),
    show ‖id δ‖ = δ from Real.norm_of_nonneg hδ.1.le]
  calc A.G.posTypeScaleNorm (-A.a) (ustar δ - A.u_dag)
      ≤ ‖A.F (ustar δ) - A.f_dag‖ / A.c_a := (le_div_iff₀' A.c_a_pos).mpr hlow
    _ ≤ ((b + 1) * δ) / A.c_a := div_le_div_of_nonneg_right hF_le A.c_a_pos.le
    _ = (b + 1) / A.c_a * δ := by ring

private lemma upardel_cor_split (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {α₀ : ℝ} {f₂ : ℝ → ℝ}
    (hupardel : ∀ ⦃α δ : ℝ⦄ ⦃fδ : Y⦄ ⦃u : X⦄, 0 < α → α ≤ α₀ → 0 ≤ δ → ‖fδ - A.f_dag‖ ≤ δ →
      IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ u →
        (‖A.F u - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (u - A.ubar) ^ A.r) ^ (1 / A.r) ≤
          f₂ α * α ^ (kappaParam A.r A.a * A.a) + erConst A.r * δ ∧
        max ‖A.F u - fδ‖ (α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (u - A.ubar)) ≤
          f₂ α * α ^ (kappaParam A.r A.a * A.a) + erConst A.r * δ)
    {α_s q c b δ : ℝ} {fδ : Y} {αstar : WithTop ℝ} {ustar : X} {rhs : ℝ}
    (hα_s : 0 < α_s) (hα_s_le : α_s ≤ α₀) (hq : 0 < q) (hc : 0 < c) (hδ : 0 < δ)
    (hfδ : ‖fδ - A.f_dag‖ ≤ δ)
    (hdisc : IsDiscrepancyParam A.G A.F A.DF A.r A.ubar fδ δ b c αstar ustar)
    (hrhs : 0 ≤ rhs) (haway : (α_s / c) ^ (-q) ≤ rhs)
    (hsmall : ∀ α αbar : ℝ, 0 < α → 0 < αbar → αbar ≤ α_s → αbar ≤ c * α →
      (b - erConst A.r) * δ ≤ f₂ αbar * αbar ^ (kappaParam A.r A.a * A.a) →
      α ^ (-q) ≤ rhs) :
    withTopRpowNeg αstar q ≤ rhs := by
  cases hαs : αstar with
  | top => rw [withTopRpowNeg_top]; exact hrhs
  | coe α =>
    rw [hαs] at hdisc
    obtain ⟨_, hα, _, αbar, uαbar, hα_bar, hbar_c, huαbar, _, hmis_hi⟩ := hdisc.elim_coe
    rw [withTopRpowNeg_coe]
    by_cases haway_lt : α_s < c * α
    · exact (Real.rpow_le_rpow_of_nonpos (div_pos hα_s hc)
        ((div_lt_iff₀' hc).mpr haway_lt).le (neg_nonpos.mpr hq.le)).trans haway
    · have hbar_le_s : αbar ≤ α_s := hbar_c.trans (le_of_not_gt haway_lt)
      have hαbar_pos : 0 < αbar := hα.trans_le hα_bar
      have hup := hmis_hi.trans
        ((le_max_left _ _).trans (hupardel hαbar_pos (hbar_le_s.trans hα_s_le) hδ.le hfδ huαbar).2)
      exact hsmall α αbar hα hαbar_pos hbar_le_s hbar_c (by linarith)

/-- **Corollary `\ref{th:upardel_cor}`, item 1 (no explicit smoothness)**:
if `u† ∈ closure (range G)`, then `α_*(δ) ^ (-κ a) = o(δ⁻¹)` as `δ → 0⁺`. -/
theorem upardel_cor_noSmoothness (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ withTopRpowNeg (αstar δ) (kappaParam A.r A.a * A.a)) =o[𝓝[>] 0]
      fun δ : ℝ ↦ δ⁻¹ := by
  obtain ⟨α₀, f₂, hα₀, ⟨_, hf₂_bd⟩, hupardel, hf₂_lim, _, _⟩ := upardel_lemma A hu_dag
  set κ : ℝ := kappaParam A.r A.a
  have hκa : 0 < κ * A.a := mul_pos (kappaParam_pos A.r_pos A.a_pos) A.a_pos
  have hc_pos : 0 < c := zero_lt_one.trans hc
  let C₁ : ℝ := (b - erConst A.r)⁻¹ * c ^ (κ * A.a)
  have hC₁ : 0 < C₁ := mul_pos (inv_pos.mpr (sub_pos.mpr hb)) (Real.rpow_pos_of_pos hc_pos _)
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨η', hη', hη'_sub⟩ := (nhdsGT_basis 0).eventually_iff.mp
    (hf₂_lim.eventually (gt_mem_nhds (div_pos hε hC₁)))
  let η : ℝ := min α₀ (η' / 2); have hη : 0 < η := lt_min hα₀ (half_pos hη')
  let M_away : ℝ := (η / c) ^ (-(κ * A.a))
  have hM_away : 0 < M_away := Real.rpow_pos_of_pos (div_pos hη hc_pos) _
  filter_upwards [Ioo_mem_nhdsGT (div_pos hε hM_away), hfδ, hdisc] with δ hδ hfδ_le hδ_disc
  rw [Real.norm_of_nonneg (withTopRpowNeg_nonneg hδ_disc.nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr hδ.1.le)]
  refine upardel_cor_split A hupardel hη (min_le_left _ _) hκa hc_pos hδ.1 hfδ_le hδ_disc
    (mul_nonneg hε.le (inv_nonneg.mpr hδ.1.le))
    ((le_mul_inv_iff₀ hδ.1).mpr ((lt_div_iff₀' hM_away).mp hδ.2).le)
    fun α αbar hα hαbar hbar_le hbar_c hup ↦ ?_
  have hbar_le_α₀ : αbar ≤ α₀ := hbar_le.trans (min_le_left _ _)
  have hinv := inv_rpow_le_of_upardel A.r (κ * A.a) c δ b (f₂ αbar) α αbar hb hc_pos hκa hδ.1
    hα hαbar (hf₂_bd hαbar hbar_le_α₀).1 hbar_c (by linarith)
  have hC₁_le : C₁ * f₂ αbar ≤ ε := (le_div_iff₀' hC₁).mp
    (hη'_sub ⟨hαbar, hbar_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη'))⟩).le
  exact (hinv.trans_eq (by dsimp only [C₁]; ring)).trans
    (mul_le_mul_of_nonneg_right hC₁_le (inv_nonneg.mpr hδ.1.le))

/-- **Corollary `\ref{th:upardel_cor}`, item 2 (Hölder smoothness)**:
if `0 < p ≤ 1` and `u† ∈ X_p`, then `α_*(δ) ^ (-κ (p + a)) = O(δ⁻¹)` as `δ → 0⁺`. -/
theorem upardel_cor_holder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_dag : A.u_dag ∈ A.G.posTypeScaleSubmodule p)
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ withTopRpowNeg (αstar δ) (kappaParam A.r A.a * (p + A.a))) =O[𝓝[>] 0]
      fun δ : ℝ ↦ δ⁻¹ := by
  have hu_cl : A.u_dag ∈ closure (A.G.range : Set X) := by
    rw [A.G.posTypeScaleSubmodule_of_pos hp0] at hu_dag
    exact A.G.posTypeLogDomain_subset_closure_range A.isPositiveType_G
      (A.G.range_posTypePow_le_posTypeLogDomain A.isPositiveType_G hp0 hu_dag)
  obtain ⟨α₀, f₂, hα₀, ⟨_, hf₂_bd⟩, hupardel, _, hf₂_holder, _⟩ := upardel_lemma A hu_cl
  set κ : ℝ := kappaParam A.r A.a
  have hκpa : 0 < κ * (p + A.a) := mul_pos (kappaParam_pos A.r_pos A.a_pos) (add_pos hp0 A.a_pos)
  have hbe : 0 < b - erConst A.r := sub_pos.mpr hb
  have hc_pos : 0 < c := zero_lt_one.trans hc
  obtain ⟨C₀, hC₀, hC₀_ev⟩ := (hf₂_holder hp0 hp1 hu_dag).exists_pos
  obtain ⟨α_O, hα_O, hIoc_O⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC₀_ev.bound
  let α_s : ℝ := min α₀ α_O; have hα_s : 0 < α_s := lt_min hα₀ hα_O
  let K_away : ℝ := (α_s / c) ^ (-(κ * (p + A.a)))
  let K_small : ℝ := (b - erConst A.r)⁻¹ * C₀ * c ^ (κ * (p + A.a))
  have hK_away : 0 < K_away := Real.rpow_pos_of_pos (div_pos hα_s hc_pos) _
  have hK_small : 0 < K_small := by positivity
  refine IsBigO.of_bound (max K_away K_small) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hfδ, hdisc] with δ hδ hfδ_le hδ_disc
  rw [Real.norm_of_nonneg (withTopRpowNeg_nonneg hδ_disc.nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr hδ.1.le)]
  refine upardel_cor_split A hupardel hα_s (min_le_left _ _) hκpa hc_pos hδ.1 hfδ_le hδ_disc
    (mul_nonneg (le_trans hK_away.le (le_max_left _ _)) (inv_nonneg.mpr hδ.1.le))
    ((le_max_left K_away K_small).trans (le_mul_of_one_le_right
      (le_trans hK_away.le (le_max_left _ _)) ((one_le_inv₀ hδ.1).mpr hδ.2.le)))
    fun α αbar hα hαbar hbar_le hbar_c hup ↦ ?_
  have hbar_le_α₀ : αbar ≤ α₀ := hbar_le.trans (min_le_left _ _)
  have hf₂_le : f₂ αbar ≤ C₀ * αbar ^ (κ * p) := by
    have hbd : ‖f₂ αbar‖ ≤ C₀ * ‖αbar ^ (κ * p)‖ :=
      hIoc_O ⟨hαbar, hbar_le.trans (min_le_right _ _)⟩
    rwa [Real.norm_of_nonneg (hf₂_bd hαbar hbar_le_α₀).1,
      Real.norm_of_nonneg (Real.rpow_nonneg hαbar.le _)] at hbd
  have hup' : b * δ ≤ C₀ * αbar ^ (κ * (p + A.a)) + erConst A.r * δ := by
    have hpow_eq : C₀ * αbar ^ (κ * p) * αbar ^ (κ * A.a) = C₀ * αbar ^ (κ * (p + A.a)) := by
      rw [mul_assoc, ← Real.rpow_add hαbar, ← mul_add]
    have h1 := mul_le_mul_of_nonneg_right hf₂_le (Real.rpow_nonneg hαbar.le (κ * A.a))
    linarith [h1.trans_eq hpow_eq]
  exact (inv_rpow_le_of_upardel A.r (κ * (p + A.a)) c δ b C₀ α αbar hb hc_pos hκpa hδ.1 hα
    hαbar hC₀.le hbar_c hup').trans
    (mul_le_mul_of_nonneg_right (le_max_right K_away K_small) (inv_nonneg.mpr hδ.1.le))

/-- **Corollary `\ref{th:upardel_cor}`, item 3 (low-order smoothness)**:
if `u† ∈ D(log G)`, then `α_*(δ) ^ (-κ a) = O(δ⁻¹ * φ(δ))` as `δ → 0⁺`. -/
theorem upardel_cor_lowOrder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ A.G.posTypeLogDomain)
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ withTopRpowNeg (αstar δ) (kappaParam A.r A.a * A.a)) =O[𝓝[>] 0]
      fun δ : ℝ ↦ δ⁻¹ * lowOrderPhi δ := by
  have hu_cl : A.u_dag ∈ closure (A.G.range : Set X) :=
    A.G.posTypeLogDomain_subset_closure_range A.isPositiveType_G hu_dag
  obtain ⟨α₀, f₂, hα₀, ⟨_, hf₂_bd⟩, hupardel, _, _, hf₂_log⟩ := upardel_lemma A hu_cl
  set κ : ℝ := kappaParam A.r A.a; set q : ℝ := κ * A.a
  have hq : 0 < q := mul_pos (kappaParam_pos A.r_pos A.a_pos) A.a_pos
  have hbe : 0 < b - erConst A.r := sub_pos.mpr hb
  have hc_pos : 0 < c := zero_lt_one.trans hc
  obtain ⟨C₀, hC₀, hC₀_ev⟩ := (hf₂_log hu_dag).exists_pos
  obtain ⟨α_O, hα_O, hIoc_O⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC₀_ev.bound
  let α_s : ℝ := min α₀ (min α_O (1 / 2))
  have hα_s : 0 < α_s := lt_min hα₀ (lt_min hα_O one_half_pos)
  have hα_s_lt1 : α_s < 1 :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt one_half_lt_one)
  let c₁ : ℝ := (b - erConst A.r) / C₀; have hc₁ : 0 < c₁ := div_pos hbe hC₀
  obtain ⟨c₂, _, hc₂, _, hchi_bd⟩ := exists_bounds_lowOrderChiPosInv hq
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
  let t₂ : ℝ := min (1 / 2) (1 / (2 * c₁))
  have ht₂₀ : 0 < t₂ := lt_min one_half_pos (by positivity)
  have ht₂₁ : t₂ < min 1 (1 / c₁) := lt_min ((min_le_left _ _).trans_lt one_half_lt_one)
    ((min_le_right _ _).trans_lt (one_div_lt_one_div_of_lt hc₁ (by linarith)))
  obtain ⟨_, c₃, hc₃_lo, hc₃_le, hphi_bd⟩ := exists_bounds_lowOrderPhi_mul hc₁ ht₂₀ ht₂₁
  have hc₃ : 0 < c₃ := hc₃_lo.trans_le hc₃_le
  let K_away : ℝ := (α_s / c) ^ (-q); let K_small : ℝ := (c⁻¹ * c₂) ^ (-q) * c₁⁻¹ * c₃
  have hK_away : 0 < K_away := Real.rpow_pos_of_pos (div_pos hα_s hc_pos) _
  have hK_small : 0 < K_small := by positivity
  have hchi_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), lowOrderChiNeg 1 δ ≤ 1 :=
    (tendsto_lowOrderChiNeg_zero one_pos).eventually (ge_mem_nhds zero_lt_one)
  refine IsBigO.of_bound (max K_away K_small) ?_
  filter_upwards [Ioo_mem_nhdsGT ht₂₀, hchi_ev, hfδ, hdisc] with δ hδ hchi_le hfδ_le hδ_disc
  have hδ₀ : 0 < δ := hδ.1; have hδt : δ < t₂ := hδ.2
  have hδ1 : δ < 1 := lt_trans hδt (ht₂₁.trans_le (min_le_left _ _))
  have hphi_pos : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ₀ hδ1
  have hrhs_nn : 0 ≤ δ⁻¹ * lowOrderPhi δ := mul_nonneg (inv_nonneg.mpr hδ₀.le) hphi_pos.le
  have h1_le : 1 ≤ δ⁻¹ * lowOrderPhi δ := by
    rw [lowOrderChiNeg_eq_rpow_div_lowOrderPhi, Real.rpow_one] at hchi_le
    simpa only [inv_mul_eq_div] using (one_le_div hδ₀).mpr ((div_le_one hphi_pos).mp hchi_le)
  rw [Real.norm_of_nonneg (withTopRpowNeg_nonneg hδ_disc.nonneg _), Real.norm_of_nonneg hrhs_nn]
  refine upardel_cor_split A hupardel hα_s (min_le_left _ _) hq hc_pos hδ₀ hfδ_le hδ_disc
    (mul_nonneg (le_trans hK_away.le (le_max_left _ _)) hrhs_nn)
    ((le_max_left K_away K_small).trans
      (le_mul_of_one_le_right (le_trans hK_away.le (le_max_left _ _)) h1_le))
    fun α αbar _ hαbar hbar_le hbar_c hup ↦ ?_
  have hbar_le_α₀ : αbar ≤ α₀ := hbar_le.trans (min_le_left _ _)
  have hbar_lt1 : αbar < 1 := hbar_le.trans_lt hα_s_lt1
  have hf₂_le : f₂ αbar ≤ C₀ * lowOrderPhi αbar := by
    have hbd : ‖f₂ αbar‖ ≤ C₀ * ‖lowOrderPhi αbar‖ :=
      hIoc_O ⟨hαbar, hbar_le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    rwa [Real.norm_of_nonneg (hf₂_bd hαbar hbar_le_α₀).1,
      Real.norm_of_nonneg (lowOrderPhi_pos hαbar hbar_lt1).le] at hbd
  have hc₁δ_le_chi : c₁ * δ ≤ lowOrderChiPos q αbar := by
    rw [lowOrderChiPos_eq_rpow_mul_lowOrderPhi, mul_comm (αbar ^ q)]
    dsimp only [c₁]; rw [div_mul_eq_mul_div, div_le_iff₀' hC₀]
    exact hup.trans ((mul_le_mul_of_nonneg_right hf₂_le (Real.rpow_nonneg hαbar.le _)).trans_eq
      (by ring))
  have hc₁δ_pos : 0 < c₁ * δ := mul_pos hc₁ hδ₀
  have hc₁δ_le_half : c₁ * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hδt.le.trans (min_le_right _ _)) hc₁.le).trans_eq
      (by field_simp [hc₁.ne'])
  have hlow_le_α : c⁻¹ * c₂ * lowOrderChiNeg 1 (c₁ * δ) ^ (1 / q) ≤ α := by
    calc c⁻¹ * c₂ * lowOrderChiNeg 1 (c₁ * δ) ^ (1 / q)
        ≤ c⁻¹ * αbar := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hchi_bd (c₁ * δ) ⟨hc₁δ_pos, hc₁δ_le_half⟩).1.trans
            ((lowOrderChiPosInv_le_iff hq hc₁δ_pos ⟨hαbar, hbar_lt1⟩).mpr hc₁δ_le_chi))
            (inv_nonneg.mpr hc_pos.le)
      _ ≤ c⁻¹ * (c * α) := mul_le_mul_of_nonneg_left hbar_c (inv_nonneg.mpr hc_pos.le)
      _ = α := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hchineg_pos : 0 < lowOrderChiNeg 1 (c₁ * δ) :=
    lowOrderChiNeg_pos hc₁δ_pos (hc₁δ_le_half.trans_lt one_half_lt_one)
  have hpow_neg : α ^ (-q) ≤ (c⁻¹ * c₂) ^ (-q) * c₁⁻¹ * δ⁻¹ * lowOrderPhi (c₁ * δ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow_le_α
      (neg_nonpos.mpr hq.le)).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hc_pos.le) hc₂.le)
        (Real.rpow_nonneg hchineg_pos.le _),
      ← Real.rpow_mul hchineg_pos.le, show (1 / q) * (-q) = -1 by field_simp [hq.ne'],
      Real.rpow_neg_one, lowOrderChiNeg_eq_rpow_div_lowOrderPhi, Real.rpow_one,
      inv_div, div_eq_mul_inv, mul_inv]
    ring
  calc α ^ (-q)
      ≤ (c⁻¹ * c₂) ^ (-q) * c₁⁻¹ * δ⁻¹ * lowOrderPhi (c₁ * δ) := hpow_neg
    _ ≤ (c⁻¹ * c₂) ^ (-q) * c₁⁻¹ * δ⁻¹ * (c₃ * lowOrderPhi δ) :=
        mul_le_mul_of_nonneg_left (hphi_bd δ ⟨hδ₀, hδt.le⟩).2 (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hc_pos.le) hc₂.le) _)
            (inv_nonneg.mpr hc₁.le)) (inv_nonneg.mpr hδ₀.le))
    _ = K_small * (δ⁻¹ * lowOrderPhi δ) := by dsimp only [K_small]; ring
    _ ≤ max K_away K_small * (δ⁻¹ * lowOrderPhi δ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nn

private lemma scaleNorm_one_le_of_ge (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {b c α₁ δ : ℝ} (hα₁ : 0 < α₁) (hδ1 : δ ≤ 1) {fδ : Y} (hfδ : ‖fδ - A.f_dag‖ ≤ δ)
    {α : ℝ} (hα_ge : α₁ ≤ α) {ustar : X}
    (hdisc : IsDiscrepancyParam A.G A.F A.DF A.r A.ubar fδ δ b c (α : WithTop ℝ) ustar) :
    A.G.posTypeScaleNorm 1 (ustar - A.ubar) ≤
      α₁ ^ (-(1 / A.r)) * (‖A.F A.ubar - A.f_dag‖ + 1) := by
  obtain ⟨_, hα, hu_min, _⟩ := hdisc.elim_coe
  have hreal := hu_min.real_le_self A.injective_G A.r_pos hα A.ubar_mem_DF
  have hM_nn : 0 ≤ ‖A.F A.ubar - A.f_dag‖ + 1 := by positivity
  have hF_ubar : ‖A.F A.ubar - fδ‖ ≤ ‖A.F A.ubar - A.f_dag‖ + 1 := by
    have htri : ‖A.F A.ubar - fδ‖ ≤ ‖A.F A.ubar - A.f_dag‖ + ‖fδ - A.f_dag‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (A.F A.ubar - A.f_dag) (fδ - A.f_dag)
    linarith
  have hpow_le : α₁ * A.G.posTypeScaleNorm 1 (ustar - A.ubar) ^ A.r ≤
      (‖A.F A.ubar - A.f_dag‖ + 1) ^ A.r := by
    calc α₁ * A.G.posTypeScaleNorm 1 (ustar - A.ubar) ^ A.r
        ≤ α * A.G.posTypeScaleNorm 1 (ustar - A.ubar) ^ A.r :=
          mul_le_mul_of_nonneg_right hα_ge (Real.rpow_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) _)
      _ ≤ ‖A.F ustar - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (ustar - A.ubar) ^ A.r :=
          le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ ‖A.F A.ubar - fδ‖ ^ A.r := hreal
      _ ≤ (‖A.F A.ubar - A.f_dag‖ + 1) ^ A.r :=
          Real.rpow_le_rpow (norm_nonneg _) hF_ubar A.r_pos.le
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) _)
    ((le_div_iff₀' hα₁).mpr hpow_le) (div_nonneg zero_le_one A.r_pos.le)
  rwa [← Real.rpow_mul (A.G.posTypeScaleNorm_nonneg 1 _), mul_one_div_cancel A.r_pos.ne',
    Real.rpow_one, Real.div_rpow (Real.rpow_nonneg hM_nn _) hα₁.le,
    ← Real.rpow_mul hM_nn, mul_one_div_cancel A.r_pos.ne', Real.rpow_one,
    div_eq_mul_inv, mul_comm _ (α₁ ^ (1 / A.r))⁻¹, ← Real.rpow_neg hα₁.le] at hroot

private lemma scaleNorm_one_discrepancy_split (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {α₁ δ b c : ℝ} {fδ : Y} {αstar : WithTop ℝ} {ustar : X} {rhs : ℝ}
    (hα₁ : 0 < α₁) (hδ1 : δ ≤ 1) (hfδ : ‖fδ - A.f_dag‖ ≤ δ)
    (hdisc : IsDiscrepancyParam A.G A.F A.DF A.r A.ubar fδ δ b c αstar ustar)
    (hrhs : 0 ≤ rhs) (haway : α₁ ^ (-(1 / A.r)) * (‖A.F A.ubar - A.f_dag‖ + 1) ≤ rhs)
    (hsmall : ∀ α : ℝ, αstar = (α : WithTop ℝ) → 0 < α → α < α₁ →
      IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ ustar →
      A.G.posTypeScaleNorm 1 (ustar - A.ubar) ≤ rhs) :
    A.G.posTypeScaleNorm 1 (ustar - A.ubar) ≤ rhs := by
  cases hαs : αstar with
  | top =>
    rw [hdisc.ustar_eq_of_top hαs, sub_self, A.G.posTypeScaleNorm_one_zero A.injective_G]
    exact hrhs
  | coe α =>
    rw [hαs] at hdisc
    by_cases hge : α₁ ≤ α
    · exact (scaleNorm_one_le_of_ge A hα₁ hδ1 hfδ hge hdisc).trans haway
    · obtain ⟨_, hα, hu_min, _⟩ := hdisc.elim_coe
      exact hsmall α hαs hα (lt_of_not_ge hge) hu_min

/-- **Corollary `\ref{th:upardel_cor_b}`, item 1 (no explicit smoothness)**:
if `u† ∈ closure (range G)`, then `‖u_{α_*}^δ - ubar‖₁ = o(δ ^ (-1 / a))` as `δ → 0⁺`. -/
theorem upardel_cor_b_noSmoothness (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1 (ustar δ - A.ubar)) =o[𝓝[>] 0]
      fun δ : ℝ ↦ δ ^ (-(1 / A.a)) := by
  obtain ⟨α₀, f₂, hα₀, ⟨M₂, hf₂_bd⟩, hupardel, _, _, _⟩ := upardel_lemma A hu_dag
  set κ : ℝ := kappaParam A.r A.a
  have ha_pos : 0 < A.a := A.a_pos; have ha1_pos : 0 < A.a + 1 := by linarith
  have hM₂_pos : 0 < M₂ + 1 := by linarith [(hf₂_bd hα₀ le_rfl).1, (hf₂_bd hα₀ le_rfl).2]
  have her_pos : 0 < erConst A.r := erConst_pos A.r
  let B_away : ℝ := α₀ ^ (-(1 / A.r)) * (‖A.F A.ubar - A.f_dag‖ + 1)
  have hcor := upardel_cor_noSmoothness A hu_dag hb hc hfδ hdisc
  rw [Asymptotics.isLittleO_iff] at hcor ⊢; intro ε hε
  let ε₁ : ℝ := min ((ε / (2 * (M₂ + 1))) ^ A.a) ((ε / (2 * erConst A.r)) ^ (A.a / (A.a + 1)))
  have hε₁ : 0 < ε₁ := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hM₂_ε₁ : M₂ * ε₁ ^ (1 / A.a) ≤ ε / 2 := by
    have h1 : ε₁ ^ (1 / A.a) ≤ ε / (2 * (M₂ + 1)) := by
      refine (Real.rpow_le_rpow hε₁.le (min_le_left _ _) (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel ha_pos.ne', Real.rpow_one]
    exact (mul_le_mul (by linarith) h1 (Real.rpow_nonneg hε₁.le _) hM₂_pos.le).trans_eq
      (by field_simp [hM₂_pos.ne'])
  have her_ε₁ : erConst A.r * ε₁ ^ ((A.a + 1) / A.a) ≤ ε / 2 := by
    have h1 : ε₁ ^ ((A.a + 1) / A.a) ≤ ε / (2 * erConst A.r) := by
      refine (Real.rpow_le_rpow hε₁.le (min_le_right _ _) (div_pos ha1_pos ha_pos).le).trans_eq ?_
      rw [← Real.rpow_mul (by positivity),
        show A.a / (A.a + 1) * ((A.a + 1) / A.a) = 1 by field_simp [ha_pos.ne', ha1_pos.ne'],
        Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left h1 her_pos.le).trans_eq (by field_simp [her_pos.ne'])
  have haway_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B_away * δ ^ (1 / A.a) ≤ ε := by
    have hp : Tendsto (fun δ : ℝ ↦ δ ^ (1 / A.a)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / A.a))) :=
      (Real.continuousAt_rpow_const 0 (1 / A.a)
        (Or.inr (one_div_pos.mpr ha_pos).le)).tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow (one_div_pos.mpr ha_pos).ne'] at hp
    exact ((by simpa only [mul_zero] using hp.const_mul B_away :
      Tendsto (fun δ : ℝ ↦ B_away * δ ^ (1 / A.a)) (𝓝[>] 0) (𝓝 0))).eventually (ge_mem_nhds hε)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hcor (c := ε₁) hε₁, haway_ev, hfδ, hdisc]
    with δ hδ hcor_δ haway_δ hfδ_le hδ_disc
  rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg 1 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hδ.1.le _)]
  refine scaleNorm_one_discrepancy_split A hα₀ hδ.2 hfδ_le hδ_disc
    (mul_nonneg hε.le (Real.rpow_nonneg hδ.1.le _))
    (by rw [Real.rpow_neg hδ.1.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hδ.1 _)]; exact haway_δ)
    fun α hαs hα hα_lt hu_min ↦ ?_
  rw [hαs, withTopRpowNeg_coe, Real.norm_of_nonneg (Real.rpow_nonneg hα.le _),
    Real.norm_of_nonneg (inv_nonneg.mpr hδ.1.le)] at hcor_δ
  have hdiv := scaleNorm_one_le_of_upardel A.r_pos ha_pos hα
    ((le_max_right _ _).trans (hupardel hα hα_lt.le hδ.1.le hfδ_le hu_min).2)
  have hpow1 : α ^ (-κ) ≤ ε₁ ^ (1 / A.a) * δ ^ (-(1 / A.a)) := by
    rw [show α ^ (-κ) = (α ^ (-(κ * A.a))) ^ (1 / A.a) by
      rw [← Real.rpow_mul hα.le, neg_mul, mul_assoc, mul_one_div_cancel ha_pos.ne', mul_one]]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg hα.le _) hcor_δ
      (one_div_pos.mpr ha_pos).le).trans_eq (const_mul_inv_rpow hε₁.le hδ.1)
  have hpow2 : δ * α ^ (-(1 / A.r)) ≤ ε₁ ^ ((A.a + 1) / A.a) * δ ^ (-(1 / A.a)) := by
    have h0 := delta_mul_rpow_neg_inv_r_le A.r_pos ha_pos le_rfl hα hδ.1 hε₁.le
      (by simpa only [zero_add] using hcor_δ)
    simpa only [zero_add, sub_zero, neg_div] using h0
  have hM₂_nn : 0 ≤ M₂ := (hf₂_bd hα hα_lt.le).1.trans (hf₂_bd hα hα_lt.le).2
  calc A.G.posTypeScaleNorm 1 (ustar δ - A.ubar)
      ≤ f₂ α * α ^ (-κ) + erConst A.r * (δ * α ^ (-(1 / A.r))) := hdiv
    _ ≤ M₂ * (ε₁ ^ (1 / A.a) * δ ^ (-(1 / A.a))) +
          erConst A.r * (ε₁ ^ ((A.a + 1) / A.a) * δ ^ (-(1 / A.a))) :=
        add_le_add (mul_le_mul (hf₂_bd hα hα_lt.le).2 hpow1 (Real.rpow_nonneg hα.le _) hM₂_nn)
          (mul_le_mul_of_nonneg_left hpow2 her_pos.le)
    _ = (M₂ * ε₁ ^ (1 / A.a) + erConst A.r * ε₁ ^ ((A.a + 1) / A.a)) * δ ^ (-(1 / A.a)) := by
        ring
    _ ≤ (ε / 2 + ε / 2) * δ ^ (-(1 / A.a)) :=
        mul_le_mul_of_nonneg_right (add_le_add hM₂_ε₁ her_ε₁) (Real.rpow_nonneg hδ.1.le _)
    _ = ε * δ ^ (-(1 / A.a)) := by rw [add_halves]

/-- **Corollary `\ref{th:upardel_cor_b}`, item 2 (Hölder smoothness)**:
if `0 < p ≤ 1` and `u† ∈ X_p`, then `‖u_{α_*}^δ - ubar‖₁ = O(δ ^ (-(1 - p) / (p + a)))`. -/
theorem upardel_cor_b_holder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_dag : A.u_dag ∈ A.G.posTypeScaleSubmodule p)
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1 (ustar δ - A.ubar)) =O[𝓝[>] 0]
      fun δ : ℝ ↦ δ ^ (-(1 - p) / (p + A.a)) := by
  have hu_cl : A.u_dag ∈ closure (A.G.range : Set X) := by
    rw [A.G.posTypeScaleSubmodule_of_pos hp0] at hu_dag
    exact A.G.posTypeLogDomain_subset_closure_range A.isPositiveType_G
      (A.G.range_posTypePow_le_posTypeLogDomain A.isPositiveType_G hp0 hu_dag)
  obtain ⟨α₀, f₂, hα₀, ⟨_, hf₂_bd⟩, hupardel, _, hf₂_holder, _⟩ := upardel_lemma A hu_cl
  set κ : ℝ := kappaParam A.r A.a
  have ha_pos : 0 < A.a := A.a_pos; have hpa : 0 < p + A.a := add_pos hp0 ha_pos
  obtain ⟨C₂, hC₂, hC₂_ev⟩ := (hf₂_holder hp0 hp1 hu_dag).exists_pos
  obtain ⟨α_O, hα_O, hIoc_O⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC₂_ev.bound
  let α₁ : ℝ := min α₀ α_O; have hα₁ : 0 < α₁ := lt_min hα₀ hα_O
  let e₁ : ℝ := (1 - p) / (p + A.a); let e₂ : ℝ := (A.a + 1) / (p + A.a)
  have he₁ : 0 ≤ e₁ := div_nonneg (sub_nonneg.mpr hp1) hpa.le
  obtain ⟨C_cor, hC_cor, hcor_ev⟩ :=
    (upardel_cor_holder A hp0 hp1 hu_dag hb hc hfδ hdisc).exists_pos
  let B_away : ℝ := α₁ ^ (-(1 / A.r)) * (‖A.F A.ubar - A.f_dag‖ + 1)
  let B_small : ℝ := C₂ * C_cor ^ e₁ + erConst A.r * C_cor ^ e₂
  refine IsBigO.of_bound (max B_away B_small) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hcor_ev.bound, hfδ, hdisc]
    with δ hδ hcor_δ hfδ_le hδ_disc
  have hrhs_ge1 : 1 ≤ δ ^ (-(1 - p) / (p + A.a)) := by
    rw [show -(1 - p) / (p + A.a) = -e₁ by ring]
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2 (neg_nonpos.mpr he₁)
  rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg 1 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hδ.1.le _)]
  refine scaleNorm_one_discrepancy_split A hα₁ hδ.2 hfδ_le hδ_disc
    (mul_nonneg (le_trans (by positivity) (le_max_left B_away B_small))
      (Real.rpow_nonneg hδ.1.le _))
    ((le_max_left B_away B_small).trans
      (le_mul_of_one_le_right (le_trans (by positivity) (le_max_left _ _)) hrhs_ge1))
    fun α hαs hα hα_lt hu_min ↦ ?_
  have hα_le₀ : α ≤ α₀ := hα_lt.le.trans (min_le_left _ _)
  have hdiv := scaleNorm_one_le_of_upardel A.r_pos ha_pos hα
    ((le_max_right _ _).trans (hupardel hα hα_le₀ hδ.1.le hfδ_le hu_min).2)
  have hf₂_le : f₂ α ≤ C₂ * α ^ (κ * p) := by
    have hbd : ‖f₂ α‖ ≤ C₂ * ‖α ^ (κ * p)‖ := hIoc_O ⟨hα, hα_lt.le.trans (min_le_right _ _)⟩
    rwa [Real.norm_of_nonneg (hf₂_bd hα hα_le₀).1,
      Real.norm_of_nonneg (Real.rpow_nonneg hα.le _)] at hbd
  rw [hαs, withTopRpowNeg_coe, Real.norm_of_nonneg (Real.rpow_nonneg hα.le _),
    Real.norm_of_nonneg (inv_nonneg.mpr hδ.1.le)] at hcor_δ
  have hterm1 : f₂ α * α ^ (-κ) ≤ C₂ * C_cor ^ e₁ * δ ^ (-(1 - p) / (p + A.a)) := by
    have hexp_α : α ^ (κ * p - κ) = (α ^ (-(κ * (p + A.a)))) ^ e₁ := by
      rw [← Real.rpow_mul hα.le]; congr 1; dsimp only [e₁]; field_simp [hpa.ne']; ring
    have hpow_le : (α ^ (-(κ * (p + A.a)))) ^ e₁ ≤ C_cor ^ e₁ * δ ^ (-(1 - p) / (p + A.a)) :=
      (Real.rpow_le_rpow (Real.rpow_nonneg hα.le _) hcor_δ he₁).trans_eq
        (by rw [const_mul_inv_rpow hC_cor.le hδ.1]; congr 2; dsimp only [e₁]; ring)
    calc f₂ α * α ^ (-κ)
        ≤ (C₂ * α ^ (κ * p)) * α ^ (-κ) :=
          mul_le_mul_of_nonneg_right hf₂_le (Real.rpow_nonneg hα.le _)
      _ = C₂ * (α ^ (-(κ * (p + A.a)))) ^ e₁ := by
          rw [mul_assoc, ← Real.rpow_add hα, ← sub_eq_add_neg, hexp_α]
      _ ≤ C₂ * C_cor ^ e₁ * δ ^ (-(1 - p) / (p + A.a)) :=
          (mul_le_mul_of_nonneg_left hpow_le hC₂.le).trans_eq (by ring)
  have hterm2 := mul_le_mul_of_nonneg_left
    (delta_mul_rpow_neg_inv_r_le A.r_pos ha_pos hp0.le hα hδ.1 hC_cor.le hcor_δ)
    (erConst_pos A.r).le
  calc A.G.posTypeScaleNorm 1 (ustar δ - A.ubar)
      ≤ f₂ α * α ^ (-κ) + erConst A.r * (δ * α ^ (-(1 / A.r))) := hdiv
    _ ≤ B_small * δ ^ (-(1 - p) / (p + A.a)) := by dsimp only [B_small, e₂]; linarith
    _ ≤ max B_away B_small * δ ^ (-(1 - p) / (p + A.a)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.1.le _)

/-- **Corollary `\ref{th:upardel_cor_b}`, item 3 (low-order smoothness)**:
if `u† ∈ D(log G)`, then `‖u_{α_*}^δ - ubar‖₁ = O(δ ^ (-1 / a) * φ(δ) ^ (1 + 1 / a))`. -/
theorem upardel_cor_b_lowOrder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ A.G.posTypeLogDomain)
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1 (ustar δ - A.ubar)) =O[𝓝[>] 0]
      fun δ : ℝ ↦ δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a) := by
  have hu_cl : A.u_dag ∈ closure (A.G.range : Set X) :=
    A.G.posTypeLogDomain_subset_closure_range A.isPositiveType_G hu_dag
  obtain ⟨α₀, f₂, hα₀, ⟨_, hf₂_bd⟩, hupardel, _, _, hf₂_log⟩ := upardel_lemma A hu_cl
  set κ : ℝ := kappaParam A.r A.a; set q : ℝ := κ * A.a
  have hκ : 0 < κ := kappaParam_pos A.r_pos A.a_pos
  have ha_pos : 0 < A.a := A.a_pos; have hq : 0 < q := mul_pos hκ ha_pos
  obtain ⟨C₂, hC₂, hC₂_ev⟩ := (hf₂_log hu_dag).exists_pos
  obtain ⟨α_O, hα_O, hIoc_O⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC₂_ev.bound
  let α_cut : ℝ := Real.exp (-1 / κ)
  have hα_cut_pos : 0 < α_cut := Real.exp_pos _
  have hα_cut_lt1 : α_cut < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hκ)
  let α₁ : ℝ := min α₀ (min α_O α_cut)
  have hα₁ : 0 < α₁ := lt_min hα₀ (lt_min hα_O hα_cut_pos)
  have hα₁_lt1 : α₁ < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt hα_cut_lt1)
  obtain ⟨C_cor, hC_cor, hcor_ev⟩ := (upardel_cor_lowOrder A hu_dag hb hc hfδ hdisc).exists_pos
  let c_low : ℝ := C_cor⁻¹ ^ (1 / q)
  have hc_low : 0 < c_low := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨t₁, ht₁, c₄, _, hphi_cmp⟩ :=
    exists_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_le one_pos (one_div_pos.mpr hq) hc_low
  have ht_cut_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c_low * lowOrderChiNeg 1 δ ^ (1 / q) ≤ α_cut := by
    have h0 := (Real.continuousAt_rpow_const 0 (1 / q)
      (Or.inr (one_div_pos.mpr hq).le)).tendsto.comp (tendsto_lowOrderChiNeg_zero one_pos)
    rw [Real.zero_rpow (one_div_pos.mpr hq).ne'] at h0
    exact ((by simpa only [Function.comp_def, mul_zero] using h0.const_mul c_low :
      Tendsto (fun δ : ℝ ↦ c_low * lowOrderChiNeg 1 δ ^ (1 / q)) (𝓝[>] 0) (𝓝 0))).eventually
      (ge_mem_nhds hα_cut_pos)
  have hchi_inv_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), lowOrderChiNeg (1 / (A.a + 1)) δ ≤ 1 :=
    (tendsto_lowOrderChiNeg_zero (div_pos one_pos (by linarith))).eventually
      (ge_mem_nhds zero_lt_one)
  let B_away : ℝ := α₁ ^ (-(1 / A.r)) * (‖A.F A.ubar - A.f_dag‖ + 1)
  let B_small : ℝ := C₂ * c₄ * c_low ^ (-κ) + erConst A.r * C_cor ^ ((A.a + 1) / A.a)
  refine IsBigO.of_bound (max B_away B_small) ?_
  filter_upwards [Ioc_mem_nhdsGT ht₁.1, hcor_ev.bound, ht_cut_ev, hchi_inv_ev, hfδ, hdisc]
    with δ hδ hcor_δ ht_cut hchi_inv hfδ_le hδ_disc
  have hδ1 : δ < 1 := hδ.2.trans_lt ht₁.2
  have hphi_pos : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ.1 hδ1
  have hrhs_nn : 0 ≤ δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a) :=
    mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hphi_pos.le _)
  have hrhs_ge1 : 1 ≤ δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a) :=
    rpow_neg_mul_lowOrderPhi_ge_one ha_pos hδ.1 hδ1 hchi_inv
  rw [Real.norm_of_nonneg (A.G.posTypeScaleNorm_nonneg 1 _), Real.norm_of_nonneg hrhs_nn]
  refine scaleNorm_one_discrepancy_split A hα₁ hδ1.le hfδ_le hδ_disc
    (mul_nonneg (le_trans (by positivity) (le_max_left B_away B_small)) hrhs_nn)
    ((le_max_left B_away B_small).trans
      (le_mul_of_one_le_right (le_trans (by positivity) (le_max_left _ _)) hrhs_ge1))
    fun α hαs hα hα_lt hu_min ↦ ?_
  have hα_le₀ : α ≤ α₀ := hα_lt.le.trans (min_le_left _ _)
  have hα_le_cut : α ≤ α_cut := hα_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdiv := scaleNorm_one_le_of_upardel A.r_pos ha_pos hα
    ((le_max_right _ _).trans (hupardel hα hα_le₀ hδ.1.le hfδ_le hu_min).2)
  have hf₂_le : f₂ α ≤ C₂ * lowOrderPhi α := by
    have hbd : ‖f₂ α‖ ≤ C₂ * ‖lowOrderPhi α‖ :=
      hIoc_O ⟨hα, hα_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    rwa [Real.norm_of_nonneg (hf₂_bd hα hα_le₀).1,
      Real.norm_of_nonneg (lowOrderPhi_pos hα (hα_lt.trans hα₁_lt1)).le] at hbd
  rw [hαs, withTopRpowNeg_coe, Real.norm_of_nonneg (Real.rpow_nonneg hα.le _),
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.1.le) hphi_pos.le)] at hcor_δ
  let t_lo : ℝ := c_low * lowOrderChiNeg 1 δ ^ (1 / q)
  have hchi1_pos : 0 < lowOrderChiNeg 1 δ := lowOrderChiNeg_pos hδ.1 hδ1
  have ht_lo_pos : 0 < t_lo := mul_pos hc_low (Real.rpow_pos_of_pos hchi1_pos _)
  have ht_lo_le_α : t_lo ≤ α := by
    have h1 : (α ^ q)⁻¹ ≤ (C_cor⁻¹ * lowOrderChiNeg 1 δ)⁻¹ := by
      rw [← Real.rpow_neg hα.le]; refine hcor_δ.trans_eq ?_
      rw [lowOrderChiNeg_eq_rpow_div_lowOrderPhi, Real.rpow_one, mul_inv, inv_inv, inv_div,
        div_eq_mul_inv, mul_comm (lowOrderPhi δ)]
    have hr := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC_cor.le) hchi1_pos.le)
      ((inv_le_inv₀ (Real.rpow_pos_of_pos hα q) (mul_pos (inv_pos.mpr hC_cor) hchi1_pos)).mp h1)
      (one_div_pos.mpr hq).le
    rwa [Real.mul_rpow (inv_nonneg.mpr hC_cor.le) hchi1_pos.le,
      ← Real.rpow_mul hα.le, mul_one_div_cancel hq.ne', Real.rpow_one] at hr
  have ht_lo_pow : t_lo ^ (-κ) =
      c_low ^ (-κ) * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 / A.a)) := by
    dsimp only [t_lo]
    rw [Real.mul_rpow hc_low.le (Real.rpow_nonneg hchi1_pos.le _), ← Real.rpow_mul hchi1_pos.le,
      show (1 / q) * (-κ) = -(1 / A.a) by dsimp only [q]; field_simp [hκ.ne', ha_pos.ne'],
      lowOrderChiNeg_eq_rpow_div_lowOrderPhi, Real.rpow_one,
      Real.rpow_neg (div_nonneg hδ.1.le hphi_pos.le), Real.div_rpow hδ.1.le hphi_pos.le,
      inv_div, div_eq_mul_inv, ← Real.rpow_neg hδ.1.le]; ring
  have hterm1 : f₂ α * α ^ (-κ) ≤
      C₂ * c₄ * c_low ^ (-κ) * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a)) := by
    have hanti := antitoneOn_lowOrderPhi_mul_rpow_neg hκ ⟨ht_lo_pos, ht_cut⟩ ⟨hα, hα_le_cut⟩
      ht_lo_le_α
    calc f₂ α * α ^ (-κ)
        ≤ C₂ * (lowOrderPhi α * α ^ (-κ)) :=
          (mul_le_mul_of_nonneg_right hf₂_le (Real.rpow_nonneg hα.le _)).trans_eq (by ring)
      _ ≤ C₂ * (lowOrderPhi t_lo * t_lo ^ (-κ)) := mul_le_mul_of_nonneg_left hanti hC₂.le
      _ ≤ C₂ * ((c₄ * lowOrderPhi δ) * t_lo ^ (-κ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hphi_cmp δ hδ).2 (Real.rpow_nonneg ht_lo_pos.le _)) hC₂.le
      _ = C₂ * c₄ * c_low ^ (-κ) * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a)) := by
          rw [ht_lo_pow, Real.rpow_add hphi_pos, Real.rpow_one]; ring
  have hterm2 : erConst A.r * (δ * α ^ (-(1 / A.r))) ≤
      erConst A.r * C_cor ^ ((A.a + 1) / A.a) *
        (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a)) := by
    have h0 := delta_mul_rpow_neg_inv_r_le A.r_pos ha_pos le_rfl hα hδ.1
      (mul_nonneg hC_cor.le hphi_pos.le)
      (by rw [zero_add]; exact hcor_δ.trans_eq (by ring))
    simp only [zero_add, sub_zero, neg_div] at h0
    have hpow_le : δ * α ^ (-(1 / A.r)) ≤
        C_cor ^ ((A.a + 1) / A.a) * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a)) := by
      refine h0.trans_eq ?_
      rw [Real.mul_rpow hC_cor.le hphi_pos.le,
        show (A.a + 1) / A.a = 1 + 1 / A.a by field_simp [ha_pos.ne']]; ring
    exact (mul_le_mul_of_nonneg_left hpow_le (erConst_pos A.r).le).trans_eq (by ring)
  calc A.G.posTypeScaleNorm 1 (ustar δ - A.ubar)
      ≤ f₂ α * α ^ (-κ) + erConst A.r * (δ * α ^ (-(1 / A.r))) := hdiv
    _ ≤ B_small * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a)) := by
        dsimp only [B_small]; linarith
    _ ≤ max B_away B_small * (δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nn

end DiscrepancyEstimates

/-! ### 5. Main Theorem `\ref{th:discrepancy_main_result}` -/

section MainTheorem

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

private lemma discrepancy_interp_bound (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS)
    {b c : ℝ} {fδ : ℝ → Y} {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ))
    {β : ℝ → ℝ} (hβ_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < β δ)
    (haux_neg : (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a)
        (auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag)) =O[𝓝[>] 0] id) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖ustar δ - A.u_dag‖ ≤ K * δ ^ (1 / (1 + A.a)) *
          (A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
            A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar)) ^
            (A.a / (1 + A.a)) +
        ‖auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag‖ := by
  obtain ⟨c_int, hc_int, hc_interp⟩ := A.G.exists_posTypeScaleNorm_le_interp A.isPositiveType_G
    A.injective_G (τ₁ := -A.a) (τ₂ := 0) (τ₃ := 1) (neg_lt_zero.mpr A.a_pos) zero_lt_one
  obtain ⟨C_neg, hC_neg, hneg_ev⟩ := ((upardel_norma_lemma A hfδ hdisc).add haux_neg).exists_pos
  have ha1 : 0 < 1 + A.a := by linarith [A.a_pos]
  refine ⟨c_int * C_neg ^ (1 / (1 + A.a)), mul_pos hc_int (Real.rpow_pos_of_pos hC_neg _), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hβ_pos, hneg_ev.bound, hdisc]
    with δ (hδ : 0 < δ) hβδ hneg_bd hδ_disc
  set uaux := auxElem A.G R A.ubar A.u_dag (β δ)
  have hu_sub := hδ_disc.sub_mem_range A.injective_G A.r_pos A.ubar_mem_DF
  have haux_sub := auxElem_sub_ubar_mem_range A.G R A.ubar A.u_dag hβδ
  have hmem1 : ustar δ - uaux ∈ A.G.posTypeScaleSubmodule 1 := by
    rw [A.G.posTypeScaleSubmodule_one, show ustar δ - uaux = (ustar δ - A.ubar) - (uaux - A.ubar)
      by abel]
    exact Submodule.sub_mem _ hu_sub haux_sub
  have hinterp := hc_interp (ustar δ - uaux) hmem1
  rw [A.G.posTypeScaleNorm_zero_index,
    show (1 - 0 : ℝ) / (1 - (-A.a)) = 1 / (1 + A.a) by ring,
    show (0 - (-A.a) : ℝ) / (1 - (-A.a)) = A.a / (1 + A.a) by ring] at hinterp
  have hneg_tri : A.G.posTypeScaleNorm (-A.a) (ustar δ - uaux) ≤
      A.G.posTypeScaleNorm (-A.a) (ustar δ - A.u_dag) +
        A.G.posTypeScaleNorm (-A.a) (uaux - A.u_dag) := by
    rw [A.scaleNorm_neg_a_eq, A.scaleNorm_neg_a_eq, A.scaleNorm_neg_a_eq,
      show ustar δ - uaux = (ustar δ - A.u_dag) - (uaux - A.u_dag) by abel, map_sub]
    exact norm_sub_le _ _
  have hneg_le : A.G.posTypeScaleNorm (-A.a) (ustar δ - uaux) ≤ C_neg * δ := by
    rw [Real.norm_of_nonneg (add_nonneg (A.G.posTypeScaleNorm_nonneg (-A.a) _)
        (A.G.posTypeScaleNorm_nonneg (-A.a) _)),
      show ‖id δ‖ = δ from Real.norm_of_nonneg hδ.le] at hneg_bd
    exact hneg_tri.trans hneg_bd
  have hone_tri : A.G.posTypeScaleNorm 1 (ustar δ - uaux) ≤
      A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) + A.G.posTypeScaleNorm 1 (uaux - A.ubar) := by
    rw [show ustar δ - uaux = (ustar δ - A.ubar) - (uaux - A.ubar) by abel]
    exact A.G.posTypeScaleNorm_one_sub_le A.injective_G hu_sub haux_sub
  have htri : ‖ustar δ - A.u_dag‖ ≤ ‖ustar δ - uaux‖ + ‖uaux - A.u_dag‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (ustar δ - uaux) (uaux - A.u_dag)
  have hdiff_le : ‖ustar δ - uaux‖ ≤ c_int * C_neg ^ (1 / (1 + A.a)) * δ ^ (1 / (1 + A.a)) *
      (A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
        A.G.posTypeScaleNorm 1 (uaux - A.ubar)) ^ (A.a / (1 + A.a)) := by
    have hr1 := Real.rpow_le_rpow (A.G.posTypeScaleNorm_nonneg (-A.a) _) hneg_le
      (div_nonneg zero_le_one ha1.le)
    have hr2 := Real.rpow_le_rpow (A.G.posTypeScaleNorm_nonneg 1 _) hone_tri
      (div_nonneg A.a_pos.le ha1.le)
    calc ‖ustar δ - uaux‖
        ≤ c_int * A.G.posTypeScaleNorm (-A.a) (ustar δ - uaux) ^ (1 / (1 + A.a)) *
            A.G.posTypeScaleNorm 1 (ustar δ - uaux) ^ (A.a / (1 + A.a)) := hinterp
      _ ≤ c_int * (C_neg * δ) ^ (1 / (1 + A.a)) *
            (A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
              A.G.posTypeScaleNorm 1 (uaux - A.ubar)) ^ (A.a / (1 + A.a)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 hc_int.le) hr2
            (Real.rpow_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) _)
            (mul_nonneg hc_int.le (Real.rpow_nonneg (mul_nonneg hC_neg.le hδ.le) _))
      _ = c_int * C_neg ^ (1 / (1 + A.a)) * δ ^ (1 / (1 + A.a)) *
            (A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
              A.G.posTypeScaleNorm 1 (uaux - A.ubar)) ^ (A.a / (1 + A.a)) := by
          rw [Real.mul_rpow hC_neg.le hδ.le]; ring
  exact htri.trans (add_le_add hdiff_le le_rfl)

/-- **Theorem `\ref{th:discrepancy_main_result}`, item 1 (no explicit smoothness)**:
if `u† ∈ closure (range G)`, then `‖u_{α_*}^δ - u†‖ → 0` as `δ → 0⁺`. -/
theorem discrepancy_main_result_noSmoothness
    (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    Tendsto (fun δ : ℝ ↦ ‖ustar δ - A.u_dag‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨p₀, cStar, cS, R, hp₀⟩ := exists_posTypeRegFamily_ge A
  let β : ℝ → ℝ := fun δ ↦ δ ^ (1 / A.a)
  have hβ_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < β δ :=
    Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ Real.rpow_pos_of_pos hδ (1 / A.a)
  have haux := auxel_2_noSmoothness A R hp₀ hu_dag one_pos; dsimp only at haux
  have haux_lim : Tendsto (fun δ : ℝ ↦ ‖auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag‖)
      (𝓝[>] 0) (𝓝 0) := by simpa only [one_mul, β] using haux.1
  have haux_neg : (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a)
      (auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag)) =O[𝓝[>] 0] id := by
    simpa only [one_mul, β] using haux.2.1
  have haux_one : (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1
      (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar)) =o[𝓝[>] 0] fun δ ↦ δ ^ (-(1 / A.a)) := by
    simpa only [one_mul, β] using haux.2.2
  obtain ⟨K, hK, hbd⟩ := discrepancy_interp_bound A R hfδ hdisc hβ_pos haux_neg
  have hsum_o := (upardel_cor_b_noSmoothness A hu_dag hb hc hfδ hdisc).add haux_one
  have hfirst_lim : Tendsto
      (fun δ : ℝ ↦ K * δ ^ (1 / (1 + A.a)) *
        (A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
          A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar)) ^
            (A.a / (1 + A.a))) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have ha1 : 0 < 1 + A.a := by linarith [A.a_pos]
    let ε₁ : ℝ := (ε / (2 * K)) ^ ((1 + A.a) / A.a)
    have hε₁ : 0 < ε₁ := Real.rpow_pos_of_pos (by positivity) _
    have hε₁_bd : K * ε₁ ^ (A.a / (1 + A.a)) = ε / 2 := by
      dsimp only [ε₁]; rw [← Real.rpow_mul (by positivity),
        show (1 + A.a) / A.a * (A.a / (1 + A.a)) = 1 by field_simp [A.a_pos.ne', ha1.ne'],
        Real.rpow_one]; field_simp [hK.ne']
    filter_upwards [self_mem_nhdsWithin, (Asymptotics.isLittleO_iff.mp hsum_o) hε₁]
      with δ (hδ : 0 < δ) hsum_δ
    have hS_nn : 0 ≤ A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
        A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar) :=
      add_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) (A.G.posTypeScaleNorm_nonneg 1 _)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    rw [Real.norm_of_nonneg hS_nn, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)] at hsum_δ
    have hpow_le : (A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
          A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar)) ^
            (A.a / (1 + A.a)) ≤ ε₁ ^ (A.a / (1 + A.a)) * δ ^ (-(1 / (1 + A.a))) := by
      refine (Real.rpow_le_rpow hS_nn hsum_δ (div_nonneg A.a_pos.le ha1.le)).trans_eq ?_
      rw [Real.mul_rpow hε₁.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le]
      congr 2; field_simp [A.a_pos.ne', ha1.ne']
    calc K * δ ^ (1 / (1 + A.a)) *
          (A.G.posTypeScaleNorm 1 (ustar δ - A.ubar) +
            A.G.posTypeScaleNorm 1 (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar)) ^
              (A.a / (1 + A.a))
        ≤ K * δ ^ (1 / (1 + A.a)) * (ε₁ ^ (A.a / (1 + A.a)) * δ ^ (-(1 / (1 + A.a)))) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hK.le (Real.rpow_nonneg hδ.le _))
      _ = (K * ε₁ ^ (A.a / (1 + A.a))) * (δ ^ (1 / (1 + A.a)) * δ ^ (-(1 / (1 + A.a)))) := by
          ring
      _ = ε / 2 := by rw [hε₁_bd, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, mul_one]
      _ < ε := half_lt_self hε
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
    (by simpa only [add_zero] using hfirst_lim.add haux_lim)

/-- **Theorem `\ref{th:discrepancy_main_result}`, item 2 (Hölder smoothness)**:
if `0 < p ≤ 1` and `u† ∈ X_p`, then `‖u_{α_*}^δ - u†‖ = O(δ ^ (p / (p + a)))` as `δ → 0⁺`. -/
theorem discrepancy_main_result_holder
    (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_dag : A.u_dag ∈ A.G.posTypeScaleSubmodule p)
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ ‖ustar δ - A.u_dag‖) =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (p / (p + A.a)) := by
  obtain ⟨p₀, cStar, cS, R, hp₀⟩ := exists_posTypeRegFamily_ge A
  let β : ℝ → ℝ := fun δ ↦ δ ^ (1 / (p + A.a))
  have hβ_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < β δ :=
    Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ Real.rpow_pos_of_pos hδ (1 / (p + A.a))
  have haux := auxel_2_holder A R hp₀ hp0 hp1 hu_dag one_pos; dsimp only at haux
  have haux_main : (fun δ : ℝ ↦ ‖auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag‖) =O[𝓝[>] 0]
      fun δ ↦ δ ^ (p / (p + A.a)) := by simpa only [one_mul, β] using haux.1
  have haux_neg : (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a)
      (auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag)) =O[𝓝[>] 0] id := by
    simpa only [one_mul, β] using haux.2.1
  have haux_one : (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1
      (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar)) =O[𝓝[>] 0]
      fun δ ↦ δ ^ (-(1 - p) / (p + A.a)) := by simpa only [one_mul, β] using haux.2.2
  obtain ⟨K, hK, hbd⟩ := discrepancy_interp_bound A R hfδ hdisc hβ_pos haux_neg
  have ha1 : 0 < 1 + A.a := by linarith [A.a_pos]
  have hpa : 0 < p + A.a := add_pos hp0 A.a_pos
  refine isBigO_interp_sum A.a_pos hK (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
    (fun δ ↦ add_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) (A.G.posTypeScaleNorm_nonneg 1 _))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ Real.rpow_nonneg hδ.le _)
    (Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ Real.rpow_nonneg hδ.le _)
    ((upardel_cor_b_holder A hp0 hp1 hu_dag hb hc hfδ hdisc).add haux_one) haux_main ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ,
    show 1 / (1 + A.a) + -(1 - p) / (p + A.a) * (A.a / (1 + A.a)) = p / (p + A.a) by
      field_simp [ha1.ne', hpa.ne']; ring]

/-- **Theorem `\ref{th:discrepancy_main_result}`, item 3 (low-order smoothness)**:
if `u† ∈ D(log G)`, then `‖u_{α_*}^δ - u†‖ = O(φ(δ))` as `δ → 0⁺`. -/
theorem discrepancy_main_result_lowOrder
    (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ A.G.posTypeLogDomain)
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (fun δ : ℝ ↦ ‖ustar δ - A.u_dag‖) =O[𝓝[>] 0] lowOrderPhi := by
  obtain ⟨p₀, cStar, cS, R, hp₀⟩ := exists_posTypeRegFamily_ge A
  let β : ℝ → ℝ := fun δ ↦ (δ / lowOrderPhi δ) ^ (1 / A.a)
  have hβ_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < β δ :=
    Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦
      Real.rpow_pos_of_pos (div_pos hδ.1 (lowOrderPhi_pos hδ.1 hδ.2)) (1 / A.a)
  have haux := auxel_2_lowOrder A R hp₀ hu_dag one_pos; dsimp only at haux
  have haux_main : (fun δ : ℝ ↦ ‖auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag‖) =O[𝓝[>] 0]
      lowOrderPhi := by simpa only [one_mul, β] using haux.1
  have haux_neg : (fun δ : ℝ ↦ A.G.posTypeScaleNorm (-A.a)
      (auxElem A.G R A.ubar A.u_dag (β δ) - A.u_dag)) =O[𝓝[>] 0] id := by
    simpa only [one_mul, β] using haux.2.1
  have haux_one : (fun δ : ℝ ↦ A.G.posTypeScaleNorm 1
      (auxElem A.G R A.ubar A.u_dag (β δ) - A.ubar)) =O[𝓝[>] 0]
      fun δ ↦ δ ^ (-(1 / A.a)) * lowOrderPhi δ ^ (1 + 1 / A.a) := by
    simpa only [one_mul, β] using haux.2.2
  obtain ⟨K, hK, hbd⟩ := discrepancy_interp_bound A R hfδ hdisc hβ_pos haux_neg
  have ha1 : 0 < 1 + A.a := by linarith [A.a_pos]
  refine isBigO_interp_sum A.a_pos hK (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
    (fun δ ↦ add_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) (A.G.posTypeScaleNorm_nonneg 1 _))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦
      mul_nonneg (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg (lowOrderPhi_pos hδ.1 hδ.2).le _))
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦ (lowOrderPhi_pos hδ.1 hδ.2).le)
    ((upardel_cor_b_lowOrder A hu_dag hb hc hfδ hdisc).add haux_one) haux_main ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hphi_pos : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ.1 hδ.2
  rw [Real.mul_rpow (Real.rpow_nonneg hδ.1.le _) (Real.rpow_nonneg hphi_pos.le _),
    ← Real.rpow_mul hδ.1.le, ← Real.rpow_mul hphi_pos.le,
    show -(1 / A.a) * (A.a / (1 + A.a)) = -(1 / (1 + A.a)) by
      field_simp [A.a_pos.ne', ha1.ne'],
    show (1 + 1 / A.a) * (A.a / (1 + A.a)) = 1 by field_simp [A.a_pos.ne', ha1.ne']; ring,
    Real.rpow_one, ← mul_assoc, ← Real.rpow_add hδ.1, add_neg_cancel, Real.rpow_zero, one_mul]

/-- **Main Theorem `\ref{th:discrepancy_main_result}`** (`arXiv:2305.00232v1`, Section 4):
under `MainAssumptions`, `‖fδ δ - f†‖ ≤ δ`, and `IsDiscrepancyParam` (`b > erConst A.r`, `c > 1`),
`ustar δ` converges strongly, at rate `O(δ ^ (p / (p + a)))` for `u† ∈ X_p`, and at rate `O(φ(δ))`
for `u† ∈ D(log G)`. -/
theorem discrepancy_main_result (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {b c : ℝ} (hb : erConst A.r < b) (hc : 1 < c) {fδ : ℝ → Y}
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    {αstar : ℝ → WithTop ℝ} {ustar : ℝ → X}
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b c (αstar δ) (ustar δ)) :
    (A.u_dag ∈ closure (A.G.range : Set X) →
      Tendsto (fun δ : ℝ ↦ ‖ustar δ - A.u_dag‖) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ {p : ℝ}, 0 < p → p ≤ 1 → A.u_dag ∈ A.G.posTypeScaleSubmodule p →
      (fun δ : ℝ ↦ ‖ustar δ - A.u_dag‖) =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (p / (p + A.a))) ∧
    (A.u_dag ∈ A.G.posTypeLogDomain →
      (fun δ : ℝ ↦ ‖ustar δ - A.u_dag‖) =O[𝓝[>] 0] lowOrderPhi) :=
  ⟨fun hu ↦ discrepancy_main_result_noSmoothness A hu hb hc hfδ hdisc,
   fun hp0 hp1 hu ↦ discrepancy_main_result_holder A hp0 hp1 hu hb hc hfδ hdisc,
   fun hu ↦ discrepancy_main_result_lowOrder A hu hb hc hfδ hdisc⟩

end MainTheorem

end Papers.arxiv_2305_00232
