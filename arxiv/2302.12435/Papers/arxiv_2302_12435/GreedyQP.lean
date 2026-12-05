module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masako Kishida, "Greedy Synthesis of Event- and Self-Triggered Controls with Control
Lyapunov-Barrier Function", arXiv:2302.12435 (v1), https://arxiv.org/abs/2302.12435. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2302.12435/README.md. -/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
public import Papers.arxiv_2302_12435.Preliminaries

/-!
# Greedy Slack-Augmented CLF-CBF Quadratic and Linear Programs

Formalization of the greedy slack-augmented quadratic program (`CLF-CBF-R-QP`) and its
guaranteed-feasibility and unpenalized-control linear programming reductions:

1. **Slack-augmented `CLF-CBF-R-QP`**: `Papers.«arxiv-2302.12435».greedyQPMat`,
   `Papers.«arxiv-2302.12435».greedyQPRhs`, feasibility characterizations
   `Papers.«arxiv-2302.12435».exists_isQPFeasible_greedyQP_iff` and
   `Papers.«arxiv-2302.12435».exists_isQPFeasible_greedyQP_iff_ne_or_le`, slack lower bound
   `Papers.«arxiv-2302.12435».le_rho₂_of_isQPFeasible_greedyQP`, block-diagonal weights
   `Papers.«arxiv-2302.12435».greedyBlockQ` / `Papers.«arxiv-2302.12435».greedyBlockC`,
   Frank–Wolfe attainment `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_greedyQP`, slack
   saturation identities, and strict uniqueness of the optimal control input
   `Papers.«arxiv-2302.12435».control_eq_of_isQPPrimalOpt_greedyQP`.
2. **Guaranteed-feasibility QP**: `Papers.«arxiv-2302.12435».guaranteedQPMat`,
   `Papers.«arxiv-2302.12435».guaranteedQPRhs`, feasibility under positive `(s₁, s₂)` margins,
   Frank–Wolfe attainment `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_guaranteedQP`, and the
   combined trigger equivalence `Papers.«arxiv-2302.12435».combinedTrigger_eq_zero_iff`.
3. **Unpenalized-control LP reduction & sign discrepancy**:
   `Papers.«arxiv-2302.12435».reducedLPMat`, `Papers.«arxiv-2302.12435».reducedLPRhs`,
   `Papers.«arxiv-2302.12435».repairedLPCost`, `Papers.«arxiv-2302.12435».printedLPCost`, exact
   primal optimality equivalence
   `Papers.«arxiv-2302.12435».isQPPrimalOpt_guaranteedQP_zero_iff_reducedLP`, LP strong duality
   `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_and_dual_reducedLP`, and the concrete
   counterexample `Papers.«arxiv-2302.12435».erratum_lp_objective_sign_counterexample`.

## Main declarations

- `Papers.«arxiv-2302.12435».greedyQPMat`, `Papers.«arxiv-2302.12435».greedyQPRhs`,
  `Papers.«arxiv-2302.12435».greedyBlockQ`, `Papers.«arxiv-2302.12435».greedyBlockC`,
  `Papers.«arxiv-2302.12435».isQPFeasible_greedyQP_iff`,
  `Papers.«arxiv-2302.12435».exists_isQPFeasible_greedyQP_iff`,
  `Papers.«arxiv-2302.12435».exists_isQPFeasible_greedyQP_iff_ne_or_le`,
  `Papers.«arxiv-2302.12435».le_rho₂_of_isQPFeasible_greedyQP`,
  `Papers.«arxiv-2302.12435».εCbf_le_cbfMargin_of_isQPFeasible_greedyQP`,
  `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_greedyQP`,
  `Papers.«arxiv-2302.12435».rho₁_eq_of_isQPPrimalOpt_greedyQP`,
  `Papers.«arxiv-2302.12435».rho₂_eq_of_isQPPrimalOpt_greedyQP`,
  `Papers.«arxiv-2302.12435».control_eq_of_isQPPrimalOpt_greedyQP`.
- `Papers.«arxiv-2302.12435».guaranteedQPMat`, `Papers.«arxiv-2302.12435».guaranteedQPRhs`,
  `Papers.«arxiv-2302.12435».isQPFeasible_guaranteedQP_iff`,
  `Papers.«arxiv-2302.12435».exists_isQPFeasible_guaranteedQP_of_margin`,
  `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_guaranteedQP`,
  `Papers.«arxiv-2302.12435».margins_of_isQPFeasible_guaranteedQP`,
  `Papers.«arxiv-2302.12435».combinedTrigger_eq_zero_iff`.
- `Papers.«arxiv-2302.12435».reducedLPMat`, `Papers.«arxiv-2302.12435».reducedLPRhs`,
  `Papers.«arxiv-2302.12435».repairedLPCost`, `Papers.«arxiv-2302.12435».printedLPCost`,
  `Papers.«arxiv-2302.12435».isQPPrimalOpt_guaranteedQP_zero_iff_reducedLP`,
  `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_and_dual_reducedLP`,
  `Papers.«arxiv-2302.12435».erratum_lp_objective_sign_counterexample`.

## Source correspondence

- Source preprint: `arXiv:2302.12435v1` (`arxiv.tex`).
- `\label{eq:CLBF_constraints_new}`, `\label{eq:CLF-CBF-R-QP}`, `\label{eq:sf}`:
  `Papers.«arxiv-2302.12435».greedyQPMat`, `Papers.«arxiv-2302.12435».greedyQPRhs`,
  `Papers.«arxiv-2302.12435».greedyBlockQ`, `Papers.«arxiv-2302.12435».greedyBlockC`,
  `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_greedyQP`,
  `Papers.«arxiv-2302.12435».control_eq_of_isQPPrimalOpt_greedyQP`.
- `\label{eq:CLF-CBF-R-QP2}` (first, Section 3.5.1), `\label{eq:tc3}`:
  `Papers.«arxiv-2302.12435».guaranteedQPMat`, `Papers.«arxiv-2302.12435».guaranteedQPRhs`,
  `Papers.«arxiv-2302.12435».exists_isQPFeasible_guaranteedQP_of_margin`,
  `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_guaranteedQP`,
  `Papers.«arxiv-2302.12435».combinedTrigger_eq_zero_iff`.
- `\label{eq:CLF-CBF-R-QP2}` (second, Section 3.5.2):
  `Papers.«arxiv-2302.12435».reducedLPMat`, `Papers.«arxiv-2302.12435».reducedLPRhs`,
  `Papers.«arxiv-2302.12435».repairedLPCost`,
  `Papers.«arxiv-2302.12435».isQPPrimalOpt_guaranteedQP_zero_iff_reducedLP`,
  `Papers.«arxiv-2302.12435».exists_isQPPrimalOpt_and_dual_reducedLP`.

## Formalization Notes

See `Papers/arxiv_2302_12435/README.md` (`## Formalization Notes`) for discussion of the
Section 3.5.2 (`\label{eq:CLF-CBF-R-QP2}`) unpenalized-control LP objective sign adjustment:
eliminating `ρ₁ ≤ b_clf(x) - L_g V(x) u` and `ρ₂ ≤ b_cbf(x) + L_g h(x) u` from
`-w₂ ρ₁ - w₃ ρ₂` (`w₂, w₃ ≥ 0`) yields the linear cost `(+w₂ L_g V(x) - w₃ L_g h(x)) u`
(`Papers.arxiv_2302_12435.repairedLPCost`), whereas the preprint prints
`(-w₂ L_g V(x) - w₃ L_g h(x)) u` (`Papers.arxiv_2302_12435.printedLPCost`), illustrated on a 1D
CLF-CBF plant in `Papers.arxiv_2302_12435.erratum_lp_objective_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12435

open Filter Metric Set
open scoped BigOperators Matrix NNReal

/-! ## 1. Slack-Augmented Greedy QP (`CLF-CBF-R-QP`) -/

section GreedyQPDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constraint matrix for `CLF-CBF-R-QP` in decision variable
$\mathbf{v} = [u, \rho_1, \rho_2]^\top \in \mathbb{R}^{m + 2}$ (`Fin m ⊕ Fin 2`). -/
noncomputable def greedyQPMat {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    Matrix (Fin 3) (Fin m ⊕ Fin 2) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | ⟨0, _⟩, .inl j => lieDerivVec g V x j
    | ⟨0, _⟩, .inr ⟨0, _⟩ => 1
    | ⟨0, _⟩, .inr ⟨1, _⟩ => 0
    | ⟨1, _⟩, .inl j => -lieDerivVec g h x j
    | ⟨1, _⟩, .inr ⟨0, _⟩ => 0
    | ⟨1, _⟩, .inr ⟨1, _⟩ => 1
    | ⟨2, _⟩, .inl _ => 0
    | ⟨2, _⟩, .inr ⟨0, _⟩ => 0
    | ⟨2, _⟩, .inr ⟨1, _⟩ => -1

theorem greedyQPMat_def {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    greedyQPMat g V h x = Matrix.of fun row col ↦
      match row, col with
      | ⟨0, _⟩, .inl j => lieDerivVec g V x j
      | ⟨0, _⟩, .inr ⟨0, _⟩ => 1
      | ⟨0, _⟩, .inr ⟨1, _⟩ => 0
      | ⟨1, _⟩, .inl j => -lieDerivVec g h x j
      | ⟨1, _⟩, .inr ⟨0, _⟩ => 0
      | ⟨1, _⟩, .inr ⟨1, _⟩ => 1
      | ⟨2, _⟩, .inl _ => 0
      | ⟨2, _⟩, .inr ⟨0, _⟩ => 0
      | ⟨2, _⟩, .inr ⟨1, _⟩ => -1 := rfl

/-- Right-hand side $[b_{\mathrm{clf}}(x),\, b_{\mathrm{cbf}}(x),\,
-\varepsilon_{\mathrm{cbf}}]^\top$ for `CLF-CBF-R-QP`. -/
noncomputable def greedyQPRhs (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (εCbf : ℝ)
    (x : E) : Fin 3 → ℝ :=
  ![bClf f V γ x, bCbf f h α x, -εCbf]

theorem greedyQPRhs_def (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (εCbf : ℝ) (x : E) :
    greedyQPRhs f V h γ α εCbf x = ![bClf f V γ x, bCbf f h α x, -εCbf] := rfl

@[grind =]
theorem isQPFeasible_greedyQP_iff {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (εCbf : ℝ) (x : E)
    (v : Fin m ⊕ Fin 2 → ℝ) :
    Optimization.IsQPFeasible (greedyQPMat g V h x)
        (greedyQPRhs f V h γ α εCbf x) v ↔
      lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl) + v (Sum.inr 0) ≤ bClf f V γ x ∧
        -(lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl)) + v (Sum.inr 1) ≤ bCbf f h α x ∧
        εCbf ≤ v (Sum.inr 1) := by
  rw [Optimization.isQPFeasible_iff]
  have hrow : ∀ (i : Fin 3),
      (greedyQPMat g V h x *ᵥ v) i ≤ greedyQPRhs f V h γ α εCbf x i ↔
        match i with
        | ⟨0, _⟩ => lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl) + v (Sum.inr 0) ≤ bClf f V γ x
        | ⟨1, _⟩ => -(lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl)) + v (Sum.inr 1) ≤ bCbf f h α x
        | ⟨2, _⟩ => εCbf ≤ v (Sum.inr 1) := by
    intro i
    fin_cases i <;>
      simp [greedyQPMat, greedyQPRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  constructor
  · intro h
    exact ⟨(hrow 0).mp (h 0), (hrow 1).mp (h 1), (hrow 2).mp (h 2)⟩
  · rintro ⟨h0, h1, h2⟩ i
    rw [hrow i]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Every feasible vector `[u, ρ₁, ρ₂]` for `CLF-CBF-R-QP` satisfies `ε_cbf ≤ ρ₂`. -/
theorem le_rho₂_of_isQPFeasible_greedyQP {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {εCbf : ℝ} {x : E} {v : Fin m ⊕ Fin 2 → ℝ}
    (hv : Optimization.IsQPFeasible (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) v) :
    εCbf ≤ v (Sum.inr 1) :=
  ((isQPFeasible_greedyQP_iff f g V h γ α εCbf x v).mp hv).2.2

/-- Every feasible vector `[u, ρ₁, ρ₂]` for `CLF-CBF-R-QP` satisfies
`ε_cbf ≤ L_g h(x) u + b_cbf(x)`. -/
theorem εCbf_le_cbfMargin_of_isQPFeasible_greedyQP {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {εCbf : ℝ} {x : E} {v : Fin m ⊕ Fin 2 → ℝ}
    (hv : Optimization.IsQPFeasible (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) v) :
    εCbf ≤ lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl) + bCbf f h α x := by
  obtain ⟨_, h2, h3⟩ := (isQPFeasible_greedyQP_iff f g V h γ α εCbf x v).mp hv
  linarith

/-- Feasibility of `CLF-CBF-R-QP` at `x` holds if and only if some control input `u` satisfies
`ε_cbf ≤ L_g h(x) u + b_cbf(x)`. -/
theorem exists_isQPFeasible_greedyQP_iff {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (εCbf : ℝ) (x : E) :
    (∃ v, Optimization.IsQPFeasible (greedyQPMat g V h x)
        (greedyQPRhs f V h γ α εCbf x) v) ↔
      ∃ u : Fin m → ℝ, εCbf ≤ lieDerivVec g h x ⬝ᵥ u + bCbf f h α x := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v ∘ Sum.inl, εCbf_le_cbfMargin_of_isQPFeasible_greedyQP hv⟩
  · rintro ⟨u, hu⟩
    refine ⟨Sum.elim u ![bClf f V γ x - lieDerivVec g V x ⬝ᵥ u, εCbf], ?_⟩
    rw [isQPFeasible_greedyQP_iff]
    simp only [Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨le_of_eq (add_sub_cancel _ _), ?_, le_rfl⟩
    linarith

/-- Necessary and sufficient condition for feasibility of `CLF-CBF-R-QP` at `x`: either
`L_g h(x) ≠ 0` or `ε_cbf ≤ b_cbf(x)`. -/
theorem exists_isQPFeasible_greedyQP_iff_ne_or_le {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (εCbf : ℝ) (x : E) :
    (∃ v, Optimization.IsQPFeasible (greedyQPMat g V h x)
        (greedyQPRhs f V h γ α εCbf x) v) ↔
      lieDerivVec g h x ≠ 0 ∨ εCbf ≤ bCbf f h α x := by
  rw [exists_isQPFeasible_greedyQP_iff]
  by_cases hg : lieDerivVec g h x = 0
  · simp [hg]
  · refine iff_of_true ?_ (Or.inl hg)
    have hne : ∃ j : Fin m, lieDerivVec g h x j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (funext hall)
    obtain ⟨j, hj⟩ := hne
    refine ⟨((εCbf - bCbf f h α x) / lieDerivVec g h x j) • Pi.single j 1, ?_⟩
    simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, div_mul_cancel₀ _ hj,
      sub_add_cancel, le_rfl]

end GreedyQPDefs

section GreedyQPAttainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block-diagonal Hessian `diag(w₁, 0, 0)` on `Fin m ⊕ Fin 2` for `CLF-CBF-R-QP`. -/
def greedyBlockQ {m : ℕ} (w₁ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks w₁ 0 0 0

theorem greedyBlockQ_def {m : ℕ} (w₁ : Matrix (Fin m) (Fin m) ℝ) :
    greedyBlockQ w₁ = Matrix.fromBlocks w₁ 0 0 0 := rfl

/-- Linear weight vector `[0, -w₂, -w₃]ᵀ` on `Fin m ⊕ Fin 2` for `CLF-CBF-R-QP`. -/
def greedyBlockC {m : ℕ} (w₂ w₃ : ℝ) : Fin m ⊕ Fin 2 → ℝ :=
  Sum.elim (0 : Fin m → ℝ) ![-w₂, -w₃]

theorem greedyBlockC_def {m : ℕ} (w₂ w₃ : ℝ) :
    greedyBlockC w₂ w₃ = Sum.elim (0 : Fin m → ℝ) ![-w₂, -w₃] := rfl

private lemma greedyBlockQ_mulVec_inl {m : ℕ} (w₁ : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m ⊕ Fin 2 → ℝ) (i : Fin m) :
    (greedyBlockQ w₁ *ᵥ v) (Sum.inl i) = (w₁ *ᵥ (v ∘ Sum.inl)) i := by
  simp [greedyBlockQ_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma greedyBlockQ_mulVec_inr {m : ℕ} (w₁ : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m ⊕ Fin 2 → ℝ) (i : Fin 2) :
    (greedyBlockQ w₁ *ᵥ v) (Sum.inr i) = 0 := by
  simp [greedyBlockQ_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Exact evaluation of `Optimization.qpObj` for the block-diagonal `CLF-CBF-R-QP` weights
`diag(w₁, 0, 0)` and `[0, -w₂, -w₃]ᵀ`. -/
theorem qpObj_greedyBlock_eq {m : ℕ} (w₁ : Matrix (Fin m) (Fin m) ℝ) (w₂ w₃ : ℝ)
    (v : Fin m ⊕ Fin 2 → ℝ) :
    Optimization.qpObj (greedyBlockQ w₁) (greedyBlockC w₂ w₃) v =
      (1 / 2 : ℝ) * ((v ∘ Sum.inl) ⬝ᵥ (w₁ *ᵥ (v ∘ Sum.inl))) -
        w₂ * v (Sum.inr 0) - w₃ * v (Sum.inr 1) := by
  rw [Optimization.qpObj_def]
  have hc : greedyBlockC w₂ w₃ ⬝ᵥ v = -w₂ * v (Sum.inr 0) - w₃ * v (Sum.inr 1) := by
    rw [greedyBlockC_def]
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add]
    ring
  have hq : v ⬝ᵥ (greedyBlockQ w₁ *ᵥ v) = (v ∘ Sum.inl) ⬝ᵥ (w₁ *ᵥ (v ∘ Sum.inl)) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, greedyBlockQ_mulVec_inl,
      greedyBlockQ_mulVec_inr, mul_zero, add_zero, Function.comp_apply]
  rw [hc, hq]
  ring

/-- Positive semidefiniteness of `Papers.«arxiv-2302.12435».greedyBlockQ w₁` whenever
`w₁.PosSemidef`. -/
theorem greedyBlockQ_posSemidef_of_posSemidef {m : ℕ} {w₁ : Matrix (Fin m) (Fin m) ℝ}
    (hw₁ : w₁.PosSemidef) : (greedyBlockQ w₁).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [greedyBlockQ_def, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, star_trivial]
    exact congr_fun (congr_fun hw₁.isHermitian.eq i) j
  · have hquad : star v ⬝ᵥ (greedyBlockQ w₁ *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (w₁ *ᵥ (v ∘ Sum.inl)) := by
      simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, greedyBlockQ_mulVec_inl,
        greedyBlockQ_mulVec_inr, Pi.star_apply, star_trivial, mul_zero, add_zero,
        Function.comp_apply]
    rw [hquad]
    exact hw₁.dotProduct_mulVec_nonneg (v ∘ Sum.inl)

/-- Unconditional lower boundedness of the `CLF-CBF-R-QP` objective on the feasible polyhedron
whenever `w₁.PosDef` and `0 ≤ w₂`, `0 ≤ w₃`. -/
theorem bddBelow_qpObj_greedyQP {m : ℕ} {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ}
    (hw₁ : w₁.PosDef) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (f : E → E) (g : Fin m → E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (εCbf : ℝ) (x : E) :
    BddBelow (Optimization.qpObj (greedyBlockQ w₁) (greedyBlockC w₂ w₃) ''
      Optimization.qpFeasibleSet (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x)) := by
  let gEff : Fin m → ℝ := w₂ • lieDerivVec g V x - w₃ • lieDerivVec g h x
  let u₀ : Fin m → ℝ := Optimization.qpUnconstrainedMin w₁ gEff
  refine ⟨Optimization.qpObj w₁ gEff u₀ - w₂ * bClf f V γ x - w₃ * bCbf f h α x, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [Optimization.mem_qpFeasibleSet_iff, isQPFeasible_greedyQP_iff] at hv
  obtain ⟨h1, h2, _⟩ := hv
  let u : Fin m → ℝ := v ∘ Sum.inl
  have hρ₁ : v (Sum.inr 0) ≤ bClf f V γ x - lieDerivVec g V x ⬝ᵥ u := by linarith
  have hρ₂ : v (Sum.inr 1) ≤ bCbf f h α x + lieDerivVec g h x ⬝ᵥ u := by linarith
  have hw₂_le : w₂ * v (Sum.inr 0) ≤ w₂ * (bClf f V γ x - lieDerivVec g V x ⬝ᵥ u) :=
    mul_le_mul_of_nonneg_left hρ₁ hw₂
  have hw₃_le : w₃ * v (Sum.inr 1) ≤ w₃ * (bCbf f h α x + lieDerivVec g h x ⬝ᵥ u) :=
    mul_le_mul_of_nonneg_left hρ₂ hw₃
  have hu_le : Optimization.qpObj w₁ gEff u₀ ≤ Optimization.qpObj w₁ gEff u :=
    Optimization.qpObj_qpUnconstrainedMin_le hw₁ gEff u
  have hgEff : gEff ⬝ᵥ u = w₂ * (lieDerivVec g V x ⬝ᵥ u) - w₃ * (lieDerivVec g h x ⬝ᵥ u) := by
    simp only [gEff, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [Optimization.qpObj_def (H := w₁) (g := gEff) (p := u), hgEff] at hu_le
  rw [qpObj_greedyBlock_eq]
  linarith

/-- Global primal attainment (via Frank–Wolfe attainment) for `CLF-CBF-R-QP` when `w₁.PosDef`,
`0 ≤ w₂`, `0 ≤ w₃`, and the CBF feasibility condition `L_g h(x) ≠ 0 ∨ ε_cbf ≤ b_cbf(x)` holds. -/
theorem exists_isQPPrimalOpt_greedyQP {m : ℕ} {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ}
    (hw₁ : w₁.PosDef) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (f : E → E) (g : Fin m → E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (εCbf : ℝ) (x : E)
    (hfeas : lieDerivVec g h x ≠ 0 ∨ εCbf ≤ bCbf f h α x) :
    ∃ vStar, Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) vStar := by
  obtain ⟨v₀, hv₀⟩ := (exists_isQPFeasible_greedyQP_iff_ne_or_le f g V h γ α εCbf x).mpr hfeas
  exact Optimization.exists_isQPPrimalOpt_of_bddBelow (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
    (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) ⟨v₀, hv₀⟩
    (bddBelow_qpObj_greedyQP hw₁ hw₂ hw₃ f g V h γ α εCbf x)

/-- Whenever `0 < w₂`, any primal minimizer `[u*, ρ₁*, ρ₂*]` of `CLF-CBF-R-QP` saturates the CLF
slack inequality `ρ₁* = b_clf(x) - L_g V(x) u*`. -/
theorem rho₁_eq_of_isQPPrimalOpt_greedyQP {m : ℕ} {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ}
    (hw₂ : 0 < w₂) {f : E → E} {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ}
    {εCbf : ℝ} {x : E} {vStar : Fin m ⊕ Fin 2 → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) vStar) :
    vStar (Sum.inr 0) = bClf f V γ x - lieDerivVec g V x ⬝ᵥ (vStar ∘ Sum.inl) := by
  obtain ⟨h1, h2, h3⟩ := (isQPFeasible_greedyQP_iff f g V h γ α εCbf x vStar).mp hopt.feasible
  refine le_antisymm (by linarith) ?_
  by_contra hlt
  push Not at hlt
  let ρ₁' : ℝ := bClf f V γ x - lieDerivVec g V x ⬝ᵥ (vStar ∘ Sum.inl)
  let v' : Fin m ⊕ Fin 2 → ℝ := Sum.elim (vStar ∘ Sum.inl) ![ρ₁', vStar (Sum.inr 1)]
  have hv' : Optimization.IsQPFeasible (greedyQPMat g V h x)
      (greedyQPRhs f V h γ α εCbf x) v' := by
    rw [isQPFeasible_greedyQP_iff]
    simp only [v', Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, ρ₁']
    exact ⟨le_of_eq (add_sub_cancel _ _), h2, h3⟩
  have hle := hopt.le_of_feasible hv'
  rw [qpObj_greedyBlock_eq, qpObj_greedyBlock_eq] at hle
  have hcomp : v' ∘ Sum.inl = vStar ∘ Sum.inl := rfl
  have hr₀ : v' (Sum.inr 0) = ρ₁' := rfl
  have hr₁ : v' (Sum.inr 1) = vStar (Sum.inr 1) := rfl
  rw [hcomp, hr₀, hr₁] at hle
  have hmul : w₂ * ρ₁' ≤ w₂ * vStar (Sum.inr 0) := by linarith
  exact not_lt_of_ge (le_of_mul_le_mul_left hmul hw₂) hlt

/-- Whenever `0 < w₃`, any primal minimizer `[u*, ρ₁*, ρ₂*]` of `CLF-CBF-R-QP` saturates the CBF
slack inequality `ρ₂* = b_cbf(x) + L_g h(x) u*`. -/
theorem rho₂_eq_of_isQPPrimalOpt_greedyQP {m : ℕ} {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ}
    (hw₃ : 0 < w₃) {f : E → E} {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ}
    {εCbf : ℝ} {x : E} {vStar : Fin m ⊕ Fin 2 → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) vStar) :
    vStar (Sum.inr 1) = bCbf f h α x + lieDerivVec g h x ⬝ᵥ (vStar ∘ Sum.inl) := by
  obtain ⟨h1, h2, h3⟩ := (isQPFeasible_greedyQP_iff f g V h γ α εCbf x vStar).mp hopt.feasible
  refine le_antisymm (by linarith) ?_
  by_contra hlt
  push Not at hlt
  let ρ₂' : ℝ := bCbf f h α x + lieDerivVec g h x ⬝ᵥ (vStar ∘ Sum.inl)
  let v' : Fin m ⊕ Fin 2 → ℝ := Sum.elim (vStar ∘ Sum.inl) ![vStar (Sum.inr 0), ρ₂']
  have hv' : Optimization.IsQPFeasible (greedyQPMat g V h x)
      (greedyQPRhs f V h γ α εCbf x) v' := by
    rw [isQPFeasible_greedyQP_iff]
    simp only [v', Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, ρ₂']
    refine ⟨h1, le_of_eq (by ring), by linarith⟩
  have hle := hopt.le_of_feasible hv'
  rw [qpObj_greedyBlock_eq, qpObj_greedyBlock_eq] at hle
  have hcomp : v' ∘ Sum.inl = vStar ∘ Sum.inl := rfl
  have hr₀ : v' (Sum.inr 0) = vStar (Sum.inr 0) := rfl
  have hr₁ : v' (Sum.inr 1) = ρ₂' := rfl
  rw [hcomp, hr₀, hr₁] at hle
  have hmul : w₃ * ρ₂' ≤ w₃ * vStar (Sum.inr 1) := by linarith
  exact not_lt_of_ge (le_of_mul_le_mul_left hmul hw₃) hlt

private lemma mul_rho₁_eq_of_isQPPrimalOpt_greedyQP {m : ℕ}
    {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ} (hw₂ : 0 ≤ w₂)
    {f : E → E} {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ}
    {εCbf : ℝ} {x : E} {vStar : Fin m ⊕ Fin 2 → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) vStar) :
    w₂ * vStar (Sum.inr 0) = w₂ * (bClf f V γ x - lieDerivVec g V x ⬝ᵥ (vStar ∘ Sum.inl)) := by
  rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
  · simp
  · rw [rho₁_eq_of_isQPPrimalOpt_greedyQP hw₂_pos hopt]

private lemma mul_rho₂_eq_of_isQPPrimalOpt_greedyQP {m : ℕ}
    {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ} (hw₃ : 0 ≤ w₃)
    {f : E → E} {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ}
    {εCbf : ℝ} {x : E} {vStar : Fin m ⊕ Fin 2 → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) vStar) :
    w₃ * vStar (Sum.inr 1) = w₃ * (bCbf f h α x + lieDerivVec g h x ⬝ᵥ (vStar ∘ Sum.inl)) := by
  rcases eq_or_lt_of_le hw₃ with rfl | hw₃_pos
  · simp
  · rw [rho₂_eq_of_isQPPrimalOpt_greedyQP hw₃_pos hopt]

/-- Strict uniqueness of the control input component `u* = v* ∘ Sum.inl` across all primal
minimizers `v*` of `CLF-CBF-R-QP` when `w₁.PosDef` and `0 ≤ w₂`, `0 ≤ w₃`. -/
theorem control_eq_of_isQPPrimalOpt_greedyQP {m : ℕ}
    {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ}
    (hw₁ : w₁.PosDef) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    {f : E → E} {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ}
    {εCbf : ℝ} {x : E} {v₁ v₂ : Fin m ⊕ Fin 2 → ℝ}
    (hv₁ : Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) v₁)
    (hv₂ : Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) v₂) :
    v₁ ∘ Sum.inl = v₂ ∘ Sum.inl := by
  let gEff : Fin m → ℝ := w₂ • lieDerivVec g V x - w₃ • lieDerivVec g h x
  let Au : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ -lieDerivVec g h x j
  let bu : Fin 1 → ℝ := fun _ ↦ bCbf f h α x - εCbf
  have hproj : ∀ v : Fin m ⊕ Fin 2 → ℝ,
      Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
        (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) v →
      Optimization.IsQPPrimalOpt w₁ gEff Au bu (v ∘ Sum.inl) := by
    intro v hv
    have hAu : ∀ (i : Fin 1) (u : Fin m → ℝ), (Au *ᵥ u) i = -(lieDerivVec g h x ⬝ᵥ u) :=
      fun i u ↦ by simp [Au, Matrix.mulVec, dotProduct]
    refine ⟨fun i ↦ ?_, fun u hu ↦ ?_⟩
    · rw [hAu i]
      linarith [εCbf_le_cbfMargin_of_isQPFeasible_greedyQP hv.feasible]
    · have hu' : εCbf ≤ lieDerivVec g h x ⬝ᵥ u + bCbf f h α x := by
        have h0 := hu 0
        rw [hAu 0] at h0
        linarith
      let vCand : Fin m ⊕ Fin 2 → ℝ :=
        Sum.elim u ![bClf f V γ x - lieDerivVec g V x ⬝ᵥ u,
          bCbf f h α x + lieDerivVec g h x ⬝ᵥ u]
      have hvCand : Optimization.IsQPFeasible (greedyQPMat g V h x)
          (greedyQPRhs f V h γ α εCbf x) vCand := by
        rw [isQPFeasible_greedyQP_iff]
        simp only [vCand, Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact ⟨le_of_eq (add_sub_cancel _ _), le_of_eq (by ring), by linarith⟩
      have hle := hv.le_of_feasible hvCand
      rw [qpObj_greedyBlock_eq, qpObj_greedyBlock_eq] at hle
      have hcomp : vCand ∘ Sum.inl = u := rfl
      have hr₀ : vCand (Sum.inr 0) = bClf f V γ x - lieDerivVec g V x ⬝ᵥ u := rfl
      have hr₁ : vCand (Sum.inr 1) = bCbf f h α x + lieDerivVec g h x ⬝ᵥ u := rfl
      rw [hcomp, hr₀, hr₁, mul_rho₁_eq_of_isQPPrimalOpt_greedyQP hw₂ hv,
        mul_rho₂_eq_of_isQPPrimalOpt_greedyQP hw₃ hv] at hle
      rw [Optimization.qpObj_def, Optimization.qpObj_def]
      have hgEff : ∀ z : Fin m → ℝ,
          gEff ⬝ᵥ z = w₂ * (lieDerivVec g V x ⬝ᵥ z) - w₃ * (lieDerivVec g h x ⬝ᵥ z) := fun z ↦ by
        simp only [gEff, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [hgEff (v ∘ Sum.inl), hgEff u]
      linarith
  exact Optimization.eq_of_isQPPrimalOpt_of_posDef hw₁ (hproj v₁ hv₁) (hproj v₂ hv₂)

end GreedyQPAttainment

/-! ## 2. Guaranteed-Feasibility QP and Combined Trigger -/

section GuaranteedFeasibilityQP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 4-row inequality constraint matrix for the guaranteed-feasibility `CLF-CBF-R-QP` enforcing
`ρ₁ ≥ ε₁` and `ρ₂ ≥ ε₂`. -/
noncomputable def guaranteedQPMat {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    Matrix (Fin 4) (Fin m ⊕ Fin 2) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | ⟨0, _⟩, .inl j => lieDerivVec g V x j
    | ⟨0, _⟩, .inr ⟨0, _⟩ => 1
    | ⟨0, _⟩, .inr ⟨1, _⟩ => 0
    | ⟨1, _⟩, .inl j => -lieDerivVec g h x j
    | ⟨1, _⟩, .inr ⟨0, _⟩ => 0
    | ⟨1, _⟩, .inr ⟨1, _⟩ => 1
    | ⟨2, _⟩, .inl _ => 0
    | ⟨2, _⟩, .inr ⟨0, _⟩ => -1
    | ⟨2, _⟩, .inr ⟨1, _⟩ => 0
    | ⟨3, _⟩, .inl _ => 0
    | ⟨3, _⟩, .inr ⟨0, _⟩ => 0
    | ⟨3, _⟩, .inr ⟨1, _⟩ => -1

theorem guaranteedQPMat_def {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    guaranteedQPMat g V h x = Matrix.of fun row col ↦
      match row, col with
      | ⟨0, _⟩, .inl j => lieDerivVec g V x j
      | ⟨0, _⟩, .inr ⟨0, _⟩ => 1
      | ⟨0, _⟩, .inr ⟨1, _⟩ => 0
      | ⟨1, _⟩, .inl j => -lieDerivVec g h x j
      | ⟨1, _⟩, .inr ⟨0, _⟩ => 0
      | ⟨1, _⟩, .inr ⟨1, _⟩ => 1
      | ⟨2, _⟩, .inl _ => 0
      | ⟨2, _⟩, .inr ⟨0, _⟩ => -1
      | ⟨2, _⟩, .inr ⟨1, _⟩ => 0
      | ⟨3, _⟩, .inl _ => 0
      | ⟨3, _⟩, .inr ⟨0, _⟩ => 0
      | ⟨3, _⟩, .inr ⟨1, _⟩ => -1 := rfl

/-- Right-hand side $[b_{\mathrm{clf}}(x),\, b_{\mathrm{cbf}}(x),\, -\varepsilon_1,\,
-\varepsilon_2]^\top$ for the guaranteed-feasibility QP. -/
noncomputable def guaranteedQPRhs (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ)
    (x : E) : Fin 4 → ℝ :=
  ![bClf f V γ x, bCbf f h α x, -ε₁, -ε₂]

theorem guaranteedQPRhs_def (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ) (x : E) :
    guaranteedQPRhs f V h γ α ε₁ ε₂ x = ![bClf f V γ x, bCbf f h α x, -ε₁, -ε₂] := rfl

@[grind =]
theorem isQPFeasible_guaranteedQP_iff {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ) (x : E) (v : Fin m ⊕ Fin 2 → ℝ) :
    Optimization.IsQPFeasible (guaranteedQPMat g V h x)
        (guaranteedQPRhs f V h γ α ε₁ ε₂ x) v ↔
      lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl) + v (Sum.inr 0) ≤ bClf f V γ x ∧
        -(lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl)) + v (Sum.inr 1) ≤ bCbf f h α x ∧
        ε₁ ≤ v (Sum.inr 0) ∧ ε₂ ≤ v (Sum.inr 1) := by
  rw [Optimization.isQPFeasible_iff]
  have hrow : ∀ (i : Fin 4),
      (guaranteedQPMat g V h x *ᵥ v) i ≤ guaranteedQPRhs f V h γ α ε₁ ε₂ x i ↔
        match i with
        | ⟨0, _⟩ => lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl) + v (Sum.inr 0) ≤ bClf f V γ x
        | ⟨1, _⟩ => -(lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl)) + v (Sum.inr 1) ≤ bCbf f h α x
        | ⟨2, _⟩ => ε₁ ≤ v (Sum.inr 0)
        | ⟨3, _⟩ => ε₂ ≤ v (Sum.inr 1) := by
    intro i
    fin_cases i <;>
      simp [guaranteedQPMat, guaranteedQPRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  constructor
  · intro h
    exact ⟨(hrow 0).mp (h 0), (hrow 1).mp (h 1), (hrow 2).mp (h 2), (hrow 3).mp (h 3)⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    rw [hrow i]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- Feasibility of the 4-row guaranteed-feasibility QP whenever `L_g V(x) u + s₁ ≤ b_clf(x)` and
`-L_g h(x) u + s₂ ≤ b_cbf(x)` admit a witness `u` with `ε₁ ≤ s₁` and `ε₂ ≤ s₂`. -/
theorem exists_isQPFeasible_guaranteedQP_of_margin {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) {s₁ s₂ ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≤ s₁) (hε₂ : ε₂ ≤ s₂)
    (x : E)
    (hmargin : ∃ u : Fin m → ℝ,
      lieDerivVec g V x ⬝ᵥ u + s₁ ≤ bClf f V γ x ∧
        -(lieDerivVec g h x ⬝ᵥ u) + s₂ ≤ bCbf f h α x) :
    ∃ v, Optimization.IsQPFeasible (guaranteedQPMat g V h x)
      (guaranteedQPRhs f V h γ α ε₁ ε₂ x) v := by
  obtain ⟨u, hu₁, hu₂⟩ := hmargin
  refine ⟨Sum.elim u ![s₁, s₂], ?_⟩
  rw [isQPFeasible_guaranteedQP_iff]
  simp only [Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨hu₁, hu₂, hε₁, hε₂⟩

/-- Global primal attainment (via Frank–Wolfe attainment) for the 4-row guaranteed-feasibility QP
under positive `(s₁, s₂)` margins and `w₁.PosDef`, `0 ≤ w₂`, `0 ≤ w₃`. -/
theorem exists_isQPPrimalOpt_guaranteedQP {m : ℕ} {w₁ : Matrix (Fin m) (Fin m) ℝ} {w₂ w₃ : ℝ}
    (hw₁ : w₁.PosDef) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (f : E → E) (g : Fin m → E → E) (V h : E → ℝ) (γ α : ℝ → ℝ)
    {s₁ s₂ ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≤ s₁) (hε₂ : ε₂ ≤ s₂) (x : E)
    (hmargin : ∃ u : Fin m → ℝ,
      lieDerivVec g V x ⬝ᵥ u + s₁ ≤ bClf f V γ x ∧
        -(lieDerivVec g h x ⬝ᵥ u) + s₂ ≤ bCbf f h α x) :
    ∃ vStar, Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
      (guaranteedQPMat g V h x) (guaranteedQPRhs f V h γ α ε₁ ε₂ x) vStar := by
  obtain ⟨v₀, hv₀⟩ := exists_isQPFeasible_guaranteedQP_of_margin f g V h γ α hε₁ hε₂ x hmargin
  have hsub :
      Optimization.qpFeasibleSet (guaranteedQPMat g V h x)
          (guaranteedQPRhs f V h γ α ε₁ ε₂ x) ⊆
        Optimization.qpFeasibleSet (greedyQPMat g V h x)
          (greedyQPRhs f V h γ α ε₂ x) := by
    intro v hv
    rw [Optimization.mem_qpFeasibleSet_iff, isQPFeasible_guaranteedQP_iff] at hv
    rw [Optimization.mem_qpFeasibleSet_iff, isQPFeasible_greedyQP_iff]
    exact ⟨hv.1, hv.2.1, hv.2.2.2⟩
  exact Optimization.exists_isQPPrimalOpt_of_bddBelow (greedyBlockQ w₁) (greedyBlockC w₂ w₃)
    (guaranteedQPMat g V h x) (guaranteedQPRhs f V h γ α ε₁ ε₂ x) ⟨v₀, hv₀⟩
    ((bddBelow_qpObj_greedyQP hw₁ hw₂ hw₃ f g V h γ α ε₂ x).mono (Set.image_mono hsub))

/-- Any feasible vector `[u, ρ₁, ρ₂]` for the guaranteed-feasibility QP secures margins
`ε₁ ≤ -L_f V(x) - L_g V(x) u - γ(V(x))` and `ε₂ ≤ L_g h(x) u + b_cbf(x)`. -/
theorem margins_of_isQPFeasible_guaranteedQP {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {ε₁ ε₂ : ℝ} {x : E} {v : Fin m ⊕ Fin 2 → ℝ}
    (hv : Optimization.IsQPFeasible (guaranteedQPMat g V h x)
      (guaranteedQPRhs f V h γ α ε₁ ε₂ x) v) :
    ε₁ ≤ -lieDeriv f V x - lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl) - γ (V x) ∧
      ε₂ ≤ lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl) + bCbf f h α x := by
  obtain ⟨h1, h2, h3, h4⟩ := (isQPFeasible_guaranteedQP_iff f g V h γ α ε₁ ε₂ x v).mp hv
  rw [bClf_apply] at h1
  exact ⟨by linarith, by linarith⟩

/-- Equivalence for the combined multiplicative trigger condition
`(L_g V(x) u - b_clf(x)) * (L_g h(x) u + b_cbf(x)) = 0`. -/
theorem combinedTrigger_eq_zero_iff {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (u : Fin m → ℝ) (x : E) :
    (lieDerivVec g V x ⬝ᵥ u - bClf f V γ x) * (lieDerivVec g h x ⬝ᵥ u + bCbf f h α x) = 0 ↔
      (-lieDeriv f V x - lieDerivVec g V x ⬝ᵥ u - γ (V x) = 0) ∨
        (lieDerivVec g h x ⬝ᵥ u + bCbf f h α x = 0) := by
  rw [mul_eq_zero, bClf_apply]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr h2

end GuaranteedFeasibilityQP

/-! ## 3. Unpenalized-Control LP Reduction and Sign Discrepancy -/

section LinearProgramReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 2-row constraint matrix `[L_g V(x); -L_g h(x)]` for the reduced LP over `u : Fin m → ℝ`. -/
noncomputable def reducedLPMat {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of fun row j ↦
    match row with
    | ⟨0, _⟩ => lieDerivVec g V x j
    | ⟨1, _⟩ => -lieDerivVec g h x j

theorem reducedLPMat_def {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ) (x : E) :
    reducedLPMat g V h x = Matrix.of fun row j ↦
      match row with
      | ⟨0, _⟩ => lieDerivVec g V x j
      | ⟨1, _⟩ => -lieDerivVec g h x j := rfl

/-- Right-hand side `[b_clf(x) - ε₁, b_cbf(x) - ε₂]ᵀ` for the reduced LP over `u : Fin m → ℝ`. -/
noncomputable def reducedLPRhs (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ)
    (x : E) : Fin 2 → ℝ :=
  ![bClf f V γ x - ε₁, bCbf f h α x - ε₂]

theorem reducedLPRhs_def (f : E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ) (x : E) :
    reducedLPRhs f V h γ α ε₁ ε₂ x = ![bClf f V γ x - ε₁, bCbf f h α x - ε₂] := rfl

/-- Repaired linear objective vector `w₂ • L_g V(x) - w₃ • L_g h(x)` obtained by eliminating
`ρ₁ ≤ b_clf(x) - L_g V(x) u` and `ρ₂ ≤ b_cbf(x) + L_g h(x) u` from `-w₂ ρ₁ - w₃ ρ₂`. -/
noncomputable def repairedLPCost {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ)
    (w₂ w₃ : ℝ) (x : E) : Fin m → ℝ :=
  w₂ • lieDerivVec g V x - w₃ • lieDerivVec g h x

theorem repairedLPCost_def {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ)
    (w₂ w₃ : ℝ) (x : E) :
    repairedLPCost g V h w₂ w₃ x = w₂ • lieDerivVec g V x - w₃ • lieDerivVec g h x := rfl

/-- Printed linear objective vector `-w₂ • L_g V(x) - w₃ • L_g h(x)` appearing in the preprint's
unpenalized-control LP reduction. -/
noncomputable def printedLPCost {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ)
    (w₂ w₃ : ℝ) (x : E) : Fin m → ℝ :=
  -w₂ • lieDerivVec g V x - w₃ • lieDerivVec g h x

theorem printedLPCost_def {m : ℕ} (g : Fin m → E → E) (V h : E → ℝ)
    (w₂ w₃ : ℝ) (x : E) :
    printedLPCost g V h w₂ w₃ x = -w₂ • lieDerivVec g V x - w₃ • lieDerivVec g h x := rfl

@[grind =]
theorem isQPFeasible_reducedLP_iff {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ) (x : E) (u : Fin m → ℝ) :
    Optimization.IsQPFeasible (reducedLPMat g V h x)
        (reducedLPRhs f V h γ α ε₁ ε₂ x) u ↔
      lieDerivVec g V x ⬝ᵥ u ≤ bClf f V γ x - ε₁ ∧
        -(lieDerivVec g h x ⬝ᵥ u) ≤ bCbf f h α x - ε₂ := by
  rw [Optimization.isQPFeasible_iff, Fin.forall_fin_two]
  simp only [reducedLPMat, reducedLPRhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib]

/-- Exact equivalence between primal optimality of the 4-row QP with unpenalized control (`Q = 0`)
and primal optimality of the reduced 2-row LP with repaired cost `w₂ • L_g V(x) - w₃ • L_g h(x)`
when `0 ≤ w₂` and `0 ≤ w₃`. -/
theorem isQPPrimalOpt_guaranteedQP_zero_iff_reducedLP {m : ℕ} {w₂ w₃ : ℝ}
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (f : E → E) (g : Fin m → E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ) (x : E) :
    (∀ uStar : Fin m → ℝ,
      Optimization.IsQPPrimalOpt 0 (repairedLPCost g V h w₂ w₃ x)
        (reducedLPMat g V h x) (reducedLPRhs f V h γ α ε₁ ε₂ x) uStar →
      Optimization.IsQPPrimalOpt 0 (greedyBlockC w₂ w₃)
        (guaranteedQPMat g V h x) (guaranteedQPRhs f V h γ α ε₁ ε₂ x)
        (Sum.elim uStar ![bClf f V γ x - lieDerivVec g V x ⬝ᵥ uStar,
          bCbf f h α x + lieDerivVec g h x ⬝ᵥ uStar])) ∧
    (∀ vStar : Fin m ⊕ Fin 2 → ℝ,
      Optimization.IsQPPrimalOpt 0 (greedyBlockC w₂ w₃)
        (guaranteedQPMat g V h x) (guaranteedQPRhs f V h γ α ε₁ ε₂ x) vStar →
      Optimization.IsQPPrimalOpt 0 (repairedLPCost g V h w₂ w₃ x)
        (reducedLPMat g V h x) (reducedLPRhs f V h γ α ε₁ ε₂ x) (vStar ∘ Sum.inl)) := by
  have hQ0 : greedyBlockQ (0 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
    rw [greedyBlockQ_def, Matrix.fromBlocks_zero]
  have hobj_v : ∀ v : Fin m ⊕ Fin 2 → ℝ,
      Optimization.qpObj (0 : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) ℝ)
        (greedyBlockC w₂ w₃) v = -w₂ * v (Sum.inr 0) - w₃ * v (Sum.inr 1) := fun v ↦ by
    rw [← hQ0, qpObj_greedyBlock_eq]
    simp
  have hcost_u : ∀ u : Fin m → ℝ,
      Optimization.qpObj (0 : Matrix (Fin m) (Fin m) ℝ) (repairedLPCost g V h w₂ w₃ x) u =
        w₂ * (lieDerivVec g V x ⬝ᵥ u) - w₃ * (lieDerivVec g h x ⬝ᵥ u) := fun u ↦ by
    rw [Optimization.qpObj_zero_hessian, repairedLPCost_def, sub_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]
  refine ⟨fun uStar huStar ↦ ?_, fun vStar hvStar ↦ ?_⟩
  · have huFeas := (isQPFeasible_reducedLP_iff f g V h γ α ε₁ ε₂ x uStar).mp huStar.feasible
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [isQPFeasible_guaranteedQP_iff]
      simp only [Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨le_of_eq (add_sub_cancel _ _), le_of_eq (by ring), by linarith, by linarith⟩
    · obtain ⟨hv1, hv2, hv3, hv4⟩ :=
        (isQPFeasible_guaranteedQP_iff f g V h γ α ε₁ ε₂ x v).mp hv
      have huv : Optimization.IsQPFeasible (reducedLPMat g V h x)
          (reducedLPRhs f V h γ α ε₁ ε₂ x) (v ∘ Sum.inl) := by
        rw [isQPFeasible_reducedLP_iff]
        exact ⟨by linarith, by linarith⟩
      have hle_u := huStar.le_of_feasible huv
      rw [hcost_u, hcost_u] at hle_u
      have hρ₁ : w₂ * v (Sum.inr 0) ≤ w₂ * (bClf f V γ x - lieDerivVec g V x ⬝ᵥ (v ∘ Sum.inl)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw₂
      have hρ₂ : w₃ * v (Sum.inr 1) ≤ w₃ * (bCbf f h α x + lieDerivVec g h x ⬝ᵥ (v ∘ Sum.inl)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw₃
      rw [hobj_v, hobj_v]
      simp only [Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  · obtain ⟨hv1, hv2, hv3, hv4⟩ :=
      (isQPFeasible_guaranteedQP_iff f g V h γ α ε₁ ε₂ x vStar).mp hvStar.feasible
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [isQPFeasible_reducedLP_iff]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hu1, hu2⟩ := (isQPFeasible_reducedLP_iff f g V h γ α ε₁ ε₂ x u).mp hu
      let vCand : Fin m ⊕ Fin 2 → ℝ :=
        Sum.elim u ![bClf f V γ x - lieDerivVec g V x ⬝ᵥ u,
          bCbf f h α x + lieDerivVec g h x ⬝ᵥ u]
      have hvCand : Optimization.IsQPFeasible (guaranteedQPMat g V h x)
          (guaranteedQPRhs f V h γ α ε₁ ε₂ x) vCand := by
        rw [isQPFeasible_guaranteedQP_iff]
        simp only [vCand, Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact ⟨le_of_eq (add_sub_cancel _ _), le_of_eq (by ring), by linarith, by linarith⟩
      have hle_v := hvStar.le_of_feasible hvCand
      rw [hobj_v, hobj_v] at hle_v
      simp only [vCand, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hle_v
      have hρ₁ : w₂ * vStar (Sum.inr 0) ≤
          w₂ * (bClf f V γ x - lieDerivVec g V x ⬝ᵥ (vStar ∘ Sum.inl)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw₂
      have hρ₂ : w₃ * vStar (Sum.inr 1) ≤
          w₃ * (bCbf f h α x + lieDerivVec g h x ⬝ᵥ (vStar ∘ Sum.inl)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw₃
      rw [hcost_u, hcost_u]
      linarith

/-- Strong duality attainment for the reduced 2-row LP whenever it is feasible and its objective is
bounded below on the feasible set. -/
theorem exists_isQPPrimalOpt_and_dual_reducedLP {m : ℕ} (w₂ w₃ : ℝ)
    (f : E → E) (g : Fin m → E → E) (V h : E → ℝ) (γ α : ℝ → ℝ) (ε₁ ε₂ : ℝ) (x : E)
    (hfeas : ∃ u : Fin m → ℝ,
      Optimization.IsQPFeasible (reducedLPMat g V h x) (reducedLPRhs f V h γ α ε₁ ε₂ x) u)
    (hbdd : BddBelow (Optimization.qpObj 0 (repairedLPCost g V h w₂ w₃ x) ''
      Optimization.qpFeasibleSet (reducedLPMat g V h x) (reducedLPRhs f V h γ α ε₁ ε₂ x))) :
    ∃ uStar : Fin m → ℝ, ∃ yStar : Fin 2 → ℝ,
      Optimization.IsQPPrimalOpt 0 (repairedLPCost g V h w₂ w₃ x)
        (reducedLPMat g V h x) (reducedLPRhs f V h γ α ε₁ ε₂ x) uStar ∧
      LinearProgramming.IsUnrestrictedIneqDualOptimal
        (-reducedLPMat g V h x) (-reducedLPRhs f V h γ α ε₁ ε₂ x)
        (repairedLPCost g V h w₂ w₃ x) yStar ∧
      repairedLPCost g V h w₂ w₃ x ⬝ᵥ uStar = (-reducedLPRhs f V h γ α ε₁ ε₂ x) ⬝ᵥ yStar := by
  have hfeas' : ∃ u : Fin m → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (-reducedLPMat g V h x) (-reducedLPRhs f V h γ α ε₁ ε₂ x) u := by
    obtain ⟨u, hu⟩ := hfeas
    refine ⟨u, ?_⟩
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    intro i
    simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
    exact hu i
  obtain ⟨lb, hlb⟩ := hbdd
  have hbdd' : BddBelow ((repairedLPCost g V h w₂ w₃ x ⬝ᵥ ·) ''
      {u : Fin m → ℝ | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (-reducedLPMat g V h x) (-reducedLPRhs f V h γ α ε₁ ε₂ x) u}) := by
    refine ⟨lb, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine hlb ⟨u, fun i ↦ ?_, Optimization.qpObj_zero_hessian _ _⟩
    have hi := hu i
    simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] at hi
    exact hi
  obtain ⟨uStar, yStar, huOpt, hyOpt, heq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      (A := -reducedLPMat g V h x) (b := -reducedLPRhs f V h γ α ε₁ ε₂ x)
      (c := repairedLPCost g V h w₂ w₃ x) hfeas' hbdd'
  refine ⟨uStar, yStar, ⟨fun i ↦ ?_, fun u hu ↦ ?_⟩, hyOpt, heq⟩
  · have hi := huOpt.1 i
    simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] at hi
    exact hi
  · rw [Optimization.qpObj_zero_hessian, Optimization.qpObj_zero_hessian]
    refine huOpt.2 u fun i ↦ ?_
    simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
    exact hu i

/-- Concrete 1D CLF-CBF counterexample demonstrating that the preprint's printed LP objective
`(-w₂ L_g V(x) - w₃ L_g h(x)) u` produces a non-optimal control input `u = -3/4` for the
4-row QP with `Q = 0, c = [0, -w₂, -w₃]`, whereas the repaired objective
`(+w₂ L_g V(x) - w₃ L_g h(x)) u` selects the true primal minimizer `u* = -5/2`. -/
theorem erratum_lp_objective_sign_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (V h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (γ α : ℝ → ℝ) (w₂ w₃ ε₁ ε₂ : ℝ)
      (x : EuclideanSpace ℝ (Fin 1))
      (uPrinted uRepaired : Fin 1 → ℝ),
      0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
      (∃ Lf : ℝ≥0, LipschitzOnWith Lf f (Metric.closedBall 0 2)) ∧
      (∀ j : Fin 1, ∃ Lg : ℝ≥0, LipschitzOnWith Lg (g j) (Metric.closedBall 0 2)) ∧
      IsCLFOn f g (Metric.closedBall 0 2) Set.univ V γ ∧
      IsCBFOn f g (Metric.closedBall 0 2) Set.univ h α ∧
      x ∈ safeSet h (Metric.closedBall 0 2) ∧
      (∃ u : Fin 1 → ℝ,
        lieDerivVec g V x ⬝ᵥ u + 1 ≤ bClf f V γ x ∧
          -(lieDerivVec g h x ⬝ᵥ u) + 1 ≤ bCbf f h α x) ∧
      ε₁ < 1 ∧ ε₂ < 1 ∧
      Optimization.IsQPPrimalOpt 0 (printedLPCost g V h w₂ w₃ x)
        (reducedLPMat g V h x) (reducedLPRhs f V h γ α ε₁ ε₂ x) uPrinted ∧
      Optimization.IsQPPrimalOpt 0 (repairedLPCost g V h w₂ w₃ x)
        (reducedLPMat g V h x) (reducedLPRhs f V h γ α ε₁ ε₂ x) uRepaired ∧
      (∀ ρ₁ ρ₂ : ℝ, ¬ Optimization.IsQPPrimalOpt 0 (greedyBlockC w₂ w₃)
        (guaranteedQPMat g V h x) (guaranteedQPRhs f V h γ α ε₁ ε₂ x)
        (Sum.elim uPrinted ![ρ₁, ρ₂])) ∧
      Optimization.IsQPPrimalOpt 0 (greedyBlockC w₂ w₃)
        (guaranteedQPMat g V h x) (guaranteedQPRhs f V h γ α ε₁ ε₂ x)
        (Sum.elim uRepaired ![4, 1 / 2]) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 2
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z 0 + 2
  let x : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
  let uPrinted : Fin 1 → ℝ := fun _ ↦ -(3 / 4 : ℝ)
  let uRepaired : Fin 1 → ℝ := fun _ ↦ -(5 / 2 : ℝ)
  have hf_lip : ∃ Lf : ℝ≥0, LipschitzOnWith Lf f (Metric.closedBall 0 2) :=
    ⟨0, (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 1))).lipschitzOnWith⟩
  have hg_lip : ∀ j : Fin 1, ∃ Lg : ℝ≥0, LipschitzOnWith Lg (g j) (Metric.closedBall 0 2) :=
    fun _ ↦ ⟨0, (LipschitzWith.const ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1)).lipschitzOnWith⟩
  have hV_fderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt V ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z := by
    intro z
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * y 0)
        (z 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) +
          z 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z := hproj.mul hproj
    convert hmul using 1
    · ext y
      simp [V, sq]
    · rw [two_mul, add_smul]
  have hh_fderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt h (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z := by
    intro z
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    simpa only [h] using hproj.add_const (2 : ℝ)
  have hLfV : ∀ z, lieDeriv f V z = 0 := fun z ↦ by
    rw [lieDeriv_apply, (hV_fderiv z).fderiv]
    simp [f]
  have hLgV : ∀ z, lieDerivVec g V z = fun _ ↦ 2 * z 0 := fun z ↦ by
    ext j
    rw [lieDerivVec_apply, (hV_fderiv z).fderiv]
    simp [g]
  have hLfh : ∀ z, lieDeriv f h z = 0 := fun z ↦ by
    rw [lieDeriv_apply, (hh_fderiv z).fderiv]
    simp [f]
  have hLgh : ∀ z, lieDerivVec g h z = fun _ ↦ 1 := fun z ↦ by
    ext j
    rw [lieDerivVec_apply, (hh_fderiv z).fderiv]
    simp [g]
  have hx_val : x 0 = 1 := rfl
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [hx_val]
  have hx_mem_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx_norm]
    norm_num
  have hV_clf : IsCLFOn f g (Metric.closedBall 0 2) Set.univ V id := by
    rw [isCLFOn_univ_iff]
    refine ⟨⟨Metric.mem_closedBall_self (by norm_num), by simp [V], fun z _ ↦
      ⟨sq_nonneg _, fun hz ↦ ?_⟩⟩, fun z _ ↦ (hV_fderiv z).differentiableAt, ODE.isClassK_id,
      fun z _ hg0 ↦ ?_⟩
    · ext i
      fin_cases i
      exact sq_eq_zero_iff.mp hz
    · rw [hLgV z] at hg0
      have h2z : 2 * z 0 = 0 := congr_fun hg0 0
      have hz0 : z 0 = 0 := by linarith
      rw [hLfV z]
      simp [V, hz0]
  have hh_cbf : IsCBFOn f g (Metric.closedBall 0 2) Set.univ h id := by
    rw [isCBFOn_univ_iff]
    refine ⟨fun z _ ↦ (hh_fderiv z).differentiableAt, ODE.isClassKInf_id, fun z _ hg0 ↦ ?_⟩
    rw [hLgh z] at hg0
    have h10 : (1 : ℝ) = 0 := congr_fun hg0 0
    exact absurd h10 one_ne_zero
  have hx_safe : x ∈ safeSet h (Metric.closedBall 0 2) := by
    refine ⟨hx_mem_ball, ?_⟩
    simp [h, hx_val]
    norm_num
  have hbClf : bClf f V id x = -1 := by
    rw [bClf_apply, hLfV x]
    simp [V, hx_val]
  have hbCbf : bCbf f h id x = 3 := by
    rw [bCbf_apply, hLfh x]
    simp [h, hx_val]
    norm_num
  have hmargin : ∃ u : Fin 1 → ℝ,
      lieDerivVec g V x ⬝ᵥ u + 1 ≤ bClf f V id x ∧
        -(lieDerivVec g h x ⬝ᵥ u) + 1 ≤ bCbf f h id x := by
    refine ⟨fun _ ↦ -1, ?_, ?_⟩
    · rw [hLgV x, hbClf]
      simp [dotProduct, hx_val]
      norm_num
    · rw [hLgh x, hbCbf]
      simp [dotProduct]
      norm_num
  have hfeas_iff : ∀ u : Fin 1 → ℝ,
      Optimization.IsQPFeasible (reducedLPMat g V h x)
          (reducedLPRhs f V h id id (1 / 2) (1 / 2) x) u ↔
        -(5 / 2 : ℝ) ≤ u 0 ∧ u 0 ≤ -(3 / 4 : ℝ) := fun u ↦ by
    rw [isQPFeasible_reducedLP_iff, hLgV x, hLgh x, hbClf, hbCbf]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, hx_val, mul_one]
    constructor <;> intro hu <;> constructor <;> linarith [hu.1, hu.2]
  have huPrinted_opt : Optimization.IsQPPrimalOpt 0 (printedLPCost g V h 1 0 x)
      (reducedLPMat g V h x) (reducedLPRhs f V h id id (1 / 2) (1 / 2) x) uPrinted := by
    refine ⟨(hfeas_iff uPrinted).mpr (by norm_num [uPrinted]), fun u hu ↦ ?_⟩
    obtain ⟨_, hu_le⟩ := (hfeas_iff u).mp hu
    rw [Optimization.qpObj_zero_hessian, Optimization.qpObj_zero_hessian, printedLPCost_def,
      hLgV x, hLgh x]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx_val,
      mul_one, sub_zero, uPrinted]
    linarith
  have huRepaired_opt : Optimization.IsQPPrimalOpt 0 (repairedLPCost g V h 1 0 x)
      (reducedLPMat g V h x) (reducedLPRhs f V h id id (1 / 2) (1 / 2) x) uRepaired := by
    refine ⟨(hfeas_iff uRepaired).mpr (by norm_num [uRepaired]), fun u hu ↦ ?_⟩
    obtain ⟨hu_ge, _⟩ := (hfeas_iff u).mp hu
    rw [Optimization.qpObj_zero_hessian, Optimization.qpObj_zero_hessian, repairedLPCost_def,
      hLgV x, hLgh x]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx_val,
      mul_one, sub_zero, uRepaired]
    linarith
  have hbridge := (isQPPrimalOpt_guaranteedQP_zero_iff_reducedLP (m := 1) (w₂ := 1) (w₃ := 0)
    zero_le_one le_rfl f g V h id id (1 / 2) (1 / 2) x).1 uRepaired huRepaired_opt
  have hval_eq :
      (Sum.elim uRepaired ![bClf f V id x - lieDerivVec g V x ⬝ᵥ uRepaired,
        bCbf f h id x + lieDerivVec g h x ⬝ᵥ uRepaired] : Fin 1 ⊕ Fin 2 → ℝ) =
      Sum.elim uRepaired ![4, 1 / 2] := by
    ext idx
    rcases idx with j | j
    · fin_cases j
      rfl
    · fin_cases j
      · change bClf f V id x - lieDerivVec g V x ⬝ᵥ uRepaired = 4
        rw [hbClf, hLgV x]
        simp [dotProduct, hx_val, uRepaired]
        norm_num
      · change bCbf f h id x + lieDerivVec g h x ⬝ᵥ uRepaired = 1 / 2
        rw [hbCbf, hLgh x]
        simp [dotProduct, uRepaired]
        norm_num
  rw [hval_eq] at hbridge
  have hnot_opt : ∀ ρ₁ ρ₂ : ℝ, ¬ Optimization.IsQPPrimalOpt 0 (greedyBlockC (m := 1) 1 0)
      (guaranteedQPMat g V h x) (guaranteedQPRhs f V h id id (1 / 2) (1 / 2) x)
      (Sum.elim uPrinted ![ρ₁, ρ₂]) := by
    intro ρ₁ ρ₂ hopt
    obtain ⟨h1, _, _, _⟩ :=
      (isQPFeasible_guaranteedQP_iff f g V h id id (1 / 2) (1 / 2) x
        (Sum.elim uPrinted ![ρ₁, ρ₂])).mp hopt.feasible
    have hρ₁_le : ρ₁ ≤ 1 / 2 := by
      rw [hLgV x, hbClf] at h1
      simp only [Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hx_val, mul_one, uPrinted] at h1
      linarith
    have hle := hopt.le_of_feasible hbridge.feasible
    rw [Optimization.qpObj_zero_hessian, Optimization.qpObj_zero_hessian, greedyBlockC_def] at hle
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add] at hle
    linarith
  exact ⟨f, g, V, h, id, id, 1, 0, 1 / 2, 1 / 2, x, uPrinted, uRepaired,
    zero_le_one, le_rfl, by norm_num, by norm_num, hf_lip, hg_lip, hV_clf, hh_cbf, hx_safe,
    hmargin, by norm_num, by norm_num, huPrinted_opt, huRepaired_opt, hnot_opt, hbridge⟩

end LinearProgramReduction

end Papers.arxiv_2302_12435
