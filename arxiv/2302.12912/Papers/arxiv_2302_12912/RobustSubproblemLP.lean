module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12912.AdaptiveConvergence
public import Papers.arxiv_2302_12912.ArmijoComplexity
public import Papers.arxiv_2302_12912.ConvexRates
public import Papers.arxiv_2302_12912.RobustRegularizer

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LP Reformulation of the Robust Subproblem and Concrete Joint Instantiation (`Section 5`)

This module formalizes the linear-programming subproblem reformulation from Section 5 of P. B.
Assunção, O. P. Ferreira, and L. F. Prudente, *A generalized conditional gradient method for
multiobjective composite optimization problems* (`arXiv:2302.12912v1`), together with a
non-degenerate 2D multiobjective instantiation jointly verifying `(A1)`–`(A6)` and the algorithmic
convergence and complexity theorems of Sections 3–4:

- Linear-programming dual of `\label{evalg}` (`evalgMatrix`, `evalgRHS`), weak and strong LP
  duality (`evalg_weak_duality`, `evalg_strong_duality` on `Convex.supportFun`), and exact
  equivalence of the subproblem `\label{eq:opt de p}`, and the linear program
  `\label{vproblem2}` (`exists_isVProblem2Feasible_iff`, `gapFun_eq_sInf_vproblem2`).
- Concrete 2D robust composite problem `robustExample_joint_instantiation` with non-diagonal
  uncertainty matrices, jointly satisfying `(A1)`–`(A6)`, `DiamBound`, `gapFun < 0` at a
  non-stationary initial point, and non-vacuous Armijo, adaptive, and diminishing trajectories.

## Main declarations

- `Papers.arxiv_2302_12912.evalgMatrix`, `Papers.arxiv_2302_12912.evalgRHS`,
  `Papers.arxiv_2302_12912.mem_uncertaintySet_iff_evalgMatrix_mulVec_le`.
- `Papers.arxiv_2302_12912.evalg_weak_duality`,
  `Papers.arxiv_2302_12912.evalg_strong_duality`,
  `Papers.arxiv_2302_12912.supportFun_le_iff_exists_dual`.
- `Papers.arxiv_2302_12912.IsVProblemFeasible`,
  `Papers.arxiv_2302_12912.IsVProblem2Feasible`,
  `Papers.arxiv_2302_12912.exists_isVProblem2Feasible_iff`,
  `Papers.arxiv_2302_12912.gapFun_eq_sInf_vproblem2`.
- `Papers.arxiv_2302_12912.robustExample_joint_instantiation`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`arXiv:2302.12912v1`, `Section 5`, lines 949–980):

- `\label{vproblem}`, `\label{vproblem2}` (lines 949–980): `evalgMatrix`,
  `evalgRHS`, `evalg_weak_duality`, `evalg_strong_duality`, `IsVProblemFeasible`,
  `IsVProblem2Feasible`, `exists_isVProblem2Feasible_iff`, `gapFun_eq_sInf_vproblem2`.

## Formalization Notes

- On line 975 (`\label{vproblem2}`, `arXiv:2302.12912v1`), `\langle b_j, w \rangle` omits the
  objective index `j` on the dual vector `w_j`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

section DualAndSubproblemLP

variable {n m : ℕ}

private lemma inner_euclid_eq_dot_lp {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) :
    ⟪x, z⟫ = x.ofLp ⬝ᵥ z.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Constraint matrix `A = [B; -B]` of size `(Fin n ⊕ Fin n) × Fin n` from `\label{evalg}`. -/
def evalgMatrix (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun s c ↦ match s with | Sum.inl i => B i c | Sum.inr i => -B i c

/-- Definitional formula for `evalgMatrix`. -/
theorem evalgMatrix_def (B : Matrix (Fin n) (Fin n) ℝ) :
    evalgMatrix B =
      Matrix.of fun s c ↦ match s with | Sum.inl i => B i c | Sum.inr i => -B i c := rfl

/-- Right-hand side vector `b = δ e` in `ℝ^{2n}` from `\label{evalg}`. -/
def evalgRHS (δ : ℝ) : Fin n ⊕ Fin n → ℝ := fun _ ↦ δ

/-- Definitional formula for `evalgRHS`. -/
theorem evalgRHS_def (δ : ℝ) : evalgRHS (n := n) δ = fun _ ↦ δ := rfl

private lemma evalgMatrix_mulVec_inl (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    (evalgMatrix B *ᵥ z) (Sum.inl i) = (B *ᵥ z) i := by
  simp [evalgMatrix_def, Matrix.mulVec, dotProduct]

private lemma evalgMatrix_mulVec_inr (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    (evalgMatrix B *ᵥ z) (Sum.inr i) = -(B *ᵥ z) i := by
  simp [evalgMatrix_def, Matrix.mulVec, dotProduct]

private lemma evalgMatrix_transpose_mulVec (B : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n ⊕ Fin n → ℝ) :
    (evalgMatrix B)ᵀ *ᵥ w =
      Bᵀ *ᵥ (fun i ↦ w (Sum.inl i)) - Bᵀ *ᵥ (fun i ↦ w (Sum.inr i)) := by
  ext j
  simp [Matrix.mulVec, dotProduct, evalgMatrix_def, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Equivalence between membership in `uncertaintySet B δ` and the linear constraints
`A z ⪯ b` in `\label{evalg}`. -/
theorem mem_uncertaintySet_iff_evalgMatrix_mulVec_le (B : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ uncertaintySet B δ ↔ ∀ s : Fin n ⊕ Fin n, (evalgMatrix B *ᵥ z.ofLp) s ≤ evalgRHS δ s := by
  constructor
  · intro hz s
    rcases s with i | i
    · rw [evalgMatrix_mulVec_inl]; exact (hz i).2
    · rw [evalgMatrix_mulVec_inr, evalgRHS_def]; linarith [(hz i).1]
  · intro h i
    have h1 := h (Sum.inl i); have h2 := h (Sum.inr i)
    rw [evalgMatrix_mulVec_inl, evalgRHS_def] at h1
    rw [evalgMatrix_mulVec_inr, evalgRHS_def] at h2
    exact ⟨by linarith, h1⟩

/-- **Weak LP duality** for `\label{evalg}`: for any primal feasible `z ∈ uncertaintySet B δ` and
dual feasible `w ⪰ 0` with `Aᵀ w = x`, `⟪x, z⟫ ≤ ⟨b, w⟩`. -/
theorem evalg_weak_duality (B : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    {x z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ uncertaintySet B δ)
    {w : Fin n ⊕ Fin n → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hw_eq : (evalgMatrix B)ᵀ *ᵥ w = x.ofLp) :
    ⟪x, z⟫ ≤ evalgRHS δ ⬝ᵥ w := by
  have hzA := (mem_uncertaintySet_iff_evalgMatrix_mulVec_le B δ z).1 hz
  rw [inner_euclid_eq_dot_lp, ← hw_eq, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct, dotProduct]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hzA s) (hw0 s)

/-- **Strong LP duality** for `\label{evalg}`: `Convex.supportFun (uncertaintySet B δ) x` equals
the minimum of `⟨b, w⟩` subject to `w ⪰ 0` and `Aᵀ w = x`, attained explicitly at `(y_+, y_-)`
where `y = (Bᵀ)⁻¹ x`. -/
theorem evalg_strong_duality {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ wStar : Fin n ⊕ Fin n → ℝ,
      (∀ s, 0 ≤ wStar s) ∧ (evalgMatrix B)ᵀ *ᵥ wStar = x.ofLp ∧
      evalgRHS δ ⬝ᵥ wStar = Convex.supportFun (uncertaintySet B δ) x ∧
      ∀ w : Fin n ⊕ Fin n → ℝ, (∀ s, 0 ≤ w s) → (evalgMatrix B)ᵀ *ᵥ w = x.ofLp →
        Convex.supportFun (uncertaintySet B δ) x ≤ evalgRHS δ ⬝ᵥ w := by
  let y : Fin n → ℝ := (Bᵀ)⁻¹ *ᵥ x.ofLp
  let wStar : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i ↦ max (y i) 0) (fun i ↦ max (-y i) 0)
  have hw0 : ∀ s, 0 ≤ wStar s := fun s ↦ by
    rcases s with i | i <;> [exact le_max_right _ _; exact le_max_right _ _]
  have hw_eq : (evalgMatrix B)ᵀ *ᵥ wStar = x.ofLp := by
    rw [evalgMatrix_transpose_mulVec]
    have hdiff : (fun i ↦ wStar (Sum.inl i)) - (fun i ↦ wStar (Sum.inr i)) = y := by
      ext i
      simp only [Pi.sub_apply, wStar, Sum.elim_inl, Sum.elim_inr]
      rcases le_total 0 (y i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hi, max_eq_left (by linarith), zero_sub, neg_neg]
    rw [← Matrix.mulVec_sub, hdiff]
    have hBt : IsUnit (Bᵀ).det := by simpa using hB
    rw [show y = (Bᵀ)⁻¹ *ᵥ x.ofLp from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Bᵀ hBt, Matrix.one_mulVec]
  have hobj : evalgRHS δ ⬝ᵥ wStar = Convex.supportFun (uncertaintySet B δ) x := by
    rw [supportFun_uncertaintySet_eq_sum_abs hB hδ x, dotProduct, Fintype.sum_sum_type,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [evalgRHS_def, wStar, Sum.elim_inl, Sum.elim_inr]
    rcases le_total 0 (y i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (by linarith), abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, max_eq_left (by linarith), abs_of_nonpos hi]; ring
  refine ⟨wStar, hw0, hw_eq, hobj, fun w hw_nn hw_eq' ↦ ?_⟩
  refine (Convex.supportFun_le_iff (uncertaintySet_nonempty B hδ)
    (uncertaintySet_compact hB δ).isBounded).2 fun z hz ↦ ?_
  rw [real_inner_comm]
  exact evalg_weak_duality B δ hz hw_nn hw_eq'

/-- Epigraph characterization of `\label{evalg}` dual feasibility:
`Convex.supportFun (uncertaintySet B δ) x ≤ t ↔ ∃ w ≥ 0, Aᵀ w = x ∧ ⟨b, w⟩ ≤ t`. -/
theorem supportFun_le_iff_exists_dual {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Convex.supportFun (uncertaintySet B δ) x ≤ t ↔
      ∃ w : Fin n ⊕ Fin n → ℝ,
        (∀ s, 0 ≤ w s) ∧ (evalgMatrix B)ᵀ *ᵥ w = x.ofLp ∧ evalgRHS δ ⬝ᵥ w ≤ t := by
  obtain ⟨wStar, hw0, hw_eq, hobj, hdual_lb⟩ := evalg_strong_duality hB hδ x
  exact ⟨fun hle ↦ ⟨wStar, hw0, hw_eq, hobj.symm ▸ hle⟩,
    fun ⟨w, hw_nn, hw_e, hw_t⟩ ↦ (hdual_lb w hw_nn hw_e).trans hw_t⟩

/-- Feasibility predicate for `\label{vproblem}` (`lines 950–956`) at iterate `x`. -/
def IsVProblemFeasible (H : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (lb ub : Fin n → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ boxDomain lb ub ∧
    ∀ j : Fin m, (robustRegVec lb ub B δ u j).toReal - (robustRegVec lb ub B δ x j).toReal +
      ⟪gradient (fun y ↦ H y j) x, u - x⟫ ≤ τ

/-- Definitional formula for `IsVProblemFeasible`. -/
theorem isVProblemFeasible_def (H : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (lb ub : Fin n → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    IsVProblemFeasible H lb ub B δ x τ u =
      (u ∈ boxDomain lb ub ∧
        ∀ j : Fin m, (robustRegVec lb ub B δ u j).toReal - (robustRegVec lb ub B δ x j).toReal +
          ⟪gradient (fun y ↦ H y j) x, u - x⟫ ≤ τ) := rfl

/-- Feasibility predicate for the linear program `\label{vproblem2}` (`lines 972–980`) at `x`. -/
def IsVProblem2Feasible (H : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (lb ub : Fin n → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (u : EuclideanSpace ℝ (Fin n)) (w : Fin m → (Fin n ⊕ Fin n → ℝ)) : Prop :=
  u ∈ boxDomain lb ub ∧
    (∀ j s, 0 ≤ w j s) ∧
    (∀ j, (evalgMatrix (B j))ᵀ *ᵥ w j = u.ofLp) ∧
    (∀ j, evalgRHS δ ⬝ᵥ w j - (robustRegVec lb ub B δ x j).toReal +
      ⟪gradient (fun y ↦ H y j) x, u - x⟫ ≤ τ)

/-- Definitional formula for `IsVProblem2Feasible`. -/
theorem isVProblem2Feasible_def (H : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (lb ub : Fin n → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (τ : ℝ) (u : EuclideanSpace ℝ (Fin n)) (w : Fin m → (Fin n ⊕ Fin n → ℝ)) :
    IsVProblem2Feasible H lb ub B δ x τ u w =
      (u ∈ boxDomain lb ub ∧ (∀ j s, 0 ≤ w j s) ∧
        (∀ j, (evalgMatrix (B j))ᵀ *ᵥ w j = u.ofLp) ∧
        (∀ j, evalgRHS δ ⬝ᵥ w j - (robustRegVec lb ub B δ x j).toReal +
          ⟪gradient (fun y ↦ H y j) x, u - x⟫ ≤ τ)) := rfl

/-- Exact equivalence between `\label{vproblem}` and the linear program `\label{vproblem2}` (`lines
950–980`). -/
theorem exists_isVProblem2Feasible_iff (H : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (lb ub : Fin n → ℝ) {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ j, IsUnit (B j).det)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (∃ w, IsVProblem2Feasible H lb ub B δ x τ u w) ↔ IsVProblemFeasible H lb ub B δ x τ u := by
  constructor
  · rintro ⟨w, hu, hw0, hw_eq, hw_le⟩
    refine ⟨hu, fun j ↦ ?_⟩
    have hsup_le : Convex.supportFun (uncertaintySet (B j) δ) u ≤ evalgRHS δ ⬝ᵥ w j :=
      (supportFun_le_iff_exists_dual (hB j) hδ u _).2 ⟨w j, hw0 j, hw_eq j, le_rfl⟩
    have hg_u :
        (robustRegVec lb ub B δ u j).toReal = Convex.supportFun (uncertaintySet (B j) δ) u := by
      simp [robustRegVec_of_mem _ _ hu]
    linarith [hw_le j]
  · rintro ⟨hu, hle⟩
    have hex_j : ∀ j : Fin m, ∃ wj : Fin n ⊕ Fin n → ℝ,
        (∀ s, 0 ≤ wj s) ∧ (evalgMatrix (B j))ᵀ *ᵥ wj = u.ofLp ∧
          evalgRHS δ ⬝ᵥ wj ≤ τ + (robustRegVec lb ub B δ x j).toReal -
            ⟪gradient (fun y ↦ H y j) x, u - x⟫ := fun j ↦ by
      rw [← supportFun_le_iff_exists_dual (hB j) hδ u]
      have hg_u :
          (robustRegVec lb ub B δ u j).toReal = Convex.supportFun (uncertaintySet (B j) δ) u := by
        simp [robustRegVec_of_mem _ _ hu]
      linarith [hle j]
    choose w hw0 hw_eq hw_le using hex_j
    exact ⟨w, hu, hw0, hw_eq, fun j ↦ by linarith [hw_le j]⟩

/-- The gap subproblem value `θ(x) = gapFun H G x` equals the optimal value of the linear
program `\label{vproblem2}`. -/
theorem gapFun_eq_sInf_vproblem2 [NeZero m] (H : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (lb ub : Fin n → ℝ) (hlb : ∀ i, lb i ≤ ub i) {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ j, IsUnit (B j).det) {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin n)) :
    gapFun H (robustRegVec lb ub B δ) x =
      sInf {τ : ℝ | ∃ u w, IsVProblem2Feasible H lb ub B δ x τ u w} := by
  let G := robustRegVec lb ub B δ
  have hG := hasProperConvexLscPart_robustRegVec hlb hB hδ
  have hDom := hasConvexCompactDom_robustRegVec hlb B δ
  obtain ⟨p, hp, hp_min⟩ := exists_gapMinimizer H hG hDom x
  have hp_box : p ∈ boxDomain lb ub := by simpa [G] using hp
  have hp_feas : ∃ w, IsVProblem2Feasible H lb ub B δ x (gapFun H G x) p w :=
    (exists_isVProblem2Feasible_iff H lb ub hB hδ x _ p).2 ⟨hp_box, fun j ↦ by
      rw [gapFun_eq_of_isMinOn hp hp_min]
      exact le_gapSubObj H G x p j⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨gapFun H G x, p, hp_feas⟩ ?_
    rintro τ ⟨u, w, hw⟩
    obtain ⟨hu, hle⟩ := (exists_isVProblem2Feasible_iff H lb ub hB hδ x τ u).1 ⟨w, hw⟩
    have hu_dom : u ∈ vecEffDom G := by simpa [G] using hu
    exact (gapFun_le_gapSubObj hG hDom x hu_dom).trans (gapSubObj_le_iff.2 hle)
  · exact csInf_le ⟨gapFun H G x, by
      rintro τ ⟨u, w, hw⟩
      obtain ⟨hu, hle⟩ := (exists_isVProblem2Feasible_iff H lb ub hB hδ x τ u).1 ⟨w, hw⟩
      have hu_dom : u ∈ vecEffDom G := by simpa [G] using hu
      exact (gapFun_le_gapSubObj hG hDom x hu_dom).trans (gapSubObj_le_iff.2 hle)⟩
      ⟨p, hp_feas⟩

end DualAndSubproblemLP

section JointInstantiation

/-- Canonical 2D point constructor `(a, b) ∈ EuclideanSpace ℝ (Fin 2)` for the concrete robust
example. -/
def robustExampleVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b

/-- Definitional formula for `robustExampleVec`. -/
theorem robustExampleVec_def (a b : ℝ) :
    robustExampleVec a b = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b := rfl

@[simp]
theorem robustExampleVec_zero (a b : ℝ) : robustExampleVec a b 0 = a := rfl

@[simp]
theorem robustExampleVec_one (a b : ℝ) : robustExampleVec a b 1 = b := rfl

/-- Box lower bound `(-1, -1)` for the concrete 2D robust composite optimization example. -/
def robustExampleLB : Fin 2 → ℝ := fun _ ↦ -1

/-- Definitional formula for `robustExampleLB`. -/
theorem robustExampleLB_def : robustExampleLB = fun _ : Fin 2 ↦ (-1 : ℝ) := rfl

/-- Box upper bound `(2, 2)` for the concrete 2D robust composite optimization example. -/
def robustExampleUB : Fin 2 → ℝ := fun _ ↦ 2

/-- Definitional formula for `robustExampleUB`. -/
theorem robustExampleUB_def : robustExampleUB = fun _ : Fin 2 ↦ (2 : ℝ) := rfl

/-- Non-diagonal invertible uncertainty matrices `B₀ = [[2, 1], [0, 1]]` and
`B₁ = [[1, 0], [1, 3]]` for the concrete 2D robust composite optimization example. -/
def robustExampleB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦
  if j = 0 then
    Matrix.of fun r c : Fin 2 ↦ if r = 0 then (if c = 0 then 2 else 1) else (if c = 0 then 0 else 1)
  else
    Matrix.of fun r c : Fin 2 ↦ if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 1 else 3)

/-- Definitional formula for `robustExampleB`. -/
theorem robustExampleB_def (j : Fin 2) :
    robustExampleB j =
      if j = 0 then
        Matrix.of fun r c : Fin 2 ↦
          if r = 0 then (if c = 0 then 2 else 1) else (if c = 0 then 0 else 1)
      else
        Matrix.of fun r c : Fin 2 ↦
          if r = 0 then (if c = 0 then 1 else 0) else (if c = 0 then 1 else 3) :=
  rfl

/-- Smooth convex vector objective `H(x) = (‖x‖², ‖x - (1, 1)‖²)` for the concrete 2D robust
example. -/
def robustExampleH (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℝ :=
  if j = 0 then ‖x‖ ^ 2 else ‖x - robustExampleVec 1 1‖ ^ 2

/-- Definitional formula for `robustExampleH`. -/
theorem robustExampleH_def (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    robustExampleH x j = if j = 0 then ‖x‖ ^ 2 else ‖x - robustExampleVec 1 1‖ ^ 2 := rfl

/-- Nonsmooth robust regularizer `G = robustRegVec robustExampleLB robustExampleUB robustExampleB 1`
for the concrete 2D robust example. -/
def robustExampleG : EuclideanSpace ℝ (Fin 2) → Fin 2 → EReal :=
  robustRegVec robustExampleLB robustExampleUB robustExampleB 1

/-- Definitional formula for `robustExampleG`. -/
theorem robustExampleG_def :
    robustExampleG = robustRegVec robustExampleLB robustExampleUB robustExampleB 1 := rfl

private lemma robustExampleB_det : ∀ j : Fin 2, IsUnit (robustExampleB j).det := fun j ↦ by
  fin_cases j <;> dsimp
  · have hdet : (robustExampleB 0).det = 2 := by
      rw [Matrix.det_fin_two]; norm_num [robustExampleB_def]
    rw [hdet]; exact isUnit_iff_ne_zero.2 (by norm_num)
  · have hdet : (robustExampleB 1).det = 3 := by
      rw [Matrix.det_fin_two]; norm_num [robustExampleB_def]
    rw [hdet]; exact isUnit_iff_ne_zero.2 (by norm_num)

private lemma robustExampleH_hasGrad (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y ↦ robustExampleH y j)
      (if j = 0 then (2 : ℝ) • x else (2 : ℝ) • (x - robustExampleVec 1 1)) x := by
  fin_cases j <;> dsimp
  · have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x := by
      simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]; convert hd0 using 1; ext v; simp
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [robustExampleH_def])
  · have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - robustExampleVec 1 1)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const (robustExampleVec 1 1)
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - robustExampleVec 1 1‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - robustExampleVec 1 1)) x := by
      simpa [Function.comp_def, ContinuousLinearMap.comp_id, two_smul] using
        ((hasStrictFDerivAt_norm_sq (x - robustExampleVec 1 1)).hasFDerivAt).comp x hsub
    have hd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - robustExampleVec 1 1‖ ^ 2)
        ((2 : ℝ) • (x - robustExampleVec 1 1)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]; convert hd1 using 1; ext v; simp
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [robustExampleH_def])

/-- **Joint non-vacuous intended-domain instantiation**: constructs a genuine 2D two-objective
robust composite optimization problem (`robustExampleH` plus `robustExampleG` on `[-1, 2]²` with
non-diagonal invertible uncertainty matrices and `δ = 1`), verifies `(A1)`–`(A6)` and
`DiamBound _ 7`, exhibits a non-Pareto-critical initial iterate `x₀ = (2, 0) ∈ dom(G)` with
`gapFun < 0`, and constructs the resulting Armijo, adaptive, and diminishing trajectories together
with their convergence guarantees. -/
theorem robustExample_joint_instantiation :
    ∃ (hG : HasProperConvexLscPart robustExampleG) (hDom : HasConvexCompactDom robustExampleG)
      (hHLip : HasLipschitzGradPart robustExampleH) (x0 : EuclideanSpace ℝ (Fin 2)),
      HasDiffSmoothPart robustExampleH ∧ Nonempty (HasLipschitzPart robustExampleG) ∧
      HasConvexSmoothPart robustExampleH ∧ DiamBound robustExampleG 7 ∧
      x0 ∈ vecEffDom robustExampleG ∧ gapFun robustExampleH robustExampleG x0 < 0 ∧
      (∃ x : ℕ → EuclideanSpace ℝ (Fin 2), ∃ lam : ℕ → ℝ, ∃ innerSteps : ℕ → ℕ, x 0 = x0 ∧
        ((∃ k : ℕ, IsParetoCritical (erealCompositeObjVec robustExampleH robustExampleG) (x k) ∧
            ∀ i < k, gapFun robustExampleH robustExampleG (x i) < 0 ∧
              x (i + 1) = x i + lam i • gapDir robustExampleH hG hDom (x i) ∧
              IsArmijoLineSearchStep robustExampleH robustExampleG hG hDom (1 / 2) (1 / 4) (1 / 2)
                (x i) (lam i) (innerSteps i)) ∨
          (IsArmijoTraj robustExampleH robustExampleG hG hDom (1 / 2) (1 / 4) (1 / 2)
              x lam innerSteps ∧
            Tendsto (fun k ↦ gapFun robustExampleH robustExampleG (x k)) atTop (𝓝 0)))) ∧
      (∃ xA : ℕ → EuclideanSpace ℝ (Fin 2), xA 0 = x0 ∧
        IsAdaptiveRun robustExampleH robustExampleG hG hDom hHLip xA ∧
        Tendsto (fun k ↦ gapFun robustExampleH robustExampleG (xA k)) atTop (𝓝 0)) ∧
      (∃ xD : ℕ → EuclideanSpace ℝ (Fin 2), xD 0 = x0 ∧
        IsDiminishingRun robustExampleH robustExampleG hG hDom xD) := by
  have hlb : ∀ i, robustExampleLB i ≤ robustExampleUB i := fun _ ↦ by
    norm_num [robustExampleLB_def, robustExampleUB_def]
  have hG : HasProperConvexLscPart robustExampleG :=
    hasProperConvexLscPart_robustRegVec hlb robustExampleB_det (by norm_num : (0 : ℝ) ≤ 1)
  have hDom : HasConvexCompactDom robustExampleG :=
    hasConvexCompactDom_robustRegVec hlb robustExampleB 1
  let hGLip : HasLipschitzPart robustExampleG :=
    robustRegVecHasLipschitzPart robustExampleLB robustExampleUB robustExampleB_det
      (by norm_num : (0 : ℝ) ≤ 1)
  have hH : HasDiffSmoothPart robustExampleH := ⟨fun j ↦ by
    have hnsq : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) :=
      contDiff_norm_sq ℝ
    fin_cases j <;> dsimp
    · simpa [robustExampleH_def] using hnsq.of_le le_top
    · have hsub : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - robustExampleVec 1 1) :=
        contDiff_id.sub contDiff_const
      simpa [robustExampleH_def, Function.comp_def] using (hnsq.comp hsub).of_le le_top⟩
  let hHLip : HasLipschitzGradPart robustExampleH :=
    { lipConst := fun _ ↦ 2, lipConst_pos := fun _ ↦ zero_lt_two
      lipschitzGrad := fun j ↦ ⟨zero_le_two, fun x ↦ by
        dsimp only; rw [(robustExampleH_hasGrad j x).gradient]; exact robustExampleH_hasGrad j x,
        fun x y ↦ by
          dsimp only
          rw [(robustExampleH_hasGrad j x).gradient, (robustExampleH_hasGrad j y).gradient]
          fin_cases j <;> dsimp
          · simp [← smul_sub, norm_smul]
          · have heq : (2 : ℝ) • (x - robustExampleVec 1 1) -
                (2 : ℝ) • (y - robustExampleVec 1 1) = (2 : ℝ) • (x - y) := by
              rw [← smul_sub]; congr 1; abel
            simp [heq, norm_smul]⟩ }
  have hHconv : HasConvexSmoothPart robustExampleH := by
    have hsq_conv : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hnorm_ab : ‖a • x + b • y‖ ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
        ring
      have hnorm_sub := norm_sub_sq_real x y
      have ha1 : a ^ 2 = a * (1 - b) := by rw [← hab]; ring
      have hb1 : b ^ 2 = b * (1 - a) := by rw [← hab]; ring
      have hnn := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)
      simp only [smul_eq_mul]
      nlinarith
    refine ⟨fun j ↦ ?_⟩
    fin_cases j <;> dsimp
    · simpa [robustExampleH_def] using hsq_conv
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hpt : a • x + b • y - robustExampleVec 1 1 =
          a • (x - robustExampleVec 1 1) + b • (y - robustExampleVec 1 1) := by
        calc a • x + b • y - robustExampleVec 1 1 =
              a • x + b • y - (a + b) • robustExampleVec 1 1 := by rw [hab, one_smul]
          _ = a • (x - robustExampleVec 1 1) + b • (y - robustExampleVec 1 1) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      simpa [robustExampleH_def, hpt, smul_eq_mul] using hsq_conv.2
        (mem_univ (x - robustExampleVec 1 1)) (mem_univ (y - robustExampleVec 1 1)) ha hb hab
  have hΩ : DiamBound robustExampleG 7 := by
    refine ⟨by norm_num, ?_⟩
    rw [robustExampleG_def, vecEffDom_robustRegVec]
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    have hnorm : ∀ z ∈ boxDomain robustExampleLB robustExampleUB, ‖z‖ ≤ (7 / 2 : ℝ) :=
      fun z hz ↦ by
        have hsq : ‖z‖ ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 : z 0 ^ 2 ≤ 4 := by
            have := hz 0; dsimp only [robustExampleLB, robustExampleUB] at this; nlinarith
          have h1 : z 1 ^ 2 ≤ 4 := by
            have := hz 1; dsimp only [robustExampleLB, robustExampleUB] at this; nlinarith
          simp only [Real.norm_eq_abs, sq_abs]; linarith
        nlinarith [norm_nonneg z]
    calc dist x y = ‖x - y‖ := dist_eq_norm x y
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 7 / 2 + 7 / 2 := add_le_add (hnorm x hx) (hnorm y hy)
      _ = 7 := by norm_num
  let x0 : EuclideanSpace ℝ (Fin 2) := robustExampleVec 2 0
  have hx0_box : x0 ∈ boxDomain robustExampleLB robustExampleUB := fun i ↦ by
    fin_cases i <;> dsimp <;>
      simp only [x0, robustExampleVec_zero, robustExampleVec_one,
        robustExampleLB_def, robustExampleUB_def] <;> norm_num
  have hx0_mem : x0 ∈ vecEffDom robustExampleG := by simpa [robustExampleG_def] using hx0_box
  have hu0_box : (0 : EuclideanSpace ℝ (Fin 2)) ∈ boxDomain robustExampleLB robustExampleUB :=
    fun i ↦ by fin_cases i <;> norm_num [robustExampleLB_def, robustExampleUB_def]
  have hu0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ vecEffDom robustExampleG := by
    simpa [robustExampleG_def] using hu0_box
  have hgap_neg : gapFun robustExampleH robustExampleG x0 < 0 := by
    refine (gapFun_le_gapSubObj hG hDom x0 hu0_mem).trans_lt ?_
    refine (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun j _ ↦ ?_
    have hg0 : (robustExampleG 0 j).toReal = 0 := by
      dsimp only [robustExampleG]; rw [robustRegVec_of_mem _ _ hu0_box, EReal.toReal_coe]
      rw [supportFun_uncertaintySet_eq_sum_abs (robustExampleB_det j) (by norm_num)]
      simp
    have hgx0_nn : 0 ≤ (robustExampleG x0 j).toReal := by
      dsimp only [robustExampleG]; rw [robustRegVec_of_mem _ _ hx0_box, EReal.toReal_coe]
      rw [supportFun_uncertaintySet_eq_sum_abs (robustExampleB_det j) (by norm_num)]
      exact mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hgrad_neg : ⟪gradient (fun y ↦ robustExampleH y j) x0, 0 - x0⟫ < 0 := by
      rw [(robustExampleH_hasGrad j x0).gradient]
      fin_cases j <;> dsimp <;>
        (rw [zero_sub, inner_neg_right, real_inner_smul_left, PiLp.inner_apply,
          Fin.sum_univ_two]; simp [x0])
    linarith
  obtain ⟨xA, hxA0, hxA_run, _⟩ :=
    exists_adaptiveRun robustExampleH robustExampleG hH hG hDom hHLip hx0_mem
  obtain ⟨xD, hxD0, hxD_run, _⟩ :=
    exists_diminishingRun robustExampleH robustExampleG hH hG hDom hx0_mem
  obtain ⟨x, lam, innerSteps, hx0_arm, hArm⟩ := exists_armijoTraj_or_paretoCritical hH hG hDom
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hx0_mem (fun s ↦ (1 / 2 : ℝ) * s)
    (fun s hs ↦ ⟨by linarith, by linarith⟩)
  exact ⟨hG, hDom, hHLip, x0, hH, ⟨hGLip⟩, hHconv, hΩ, hx0_mem, hgap_neg,
    ⟨x, lam, innerSteps, hx0_arm, hArm.elim Or.inl fun hTraj ↦
      Or.inr ⟨hTraj, armijo_tendsto_gapFun hH hGLip hHLip hΩ hTraj⟩⟩,
    ⟨xA, hxA0, hxA_run, tendsto_gapFun_zero_of_isAdaptiveRun hxA_run⟩,
    ⟨xD, hxD0, hxD_run⟩⟩

end JointInstantiation

end Papers.arxiv_2302_12912
