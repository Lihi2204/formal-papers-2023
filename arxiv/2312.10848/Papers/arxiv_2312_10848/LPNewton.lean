module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.LPNewton
public import Papers.arxiv_2312_10848.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Scholtes KKT Equation Systems and Smooth Quadratic Selection Pieces

Formalization of Section 3.1 (`\eqref{eqsys1}`, `\eqref{eqsys}`, `\eqref{sel}`) of Qian, Li, and
Zemkoho (`arXiv:2312.10848`) under standard Lean axioms:

1. **KKT equation systems and feasible domain**: `KKTVar`, `KKTCodomain`, `KKTPrimalDualVar`,
   `KKTMinCodomain`, `SVCProblem.gradVLagrangian`, `SVCProblem.kktMinMap`, `SVCProblem.kktSystemF`,
   `SVCProblem.omegaTilde`, convexity `SVCProblem.convex_omegaTilde`, finite-dimensional rank
   `finrank_kktVar`/`finrank_kktCodomain`, and exact KKT complementarity equivalence
   `SVCProblem.kktSystemF_eq_zero_iff`.
2. **Smooth quadratic selection pieces**: `SelectionMask` (of cardinality
   `2 ^ (2 * nBar n + 3 * mBar K n m1 m2)`), `SVCProblem.kktSelectionPiece`, smooth `C^∞`
   regularity `SVCProblem.contDiff_kktSelectionPiece`, continuity
   `SVCProblem.continuous_kktSystemF`, active-mask characterization
   `SVCProblem.mem_activeSelection_kktSystemF_iff`, and existence
   `SVCProblem.exists_activeSelection_kktSystemF`.

## Source correspondence

Anchored to `main.tex`:

- `\eqref{eqsys1}` (lines 830–836): `KKTPrimalDualVar`, `KKTMinCodomain`, `SVCProblem.kktMinMap`.
- `\eqref{eqsys}` (lines 841–853): `KKTVar`, `KKTCodomain`, `SVCProblem.gradVLagrangian`,
  `SVCProblem.kktSystemF`, `SVCProblem.omegaTilde`, `SVCProblem.convex_omegaTilde`,
  `SVCProblem.kktSystemF_eq_zero_iff`, `SVCProblem.kktSystemF_eq_zero_iff_kktMinMap_eq_zero`.
- `\eqref{sel}` (lines 856–860, 970–1005): `SelectionMask`, `card_selectionMask`,
  `SVCProblem.kktSelectionPiece`, `SVCProblem.contDiff_kktSelectionPiece`,
  `SVCProblem.continuous_kktSystemF`, `SVCProblem.mem_activeSelection_kktSystemF_iff`,
  `SVCProblem.exists_activeSelection_kktSystemF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Filter Set Metric Optimization Matrix
open scoped Topology BigOperators

/-! ### 1. KKT Equation Systems `K_τ`, `F_τ`, and Feasible Domain `Ω̃` -/

section KKTSystem

/-- Stacked primal-dual-slack KKT variable space
`z̃ = (v, λ^g, λ^G, λ^H, λ^{GH}, u)` of total dimension `qBar K n m1 m2`, endowed with the product
`ℓ^∞` norm. -/
abbrev KKTVar (K n m1 m2 : ℕ) : Type :=
  MPECVar K n m1 m2 × (MPECIneqIdx n → ℝ) × (MPECCompIdx K n m1 m2 → ℝ) ×
    (MPECCompIdx K n m1 m2 → ℝ) × (MPECCompIdx K n m1 m2 → ℝ) ×
    (MPECCompIdx K n m1 m2 → ℝ)

/-- Codomain space for the slack-augmented KKT equation system `F_τ(z̃) = 0` of total dimension
`qBar K n m1 m2`, endowed with the product `ℓ^∞` norm. -/
abbrev KKTCodomain (K n m1 m2 : ℕ) : Type :=
  MPECVar K n m1 m2 × (MPECCompIdx K n m1 m2 → ℝ) × (MPECIneqIdx n → ℝ) ×
    (MPECCompIdx K n m1 m2 → ℝ) × (MPECCompIdx K n m1 m2 → ℝ) ×
    (MPECCompIdx K n m1 m2 → ℝ)

/-- Primal-dual KKT variable space `(v, λ^g, λ^G, λ^H, λ^{GH})` without slack variables `u`. -/
abbrev KKTPrimalDualVar (K n m1 m2 : ℕ) : Type :=
  MPECVar K n m1 m2 × (MPECIneqIdx n → ℝ) × (MPECCompIdx K n m1 m2 → ℝ) ×
    (MPECCompIdx K n m1 m2 → ℝ) × (MPECCompIdx K n m1 m2 → ℝ)

/-- Codomain space for the unslacked KKT minimization system `K_τ(v, λ) = 0`. -/
abbrev KKTMinCodomain (K n m1 m2 : ℕ) : Type :=
  MPECVar K n m1 m2 × (MPECIneqIdx n → ℝ) × (MPECCompIdx K n m1 m2 → ℝ) ×
    (MPECCompIdx K n m1 m2 → ℝ) × (MPECCompIdx K n m1 m2 → ℝ)

/-- Coordinate-reordering linear equivalence between `KKTVar K n m1 m2` and
`KKTCodomain K n m1 m2`. -/
def kktVarLinearEquivCodomain (K n m1 m2 : ℕ) :
    KKTVar K n m1 m2 ≃ₗ[ℝ] KKTCodomain K n m1 m2 where
  toFun z := (z.1, z.2.2.2.2.2, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1)
  invFun y := (y.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, y.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev KKTVarFlatIdx (K n m1 m2 : ℕ) : Type :=
  MPECVarIdx K n m1 m2 ⊕ MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕
    MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2

private def kktVarFlatEquiv (K n m1 m2 : ℕ) :
    KKTVar K n m1 m2 ≃ₗ[ℝ] (KKTVarFlatIdx K n m1 m2 → ℝ) where
  toFun z
    | .inl i => z.1 i
    | .inr (.inl j) => z.2.1 j
    | .inr (.inr (.inl i)) => z.2.2.1 i
    | .inr (.inr (.inr (.inl i))) => z.2.2.2.1 i
    | .inr (.inr (.inr (.inr (.inl i)))) => z.2.2.2.2.1 i
    | .inr (.inr (.inr (.inr (.inr i)))) => z.2.2.2.2.2 i
  invFun f :=
    (fun i ↦ f (.inl i), fun j ↦ f (.inr (.inl j)),
     fun i ↦ f (.inr (.inr (.inl i))), fun i ↦ f (.inr (.inr (.inr (.inl i)))),
     fun i ↦ f (.inr (.inr (.inr (.inr (.inl i))))),
     fun i ↦ f (.inr (.inr (.inr (.inr (.inr i))))))
  map_add' _ _ := by funext idx; rcases idx with i | j | i | i | i | i <;> rfl
  map_smul' _ _ := by funext idx; rcases idx with i | j | i | i | i | i <;> rfl
  left_inv _ := rfl
  right_inv f := by funext idx; rcases idx with i | j | i | i | i | i <;> rfl

/-- The vector-space dimension of `KKTVar K n m1 m2` over `ℝ` equals `qBar K n m1 m2`. -/
theorem finrank_kktVar (K n m1 m2 : ℕ) :
    Module.finrank ℝ (KKTVar K n m1 m2) = qBar K n m1 m2 := by
  rw [(kktVarFlatEquiv K n m1 m2).finrank_eq, Module.finrank_pi]
  simp only [KKTVarFlatIdx, Fintype.card_sum, card_mpecVarIdx, card_mpecIneqIdx, card_mpecCompIdx]
  change (nBar n + mBar K n m1 m2) +
    (2 * nBar n + (mBar K n m1 m2 + (mBar K n m1 m2 + (mBar K n m1 m2 + mBar K n m1 m2)))) =
    3 * nBar n + 5 * mBar K n m1 m2
  ring

/-- The vector-space dimension of `KKTCodomain K n m1 m2` over `ℝ` equals `qBar K n m1 m2`. -/
theorem finrank_kktCodomain (K n m1 m2 : ℕ) :
    Module.finrank ℝ (KKTCodomain K n m1 m2) = qBar K n m1 m2 := by
  rw [← (kktVarLinearEquivCodomain K n m1 m2).finrank_eq, finrank_kktVar]

private lemma min_eq_zero_iff_nonneg_mul_eq_zero {a b : ℝ} :
    min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  refine ⟨fun h ↦ ⟨h ▸ min_le_left a b, h ▸ min_le_right a b, ?_⟩, ?_⟩
  · rcases min_choice a b with hm | hm <;> { rw [hm] at h; simp [h] }
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.mp hab with rfl | rfl <;> [exact min_eq_left hb; exact min_eq_right ha]

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Primal gradient `∇_v L(v, λ)` of the Scholtes relaxation Lagrangian for `P.toCompactMPEC`,
given in coordinates by `M - Rᵀ λ^g - Pᵀ λ^G - Qᵀ λ^H + ∑_i λ^{GH}_i (H_i(v) P_i + G_i(v) Q_i)`. -/
noncomputable def gradVLagrangian (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (lamG : MPECIneqIdx n → ℝ) (lamGc lamHc lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    MPECVar K n m1 m2 :=
  compactVecM K n m1 m2 - (compactMatR K n m1 m2)ᵀ *ᵥ lamG -
    (P.compactMatP)ᵀ *ᵥ lamGc - (compactMatQ K n m1 m2)ᵀ *ᵥ lamHc +
    ∑ i : MPECCompIdx K n m1 m2, lamGH i • (P.toCompactMPEC.compH i v • P.compactMatP i +
      P.toCompactMPEC.compG i v • compactMatQ K n m1 m2 i)

lemma gradVLagrangian_def (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (lamG : MPECIneqIdx n → ℝ) (lamGc lamHc lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.gradVLagrangian v lamG lamGc lamHc lamGH =
      compactVecM K n m1 m2 - (compactMatR K n m1 m2)ᵀ *ᵥ lamG -
        (P.compactMatP)ᵀ *ᵥ lamGc - (compactMatQ K n m1 m2)ᵀ *ᵥ lamHc +
        ∑ i : MPECCompIdx K n m1 m2, lamGH i • (P.toCompactMPEC.compH i v • P.compactMatP i +
          P.toCompactMPEC.compG i v • compactMatQ K n m1 m2 i) := rfl

lemma hasFDerivAt_toCompactMPEC_obj (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    HasFDerivAt P.toCompactMPEC.obj (dotDual (compactVecM K n m1 m2)) v := by
  rw [toCompactMPEC_obj_def]
  exact (dotDual (compactVecM K n m1 m2)).hasFDerivAt

lemma hasFDerivAt_toCompactMPEC_ineqCon (P : SVCProblem K n m1 m2) (j : MPECIneqIdx n)
    (v : MPECVar K n m1 m2) :
    HasFDerivAt (P.toCompactMPEC.ineqCon j) (dotDual (compactMatR K n m1 m2 j)) v := by
  rw [toCompactMPEC_ineqCon_def]
  exact ((dotDual (compactMatR K n m1 m2 j)).hasFDerivAt (x := v)).add_const (P.compactVecB j)

lemma hasFDerivAt_toCompactMPEC_compG (P : SVCProblem K n m1 m2)
    (i : MPECCompIdx K n m1 m2) (v : MPECVar K n m1 m2) :
    HasFDerivAt (P.toCompactMPEC.compG i) (dotDual (P.compactMatP i)) v := by
  rw [toCompactMPEC_compG_def]
  exact ((dotDual (P.compactMatP i)).hasFDerivAt (x := v)).add_const (compactVecA K n m1 m2 i)

lemma hasFDerivAt_toCompactMPEC_compH (P : SVCProblem K n m1 m2)
    (i : MPECCompIdx K n m1 m2) (v : MPECVar K n m1 m2) :
    HasFDerivAt (P.toCompactMPEC.compH i) (dotDual (compactMatQ K n m1 m2 i)) v := by
  rw [toCompactMPEC_compH_def]
  exact (dotDual (compactMatQ K n m1 m2 i)).hasFDerivAt

private lemma transpose_mulVec_dotProduct {α : Type} [Fintype α]
    (A : Matrix α (MPECVarIdx K n m1 m2) ℝ) (μ : α → ℝ) (d : MPECVar K n m1 m2) :
    (Aᵀ *ᵥ μ) ⬝ᵥ d = ∑ k : α, μ k * (A k ⬝ᵥ d) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The primal Fréchet derivative of the Scholtes Lagrangian matches
`dotDual (P.gradVLagrangian v lamG lamGc lamHc lamGH)`. -/
theorem fderiv_scholtesLagrangian_eq_dotDual_gradVLagrangian (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGc lamHc lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    fderiv ℝ
      (fun w : MPECVar K n m1 m2 ↦
        P.toCompactMPEC.obj w -
          (∑ j, lamG j * P.toCompactMPEC.ineqCon j w) -
          (∑ i, lamGc i * P.toCompactMPEC.compG i w) -
          (∑ i, lamHc i * P.toCompactMPEC.compH i w) +
          (∑ i, lamGH i * (P.toCompactMPEC.compG i w * P.toCompactMPEC.compH i w - τ))) v =
      dotDual (P.gradVLagrangian v lamG lamGc lamHc lamGH) := by
  have hsumG : HasFDerivAt (fun w ↦ ∑ j, lamG j * P.toCompactMPEC.ineqCon j w)
      (∑ j : MPECIneqIdx n, lamG j • dotDual (compactMatR K n m1 m2 j)) v := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      (P.hasFDerivAt_toCompactMPEC_ineqCon j v).const_mul (lamG j)
  have hsumGc : HasFDerivAt (fun w ↦ ∑ i, lamGc i * P.toCompactMPEC.compG i w)
      (∑ i : MPECCompIdx K n m1 m2, lamGc i • dotDual (P.compactMatP i)) v := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (P.hasFDerivAt_toCompactMPEC_compG i v).const_mul (lamGc i)
  have hsumHc : HasFDerivAt (fun w ↦ ∑ i, lamHc i * P.toCompactMPEC.compH i w)
      (∑ i : MPECCompIdx K n m1 m2, lamHc i • dotDual (compactMatQ K n m1 m2 i)) v := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (P.hasFDerivAt_toCompactMPEC_compH i v).const_mul (lamHc i)
  have hsumGH : HasFDerivAt
      (fun w ↦ ∑ i, lamGH i * (P.toCompactMPEC.compG i w * P.toCompactMPEC.compH i w - τ))
      (∑ i : MPECCompIdx K n m1 m2, lamGH i •
        (P.toCompactMPEC.compG i v • dotDual (compactMatQ K n m1 m2 i) +
          P.toCompactMPEC.compH i v • dotDual (P.compactMatP i))) v := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (((P.hasFDerivAt_toCompactMPEC_compG i v).fun_mul
        (P.hasFDerivAt_toCompactMPEC_compH i v)).sub_const τ).const_mul (lamGH i)
  have htot := ((((P.hasFDerivAt_toCompactMPEC_obj v).fun_sub hsumG).fun_sub hsumGc).fun_sub
    hsumHc).fun_add hsumGH
  rw [htot.fderiv]
  ext d
  simp only [add_apply, sub_apply, sum_apply, smul_apply, dotDual_apply, smul_eq_mul,
    gradVLagrangian, add_dotProduct, sub_dotProduct, sum_dotProduct, smul_dotProduct,
    transpose_mulVec_dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Unslacked KKT minimization equation system `K_τ(v, λ)` using componentwise `min` functions. -/
noncomputable def kktMinMap (P : SVCProblem K n m1 m2) (τ : ℝ)
    (w : KKTPrimalDualVar K n m1 m2) : KKTMinCodomain K n m1 m2 :=
  (P.gradVLagrangian w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2,
   fun j ↦ min (w.2.1 j) (P.toCompactMPEC.ineqCon j w.1),
   fun i ↦ min (w.2.2.1 i) (P.toCompactMPEC.compG i w.1),
   fun i ↦ min (w.2.2.2.1 i) (P.toCompactMPEC.compH i w.1),
   fun i ↦ min (w.2.2.2.2 i) (τ - P.toCompactMPEC.compG i w.1 * P.toCompactMPEC.compH i w.1))

lemma kktMinMap_def (P : SVCProblem K n m1 m2) (τ : ℝ) (w : KKTPrimalDualVar K n m1 m2) :
    P.kktMinMap τ w =
      (P.gradVLagrangian w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2,
       fun j ↦ min (w.2.1 j) (P.toCompactMPEC.ineqCon j w.1),
       fun i ↦ min (w.2.2.1 i) (P.toCompactMPEC.compG i w.1),
       fun i ↦ min (w.2.2.2.1 i) (P.toCompactMPEC.compH i w.1),
       fun i ↦ min (w.2.2.2.2 i)
         (τ - P.toCompactMPEC.compG i w.1 * P.toCompactMPEC.compH i w.1)) := rfl

/-- Slack-substituted piecewise quadratic KKT equation map `F_τ(z̃)` on `KKTVar K n m1 m2`. -/
noncomputable def kktSystemF (P : SVCProblem K n m1 m2) (τ : ℝ)
    (z : KKTVar K n m1 m2) : KKTCodomain K n m1 m2 :=
  (P.gradVLagrangian z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1,
   fun i ↦ z.2.2.2.2.2 i + P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 - τ,
   fun j ↦ min (z.2.1 j) (P.toCompactMPEC.ineqCon j z.1),
   fun i ↦ min (z.2.2.1 i) (P.toCompactMPEC.compG i z.1),
   fun i ↦ min (z.2.2.2.1 i) (P.toCompactMPEC.compH i z.1),
   fun i ↦ min (z.2.2.2.2.1 i) (z.2.2.2.2.2 i))

lemma kktSystemF_def (P : SVCProblem K n m1 m2) (τ : ℝ) (z : KKTVar K n m1 m2) :
    P.kktSystemF τ z =
      (P.gradVLagrangian z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1,
       fun i ↦ z.2.2.2.2.2 i + P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 - τ,
       fun j ↦ min (z.2.1 j) (P.toCompactMPEC.ineqCon j z.1),
       fun i ↦ min (z.2.2.1 i) (P.toCompactMPEC.compG i z.1),
       fun i ↦ min (z.2.2.2.1 i) (P.toCompactMPEC.compH i z.1),
       fun i ↦ min (z.2.2.2.2.1 i) (z.2.2.2.2.2 i)) := rfl

/-- Polyhedral nonnegativity domain `Ω̃` for the slack-augmented KKT system:
`λ ≥ 0`, `u ≥ 0`, `g(v) ≥ 0`, `G(v) ≥ 0`, and `H(v) ≥ 0`. -/
def omegaTilde (P : SVCProblem K n m1 m2) : Set (KKTVar K n m1 m2) :=
  {z | (∀ j, 0 ≤ z.2.1 j) ∧ (∀ i, 0 ≤ z.2.2.1 i) ∧ (∀ i, 0 ≤ z.2.2.2.1 i) ∧
    (∀ i, 0 ≤ z.2.2.2.2.1 i) ∧ (∀ i, 0 ≤ z.2.2.2.2.2 i) ∧
    (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j z.1) ∧
    (∀ i, 0 ≤ P.toCompactMPEC.compG i z.1) ∧
    (∀ i, 0 ≤ P.toCompactMPEC.compH i z.1)}

lemma omegaTilde_def (P : SVCProblem K n m1 m2) :
    P.omegaTilde =
      {z | (∀ j, 0 ≤ z.2.1 j) ∧ (∀ i, 0 ≤ z.2.2.1 i) ∧ (∀ i, 0 ≤ z.2.2.2.1 i) ∧
        (∀ i, 0 ≤ z.2.2.2.2.1 i) ∧ (∀ i, 0 ≤ z.2.2.2.2.2 i) ∧
        (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j z.1) ∧
        (∀ i, 0 ≤ P.toCompactMPEC.compG i z.1) ∧
        (∀ i, 0 ≤ P.toCompactMPEC.compH i z.1)} := rfl

@[simp, grind =]
lemma mem_omegaTilde_iff {P : SVCProblem K n m1 m2} {z : KKTVar K n m1 m2} :
    z ∈ P.omegaTilde ↔
      (∀ j, 0 ≤ z.2.1 j) ∧ (∀ i, 0 ≤ z.2.2.1 i) ∧ (∀ i, 0 ≤ z.2.2.2.1 i) ∧
        (∀ i, 0 ≤ z.2.2.2.2.1 i) ∧ (∀ i, 0 ≤ z.2.2.2.2.2 i) ∧
        (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j z.1) ∧
        (∀ i, 0 ≤ P.toCompactMPEC.compG i z.1) ∧
        (∀ i, 0 ≤ P.toCompactMPEC.compH i z.1) := Iff.rfl

/-- The polyhedral domain `P.omegaTilde` is convex over `ℝ`. -/
theorem convex_omegaTilde (P : SVCProblem K n m1 m2) : Convex ℝ P.omegaTilde := by
  intro x hx y hy a b ha hb hab
  have hlin : ∀ (r : MPECVar K n m1 m2) (c : ℝ),
      0 ≤ r ⬝ᵥ x.1 + c → 0 ≤ r ⬝ᵥ y.1 + c → 0 ≤ r ⬝ᵥ (a • x.1 + b • y.1) + c :=
    fun r c hx0 hy0 ↦ by
      have heq : r ⬝ᵥ (a • x.1 + b • y.1) + c = a * (r ⬝ᵥ x.1 + c) + b * (r ⬝ᵥ y.1 + c) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc a * (r ⬝ᵥ x.1) + b * (r ⬝ᵥ y.1) + c
            = a * (r ⬝ᵥ x.1) + b * (r ⬝ᵥ y.1) + (a + b) * c := by rw [hab, one_mul]
          _ = a * (r ⬝ᵥ x.1 + c) + b * (r ⬝ᵥ y.1 + c) := by ring
      rw [heq]; exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)),
    fun i ↦ add_nonneg (mul_nonneg ha (hx.2.1 i)) (mul_nonneg hb (hy.2.1 i)),
    fun i ↦ add_nonneg (mul_nonneg ha (hx.2.2.1 i)) (mul_nonneg hb (hy.2.2.1 i)),
    fun i ↦ add_nonneg (mul_nonneg ha (hx.2.2.2.1 i)) (mul_nonneg hb (hy.2.2.2.1 i)),
    fun i ↦ add_nonneg (mul_nonneg ha (hx.2.2.2.2.1 i)) (mul_nonneg hb (hy.2.2.2.2.1 i)),
    fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hxj := hx.2.2.2.2.2.1 j; have hyj := hy.2.2.2.2.2.1 j
    rw [toCompactMPEC_ineqCon_def] at hxj hyj ⊢
    exact hlin (compactMatR K n m1 m2 j) (P.compactVecB j) hxj hyj
  · have hxi := hx.2.2.2.2.2.2.1 i; have hyi := hy.2.2.2.2.2.2.1 i
    rw [toCompactMPEC_compG_def] at hxi hyi ⊢
    exact hlin (P.compactMatP i) (compactVecA K n m1 m2 i) hxi hyi
  · have hxi := hx.2.2.2.2.2.2.2 i; have hyi := hy.2.2.2.2.2.2.2 i
    rw [toCompactMPEC_compH_def] at hxi hyi ⊢
    simpa [Matrix.mulVec] using hlin (compactMatQ K n m1 m2 i) 0
      (by simpa [Matrix.mulVec] using hxi) (by simpa [Matrix.mulVec] using hyi)

/-- Equivalence between `z ∈ P.omegaTilde ∧ P.kktSystemF τ z = 0` and the full KKT stationarity,
slack definition `u_i = τ - G_i(v) H_i(v)`, nonnegativity, and complementarity conditions. -/
theorem kktSystemF_eq_zero_iff (P : SVCProblem K n m1 m2) (τ : ℝ) (z : KKTVar K n m1 m2) :
    (z ∈ P.omegaTilde ∧ P.kktSystemF τ z = 0) ↔
      P.gradVLagrangian z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 = 0 ∧
      (∀ i, z.2.2.2.2.2 i = τ - P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1) ∧
      (∀ j, 0 ≤ z.2.1 j ∧ 0 ≤ P.toCompactMPEC.ineqCon j z.1 ∧
        z.2.1 j * P.toCompactMPEC.ineqCon j z.1 = 0) ∧
      (∀ i, 0 ≤ z.2.2.1 i ∧ 0 ≤ P.toCompactMPEC.compG i z.1 ∧
        z.2.2.1 i * P.toCompactMPEC.compG i z.1 = 0) ∧
      (∀ i, 0 ≤ z.2.2.2.1 i ∧ 0 ≤ P.toCompactMPEC.compH i z.1 ∧
        z.2.2.2.1 i * P.toCompactMPEC.compH i z.1 = 0) ∧
      (∀ i, 0 ≤ z.2.2.2.2.1 i ∧ 0 ≤ z.2.2.2.2.2 i ∧ z.2.2.2.2.1 i * z.2.2.2.2.2 i = 0) := by
  rw [kktSystemF_def]
  constructor
  · rintro ⟨_, hF⟩
    have h1 := congrArg Prod.fst hF
    have h2 := fun i ↦ congrFun (congrArg (fun y ↦ y.2.1) hF) i
    have h3 := fun j ↦ congrFun (congrArg (fun y ↦ y.2.2.1) hF) j
    have h4 := fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.2.1) hF) i
    have h5 := fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.2.2.1) hF) i
    have h6 := fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.2.2.2) hF) i
    exact ⟨h1, fun i ↦ by dsimp at h2; linarith [h2 i],
      fun j ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h3 j),
      fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h4 i),
      fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h5 i),
      fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h6 i)⟩
  · rintro ⟨hgrad, hu, hg, hG, hH, hGH⟩
    refine ⟨⟨fun j ↦ (hg j).1, fun i ↦ (hG i).1, fun i ↦ (hH i).1, fun i ↦ (hGH i).1,
      fun i ↦ (hGH i).2.1, fun j ↦ (hg j).2.1, fun i ↦ (hG i).2.1, fun i ↦ (hH i).2.1⟩, ?_⟩
    refine Prod.ext hgrad (Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun j ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hg j))
        (Prod.ext (funext fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hG i))
          (Prod.ext (funext fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hH i))
            (funext fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hGH i))))))
    change z.2.2.2.2.2 i + P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 - τ = 0
    linarith [hu i]

/-- Equivalence between the unslacked KKT system `P.kktMinMap τ w = 0` and the slack-substituted
system `z ∈ P.omegaTilde ∧ P.kktSystemF τ z = 0`. -/
theorem kktSystemF_eq_zero_iff_kktMinMap_eq_zero (P : SVCProblem K n m1 m2) (τ : ℝ)
    (z : KKTVar K n m1 m2) :
    (z ∈ P.omegaTilde ∧ P.kktSystemF τ z = 0) ↔
      P.kktMinMap τ (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1) = 0 ∧
        ∀ i, z.2.2.2.2.2 i = τ - P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 := by
  rw [P.kktSystemF_eq_zero_iff τ z, kktMinMap_def]
  constructor
  · rintro ⟨hgrad, hu, hg, hG, hH, hGH⟩
    refine ⟨Prod.ext hgrad
      (Prod.ext (funext fun j ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hg j))
        (Prod.ext (funext fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hG i))
          (Prod.ext (funext fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hH i))
            (funext fun i ↦ ?_)))), hu⟩
    change min (z.2.2.2.2.1 i) (τ - P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1) = 0
    rw [← hu i]
    exact min_eq_zero_iff_nonneg_mul_eq_zero.mpr (hGH i)
  · rintro ⟨hK, hu⟩
    have h1 := congrArg Prod.fst hK
    have h2 := fun j ↦ congrFun (congrArg (fun y ↦ y.2.1) hK) j
    have h3 := fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.1) hK) i
    have h4 := fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.2.1) hK) i
    have h5 : ∀ i, min (z.2.2.2.2.1 i) (z.2.2.2.2.2 i) = 0 := fun i ↦ by
      have h : min (z.2.2.2.2.1 i)
          (τ - P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1) = 0 :=
        congrFun (congrArg (fun y ↦ y.2.2.2.2) hK) i
      rwa [← hu i] at h
    exact ⟨h1, hu,
      fun j ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h2 j),
      fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h3 i),
      fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h4 i),
      fun i ↦ min_eq_zero_iff_nonneg_mul_eq_zero.mp (h5 i)⟩

end SVCProblem

end KKTSystem

/-! ### 2. Smooth Quadratic Selection Pieces `F_τ^p` -/

section SelectionPieces

/-- Boolean branch-selection mask across the four `min` blocks of `F_τ`, where `false` selects the
multiplier branch (`λ^g, λ^G, λ^H, λ^{GH}`) and `true` selects the primal/slack branch
(`g(v), G(v), H(v), u`). -/
abbrev SelectionMask (K n m1 m2 : ℕ) : Type :=
  (MPECIneqIdx n → Bool) × (MPECCompIdx K n m1 m2 → Bool) ×
    (MPECCompIdx K n m1 m2 → Bool) × (MPECCompIdx K n m1 m2 → Bool)

/-- The total number of selection masks equals `2 ^ (2 * nBar n + 3 * mBar K n m1 m2)`. -/
theorem card_selectionMask (K n m1 m2 : ℕ) :
    Fintype.card (SelectionMask K n m1 m2) = 2 ^ (2 * nBar n + 3 * mBar K n m1 m2) := by
  simp only [SelectionMask, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    card_mpecIneqIdx, card_mpecCompIdx]
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1; ring

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Smooth quadratic selection piece `F_τ^p` associated with mask `p : SelectionMask K n m1 m2`. -/
noncomputable def kktSelectionPiece (P : SVCProblem K n m1 m2) (τ : ℝ)
    (p : SelectionMask K n m1 m2) (z : KKTVar K n m1 m2) : KKTCodomain K n m1 m2 :=
  (P.gradVLagrangian z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1,
   fun i ↦ z.2.2.2.2.2 i + P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 - τ,
   fun j ↦ if p.1 j then P.toCompactMPEC.ineqCon j z.1 else z.2.1 j,
   fun i ↦ if p.2.1 i then P.toCompactMPEC.compG i z.1 else z.2.2.1 i,
   fun i ↦ if p.2.2.1 i then P.toCompactMPEC.compH i z.1 else z.2.2.2.1 i,
   fun i ↦ if p.2.2.2 i then z.2.2.2.2.2 i else z.2.2.2.2.1 i)

lemma kktSelectionPiece_def (P : SVCProblem K n m1 m2) (τ : ℝ) (p : SelectionMask K n m1 m2)
    (z : KKTVar K n m1 m2) :
    P.kktSelectionPiece τ p z =
      (P.gradVLagrangian z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1,
       fun i ↦ z.2.2.2.2.2 i + P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 - τ,
       fun j ↦ if p.1 j then P.toCompactMPEC.ineqCon j z.1 else z.2.1 j,
       fun i ↦ if p.2.1 i then P.toCompactMPEC.compG i z.1 else z.2.2.1 i,
       fun i ↦ if p.2.2.1 i then P.toCompactMPEC.compH i z.1 else z.2.2.2.1 i,
       fun i ↦ if p.2.2.2 i then z.2.2.2.2.2 i else z.2.2.2.2.1 i) := rfl

private lemma contDiff_dotProduct_fst (r : MPECVar K n m1 m2) (c : ℝ) :
    ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ r ⬝ᵥ z.1 + c) :=
  ((dotDual r).contDiff.comp contDiff_fst).add contDiff_const

private lemma contDiff_mulVec_transpose {α : Type} [Fintype α]
    (A : Matrix α (MPECVarIdx K n m1 m2) ℝ) (proj : KKTVar K n m1 m2 → α → ℝ)
    (hproj : ContDiff ℝ ⊤ proj) :
    ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ Aᵀ *ᵥ proj z) := by
  rw [contDiff_pi]
  intro c
  change ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ ∑ k : α, A k c * proj z k)
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_pi.mp hproj k)

/-- Every quadratic selection piece `P.kktSelectionPiece τ p` is `C^∞` smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_kktSelectionPiece (P : SVCProblem K n m1 m2) (τ : ℝ)
    (p : SelectionMask K n m1 m2) :
    ContDiff ℝ ⊤ (P.kktSelectionPiece τ p) := by
  have h_lamG : ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have h_lamGc : ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h_lamHc : ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ z.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have h_lamGH : ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ z.2.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have h_u : ContDiff ℝ ⊤ (fun z : KKTVar K n m1 m2 ↦ z.2.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have h_ineq : ∀ j, ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦ P.toCompactMPEC.ineqCon j z.1) := fun j ↦ by
    rw [toCompactMPEC_ineqCon_def]
    exact contDiff_dotProduct_fst (compactMatR K n m1 m2 j) (P.compactVecB j)
  have h_G : ∀ i, ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦ P.toCompactMPEC.compG i z.1) := fun i ↦ by
    rw [toCompactMPEC_compG_def]
    exact contDiff_dotProduct_fst (P.compactMatP i) (compactVecA K n m1 m2 i)
  have h_H : ∀ i, ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦ P.toCompactMPEC.compH i z.1) := fun i ↦ by
    rw [toCompactMPEC_compH_def]
    exact (dotDual (compactMatQ K n m1 m2 i)).contDiff.comp contDiff_fst
  have h_prod : ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦
        ∑ i : MPECCompIdx K n m1 m2,
          z.2.2.2.2.1 i • (P.toCompactMPEC.compH i z.1 • P.compactMatP i +
            P.toCompactMPEC.compG i z.1 • compactMatQ K n m1 m2 i)) := by
    rw [contDiff_pi]; intro c
    have hsum : (fun z : KKTVar K n m1 m2 ↦
        (∑ i : MPECCompIdx K n m1 m2,
          z.2.2.2.2.1 i • (P.toCompactMPEC.compH i z.1 • P.compactMatP i +
            P.toCompactMPEC.compG i z.1 • compactMatQ K n m1 m2 i)) c) =
        fun z ↦ ∑ i : MPECCompIdx K n m1 m2,
          z.2.2.2.2.1 i * (P.toCompactMPEC.compH i z.1 * P.compactMatP i c +
            P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c) := by
      ext z
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    exact ContDiff.sum fun i _ ↦ (contDiff_pi.mp h_lamGH i).mul
      (((h_H i).mul contDiff_const).add ((h_G i).mul contDiff_const))
  have h_grad : ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦
        P.gradVLagrangian z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1) :=
    (((contDiff_const.sub (contDiff_mulVec_transpose _ _ h_lamG)).sub
      (contDiff_mulVec_transpose _ _ h_lamGc)).sub
      (contDiff_mulVec_transpose _ _ h_lamHc)).add h_prod
  have h_slack : ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦
        fun i ↦ z.2.2.2.2.2 i + P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 - τ) :=
    contDiff_pi.mpr fun i ↦
      ((contDiff_pi.mp h_u i).add ((h_G i).mul (h_H i))).sub contDiff_const
  have h_sel1 : ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦
        fun j ↦ if p.1 j then P.toCompactMPEC.ineqCon j z.1 else z.2.1 j) :=
    contDiff_pi.mpr fun j ↦ by cases p.1 j <;> [exact contDiff_pi.mp h_lamG j; exact h_ineq j]
  have h_sel2 : ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦
        fun i ↦ if p.2.1 i then P.toCompactMPEC.compG i z.1 else z.2.2.1 i) :=
    contDiff_pi.mpr fun i ↦ by cases p.2.1 i <;> [exact contDiff_pi.mp h_lamGc i; exact h_G i]
  have h_sel3 : ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦
        fun i ↦ if p.2.2.1 i then P.toCompactMPEC.compH i z.1 else z.2.2.2.1 i) :=
    contDiff_pi.mpr fun i ↦ by cases p.2.2.1 i <;> [exact contDiff_pi.mp h_lamHc i; exact h_H i]
  have h_sel4 : ContDiff ℝ ⊤
      (fun z : KKTVar K n m1 m2 ↦
        fun i ↦ if p.2.2.2 i then z.2.2.2.2.2 i else z.2.2.2.2.1 i) :=
    contDiff_pi.mpr fun i ↦ by
      cases p.2.2.2 i <;> [exact contDiff_pi.mp h_lamGH i; exact contDiff_pi.mp h_u i]
  exact h_grad.prodMk (h_slack.prodMk (h_sel1.prodMk (h_sel2.prodMk (h_sel3.prodMk h_sel4))))

private lemma continuous_min_pi {X α : Type} [TopologicalSpace X]
    {f g : X → α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x k ↦ min (f x k) (g x k)) :=
  continuous_pi fun k ↦ (continuous_pi_iff.mp hf k).min (continuous_pi_iff.mp hg k)

/-- The KKT equation map `P.kktSystemF τ` is continuous everywhere on `KKTVar K n m1 m2`. -/
theorem continuous_kktSystemF (P : SVCProblem K n m1 m2) (τ : ℝ) :
    Continuous (P.kktSystemF τ) := by
  let p0 : SelectionMask K n m1 m2 := (fun _ ↦ false, fun _ ↦ false, fun _ ↦ false, fun _ ↦ false)
  let p1 : SelectionMask K n m1 m2 := (fun _ ↦ true, fun _ ↦ true, fun _ ↦ true, fun _ ↦ true)
  have hc0 := (P.contDiff_kktSelectionPiece τ p0).continuous
  have hc1 := (P.contDiff_kktSelectionPiece τ p1).continuous
  exact hc0.fst.prodMk
    (hc0.snd.fst.prodMk
      ((continuous_min_pi hc0.snd.snd.fst hc1.snd.snd.fst).prodMk
        ((continuous_min_pi hc0.snd.snd.snd.fst hc1.snd.snd.snd.fst).prodMk
          ((continuous_min_pi hc0.snd.snd.snd.snd.fst hc1.snd.snd.snd.snd.fst).prodMk
            (continuous_min_pi hc0.snd.snd.snd.snd.snd hc1.snd.snd.snd.snd.snd)))))

private lemma cond_eq_min_iff (b : Bool) (x y : ℝ) :
    min x y = (if b then y else x) ↔ (b = true → y ≤ x) ∧ (b = false → x ≤ y) := by
  cases b <;> simp

/-- Coordinatewise characterization of active selection masks `p ∈ activeSelection` at `z`. -/
theorem mem_activeSelection_kktSystemF_iff (P : SVCProblem K n m1 m2) (τ : ℝ)
    (p : SelectionMask K n m1 m2) (z : KKTVar K n m1 m2) :
    p ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) z ↔
      (∀ j, (p.1 j = true → P.toCompactMPEC.ineqCon j z.1 ≤ z.2.1 j) ∧
        (p.1 j = false → z.2.1 j ≤ P.toCompactMPEC.ineqCon j z.1)) ∧
      (∀ i, (p.2.1 i = true → P.toCompactMPEC.compG i z.1 ≤ z.2.2.1 i) ∧
        (p.2.1 i = false → z.2.2.1 i ≤ P.toCompactMPEC.compG i z.1)) ∧
      (∀ i, (p.2.2.1 i = true → P.toCompactMPEC.compH i z.1 ≤ z.2.2.2.1 i) ∧
        (p.2.2.1 i = false → z.2.2.2.1 i ≤ P.toCompactMPEC.compH i z.1)) ∧
      (∀ i, (p.2.2.2 i = true → z.2.2.2.2.2 i ≤ z.2.2.2.2.1 i) ∧
        (p.2.2.2 i = false → z.2.2.2.2.1 i ≤ z.2.2.2.2.2 i)) := by
  simp only [mem_activeSelection_iff, kktSystemF_def, kktSelectionPiece_def, Prod.mk.injEq,
    true_and, funext_iff]
  simp_rw [cond_eq_min_iff]

/-- At every point `z : KKTVar K n m1 m2`, at least one quadratic piece `F_τ^p` is active. -/
theorem exists_activeSelection_kktSystemF (P : SVCProblem K n m1 m2) (τ : ℝ)
    (z : KKTVar K n m1 m2) :
    ∃ p : SelectionMask K n m1 m2,
      p ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) z := by
  classical
  refine ⟨(fun j ↦ decide (P.toCompactMPEC.ineqCon j z.1 ≤ z.2.1 j),
    fun i ↦ decide (P.toCompactMPEC.compG i z.1 ≤ z.2.2.1 i),
    fun i ↦ decide (P.toCompactMPEC.compH i z.1 ≤ z.2.2.2.1 i),
    fun i ↦ decide (z.2.2.2.2.2 i ≤ z.2.2.2.2.1 i)), ?_⟩
  rw [P.mem_activeSelection_kktSystemF_iff]
  exact ⟨fun j ↦ ⟨of_decide_eq_true, fun h ↦ le_of_not_ge (of_decide_eq_false h)⟩,
    fun i ↦ ⟨of_decide_eq_true, fun h ↦ le_of_not_ge (of_decide_eq_false h)⟩,
    fun i ↦ ⟨of_decide_eq_true, fun h ↦ le_of_not_ge (of_decide_eq_false h)⟩,
    fun i ↦ ⟨of_decide_eq_true, fun h ↦ le_of_not_ge (of_decide_eq_false h)⟩⟩

end SVCProblem

end SelectionPieces

end Papers.arxiv_2312_10848
