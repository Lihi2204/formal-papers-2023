module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Hengtao He, Shenghui Song, Yonina
   C. Eldar, "Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering
   Targets in Perceptive Mobile Networks", arXiv:2307.04977 (v2),
   https://arxiv.org/abs/2307.04977. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2307_04977.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Power Allocation, SDP Reformulation, FP-WF, and Rayleigh Bounds (`arXiv:2307.04977v2`)

Formalizes Section III-C of Lei Xie, Hengtao He, Shenghui Song, and Yonina C. Eldar,
*Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering Targets in
Perceptive Mobile Networks*, `arXiv:2307.04977v2`: the multi-target transmit power-allocation
subproblem, its convex semidefinite-programming (SDP) reformulation, the Lagrange-multiplier
fixed-point water-filling (FP-WF) analysis, Erratum 4 (the sign discrepancy
in `\label{Lag11diff}` and the missing state-dimension factor `d` in `\label{wffixpoint}`, with
sharp repair), fixed-ratio water-level existence and uniqueness, and the Remark 3 generalized
Rayleigh-quotient eigenvalue sandwich.

All results are proved under standard Lean axioms.

## Main declarations

- `powerAllocObj`, `convexOn_powerAllocObj`, `sdpFeasible`, `log_det_le_of_sub_posSemidef`,
  `prob0p_equiv_prob0pasdp`: power-allocation objective, convexity on `{p | ∀ q, 0 ≤ p q}`, SDP
  feasible set, Loewner log-det monotonicity, and exact equivalence between `\label{prob0p}` and
  `\label{prob0pasdp}`.
- `paLagrangian`, `hasDerivAt_paLagrangian`, `dim_trace_identity`, `wffixpoint_repaired_iff`,
  `wffixpoint_dim_one_iff`, `wffixpoint_fin_one_iff`, `wffixpoint_false_dim_four`: FP-WF
  Lagrangian derivative (exposing the sign discrepancy at `main.tex:1300`), trace-dimension
  identity `tr(J⁻¹ J_P) + p tr(J⁻¹ Σ̃) = d`, sharp repaired fixed-point equation, 1D reduction
  (`main.tex:1312`), and the 4D NCV counterexample refuting `\label{wffixpoint}`
  (`main.tex:1307`).
- `waterfillingUpdate`, `waterLevelSum`, `existsUnique_waterLevel_of_fixedRatio`,
  `not_existsUnique_waterLevel_of_eq_budget`: water-filling operator, monotonicity, strict-budget
  water-level existence and uniqueness, and boundary non-uniqueness when `Q * P_min = P_T`.
- `eigenvalue_inv_mul_iff_eigenvalue_conj`, `remark3_rayleigh_ratio_sandwich`,
  `rayleigh_ratio_nonneg_of_posSemidef`: Remark 3 spectrum similarity between `Σ̃⁻¹ J_P` and
  `Σ̃^{-1/2} J_P Σ̃^{-1/2}`, generalized Rayleigh-quotient sandwich
  `λ_min(Σ̃⁻¹ J_P) ≤ tr(J⁻¹ J_P) / tr(J⁻¹ Σ̃) ≤ λ_max(Σ̃⁻¹ J_P)`, and nonnegativity for `J_P ⪰ 0`.

## Source correspondence

Compiled `main.tex` (`arXiv:2307.04977v2`, Section III-C):
- `main.tex:1264-1280`: `\label{prob0p}` and SDP reformulation `\label{prob0pasdp}`.
- `main.tex:1286-1328`: Lagrangian `\label{Lag11}`, derivative `\label{Lag11diff}`, fixed-point
  equation `\label{wffixpoint}`, 1D reduction, and iterative water-filling update.
- `main.tex:1356-1369`: Remark 3 generalized Rayleigh-quotient eigenvalue bounds.

## Formalization Notes

- **Erratum 4a (`main.tex:1300`)**: For `\label{Lag11}` written as
  `∑ F_pa(p_q) + λ_pa (P_T - ∑ p_q)` with `F_pa(p_q) = -log det(J_P + p_q Σ̃_q)`, the partial
  derivative w.r.t. `p_q` is `-tr((J_P + p_q Σ̃_q)⁻¹ Σ̃_q) - λ_pa` (`hasDerivAt_paLagrangian`),
  whereas `main.tex:1300` flips both signs to `+tr(...) - λ_pa` (which corresponds to `+ λ_pa
  (∑ p_q - P_T)` up to an overall minus sign).
- **Erratum 4b (`main.tex:1307`)**: Setting `tr((J_P + p_q Σ̃_q)⁻¹ Σ̃_q) =
  λ_pa` yields `p_q = d / λ_pa - tr(J⁻¹ J_P) / tr(J⁻¹ Σ̃_q)`, where `d = Fintype.card δ`
  (`wffixpoint_repaired_iff`). `main.tex:1307` omits the state-dimension factor `d` (which equals
  `4` in the paper's 4D NCV model), making the stated identity false for `d = 4`
  (`wffixpoint_false_dim_four`).
-/

public section

namespace Papers.arxiv_2307_04977

open scoped BigOperators Matrix

/-! ### Convex Power Allocation and SDP Equivalence (`main.tex:1264-1280`) -/

section ConvexPowerAllocation

variable {Q : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- Multi-target transmit power allocation objective `∑ q, -log det(J_{P,q} + p_q Σ̃_q)`
matching `\label{prob0p}` (`main.tex:1264-1271`). -/
noncomputable def powerAllocObj (JP sigmaTilde : Fin Q → Matrix d d ℝ) (p : Fin Q → ℝ) : ℝ :=
  ∑ q : Fin Q, -Real.log (JP q + p q • sigmaTilde q).det

lemma powerAllocObj_def (JP sigmaTilde : Fin Q → Matrix d d ℝ) (p : Fin Q → ℝ) :
    powerAllocObj JP sigmaTilde p = ∑ q : Fin Q, -Real.log (JP q + p q • sigmaTilde q).det := by
  rw [powerAllocObj]

/-- Connection between `powerAllocObj` and `problem0Obj` from `SystemModel.lean` when
`Σ̃_q = ∑ n, u_{q,n} M̄_{q,n}`. -/
theorem powerAllocObj_eq_problem0Obj {N : ℕ} (JP : Fin Q → Matrix d d ℝ)
    (Mbar : Fin Q → Fin N → Matrix d d ℝ) (p : Fin Q → ℝ) (u : Fin Q → Fin N → ℝ) :
    powerAllocObj JP (fun q ↦ ∑ n : Fin N, u q n • Mbar q n) p =
      problem0Obj JP Mbar p u := by
  rw [powerAllocObj_def, problem0Obj_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [log_det_pcrlbMatrix_eq, totalFIM_def, dataFIM_def]

/-- Convexity of `powerAllocObj` on `{p | ∀ q, 0 ≤ p q}` when each `J_{P,q} ≻ 0` and each
`Σ̃_q ⪰ 0` (`main.tex:1272`). -/
theorem convexOn_powerAllocObj {JP sigmaTilde : Fin Q → Matrix d d ℝ}
    (hJP : ∀ q, (JP q).PosDef) (hS : ∀ q, (sigmaTilde q).PosSemidef) :
    ConvexOn ℝ {p : Fin Q → ℝ | ∀ q, 0 ≤ p q} (powerAllocObj JP sigmaTilde) := by
  refine ⟨fun p hp r hr a b ha hb hab q ↦
    add_nonneg (mul_nonneg ha (hp q)) (mul_nonneg hb (hr q)), ?_⟩
  intro p hp r hr a b ha hb hab
  simp only [powerAllocObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hJp : (JP q + p q • sigmaTilde q).PosDef := (hJP q).add_posSemidef ((hS q).smul (hp q))
  have hJr : (JP q + r q • sigmaTilde q).PosDef := (hJP q).add_posSemidef ((hS q).smul (hr q))
  have hcomb : JP q + (a • p + b • r) q • sigmaTilde q =
      a • (JP q + p q • sigmaTilde q) + b • (JP q + r q • sigmaTilde q) := by
    ext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
    have hcoeff : a * JP q i j + b * JP q i j = JP q i j := by rw [← add_mul, hab, one_mul]
    nlinarith
  rw [hcomb]
  exact Matrix.neg_log_det_convex_combination_le hJp hJr ha hb hab

/-- Convexity of `powerAllocObj` on `powerSimplexSet Q Pmin PT` when `0 ≤ Pmin`. -/
theorem convexOn_powerAllocObj_powerSimplexSet {Pmin PT : ℝ} (hPmin : 0 ≤ Pmin)
    {JP sigmaTilde : Fin Q → Matrix d d ℝ} (hJP : ∀ q, (JP q).PosDef)
    (hS : ∀ q, (sigmaTilde q).PosSemidef) :
    ConvexOn ℝ (powerSimplexSet Q Pmin PT) (powerAllocObj JP sigmaTilde) :=
  (convexOn_powerAllocObj hJP hS).subset
    (fun _ hp q ↦ hPmin.trans ((mem_powerSimplexSet_iff.mp hp).2 q))
    (convex_powerSimplexSet Q Pmin PT)

omit [Fintype d] [DecidableEq d] in
/-- Feasible set of the SDP reformulation `\label{prob0pasdp}` (`main.tex:1273-1280`).
Positivity `(Qmat q).PosDef` encodes the implicit domain of `log det Q_q`. -/
def sdpFeasible (Pmin PT : ℝ) (JP sigmaTilde : Fin Q → Matrix d d ℝ) :
    Set ((Fin Q → ℝ) × (Fin Q → Matrix d d ℝ)) :=
  {x | x.1 ∈ powerSimplexSet Q Pmin PT ∧ (∀ q, (x.2 q).PosDef) ∧
    ∀ q, (JP q + x.1 q • sigmaTilde q - x.2 q).PosSemidef}

omit [Fintype d] [DecidableEq d] in
lemma sdpFeasible_def (Pmin PT : ℝ) (JP sigmaTilde : Fin Q → Matrix d d ℝ) :
    sdpFeasible Pmin PT JP sigmaTilde =
      {x | x.1 ∈ powerSimplexSet Q Pmin PT ∧ (∀ q, (x.2 q).PosDef) ∧
        ∀ q, (JP q + x.1 q • sigmaTilde q - x.2 q).PosSemidef} := by
  rw [sdpFeasible]

omit [Fintype d] [DecidableEq d] in
@[simp]
lemma mem_sdpFeasible_iff {Pmin PT : ℝ} {JP sigmaTilde : Fin Q → Matrix d d ℝ}
    {p : Fin Q → ℝ} {Qmat : Fin Q → Matrix d d ℝ} :
    (p, Qmat) ∈ sdpFeasible Pmin PT JP sigmaTilde ↔
      p ∈ powerSimplexSet Q Pmin PT ∧ (∀ q, (Qmat q).PosDef) ∧
        ∀ q, (JP q + p q • sigmaTilde q - Qmat q).PosSemidef := by
  rw [sdpFeasible_def]; rfl

open scoped MatrixOrder in
private lemma det_le_of_sub_posSemidef {A B : Matrix d d ℝ} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) : A.det ≤ B.det :=
  hA.posSemidef.det_le_det (Matrix.le_iff.mpr hAB)

/-- Monotonicity of `log det` under the Loewner order (`B - A ⪰ 0` with `A ≻ 0`). -/
theorem log_det_le_of_sub_posSemidef {A B : Matrix d d ℝ} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) : Real.log A.det ≤ Real.log B.det :=
  Real.log_le_log hA.det_pos (det_le_of_sub_posSemidef hA hAB)

/-- Equivalence of `\label{prob0p}` and the SDP reformulation `\label{prob0pasdp}`
(`main.tex:1264-1280`): every SDP-feasible `(p, Qmat)` satisfies
`∑ q, log det Q_q ≤ -powerAllocObj JP sigmaTilde p`, with equality attained at
`Q_q = J_{P,q} + p_q Σ̃_q`. -/
theorem prob0p_equiv_prob0pasdp {Pmin PT : ℝ} (hPmin : 0 ≤ Pmin)
    {JP sigmaTilde : Fin Q → Matrix d d ℝ} (hJP : ∀ q, (JP q).PosDef)
    (hS : ∀ q, (sigmaTilde q).PosSemidef) :
    (∀ p Qmat, (p, Qmat) ∈ sdpFeasible Pmin PT JP sigmaTilde →
      ∑ q : Fin Q, Real.log (Qmat q).det ≤ -powerAllocObj JP sigmaTilde p) ∧
    (∀ p ∈ powerSimplexSet Q Pmin PT,
      (p, fun q ↦ JP q + p q • sigmaTilde q) ∈ sdpFeasible Pmin PT JP sigmaTilde ∧
      ∑ q : Fin Q, Real.log (JP q + p q • sigmaTilde q).det =
        -powerAllocObj JP sigmaTilde p) := by
  refine ⟨fun p Qmat hmem ↦ ?_, fun p hp ↦ ?_⟩
  · rcases mem_sdpFeasible_iff.mp hmem with ⟨_, hQpd, hQle⟩
    rw [powerAllocObj_def, Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_le_sum fun q _ ↦ log_det_le_of_sub_posSemidef (hQpd q) (hQle q)
  · have hJpd : ∀ q, (JP q + p q • sigmaTilde q).PosDef := fun q ↦
      (hJP q).add_posSemidef ((hS q).smul (hPmin.trans ((mem_powerSimplexSet_iff.mp hp).2 q)))
    refine ⟨mem_sdpFeasible_iff.mpr ⟨hp, hJpd, fun q ↦ ?_⟩, ?_⟩
    · rw [sub_self]
      exact Matrix.PosSemidef.zero
    · rw [powerAllocObj_def, Finset.sum_neg_distrib, neg_neg]

/-- Global minimizers of `\label{prob0p}` correspond exactly to global maximizers of
`\label{prob0pasdp}` with `Q_q = J_{P,q} + p_q Σ̃_q`. -/
theorem isMinOn_powerAllocObj_iff_isMaxOn_sdp {Pmin PT : ℝ} (hPmin : 0 ≤ Pmin)
    {JP sigmaTilde : Fin Q → Matrix d d ℝ} (hJP : ∀ q, (JP q).PosDef)
    (hS : ∀ q, (sigmaTilde q).PosSemidef) {pStar : Fin Q → ℝ}
    (hpStar : pStar ∈ powerSimplexSet Q Pmin PT) :
    IsMinOn (powerAllocObj JP sigmaTilde) (powerSimplexSet Q Pmin PT) pStar ↔
      IsMaxOn (fun x : (Fin Q → ℝ) × (Fin Q → Matrix d d ℝ) ↦ ∑ q, Real.log (x.2 q).det)
        (sdpFeasible Pmin PT JP sigmaTilde)
        (pStar, fun q ↦ JP q + pStar q • sigmaTilde q) := by
  obtain ⟨hdom, hatt⟩ := prob0p_equiv_prob0pasdp hPmin hJP hS
  have heqStar := (hatt pStar hpStar).2
  constructor
  · intro hmin ⟨p, Qmat⟩ hmem
    have hp : p ∈ powerSimplexSet Q Pmin PT := (mem_sdpFeasible_iff.mp hmem).1
    have hle1 : ∑ q, Real.log (Qmat q).det ≤ -powerAllocObj JP sigmaTilde p := hdom p Qmat hmem
    have hle2 : powerAllocObj JP sigmaTilde pStar ≤ powerAllocObj JP sigmaTilde p := hmin hp
    change ∑ q, Real.log (Qmat q).det ≤ ∑ q, Real.log (JP q + pStar q • sigmaTilde q).det
    linarith
  · intro hmax p hp
    have hmem_p := (hatt p hp).1
    have heq_p := (hatt p hp).2
    have hle : ∑ q, Real.log (JP q + p q • sigmaTilde q).det ≤
        ∑ q, Real.log (JP q + pStar q • sigmaTilde q).det := hmax hmem_p
    change powerAllocObj JP sigmaTilde pStar ≤ powerAllocObj JP sigmaTilde p
    linarith

end ConvexPowerAllocation

/-! ### FP-WF Lagrangian, Erratum 4, and Fixed-Ratio Water-Filling (`main.tex:1286-1328`) -/

section FPWFAndErratum4

variable {Q : ℕ} {δ : Type*} [Fintype δ] [DecidableEq δ]

/-- Power-allocation Lagrangian `ℒ_pa(p) = ∑_q F_pa(p_q) + λ_pa (P_T - ∑_q p_q)` from
`\label{Lag11}` (`main.tex:1286-1290`). -/
noncomputable def paLagrangian (JP sigmaTilde : Fin Q → Matrix δ δ ℝ) (PT lamPa : ℝ)
    (p : Fin Q → ℝ) : ℝ :=
  powerAllocObj JP sigmaTilde p + lamPa * (PT - ∑ q : Fin Q, p q)

lemma paLagrangian_def (JP sigmaTilde : Fin Q → Matrix δ δ ℝ) (PT lamPa : ℝ)
    (p : Fin Q → ℝ) :
    paLagrangian JP sigmaTilde PT lamPa p =
      powerAllocObj JP sigmaTilde p + lamPa * (PT - ∑ q : Fin Q, p q) := by
  rw [paLagrangian]

private lemma sum_update_eq {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (q₀ : α)
    (t : ℝ) : ∑ q : α, Function.update p q₀ t q = (∑ q ∈ Finset.univ.erase q₀, p q) + t := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update p q₀ t) (Finset.mem_univ q₀),
    Function.update_self, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun q hq ↦ Function.update_of_ne (Finset.ne_of_mem_erase hq) t p

/-- Exact partial derivative of `\label{Lag11}` w.r.t. `p_{q₀}` (`main.tex:1297-1300`):
`∂ℒ_pa / ∂p_{q₀} = -tr((J_{P,q₀} + p_{q₀} Σ̃_{q₀})⁻¹ Σ̃_{q₀}) - λ_pa`.
Compared to `main.tex:1300` (`+tr(...) - λ_pa`), both signs are opposite (Erratum 4a). -/
theorem hasDerivAt_paLagrangian (JP sigmaTilde : Fin Q → Matrix δ δ ℝ) (PT lamPa : ℝ)
    (p : Fin Q → ℝ) (q₀ : Fin Q) (hpd : (JP q₀ + p q₀ • sigmaTilde q₀).PosDef) :
    HasDerivAt (fun t : ℝ ↦ paLagrangian JP sigmaTilde PT lamPa (Function.update p q₀ t))
      (-((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace - lamPa) (p q₀) := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (JP q₀ + t • sigmaTilde q₀).det)
      (((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace) (p q₀) :=
    Matrix.hasDerivAt_log_det_add_smul_at hpd
  have hterm : ∀ q : Fin Q, HasDerivAt
      (fun t : ℝ ↦ -Real.log (JP q + Function.update p q₀ t q • sigmaTilde q).det)
      (if q = q₀ then -((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace else 0)
      (p q₀) := by
    intro q
    by_cases hq : q = q₀
    · subst hq
      simp only [Function.update_self, ↓reduceIte]
      exact hlog.neg
    · simp only [Function.update_of_ne hq, hq, ↓reduceIte]
      exact hasDerivAt_const (p q₀) _
  have hsumObj : HasDerivAt (fun t : ℝ ↦ powerAllocObj JP sigmaTilde (Function.update p q₀ t))
      (-((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace) (p q₀) := by
    have hsum := HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) ↦ hterm q
    simpa only [powerAllocObj_def, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hsum
  have hsum_upd : HasDerivAt (fun t : ℝ ↦ ∑ q : Fin Q, Function.update p q₀ t q) 1 (p q₀) := by
    have heq : (fun t : ℝ ↦ ∑ q : Fin Q, Function.update p q₀ t q) =
        fun t : ℝ ↦ (∑ q ∈ Finset.univ.erase q₀, p q) + t := by
      funext t; exact sum_update_eq p q₀ t
    rw [heq]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (p q₀) := hasDerivAt_id (p q₀)
    simpa only using hid.const_add (∑ q ∈ Finset.univ.erase q₀, p q)
  have hlin : HasDerivAt (fun t : ℝ ↦ lamPa * (PT - ∑ q : Fin Q, Function.update p q₀ t q))
      (-lamPa) (p q₀) := by
    have hsub := (hasDerivAt_const (p q₀) PT).fun_sub hsum_upd
    simpa only [zero_sub, mul_neg, mul_one] using hsub.const_mul lamPa
  simp only [paLagrangian_def, sub_eq_add_neg]
  exact hsumObj.fun_add hlin

/-- Sign discrepancy witness for `\label{Lag11diff}` (`main.tex:1300`): at any stationary point
`tr((J_{P,q₀} + p_{q₀} Σ̃_{q₀})⁻¹ Σ̃_{q₀}) = λ_pa` with `0 < λ_pa`, the paper's stated formula
gives `0` whereas the true partial derivative of `\label{Lag11}` equals `-2 λ_pa ≠ 0`. -/
theorem paLagrangian_sign_discrepancy {JP sigmaTilde : Fin Q → Matrix δ δ ℝ} {lamPa : ℝ}
    {p : Fin Q → ℝ} {q₀ : Fin Q} (hlam : 0 < lamPa)
    (hstat : ((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace = lamPa) :
    ((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace - lamPa = 0 ∧
      (-((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace - lamPa = -2 * lamPa ∧
       -((JP q₀ + p q₀ • sigmaTilde q₀)⁻¹ * sigmaTilde q₀).trace - lamPa ≠ 0) := by
  refine ⟨sub_eq_zero.mpr hstat, ?_, ?_⟩ <;> linarith

/-- Dimension-trace identity: for any invertible `J = J_P + p Σ̃` on `δ`,
`tr(J⁻¹ J_P) + p · tr(J⁻¹ Σ̃) = |δ|`. -/
theorem dim_trace_identity {JP sigmaTilde : Matrix δ δ ℝ} {p : ℝ}
    (hJ : IsUnit (JP + p • sigmaTilde)) :
    ((JP + p • sigmaTilde)⁻¹ * JP).trace + p * ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace =
      (Fintype.card δ : ℝ) := by
  set J := JP + p • sigmaTilde
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hmat : J⁻¹ * JP + p • (J⁻¹ * sigmaTilde) = 1 := by
    calc J⁻¹ * JP + p • (J⁻¹ * sigmaTilde)
        = J⁻¹ * (JP + p • sigmaTilde) := by rw [Matrix.mul_add, Matrix.mul_smul]
      _ = J⁻¹ * J := rfl
      _ = 1 := Matrix.nonsing_inv_mul J hdet
  have htr := congrArg Matrix.trace hmat
  simpa only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one] using htr

/-- For nonempty `δ` and positive-definite `A, B`, `tr(A⁻¹ B) > 0`. -/
theorem trace_inv_mul_pos_of_posDef [Nonempty δ] {A B : Matrix δ δ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : 0 < (A⁻¹ * B).trace := by
  set R := Matrix.posSemidefRpow (1 / 2 : ℝ) B
  have hRpd : R.PosDef := Matrix.posSemidefRpow_posDef hB (1 / 2 : ℝ)
  have hRsymm : Rᵀ = R := (Matrix.isSymm_posSemidefRpow (1 / 2 : ℝ) B).eq
  have hRR : R * R = B := by
    dsimp only [R]
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hB.posSemidef (1 / 2 : ℝ) (1 / 2 : ℝ),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hB.isHermitian]
  have htr : (A⁻¹ * B).trace = (R * A⁻¹ * R).trace := by
    calc (A⁻¹ * B).trace = (A⁻¹ * (R * R)).trace := by rw [hRR]
      _ = ((A⁻¹ * R) * R).trace := by rw [Matrix.mul_assoc]
      _ = (R * (A⁻¹ * R)).trace := Matrix.trace_mul_comm (A⁻¹ * R) R
      _ = (R * A⁻¹ * R).trace := by rw [Matrix.mul_assoc]
  have hRAR : (R * A⁻¹ * R).PosDef := by
    have hinj : Function.Injective (fun v : δ → ℝ ↦ v ᵥ* R) :=
      Matrix.vecMul_injective_of_isUnit hRpd.isUnit
    have hpd := hA.inv.mul_mul_conjTranspose_same hinj
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hRsymm] using hpd
  rw [htr, Matrix.trace]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hsingle : (Pi.single i (1 : ℝ) : δ → ℝ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i
    simp at h1
  have hdiag : (R * A⁻¹ * R) i i =
      (Pi.single i (1 : ℝ) : δ → ℝ) ⬝ᵥ (R * A⁻¹ * R) *ᵥ Pi.single i 1 := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [Matrix.diag_apply, hdiag]
  exact hRAR.dotProduct_mulVec_pos hsingle

/-- Sharp repair of `\label{wffixpoint}` (`main.tex:1307`): whenever `J = J_P + p Σ̃` is
invertible, `λ_pa ≠ 0`, and `tr(J⁻¹ Σ̃) ≠ 0`, KKT stationarity `tr(J⁻¹ Σ̃) = λ_pa` is equivalent
to `p = |δ| / λ_pa - tr(J⁻¹ J_P) / tr(J⁻¹ Σ̃)` (which has a factor `d = |δ|` missing at
`main.tex:1307`). -/
theorem wffixpoint_repaired_iff {JP sigmaTilde : Matrix δ δ ℝ} {p lamPa : ℝ}
    (hJ : IsUnit (JP + p • sigmaTilde)) (hlam : lamPa ≠ 0)
    (htr : ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace ≠ 0) :
    ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace = lamPa ↔
      p = (Fintype.card δ : ℝ) / lamPa -
        ((JP + p • sigmaTilde)⁻¹ * JP).trace /
          ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace := by
  have hid := dim_trace_identity hJ
  have hne : Nonempty δ := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact htr (by simp [Matrix.trace])
  have hd : (Fintype.card δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set a := ((JP + p • sigmaTilde)⁻¹ * JP).trace
  set b := ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace
  constructor
  · intro hb
    rw [← hb]
    field_simp [htr]
    linarith
  · intro hp
    have hpb : p * b = (Fintype.card δ : ℝ) * b / lamPa - a := by
      rw [hp]
      field_simp [hlam, htr]
    have hd_eq : (Fintype.card δ : ℝ) = (Fintype.card δ : ℝ) * b / lamPa := by linarith
    have h1 : (1 : ℝ) = b / lamPa := by
      apply mul_left_cancel₀ hd
      simpa only [mul_one, mul_div_assoc] using hd_eq
    simpa only [one_mul] using ((eq_div_iff hlam).mp h1).symm

/-- Positive-definite specialization of `wffixpoint_repaired_iff`. -/
theorem wffixpoint_repaired_iff_of_posDef [Nonempty δ] {JP sigmaTilde : Matrix δ δ ℝ}
    {p lamPa : ℝ} (hJ : (JP + p • sigmaTilde).PosDef) (hS : sigmaTilde.PosDef)
    (hlam : lamPa ≠ 0) :
    ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace = lamPa ↔
      p = (Fintype.card δ : ℝ) / lamPa -
        ((JP + p • sigmaTilde)⁻¹ * JP).trace /
          ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace :=
  wffixpoint_repaired_iff hJ.isUnit hlam (trace_inv_mul_pos_of_posDef hJ hS).ne'

/-- One-dimensional specialization (`main.tex:1312`): when `|δ| = 1`, the repaired fixed-point
equation reduces to `p = 1 / λ_pa - tr(J⁻¹ J_P) / tr(J⁻¹ Σ̃)`. -/
theorem wffixpoint_dim_one_iff {JP sigmaTilde : Matrix δ δ ℝ} {p lamPa : ℝ}
    (hcard : Fintype.card δ = 1) (hJ : IsUnit (JP + p • sigmaTilde)) (hlam : lamPa ≠ 0)
    (htr : ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace ≠ 0) :
    ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace = lamPa ↔
      p = 1 / lamPa - ((JP + p • sigmaTilde)⁻¹ * JP).trace /
        ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace := by
  simpa only [hcard, Nat.cast_one] using wffixpoint_repaired_iff hJ hlam htr

/-- Closed-form 1D fixed-point reduction on `Fin 1` (`main.tex:1312`):
`p = 1 / λ_pa - J_P(0,0) / Σ̃(0,0)`. -/
theorem wffixpoint_fin_one_iff {JP sigmaTilde : Matrix (Fin 1) (Fin 1) ℝ} {p lamPa : ℝ}
    (hJ0 : JP 0 0 + p * sigmaTilde 0 0 ≠ 0) (hS0 : sigmaTilde 0 0 ≠ 0) (hlam : lamPa ≠ 0) :
    ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace = lamPa ↔
      p = 1 / lamPa - JP 0 0 / sigmaTilde 0 0 := by
  have hdet : (JP + p • sigmaTilde).det ≠ 0 := by
    simpa [Matrix.det_fin_one] using hJ0
  have hunit : IsUnit (JP + p • sigmaTilde) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have htrJP : ((JP + p • sigmaTilde)⁻¹ * JP).trace =
      (JP 0 0 + p * sigmaTilde 0 0)⁻¹ * JP 0 0 := by
    simp [Matrix.trace, Matrix.mul_apply]
  have htrS : ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace =
      (JP 0 0 + p * sigmaTilde 0 0)⁻¹ * sigmaTilde 0 0 := by
    simp [Matrix.trace, Matrix.mul_apply]
  have htrS_ne : ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace ≠ 0 := by
    rw [htrS]
    exact mul_ne_zero (inv_ne_zero hJ0) hS0
  rw [wffixpoint_dim_one_iff (Fintype.card_fin 1) hunit hlam htrS_ne, htrJP, htrS]
  have hdiv : ((JP 0 0 + p * sigmaTilde 0 0)⁻¹ * JP 0 0) /
      ((JP 0 0 + p * sigmaTilde 0 0)⁻¹ * sigmaTilde 0 0) = JP 0 0 / sigmaTilde 0 0 :=
    mul_div_mul_left _ _ (inv_ne_zero hJ0)
  rw [hdiv]

/-- **Erratum 4b disproof (`main.tex:1307`)**: in the paper's 4D NCV state
dimension `δ = Fin 2 × Fin 2` (`d = 4`) with `J_P = I₄`, `Σ̃ = I₄`, `p = 1`, `λ_pa = 2`,
KKT stationarity `tr((J_P + p Σ̃)⁻¹ Σ̃) = 2 = λ_pa` holds, whereas `\label{wffixpoint}` evaluates
to `1 / 2 - 2 / 2 = -1 / 2 ≠ 1 = p`. -/
theorem wffixpoint_false_dim_four :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let sigmaTilde : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let p : ℝ := 1
    let lamPa : ℝ := 2
    JP.PosDef ∧ sigmaTilde.PosDef ∧ 0 < p ∧ 0 < lamPa ∧
      ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace = lamPa ∧
      p ≠ 1 / lamPa - ((JP + p • sigmaTilde)⁻¹ * JP).trace /
        ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace := by
  have hJ : (1 + (1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) =
      (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    rw [one_smul, two_smul]
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    norm_num
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, zero_lt_one, by norm_num, ?_, ?_⟩
  · rw [hJ, hinv, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    norm_num
  · rw [hJ, hinv, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    norm_num

/-- Universal negation of `\label{wffixpoint}` (`main.tex:1307`) on `δ = Fin 2 × Fin 2`. -/
theorem not_forall_wffixpoint_dim_four :
    ¬ ∀ (JP sigmaTilde : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (p lamPa : ℝ),
        JP.PosDef → sigmaTilde.PosDef → 0 < p → 0 < lamPa →
        ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace = lamPa →
        p = 1 / lamPa - ((JP + p • sigmaTilde)⁻¹ * JP).trace /
          ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace := by
  intro h
  obtain ⟨hJP, hS, hp, hlam, hstat, hne⟩ := wffixpoint_false_dim_four
  exact hne (h 1 1 1 2 hJP hS hp hlam hstat)

/-- Fixed-ratio water-filling power update `⌊μ_wf - η_q⌋_{P_min} = max P_min (μ_wf - η_q)`
(`main.tex:1323-1327`). -/
def waterfillingUpdate (Pmin : ℝ) (η : Fin Q → ℝ) (μ : ℝ) (q : Fin Q) : ℝ :=
  max Pmin (μ - η q)

lemma waterfillingUpdate_def (Pmin : ℝ) (η : Fin Q → ℝ) (μ : ℝ) :
    waterfillingUpdate Pmin η μ = fun q ↦ max Pmin (μ - η q) := by
  funext q; rw [waterfillingUpdate]

@[simp]
lemma waterfillingUpdate_apply (Pmin : ℝ) (η : Fin Q → ℝ) (μ : ℝ) (q : Fin Q) :
    waterfillingUpdate Pmin η μ q = max Pmin (μ - η q) := by
  rw [waterfillingUpdate]

/-- Total allocated power `∑ q, max P_min (μ - η_q)` as a function of water level `μ`
(`main.tex:1328`). -/
def waterLevelSum (Q : ℕ) (Pmin : ℝ) (η : Fin Q → ℝ) (μ : ℝ) : ℝ :=
  ∑ q : Fin Q, waterfillingUpdate Pmin η μ q

lemma waterLevelSum_def (Q : ℕ) (Pmin : ℝ) (η : Fin Q → ℝ) (μ : ℝ) :
    waterLevelSum Q Pmin η μ = ∑ q : Fin Q, waterfillingUpdate Pmin η μ q := by
  rw [waterLevelSum]

/-- Continuity of `μ ↦ waterLevelSum Q Pmin η μ`. -/
theorem continuous_waterLevelSum (Q : ℕ) (Pmin : ℝ) (η : Fin Q → ℝ) :
    Continuous (waterLevelSum Q Pmin η) := by
  rw [show waterLevelSum Q Pmin η = fun μ ↦ ∑ q : Fin Q, max Pmin (μ - η q) by
    funext μ; simp only [waterLevelSum_def, waterfillingUpdate_apply]]
  fun_prop

/-- Monotonicity of `μ ↦ waterLevelSum Q Pmin η μ`. -/
theorem monotone_waterLevelSum (Q : ℕ) (Pmin : ℝ) (η : Fin Q → ℝ) :
    Monotone (waterLevelSum Q Pmin η) := by
  intro μ₁ μ₂ hle
  rw [waterLevelSum_def, waterLevelSum_def]
  exact Finset.sum_le_sum fun q _ ↦ max_le_max_left Pmin (sub_le_sub_right hle (η q))

/-- For fixed water level `μ`, increasing the prediction-to-measurement ratio `η_q` cannot
increase the updated power `waterfillingUpdate Pmin η μ q` (Remark 3 intuition). -/
theorem waterfillingUpdate_antitone_eta {Pmin μ : ℝ} {η₁ η₂ : Fin Q → ℝ} (q : Fin Q)
    (hle : η₁ q ≤ η₂ q) :
    waterfillingUpdate Pmin η₂ μ q ≤ waterfillingUpdate Pmin η₁ μ q :=
  max_le_max_left Pmin (sub_le_sub_left hle μ)

/-- Any water-filling update whose sum is at most `P_T` belongs to `powerSimplexSet Q Pmin PT`. -/
theorem waterfillingUpdate_mem_powerSimplexSet {Pmin PT : ℝ} {η : Fin Q → ℝ} {μ : ℝ}
    (hsum : waterLevelSum Q Pmin η μ ≤ PT) :
    waterfillingUpdate Pmin η μ ∈ powerSimplexSet Q Pmin PT := by
  rw [mem_powerSimplexSet_iff]
  exact ⟨by rwa [← waterLevelSum_def], fun q ↦ le_max_left _ _⟩

private lemma waterLevelSum_strictMono_of_gt_budget (Q : ℕ) (Pmin : ℝ) (η : Fin Q → ℝ)
    {μ₁ μ₂ : ℝ} (hlt : μ₁ < μ₂) (hgt : (Q : ℝ) * Pmin < waterLevelSum Q Pmin η μ₁) :
    waterLevelSum Q Pmin η μ₁ < waterLevelSum Q Pmin η μ₂ := by
  have hex : ∃ q : Fin Q, Pmin < max Pmin (μ₁ - η q) := by
    by_contra hno
    push Not at hno
    have hle : waterLevelSum Q Pmin η μ₁ ≤ (Q : ℝ) * Pmin := by
      rw [waterLevelSum_def]
      calc ∑ q : Fin Q, waterfillingUpdate Pmin η μ₁ q
          ≤ ∑ _q : Fin Q, Pmin := Finset.sum_le_sum fun q _ ↦ hno q
        _ = (Q : ℝ) * Pmin := by simp [nsmul_eq_mul]
    linarith
  obtain ⟨q₁, hq₁⟩ := hex
  have hsub : Pmin < μ₁ - η q₁ := by
    rcases le_total Pmin (μ₁ - η q₁) with hle | hge
    · rwa [max_eq_right hle] at hq₁
    · rw [max_eq_left hge] at hq₁
      exact absurd hq₁ (lt_irrefl Pmin)
  have hq₁_lt : waterfillingUpdate Pmin η μ₁ q₁ < waterfillingUpdate Pmin η μ₂ q₁ := by
    rw [waterfillingUpdate_apply, waterfillingUpdate_apply, max_eq_right hsub.le]
    exact lt_of_lt_of_le (sub_lt_sub_right hlt (η q₁)) (le_max_right _ _)
  rw [waterLevelSum_def, waterLevelSum_def]
  exact Finset.sum_lt_sum (fun q _ ↦ max_le_max_left Pmin (sub_le_sub_right hlt.le (η q)))
    ⟨q₁, Finset.mem_univ q₁, hq₁_lt⟩

/-- **Existence and uniqueness of the fixed-ratio water level (`main.tex:1328`)**: for `0 < Q` and
strictly feasible total budget `(Q : ℝ) * Pmin < PT`, there is a unique water level `μ` satisfying
`∑ q, max P_min (μ - η_q) = P_T`. -/
theorem existsUnique_waterLevel_of_fixedRatio {Q : ℕ} (hQ : 0 < Q) {Pmin PT : ℝ}
    (hbudget : (Q : ℝ) * Pmin < PT) (η : Fin Q → ℝ) :
    ∃! μ : ℝ, waterLevelSum Q Pmin η μ = PT := by
  have : Nonempty (Fin Q) := Fin.pos_iff_nonempty.mp hQ
  obtain ⟨q₀⟩ := ‹Nonempty (Fin Q)›
  let ηmin : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  let μ₀ : ℝ := Pmin + ηmin
  let μ₁ : ℝ := PT - ((Q : ℝ) - 1) * Pmin + η q₀
  have hμ₀_sum : waterLevelSum Q Pmin η μ₀ = (Q : ℝ) * Pmin := by
    rw [waterLevelSum_def]
    calc ∑ q : Fin Q, waterfillingUpdate Pmin η μ₀ q
        = ∑ _q : Fin Q, Pmin := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [waterfillingUpdate_apply, max_eq_left]
          have hle : ηmin ≤ η q := Finset.inf'_le η (Finset.mem_univ q)
          linarith
      _ = (Q : ℝ) * Pmin := by simp [nsmul_eq_mul]
  have hμ₁_sum : PT ≤ waterLevelSum Q Pmin η μ₁ := by
    rw [waterLevelSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀)]
    have hq₀_ge : PT - ((Q : ℝ) - 1) * Pmin ≤ waterfillingUpdate Pmin η μ₁ q₀ := by
      rw [waterfillingUpdate_apply]
      have heq : μ₁ - η q₀ = PT - ((Q : ℝ) - 1) * Pmin := by dsimp [μ₁]; ring
      rw [heq]
      exact le_max_right _ _
    have hrest : ((Q : ℝ) - 1) * Pmin ≤
        ∑ q ∈ Finset.univ.erase q₀, waterfillingUpdate Pmin η μ₁ q := by
      have hcard : (Finset.univ.erase q₀ : Finset (Fin Q)).card = Q - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ q₀)]
      calc ((Q : ℝ) - 1) * Pmin
          = ∑ _q ∈ Finset.univ.erase q₀, Pmin := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub hQ, Nat.cast_one]
        _ ≤ ∑ q ∈ Finset.univ.erase q₀, waterfillingUpdate Pmin η μ₁ q :=
            Finset.sum_le_sum fun q _ ↦ le_max_left _ _
    linarith
  have hμ_le : μ₀ ≤ μ₁ := by
    have hle : ηmin ≤ η q₀ := Finset.inf'_le η (Finset.mem_univ q₀)
    dsimp [μ₀, μ₁]
    linarith
  obtain ⟨μ, _, hμ_eq⟩ := intermediate_value_Icc hμ_le
    (continuous_waterLevelSum Q Pmin η).continuousOn ⟨by linarith [hμ₀_sum], hμ₁_sum⟩
  refine ⟨μ, hμ_eq, fun μ' hμ'_eq ↦ ?_⟩
  rcases lt_trichotomy μ' μ with hlt | rfl | hgt
  · have hlt_sum := waterLevelSum_strictMono_of_gt_budget Q Pmin η hlt (hμ'_eq.symm ▸ hbudget)
    linarith
  · rfl
  · have hlt_sum := waterLevelSum_strictMono_of_gt_budget Q Pmin η hgt (hμ_eq.symm ▸ hbudget)
    linarith

/-- Under `0 ≤ η_q` and strict feasibility `(Q : ℝ) * Pmin < PT`, the unique water level
satisfies `Pmin < μ`. -/
theorem waterLevel_gt_Pmin_of_nonneg {Q : ℕ} {Pmin PT : ℝ}
    (hbudget : (Q : ℝ) * Pmin < PT) {η : Fin Q → ℝ} (hη : ∀ q, 0 ≤ η q) {μ : ℝ}
    (hsum : waterLevelSum Q Pmin η μ = PT) : Pmin < μ := by
  by_contra hle
  push Not at hle
  have hle_sum : waterLevelSum Q Pmin η μ ≤ (Q : ℝ) * Pmin := by
    rw [waterLevelSum_def]
    calc ∑ q : Fin Q, waterfillingUpdate Pmin η μ q
        ≤ ∑ _q : Fin Q, Pmin := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [waterfillingUpdate_apply]
          exact max_le le_rfl (by linarith [hη q])
      _ = (Q : ℝ) * Pmin := by simp [nsmul_eq_mul]
  linarith

/-- Sharpness of `(Q : ℝ) * Pmin < PT`: when `0 < Q` and `(Q : ℝ) * Pmin = PT`, every
`μ ≤ Pmin + ηmin` solves `waterLevelSum Q Pmin η μ = PT`, so uniqueness fails. -/
theorem not_existsUnique_waterLevel_of_eq_budget {Q : ℕ} (hQ : 0 < Q) {Pmin PT : ℝ}
    (hbudget : (Q : ℝ) * Pmin = PT) (η : Fin Q → ℝ) :
    ¬ (∃! μ : ℝ, waterLevelSum Q Pmin η μ = PT) := by
  have : Nonempty (Fin Q) := Fin.pos_iff_nonempty.mp hQ
  let ηmin : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  have hsolve : ∀ μ : ℝ, μ ≤ Pmin + ηmin → waterLevelSum Q Pmin η μ = PT := by
    intro μ hμ
    rw [waterLevelSum_def, ← hbudget]
    calc ∑ q : Fin Q, waterfillingUpdate Pmin η μ q
        = ∑ _q : Fin Q, Pmin := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [waterfillingUpdate_apply, max_eq_left]
          have hle : ηmin ≤ η q := Finset.inf'_le η (Finset.mem_univ q)
          linarith
      _ = (Q : ℝ) * Pmin := by simp [nsmul_eq_mul]
  rintro ⟨μStar, _, huniq⟩
  have h1 := huniq (Pmin + ηmin) (hsolve (Pmin + ηmin) le_rfl)
  have h2 := huniq (Pmin + ηmin - 1) (hsolve (Pmin + ηmin - 1) (by linarith))
  linarith

end FPWFAndErratum4

/-! ### Remark 3: Generalized Rayleigh Quotient Eigenvalue Sandwich (`main.tex:1356-1369`) -/

section Remark3RayleighBounds

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

private lemma posSemidefRpow_neg_half_mul_half {A : Matrix δ δ ℝ} (hA : A.PosDef) :
    Matrix.posSemidefRpow (-1 / 2 : ℝ) A * Matrix.posSemidefRpow (1 / 2 : ℝ) A = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hA.posSemidef (-1 / 2 : ℝ) (1 / 2 : ℝ),
    show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Matrix.posSemidefRpow_zero_of_posDef hA]

private lemma posSemidefRpow_half_mul_neg_half {A : Matrix δ δ ℝ} (hA : A.PosDef) :
    Matrix.posSemidefRpow (1 / 2 : ℝ) A * Matrix.posSemidefRpow (-1 / 2 : ℝ) A = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hA.posSemidef (1 / 2 : ℝ) (-1 / 2 : ℝ),
    show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, Matrix.posSemidefRpow_zero_of_posDef hA]

private lemma posSemidefRpow_neg_half_sq {A : Matrix δ δ ℝ} (hA : A.PosDef) :
    Matrix.posSemidefRpow (-1 / 2 : ℝ) A * Matrix.posSemidefRpow (-1 / 2 : ℝ) A = A⁻¹ := by
  set S := Matrix.posSemidefRpow (-1 / 2 : ℝ) A
  set T := Matrix.posSemidefRpow (1 / 2 : ℝ) A
  have hST : S * T = 1 := posSemidefRpow_neg_half_mul_half hA
  have hTT : T * T = A := by
    dsimp only [T]
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hA.posSemidef (1 / 2 : ℝ) (1 / 2 : ℝ),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hA.isHermitian]
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc (S * S) * A = (S * S) * (T * T) := by rw [hTT]
    _ = S * (S * T) * T := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix δ δ ℝ) := by rw [hST, Matrix.mul_one, hST]

private lemma posSemidefRpow_neg_half_conj {A : Matrix δ δ ℝ} (hA : A.PosDef) :
    Matrix.posSemidefRpow (-1 / 2 : ℝ) A * A * Matrix.posSemidefRpow (-1 / 2 : ℝ) A = 1 := by
  set S := Matrix.posSemidefRpow (-1 / 2 : ℝ) A
  set T := Matrix.posSemidefRpow (1 / 2 : ℝ) A
  have hST : S * T = 1 := posSemidefRpow_neg_half_mul_half hA
  have hTS : T * S = 1 := posSemidefRpow_half_mul_neg_half hA
  have hTT : T * T = A := by
    dsimp only [T]
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hA.posSemidef (1 / 2 : ℝ) (1 / 2 : ℝ),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hA.isHermitian]
  calc S * A * S = S * (T * T) * S := by rw [hTT]
    _ = (S * T) * (T * S) := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix δ δ ℝ) := by rw [hST, hTS, Matrix.mul_one]

private lemma hasEigenvalue_toLin'_conj {A S T : Matrix δ δ ℝ}
    (hST : S * T = 1) (hTS : T * S = 1) (lam : ℝ) :
    Module.End.HasEigenvalue (S * A * T).toLin' lam ↔ Module.End.HasEigenvalue A.toLin' lam := by
  have hdir : ∀ {X U V : Matrix δ δ ℝ}, U * V = 1 → V * U = 1 →
      Module.End.HasEigenvalue (U * X * V).toLin' lam →
        Module.End.HasEigenvalue X.toLin' lam := by
    intro X U V hUV hVU hlam
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    have hv_eq : (U * X * V) *ᵥ v = lam • v := by
      simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
    have hVne : V *ᵥ v ≠ 0 := by
      intro h0
      have h1 : (U * V) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [hUV, Matrix.one_mulVec] at h1
      exact hv.2 h1
    have hX : X.toLin' (V *ᵥ v) = lam • (V *ᵥ v) := by
      rw [Matrix.toLin'_apply]
      calc X *ᵥ (V *ᵥ v) = (V * U) *ᵥ (X *ᵥ (V *ᵥ v)) := by rw [hVU, Matrix.one_mulVec]
        _ = V *ᵥ ((U * X * V) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V *ᵥ (lam • v) := by rw [hv_eq]
        _ = lam • (V *ᵥ v) := Matrix.mulVec_smul V lam v
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hX, hVne⟩)
  refine ⟨hdir hST hTS, fun hlam ↦ ?_⟩
  have hX : T * (S * A * T) * S = A := by
    calc T * (S * A * T) * S = (T * S) * A * (T * S) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hTS, Matrix.one_mul, Matrix.mul_one]
  rw [← hX] at hlam
  exact hdir hTS hST hlam

/-- Symmetry/Hermiticity of `Σ̃^{-1/2} * JP * Σ̃^{-1/2}` for Hermitian `JP`. -/
theorem isHermitian_conj_posSemidefRpow {JP sigmaTilde : Matrix δ δ ℝ}
    (hJP : JP.IsHermitian) :
    (Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde * JP *
      Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde).IsHermitian := by
  have hS : (Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde).IsHermitian :=
    Matrix.isHermitian_posSemidefRpow (-1 / 2 : ℝ) sigmaTilde
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hS.eq, hJP.eq, Matrix.mul_assoc]

/-- Similarity spectrum equivalence for Remark 3 (`main.tex:1359-1367`): `λ` is an eigenvalue of
`Σ̃⁻¹ J_P` iff `λ` is an eigenvalue of the symmetric matrix `M = Σ̃^{-1/2} J_P Σ̃^{-1/2}`. -/
theorem eigenvalue_inv_mul_iff_eigenvalue_conj {JP sigmaTilde : Matrix δ δ ℝ}
    (hS : sigmaTilde.PosDef) (lam : ℝ) :
    Module.End.HasEigenvalue (sigmaTilde⁻¹ * JP).toLin' lam ↔
      Module.End.HasEigenvalue
        (Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde * JP *
          Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde).toLin' lam := by
  set S := Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde
  set T := Matrix.posSemidefRpow (1 / 2 : ℝ) sigmaTilde
  have hST : S * T = 1 := posSemidefRpow_neg_half_mul_half hS
  have hTS : T * S = 1 := posSemidefRpow_half_mul_neg_half hS
  have hSS : S * S = sigmaTilde⁻¹ := posSemidefRpow_neg_half_sq hS
  have hsim : sigmaTilde⁻¹ * JP = S * (S * JP * S) * T := by
    calc sigmaTilde⁻¹ * JP = (S * S) * JP * (S * T) := by rw [hSS, hST, Matrix.mul_one]
      _ = S * (S * JP * S) * T := by simp only [Matrix.mul_assoc]
  rw [hsim]
  exact hasEigenvalue_toLin'_conj hST hTS lam

/-- Eigenvalues of `Σ̃⁻¹ J_P` coincide with `M.isHermitian.eigenvalues` for
`M = Σ̃^{-1/2} J_P Σ̃^{-1/2}`. -/
theorem eigenvalue_inv_mul_iff_mem_range {JP sigmaTilde : Matrix δ δ ℝ}
    (hJP : JP.IsHermitian) (hS : sigmaTilde.PosDef) (lam : ℝ) :
    let S := Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde
    let hM : (S * JP * S).IsHermitian := isHermitian_conj_posSemidefRpow hJP
    Module.End.HasEigenvalue (sigmaTilde⁻¹ * JP).toLin' lam ↔
      ∃ i : δ, hM.eigenvalues i = lam := by
  intro S hM
  rw [eigenvalue_inv_mul_iff_eigenvalue_conj hS lam]
  set U : Matrix δ δ ℝ := ↑hM.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.prop
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.prop
  have hspec : S * JP * S = U * Matrix.diagonal hM.eigenvalues * star U := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h
  conv_lhs => rw [hspec]
  rw [hasEigenvalue_toLin'_conj hUU hUU' lam, hasEigenvalue_toLin'_diagonal_iff]

/-- Under `[Nonempty δ]`, `hM.minEigenvalue` and `hM.maxEigenvalue` are respectively the least
and greatest eigenvalues of `Σ̃⁻¹ J_P`. -/
theorem isLeast_isGreatest_eigenvalue_inv_mul [Nonempty δ] {JP sigmaTilde : Matrix δ δ ℝ}
    (hJP : JP.IsHermitian) (hS : sigmaTilde.PosDef) :
    let S := Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde
    let hM : (S * JP * S).IsHermitian := isHermitian_conj_posSemidefRpow hJP
    IsLeast {lam : ℝ | Module.End.HasEigenvalue (sigmaTilde⁻¹ * JP).toLin' lam} hM.minEigenvalue ∧
    IsGreatest {lam : ℝ | Module.End.HasEigenvalue (sigmaTilde⁻¹ * JP).toLin' lam}
      hM.maxEigenvalue := by
  intro S hM
  have hset : {lam : ℝ | Module.End.HasEigenvalue (sigmaTilde⁻¹ * JP).toLin' lam} =
      Set.range hM.eigenvalues := by
    ext lam
    simpa only [Set.mem_ofPred_eq, Set.mem_range] using
      eigenvalue_inv_mul_iff_mem_range hJP hS lam
  rw [hset]
  exact ⟨hM.isLeast_range_eigenvalues_minEigenvalue,
    hM.isGreatest_range_eigenvalues_maxEigenvalue⟩

/-- **Remark 3 generalized Rayleigh-quotient eigenvalue sandwich (`main.tex:1356-1369`)**:
for `J_P` symmetric, `Σ̃ ≻ 0`, and `J_P + p Σ̃ ≻ 0`, letting `M = Σ̃^{-1/2} J_P Σ̃^{-1/2}`
(whose eigenvalues coincide with those of `Σ̃⁻¹ J_P`),
`λ_min(Σ̃⁻¹ J_P) ≤ tr((J_P + p Σ̃)⁻¹ J_P) / tr((J_P + p Σ̃)⁻¹ Σ̃) ≤ λ_max(Σ̃⁻¹ J_P)`. -/
theorem remark3_rayleigh_ratio_sandwich [Nonempty δ] {JP sigmaTilde : Matrix δ δ ℝ}
    (hJP : JP.IsHermitian) (hS : sigmaTilde.PosDef) {p : ℝ}
    (hJ : (JP + p • sigmaTilde).PosDef) :
    let S := Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde
    let hM : (S * JP * S).IsHermitian := isHermitian_conj_posSemidefRpow hJP
    hM.minEigenvalue ≤ ((JP + p • sigmaTilde)⁻¹ * JP).trace /
        ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace ∧
      ((JP + p • sigmaTilde)⁻¹ * JP).trace /
        ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace ≤ hM.maxEigenvalue := by
  intro S hM
  set T := Matrix.posSemidefRpow (1 / 2 : ℝ) sigmaTilde
  set M := S * JP * S
  set U : Matrix δ δ ℝ := ↑hM.eigenvectorUnitary
  set d : δ → ℝ := hM.eigenvalues
  have hST : S * T = 1 := posSemidefRpow_neg_half_mul_half hS
  have hTS : T * S = 1 := posSemidefRpow_half_mul_neg_half hS
  have hS_conj : S * sigmaTilde * S = 1 := posSemidefRpow_neg_half_conj hS
  have hS_pd : S.PosDef := Matrix.posSemidefRpow_posDef hS (-1 / 2 : ℝ)
  have hS_symm : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (-1 / 2 : ℝ) sigmaTilde).eq
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.prop
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.prop
  have hspec : M = U * Matrix.diagonal d * star U := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h
  have hMp_eq : S * (JP + p • sigmaTilde) * S = M + p • (1 : Matrix δ δ ℝ) := by
    calc S * (JP + p • sigmaTilde) * S
        = S * JP * S + p • (S * sigmaTilde * S) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = M + p • 1 := by rw [hS_conj]
  have hdiag_p : Matrix.diagonal (fun _ : δ ↦ p) = p • (1 : Matrix δ δ ℝ) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hMp_diag :
      M + p • (1 : Matrix δ δ ℝ) = U * Matrix.diagonal (fun i ↦ d i + p) * star U := by
    calc M + p • (1 : Matrix δ δ ℝ)
        = U * Matrix.diagonal d * star U + U * Matrix.diagonal (fun _ ↦ p) * star U := by
          rw [hspec, show p • (1 : Matrix δ δ ℝ) = U * Matrix.diagonal (fun _ ↦ p) * star U by
            rw [hdiag_p, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]]
      _ = U * (Matrix.diagonal d + Matrix.diagonal (fun _ ↦ p)) * star U := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i ↦ d i + p) * star U := by
          rw [Matrix.diagonal_add]
  have hMp_pd : (M + p • (1 : Matrix δ δ ℝ)).PosDef := by
    have hinj : Function.Injective (fun v : δ → ℝ ↦ v ᵥ* S) :=
      Matrix.vecMul_injective_of_isUnit hS_pd.isUnit
    have hpd := hJ.mul_mul_conjTranspose_same hinj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm, hMp_eq] at hpd
  have hdiag_pd : (Matrix.diagonal (fun i ↦ d i + p)).PosDef := by
    have hconj : Matrix.diagonal (fun i ↦ d i + p) =
        star U * (M + p • (1 : Matrix δ δ ℝ)) * U := by
      rw [hMp_diag]
      calc Matrix.diagonal (fun i ↦ d i + p)
          = (star U * U) * Matrix.diagonal (fun i ↦ d i + p) * (star U * U) := by
            rw [hUU', Matrix.one_mul, Matrix.mul_one]
        _ = star U * (U * Matrix.diagonal (fun i ↦ d i + p) * star U) * U := by
            simp only [Matrix.mul_assoc]
    rw [hconj]
    exact hMp_pd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit Unitary.isUnit_coe)
  have hdp_pos : ∀ i : δ, 0 < d i + p := Matrix.posDef_diagonal_iff.mp hdiag_pd
  set Dinv : Matrix δ δ ℝ := Matrix.diagonal (fun i ↦ (d i + p)⁻¹)
  have hMp_inv : (M + p • (1 : Matrix δ δ ℝ))⁻¹ = U * Dinv * star U := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hMp_diag]
    calc (U * Dinv * star U) * (U * Matrix.diagonal (fun i ↦ d i + p) * star U)
        = U * (Dinv * (star U * U) * Matrix.diagonal (fun i ↦ d i + p)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (d i + p)⁻¹ * (d i + p)) * star U := by
          rw [hUU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix δ δ ℝ) * star U := by
          have h1 : Matrix.diagonal (fun i ↦ (d i + p)⁻¹ * (d i + p)) = 1 := by
            rw [← Matrix.diagonal_one]
            congr 1
            funext i
            exact inv_mul_cancel₀ (hdp_pos i).ne'
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hJ_conj : JP + p • sigmaTilde = T * (M + p • (1 : Matrix δ δ ℝ)) * T := by
    calc JP + p • sigmaTilde
        = (T * S) * (JP + p • sigmaTilde) * (S * T) := by
          rw [hTS, hST, Matrix.one_mul, Matrix.mul_one]
      _ = T * (S * (JP + p • sigmaTilde) * S) * T := by simp only [Matrix.mul_assoc]
      _ = T * (M + p • 1) * T := by rw [hMp_eq]
  have hJ_inv : (JP + p • sigmaTilde)⁻¹ = S * (M + p • (1 : Matrix δ δ ℝ))⁻¹ * S := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hJ_conj]
    calc (S * (M + p • 1)⁻¹ * S) * (T * (M + p • 1) * T)
        = S * ((M + p • 1)⁻¹ * (S * T) * (M + p • 1)) * T := by
          simp only [Matrix.mul_assoc]
      _ = S * ((M + p • 1)⁻¹ * (M + p • 1)) * T := by rw [hST, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMp_pd.isUnit),
            Matrix.mul_one, hST]
  have hnum : ((JP + p • sigmaTilde)⁻¹ * JP).trace = ∑ i : δ, d i * (d i + p)⁻¹ := by
    calc ((JP + p • sigmaTilde)⁻¹ * JP).trace
        = (S * ((M + p • 1)⁻¹ * S * JP)).trace := by
          rw [hJ_inv]; simp only [Matrix.mul_assoc]
      _ = (((M + p • 1)⁻¹ * S * JP) * S).trace := Matrix.trace_mul_comm _ _
      _ = ((M + p • 1)⁻¹ * M).trace := by simp only [M, Matrix.mul_assoc]
      _ = ((U * Dinv * star U) * (U * Matrix.diagonal d * star U)).trace := by
          rw [hMp_inv, hspec]
      _ = (U * (Dinv * (star U * U) * Matrix.diagonal d) * star U).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((U * (Dinv * Matrix.diagonal d)) * star U).trace := by rw [hUU', Matrix.mul_one]
      _ = (star U * (U * (Dinv * Matrix.diagonal d))).trace := Matrix.trace_mul_comm _ _
      _ = (Dinv * Matrix.diagonal d).trace := by
          rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = ∑ i : δ, d i * (d i + p)⁻¹ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hden : ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace = ∑ i : δ, (d i + p)⁻¹ := by
    calc ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace
        = (S * ((M + p • 1)⁻¹ * (S * sigmaTilde))).trace := by
          rw [hJ_inv]; simp only [Matrix.mul_assoc]
      _ = (((M + p • 1)⁻¹ * (S * sigmaTilde)) * S).trace := Matrix.trace_mul_comm _ _
      _ = ((M + p • 1)⁻¹ * (S * sigmaTilde * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((U * Dinv) * star U).trace := by rw [hS_conj, Matrix.mul_one, hMp_inv]
      _ = (star U * (U * Dinv)).trace := Matrix.trace_mul_comm _ _
      _ = Dinv.trace := by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = ∑ i : δ, (d i + p)⁻¹ := Matrix.trace_diagonal _
  have hden_pos : 0 < ∑ i : δ, (d i + p)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hdp_pos i)) Finset.univ_nonempty
  rw [hnum, hden]
  refine ⟨(le_div_iff₀ hden_pos).mpr ?_, (div_le_iff₀ hden_pos).mpr ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hM.minEigenvalue_le_eigenvalues i) (inv_pos.mpr (hdp_pos i)).le
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hM.eigenvalues_le_maxEigenvalue i) (inv_pos.mpr (hdp_pos i)).le

/-- Positive-definite convenience version of `remark3_rayleigh_ratio_sandwich` for `J_P ≻ 0` and
`0 ≤ p`. -/
theorem remark3_rayleigh_ratio_sandwich_of_posDef [Nonempty δ] {JP sigmaTilde : Matrix δ δ ℝ}
    (hJP : JP.PosDef) (hS : sigmaTilde.PosDef) {p : ℝ} (hp : 0 ≤ p) :
    let S := Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde
    let hM : (S * JP * S).IsHermitian := isHermitian_conj_posSemidefRpow hJP.isHermitian
    hM.minEigenvalue ≤ ((JP + p • sigmaTilde)⁻¹ * JP).trace /
        ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace ∧
      ((JP + p • sigmaTilde)⁻¹ * JP).trace /
        ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace ≤ hM.maxEigenvalue :=
  remark3_rayleigh_ratio_sandwich hJP.isHermitian hS (hJP.add_posSemidef (hS.posSemidef.smul hp))

/-- Nonnegativity of the Remark 3 ratio `η = tr(J⁻¹ J_P) / tr(J⁻¹ Σ̃)` when `J_P ⪰ 0`, `Σ̃ ≻ 0`,
and `J_P + p Σ̃ ≻ 0`, justifying the nonnegativity hypothesis in
`waterLevel_gt_Pmin_of_nonneg`. -/
theorem rayleigh_ratio_nonneg_of_posSemidef [Nonempty δ] {JP sigmaTilde : Matrix δ δ ℝ}
    (hJP : JP.PosSemidef) (hS : sigmaTilde.PosDef) {p : ℝ}
    (hJ : (JP + p • sigmaTilde).PosDef) :
    0 ≤ ((JP + p • sigmaTilde)⁻¹ * JP).trace / ((JP + p • sigmaTilde)⁻¹ * sigmaTilde).trace := by
  set S := Matrix.posSemidefRpow (-1 / 2 : ℝ) sigmaTilde
  have hS_symm : Sᵀ = S := (Matrix.isSymm_posSemidefRpow (-1 / 2 : ℝ) sigmaTilde).eq
  have hM_psd : (S * JP * S).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm] using
      hJP.mul_mul_conjTranspose_same S
  have hmin_nonneg : 0 ≤ (isHermitian_conj_posSemidefRpow hJP.isHermitian).minEigenvalue :=
    (Matrix.IsHermitian.posSemidef_iff_minEigenvalue_nonneg
      (isHermitian_conj_posSemidefRpow hJP.isHermitian)).mp hM_psd
  exact hmin_nonneg.trans (remark3_rayleigh_ratio_sandwich hJP.isHermitian hS hJ).1

end Remark3RayleighBounds

end Papers.arxiv_2307_04977
