module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Xue Hong, "Exponential
   DG methods for Vlasov equations", arXiv:2307.15899, https://arxiv.org/abs/2307.15899.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2307_15899.DGApproximation
public import Papers.arxiv_2307_15899.DGMatrix
public import Papers.arxiv_2307_15899.LawsonCore

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.Normed

/-!
# Semi-Discrete and Exponential-DG $L^2$-Stability and Error Estimates (Appendix B & Prop. 2)

Complete $L^2$-stability and $O(\Delta x^k)$ $L^2$ error analysis for the 1D periodic linear
transport equation $\partial_t u + a \partial_x u = 0$ discretized by the central-flux modal
Discontinuous Galerkin (DG) method and integrated exactly in time by the matrix exponential:

1. **Theorem B.1 ($L^2$-stability)**: both the cellwise telescoping-flux cancellation
   (`dgCellFluxTelescoping`, `dgGlobalFluxTelescoping_eq_zero`) and the matrix skew-adjointness
   identity `dotProduct_globalMassMatrix_mul_dgMatrix_self` (via
   `globalMassMatrix_mul_dgMatrix_add_transpose`), yielding `theorem_B1_L2_stability`
   ($\frac{d}{dt}\|u_h\|^2 = 0$) and `dgL2NormSq_constant_along_semiDiscreteDG`.
2. **Theorem B.2 (Semi-discrete DG $L^2$ error estimate)**: exact weak form for smooth periodic
   transport solutions, time differentiation of the $L^2$-projection `hasDerivAt_dgL2ProjCoeff`,
   the exact energy identity `dgTransport_error_energy_deriv`, integrating-factor Grönwall lemma
   `gronwall_of_hasDerivAt`, and $O(h^k)$ convergence in both general form
   (`theorem_B2_L2_error_general`) and specialized to $u(t, x) = u_0(x - a t)$
   (`theorem_B2_L2_error`).
3. **Proposition 2 (Exponential-DG $L^2$ error estimate)**: discrete exponential-DG iteration
   `expDGTransportStep` / `expDGTransportIter`, exact agreement with the semi-discrete DG flow
   `expDGTransportIter_eq_exact_semiDiscrete`, and the uniform $O(\Delta x^k)$ error bound
   `proposition2_expDG_L2_error`.

## Main declarations

- `dgCellWeakForm_of_ode`, `dgCellFluxTelescoping`, `dotProduct_globalMassMatrix_mul_dgMatrix_self`
- `theorem_B1_L2_stability`, `dgL2NormSq_constant_along_semiDiscreteDG`
- `hasDerivAt_dgL2ProjCoeff`, `dgTransport_error_energy_deriv`, `gronwall_of_hasDerivAt`
- `theorem_B2_L2_error_general`, `theorem_B2_L2_error`
- `expDGTransportStep`, `expDGTransportIter`, `expDGTransportIter_eq_exact_semiDiscrete`,
  `proposition2_expDG_L2_error`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 2, Proposition 2 (L343–355) and equations `\eqref{linear_transport}`,
  `\eqref{eq:semi-discreteDGschemefortransport}`, `\eqref{exp-DG-linear}`–`\eqref{DG-reconstruct}`.
- Appendix B, Theorem B.1 (`\label{$theorem: L^2$-stability}`, L2323–2337)
  and Theorem B.2 (`\label{$theorem: L^2$-norm error estimate for DG scheme}`, L2338–2380).
-/

namespace Papers.arxiv_2307_15899

open Matrix MeasureTheory
open scoped Kronecker

public section

noncomputable section

private lemma intervalIntegral_sum' {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s hfs using 1; funext x; simp [Finset.sum_apply]
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hsum, ih hfs]

/-! ### 1. Cellwise Weak Form, Telescoping Flux, and Theorem B.1 ($L^2$-Stability) -/

/-- The modal $L^2$ inner product summed over cells equals $h\,\mathbf{v}^T \mathcal{M}
\mathbf{u}$. -/
lemma sum_cell_integral_modal_eq_mass {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h)
    (u v : Fin N × Fin (k + 1) → ℝ) :
    ∑ j : Fin N, ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h u j x * dgModalReconstruct xa h v j x =
      h * (v ⬝ᵥ (globalMassMatrix k N *ᵥ u)) := by
  have hcell : ∀ j : Fin N,
      ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h u j x * dgModalReconstruct xa h v j x =
      h * ∑ l : Fin (k + 1), v (j, l) * ∑ m : Fin (k + 1), localMassMatrix k l m * u (j, m) := by
    intro j
    have hexp : (fun x ↦ dgModalReconstruct xa h u j x * dgModalReconstruct xa h v j x) =
        fun x ↦ ∑ l : Fin (k + 1), ∑ m : Fin (k + 1),
          v (j, l) * u (j, m) * (dgModalBasis xa h j m x * dgModalBasis xa h j l x) := by
      funext x; simp only [dgModalReconstruct_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, intervalIntegral_sum']
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral_sum']
      · simp_rw [intervalIntegral.integral_const_mul, integral_dgModalBasis_mul hh j l]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      · intro m _
        exact (continuous_const.mul ((continuous_dgModalBasis xa h j m).mul
          (continuous_dgModalBasis xa h j l))).intervalIntegrable _ _
    · intro l _
      have hterm : ∀ m : Fin (k + 1), Continuous (fun x ↦ v (j, l) * u (j, m) *
          (dgModalBasis xa h j m x * dgModalBasis xa h j l x)) := fun m ↦
        continuous_const.mul ((continuous_dgModalBasis xa h j m).mul
          (continuous_dgModalBasis xa h j l))
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [hcell, ← Finset.mul_sum]
  congr 1
  simp only [dotProduct, mulVec, globalMassMatrix_def, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun m _ ↦ by simp
  · intro i _ hi; exact Finset.sum_eq_zero fun m _ ↦ by simp [hi.symm]
  · simp

/-- Time derivative of the broken $L^2$ norm squared along any differentiable modal curve. -/
lemma hasDerivAt_dgL2NormSq_modal {k N : ℕ} (xa : ℝ) {h t : ℝ} (hh : 0 < h)
    {u : ℝ → Fin N × Fin (k + 1) → ℝ} {u' : Fin N × Fin (k + 1) → ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ dgL2NormSq xa h (dgModalReconstruct xa h (u s)))
      (2 * ∑ j : Fin N, ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h u' j x * dgModalReconstruct xa h (u t) j x) t := by
  have heq : (fun s ↦ dgL2NormSq xa h (dgModalReconstruct xa h (u s))) =
      fun s ↦ h * ∑ p : Fin N × Fin (k + 1), ∑ q : Fin N × Fin (k + 1),
        globalMassMatrix k N p q * u s p * u s q := by
    funext s
    rw [dgL2NormSq_modal_eq_mass xa hh]
    congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [heq, sum_cell_integral_modal_eq_mass xa hh u' (u t)]
  have hcoord : ∀ p : Fin N × Fin (k + 1), HasDerivAt (fun s ↦ u s p) (u' p) t :=
    hasDerivAt_pi.mp hu
  have hsum : HasDerivAt
      (fun s ↦ ∑ p : Fin N × Fin (k + 1), ∑ q : Fin N × Fin (k + 1),
        globalMassMatrix k N p q * u s p * u s q)
      (∑ p : Fin N × Fin (k + 1), ∑ q : Fin N × Fin (k + 1),
        (globalMassMatrix k N p q * u' p * u t q + globalMassMatrix k N p q * u t p * u' q)) t :=
    HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ by
      have hd := ((hcoord p).const_mul (globalMassMatrix k N p q)).fun_mul (hcoord q)
      simpa [mul_assoc] using hd
  have hsymm := globalMassMatrix_isSymm k N
  have hval : ∑ p : Fin N × Fin (k + 1), ∑ q : Fin N × Fin (k + 1),
        (globalMassMatrix k N p q * u' p * u t q + globalMassMatrix k N p q * u t p * u' q) =
      2 * (u t ⬝ᵥ (globalMassMatrix k N *ᵥ u')) := by
    simp only [Finset.sum_add_distrib]
    have hflip : ∑ p : Fin N × Fin (k + 1), ∑ q : Fin N × Fin (k + 1),
          globalMassMatrix k N p q * u' p * u t q =
        ∑ p : Fin N × Fin (k + 1), ∑ q : Fin N × Fin (k + 1),
          globalMassMatrix k N p q * u t p * u' q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hM : globalMassMatrix k N q p = globalMassMatrix k N p q := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsymm.eq p) q
      rw [hM]; ring
    rw [hflip, ← two_mul]
    congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hmul := hsum.const_mul h
  rw [hval] at hmul
  have hring : h * (2 * (u t ⬝ᵥ (globalMassMatrix k N *ᵥ u'))) =
      2 * (h * (u t ⬝ᵥ (globalMassMatrix k N *ᵥ u'))) := by ring
  rwa [hring] at hmul

/-- Testing the semi-discrete central-flux DG ODE $u' = a A u$ against any $v \in V_h^k$ on cell
$I_j$ recovers the speed-$a$ weak formulation. -/
theorem dgCellWeakForm_of_ode {k N : ℕ} [NeZero N] (xa : ℝ) {h a : ℝ} (hh : 0 < h)
    {u u' : Fin N × Fin (k + 1) → ℝ} (hode : u' = a • (dgMatrix k N h *ᵥ u))
    (j : Fin N) (v : Fin N × Fin (k + 1) → ℝ) :
    ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
      dgModalReconstruct xa h u' j x * dgModalReconstruct xa h v j x =
      -a * dgAvg xa h (dgModalReconstruct xa h u) (j + 1) *
          dgModalReconstruct xa h v j (uniformCellRight xa h j) +
      a * dgAvg xa h (dgModalReconstruct xa h u) j *
          dgModalReconstruct xa h v j (uniformCellLeft xa h j) +
      a * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h u j x * dgModalDeriv xa h v j x := by
  have hweak : IsSemiDiscreteDGModalWeakSol k N xa h (a • u) u' := by
    rw [dgWeakForm_iff_ode hh (a • u) u', Matrix.mulVec_smul]; exact hode
  have hmode := (isSemiDiscreteDGModalWeakSol_iff k N xa h (a • u) u').mp hweak j
  have hlhs : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h u' j x * dgModalReconstruct xa h v j x =
      ∑ l : Fin (k + 1), v (j, l) * ∑ m : Fin (k + 1), u' (j, m) *
        ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalBasis xa h j m x * dgModalBasis xa h j l x := by
    have hexp : (fun x ↦ dgModalReconstruct xa h u' j x * dgModalReconstruct xa h v j x) =
        fun x ↦ ∑ l : Fin (k + 1), ∑ m : Fin (k + 1),
          v (j, l) * (u' (j, m) * (dgModalBasis xa h j m x * dgModalBasis xa h j l x)) := by
      funext x; simp only [dgModalReconstruct_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, intervalIntegral_sum']
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral_sum', Finset.mul_sum]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · intro m _
        exact (continuous_const.mul (continuous_const.mul
          ((continuous_dgModalBasis xa h j m).mul
            (continuous_dgModalBasis xa h j l)))).intervalIntegrable _ _
    · intro l _
      have hterm : ∀ m : Fin (k + 1), Continuous (fun x ↦ v (j, l) * (u' (j, m) *
          (dgModalBasis xa h j m x * dgModalBasis xa h j l x))) := fun m ↦
        continuous_const.mul (continuous_const.mul
          ((continuous_dgModalBasis xa h j m).mul (continuous_dgModalBasis xa h j l)))
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hvol : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h u j x * dgModalDeriv xa h v j x =
      ∑ l : Fin (k + 1), v (j, l) * ∑ m : Fin (k + 1), u (j, m) *
        ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalBasis xa h j m x *
            (((l.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (l.1 - 1)) := by
    have hexp : (fun x ↦ dgModalReconstruct xa h u j x * dgModalDeriv xa h v j x) =
        fun x ↦ ∑ l : Fin (k + 1), ∑ m : Fin (k + 1),
          v (j, l) * (u (j, m) * (dgModalBasis xa h j m x *
            (((l.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (l.1 - 1)))) := by
      funext x; simp only [dgModalReconstruct_def, dgModalDeriv_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, intervalIntegral_sum']
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral_sum', Finset.mul_sum]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · intro m _
        have hcont_d : Continuous (fun x ↦
            ((l.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (l.1 - 1)) := by fun_prop
        exact (continuous_const.mul (continuous_const.mul
          ((continuous_dgModalBasis xa h j m).mul hcont_d))).intervalIntegrable _ _
    · intro l _
      have hcont_d : Continuous (fun x ↦
          ((l.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (l.1 - 1)) := by fun_prop
      have hterm : ∀ m : Fin (k + 1), Continuous (fun x ↦ v (j, l) * (u (j, m) *
          (dgModalBasis xa h j m x *
            (((l.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (l.1 - 1))))) := fun m ↦
        continuous_const.mul (continuous_const.mul ((continuous_dgModalBasis xa h j m).mul hcont_d))
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hlhs, hvol]
  simp_rw [hmode]
  simp only [mul_add, Finset.sum_add_distrib, dgModalReconstruct_smul, Pi.smul_apply, smul_eq_mul]
  have havgR : dgAvg xa h (dgModalReconstruct xa h u) (j + 1) =
      (dgModalReconstruct xa h u (j + 1) (uniformCellLeft xa h (j + 1)) +
        dgModalReconstruct xa h u j (uniformCellRight xa h j)) / 2 := by
    rw [dgAvg_def, dgRightLimit_def, dgLeftLimit_def, add_sub_cancel_right]
  have havgL : dgAvg xa h (dgModalReconstruct xa h u) j =
      (dgModalReconstruct xa h u j (uniformCellLeft xa h j) +
        dgModalReconstruct xa h u (j - 1) (uniformCellRight xa h (j - 1))) / 2 := by
    rw [dgAvg_def, dgRightLimit_def, dgLeftLimit_def]
  rw [havgR, havgL, dgModalReconstruct_def xa h v j (uniformCellRight xa h j),
    dgModalReconstruct_def xa h v j (uniformCellLeft xa h j),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ by ring
    · refine Finset.sum_congr rfl fun l _ ↦ by ring
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Cellwise telescoping flux identity (Appendix B, Theorem B.1, eqs. L2331–2334). -/
theorem dgCellFluxTelescoping {k N : ℕ} [NeZero N] (xa h a : ℝ)
    (v : Fin N × Fin (k + 1) → ℝ) (j : Fin N) :
    -a * dgAvg xa h (dgModalReconstruct xa h v) (j + 1) *
        dgModalReconstruct xa h v j (uniformCellRight xa h j) +
      a * dgAvg xa h (dgModalReconstruct xa h v) j *
        dgModalReconstruct xa h v j (uniformCellLeft xa h j) +
      a * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h v j x * dgModalDeriv xa h v j x =
      -(a / 2) * dgRightLimit xa h (dgModalReconstruct xa h v) (j + 1) *
          dgLeftLimit xa h (dgModalReconstruct xa h v) (j + 1) +
        (a / 2) * dgLeftLimit xa h (dgModalReconstruct xa h v) j *
          dgRightLimit xa h (dgModalReconstruct xa h v) j := by
  have hftc : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h v j x * dgModalDeriv xa h v j x =
      (1 / 2 : ℝ) * dgModalReconstruct xa h v j (uniformCellRight xa h j) ^ 2 -
      (1 / 2 : ℝ) * dgModalReconstruct xa h v j (uniformCellLeft xa h j) ^ 2 := by
    have hder : ∀ x ∈ Set.uIcc (uniformCellLeft xa h j) (uniformCellRight xa h j),
        HasDerivAt (fun y ↦ (1 / 2 : ℝ) * dgModalReconstruct xa h v j y ^ 2)
          (dgModalReconstruct xa h v j x * dgModalDeriv xa h v j x) x := fun x _ ↦ by
      have hd := ((hasDerivAt_dgModalReconstruct xa h v j x).fun_pow 2).const_mul (1 / 2 : ℝ)
      convert hd using 1
      push_cast; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (((continuous_dgModalReconstruct xa h v j).mul
        (continuous_dgModalDeriv xa h v j)).intervalIntegrable _ _)
  rw [hftc, dgAvg_def, dgAvg_def, dgRightLimit_def, dgRightLimit_def, dgLeftLimit_def,
    dgLeftLimit_def, add_sub_cancel_right]
  ring

/-- Global telescoping sum of the central-flux cell boundary terms vanishes identically. -/
theorem dgGlobalFluxTelescoping_eq_zero {k N : ℕ} [NeZero N] (xa h a : ℝ)
    (v : Fin N × Fin (k + 1) → ℝ) :
    ∑ j : Fin N,
      (-a * dgAvg xa h (dgModalReconstruct xa h v) (j + 1) *
          dgModalReconstruct xa h v j (uniformCellRight xa h j) +
        a * dgAvg xa h (dgModalReconstruct xa h v) j *
          dgModalReconstruct xa h v j (uniformCellLeft xa h j) +
        a * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h v j x * dgModalDeriv xa h v j x) = 0 := by
  simp_rw [dgCellFluxTelescoping]
  rw [Finset.sum_add_distrib]
  have hshift : ∑ j : Fin N,
        -(a / 2) * dgRightLimit xa h (dgModalReconstruct xa h v) (j + 1) *
          dgLeftLimit xa h (dgModalReconstruct xa h v) (j + 1) =
      -(∑ j : Fin N,
        (a / 2) * dgLeftLimit xa h (dgModalReconstruct xa h v) j *
          dgRightLimit xa h (dgModalReconstruct xa h v) j) := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ fun j ↦ by
      change -(a / 2) * dgRightLimit xa h (dgModalReconstruct xa h v) (j + 1) *
          dgLeftLimit xa h (dgModalReconstruct xa h v) (j + 1) =
        -((a / 2) * dgLeftLimit xa h (dgModalReconstruct xa h v) (j + 1) *
          dgRightLimit xa h (dgModalReconstruct xa h v) (j + 1))
      ring
  rw [hshift, neg_add_cancel]

/-- Matrix skew-adjointness form of $L^2$-stability derived from
`globalMassMatrix_mul_dgMatrix_add_transpose`: $\mathbf{v}^T \mathcal{M} A \mathbf{v} = 0$. -/
theorem dotProduct_globalMassMatrix_mul_dgMatrix_self {k N : ℕ} [NeZero N] (h : ℝ)
    (v : Fin N × Fin (k + 1) → ℝ) :
    v ⬝ᵥ (globalMassMatrix k N *ᵥ (dgMatrix k N h *ᵥ v)) = 0 := by
  have hskew := globalMassMatrix_mul_dgMatrix_add_transpose k N h
  have hsymm := globalMassMatrix_isSymm k N
  have hMv : globalMassMatrix k N *ᵥ v = v ᵥ* globalMassMatrix k N := by
    rw [← vecMul_transpose, hsymm.eq]
  have h1 : v ⬝ᵥ (((dgMatrix k N h)ᵀ * globalMassMatrix k N) *ᵥ v) =
      v ⬝ᵥ (globalMassMatrix k N *ᵥ (dgMatrix k N h *ᵥ v)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hMv,
      ← dotProduct_mulVec]
  have hsum : v ⬝ᵥ (globalMassMatrix k N *ᵥ (dgMatrix k N h *ᵥ v)) +
      v ⬝ᵥ (((dgMatrix k N h)ᵀ * globalMassMatrix k N) *ᵥ v) = 0 := by
    rw [mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, hskew,
      Matrix.zero_mulVec, dotProduct_zero]
  linarith

/-- Theorem B.1 ($L^2$-stability, Appendix B, L2323–2337): along any solution of the
semi-discrete central-flux DG transport scheme $\frac{d\mathbf{u}}{dt} = a A \mathbf{u}$,
$\frac{d}{dt} \|u_h(t)\|_{L^2}^2 = 0$. -/
theorem theorem_B1_L2_stability {k N : ℕ} [NeZero N] (xa : ℝ) {h a t : ℝ} (hh : 0 < h)
    {u : ℝ → Fin N × Fin (k + 1) → ℝ}
    (hu : HasDerivAt u (a • (dgMatrix k N h *ᵥ u t)) t) :
    HasDerivAt (fun s ↦ dgL2NormSq xa h (dgModalReconstruct xa h (u s))) 0 t := by
  have hd := hasDerivAt_dgL2NormSq_modal xa hh hu
  have hzero : ∑ j : Fin N, ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h (a • (dgMatrix k N h *ᵥ u t)) j x *
          dgModalReconstruct xa h (u t) j x = 0 := by
    simp_rw [dgCellWeakForm_of_ode xa hh rfl]
    exact dgGlobalFluxTelescoping_eq_zero xa h a (u t)
  rwa [hzero, mul_zero] at hd

/-- Conservation of the broken $L^2$ norm squared along any global solution of the semi-discrete
central-flux DG transport scheme. -/
theorem dgL2NormSq_constant_along_semiDiscreteDG {k N : ℕ} [NeZero N] (xa : ℝ) {h a : ℝ}
    (hh : 0 < h) {u : ℝ → Fin N × Fin (k + 1) → ℝ}
    (hu : ∀ t : ℝ, HasDerivAt u (a • (dgMatrix k N h *ᵥ u t)) t) (t : ℝ) :
    dgL2NormSq xa h (dgModalReconstruct xa h (u t)) =
      dgL2NormSq xa h (dgModalReconstruct xa h (u 0)) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (theorem_B1_L2_stability xa hh (hu s)).differentiableAt)
    (fun s ↦ (theorem_B1_L2_stability xa hh (hu s)).deriv) t 0

/-! ### 2. Exact Error Energy Identity, Grönwall Lemma, and Theorem B.2 -/

/-- Periodic boundary agreement at cell interfaces: $q(x_{(j-1)+1/2}) = q(x_{j-1/2})$ whenever
$q$ has period $N h$. -/
lemma periodic_cellRight_sub_one {N : ℕ} [NeZero N] (xa h : ℝ) {q : ℝ → ℝ}
    (hper : Function.Periodic q ((N : ℝ) * h)) (j : Fin N) :
    q (uniformCellRight xa h (j - 1)) = q (uniformCellLeft xa h j) := by
  by_cases hj : j.1 = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    have hval : ((0 : Fin N) - 1).1 + 1 = N := by
      have hadd : ((0 : Fin N) - 1 + 1 : Fin N).1 = 0 := by rw [sub_add_cancel, Fin.val_zero]
      have hlt : ((0 : Fin N) - 1).1 < N := ((0 : Fin N) - 1).2
      by_cases hN1 : N = 1
      · omega
      · have hN2 : 1 < N := by have := NeZero.pos N; omega
        have h1 : (1 : Fin N).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hN2
        rw [Fin.val_add, h1] at hadd
        by_contra hne
        have hlt1 : ((0 : Fin N) - 1).1 + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt1] at hadd
        omega
    rw [uniformCellRight_def, uniformCellLeft_def, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    have hcast : (((0 : Fin N) - 1).1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hval
    rw [hcast]
    exact hper xa
  · have hval : (j - 1).1 + 1 = j.1 := by
      cases N with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ m =>
        have hsub : (j - 1).1 = j.1 - 1 := Fin.val_sub_one_of_ne_zero (fun h0 ↦ hj (by simp [h0]))
        omega
    rw [uniformCellRight_def, uniformCellLeft_def]
    have hcast : ((j - 1).1 : ℝ) + 1 = (j.1 : ℝ) := by exact_mod_cast hval
    rw [hcast]

/-- For a continuous $(N h)$-periodic function $q$, the central interface averages equal its
pointwise interface values. -/
lemma dgAvg_periodic_eq {N : ℕ} [NeZero N] (xa h : ℝ) {q : ℝ → ℝ}
    (hper : Function.Periodic q ((N : ℝ) * h)) (j : Fin N) :
    dgAvg xa h (fun _ ↦ q) j = q (uniformCellLeft xa h j) ∧
      dgAvg xa h (fun _ ↦ q) (j + 1) = q (uniformCellRight xa h j) := by
  constructor
  · rw [dgAvg_def, dgRightLimit_def, dgLeftLimit_def, periodic_cellRight_sub_one xa h hper j]
    ring
  · rw [dgAvg_def, dgRightLimit_def, dgLeftLimit_def, add_sub_cancel_right]
    have h1 := periodic_cellRight_sub_one xa h hper (j + 1)
    rw [add_sub_cancel_right] at h1
    rw [← h1]; ring

/-- Exact cellwise DG weak identity satisfied by a $C^1$ $(N h)$-periodic function $q$ under the
transport operator $-a \partial_x q$. -/
lemma exactTransport_cellWeakForm {k N : ℕ} [NeZero N] (xa h a : ℝ) {q : ℝ → ℝ}
    (hper : Function.Periodic q ((N : ℝ) * h)) (hq : ContDiff ℝ 1 q)
    (j : Fin N) (v : Fin N × Fin (k + 1) → ℝ) :
    ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
      (-a * deriv q x) * dgModalReconstruct xa h v j x =
      -a * dgAvg xa h (fun _ ↦ q) (j + 1) *
          dgModalReconstruct xa h v j (uniformCellRight xa h j) +
      a * dgAvg xa h (fun _ ↦ q) j *
          dgModalReconstruct xa h v j (uniformCellLeft xa h j) +
      a * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          q x * dgModalDeriv xa h v j x := by
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (a := uniformCellLeft xa h j) (b := uniformCellRight xa h j)
    (fun x _ ↦ (hq.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_dgModalReconstruct xa h v j x)
    ((hq.continuous_deriv (by decide)).intervalIntegrable _ _)
    ((continuous_dgModalDeriv xa h v j).intervalIntegrable _ _)
  have hi1 : IntervalIntegrable
      (fun x ↦ deriv q x * dgModalReconstruct xa h v j x) volume
      (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
    ((hq.continuous_deriv (by decide)).mul
      (continuous_dgModalReconstruct xa h v j)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x ↦ q x * dgModalDeriv xa h v j x) volume
      (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
    (hq.continuous.mul (continuous_dgModalDeriv xa h v j)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2] at hibp
  have hpull : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        (-a * deriv q x) * dgModalReconstruct xa h v j x =
      -a * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        deriv q x * dgModalReconstruct xa h v j x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
  have havg := dgAvg_periodic_eq xa h hper j
  rw [hpull, havg.1, havg.2]
  have hmul := congr_arg (-a * ·) hibp
  linarith

/-- Time derivative of the modal $L^2$-projection coefficients $t \mapsto P_k(u(t))$ equals
$P_k(\partial_t u(t))$ by differentiation under the interval integral sign. -/
theorem hasDerivAt_dgL2ProjCoeff {k N : ℕ} (xa h : ℝ) {u u_t : ℝ → ℝ → ℝ} (t : ℝ)
    (hcont_u : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hcont_ut : Continuous (fun p : ℝ × ℝ ↦ u_t p.1 p.2))
    (hderiv_u : ∀ s x, HasDerivAt (fun r ↦ u r x) (u_t s x) s) :
    HasDerivAt (fun s ↦ dgL2ProjCoeff k N xa h (u s))
      (dgL2ProjCoeff k N xa h (u_t t)) t := by
  have hint_deriv : ∀ (j : Fin N) (l : Fin (k + 1)),
      HasDerivAt (fun s ↦ ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          u s x * dgModalBasis xa h j l x)
        (∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          u_t t x * dgModalBasis xa h j l x) t := by
    intro j l
    let K : Set (ℝ × ℝ) :=
      Set.Icc (t - 1) (t + 1) ×ˢ Set.uIcc (uniformCellLeft xa h j) (uniformCellRight xa h j)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_uIcc
    have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ u_t p.1 p.2 * dgModalBasis xa h j l p.2) :=
      hcont_ut.mul ((continuous_dgModalBasis xa h j l).comp continuous_snd)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hnbhd : Set.Icc (t - 1) (t + 1) ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x ↦ u s x * dgModalBasis xa h j l x)
      (F' := fun s x ↦ u_t s x * dgModalBasis xa h j l x)
      (bound := fun _ ↦ M) (x₀ := t) (s := Set.Icc (t - 1) (t + 1)) hnbhd
      (Filter.Eventually.of_forall fun s ↦
        ((hcont_u.comp (continuous_const.prodMk continuous_id)).mul
          (continuous_dgModalBasis xa h j l)).aestronglyMeasurable)
      (((hcont_u.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_dgModalBasis xa h j l)).intervalIntegrable _ _)
      (((hcont_ut.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_dgModalBasis xa h j l)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x hx s hs ↦ hM (s, x) ⟨hs, Set.uIoc_subset_uIcc hx⟩)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun x _ s _ ↦ (hderiv_u s x).mul_const _)
    exact hres.2
  refine hasDerivAt_pi.mpr fun ⟨j, m⟩ ↦ ?_
  have heq : (fun s ↦ dgL2ProjCoeff k N xa h (u s) (j, m)) =
      fun s ↦ ∑ l : Fin (k + 1), (localMassMatrix k)⁻¹ m l *
        (h⁻¹ * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          u s x * dgModalBasis xa h j l x) := by
    funext s; simp only [dgL2ProjCoeff_def, mulVec, dotProduct]
  have hval : dgL2ProjCoeff k N xa h (u_t t) (j, m) =
      ∑ l : Fin (k + 1), (localMassMatrix k)⁻¹ m l *
        (h⁻¹ * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          u_t t x * dgModalBasis xa h j l x) := by
    simp only [dgL2ProjCoeff_def, mulVec, dotProduct]
  rw [heq, hval]
  exact HasDerivAt.fun_sum fun l _ ↦
    ((hint_deriv j l).const_mul h⁻¹).const_mul ((localMassMatrix k)⁻¹ m l)

/-- Exact semi-discrete DG error energy identity (Appendix B, Theorem B.2, L2369):
$\frac{1}{2}\frac{d}{dt}\|\tilde{e}_u(t)\|^2 = -\sum_j a \{P_k^\perp u(t)\}_j [\tilde{e}_u(t)]_j$,
where $\tilde{e}_u(t) = u_h(t) - P_k u(t)$. -/
theorem dgTransport_error_energy_deriv {k N : ℕ} [NeZero N] (xa : ℝ) {h a t : ℝ} (hh : 0 < h)
    {u : ℝ → ℝ → ℝ} {u_h : ℝ → Fin N × Fin (k + 1) → ℝ}
    (hper : Function.Periodic (u t) ((N : ℝ) * h)) (hu_c1 : ContDiff ℝ 1 (u t))
    (hproj : HasDerivAt (fun s ↦ dgL2ProjCoeff k N xa h (u s))
      (dgL2ProjCoeff k N xa h (fun x ↦ -a * deriv (u t) x)) t)
    (huh : HasDerivAt u_h (a • (dgMatrix k N h *ᵥ u_h t)) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * dgL2NormSq xa h
        (dgModalReconstruct xa h (u_h s - dgL2ProjCoeff k N xa h (u s))))
      (-∑ j : Fin N, a * dgAvg xa h (dgL2ProjError k N xa h (u t)) j *
        dgJump xa h (dgModalReconstruct xa h (u_h t - dgL2ProjCoeff k N xa h (u t))) j) t := by
  let eTilde : ℝ → Fin N × Fin (k + 1) → ℝ := fun s ↦ u_h s - dgL2ProjCoeff k N xa h (u s)
  let p_u : Fin N × Fin (k + 1) → ℝ := dgL2ProjCoeff k N xa h (u t)
  let u_t : ℝ → ℝ := fun x ↦ -a * deriv (u t) x
  let p_ut : Fin N × Fin (k + 1) → ℝ := dgL2ProjCoeff k N xa h u_t
  let eTilde' : Fin N × Fin (k + 1) → ℝ := a • (dgMatrix k N h *ᵥ u_h t) - p_ut
  have he_deriv : HasDerivAt eTilde eTilde' t := huh.sub hproj
  have hd := (hasDerivAt_dgL2NormSq_modal xa hh he_deriv).const_mul (1 / 2 : ℝ)
  have hhalf : (1 / 2 : ℝ) * (2 * ∑ j : Fin N,
        ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h eTilde' j x * dgModalReconstruct xa h (eTilde t) j x) =
      ∑ j : Fin N, ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h eTilde' j x * dgModalReconstruct xa h (eTilde t) j x := by ring
  rw [hhalf] at hd
  have hcell_eq : ∀ j : Fin N,
      ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h eTilde' j x * dgModalReconstruct xa h (eTilde t) j x =
      (-a * dgAvg xa h (dgModalReconstruct xa h (eTilde t)) (j + 1) *
          dgModalReconstruct xa h (eTilde t) j (uniformCellRight xa h j) +
        a * dgAvg xa h (dgModalReconstruct xa h (eTilde t)) j *
          dgModalReconstruct xa h (eTilde t) j (uniformCellLeft xa h j) +
        a * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h (eTilde t) j x * dgModalDeriv xa h (eTilde t) j x) +
      (a * dgAvg xa h (dgL2ProjError k N xa h (u t)) (j + 1) *
          dgLeftLimit xa h (dgModalReconstruct xa h (eTilde t)) (j + 1) -
        a * dgAvg xa h (dgL2ProjError k N xa h (u t)) j *
          dgRightLimit xa h (dgModalReconstruct xa h (eTilde t)) j) := by
    intro j
    have hsplit_lhs : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h eTilde' j x * dgModalReconstruct xa h (eTilde t) j x =
        (∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h (a • (dgMatrix k N h *ᵥ u_h t)) j x *
            dgModalReconstruct xa h (eTilde t) j x) -
        (∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h p_ut j x * dgModalReconstruct xa h (eTilde t) j x) := by
      have hexp : (fun x ↦ dgModalReconstruct xa h eTilde' j x *
            dgModalReconstruct xa h (eTilde t) j x) =
          fun x ↦ dgModalReconstruct xa h (a • (dgMatrix k N h *ᵥ u_h t)) j x *
              dgModalReconstruct xa h (eTilde t) j x -
            dgModalReconstruct xa h p_ut j x * dgModalReconstruct xa h (eTilde t) j x := by
        funext x; simp only [eTilde', dgModalReconstruct_sub]; ring
      rw [hexp]
      exact intervalIntegral.integral_sub
        (((continuous_dgModalReconstruct xa h _ j).mul
          (continuous_dgModalReconstruct xa h _ j)).intervalIntegrable _ _)
        (((continuous_dgModalReconstruct xa h _ j).mul
          (continuous_dgModalReconstruct xa h _ j)).intervalIntegrable _ _)
    have hproj_ut : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h p_ut j x * dgModalReconstruct xa h (eTilde t) j x =
        ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          u_t x * dgModalReconstruct xa h (eTilde t) j x := by
      have hut_cont : Continuous u_t := continuous_const.mul (hu_c1.continuous_deriv (by decide))
      have horth := dgL2Proj_orthogonal xa hh j hut_cont.continuousOn (eTilde t)
      have hsub : (fun x ↦ dgL2ProjError k N xa h u_t j x *
            dgModalReconstruct xa h (eTilde t) j x) =
          fun x ↦ u_t x * dgModalReconstruct xa h (eTilde t) j x -
            dgModalReconstruct xa h p_ut j x * dgModalReconstruct xa h (eTilde t) j x := by
        funext x; rw [dgL2ProjError_def]; ring
      have hi1 : IntervalIntegrable (fun x ↦ u_t x * dgModalReconstruct xa h (eTilde t) j x)
          volume (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
        (hut_cont.mul (continuous_dgModalReconstruct xa h (eTilde t) j)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun x ↦ dgModalReconstruct xa h p_ut j x * dgModalReconstruct xa h (eTilde t) j x)
          volume (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
        ((continuous_dgModalReconstruct xa h p_ut j).mul
          (continuous_dgModalReconstruct xa h (eTilde t) j)).intervalIntegrable _ _
      rw [hsub, intervalIntegral.integral_sub hi1 hi2] at horth
      linarith
    have horth_vol : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgL2ProjError k N xa h (u t) j x * dgModalDeriv xa h (eTilde t) j x = 0 := by
      simp_rw [dgModalDeriv_eq_reconstruct]
      exact dgL2Proj_orthogonal xa hh j hu_c1.continuous.continuousOn
        (dgModalDerivCoeff h (eTilde t))
    have hvol_split :
        (∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h (u_h t) j x * dgModalDeriv xa h (eTilde t) j x) -
        (∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          u t x * dgModalDeriv xa h (eTilde t) j x) =
        ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
          dgModalReconstruct xa h (eTilde t) j x * dgModalDeriv xa h (eTilde t) j x := by
      have hi1 : IntervalIntegrable
          (fun x ↦ dgModalReconstruct xa h (u_h t) j x * dgModalDeriv xa h (eTilde t) j x)
          volume (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
        ((continuous_dgModalReconstruct xa h (u_h t) j).mul
          (continuous_dgModalDeriv xa h (eTilde t) j)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x ↦ u t x * dgModalDeriv xa h (eTilde t) j x)
          volume (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
        (hu_c1.continuous.mul (continuous_dgModalDeriv xa h (eTilde t) j)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hexp : (fun x ↦ dgModalReconstruct xa h (u_h t) j x * dgModalDeriv xa h (eTilde t) j x -
            u t x * dgModalDeriv xa h (eTilde t) j x) =
          fun x ↦ dgModalReconstruct xa h (eTilde t) j x * dgModalDeriv xa h (eTilde t) j x -
            dgL2ProjError k N xa h (u t) j x * dgModalDeriv xa h (eTilde t) j x := by
        funext x; simp only [eTilde, dgModalReconstruct_sub, dgL2ProjError_def]; ring
      have hi3 : IntervalIntegrable
          (fun x ↦ dgModalReconstruct xa h (eTilde t) j x * dgModalDeriv xa h (eTilde t) j x)
          volume (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
        ((continuous_dgModalReconstruct xa h (eTilde t) j).mul
          (continuous_dgModalDeriv xa h (eTilde t) j)).intervalIntegrable _ _
      have hi4 : IntervalIntegrable
          (fun x ↦ dgL2ProjError k N xa h (u t) j x * dgModalDeriv xa h (eTilde t) j x)
          volume (uniformCellLeft xa h j) (uniformCellRight xa h j) := by
        have hcont_err : Continuous (dgL2ProjError k N xa h (u t) j) := by
          have : dgL2ProjError k N xa h (u t) j =
              fun x ↦ u t x - dgModalReconstruct xa h (dgL2ProjCoeff k N xa h (u t)) j x :=
            funext fun x ↦ dgL2ProjError_def k N xa h (u t) j x
          rw [this]
          exact hu_c1.continuous.sub (continuous_dgModalReconstruct xa h _ j)
        exact (hcont_err.mul (continuous_dgModalDeriv xa h (eTilde t) j)).intervalIntegrable _ _
      rw [hexp, intervalIntegral.integral_sub hi3 hi4, horth_vol, sub_zero]
    have havg_split : ∀ i : Fin N,
        dgAvg xa h (dgModalReconstruct xa h (u_h t)) i - dgAvg xa h (fun _ ↦ u t) i =
        dgAvg xa h (dgModalReconstruct xa h (eTilde t)) i -
          dgAvg xa h (dgL2ProjError k N xa h (u t)) i := fun i ↦ by
      simp only [dgAvg_def, dgRightLimit_def, dgLeftLimit_def, eTilde, dgModalReconstruct_sub,
        dgL2ProjError_def]; ring
    rw [hsplit_lhs, hproj_ut, dgCellWeakForm_of_ode xa hh rfl j (eTilde t),
      exactTransport_cellWeakForm xa h a hper hu_c1 j (eTilde t)]
    have hLR1 : dgLeftLimit xa h (dgModalReconstruct xa h (eTilde t)) (j + 1) =
        dgModalReconstruct xa h (eTilde t) j (uniformCellRight xa h j) := by
      rw [dgLeftLimit_def, add_sub_cancel_right]
    have hLR2 : dgRightLimit xa h (dgModalReconstruct xa h (eTilde t)) j =
        dgModalReconstruct xa h (eTilde t) j (uniformCellLeft xa h j) :=
      dgRightLimit_def xa h _ j
    rw [hLR1, hLR2]
    have ha1 := havg_split (j + 1)
    have ha2 := havg_split j
    have hmul1 :=
      congr_arg (-a * dgModalReconstruct xa h (eTilde t) j (uniformCellRight xa h j) * ·) ha1
    have hmul2 :=
      congr_arg (a * dgModalReconstruct xa h (eTilde t) j (uniformCellLeft xa h j) * ·) ha2
    have hmul3 := congr_arg (a * ·) hvol_split
    linarith
  have hsum_eq : ∑ j : Fin N, ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h eTilde' j x * dgModalReconstruct xa h (eTilde t) j x =
      -∑ j : Fin N, a * dgAvg xa h (dgL2ProjError k N xa h (u t)) j *
        dgJump xa h (dgModalReconstruct xa h (eTilde t)) j := by
    simp_rw [hcell_eq]
    rw [Finset.sum_add_distrib, dgGlobalFluxTelescoping_eq_zero xa h a (eTilde t), zero_add,
      Finset.sum_sub_distrib]
    have hshift : ∑ j : Fin N, a * dgAvg xa h (dgL2ProjError k N xa h (u t)) (j + 1) *
          dgLeftLimit xa h (dgModalReconstruct xa h (eTilde t)) (j + 1) =
        ∑ j : Fin N, a * dgAvg xa h (dgL2ProjError k N xa h (u t)) j *
          dgLeftLimit xa h (dgModalReconstruct xa h (eTilde t)) j :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ (fun _ ↦ rfl)
    rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [dgJump_def]; ring
  rwa [hsum_eq] at hd

/-- Elementary integrating-factor Grönwall inequality: if $y'(t) \le \alpha y(t) + \beta$ on
$[0, T]$ with $\alpha, \beta, T \ge 0$, then $y(T) \le e^{\alpha T} (y(0) + \beta T)$. -/
theorem gronwall_of_hasDerivAt {y y' : ℝ → ℝ} {α β T : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 T, y' t ≤ α * y t + β) :
    y T ≤ Real.exp (α * T) * (y 0 + β * T) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * y t - β * t
  have hg_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt g (Real.exp (-α * t) * (y' t - α * y t) - β) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      simpa [mul_comm] using hlin.exp
    have hmul := hexp.mul (hderiv t ht)
    have hlin2 : HasDerivAt (fun s : ℝ ↦ β * s) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    have hsub := hmul.sub hlin2
    have hval : -α * Real.exp (-α * t) * y t + Real.exp (-α * t) * y' t - β =
        Real.exp (-α * t) * (y' t - α * y t) - β := by ring
    rwa [hval] at hsub
  have hg_anti : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' : t ∈ Set.Icc 0 T := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hexp_le : Real.exp (-α * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht'.1])
        have h1 : Real.exp (-α * t) * (y' t - α * y t) ≤ Real.exp (-α * t) * β :=
          mul_le_mul_of_nonneg_left (by linarith [hineq t ht']) (Real.exp_nonneg _)
        have h2 : Real.exp (-α * t) * β ≤ 1 * β := mul_le_mul_of_nonneg_right hexp_le hβ
        linarith
  have hle := hg_anti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [g, mul_zero, Real.exp_zero, one_mul, sub_zero] at hle
  have hstep : Real.exp (-α * T) * y T ≤ y 0 + β * T := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg (α * T))
  have hcancel : Real.exp (α * T) * (Real.exp (-α * T) * y T) = y T := by
    rw [← mul_assoc, ← Real.exp_add, show α * T + -α * T = 0 by ring, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

/-- Cauchy–Schwarz bound on the interface average–jump pairing in terms of trace norms:
$|\sum_j a \{w\}_j [v]_j| \le |a| \|w\|_\Gamma \|v\|_\Gamma$. -/
lemma abs_sum_avg_jump_le {N : ℕ} [NeZero N] (xa h a : ℝ) (w v : Fin N → ℝ → ℝ) :
    |-∑ j : Fin N, a * dgAvg xa h w j * dgJump xa h v j| ≤
      |a| * dgTraceNorm xa h w * dgTraceNorm xa h v := by
  rw [abs_neg]
  have h1 : |∑ j : Fin N, a * dgAvg xa h w j * dgJump xa h v j| ≤
      |a| * ∑ j : Fin N, |dgAvg xa h w j| * |dgJump xa h v j| := by
    calc |∑ j : Fin N, a * dgAvg xa h w j * dgJump xa h v j|
        ≤ ∑ j : Fin N, |a * dgAvg xa h w j * dgJump xa h v j| := Finset.abs_sum_le_sum_abs _ _
      _ = |a| * ∑ j : Fin N, |dgAvg xa h w j| * |dgJump xa h v j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_mul, mul_assoc]
  have havg_sq : ∑ j : Fin N, |dgAvg xa h w j| ^ 2 ≤ (1 / 2 : ℝ) * dgTraceNormSq xa h w := by
    rw [dgTraceNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sq_abs, dgAvg_def]; nlinarith [sq_nonneg (dgRightLimit xa h w j - dgLeftLimit xa h w j)]
  have hjump_sq : ∑ j : Fin N, |dgJump xa h v j| ^ 2 ≤ 2 * dgTraceNormSq xa h v := by
    rw [dgTraceNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sq_abs, dgJump_def]; nlinarith [sq_nonneg (dgRightLimit xa h v j + dgLeftLimit xa h v j)]
  have hcs : (∑ j : Fin N, |dgAvg xa h w j| * |dgJump xa h v j|) ^ 2 ≤
      dgTraceNormSq xa h w * dgTraceNormSq xa h v := by
    have h0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun j ↦ |dgAvg xa h w j|) (fun j ↦ |dgJump xa h v j|)
    have hprod : (∑ j : Fin N, |dgAvg xa h w j| ^ 2) * (∑ j : Fin N, |dgJump xa h v j| ^ 2) ≤
        ((1 / 2 : ℝ) * dgTraceNormSq xa h w) * (2 * dgTraceNormSq xa h v) :=
      mul_le_mul havg_sq hjump_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (by norm_num) (dgTraceNormSq_nonneg xa h w))
    linarith
  have hsqrt : ∑ j : Fin N, |dgAvg xa h w j| * |dgJump xa h v j| ≤
      dgTraceNorm xa h w * dgTraceNorm xa h v := by
    rw [dgTraceNorm_def, dgTraceNorm_def]
    exact (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.trans_le <|
      (Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_mul (dgTraceNormSq_nonneg xa h w) _)
  exact h1.trans <| (mul_le_mul_of_nonneg_left hsqrt (abs_nonneg a)).trans_eq (mul_assoc _ _ _).symm

/-- Theorem B.2 (general periodic transport solution, Appendix B, L2338–2380): for any smooth
$L$-periodic solution $u$ of $\partial_t u + a \partial_x u = 0$ with uniformly bounded
$\|\partial_x^{k+1} u(t)\|_{L^2([x_a, x_a + L])}^2 \le M$, there exists $C > 0$ independent of
$N$, $h = L / N$, $t \in [0, T]$, and $u_h$ such that
$\|u(t) - u_h(t)\|_{L^2} \le C (L / N)^k$. -/
theorem theorem_B2_L2_error_general (k : ℕ) {L T xa a M : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hM : 0 ≤ M) {u : ℝ → ℝ → ℝ}
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) L)
    (hsmooth : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (k + 1) (u t))
    (hderiv_t : ∀ s x, HasDerivAt (fun r ↦ u r x) (-a * deriv (u s) x) s)
    (hcont_u : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hcont_dx : Continuous (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2))
    (hbound : ∀ t ∈ Set.Icc 0 T, ∫ x in xa..xa + L, iteratedDeriv (k + 1) (u t) x ^ 2 ≤ M) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (u_h : ℝ → Fin N × Fin (k + 1) → ℝ),
      u_h 0 = dgL2ProjCoeff k N xa (L / N) (u 0) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt u_h (a • (dgMatrix k N (L / N) *ᵥ u_h t)) t) →
      ∀ t ∈ Set.Icc 0 T,
        dgL2Norm xa (L / N) (fun j x ↦ u t x - dgModalReconstruct xa (L / N) (u_h t) j x) ≤
          C * (L / N) ^ k := by
  obtain ⟨C₁, hC₁, hinv⟩ := lemma_B1_inverse_inequality k
  obtain ⟨C₂, hC₂, hproj_glob⟩ := lemma_B2_proj_error_global k
  obtain ⟨C₃, hC₃, hproj_tr⟩ := lemma_B2_proj_trace k
  let β₀ : ℝ := a ^ 2 * C₁ * C₃ ^ 2 * M
  let C : ℝ := C₂ * L * Real.sqrt M + Real.sqrt (Real.exp T * (β₀ * T)) + 1
  refine ⟨C, by positivity, ?_⟩
  intro N _ u_h hinit hode t ht
  set h : ℝ := L / N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hh : 0 < h := div_pos hL hNpos
  have hNh : (N : ℝ) * h = L := mul_div_cancel₀ L hNpos.ne'
  have hh_le_L : h ≤ L := div_le_self hL.le (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N))
  let eTilde : ℝ → Fin N × Fin (k + 1) → ℝ := fun s ↦ u_h s - dgL2ProjCoeff k N xa h (u s)
  let y : ℝ → ℝ := fun s ↦ dgL2NormSq xa h (dgModalReconstruct xa h (eTilde s))
  let y' : ℝ → ℝ := fun s ↦
    2 * (-∑ j : Fin N, a * dgAvg xa h (dgL2ProjError k N xa h (u s)) j *
      dgJump xa h (dgModalReconstruct xa h (eTilde s)) j)
  have hcont_ut : Continuous (fun p : ℝ × ℝ ↦ -a * deriv (u p.1) p.2) :=
    continuous_const.mul hcont_dx
  have hd_u : ∀ s ∈ Set.Icc 0 T,
      dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) (u s)) ≤ Real.sqrt M := by
    intro s hs
    rw [dgL2Norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgL2NormSq_def]
    have hcont_d : Continuous (fun x ↦ iteratedDeriv (k + 1) (u s) x ^ 2) :=
      ((hsmooth s hs).continuous_iteratedDeriv (k + 1) (by simp)).pow 2
    have hsum := sum_cell_intervalIntegral (N := N) xa h hcont_d
    rw [hNh] at hsum
    simp_rw [cellL2NormSq_def]
    exact hsum.le.trans (hbound s hs)
  have hy_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt y (y' s) s := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hu_c1 : ContDiff ℝ 1 (u s) := (hsmooth s hsT).of_le (by simp)
    have hper_s : Function.Periodic (u s) ((N : ℝ) * h) := by rw [hNh]; exact hper s hsT
    have hproj_s := hasDerivAt_dgL2ProjCoeff (k := k) (N := N) xa h s hcont_u hcont_ut hderiv_t
    have he := dgTransport_error_energy_deriv xa hh hper_s hu_c1 hproj_s (hode s hsT)
    simpa only [y, y', ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using
      he.const_mul 2
  have hy_ineq : ∀ s ∈ Set.Icc 0 t, y' s ≤ 1 * y s + β₀ * h ^ (2 * k) := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hpair := abs_sum_avg_jump_le xa h a (dgL2ProjError k N xa h (u s))
      (dgModalReconstruct xa h (eTilde s))
    have hinv_s : h * dgTraceNormSq xa h (dgModalReconstruct xa h (eTilde s)) ≤ C₁ * y s := by
      have h0 := hinv (xa := xa) hh (eTilde s)
      have hnn : 0 ≤ h ^ 2 * dgL2NormSq xa h (dgModalDeriv xa h (eTilde s)) :=
        mul_nonneg (sq_nonneg h) (dgL2NormSq_nonneg xa hh.le _)
      linarith
    have htr_eta : dgTraceNorm xa h (dgL2ProjError k N xa h (u s)) ≤
        C₃ * h ^ ((k : ℝ) + 1 / 2) * Real.sqrt M :=
      (hproj_tr (xa := xa) hh (hsmooth s hsT)).trans
        (mul_le_mul_of_nonneg_left (hd_u s hsT) (by positivity))
    have htr_eta_sq : dgTraceNormSq xa h (dgL2ProjError k N xa h (u s)) ≤
        C₃ ^ 2 * h ^ (2 * k + 1) * M := by
      have hsq := pow_le_pow_left₀ (by rw [dgTraceNorm_def]; exact Real.sqrt_nonneg _) htr_eta 2
      have hrpow : (h ^ ((k : ℝ) + 1 / 2)) ^ 2 = h ^ (2 * k + 1) := by
        rw [← Real.rpow_natCast (h ^ ((k : ℝ) + 1 / 2)) 2, ← Real.rpow_mul hh.le,
          show ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [dgTraceNorm_def, Real.sq_sqrt (dgTraceNormSq_nonneg xa h _), mul_pow, mul_pow,
        hrpow, Real.sq_sqrt hM] at hsq
      exact hsq
    have htr_prod_sq :
        (dgTraceNorm xa h (dgL2ProjError k N xa h (u s)) *
          dgTraceNorm xa h (dgModalReconstruct xa h (eTilde s))) ^ 2 ≤
        (C₁ * C₃ ^ 2 * M * h ^ (2 * k)) * y s := by
      rw [mul_pow, dgTraceNorm_def, dgTraceNorm_def,
        Real.sq_sqrt (dgTraceNormSq_nonneg xa h _), Real.sq_sqrt (dgTraceNormSq_nonneg xa h _)]
      have hdiv : dgTraceNormSq xa h (dgL2ProjError k N xa h (u s)) *
            dgTraceNormSq xa h (dgModalReconstruct xa h (eTilde s)) =
          (h⁻¹ * dgTraceNormSq xa h (dgL2ProjError k N xa h (u s))) *
            (h * dgTraceNormSq xa h (dgModalReconstruct xa h (eTilde s))) := by
        field_simp [hh.ne']
      rw [hdiv]
      have hleft : h⁻¹ * dgTraceNormSq xa h (dgL2ProjError k N xa h (u s)) ≤
          C₃ ^ 2 * M * h ^ (2 * k) := by
        have h1 := mul_le_mul_of_nonneg_left htr_eta_sq (inv_nonneg.mpr hh.le)
        have hpow : h⁻¹ * (C₃ ^ 2 * h ^ (2 * k + 1) * M) = C₃ ^ 2 * M * h ^ (2 * k) := by
          rw [pow_succ']; field_simp [hh.ne']; ring
        rwa [hpow] at h1
      have hprod := mul_le_mul hleft hinv_s
        (mul_nonneg hh.le (dgTraceNormSq_nonneg xa h _)) (by positivity)
      linarith
    have hy_nn : 0 ≤ y s := dgL2NormSq_nonneg xa hh.le _
    have htr_prod : dgTraceNorm xa h (dgL2ProjError k N xa h (u s)) *
          dgTraceNorm xa h (dgModalReconstruct xa h (eTilde s)) ≤
        Real.sqrt (C₁ * C₃ ^ 2 * M * h ^ (2 * k)) * Real.sqrt (y s) := by
      have hsq := Real.sqrt_le_sqrt htr_prod_sq
      have htr_nn : 0 ≤ dgTraceNorm xa h (dgL2ProjError k N xa h (u s)) *
          dgTraceNorm xa h (dgModalReconstruct xa h (eTilde s)) :=
        mul_nonneg (by rw [dgTraceNorm_def]; exact Real.sqrt_nonneg _)
          (by rw [dgTraceNorm_def]; exact Real.sqrt_nonneg _)
      rwa [Real.sqrt_sq htr_nn, Real.sqrt_mul (by positivity)] at hsq
    have hyoung : 2 * (|a| * (Real.sqrt (C₁ * C₃ ^ 2 * M * h ^ (2 * k)) * Real.sqrt (y s))) ≤
        y s + β₀ * h ^ (2 * k) := by
      have hsq : 0 ≤ (Real.sqrt (y s) - |a| * Real.sqrt (C₁ * C₃ ^ 2 * M * h ^ (2 * k))) ^ 2 :=
        sq_nonneg _
      have h1 : (Real.sqrt (y s)) ^ 2 = y s := Real.sq_sqrt hy_nn
      have h2 : (|a| * Real.sqrt (C₁ * C₃ ^ 2 * M * h ^ (2 * k))) ^ 2 = β₀ * h ^ (2 * k) := by
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; simp only [β₀]; ring
      nlinarith
    have hle1 : y' s ≤ 2 * (|a| * dgTraceNorm xa h (dgL2ProjError k N xa h (u s)) *
        dgTraceNorm xa h (dgModalReconstruct xa h (eTilde s))) := by
      have habs : -∑ j : Fin N, a * dgAvg xa h (dgL2ProjError k N xa h (u s)) j *
            dgJump xa h (dgModalReconstruct xa h (eTilde s)) j ≤
          |-∑ j : Fin N, a * dgAvg xa h (dgL2ProjError k N xa h (u s)) j *
            dgJump xa h (dgModalReconstruct xa h (eTilde s)) j| := le_abs_self _
      linarith
    have hle2 : 2 * (|a| * dgTraceNorm xa h (dgL2ProjError k N xa h (u s)) *
          dgTraceNorm xa h (dgModalReconstruct xa h (eTilde s))) ≤
        2 * (|a| * (Real.sqrt (C₁ * C₃ ^ 2 * M * h ^ (2 * k)) * Real.sqrt (y s))) := by
      rw [mul_assoc |a|]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr_prod (abs_nonneg a))
        (by norm_num)
    linarith
  have hgron := gronwall_of_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1) (by positivity) ht.1
    hy_deriv hy_ineq
  have hy0 : y 0 = 0 := by
    have he0 : eTilde 0 = 0 := sub_eq_zero.mpr hinit
    simp only [y, he0, dgL2NormSq_modal_eq_mass xa hh, Matrix.mulVec_zero, dotProduct_zero,
      mul_zero]
  rw [hy0, zero_add, one_mul] at hgron
  have heTilde_le : dgL2Norm xa h (dgModalReconstruct xa h (eTilde t)) ≤
      Real.sqrt (Real.exp T * (β₀ * T)) * h ^ k := by
    have hexp_le : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
    have hsq_le : y t ≤ Real.exp T * (β₀ * T) * (h ^ k) ^ 2 := by
      have hpow : h ^ (2 * k) = (h ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      have hβ₀_nn : 0 ≤ β₀ := by positivity
      have hhk2_nn : 0 ≤ h ^ (2 * k) := pow_nonneg hh.le _
      have h1 : β₀ * h ^ (2 * k) * t ≤ β₀ * h ^ (2 * k) * T :=
        mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hβ₀_nn hhk2_nn)
      have h2 : Real.exp t * (β₀ * h ^ (2 * k) * t) ≤ Real.exp T * (β₀ * h ^ (2 * k) * T) :=
        mul_le_mul hexp_le h1 (mul_nonneg (mul_nonneg hβ₀_nn hhk2_nn) ht.1) (Real.exp_nonneg _)
      have h3 := hgron.trans h2
      rw [hpow] at h3
      linarith
    rw [dgL2Norm_def]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq_le
  have hcont_eta : ∀ j : Fin N, Continuous (dgL2ProjError k N xa h (u t) j) := fun j ↦ by
    have : dgL2ProjError k N xa h (u t) j =
        fun x ↦ u t x - dgModalReconstruct xa h (dgL2ProjCoeff k N xa h (u t)) j x :=
      funext fun x ↦ dgL2ProjError_def k N xa h (u t) j x
    rw [this]; exact (hsmooth t ht).continuous.sub (continuous_dgModalReconstruct xa h _ j)
  have heta_le : dgL2Norm xa h (dgL2ProjError k N xa h (u t)) ≤
      C₂ * L * Real.sqrt M * h ^ k := by
    have h0 := hproj_glob (N := N) (xa := xa) hh (hsmooth t ht)
    have hnn1 : 0 ≤ h * dgL2Norm xa h
        (fun j x ↦ deriv (u t) x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h (u t)) j x) :=
      mul_nonneg hh.le (by rw [dgL2Norm_def]; exact Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ Real.sqrt h * dgLInfNorm xa h (dgL2ProjError k N xa h (u t)) := by
      refine mul_nonneg (Real.sqrt_nonneg h) ?_
      rw [dgLInfNorm_def]
      have h0j : (0 : Fin N) ∈ Finset.univ := Finset.mem_univ 0
      exact (cellLInfNorm_nonneg xa hh.le 0 (hcont_eta 0).continuousOn).trans
        (Finset.le_sup' (fun j ↦ cellLInfNorm xa h j (dgL2ProjError k N xa h (u t) j)) h0j)
    have h1 : dgL2Norm xa h (dgL2ProjError k N xa h (u t)) ≤
        C₂ * h ^ (k + 1) * Real.sqrt M :=
      (by linarith : dgL2Norm xa h (dgL2ProjError k N xa h (u t)) ≤ _).trans
        (mul_le_mul_of_nonneg_left (hd_u t ht) (by positivity))
    have hpow : h ^ (k + 1) ≤ L * h ^ k := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hh_le_L (by positivity)
    exact h1.trans <| (by
      have h2 := mul_le_mul_of_nonneg_left hpow hC₂.le
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg M)
      linarith : C₂ * h ^ (k + 1) * Real.sqrt M ≤ C₂ * L * Real.sqrt M * h ^ k)
  have hsplit : (fun j x ↦ u t x - dgModalReconstruct xa h (u_h t) j x) =
      fun j x ↦ dgL2ProjError k N xa h (u t) j x - dgModalReconstruct xa h (eTilde t) j x := by
    funext j x; simp only [dgL2ProjError_def, eTilde, dgModalReconstruct_sub]; ring
  rw [hsplit]
  have htri := dgL2Norm_sub_le xa hh.le (fun j ↦ (hcont_eta j).continuousOn)
    (fun j ↦ (continuous_dgModalReconstruct xa h (eTilde t) j).continuousOn)
  have hhk_nn : 0 ≤ h ^ k := pow_nonneg hh.le k
  simp only [C]
  nlinarith

/-- Theorem B.2 specialized to the exact linear transport solution $u(t, x) = u_0(x - a t)$
with smooth periodic initial data $u_0 \in C^{k+1}(\mathbb{R})$ of period $L > 0$. -/
theorem theorem_B2_L2_error (k : ℕ) {L T xa a : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ (k + 1) u₀) (hper : Function.Periodic u₀ L) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (u_h : ℝ → Fin N × Fin (k + 1) → ℝ),
      u_h 0 = dgL2ProjCoeff k N xa (L / N) u₀ →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt u_h (a • (dgMatrix k N (L / N) *ᵥ u_h t)) t) →
      ∀ t ∈ Set.Icc 0 T,
        dgL2Norm xa (L / N)
          (fun j x ↦ u₀ (x - a * t) - dgModalReconstruct xa (L / N) (u_h t) j x) ≤
          C * (L / N) ^ k := by
  let u : ℝ → ℝ → ℝ := fun t x ↦ u₀ (x - a * t)
  let M : ℝ := ∫ x in (0 : ℝ)..L, iteratedDeriv (k + 1) u₀ x ^ 2
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hper_iter : ∀ n : ℕ, Function.Periodic (iteratedDeriv n u₀) L := by
    intro n
    induction n with
    | zero => simpa using hper
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ, ← deriv_comp_add_const]
      have heq : (fun y ↦ iteratedDeriv n u₀ (y + L)) = iteratedDeriv n u₀ := funext ih
      rw [heq]
  have hper_u : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) L := fun t _ x ↦ by
    simp only [u, add_sub_right_comm]; exact hper (x - a * t)
  have hsmooth_u : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (k + 1) (u t) := fun t _ ↦
    hu₀.comp (contDiff_id.sub contDiff_const)
  have hderiv_t : ∀ s x, HasDerivAt (fun r ↦ u r x) (-a * deriv (u s) x) s := fun s x ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ x - a * r) (-a) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ a * r) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      simpa using (hasDerivAt_const s x).fun_sub h1
    have hu₀_d : HasDerivAt u₀ (deriv u₀ (x - a * s)) (x - a * s) :=
      (hu₀.differentiable (by simp) _).hasDerivAt
    have hcomp := hu₀_d.comp s hlin
    have hdx : deriv (u s) x = deriv u₀ (x - a * s) := by
      simpa [u] using deriv_comp_sub_const (f := u₀) (a := a * s) (x := x)
    have hval : deriv u₀ (x - a * s) * -a = -a * deriv (u s) x := by rw [hdx]; ring
    simpa [u, Function.comp_def, hval] using hcomp
  have hcont_u : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    hu₀.continuous.comp (continuous_snd.sub (continuous_const.mul continuous_fst))
  have hcont_dx : Continuous (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) = fun p ↦ deriv u₀ (p.2 - a * p.1) := by
      funext p; simpa [u] using deriv_comp_sub_const (f := u₀) (a := a * p.1) (x := p.2)
    rw [heq]
    exact (hu₀.continuous_deriv (by simp)).comp
      (continuous_snd.sub (continuous_const.mul continuous_fst))
  have hbound : ∀ t ∈ Set.Icc 0 T, ∫ x in xa..xa + L, iteratedDeriv (k + 1) (u t) x ^ 2 ≤ M := by
    intro t _
    have hiter : ∀ x, iteratedDeriv (k + 1) (u t) x = iteratedDeriv (k + 1) u₀ (x - a * t) :=
      fun x ↦ congr_fun (iteratedDeriv_comp_sub_const (n := k + 1) (f := u₀) (s := a * t)) x
    simp_rw [hiter]
    have hshift := intervalIntegral.integral_comp_sub_right
      (f := fun y : ℝ ↦ iteratedDeriv (k + 1) u₀ y ^ 2) (a := xa) (b := xa + L) (a * t)
    rw [hshift, add_sub_right_comm]
    have hper_sq : Function.Periodic (fun y : ℝ ↦ iteratedDeriv (k + 1) u₀ y ^ 2) L := fun y ↦ by
      dsimp only; rw [hper_iter (k + 1) y]
    have hper_int := hper_sq.intervalIntegral_add_eq (xa - a * t) 0
    simp only [zero_add] at hper_int
    exact hper_int.le
  obtain ⟨C, hC, hmain⟩ := theorem_B2_L2_error_general k hL hT hM hper_u hsmooth_u
    hderiv_t hcont_u hcont_dx hbound
  refine ⟨C, hC, fun N _ u_h hinit hode t ht ↦ ?_⟩
  have hu0 : u 0 = u₀ := by funext x; simp [u]
  rw [← hu0] at hinit
  exact hmain N u_h hinit hode t ht

/-! ### 3. Exponential-DG Exactness and Proposition 2 -/

/-- One time step of the exponential-DG scheme for 1D linear transport $\partial_t u + a \partial_x
u = 0$: $\mathbf{u}^{n+1} = \exp(a \Delta t A) \mathbf{u}^n$. -/
def expDGTransportStep (k N : ℕ) [NeZero N] (a dx dt : ℝ)
    (u : Fin N × Fin (k + 1) → ℝ) : Fin N × Fin (k + 1) → ℝ :=
  NormedSpace.exp ((a * dt) • dgMatrix k N dx) *ᵥ u

/-- Definitional unfolding of `expDGTransportStep`. -/
lemma expDGTransportStep_def (k N : ℕ) [NeZero N] (a dx dt : ℝ)
    (u : Fin N × Fin (k + 1) → ℝ) :
    expDGTransportStep k N a dx dt u = NormedSpace.exp ((a * dt) • dgMatrix k N dx) *ᵥ u := by rfl

/-- $n$-step exponential-DG iteration $\mathbf{u}^n = (\exp(a \Delta t A))^n \mathbf{u}^0$. -/
def expDGTransportIter (k N : ℕ) [NeZero N] (a dx dt : ℝ)
    (u0 : Fin N × Fin (k + 1) → ℝ) (n : ℕ) : Fin N × Fin (k + 1) → ℝ :=
  (expDGTransportStep k N a dx dt)^[n] u0

/-- Exact agreement of the discrete exponential-DG iteration with the exact semi-discrete flow
$\mathbf{u}^n = \exp(a (n \Delta t) A) \mathbf{u}^0$. -/
theorem expDGTransportIter_eq_exact_semiDiscrete (k N : ℕ) [NeZero N]
    (a dx dt : ℝ) (u0 : Fin N × Fin (k + 1) → ℝ) (n : ℕ) :
    expDGTransportIter k N a dx dt u0 n =
      NormedSpace.exp ((a * ((n : ℝ) * dt)) • dgMatrix k N dx) *ᵥ u0 := by
  induction n with
  | zero =>
    simp [expDGTransportIter, NormedSpace.exp_zero, one_mulVec]
  | succ n ih =>
    rw [expDGTransportIter, Function.iterate_succ_apply', ← expDGTransportIter, ih,
      expDGTransportStep_def, mulVec_mulVec]
    have hcomm : Commute ((a * dt) • dgMatrix k N dx)
        ((a * ((n : ℝ) * dt)) • dgMatrix k N dx) :=
      (Commute.refl (dgMatrix k N dx)).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    have hcoef : a * dt + a * ((n : ℝ) * dt) = a * (((n + 1 : ℕ) : ℝ) * dt) := by
      push_cast; ring
    rw [hcoef]

/-- The matrix-exponential flow $t \mapsto \exp(a t A) \mathbf{u}_0$ solves the semi-discrete DG
ODE $\frac{d\mathbf{u}}{dt} = a A \mathbf{u}$. -/
theorem hasDerivAt_expDGTransportCurve (k N : ℕ) [NeZero N] (a dx : ℝ)
    (u0 : Fin N × Fin (k + 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((a * s) • dgMatrix k N dx) *ᵥ u0)
      (a • (dgMatrix k N dx *ᵥ (NormedSpace.exp ((a * t) • dgMatrix k N dx) *ᵥ u0))) t := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ := a • dgMatrix k N dx
  let ψ : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ →ₗ[ℝ]
      (Fin N × Fin (k + 1) → ℝ) :=
    { toFun := fun M ↦ M *ᵥ u0
      map_add' := fun A B ↦ Matrix.add_mulVec A B u0
      map_smul' := fun r A ↦ Matrix.smul_mulVec r A u0 }
  let ψc : Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ →L[ℝ]
      (Fin N × Fin (k + 1) → ℝ) :=
    ⟨ψ, LinearMap.continuous_of_finiteDimensional ψ⟩
  have hd := ψc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_real_smul_left L t)
  have hval : ψc (L * NormedSpace.exp (t • L)) =
      a • (dgMatrix k N dx *ᵥ (NormedSpace.exp ((a * t) • dgMatrix k N dx) *ᵥ u0)) := by
    change (a • dgMatrix k N dx * NormedSpace.exp (t • (a • dgMatrix k N dx))) *ᵥ u0 = _
    rw [smul_smul, mul_comm t a, Matrix.smul_mul, Matrix.smul_mulVec, ← mulVec_mulVec]
  have hd' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((a * s) • dgMatrix k N dx) *ᵥ u0)
      (ψc (L * NormedSpace.exp (t • L))) t := by
    convert hd using 1
    funext s
    change NormedSpace.exp ((a * s) • dgMatrix k N dx) *ᵥ u0 =
      NormedSpace.exp (s • (a • dgMatrix k N dx)) *ᵥ u0
    rw [smul_smul, mul_comm s a]
  rwa [hval] at hd'

/-- Proposition 2 (`exponentialDG.tex`, L343–355): uniform $O(\Delta x^k)$ $L^2$-norm error
estimate for the exponential-DG scheme applied to the 1D periodic linear transport equation
with smooth initial data $u_0 \in C^{k+1}(\mathbb{R})$. -/
theorem proposition2_expDG_L2_error (k : ℕ) {L T xa a : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ (k + 1) u₀) (hper : Function.Periodic u₀ L) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] {dt : ℝ} (_ : 0 < dt) (n : ℕ),
      (n : ℝ) * dt ≤ T →
      dgL2Norm xa (L / N)
        (fun j x ↦ u₀ (x - a * ((n : ℝ) * dt)) -
          dgModalReconstruct xa (L / N)
            (expDGTransportIter k N a (L / N) dt (dgL2ProjCoeff k N xa (L / N) u₀) n) j x) ≤
        C * (L / N) ^ k := by
  obtain ⟨C, hC, hB2⟩ := theorem_B2_L2_error k (xa := xa) (a := a) hL hT hu₀ hper
  refine ⟨C, hC, fun N _ dt hdt n hnT ↦ ?_⟩
  let u0 : Fin N × Fin (k + 1) → ℝ := dgL2ProjCoeff k N xa (L / N) u₀
  let u_h : ℝ → Fin N × Fin (k + 1) → ℝ :=
    fun s ↦ NormedSpace.exp ((a * s) • dgMatrix k N (L / N)) *ᵥ u0
  have hinit : u_h 0 = u0 := by simp [u_h, NormedSpace.exp_zero, one_mulVec]
  have hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt u_h (a • (dgMatrix k N (L / N) *ᵥ u_h t)) t :=
    fun t _ ↦ hasDerivAt_expDGTransportCurve k N a (L / N) u0 t
  have ht_mem : (n : ℝ) * dt ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hdt.le, hnT⟩
  have herr := hB2 N u_h hinit hode ((n : ℝ) * dt) ht_mem
  dsimp only [u_h] at herr
  rwa [← expDGTransportIter_eq_exact_semiDiscrete k N a (L / N) dt u0 n] at herr

end

end

end Papers.arxiv_2307_15899
