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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_15899.DGMatrix

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

import all Papers.arxiv_2307_15899.DGMatrix

/-!
# Broken DG Norms, Inverse Inequalities, and `L²`-Projection Error Estimates (Appendix B)

Broken Discontinuous Galerkin (DG) norms, periodic interface operators, polynomial inverse
inequalities, exact cellwise $L^2$-projection $P_k$, and Taylor-remainder projection error
estimates on uniform periodic 1D meshes:

1. Definitional unfolding API for the mesh/modal definitions of `DGMatrix`, cellwise and global
   broken $L^2$ norms (`cellL2NormSq`, `cellL2Norm`, `dgL2NormSq`, `dgL2Norm`), exact
   identification `dgL2NormSq_modal_eq_mass` with `globalMassMatrix`, broken $L^\infty$ norms
   (`cellLInfNorm`, `dgLInfNorm`), cellwise modal derivative (`dgModalDeriv`), and periodic
   interface limits, jumps, averages, and trace norm (`dgRightLimit`, `dgLeftLimit`, `dgJump`,
   `dgAvg`, `dgTraceNormSq`, `dgTraceNorm`).
2. Lemma B.1 (`lemma_B1_inverse_inequality`): $H^1$, trace, and $L^\infty$ inverse inequalities
   on $V_h^k$ proved via affine scaling and coercivity of `posDef_localMassMatrix`.
3. Exact $L^2$-projection `dgL2ProjCoeff` / `dgL2ProjError`, $L^2$-orthogonality
   `dgL2Proj_orthogonal`, and best approximation `dgL2Proj_best_approx`.
4. Exact integral Taylor remainder `taylor_integral_remainder` and Lemma B.2
   (`lemma_B2_proj_error_cell`, `lemma_B2_proj_error_global`, `lemma_B2_proj_trace`).

## Main declarations

- `cellL2NormSq`, `cellL2Norm`, `dgL2NormSq`, `dgL2Norm`, `dgL2NormSq_modal_eq_mass`
- `dgModalDeriv`, `hasDerivAt_dgModalReconstruct`, `dgModalDerivCoeff`,
  `dgModalDeriv_eq_reconstruct`
- `cellLInfNorm`, `dgLInfNorm`, `dgRightLimit`, `dgLeftLimit`, `dgJump`, `dgAvg`,
  `dgTraceNormSq`, `dgTraceNorm`
- `cell_inverse_LInf_ineq`, `lemma_B1_inverse_inequality`
- `dgL2ProjCoeff`, `dgL2ProjError`, `dgL2Proj_orthogonal`, `dgL2Proj_best_approx`
- `taylorPoly`, `taylor_integral_remainder`
- `lemma_B2_proj_error_cell`, `lemma_B2_proj_error_global`, `lemma_B2_proj_trace`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Appendix B, norm and jump/average definitions (L2266–2282).
- Lemma B.1 (`\label{lemma:the derivative and point error estimate in Vh}`, `\eqref{eqn:2.19}`,
  L2287–2293).
- Lemma B.2 (`\label{lemma:the projection error estimate in Vh}`,
  `\eqref{eqn:2.20}`–`\eqref{eqn:2.21}`, L2307–2318).
-/

namespace Papers.arxiv_2307_15899

open Matrix MeasureTheory
open scoped Kronecker

public section

noncomputable section

private lemma intervalIntegral_sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {a b : ℝ}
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

/-! ### 1. Cell Geometry, Modal Derivatives, Broken Norms, and Interface Traces -/

/-- Definitional unfolding of `uniformCellCenter` exported via `import all`. -/
lemma uniformCellCenter_def {N : ℕ} (xa dx : ℝ) (j : Fin N) :
    uniformCellCenter xa dx j = xa + ((j.1 : ℝ) + 1 / 2) * dx := by rfl

/-- Definitional unfolding of `uniformCellLeft` exported via `import all`. -/
lemma uniformCellLeft_def {N : ℕ} (xa dx : ℝ) (j : Fin N) :
    uniformCellLeft xa dx j = xa + (j.1 : ℝ) * dx := by rfl

/-- Definitional unfolding of `uniformCellRight` exported via `import all`. -/
lemma uniformCellRight_def {N : ℕ} (xa dx : ℝ) (j : Fin N) :
    uniformCellRight xa dx j = xa + ((j.1 : ℝ) + 1) * dx := by rfl

/-- Definitional unfolding of `dgModalBasis` exported via `import all`. -/
lemma dgModalBasis_def {N k : ℕ} (xa dx : ℝ) (j : Fin N) (m : Fin (k + 1)) (x : ℝ) :
    dgModalBasis xa dx j m x = ((x - uniformCellCenter xa dx j) / dx) ^ m.1 := by rfl

/-- Definitional unfolding of `dgModalReconstruct` exported via `import all`. -/
lemma dgModalReconstruct_def {N k : ℕ} (xa dx : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    dgModalReconstruct xa dx u j x = ∑ m : Fin (k + 1), u (j, m) * dgModalBasis xa dx j m x := by
  rfl

/-- Definitional unfolding of `IsSemiDiscreteDGModalWeakSol` exported via `import all`. -/
lemma isSemiDiscreteDGModalWeakSol_iff (k N : ℕ) [NeZero N] (xa dx : ℝ)
    (u u' : Fin N × Fin (k + 1) → ℝ) :
    IsSemiDiscreteDGModalWeakSol k N xa dx u u' ↔
      ∀ (j : Fin N) (l : Fin (k + 1)),
        (∑ m : Fin (k + 1), u' (j, m) *
            ∫ x in uniformCellLeft xa dx j..uniformCellRight xa dx j,
              dgModalBasis xa dx j m x * dgModalBasis xa dx j l x) =
          -((1 / 2 : ℝ) *
              (dgModalReconstruct xa dx u j (uniformCellRight xa dx j) +
                dgModalReconstruct xa dx u (j + 1) (uniformCellLeft xa dx (j + 1))) *
              dgModalBasis xa dx j l (uniformCellRight xa dx j)) +
          (1 / 2 : ℝ) *
              (dgModalReconstruct xa dx u (j - 1) (uniformCellRight xa dx (j - 1)) +
                dgModalReconstruct xa dx u j (uniformCellLeft xa dx j)) *
              dgModalBasis xa dx j l (uniformCellLeft xa dx j) +
          ∑ m : Fin (k + 1), u (j, m) *
            ∫ x in uniformCellLeft xa dx j..uniformCellRight xa dx j,
              dgModalBasis xa dx j m x *
                (((l.1 : ℝ) / dx) * ((x - uniformCellCenter xa dx j) / dx) ^ (l.1 - 1)) := by
  rfl

/-- Left endpoint is at most right endpoint when cell width $h \ge 0$. -/
lemma uniformCellLeft_le_right {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) :
    uniformCellLeft xa h j ≤ uniformCellRight xa h j := by
  rw [uniformCellLeft_def, uniformCellRight_def]; linarith

/-- The cell center lies in $[x_{j-1/2}, x_{j+1/2}]$ whenever $h \ge 0$. -/
lemma uniformCellCenter_mem_Icc {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) :
    uniformCellCenter xa h j ∈ Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j) := by
  rw [uniformCellCenter_def, uniformCellLeft_def, uniformCellRight_def]
  exact ⟨by linarith, by linarith⟩

/-- Affine change of variables mapping cell $I_j = [x_{j-1/2}, x_{j+1/2}]$ to $[-1/2, 1/2]$. -/
lemma intervalIntegral_comp_cell_affine {N : ℕ} (xa : ℝ) {h : ℝ} (hh : h ≠ 0) (j : Fin N)
    (f : ℝ → ℝ) :
    ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
      f ((x - uniformCellCenter xa h j) / h) =
      h * ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f s := by
  have h1 := intervalIntegral.integral_comp_sub_right
    (f := fun y : ℝ ↦ f (y / h)) (a := uniformCellLeft xa h j)
    (b := uniformCellRight xa h j) (uniformCellCenter xa h j)
  have h2 := intervalIntegral.integral_comp_div
    (f := f) (a := uniformCellLeft xa h j - uniformCellCenter xa h j)
    (b := uniformCellRight xa h j - uniformCellCenter xa h j) hh
  have hL : (uniformCellLeft xa h j - uniformCellCenter xa h j) / h = -1 / 2 := by
    rw [uniformCellLeft_def, uniformCellCenter_def]; field_simp [hh]; ring
  have hR : (uniformCellRight xa h j - uniformCellCenter xa h j) / h = 1 / 2 := by
    rw [uniformCellRight_def, uniformCellCenter_def]; field_simp [hh]; ring
  rw [h1, h2, hL, hR, smul_eq_mul]

/-- Sum of cell integrals over a uniform $N$-cell partition equals the integral over
$[x_a, x_a + N h]$. -/
lemma sum_cell_intervalIntegral {N : ℕ} (xa h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∑ j : Fin N, ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j, f x =
      ∫ x in xa..xa + (N : ℝ) * h, f x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hL : uniformCellLeft xa h (Fin.last N) = xa + (N : ℝ) * h := by
      rw [uniformCellLeft_def]; simp
    have hR : uniformCellRight xa h (Fin.last N) = xa + ((N + 1 : ℕ) : ℝ) * h := by
      rw [uniformCellRight_def]; push_cast; ring
    have hcast : ∀ j : Fin N,
        uniformCellLeft xa h j.castSucc = uniformCellLeft xa h j ∧
        uniformCellRight xa h j.castSucc = uniformCellRight xa h j := fun j ↦ by
      simp [uniformCellLeft_def, uniformCellRight_def]
    simp_rw [fun j : Fin N ↦ (hcast j).1, fun j : Fin N ↦ (hcast j).2]
    rw [ih, hL, hR]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- Linearity of `dgModalReconstruct` under vector addition. -/
lemma dgModalReconstruct_add {N k : ℕ} (xa h : ℝ) (u v : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    dgModalReconstruct xa h (u + v) j x =
      dgModalReconstruct xa h u j x + dgModalReconstruct xa h v j x := by
  simp only [dgModalReconstruct_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `dgModalReconstruct` under vector subtraction. -/
lemma dgModalReconstruct_sub {N k : ℕ} (xa h : ℝ) (u v : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    dgModalReconstruct xa h (u - v) j x =
      dgModalReconstruct xa h u j x - dgModalReconstruct xa h v j x := by
  simp only [dgModalReconstruct_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `dgModalReconstruct` under scalar multiplication. -/
lemma dgModalReconstruct_smul {N k : ℕ} (xa h c : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    dgModalReconstruct xa h (c • u) j x = c * dgModalReconstruct xa h u j x := by
  simp only [dgModalReconstruct_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Continuity of the modal basis function $\xi_j^m$ on $\mathbb{R}$. -/
lemma continuous_dgModalBasis {N k : ℕ} (xa h : ℝ) (j : Fin N) (m : Fin (k + 1)) :
    Continuous (dgModalBasis xa h j m) := by
  have heq : dgModalBasis xa h j m = fun x ↦ ((x - uniformCellCenter xa h j) / h) ^ m.1 :=
    funext fun x ↦ dgModalBasis_def xa h j m x
  rw [heq]; fun_prop

/-- Continuity of the modal reconstruction on cell $I_j$. -/
lemma continuous_dgModalReconstruct {N k : ℕ} (xa h : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) : Continuous (dgModalReconstruct xa h u j) := by
  have heq : dgModalReconstruct xa h u j =
      fun x ↦ ∑ m : Fin (k + 1), u (j, m) * dgModalBasis xa h j m x :=
    funext fun x ↦ dgModalReconstruct_def xa h u j x
  have hterm : ∀ m : Fin (k + 1), Continuous (fun x ↦ u (j, m) * dgModalBasis xa h j m x) :=
    fun m ↦ continuous_const.mul (continuous_dgModalBasis xa h j m)
  rw [heq]; fun_prop

/-- Spatial derivative of the modal reconstruction on cell $I_j$:
$\partial_x u_h|_{I_j}(x) = \sum_{m=0}^k u_j^m \frac{m}{h} ((x - x_j)/h)^{m-1}$. -/
def dgModalDeriv {N k : ℕ} (xa h : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) : ℝ :=
  ∑ m : Fin (k + 1),
    u (j, m) * (((m.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (m.1 - 1))

/-- Definitional unfolding of `dgModalDeriv`. -/
lemma dgModalDeriv_def {N k : ℕ} (xa h : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    dgModalDeriv xa h u j x =
      ∑ m : Fin (k + 1),
        u (j, m) * (((m.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (m.1 - 1)) := by rfl

/-- Derivative of the $m$-th modal basis function $\xi_j^m(x) = ((x - x_j)/h)^m$. -/
theorem hasDerivAt_dgModalBasis {N k : ℕ} (xa h : ℝ) (j : Fin N) (m : Fin (k + 1)) (x : ℝ) :
    HasDerivAt (dgModalBasis xa h j m)
      (((m.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (m.1 - 1)) x := by
  have heq : dgModalBasis xa h j m = fun y ↦ ((y - uniformCellCenter xa h j) / h) ^ m.1 :=
    funext fun y ↦ dgModalBasis_def xa h j m y
  rw [heq]
  have hpow := (((hasDerivAt_id x).sub_const (uniformCellCenter xa h j)).div_const h).fun_pow m.1
  simp only [id_eq] at hpow
  have hval : (m.1 : ℝ) * ((x - uniformCellCenter xa h j) / h) ^ (m.1 - 1) * (1 / h) =
      ((m.1 : ℝ) / h) * ((x - uniformCellCenter xa h j) / h) ^ (m.1 - 1) := by ring
  rwa [hval] at hpow

/-- Exact spatial derivative of `dgModalReconstruct` equals `dgModalDeriv`. -/
theorem hasDerivAt_dgModalReconstruct {N k : ℕ} (xa h : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    HasDerivAt (dgModalReconstruct xa h u j) (dgModalDeriv xa h u j x) x := by
  have heq : dgModalReconstruct xa h u j =
      fun y ↦ ∑ m : Fin (k + 1), u (j, m) * dgModalBasis xa h j m y :=
    funext fun y ↦ dgModalReconstruct_def xa h u j y
  rw [heq, dgModalDeriv_def]
  exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_dgModalBasis xa h j m x).const_mul (u (j, m))

/-- Continuity of `dgModalDeriv` on cell $I_j$. -/
lemma continuous_dgModalDeriv {N k : ℕ} (xa h : ℝ) (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) :
    Continuous (dgModalDeriv xa h u j) := by unfold dgModalDeriv; fun_prop

/-- Subtraction linearity of `dgModalDeriv`. -/
lemma dgModalDeriv_sub {N k : ℕ} (xa h : ℝ) (u v : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    dgModalDeriv xa h (u - v) j x = dgModalDeriv xa h u j x - dgModalDeriv xa h v j x := by
  simp only [dgModalDeriv_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Modal coefficient vector representing $\partial_x u_h \in V_h^{k-1} \subseteq V_h^k$. -/
def dgModalDerivCoeff {N k : ℕ} (h : ℝ) (u : Fin N × Fin (k + 1) → ℝ) :
    Fin N × Fin (k + 1) → ℝ :=
  fun jm ↦
    if hm : jm.2.1 + 1 < k + 1 then
      (((jm.2.1 + 1 : ℕ) : ℝ) / h) * u (jm.1, ⟨jm.2.1 + 1, hm⟩)
    else 0

/-- The cellwise spatial derivative `dgModalDeriv` is itself a modal reconstruction in $V_h^k$. -/
theorem dgModalDeriv_eq_reconstruct {N k : ℕ} (xa h : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) :
    dgModalDeriv xa h u j x = dgModalReconstruct xa h (dgModalDerivCoeff h u) j x := by
  rw [dgModalDeriv_def, dgModalReconstruct_def]
  simp_rw [dgModalDerivCoeff, dgModalBasis_def]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, zero_mul, mul_zero, zero_add,
    Fin.val_succ, Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, lt_self_iff_false,
    ↓reduceDIte, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : m.1 + 1 < k + 1 := Nat.succ_lt_succ m.2
  simp only [hm, ↓reduceDIte]
  rw [show (⟨m.1 + 1, hm⟩ : Fin (k + 1)) = m.succ from Fin.ext rfl]; ring

/-- Squared cell $L^2$ norm $\|f\|_{I_j}^2 = \int_{I_j} f(x)^2\,dx$. -/
def cellL2NormSq {N : ℕ} (xa h : ℝ) (j : Fin N) (f : ℝ → ℝ) : ℝ :=
  ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j, (f x) ^ 2

/-- Cell $L^2$ norm $\|f\|_{I_j} = (\int_{I_j} f(x)^2\,dx)^{1/2}$. -/
def cellL2Norm {N : ℕ} (xa h : ℝ) (j : Fin N) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (cellL2NormSq xa h j f)

/-- Squared broken DG $L^2$ norm $\|v\|^2 = \sum_j \|v_j\|_{I_j}^2$. -/
def dgL2NormSq {N : ℕ} (xa h : ℝ) (v : Fin N → ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, cellL2NormSq xa h j (v j)

/-- Broken DG $L^2$ norm $\|v\| = (\sum_j \|v_j\|_{I_j}^2)^{1/2}$. -/
def dgL2Norm {N : ℕ} (xa h : ℝ) (v : Fin N → ℝ → ℝ) : ℝ :=
  Real.sqrt (dgL2NormSq xa h v)

/-- Definitional unfolding of `cellL2NormSq`. -/
lemma cellL2NormSq_def {N : ℕ} (xa h : ℝ) (j : Fin N) (f : ℝ → ℝ) :
    cellL2NormSq xa h j f =
      ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j, (f x) ^ 2 := by rfl

/-- Definitional unfolding of `cellL2Norm`. -/
lemma cellL2Norm_def {N : ℕ} (xa h : ℝ) (j : Fin N) (f : ℝ → ℝ) :
    cellL2Norm xa h j f = Real.sqrt (cellL2NormSq xa h j f) := by rfl

/-- Definitional unfolding of `dgL2NormSq`. -/
lemma dgL2NormSq_def {N : ℕ} (xa h : ℝ) (v : Fin N → ℝ → ℝ) :
    dgL2NormSq xa h v = ∑ j : Fin N, cellL2NormSq xa h j (v j) := by rfl

/-- Definitional unfolding of `dgL2Norm`. -/
lemma dgL2Norm_def {N : ℕ} (xa h : ℝ) (v : Fin N → ℝ → ℝ) :
    dgL2Norm xa h v = Real.sqrt (dgL2NormSq xa h v) := by rfl

/-- Nonnegativity of `cellL2NormSq` for $h \ge 0$. -/
lemma cellL2NormSq_nonneg {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) (f : ℝ → ℝ) :
    0 ≤ cellL2NormSq xa h j f :=
  intervalIntegral.integral_nonneg (uniformCellLeft_le_right xa hh j) fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `dgL2NormSq` for $h \ge 0$. -/
lemma dgL2NormSq_nonneg {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (v : Fin N → ℝ → ℝ) :
    0 ≤ dgL2NormSq xa h v :=
  Finset.sum_nonneg fun j _ ↦ cellL2NormSq_nonneg xa hh j (v j)

/-- Square of `cellL2Norm` recovers `cellL2NormSq` when $h \ge 0$. -/
lemma sq_cellL2Norm {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) (f : ℝ → ℝ) :
    cellL2Norm xa h j f ^ 2 = cellL2NormSq xa h j f :=
  Real.sq_sqrt (cellL2NormSq_nonneg xa hh j f)

/-- Square of `dgL2Norm` recovers `dgL2NormSq` when $h \ge 0$. -/
lemma sq_dgL2Norm {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (v : Fin N → ℝ → ℝ) :
    dgL2Norm xa h v ^ 2 = dgL2NormSq xa h v :=
  Real.sq_sqrt (dgL2NormSq_nonneg xa hh v)

/-- Cellwise $L^2$ norm squared of a modal reconstruction equals $h\, c_j^T M c_j$. -/
theorem cellL2NormSq_modal_eq_localMass {N k : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) :
    cellL2NormSq xa h j (dgModalReconstruct xa h u j) =
      h * ((fun m ↦ u (j, m)) ⬝ᵥ (localMassMatrix k *ᵥ fun m ↦ u (j, m))) := by
  rw [cellL2NormSq_def, dotProduct_localMassMatrix_mulVec]
  simp_rw [dgModalReconstruct_def, dgModalBasis_def]
  exact intervalIntegral_comp_cell_affine xa hh.ne' j
    (fun s : ℝ ↦ (∑ m : Fin (k + 1), u (j, m) * s ^ m.1) ^ 2)

/-- Global broken $L^2$ norm squared of a modal polynomial equals the `globalMassMatrix`
quadratic form $h\,\mathbf{u}^T \mathcal{M} \mathbf{u}$. -/
theorem dgL2NormSq_modal_eq_mass {N k : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin N × Fin (k + 1) → ℝ) :
    dgL2NormSq xa h (dgModalReconstruct xa h u) =
      h * (u ⬝ᵥ (globalMassMatrix k N *ᵥ u)) := by
  rw [dgL2NormSq_def]
  simp_rw [cellL2NormSq_modal_eq_localMass xa hh u, ← Finset.mul_sum]
  congr 1
  simp only [dotProduct, mulVec, globalMassMatrix_def, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun m _ ↦ by simp
  · intro i _ hi; exact Finset.sum_eq_zero fun m _ ↦ by simp [hi.symm]
  · simp

/-- Cauchy–Schwarz inequality for interval integrals on $[a, b]$ with $a \le b$. -/
lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, g x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (f x + t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (f x + t * g x) ^ 2) =
        fun x ↦ f x ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * g x ^ 2 := by funext x; ring
    rw [hexp, intervalIntegral.integral_add (hf2.add (hfg.const_mul _)) (hg2.const_mul _),
      intervalIntegral.integral_add hf2 (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases hC.eq_or_lt with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (-(A + 1) / (2 * B))
      rw [← hC0, zero_mul, add_zero] at h
      have hsimp : 2 * B * (-(A + 1) / (2 * B)) = -(A + 1) := by
        field_simp [mul_ne_zero two_ne_zero hB]
      linarith
    rw [hB0, ← hC0]; norm_num
  · have h := hquad (-B / C)
    have hcalc : A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = (A * C - B ^ 2) / C := by
      field_simp [hCpos.ne']; ring
    rw [hcalc] at h
    have hnum : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp h).elim (fun h1 ↦ h1.1)
      (fun h2 ↦ absurd h2.2 (not_le.mpr hCpos))
    linarith

/-- Triangle inequality for the cell $L^2$ norm. -/
lemma cellL2Norm_add_le {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (hg : ContinuousOn g (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))) :
    cellL2Norm xa h j (fun x ↦ f x + g x) ≤ cellL2Norm xa h j f + cellL2Norm xa h j g := by
  have hab := uniformCellLeft_le_right xa hh j
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume _ _ :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume _ _ :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume _ _ :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hcs_sqrt : ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j, f x * g x ≤
      cellL2Norm xa h j f * cellL2Norm xa h j g :=
    (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.trans_le <|
      (Real.sqrt_le_sqrt (intervalIntegral_mul_sq_le hab hf hg)).trans_eq
        (Real.sqrt_mul (cellL2NormSq_nonneg xa hh j f) _)
  rw [cellL2Norm_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : (fun x ↦ (f x + g x) ^ 2) = fun x ↦ f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
    funext x; ring
  rw [cellL2NormSq_def, hexp, intervalIntegral.integral_add (hf2.add (hfg.const_mul 2)) hg2,
    intervalIntegral.integral_add hf2 (hfg.const_mul 2), intervalIntegral.integral_const_mul]
  have h1 := sq_cellL2Norm xa hh j f
  have h2 := sq_cellL2Norm xa hh j g
  change cellL2NormSq xa h j f + 2 * (∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
    f x * g x) + cellL2NormSq xa h j g ≤ _
  nlinarith

/-- Subtraction triangle inequality for the cell $L^2$ norm. -/
lemma cellL2Norm_sub_le {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (hg : ContinuousOn g (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))) :
    cellL2Norm xa h j (fun x ↦ f x - g x) ≤ cellL2Norm xa h j f + cellL2Norm xa h j g := by
  have hneg : cellL2Norm xa h j (-g) = cellL2Norm xa h j g := by
    simp only [cellL2Norm_def, cellL2NormSq_def, Pi.neg_apply, neg_sq]
  simpa only [sub_eq_add_neg, Pi.neg_apply, hneg] using cellL2Norm_add_le xa hh j hf hg.neg

/-- Triangle inequality for the global broken DG $L^2$ norm. -/
lemma dgL2Norm_add_le {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) {v w : Fin N → ℝ → ℝ}
    (hv : ∀ j, ContinuousOn (v j) (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (hw : ∀ j, ContinuousOn (w j) (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))) :
    dgL2Norm xa h (fun j x ↦ v j x + w j x) ≤ dgL2Norm xa h v + dgL2Norm xa h w := by
  rw [dgL2Norm_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs : (∑ j : Fin N, cellL2Norm xa h j (v j) * cellL2Norm xa h j (w j)) ^ 2 ≤
      dgL2NormSq xa h v * dgL2NormSq xa h w := by
    simpa only [sq_cellL2Norm xa hh, dgL2NormSq_def] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun j ↦ cellL2Norm xa h j (v j)) (fun j ↦ cellL2Norm xa h j (w j))
  have hcs_sqrt : ∑ j : Fin N, cellL2Norm xa h j (v j) * cellL2Norm xa h j (w j) ≤
      dgL2Norm xa h v * dgL2Norm xa h w :=
    (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.trans_le <|
      (Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_mul (dgL2NormSq_nonneg xa hh v) _)
  have hcell : ∀ j : Fin N, cellL2NormSq xa h j (fun x ↦ v j x + w j x) ≤
      cellL2NormSq xa h j (v j) + 2 * (cellL2Norm xa h j (v j) * cellL2Norm xa h j (w j)) +
        cellL2NormSq xa h j (w j) := fun j ↦ by
    have hnn : 0 ≤ cellL2Norm xa h j (fun x ↦ v j x + w j x) := Real.sqrt_nonneg _
    have h1 := pow_le_pow_left₀ hnn (cellL2Norm_add_le xa hh j (hv j) (hw j)) 2
    rw [sq_cellL2Norm xa hh] at h1
    have h2 := sq_cellL2Norm xa hh j (v j); have h3 := sq_cellL2Norm xa hh j (w j); nlinarith
  have hsum : dgL2NormSq xa h (fun j x ↦ v j x + w j x) ≤
      dgL2NormSq xa h v +
        2 * (∑ j : Fin N, cellL2Norm xa h j (v j) * cellL2Norm xa h j (w j)) +
        dgL2NormSq xa h w := by
    calc dgL2NormSq xa h (fun j x ↦ v j x + w j x)
        ≤ ∑ j : Fin N, (cellL2NormSq xa h j (v j) +
            2 * (cellL2Norm xa h j (v j) * cellL2Norm xa h j (w j)) +
            cellL2NormSq xa h j (w j)) := Finset.sum_le_sum fun j _ ↦ hcell j
      _ = _ := by simp only [dgL2NormSq_def, Finset.sum_add_distrib, Finset.mul_sum]
  have hvsq := sq_dgL2Norm xa hh v; have hwsq := sq_dgL2Norm xa hh w; nlinarith

/-- Subtraction triangle inequality for the global broken DG $L^2$ norm. -/
lemma dgL2Norm_sub_le {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) {v w : Fin N → ℝ → ℝ}
    (hv : ∀ j, ContinuousOn (v j) (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (hw : ∀ j, ContinuousOn (w j) (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))) :
    dgL2Norm xa h (fun j x ↦ v j x - w j x) ≤ dgL2Norm xa h v + dgL2Norm xa h w := by
  have hneg : dgL2Norm xa h (fun j ↦ -w j) = dgL2Norm xa h w := by
    simp only [dgL2Norm_def, dgL2NormSq_def, cellL2NormSq_def, Pi.neg_apply, neg_sq]
  simpa only [sub_eq_add_neg, Pi.neg_apply, hneg] using
    dgL2Norm_add_le xa hh hv (fun j ↦ (hw j).neg)

/-- Cellwise $L^\infty$ norm $\|f\|_{\infty, j} = \sup_{x \in I_j} |f(x)|$. -/
def cellLInfNorm {N : ℕ} (xa h : ℝ) (j : Fin N) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))

/-- Global broken $L^\infty$ norm $\|v\|_\infty = \max_j \|v_j\|_{\infty, j}$. -/
def dgLInfNorm {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ cellLInfNorm xa h j (v j))

/-- Definitional unfolding of `dgLInfNorm`. -/
lemma dgLInfNorm_def {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) :
    dgLInfNorm xa h v =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ cellLInfNorm xa h j (v j)) := by rfl

/-- Pointwise bound $|f(x)| \le \|f\|_{\infty, j}$ on cell $I_j$ for continuous $f$. -/
lemma abs_le_cellLInfNorm {N : ℕ} (xa h : ℝ) (j : Fin N) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    {x : ℝ} (hx : x ∈ Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)) :
    |f x| ≤ cellLInfNorm xa h j f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

/-- Upper bound $\|f\|_{\infty, j} \le M$ from a pointwise bound on $I_j$. -/
lemma cellLInfNorm_le {N : ℕ} (xa : ℝ) {h M : ℝ} (hh : 0 ≤ h) (j : Fin N) {f : ℝ → ℝ}
    (hM : ∀ x ∈ Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j), |f x| ≤ M) :
    cellLInfNorm xa h j f ≤ M := by
  refine csSup_le ((Set.nonempty_Icc.mpr (uniformCellLeft_le_right xa hh j)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩; exact hM x hx

/-- Nonnegativity of `cellLInfNorm` on a nonempty cell for continuous $f$. -/
lemma cellLInfNorm_nonneg {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))) :
    0 ≤ cellLInfNorm xa h j f :=
  (abs_nonneg _).trans
    (abs_le_cellLInfNorm xa h j hf (Set.left_mem_Icc.mpr (uniformCellLeft_le_right xa hh j)))

/-- Subtraction triangle inequality for `cellLInfNorm`. -/
lemma cellLInfNorm_sub_le {N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : Fin N) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (hg : ContinuousOn g (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))) :
    cellLInfNorm xa h j (fun x ↦ f x - g x) ≤ cellLInfNorm xa h j f + cellLInfNorm xa h j g :=
  cellLInfNorm_le xa hh j fun x hx ↦
    (abs_sub (f x) (g x)).trans (add_le_add (abs_le_cellLInfNorm xa h j hf hx)
      (abs_le_cellLInfNorm xa h j hg hx))

/-- Right limit $v_{j-1/2}^+ = v_j(x_{j-1/2})$ at interface $x_{j-1/2}$. -/
def dgRightLimit {N : ℕ} (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) : ℝ :=
  v j (uniformCellLeft xa h j)

/-- Periodic left limit $v_{j-1/2}^- = v_{j-1}(x_{j-1/2})$ at interface $x_{j-1/2}$. -/
def dgLeftLimit {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) : ℝ :=
  v (j - 1) (uniformCellRight xa h (j - 1))

/-- Interface jump $[v]_{j-1/2} = v_{j-1/2}^+ - v_{j-1/2}^-$. -/
def dgJump {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) : ℝ :=
  dgRightLimit xa h v j - dgLeftLimit xa h v j

/-- Interface average $\{v\}_{j-1/2} = (v_{j-1/2}^+ + v_{j-1/2}^-)/2$. -/
def dgAvg {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) : ℝ :=
  (dgRightLimit xa h v j + dgLeftLimit xa h v j) / 2

/-- Squared interface trace norm $\|v\|_\Gamma^2 = \sum_j ((v_{j-1/2}^+)^2 + (v_{j-1/2}^-)^2)$. -/
def dgTraceNormSq {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, (dgRightLimit xa h v j ^ 2 + dgLeftLimit xa h v j ^ 2)

/-- Interface trace norm $\|v\|_\Gamma = (\sum_j ((v_{j-1/2}^+)^2 + (v_{j-1/2}^-)^2))^{1/2}$. -/
def dgTraceNorm {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) : ℝ :=
  Real.sqrt (dgTraceNormSq xa h v)

/-- Definitional unfolding of `dgRightLimit`. -/
lemma dgRightLimit_def {N : ℕ} (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) :
    dgRightLimit xa h v j = v j (uniformCellLeft xa h j) := by rfl

/-- Definitional unfolding of `dgLeftLimit`. -/
lemma dgLeftLimit_def {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) :
    dgLeftLimit xa h v j = v (j - 1) (uniformCellRight xa h (j - 1)) := by rfl

/-- Definitional unfolding of `dgJump`. -/
lemma dgJump_def {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) :
    dgJump xa h v j = dgRightLimit xa h v j - dgLeftLimit xa h v j := by rfl

/-- Definitional unfolding of `dgAvg`. -/
lemma dgAvg_def {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) (j : Fin N) :
    dgAvg xa h v j = (dgRightLimit xa h v j + dgLeftLimit xa h v j) / 2 := by rfl

/-- Definitional unfolding of `dgTraceNormSq`. -/
lemma dgTraceNormSq_def {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) :
    dgTraceNormSq xa h v =
      ∑ j : Fin N, (dgRightLimit xa h v j ^ 2 + dgLeftLimit xa h v j ^ 2) := by rfl

/-- Definitional unfolding of `dgTraceNorm`. -/
lemma dgTraceNorm_def {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) :
    dgTraceNorm xa h v = Real.sqrt (dgTraceNormSq xa h v) := by rfl

/-- Nonnegativity of `dgTraceNormSq`. -/
lemma dgTraceNormSq_nonneg {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) :
    0 ≤ dgTraceNormSq xa h v :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Reindexing `dgTraceNormSq` into a sum over cells of left and right endpoint squares. -/
lemma dgTraceNormSq_eq_cell_sum {N : ℕ} [NeZero N] (xa h : ℝ) (v : Fin N → ℝ → ℝ) :
    dgTraceNormSq xa h v =
      ∑ j : Fin N, (v j (uniformCellLeft xa h j) ^ 2 + v j (uniformCellRight xa h j) ^ 2) := by
  rw [dgTraceNormSq_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight (1 : Fin N))
    (fun j : Fin N ↦ dgLeftLimit xa h v j ^ 2)
    (fun j : Fin N ↦ v j (uniformCellRight xa h j) ^ 2)
    (fun _ ↦ rfl)

/-- Interface trace norm squared is bounded by twice the sum of squared cell $L^\infty$ norms. -/
lemma dgTraceNormSq_le_two_mul_sum_cellLInfNorm_sq {N : ℕ} [NeZero N] (xa : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {v : Fin N → ℝ → ℝ}
    (hv : ∀ j, ContinuousOn (v j) (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j))) :
    dgTraceNormSq xa h v ≤ 2 * ∑ j : Fin N, cellLInfNorm xa h j (v j) ^ 2 := by
  rw [dgTraceNormSq_eq_cell_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hL : v j (uniformCellLeft xa h j) ^ 2 ≤ cellLInfNorm xa h j (v j) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le_cellLInfNorm xa h j (hv j) (Set.left_mem_Icc.mpr (uniformCellLeft_le_right xa hh j)))
      2
  have hR : v j (uniformCellRight xa h j) ^ 2 ≤ cellLInfNorm xa h j (v j) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le_cellLInfNorm xa h j (hv j) (Set.right_mem_Icc.mpr (uniformCellLeft_le_right xa hh j)))
      2
  linarith

/-! ### 2. Inverse Inequalities on $V_h^k$ (Lemma B.1) -/

/-- Coercivity of `localMassMatrix k`: there exists $\lambda_0 > 0$ depending only on $k$ such
that $\lambda_0 \|c\|_\infty^2 \le c^T M_k c$ for all $c \in \mathbb{R}^{k+1}$. -/
theorem exists_localMassMatrix_coercivity (k : ℕ) :
    ∃ lam > 0, ∀ c : Fin (k + 1) → ℝ, lam * ‖c‖ ^ 2 ≤ c ⬝ᵥ (localMassMatrix k *ᵥ c) := by
  let S : Set (Fin (k + 1) → ℝ) := Metric.sphere 0 1
  have hne : S.Nonempty := ⟨fun _ ↦ 1, by
    simp [S, Pi.norm_def, Finset.sup_const Finset.univ_nonempty]⟩
  have hcont : Continuous (fun c : Fin (k + 1) → ℝ ↦ c ⬝ᵥ (localMassMatrix k *ᵥ c)) := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c₀, hc₀S, hc₀min⟩ := (isCompact_sphere (0 : Fin (k + 1) → ℝ) 1).exists_isMinOn hne
    hcont.continuousOn
  have hc₀_norm : ‖c₀‖ = 1 := by simpa [S] using hc₀S
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc₀_norm; norm_num at hc₀_norm
  have hpos : 0 < c₀ ⬝ᵥ (localMassMatrix k *ᵥ c₀) := by
    simpa [star_trivial] using
      (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_localMassMatrix k)).2 hc₀_ne
  refine ⟨c₀ ⬝ᵥ (localMassMatrix k *ᵥ c₀), hpos, fun c ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp
  · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let w : Fin (k + 1) → ℝ := ‖c‖⁻¹ • c
    have hwS : w ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, w, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    have hmin : c₀ ⬝ᵥ (localMassMatrix k *ᵥ c₀) ≤ w ⬝ᵥ (localMassMatrix k *ᵥ w) := hc₀min hwS
    have hscale : w ⬝ᵥ (localMassMatrix k *ᵥ w) =
        (‖c‖ ^ 2)⁻¹ * (c ⬝ᵥ (localMassMatrix k *ᵥ c)) := by
      simp only [w, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp [hnorm_pos.ne']
    rw [hscale] at hmin
    have hsq_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have hmul := mul_le_mul_of_nonneg_right hmin hsq_pos.le
    rwa [mul_right_comm, inv_mul_cancel₀ hsq_pos.ne', one_mul] at hmul

/-- Cellwise $L^\infty$ inverse inequality on $V_h^k$:
$h \|v\|_{\infty, j}^2 \le C \|v\|_{I_j}^2$ with $C > 0$ depending only on $k$. -/
theorem cell_inverse_LInf_ineq (k : ℕ) :
    ∃ C > 0, ∀ {N : ℕ} {xa h : ℝ} (_ : 0 < h) (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N),
      h * cellLInfNorm xa h j (dgModalReconstruct xa h u j) ^ 2 ≤
        C * cellL2NormSq xa h j (dgModalReconstruct xa h u j) := by
  obtain ⟨lam, hlam, hcoerc⟩ := exists_localMassMatrix_coercivity k
  refine ⟨((k + 1 : ℝ) ^ 2) / lam, div_pos (by positivity) hlam, ?_⟩
  intro N xa h hh u j
  let c : Fin (k + 1) → ℝ := fun m ↦ u (j, m)
  have hpt : ∀ x ∈ Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j),
      |dgModalReconstruct xa h u j x| ≤ (k + 1 : ℝ) * ‖c‖ := by
    intro x hx
    have hs : |(x - uniformCellCenter xa h j) / h| ≤ 1 := by
      rw [abs_div, abs_of_pos hh, div_le_one hh, abs_le]
      have h1 := hx.1; have h2 := hx.2
      rw [uniformCellLeft_def] at h1; rw [uniformCellRight_def] at h2
      rw [uniformCellCenter_def]; constructor <;> linarith
    rw [dgModalReconstruct_def]
    calc |∑ m : Fin (k + 1), u (j, m) * dgModalBasis xa h j m x|
        ≤ ∑ m : Fin (k + 1), |u (j, m) * dgModalBasis xa h j m x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin (k + 1), ‖c‖ := Finset.sum_le_sum fun m _ ↦ by
          rw [dgModalBasis_def, abs_mul, abs_pow]
          calc |c m| * |(x - uniformCellCenter xa h j) / h| ^ m.1
              ≤ ‖c‖ * 1 ^ m.1 := mul_le_mul (norm_le_pi_norm c m)
                (pow_le_pow_left₀ (abs_nonneg _) hs m.1) (pow_nonneg (abs_nonneg _) _)
                (norm_nonneg c)
            _ = ‖c‖ := by simp
      _ = (k + 1 : ℝ) * ‖c‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsq : cellLInfNorm xa h j (dgModalReconstruct xa h u j) ^ 2 ≤
      (k + 1 : ℝ) ^ 2 * ‖c‖ ^ 2 := by
    calc cellLInfNorm xa h j (dgModalReconstruct xa h u j) ^ 2
        ≤ ((k + 1 : ℝ) * ‖c‖) ^ 2 :=
          pow_le_pow_left₀
            (cellLInfNorm_nonneg xa hh.le j (continuous_dgModalReconstruct xa h u j).continuousOn)
            (cellLInfNorm_le xa hh.le j hpt) 2
      _ = (k + 1 : ℝ) ^ 2 * ‖c‖ ^ 2 := by ring
  rw [cellL2NormSq_modal_eq_localMass xa hh u j]
  have h2 : ‖c‖ ^ 2 ≤ (c ⬝ᵥ (localMassMatrix k *ᵥ c)) / lam :=
    (le_div_iff₀ hlam).mpr (by linarith [hcoerc c])
  calc h * cellLInfNorm xa h j (dgModalReconstruct xa h u j) ^ 2
      ≤ h * ((k + 1 : ℝ) ^ 2 * ‖c‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hh.le
    _ ≤ h * ((k + 1 : ℝ) ^ 2 * ((c ⬝ᵥ (localMassMatrix k *ᵥ c)) / lam)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hh.le
    _ = ((k + 1 : ℝ) ^ 2 / lam) * (h * (c ⬝ᵥ (localMassMatrix k *ᵥ c))) := by ring

/-- Cellwise $H^1$ inverse inequality on $V_h^k$:
$h^2 \|\partial_x v\|_{I_j}^2 \le C \|v\|_{I_j}^2$ with $C > 0$ depending only on $k$. -/
theorem cell_inverse_deriv_ineq (k : ℕ) :
    ∃ C > 0, ∀ {N : ℕ} {xa h : ℝ} (_ : 0 < h) (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N),
      h ^ 2 * cellL2NormSq xa h j (dgModalDeriv xa h u j) ≤
        C * cellL2NormSq xa h j (dgModalReconstruct xa h u j) := by
  obtain ⟨lam, hlam, hcoerc⟩ := exists_localMassMatrix_coercivity k
  let C : ℝ := (((k + 1 : ℝ) * (k : ℝ)) ^ 2 + 1) / lam
  refine ⟨C, div_pos (by positivity) hlam, ?_⟩
  intro N xa h hh u j
  let c : Fin (k + 1) → ℝ := fun m ↦ u (j, m)
  have hscale : h ^ 2 * cellL2NormSq xa h j (dgModalDeriv xa h u j) =
      h * ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))) ^ 2 := by
    have hrew : ∀ x : ℝ, (dgModalDeriv xa h u j x) ^ 2 =
        h⁻¹ ^ 2 * (∑ m : Fin (k + 1),
          c m * ((m.1 : ℝ) * ((x - uniformCellCenter xa h j) / h) ^ (m.1 - 1))) ^ 2 := fun x ↦ by
      rw [← mul_pow]; congr 1
      rw [dgModalDeriv_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change u (j, m) * (((m.1 : ℝ) / h) * _) = h⁻¹ * (u (j, m) * ((m.1 : ℝ) * _)); ring
    rw [cellL2NormSq_def]; simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_comp_cell_affine xa hh.ne' j
        (fun s : ℝ ↦ (∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))) ^ 2)]
    field_simp [hh.ne']
  have hpt : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      (∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))) ^ 2 ≤
        ((k + 1 : ℝ) * (k : ℝ)) ^ 2 * ‖c‖ ^ 2 := by
    intro s hs
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have habs : |∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))| ≤
        (k + 1 : ℝ) * (k : ℝ) * ‖c‖ := by
      calc |∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))|
          ≤ ∑ m : Fin (k + 1), |c m * ((m.1 : ℝ) * s ^ (m.1 - 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : Fin (k + 1), (k : ℝ) * ‖c‖ := Finset.sum_le_sum fun m _ ↦ by
            simp only [abs_mul, abs_pow, Nat.abs_cast]
            have hm_le : (m.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp m.2
            have hpow_le : |s| ^ (m.1 - 1) ≤ 1 :=
              (pow_le_pow_left₀ (abs_nonneg s) hs1 _).trans_eq (one_pow _)
            calc |c m| * ((m.1 : ℝ) * |s| ^ (m.1 - 1))
                ≤ ‖c‖ * ((k : ℝ) * 1) := mul_le_mul (norm_le_pi_norm c m)
                  (mul_le_mul hm_le hpow_le (pow_nonneg (abs_nonneg s) _) (Nat.cast_nonneg k))
                  (mul_nonneg (Nat.cast_nonneg m.1) (pow_nonneg (abs_nonneg s) _))
                  (norm_nonneg c)
              _ = (k : ℝ) * ‖c‖ := by ring
        _ = (k + 1 : ℝ) * (k : ℝ) * ‖c‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← sq_abs]
    calc |∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))| ^ 2
        ≤ ((k + 1 : ℝ) * (k : ℝ) * ‖c‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ((k + 1 : ℝ) * (k : ℝ)) ^ 2 * ‖c‖ ^ 2 := by ring
  have hint : ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))) ^ 2 ≤
      ((k + 1 : ℝ) * (k : ℝ)) ^ 2 * ‖c‖ ^ 2 := by
    have hcont : Continuous (fun s : ℝ ↦
        (∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))) ^ 2) := by fun_prop
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  rw [hscale, cellL2NormSq_modal_eq_localMass xa hh u j]
  have h2 : ‖c‖ ^ 2 ≤ (c ⬝ᵥ (localMassMatrix k *ᵥ c)) / lam :=
    (le_div_iff₀ hlam).mpr (by linarith [hcoerc c])
  calc h * ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (∑ m : Fin (k + 1), c m * ((m.1 : ℝ) * s ^ (m.1 - 1))) ^ 2
      ≤ h * (((k + 1 : ℝ) * (k : ℝ)) ^ 2 * ‖c‖ ^ 2) := mul_le_mul_of_nonneg_left hint hh.le
    _ ≤ h * ((((k + 1 : ℝ) * (k : ℝ)) ^ 2 + 1) * ‖c‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hh.le
    _ ≤ h * ((((k + 1 : ℝ) * (k : ℝ)) ^ 2 + 1) * ((c ⬝ᵥ (localMassMatrix k *ᵥ c)) / lam)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hh.le
    _ = C * (h * (c ⬝ᵥ (localMassMatrix k *ᵥ c))) := by simp only [C]; ring

/-- Lemma B.1 (`eqn:2.19`): global polynomial inverse inequality on $V_h^k$,
$h^2 \|\partial_x v\|^2 + h \|v\|_\Gamma^2 \le C \|v\|^2$, with $C > 0$ depending only on $k$. -/
theorem lemma_B1_inverse_inequality (k : ℕ) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {xa h : ℝ} (_ : 0 < h) (u : Fin N × Fin (k + 1) → ℝ),
      h ^ 2 * dgL2NormSq xa h (dgModalDeriv xa h u) +
        h * dgTraceNormSq xa h (dgModalReconstruct xa h u) ≤
        C * dgL2NormSq xa h (dgModalReconstruct xa h u) := by
  obtain ⟨C₁, hC₁, hderiv⟩ := cell_inverse_deriv_ineq k
  obtain ⟨C₂, hC₂, hlinf⟩ := cell_inverse_LInf_ineq k
  refine ⟨C₁ + 2 * C₂, by positivity, ?_⟩
  intro N _ xa h hh u
  have h1 : h ^ 2 * dgL2NormSq xa h (dgModalDeriv xa h u) ≤
      C₁ * dgL2NormSq xa h (dgModalReconstruct xa h u) := by
    rw [dgL2NormSq_def, dgL2NormSq_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hderiv hh u j
  have h2 : h * dgTraceNormSq xa h (dgModalReconstruct xa h u) ≤
      (2 * C₂) * dgL2NormSq xa h (dgModalReconstruct xa h u) := by
    have htr := dgTraceNormSq_le_two_mul_sum_cellLInfNorm_sq xa hh.le
      (v := dgModalReconstruct xa h u)
      (fun j ↦ (continuous_dgModalReconstruct xa h u j).continuousOn)
    calc h * dgTraceNormSq xa h (dgModalReconstruct xa h u)
        ≤ h * (2 * ∑ j : Fin N, cellLInfNorm xa h j (dgModalReconstruct xa h u j) ^ 2) :=
          mul_le_mul_of_nonneg_left htr hh.le
      _ = 2 * ∑ j : Fin N, h * cellLInfNorm xa h j (dgModalReconstruct xa h u j) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 2 * ∑ j : Fin N, C₂ * cellL2NormSq xa h j (dgModalReconstruct xa h u j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hlinf hh u j) (by norm_num)
      _ = (2 * C₂) * dgL2NormSq xa h (dgModalReconstruct xa h u) := by
          rw [← Finset.mul_sum, dgL2NormSq_def]; ring
  linarith

/-! ### 3. Exact $L^2$-Projection $P_k$ and Integral Taylor Remainder -/

/-- Modal coefficients of the cellwise $L^2$-projection $P_k q \in V_h^k$ on uniform cells. -/
def dgL2ProjCoeff (k N : ℕ) (xa h : ℝ) (q : ℝ → ℝ) : Fin N × Fin (k + 1) → ℝ :=
  fun jm ↦
    ((localMassMatrix k)⁻¹ *ᵥ
      fun l : Fin (k + 1) ↦
        h⁻¹ * ∫ x in uniformCellLeft xa h jm.1..uniformCellRight xa h jm.1,
          q x * dgModalBasis xa h jm.1 l x) jm.2

/-- Definitional unfolding of `dgL2ProjCoeff`. -/
lemma dgL2ProjCoeff_def (k N : ℕ) (xa h : ℝ) (q : ℝ → ℝ) (jm : Fin N × Fin (k + 1)) :
    dgL2ProjCoeff k N xa h q jm =
      ((localMassMatrix k)⁻¹ *ᵥ
        fun l : Fin (k + 1) ↦
          h⁻¹ * ∫ x in uniformCellLeft xa h jm.1..uniformCellRight xa h jm.1,
            q x * dgModalBasis xa h jm.1 l x) jm.2 := by rfl

/-- Cellwise $L^2$-projection error $P_k^\perp q = q - P_k q$. -/
def dgL2ProjError (k N : ℕ) (xa h : ℝ) (q : ℝ → ℝ) (j : Fin N) (x : ℝ) : ℝ :=
  q x - dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q) j x

/-- Definitional unfolding of `dgL2ProjError`. -/
lemma dgL2ProjError_def (k N : ℕ) (xa h : ℝ) (q : ℝ → ℝ) (j : Fin N) (x : ℝ) :
    dgL2ProjError k N xa h q j x =
      q x - dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q) j x := by rfl

/-- Orthogonality of `dgL2ProjError` against every modal basis function $\xi_j^l$ on cell $I_j$. -/
lemma dgL2Proj_orthogonal_basis {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h) {q : ℝ → ℝ}
    (j : Fin N) (hq : ContinuousOn q (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (l : Fin (k + 1)) :
    ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
      dgL2ProjError k N xa h q j x * dgModalBasis xa h j l x = 0 := by
  have hab := uniformCellLeft_le_right xa hh.le j
  have hqi : IntervalIntegrable (fun x ↦ q x * dgModalBasis xa h j l x) volume _ _ :=
    (hq.mul (continuous_dgModalBasis xa h j l).continuousOn).intervalIntegrable_of_Icc hab
  have hpi : IntervalIntegrable
      (fun x ↦ dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q) j x * dgModalBasis xa h j l x)
      volume (uniformCellLeft xa h j) (uniformCellRight xa h j) :=
    ((continuous_dgModalReconstruct xa h _ j).mul
      (continuous_dgModalBasis xa h j l)).intervalIntegrable
        (uniformCellLeft xa h j) (uniformCellRight xa h j)
  have hsub : (fun x ↦ dgL2ProjError k N xa h q j x * dgModalBasis xa h j l x) =
      fun x ↦ q x * dgModalBasis xa h j l x -
        dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q) j x * dgModalBasis xa h j l x := by
    funext x; rw [dgL2ProjError_def]; ring
  rw [hsub, intervalIntegral.integral_sub hqi hpi]
  set rhs : Fin (k + 1) → ℝ := fun r ↦
    h⁻¹ * ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
      q x * dgModalBasis xa h j r x
  have hproj_eq :
      ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q) j x * dgModalBasis xa h j l x =
      ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
        q x * dgModalBasis xa h j l x := by
    have hexp : (fun x ↦ dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q) j x *
          dgModalBasis xa h j l x) =
        fun x ↦ ∑ m : Fin (k + 1),
          dgL2ProjCoeff k N xa h q (j, m) *
            (dgModalBasis xa h j m x * dgModalBasis xa h j l x) := by
      funext x; rw [dgModalReconstruct_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, intervalIntegral_sum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_dgModalBasis_mul hh j l]
      have hdet : IsUnit (localMassMatrix k).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_localMassMatrix k)
      have hmul : ∑ m : Fin (k + 1), dgL2ProjCoeff k N xa h q (j, m) * (h * localMassMatrix k l m) =
          h * (localMassMatrix k *ᵥ ((localMassMatrix k)⁻¹ *ᵥ rhs)) l := by
        rw [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [dgL2ProjCoeff_def]; ring
      rw [hmul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
      simp only [rhs]; field_simp [hh.ne']
    · intro m _
      exact (continuous_const.mul ((continuous_dgModalBasis xa h j m).mul
        (continuous_dgModalBasis xa h j l))).intervalIntegrable _ _
  rw [hproj_eq, sub_self]

/-- Exact $L^2$-orthogonality of the projection error $P_k^\perp q$ against $V_h^k$ on
cell $I_j$. -/
theorem dgL2Proj_orthogonal {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h) {q : ℝ → ℝ}
    (j : Fin N) (hq : ContinuousOn q (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (v : Fin N × Fin (k + 1) → ℝ) :
    ∫ x in uniformCellLeft xa h j..uniformCellRight xa h j,
      dgL2ProjError k N xa h q j x * dgModalReconstruct xa h v j x = 0 := by
  have hab := uniformCellLeft_le_right xa hh.le j
  have herr_cont : ContinuousOn (dgL2ProjError k N xa h q j)
      (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)) :=
    hq.sub (continuous_dgModalReconstruct xa h _ j).continuousOn
  have hexp : (fun x ↦ dgL2ProjError k N xa h q j x * dgModalReconstruct xa h v j x) =
      fun x ↦ ∑ l : Fin (k + 1),
        v (j, l) * (dgL2ProjError k N xa h q j x * dgModalBasis xa h j l x) := by
    funext x; rw [dgModalReconstruct_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp, intervalIntegral_sum]
  · refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, dgL2Proj_orthogonal_basis xa hh j hq l, mul_zero]
  · intro l _
    exact (continuousOn_const.mul
      (herr_cont.mul (continuous_dgModalBasis xa h j l).continuousOn)).intervalIntegrable_of_Icc hab

/-- Pythagorean decomposition of the cell $L^2$ error around the $L^2$-projection $P_k q$. -/
theorem dgL2Proj_pythagoras {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h) {q : ℝ → ℝ}
    (j : Fin N) (hq : ContinuousOn q (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (v : Fin N × Fin (k + 1) → ℝ) :
    cellL2NormSq xa h j (fun x ↦ q x - dgModalReconstruct xa h v j x) =
      cellL2NormSq xa h j (dgL2ProjError k N xa h q j) +
        cellL2NormSq xa h j (dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q - v) j) := by
  have hab := uniformCellLeft_le_right xa hh.le j
  let w : Fin N × Fin (k + 1) → ℝ := dgL2ProjCoeff k N xa h q - v
  have herr_cont : ContinuousOn (dgL2ProjError k N xa h q j)
      (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)) :=
    hq.sub (continuous_dgModalReconstruct xa h _ j).continuousOn
  have hw_cont : ContinuousOn (dgModalReconstruct xa h w j)
      (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)) :=
    (continuous_dgModalReconstruct xa h w j).continuousOn
  have h1 : IntervalIntegrable (fun x ↦ dgL2ProjError k N xa h q j x ^ 2) volume _ _ :=
    (herr_cont.pow 2).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable
      (fun x ↦ 2 * (dgL2ProjError k N xa h q j x * dgModalReconstruct xa h w j x)) volume _ _ :=
    ((herr_cont.mul hw_cont).intervalIntegrable_of_Icc hab).const_mul 2
  have h3 : IntervalIntegrable (fun x ↦ dgModalReconstruct xa h w j x ^ 2) volume _ _ :=
    (hw_cont.pow 2).intervalIntegrable_of_Icc hab
  have hexp : (fun x ↦ (q x - dgModalReconstruct xa h v j x) ^ 2) =
      fun x ↦ dgL2ProjError k N xa h q j x ^ 2 +
        2 * (dgL2ProjError k N xa h q j x * dgModalReconstruct xa h w j x) +
        dgModalReconstruct xa h w j x ^ 2 := by
    funext x
    have hsplit : q x - dgModalReconstruct xa h v j x =
        dgL2ProjError k N xa h q j x + dgModalReconstruct xa h w j x := by
      simp only [dgL2ProjError_def, w, dgModalReconstruct_sub]; ring
    rw [hsplit]; ring
  rw [cellL2NormSq_def, hexp, intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    dgL2Proj_orthogonal xa hh j hq w, mul_zero, add_zero]
  rfl

/-- Best-approximation property of the $L^2$-projection $P_k$ on each cell $I_j$. -/
theorem dgL2Proj_best_approx {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h) {q : ℝ → ℝ}
    (j : Fin N) (hq : ContinuousOn q (Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)))
    (v : Fin N × Fin (k + 1) → ℝ) :
    cellL2NormSq xa h j (dgL2ProjError k N xa h q j) ≤
      cellL2NormSq xa h j (fun x ↦ q x - dgModalReconstruct xa h v j x) := by
  rw [dgL2Proj_pythagoras xa hh j hq v]
  linarith [cellL2NormSq_nonneg xa hh.le j
    (dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q - v) j)]

/-- Degree-$k$ Taylor polynomial of $q$ expanded around $x_0$:
$T_k q(x) = \sum_{m=0}^k \frac{q^{(m)}(x_0)}{m!} (x - x_0)^m$. -/
def taylorPoly (k : ℕ) (q : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (m.factorial : ℝ)⁻¹ * iteratedDeriv m q x₀ * (x - x₀) ^ m

/-- Modal coefficients of the cellwise degree-$k$ Taylor polynomial of $q$ around $x_j$. -/
def taylorModalCoeff (k N : ℕ) (xa h : ℝ) (q : ℝ → ℝ) : Fin N × Fin (k + 1) → ℝ :=
  fun jm ↦ (jm.2.1.factorial : ℝ)⁻¹ * iteratedDeriv jm.2.1 q (uniformCellCenter xa h jm.1) *
    h ^ jm.2.1

/-- Modal reconstruction of `taylorModalCoeff` equals `taylorPoly` on cell $I_j$. -/
lemma taylorPoly_eq_dgModalReconstruct {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : h ≠ 0) (q : ℝ → ℝ)
    (j : Fin N) (x : ℝ) :
    taylorPoly k q (uniformCellCenter xa h j) x =
      dgModalReconstruct xa h (taylorModalCoeff k N xa h q) j x := by
  rw [taylorPoly, dgModalReconstruct_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [taylorModalCoeff, dgModalBasis_def, div_pow]; field_simp [hh]

/-- Spatial derivative of `taylorPoly (m + 1) q x₀` is `taylorPoly m (deriv q) x₀`. -/
lemma hasDerivAt_taylorPoly_succ (m : ℕ) (q : ℝ → ℝ) (x₀ x : ℝ) :
    HasDerivAt (taylorPoly (m + 1) q x₀) (taylorPoly m (deriv q) x₀ x) x := by
  have heq : taylorPoly (m + 1) q x₀ = fun y ↦
      q x₀ + ∑ r ∈ Finset.range (m + 1),
        ((r + 1).factorial : ℝ)⁻¹ * iteratedDeriv (r + 1) q x₀ * (y - x₀) ^ (r + 1) := by
    funext y; unfold taylorPoly; rw [Finset.sum_range_succ']; simp [add_comm]
  rw [heq]
  have hsum : HasDerivAt
      (fun y ↦ ∑ r ∈ Finset.range (m + 1),
        ((r + 1).factorial : ℝ)⁻¹ * iteratedDeriv (r + 1) q x₀ * (y - x₀) ^ (r + 1))
      (∑ r ∈ Finset.range (m + 1),
        (r.factorial : ℝ)⁻¹ * iteratedDeriv r (deriv q) x₀ * (x - x₀) ^ r) x := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * (x - x₀) ^ r) x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).fun_pow (r + 1)
    have hmul := hpow.const_mul (((r + 1).factorial : ℝ)⁻¹ * iteratedDeriv (r + 1) q x₀)
    have hcoef : ((r + 1).factorial : ℝ)⁻¹ * iteratedDeriv (r + 1) q x₀ *
          (((r + 1 : ℕ) : ℝ) * (x - x₀) ^ r) =
        (r.factorial : ℝ)⁻¹ * iteratedDeriv r (deriv q) x₀ * (x - x₀) ^ r := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, iteratedDeriv_succ']
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)]
    rwa [hcoef] at hmul
  simpa [taylorPoly] using hsum.const_add (q x₀)

/-- Exact integral Taylor remainder formula for $q \in C^{k+1}(\mathbb{R})$:
$q(x) - T_k q(x) = \frac{1}{k!} \int_{x_0}^x (x - t)^k q^{(k+1)}(t)\,dt$. -/
theorem taylor_integral_remainder :
    ∀ (k : ℕ) {q : ℝ → ℝ} (_ : ContDiff ℝ (k + 1) q) (x₀ x : ℝ),
      q x - taylorPoly k q x₀ x =
        (k.factorial : ℝ)⁻¹ * ∫ t in x₀..x, (x - t) ^ k * iteratedDeriv (k + 1) q t
  | 0, q, hq, x₀, x => by
    have hq1 : ContDiff ℝ 1 q := by simpa using hq
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hq1.differentiable (by decide) t).hasDerivAt)
      ((hq1.continuous_deriv (by decide)).intervalIntegrable x₀ x)
    simp only [taylorPoly, zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, iteratedDeriv_zero, pow_zero, mul_one, one_mul, iteratedDeriv_one]
    exact hftc.symm
  | k + 1, q, hq, x₀, x => by
    have ih := taylor_integral_remainder k (hq.of_le (by exact_mod_cast Nat.le_succ (k + 1))) x₀ x
    have hcd_k1 : ContDiff ℝ 1 (iteratedDeriv (k + 1) q) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 (k + 1) (by simpa [Nat.cast_add, add_comm] using hq)
    have hu : ∀ t ∈ Set.uIcc x₀ x,
        HasDerivAt (fun s ↦ -(((k + 1 : ℝ)⁻¹) * (x - s) ^ (k + 1))) ((x - t) ^ k) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        simpa using (hasDerivAt_const t x).fun_sub (hasDerivAt_id t)
      have h2 := ((h1.fun_pow (k + 1)).const_mul ((k + 1 : ℝ)⁻¹)).fun_neg
      have hval : -((k + 1 : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * (x - t) ^ (k + 1 - 1) * -1)) =
          (x - t) ^ k := by
        rw [Nat.add_sub_cancel]; push_cast; field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
      rwa [hval] at h2
    have hv : ∀ t ∈ Set.uIcc x₀ x,
        HasDerivAt (iteratedDeriv (k + 1) q) (iteratedDeriv (k + 2) q t) t := fun t _ ↦ by
      rw [iteratedDeriv_succ (n := k + 1)]
      exact (hcd_k1.differentiable (by decide) t).hasDerivAt
    have hcont_k2 : Continuous (iteratedDeriv (k + 2) q) := by
      rw [iteratedDeriv_succ (n := k + 1)]; exact hcd_k1.continuous_deriv (by decide)
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu hv
      ((by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ k).intervalIntegrable _ _)
      (hcont_k2.intervalIntegrable _ _)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, neg_zero, zero_mul,
      neg_mul, sub_neg_eq_add, zero_add] at hibp
    have hi1 : IntervalIntegrable (fun t ↦ (x - t) ^ k * iteratedDeriv (k + 1) q t) volume x₀ x :=
      ((by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ k).mul hcd_k1.continuous).intervalIntegrable
        _ _
    have hi2 : IntervalIntegrable
        (fun t ↦ -((k + 1 : ℝ)⁻¹ * (x - t) ^ (k + 1) * iteratedDeriv (k + 2) q t)) volume x₀ x :=
      (((by fun_prop : Continuous fun t : ℝ ↦ (k + 1 : ℝ)⁻¹ * (x - t) ^ (k + 1)).mul
        hcont_k2).neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg] at hibp
    have hpull : ∫ t in x₀..x, (k + 1 : ℝ)⁻¹ * (x - t) ^ (k + 1) * iteratedDeriv (k + 2) q t =
        (k + 1 : ℝ)⁻¹ * ∫ t in x₀..x, (x - t) ^ (k + 1) * iteratedDeriv (k + 2) q t := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
    have htaylor : taylorPoly (k + 1) q x₀ x =
        taylorPoly k q x₀ x +
          ((k + 1).factorial : ℝ)⁻¹ * iteratedDeriv (k + 1) q x₀ * (x - x₀) ^ (k + 1) := by
      unfold taylorPoly; rw [Finset.sum_range_succ]
    have hfac : ((k + 1).factorial : ℝ)⁻¹ = (k.factorial : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]; push_cast; rfl
    have hstep : ∫ t in x₀..x, (x - t) ^ k * iteratedDeriv (k + 1) q t =
        (k + 1 : ℝ)⁻¹ * (x - x₀) ^ (k + 1) * iteratedDeriv (k + 1) q x₀ +
          (k + 1 : ℝ)⁻¹ * ∫ t in x₀..x, (x - t) ^ (k + 1) * iteratedDeriv (k + 2) q t := by
      linarith
    rw [htaylor, sub_add_eq_sub_sub, ih, hstep, hfac]; ring

/-- Pointwise squared Taylor remainder bound on cell $I_j$ in terms of the $L^2$ seminorm
$\|q^{(k+1)}\|_{I_j}^2$. -/
lemma taylor_remainder_pointwise_sq_bound {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h) {q : ℝ → ℝ}
    (hq : ContDiff ℝ (k + 1) q) (j : Fin N)
    {x : ℝ} (hx : x ∈ Set.Icc (uniformCellLeft xa h j) (uniformCellRight xa h j)) :
    (q x - taylorPoly k q (uniformCellCenter xa h j) x) ^ 2 ≤
      ((k.factorial : ℝ)⁻¹) ^ 2 * h ^ (2 * k + 1) *
        cellL2NormSq xa h j (iteratedDeriv (k + 1) q) := by
  let a := uniformCellLeft xa h j
  let b := uniformCellRight xa h j
  let x₀ := uniformCellCenter xa h j
  have hx₀ : x₀ ∈ Set.Icc a b := uniformCellCenter_mem_Icc xa hh.le j
  have hcont_d : Continuous (iteratedDeriv (k + 1) q) :=
    hq.continuous_iteratedDeriv (k + 1) (by simp)
  rw [taylor_integral_remainder k hq x₀ x, mul_pow]
  have hp_le_r : min x₀ x ≤ max x₀ x := min_le_max
  have hsymm : (∫ t in x₀..x, (x - t) ^ k * iteratedDeriv (k + 1) q t) ^ 2 =
      (∫ t in min x₀ x..max x₀ x, (x - t) ^ k * iteratedDeriv (k + 1) q t) ^ 2 := by
    rcases le_total x₀ x with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, intervalIntegral.integral_symm x₀ x, neg_sq]
  rw [hsymm]
  have hcs := intervalIntegral_mul_sq_le hp_le_r
    (by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ k).continuousOn hcont_d.continuousOn
  have hba : b - a = h := by
    change uniformCellRight xa h j - uniformCellLeft xa h j = h
    rw [uniformCellRight_def, uniformCellLeft_def]; ring
  have hlen : max x₀ x - min x₀ x ≤ h := by
    have ha_p : a ≤ min x₀ x := le_min hx₀.1 hx.1
    have hr_b : max x₀ x ≤ b := max_le hx₀.2 hx.2
    linarith
  have hker : ∫ t in min x₀ x..max x₀ x, ((x - t) ^ k) ^ 2 ≤ h ^ (2 * k + 1) := by
    have hpt : ∀ t ∈ Set.Icc (min x₀ x) (max x₀ x), ((x - t) ^ k) ^ 2 ≤ h ^ (2 * k) := fun t ht ↦ by
      have hxt : |x - t| ≤ h := abs_le.mpr
        ⟨by linarith [min_le_right x₀ x, ht.2], by linarith [le_max_right x₀ x, ht.1]⟩
      calc ((x - t) ^ k) ^ 2 = |x - t| ^ (2 * k) := by
            rw [← pow_mul, mul_comm k 2, pow_mul, ← sq_abs, ← pow_mul]
        _ ≤ h ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) hxt (2 * k)
    have hle := intervalIntegral.integral_mono_on hp_le_r
      ((by fun_prop : Continuous fun t : ℝ ↦ ((x - t) ^ k) ^ 2).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans <|
      (mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (pow_succ' h (2 * k)).symm
  have hsub_int : ∫ t in min x₀ x..max x₀ x, iteratedDeriv (k + 1) q t ^ 2 ≤
      cellL2NormSq xa h j (iteratedDeriv (k + 1) q) := by
    rw [cellL2NormSq_def]
    have hfi := (hcont_d.pow 2).intervalIntegrable (μ := volume)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hfi a (min x₀ x))
      (hfi (min x₀ x) (max x₀ x))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hfi a (max x₀ x))
      (hfi (max x₀ x) b)
    simp only [Pi.pow_apply] at h1 h2
    have hnn1 : 0 ≤ ∫ t in a..min x₀ x, iteratedDeriv (k + 1) q t ^ 2 :=
      intervalIntegral.integral_nonneg (le_min hx₀.1 hx.1) fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ t in max x₀ x..b, iteratedDeriv (k + 1) q t ^ 2 :=
      intervalIntegral.integral_nonneg (max_le hx₀.2 hx.2) fun _ _ ↦ sq_nonneg _
    change _ ≤ ∫ t in a..b, iteratedDeriv (k + 1) q t ^ 2; linarith
  have hprod : (∫ t in min x₀ x..max x₀ x, ((x - t) ^ k) ^ 2) *
        (∫ t in min x₀ x..max x₀ x, iteratedDeriv (k + 1) q t ^ 2) ≤
      h ^ (2 * k + 1) * cellL2NormSq xa h j (iteratedDeriv (k + 1) q) :=
    mul_le_mul hker hsub_int
      (intervalIntegral.integral_nonneg hp_le_r fun _ _ ↦ sq_nonneg _) (by positivity)
  calc ((k.factorial : ℝ)⁻¹) ^ 2 *
          (∫ t in min x₀ x..max x₀ x, (x - t) ^ k * iteratedDeriv (k + 1) q t) ^ 2
      ≤ ((k.factorial : ℝ)⁻¹) ^ 2 *
          (h ^ (2 * k + 1) * cellL2NormSq xa h j (iteratedDeriv (k + 1) q)) :=
        mul_le_mul_of_nonneg_left (hcs.trans hprod) (sq_nonneg _)
    _ = ((k.factorial : ℝ)⁻¹) ^ 2 * h ^ (2 * k + 1) *
          cellL2NormSq xa h j (iteratedDeriv (k + 1) q) := by ring

/-- Cellwise $L^2$ Taylor remainder bound on $I_j$. -/
lemma taylor_remainder_cell_L2_bound {k N : ℕ} (xa : ℝ) {h : ℝ} (hh : 0 < h) {q : ℝ → ℝ}
    (hq : ContDiff ℝ (k + 1) q) (j : Fin N) :
    cellL2Norm xa h j (fun x ↦ q x - taylorPoly k q (uniformCellCenter xa h j) x) ≤
      (k.factorial : ℝ)⁻¹ * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
  have hcont : Continuous (fun x ↦ (q x - taylorPoly k q (uniformCellCenter xa h j) x) ^ 2) := by
    have htp : Continuous (taylorPoly k q (uniformCellCenter xa h j)) := by
      unfold taylorPoly; fun_prop
    exact (hq.continuous.sub htp).pow 2
  have hle := intervalIntegral.integral_mono_on (uniformCellLeft_le_right xa hh.le j)
    (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
    (fun x hx ↦ taylor_remainder_pointwise_sq_bound xa hh hq j hx)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show uniformCellRight xa h j - uniformCellLeft xa h j = h by
      rw [uniformCellRight_def, uniformCellLeft_def]; ring] at hle
  have hdq_nn : 0 ≤ cellL2Norm xa h j (iteratedDeriv (k + 1) q) := Real.sqrt_nonneg _
  rw [cellL2Norm_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [cellL2NormSq_def]
  refine hle.trans_eq ?_
  rw [mul_pow, mul_pow, sq_cellL2Norm xa hh.le]
  have hpow : h * h ^ (2 * k + 1) = (h ^ (k + 1)) ^ 2 := by
    rw [← pow_succ', ← pow_mul]; congr 1; omega
  calc h * (((k.factorial : ℝ)⁻¹) ^ 2 * h ^ (2 * k + 1) *
          cellL2NormSq xa h j (iteratedDeriv (k + 1) q))
      = ((k.factorial : ℝ)⁻¹) ^ 2 * (h * h ^ (2 * k + 1)) *
          cellL2NormSq xa h j (iteratedDeriv (k + 1) q) := by ring
    _ = _ := by rw [hpow]

/-! ### 4. Projection Error Estimates (Lemma B.2, `eqn:2.20`–`eqn:2.21`) -/

/-- Cellwise Lemma B.2 (`eqn:2.20` for $D = I_j$): simultaneous $L^2$, $H^1$, and $L^\infty$
projection error estimates with a constant depending only on the polynomial degree $k$. -/
theorem lemma_B2_proj_error_cell (k : ℕ) :
    ∃ c > 0, ∀ {N : ℕ} {xa h : ℝ} (_ : 0 < h) {q : ℝ → ℝ} (_ : ContDiff ℝ (k + 1) q) (j : Fin N),
      cellL2Norm xa h j (dgL2ProjError k N xa h q j) +
        h * cellL2Norm xa h j
          (fun x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) +
        Real.sqrt h * cellLInfNorm xa h j (dgL2ProjError k N xa h q j) ≤
        c * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
  obtain ⟨Cinf, hCinf, hinv_inf⟩ := cell_inverse_LInf_ineq k
  obtain ⟨Cder, hCder, hinv_der⟩ := cell_inverse_deriv_ineq k
  let cT : ℝ := (k.factorial : ℝ)⁻¹
  let cDT : ℝ := if k = 0 then 1 else ((k - 1).factorial : ℝ)⁻¹
  let c : ℝ := cT + (cDT + Real.sqrt Cder * cT) + (cT + Real.sqrt Cinf * cT)
  refine ⟨c, by positivity, ?_⟩
  intro N xa h hh q hq j
  let tC := taylorModalCoeff k N xa h q
  let wC := dgL2ProjCoeff k N xa h q - tC
  have hq_cont := hq.continuous
  have hq'_cont : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have ht_eq : ∀ x, dgModalReconstruct xa h tC j x =
      taylorPoly k q (uniformCellCenter xa h j) x :=
    fun x ↦ (taylorPoly_eq_dgModalReconstruct xa hh.ne' q j x).symm
  have hRT_L2 : cellL2Norm xa h j (fun x ↦ q x - dgModalReconstruct xa h tC j x) ≤
      cT * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    simpa only [ht_eq] using taylor_remainder_cell_L2_bound xa hh hq j
  have hpyth := dgL2Proj_pythagoras xa hh j hq_cont.continuousOn tC
  have herr_L2 : cellL2Norm xa h j (dgL2ProjError k N xa h q j) ≤
      cT * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) :=
    (Real.sqrt_le_sqrt (dgL2Proj_best_approx xa hh j hq_cont.continuousOn tC)).trans hRT_L2
  have hw_L2 : cellL2Norm xa h j (dgModalReconstruct xa h wC j) ≤
      cT * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    have hnn := cellL2NormSq_nonneg xa hh.le j (dgL2ProjError k N xa h q j)
    have hle : cellL2NormSq xa h j (dgModalReconstruct xa h wC j) ≤
        cellL2NormSq xa h j (fun x ↦ q x - dgModalReconstruct xa h tC j x) := by
      change cellL2NormSq xa h j (dgModalReconstruct xa h (dgL2ProjCoeff k N xa h q - tC) j) ≤ _
      linarith
    exact (Real.sqrt_le_sqrt hle).trans hRT_L2
  have hRT_deriv : h * cellL2Norm xa h j (fun x ↦ deriv q x - dgModalDeriv xa h tC j x) ≤
      cDT * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    cases k with
    | zero =>
      have h0 : ∀ x, dgModalDeriv xa h tC j x = 0 := fun x ↦ by simp [dgModalDeriv_def]
      simp only [h0, sub_zero, cDT, ↓reduceIte, zero_add, pow_one, one_mul, iteratedDeriv_one]
      exact le_rfl
    | succ m =>
      have hderiv_eq : ∀ x, dgModalDeriv xa h tC j x =
          taylorPoly m (deriv q) (uniformCellCenter xa h j) x := fun x ↦ by
        have h1 : HasDerivAt (taylorPoly (m + 1) q (uniformCellCenter xa h j))
            (dgModalDeriv xa h tC j x) x := by
          rw [show taylorPoly (m + 1) q (uniformCellCenter xa h j) =
            dgModalReconstruct xa h tC j from funext fun y ↦ (ht_eq y).symm]
          exact hasDerivAt_dgModalReconstruct xa h tC j x
        exact h1.unique (hasDerivAt_taylorPoly_succ m q (uniformCellCenter xa h j) x)
      have hq' : ContDiff ℝ (m + 1) (deriv q) :=
        (show ContDiff ℝ (((m : WithTop ℕ∞) + 1) + 1) q by
          simpa [Nat.cast_add, add_assoc] using hq).deriv'
      have hbd := taylor_remainder_cell_L2_bound xa hh hq' j
      rw [(iteratedDeriv_succ' (f := q) (n := m + 1)).symm] at hbd
      rw [show cDT = (m.factorial : ℝ)⁻¹ by simp [cDT]]; simp_rw [hderiv_eq]
      exact (mul_le_mul_of_nonneg_left hbd hh.le).trans_eq (by rw [pow_succ']; ring)
  have hw_deriv : h * cellL2Norm xa h j (dgModalDeriv xa h wC j) ≤
      Real.sqrt Cder * cT * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    have hsqrt : h * cellL2Norm xa h j (dgModalDeriv xa h wC j) ≤
        Real.sqrt Cder * cellL2Norm xa h j (dgModalReconstruct xa h wC j) := by
      have h1 := Real.sqrt_le_sqrt (hinv_der (xa := xa) hh wC j)
      rwa [Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le, Real.sqrt_mul hCder.le] at h1
    exact hsqrt.trans <| (mul_le_mul_of_nonneg_left hw_L2 (Real.sqrt_nonneg _)).trans_eq (by ring)
  have herr_deriv : h * cellL2Norm xa h j
        (fun x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) ≤
      (cDT + Real.sqrt Cder * cT) * h ^ (k + 1) *
        cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    have hsplit : (fun x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) =
        fun x ↦ (deriv q x - dgModalDeriv xa h tC j x) - dgModalDeriv xa h wC j x := by
      funext x; simp only [wC, dgModalDeriv_sub]; ring
    rw [hsplit]
    have hsub_le := cellL2Norm_sub_le xa hh.le j
      (f := fun x ↦ deriv q x - dgModalDeriv xa h tC j x) (g := dgModalDeriv xa h wC j)
      (hq'_cont.sub (continuous_dgModalDeriv xa h tC j)).continuousOn
      (continuous_dgModalDeriv xa h wC j).continuousOn
    have hmul := mul_le_mul_of_nonneg_left hsub_le hh.le
    linarith
  have hRT_inf : Real.sqrt h *
        cellLInfNorm xa h j (fun x ↦ q x - dgModalReconstruct xa h tC j x) ≤
      cT * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    have hlinf : cellLInfNorm xa h j (fun x ↦ q x - dgModalReconstruct xa h tC j x) ≤
        cT * Real.sqrt (h ^ (2 * k + 1)) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) :=
      cellLInfNorm_le xa hh.le j fun x hx ↦ by
        rw [ht_eq]
        have h1 := Real.sqrt_le_sqrt (taylor_remainder_pointwise_sq_bound xa hh hq j hx)
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h1
    have hsqh : Real.sqrt h * Real.sqrt (h ^ (2 * k + 1)) = h ^ (k + 1) := by
      rw [← Real.sqrt_mul hh.le,
        show h * h ^ (2 * k + 1) = (h ^ (k + 1)) ^ 2 by rw [← pow_succ', ← pow_mul]; congr 1; omega,
        Real.sqrt_sq (by positivity)]
    exact (mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg h)).trans_eq (by
      calc Real.sqrt h * (cT * Real.sqrt (h ^ (2 * k + 1)) *
              cellL2Norm xa h j (iteratedDeriv (k + 1) q))
          = cT * (Real.sqrt h * Real.sqrt (h ^ (2 * k + 1))) *
              cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by ring
        _ = _ := by rw [hsqh])
  have hw_inf : Real.sqrt h * cellLInfNorm xa h j (dgModalReconstruct xa h wC j) ≤
      Real.sqrt Cinf * cT * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    have hsqrt : Real.sqrt h * cellLInfNorm xa h j (dgModalReconstruct xa h wC j) ≤
        Real.sqrt Cinf * cellL2Norm xa h j (dgModalReconstruct xa h wC j) := by
      have h1 := Real.sqrt_le_sqrt (hinv_inf (xa := xa) hh wC j)
      rwa [Real.sqrt_mul hh.le,
        Real.sqrt_sq (cellLInfNorm_nonneg xa hh.le j
          (continuous_dgModalReconstruct xa h wC j).continuousOn),
        Real.sqrt_mul hCinf.le] at h1
    exact hsqrt.trans <| (mul_le_mul_of_nonneg_left hw_L2 (Real.sqrt_nonneg _)).trans_eq (by ring)
  have herr_inf : Real.sqrt h * cellLInfNorm xa h j (dgL2ProjError k N xa h q j) ≤
      (cT + Real.sqrt Cinf * cT) * h ^ (k + 1) *
        cellL2Norm xa h j (iteratedDeriv (k + 1) q) := by
    have hsplit : dgL2ProjError k N xa h q j =
        fun x ↦ (q x - dgModalReconstruct xa h tC j x) - dgModalReconstruct xa h wC j x := by
      funext x; simp only [dgL2ProjError_def, wC, dgModalReconstruct_sub]; ring
    rw [hsplit]
    have hsub_le := cellLInfNorm_sub_le xa hh.le j
      (f := fun x ↦ q x - dgModalReconstruct xa h tC j x)
      (g := dgModalReconstruct xa h wC j)
      (hq_cont.sub (continuous_dgModalReconstruct xa h tC j)).continuousOn
      (continuous_dgModalReconstruct xa h wC j).continuousOn
    have hmul := mul_le_mul_of_nonneg_left hsub_le (Real.sqrt_nonneg h)
    linarith
  simp only [c]; linarith

/-- Global Lemma B.2 (`eqn:2.20` for $D = \Omega$): broken $L^2$, $H^1$, and $L^\infty$
projection error estimates with a constant depending only on the polynomial degree $k$. -/
theorem lemma_B2_proj_error_global (k : ℕ) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {xa h : ℝ} (_ : 0 < h) {q : ℝ → ℝ} (_ : ContDiff ℝ (k + 1) q),
      dgL2Norm xa h (dgL2ProjError k N xa h q) +
        h * dgL2Norm xa h
          (fun j x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) +
        Real.sqrt h * dgLInfNorm xa h (dgL2ProjError k N xa h q) ≤
        c * h ^ (k + 1) * dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) := by
  obtain ⟨c₀, hc₀, hcell⟩ := lemma_B2_proj_error_cell k
  refine ⟨3 * c₀, by positivity, ?_⟩
  intro N _ xa h hh q hq
  have hsplit : ∀ j : Fin N,
      cellL2Norm xa h j (dgL2ProjError k N xa h q j) ≤
        c₀ * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) ∧
      h * cellL2Norm xa h j
          (fun x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) ≤
        c₀ * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) ∧
      Real.sqrt h * cellLInfNorm xa h j (dgL2ProjError k N xa h q j) ≤
        c₀ * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) := fun j ↦ by
    have h0 := hcell (xa := xa) hh hq j
    have hnn1 : 0 ≤ cellL2Norm xa h j (dgL2ProjError k N xa h q j) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ h * cellL2Norm xa h j
        (fun x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) :=
      mul_nonneg hh.le (Real.sqrt_nonneg _)
    have hnn3 : 0 ≤ Real.sqrt h * cellLInfNorm xa h j (dgL2ProjError k N xa h q j) :=
      mul_nonneg (Real.sqrt_nonneg h)
        (cellLInfNorm_nonneg xa hh.le j
          (hq.continuous.sub (continuous_dgModalReconstruct xa h _ j)).continuousOn)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdq_nn : 0 ≤ dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) :=
    Real.sqrt_nonneg _
  have hglob_L2 : dgL2Norm xa h (dgL2ProjError k N xa h q) ≤
      c₀ * h ^ (k + 1) * dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) := by
    rw [dgL2Norm_def]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_dgL2Norm xa hh.le, dgL2NormSq_def, dgL2NormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ cellL2Norm xa h j (dgL2ProjError k N xa h q j) := Real.sqrt_nonneg _
    have hsq := pow_le_pow_left₀ hnn (hsplit j).1 2
    rwa [sq_cellL2Norm xa hh.le, mul_pow, sq_cellL2Norm xa hh.le] at hsq
  have hglob_H1 : h * dgL2Norm xa h
        (fun j x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) ≤
      c₀ * h ^ (k + 1) * dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) := by
    have hsq : (h * dgL2Norm xa h
          (fun j x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x)) ^ 2 ≤
        (c₀ * h ^ (k + 1) * dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q)) ^ 2 := by
      rw [mul_pow, sq_dgL2Norm xa hh.le, mul_pow, sq_dgL2Norm xa hh.le,
        dgL2NormSq_def, dgL2NormSq_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hnn : 0 ≤ h * cellL2Norm xa h j
          (fun x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) :=
        mul_nonneg hh.le (Real.sqrt_nonneg _)
      have hsqj := pow_le_pow_left₀ hnn (hsplit j).2.1 2
      rwa [mul_pow, sq_cellL2Norm xa hh.le, mul_pow, sq_cellL2Norm xa hh.le] at hsqj
    have h1 := Real.sqrt_le_sqrt hsq
    have hnnL : 0 ≤ h * dgL2Norm xa h
        (fun j x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) :=
      mul_nonneg hh.le (Real.sqrt_nonneg _)
    rwa [Real.sqrt_sq hnnL, Real.sqrt_sq (by positivity)] at h1
  have hglob_inf : Real.sqrt h * dgLInfNorm xa h (dgL2ProjError k N xa h q) ≤
      c₀ * h ^ (k + 1) * dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) := by
    have hsup : dgLInfNorm xa h (dgL2ProjError k N xa h q) ≤
        (c₀ * h ^ (k + 1) * dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q)) /
          Real.sqrt h := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hh), mul_comm]
      have hle_glob : cellL2Norm xa h j (iteratedDeriv (k + 1) q) ≤
          dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) :=
        Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun i _ ↦ cellL2NormSq_nonneg xa hh.le i _) (Finset.mem_univ j))
      exact (hsplit j).2.2.trans (mul_le_mul_of_nonneg_left hle_glob (by positivity))
    exact (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg h)).trans_eq
      (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne')
  linarith

/-- Global trace Lemma B.2 (`eqn:2.21`):
$\|P_k^\perp q\|_\Gamma \le c h^{k + 1/2} \|\partial_x^{k+1} q\|$ with $c > 0$ depending only on
$k$. -/
theorem lemma_B2_proj_trace (k : ℕ) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {xa h : ℝ} (_ : 0 < h) {q : ℝ → ℝ} (_ : ContDiff ℝ (k + 1) q),
      dgTraceNorm xa h (dgL2ProjError k N xa h q) ≤
        c * h ^ ((k : ℝ) + 1 / 2) * dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) := by
  obtain ⟨c₀, hc₀, hcell⟩ := lemma_B2_proj_error_cell k
  refine ⟨Real.sqrt 2 * c₀, by positivity, ?_⟩
  intro N _ xa h hh q hq
  have hcell_inf_sq : ∀ j : Fin N, cellLInfNorm xa h j (dgL2ProjError k N xa h q j) ^ 2 ≤
      c₀ ^ 2 * h ^ (2 * k + 1) * cellL2NormSq xa h j (iteratedDeriv (k + 1) q) := fun j ↦ by
    have h0 := hcell (xa := xa) hh hq j
    have hnn1 : 0 ≤ cellL2Norm xa h j (dgL2ProjError k N xa h q j) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ h * cellL2Norm xa h j
        (fun x ↦ deriv q x - dgModalDeriv xa h (dgL2ProjCoeff k N xa h q) j x) :=
      mul_nonneg hh.le (Real.sqrt_nonneg _)
    have hinf_nn : 0 ≤ Real.sqrt h * cellLInfNorm xa h j (dgL2ProjError k N xa h q j) :=
      mul_nonneg (Real.sqrt_nonneg h)
        (cellLInfNorm_nonneg xa hh.le j
          (hq.continuous.sub (continuous_dgModalReconstruct xa h _ j)).continuousOn)
    have hsq := pow_le_pow_left₀ hinf_nn (show Real.sqrt h *
        cellLInfNorm xa h j (dgL2ProjError k N xa h q j) ≤
      c₀ * h ^ (k + 1) * cellL2Norm xa h j (iteratedDeriv (k + 1) q) by linarith) 2
    rw [mul_pow, Real.sq_sqrt hh.le, mul_pow, mul_pow, sq_cellL2Norm xa hh.le,
      show (h ^ (k + 1)) ^ 2 = h * h ^ (2 * k + 1) by rw [← pow_mul, ← pow_succ']; congr 1; omega]
      at hsq
    exact le_of_mul_le_mul_left (by linarith) hh
  have hrpow : (h ^ ((k : ℝ) + 1 / 2)) ^ 2 = h ^ (2 * k + 1) := by
    rw [← Real.rpow_natCast (h ^ ((k : ℝ) + 1 / 2)) 2, ← Real.rpow_mul hh.le,
      show ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hdq_nn : 0 ≤ dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q) :=
    Real.sqrt_nonneg _
  rw [dgTraceNorm_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have htr := dgTraceNormSq_le_two_mul_sum_cellLInfNorm_sq xa hh.le
    (v := dgL2ProjError k N xa h q)
    (fun j ↦ (hq.continuous.sub (continuous_dgModalReconstruct xa h _ j)).continuousOn)
  calc dgTraceNormSq xa h (dgL2ProjError k N xa h q)
      ≤ 2 * ∑ j : Fin N, cellLInfNorm xa h j (dgL2ProjError k N xa h q j) ^ 2 := htr
    _ ≤ 2 * ∑ j : Fin N,
          c₀ ^ 2 * h ^ (2 * k + 1) * cellL2NormSq xa h j (iteratedDeriv (k + 1) q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcell_inf_sq j) (by norm_num)
    _ = 2 * (c₀ ^ 2 * h ^ (2 * k + 1) *
          dgL2NormSq xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q)) := by
        rw [← Finset.mul_sum, dgL2NormSq_def]
    _ = (Real.sqrt 2 * c₀ * h ^ ((k : ℝ) + 1 / 2) *
          dgL2Norm xa h (fun (_ : Fin N) ↦ iteratedDeriv (k + 1) q)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hrpow,
          sq_dgL2Norm xa hh.le]; ring

end

end

end Papers.arxiv_2307_15899
