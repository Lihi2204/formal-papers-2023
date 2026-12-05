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

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modal Discontinuous Galerkin Matrices and `L²`-Orthogonal Kernel Projection

Construction and structural properties of the 1D periodic modal Discontinuous Galerkin (DG)
discretization with central numerical fluxes:

1. Local reference mass matrix `localMassMatrix` ($M$) and flux-stiffness matrices
   `localStiffFlux1` ($D_1$), `localFluxRight` ($D_2$), and `localFluxLeft` ($D_3$) on the
   monomial basis $\xi_j^m(x) = ((x - x_j)/\Delta x)^m$, $m = 0, \dots, k$.
2. Exact integral representations, positive-definiteness of $M$, skew-symmetry of $D_1$,
   and the transpose relation $D_2^T = -D_3$.
3. Global block-diagonal mass matrix `globalMassMatrix` ($\mathcal{M} = I_N \otimes M$),
   global block-circulant flux matrix `globalFluxMatrix` ($\mathcal{D}$), and the DG matrix
   `dgMatrix` ($A = (\Delta x \mathcal{M})^{-1} \mathcal{D} = \Delta x^{-1} A_1$).
4. Equivalence between the semi-discrete central-flux DG weak formulation on a uniform periodic
   mesh and the coefficient ODE $\frac{d\mathbf{u}}{dt} = A\mathbf{u}$.
5. Similarity of $A$ to the real skew-symmetric matrix `skewSymmForm`
   ($\mathcal{M}^{1/2} A \mathcal{M}^{-1/2}$) and construction of the $L^2$
   ($\mathcal{M}$-orthogonal) projection `dgProjection` ($\Pi$) onto $\ker(A)$ along
   $\mathrm{Range}(A)$, proving $\Pi^2 = \Pi$, $A\Pi = \Pi A = 0$,
   $\mathcal{M}\Pi = \Pi^T\mathcal{M}$, invertibility of $A + \Pi$, and
   $(A + \Pi)^{-1} A = I - \Pi = A (A + \Pi)^{-1}$.

## Main declarations

- `localMassMatrix`, `localStiffFlux1`, `localFluxRight`, `localFluxLeft`
- `posDef_localMassMatrix`, `localStiffFlux1_transpose`, `localFluxRight_transpose`
- `cyclicShiftMatrix`, `globalMassMatrix`, `globalFluxMatrix`, `dgMatrixUnit`, `dgMatrix`
- `posDef_globalMassMatrix`, `globalFluxMatrix_transpose`, `dgMatrix_eq_blockCirculant`
- `skewSymmForm`, `skewSymmForm_transpose`, `dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt`
- `dgModalBasis`, `dgModalReconstruct`, `dgWeakForm_iff_ode`
- `dgProjection`, `dgProjection_mul_self`, `dgMatrix_mul_dgProjection`,
  `dgProjection_mul_dgMatrix`, `isUnit_dgMatrix_add_dgProjection`,
  `dgMatrix_add_dgProjection_inv_mul_dgMatrix`, `dgMatrix_mul_dgMatrix_add_dgProjection_inv`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 2, equations `\eqref{eq:semi-discreteDGschemefortransport}`,
  `\eqref{semi_discrete}`, `\eqref{dg_matrix}`, `\eqref{expression_MD}` (L206–276).
- Appendix A, equation `\eqref{eq:defineDGmattrixA}` (L2071–2185).
- Section 3.1, equations `\eqref{discrete_poisson_dg}`–`\eqref{ampere_DG}`
  (L503–535) for the projection $\Pi$ onto $\ker(A)$.

## Formalization notes

See `README.md#formalization-notes`: for $k \ge 2$, $M$ is non-diagonal in the monomial
basis, so the projection $\Pi$ satisfying $\Pi A = A \Pi = 0$ is the $L^2$
($\mathcal{M}$-orthogonal) projection onto $\ker(A)$ rather than the Euclidean orthogonal
projection of Remark 4 / Appendix C.
-/

namespace Papers.arxiv_2307_15899

open Matrix Polynomial MeasureTheory
open scoped Kronecker MatrixOrder

public section

noncomputable section

private lemma intervalIntegral_sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      have heq : (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by
        funext x; simp [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum s hfs
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hsum, ih hfs]

private lemma kronecker_neg_right {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [kroneckerMap_apply]

/-! ### 1. Local Reference Mass and Flux-Stiffness Matrices -/

/-- Local modal mass matrix $M \in \mathbb{M}_{k+1,k+1}(\mathbb{R})$ on the reference interval
$[-1/2, 1/2]$ with monomial basis $s^m$ ($0 \le m \le k$). -/
def localMassMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun l m ↦
    ((1 / 2 : ℝ) ^ (m.1 + l.1 + 1) / ((m.1 + l.1 + 1 : ℕ) : ℝ)) *
      (1 - (-1 : ℝ) ^ (m.1 + l.1 + 1))

/-- Entry formula for `localMassMatrix`. -/
@[simp]
lemma localMassMatrix_apply (k : ℕ) (l m : Fin (k + 1)) :
    localMassMatrix k l m =
      ((1 / 2 : ℝ) ^ (m.1 + l.1 + 1) / ((m.1 + l.1 + 1 : ℕ) : ℝ)) *
        (1 - (-1 : ℝ) ^ (m.1 + l.1 + 1)) := by
  rfl

/-- Diagonal block $D_1 \in \mathbb{M}_{k+1,k+1}(\mathbb{R})$ combining the volume stiffness
integral and the self-cell central flux contributions, with $(D_1)_{0,0} = 0$. -/
def localStiffFlux1 (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun l m ↦
    if l.1 + m.1 = 0 then 0
    else
      (1 / 2 : ℝ) ^ (m.1 + l.1) * ((l.1 : ℝ) / ((m.1 + l.1 : ℕ) : ℝ) - 1 / 2) *
        (1 - (-1 : ℝ) ^ (m.1 + l.1))

/-- Entry formula for `localStiffFlux1`. -/
@[simp]
lemma localStiffFlux1_apply (k : ℕ) (l m : Fin (k + 1)) :
    localStiffFlux1 k l m =
      if l.1 + m.1 = 0 then 0
      else
        (1 / 2 : ℝ) ^ (m.1 + l.1) * ((l.1 : ℝ) / ((m.1 + l.1 : ℕ) : ℝ) - 1 / 2) *
          (1 - (-1 : ℝ) ^ (m.1 + l.1)) := by
  rfl

/-- Right-neighbor central flux block $D_2 \in \mathbb{M}_{k+1,k+1}(\mathbb{R})$ with
$(D_2)_{l,m} = (-1)^{m+1} (1/2)^{m+l+1}$ in 0-based indexing. -/
def localFluxRight (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun l m ↦ (-1 : ℝ) ^ (m.1 + 1) * (1 / 2 : ℝ) ^ (m.1 + l.1 + 1)

/-- Entry formula for `localFluxRight`. -/
@[simp]
lemma localFluxRight_apply (k : ℕ) (l m : Fin (k + 1)) :
    localFluxRight k l m = (-1 : ℝ) ^ (m.1 + 1) * (1 / 2 : ℝ) ^ (m.1 + l.1 + 1) := by
  rfl

/-- Left-neighbor central flux block $D_3 \in \mathbb{M}_{k+1,k+1}(\mathbb{R})$ with
$(D_3)_{l,m} = (-1)^l (1/2)^{m+l+1}$ in 0-based indexing. -/
def localFluxLeft (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun l m ↦ (-1 : ℝ) ^ l.1 * (1 / 2 : ℝ) ^ (m.1 + l.1 + 1)

/-- Entry formula for `localFluxLeft`. -/
@[simp]
lemma localFluxLeft_apply (k : ℕ) (l m : Fin (k + 1)) :
    localFluxLeft k l m = (-1 : ℝ) ^ l.1 * (1 / 2 : ℝ) ^ (m.1 + l.1 + 1) := by
  rfl

/-- Exact reference integral formula for `localMassMatrix`:
$M_{l,m} = \int_{-1/2}^{1/2} s^{l+m} \, ds$. -/
theorem localMassMatrix_eq_integral (k : ℕ) (l m : Fin (k + 1)) :
    localMassMatrix k l m = ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), s ^ (l.1 + m.1) := by
  rw [integral_pow, localMassMatrix_apply]
  have hpow : (-1 / 2 : ℝ) ^ (l.1 + m.1 + 1) =
      (-1 : ℝ) ^ (l.1 + m.1 + 1) * (1 / 2 : ℝ) ^ (l.1 + m.1 + 1) := by
    rw [← mul_pow]; norm_num
  rw [hpow, add_comm l.1 m.1]
  push_cast
  ring

/-- Symmetry of the local mass matrix $M^T = M$. -/
theorem localMassMatrix_isSymm (k : ℕ) : (localMassMatrix k).IsSymm := by
  ext l m
  simp only [transpose_apply, localMassMatrix_apply, add_comm m.1 l.1]

/-- Quadratic form of the local mass matrix equals the reference $L^2$ norm squared of the
associated degree-$\le k$ polynomial. -/
theorem dotProduct_localMassMatrix_mulVec (k : ℕ) (v : Fin (k + 1) → ℝ) :
    v ⬝ᵥ (localMassMatrix k *ᵥ v) =
      ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (∑ m : Fin (k + 1), v m * s ^ m.1) ^ 2 := by
  have hint : ∀ l m : Fin (k + 1),
      IntervalIntegrable (fun s : ℝ ↦ v l * v m * s ^ (l.1 + m.1)) volume (-1 / 2) (1 / 2) :=
    fun l m ↦ (continuous_const.mul (continuous_pow (l.1 + m.1))).intervalIntegrable _ _
  have hexp : ∀ s : ℝ,
      (∑ m : Fin (k + 1), v m * s ^ m.1) ^ 2 =
        ∑ l : Fin (k + 1), ∑ m : Fin (k + 1), v l * v m * s ^ (l.1 + m.1) := by
    intro s
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_add]; ring
  simp_rw [hexp]
  rw [intervalIntegral_sum]
  · simp_rw [dotProduct, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral_sum _ (fun m _ ↦ hint l m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, localMassMatrix_eq_integral]
    ring
  · intro l _
    have heq : (fun s : ℝ ↦ ∑ m : Fin (k + 1), v l * v m * s ^ (l.1 + m.1)) =
        ∑ m : Fin (k + 1), fun s : ℝ ↦ v l * v m * s ^ (l.1 + m.1) := by
      funext s; simp [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ (fun m _ ↦ hint l m)

/-- The local modal mass matrix $M$ is symmetric positive definite for every degree $k \ge 0$. -/
theorem posDef_localMassMatrix (k : ℕ) : (localMassMatrix k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (localMassMatrix_isSymm k), fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_localMassMatrix_mulVec]
  let p : ℝ[X] := ∑ m : Fin (k + 1), Polynomial.C (v m) * Polynomial.X ^ m.1
  have hp_eval : ∀ s : ℝ, p.eval s = ∑ m : Fin (k + 1), v m * s ^ m.1 := by
    intro s
    change Polynomial.evalRingHom s (∑ m : Fin (k + 1), Polynomial.C (v m) * Polynomial.X ^ m.1) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by simp
  have hp_ne : p ≠ 0 := by
    intro h0
    apply hv
    funext m
    have hcoeff : p.coeff m.1 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hlin : p.coeff m.1 =
        ∑ x : Fin (k + 1), (Polynomial.C (v x) * Polynomial.X ^ x.1).coeff m.1 := by
      change (Polynomial.lcoeff ℝ m.1)
        (∑ x : Fin (k + 1), Polynomial.C (v x) * Polynomial.X ^ x.1) = _
      rw [map_sum]
      rfl
    rw [hlin] at hcoeff
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
    have heq : ∀ x : Fin (k + 1),
        (if m.1 = x.1 then v x else 0) = if x = m then v x else 0 := by
      intro x
      by_cases hxm : x = m
      · subst hxm; simp
      · have hne : m.1 ≠ x.1 := fun h ↦ hxm (Fin.ext h.symm)
        simp [hxm, hne]
    simp_rw [heq] at hcoeff
    simpa using hcoeff
  have hinf : (Set.Ioo (-1 / 2 : ℝ) (1 / 2)).Infinite :=
    Set.Ioo_infinite (by norm_num)
  have hfin : {s : ℝ | p.eval s = 0}.Finite := p.roots.toFinset.finite_toSet.subset fun s hs ↦ by
    have hs' : p.eval s = 0 := hs
    simp [Polynomial.mem_roots hp_ne, hs']
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := (hinf.sdiff hfin).nonempty
  have hcont : ContinuousOn (fun s : ℝ ↦ (∑ m : Fin (k + 1), v m * s ^ m.1) ^ 2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    have hc : Continuous (fun s : ℝ ↦ (∑ m : Fin (k + 1), v m * s ^ m.1) ^ 2) := by
      fun_prop
    exact hc.continuousOn
  refine intervalIntegral.integral_pos (by norm_num) hcont (fun s _ ↦ sq_nonneg _)
    ⟨s₀, Set.Ioo_subset_Icc_self hs₀_mem, ?_⟩
  rw [← hp_eval]
  exact sq_pos_of_ne_zero hs₀_ne

/-- Invertibility of the local modal mass matrix $M$. -/
theorem isUnit_localMassMatrix (k : ℕ) : IsUnit (localMassMatrix k) :=
  (posDef_localMassMatrix k).isUnit

/-- Reference integral plus central-flux formula for $D_1$:
$(D_1)_{l,m} = \int_{-1/2}^{1/2} s^m \frac{d}{ds}(s^l)\,ds -
\frac{1}{2}((1/2)^{m+l} - (-1/2)^{m+l})$. -/
theorem localStiffFlux1_eq_integral_sub_flux (k : ℕ) (l m : Fin (k + 1)) :
    localStiffFlux1 k l m =
      (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), s ^ m.1 * ((l.1 : ℝ) * s ^ (l.1 - 1))) -
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m.1 * (1 / 2 : ℝ) ^ l.1 -
          (-1 / 2 : ℝ) ^ m.1 * (-1 / 2 : ℝ) ^ l.1) := by
  by_cases hl : l.1 = 0
  · simp only [hl, Nat.cast_zero, zero_mul, mul_zero, intervalIntegral.integral_zero,
      zero_sub, pow_zero, mul_one, localStiffFlux1_apply]
    by_cases hm : m.1 = 0
    · simp [hm]
    · have hne : 0 + m.1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, zero_div, zero_sub]
      have hpow : (-1 / 2 : ℝ) ^ m.1 = (-1 : ℝ) ^ m.1 * (1 / 2 : ℝ) ^ m.1 := by
        rw [← mul_pow]; norm_num
      rw [hpow, add_zero]
      ring
  · have hpos : 0 < l.1 := Nat.pos_of_ne_zero hl
    have hne : l.1 + m.1 ≠ 0 := by omega
    have hpow_comb : ∀ s : ℝ, s ^ m.1 * ((l.1 : ℝ) * s ^ (l.1 - 1)) =
        (l.1 : ℝ) * s ^ (m.1 + l.1 - 1) := by
      intro s
      have heq : m.1 + (l.1 - 1) = m.1 + l.1 - 1 := by omega
      rw [mul_left_comm, ← pow_add, heq]
    simp_rw [hpow_comb]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hsucc : m.1 + l.1 - 1 + 1 = m.1 + l.1 := by omega
    have hcast : ((m.1 + l.1 - 1 : ℕ) : ℝ) + 1 = ((m.1 + l.1 : ℕ) : ℝ) := by
      exact_mod_cast hsucc
    rw [hsucc, hcast, localStiffFlux1_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    have hpow : (-1 / 2 : ℝ) ^ (m.1 + l.1) =
        (-1 : ℝ) ^ (m.1 + l.1) * (1 / 2 : ℝ) ^ (m.1 + l.1) := by
      rw [← mul_pow]; norm_num
    rw [← pow_add (1 / 2 : ℝ) m.1 l.1, ← pow_add (-1 / 2 : ℝ) m.1 l.1, hpow]
    ring

/-- Skew-symmetry of $D_1$: $D_1^T = -D_1$. -/
theorem localStiffFlux1_transpose (k : ℕ) : (localStiffFlux1 k)ᵀ = -localStiffFlux1 k := by
  ext l m
  simp only [transpose_apply, Matrix.neg_apply, localStiffFlux1_apply]
  by_cases h0 : l.1 + m.1 = 0
  · have h0' : m.1 + l.1 = 0 := by omega
    simp [h0, h0']
  · have h0' : m.1 + l.1 ≠ 0 := by omega
    simp only [h0', ↓reduceIte, add_comm l.1 m.1]
    have hne : (m.1 : ℝ) + (l.1 : ℝ) ≠ 0 := by exact_mod_cast h0'
    have hsum : (m.1 : ℝ) / ((m.1 + l.1 : ℕ) : ℝ) - 1 / 2 =
        -(((l.1 : ℝ) / ((m.1 + l.1 : ℕ) : ℝ)) - 1 / 2) := by
      push_cast
      field_simp [hne]
      ring
    rw [hsum]
    ring

/-- Transpose identity $D_2^T = -D_3$. -/
theorem localFluxRight_transpose (k : ℕ) : (localFluxRight k)ᵀ = -localFluxLeft k := by
  ext l m
  simp only [transpose_apply, Matrix.neg_apply, localFluxRight_apply, localFluxLeft_apply,
    add_comm l.1 m.1, pow_succ]
  ring

/-- Transpose identity $D_3^T = -D_2$. -/
theorem localFluxLeft_transpose (k : ℕ) : (localFluxLeft k)ᵀ = -localFluxRight k := by
  rw [← neg_neg (localFluxLeft k), ← localFluxRight_transpose, transpose_neg, transpose_transpose]

/-! ### 2. Global Block-Circulant DG Matrix and Skew-Symmetric Similarity -/

/-- Periodic right-shift permutation matrix $S \in \mathbb{M}_{N,N}(\mathbb{R})$ with
$S_{i,j} = 1$ iff $j = i + 1$ in `Fin N`. -/
def cyclicShiftMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Entry formula for `cyclicShiftMatrix`. -/
@[simp]
lemma cyclicShiftMatrix_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    cyclicShiftMatrix N i j = if j = i + 1 then 1 else 0 := by
  rfl

/-- Transpose entry formula for `cyclicShiftMatrix`. -/
lemma cyclicShiftMatrix_transpose_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    (cyclicShiftMatrix N)ᵀ i j = if j = i - 1 then 1 else 0 := by
  simp only [transpose_apply, cyclicShiftMatrix_apply]
  have hiff : i = j + 1 ↔ j = i - 1 := by
    constructor <;> intro h <;> subst h <;> simp
  simp [hiff]

/-- Action of `cyclicShiftMatrix` on a vector shifts indices by $+1$ modulo $N$. -/
@[simp]
lemma cyclicShiftMatrix_mulVec (N : ℕ) [NeZero N] (v : Fin N → ℝ) (i : Fin N) :
    (cyclicShiftMatrix N *ᵥ v) i = v (i + 1) := by
  simp [mulVec, dotProduct, cyclicShiftMatrix_apply]

/-- Action of `(cyclicShiftMatrix N)ᵀ` on a vector shifts indices by $-1$ modulo $N$. -/
@[simp]
lemma cyclicShiftMatrix_transpose_mulVec (N : ℕ) [NeZero N] (v : Fin N → ℝ) (i : Fin N) :
    ((cyclicShiftMatrix N)ᵀ *ᵥ v) i = v (i - 1) := by
  simp only [mulVec, dotProduct, cyclicShiftMatrix_transpose_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Orthogonality of `cyclicShiftMatrix`: $S^T S = I$. -/
lemma cyclicShiftMatrix_transpose_mul (N : ℕ) [NeZero N] :
    (cyclicShiftMatrix N)ᵀ * cyclicShiftMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [cyclicShiftMatrix_transpose_apply, cyclicShiftMatrix_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j ≠ i := Ne.symm hij
    simp [hij, hne]

/-- Orthogonality of `cyclicShiftMatrix`: $S S^T = I$. -/
lemma cyclicShiftMatrix_mul_transpose (N : ℕ) [NeZero N] :
    cyclicShiftMatrix N * (cyclicShiftMatrix N)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [cyclicShiftMatrix_transpose_apply, cyclicShiftMatrix_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j ≠ i := Ne.symm hij
    simp [hij, hne]

/-- Global block-diagonal DG mass matrix $\mathcal{M} = I_N \otimes M$. -/
def globalMassMatrix (k N : ℕ) :
    Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ localMassMatrix k

/-- Definitional unfolding of `globalMassMatrix`. -/
lemma globalMassMatrix_def (k N : ℕ) :
    globalMassMatrix k N = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ localMassMatrix k := by
  rfl

/-- Global block-circulant flux-stiffness matrix
$\mathcal{D} = I_N \otimes D_1 + S \otimes D_2 + S^T \otimes D_3$. -/
def globalFluxMatrix (k N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ localStiffFlux1 k +
    cyclicShiftMatrix N ⊗ₖ localFluxRight k +
    (cyclicShiftMatrix N)ᵀ ⊗ₖ localFluxLeft k

/-- Definitional unfolding of `globalFluxMatrix`. -/
lemma globalFluxMatrix_def (k N : ℕ) [NeZero N] :
    globalFluxMatrix k N =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ localStiffFlux1 k +
        cyclicShiftMatrix N ⊗ₖ localFluxRight k +
        (cyclicShiftMatrix N)ᵀ ⊗ₖ localFluxLeft k := by
  rfl

/-- Mesh-independent unit-scale DG matrix $A_1 = \mathcal{M}^{-1} \mathcal{D}$. -/
def dgMatrixUnit (k N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ :=
  (globalMassMatrix k N)⁻¹ * globalFluxMatrix k N

/-- Definitional unfolding of `dgMatrixUnit`. -/
lemma dgMatrixUnit_def (k N : ℕ) [NeZero N] :
    dgMatrixUnit k N = (globalMassMatrix k N)⁻¹ * globalFluxMatrix k N := by
  rfl

/-- The 1D periodic central-flux DG matrix $A = \Delta x^{-1} A_1 = (\Delta x \mathcal{M})^{-1}
\mathcal{D}$. -/
def dgMatrix (k N : ℕ) [NeZero N] (dx : ℝ) :
    Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ :=
  dx⁻¹ • dgMatrixUnit k N

/-- Definitional unfolding of `dgMatrix`. -/
lemma dgMatrix_def (k N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix k N dx = dx⁻¹ • dgMatrixUnit k N := by
  rfl

/-- The global mass matrix $\mathcal{M} = I_N \otimes M$ is symmetric positive definite. -/
theorem posDef_globalMassMatrix (k N : ℕ) : (globalMassMatrix k N).PosDef :=
  Matrix.PosDef.one.kronecker (posDef_localMassMatrix k)

/-- Symmetry of the global mass matrix $\mathcal{M}^T = \mathcal{M}$. -/
theorem globalMassMatrix_isSymm (k N : ℕ) : (globalMassMatrix k N).IsSymm :=
  isHermitian_iff_isSymm.mp (posDef_globalMassMatrix k N).isHermitian

/-- Invertibility of the global mass matrix $\mathcal{M}$. -/
theorem isUnit_globalMassMatrix (k N : ℕ) : IsUnit (globalMassMatrix k N) :=
  (posDef_globalMassMatrix k N).isUnit

/-- Explicit Kronecker-product inverse of the global mass matrix:
$\mathcal{M}^{-1} = I_N \otimes M^{-1}$. -/
theorem globalMassMatrix_inv (k N : ℕ) :
    (globalMassMatrix k N)⁻¹ = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (localMassMatrix k)⁻¹ := by
  have hdet : IsUnit (localMassMatrix k).det :=
    (Matrix.isUnit_iff_isUnit_det (localMassMatrix k)).mp (isUnit_localMassMatrix k)
  have hmul : globalMassMatrix k N *
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ (localMassMatrix k)⁻¹) = 1 := by
    rw [globalMassMatrix_def, ← Matrix.mul_kronecker_mul, one_mul,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_kronecker_one]
  exact Matrix.inv_eq_right_inv hmul

/-- Skew-symmetry of the global flux-stiffness matrix $\mathcal{D}^T = -\mathcal{D}$ for every
degree $k \ge 0$ and every $N \ge 1$. -/
theorem globalFluxMatrix_transpose (k N : ℕ) [NeZero N] :
    (globalFluxMatrix k N)ᵀ = -globalFluxMatrix k N := by
  rw [globalFluxMatrix_def]
  simp only [transpose_add, ← Matrix.kroneckerMap_transpose, transpose_one, transpose_transpose,
    localStiffFlux1_transpose, localFluxRight_transpose, localFluxLeft_transpose,
    kronecker_neg_right]
  abel

/-- Block-circulant representation of $A$:
$A = \Delta x^{-1}(I_N \otimes C_1 + S \otimes C_2 + S^T \otimes C_3)$ where $C_j = M^{-1} D_j$. -/
theorem dgMatrix_eq_blockCirculant (k N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix k N dx =
      dx⁻¹ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ ((localMassMatrix k)⁻¹ * localStiffFlux1 k) +
        cyclicShiftMatrix N ⊗ₖ ((localMassMatrix k)⁻¹ * localFluxRight k) +
        (cyclicShiftMatrix N)ᵀ ⊗ₖ ((localMassMatrix k)⁻¹ * localFluxLeft k)) := by
  rw [dgMatrix_def, dgMatrixUnit_def, globalMassMatrix_inv, globalFluxMatrix_def]
  simp only [mul_add, ← Matrix.mul_kronecker_mul, one_mul]

/-- Fundamental identity $\mathcal{M} A = \Delta x^{-1} \mathcal{D}$. -/
theorem globalMassMatrix_mul_dgMatrix (k N : ℕ) [NeZero N] (dx : ℝ) :
    globalMassMatrix k N * dgMatrix k N dx = dx⁻¹ • globalFluxMatrix k N := by
  have hdet : IsUnit (globalMassMatrix k N).det :=
    (Matrix.isUnit_iff_isUnit_det (globalMassMatrix k N)).mp (isUnit_globalMassMatrix k N)
  rw [dgMatrix_def, dgMatrixUnit_def, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, one_mul]

/-- $\mathcal{M}$-skew-adjointness of $A$: $\mathcal{M} A + A^T \mathcal{M} = 0$. -/
theorem globalMassMatrix_mul_dgMatrix_add_transpose (k N : ℕ) [NeZero N] (dx : ℝ) :
    globalMassMatrix k N * dgMatrix k N dx + (dgMatrix k N dx)ᵀ * globalMassMatrix k N = 0 := by
  have h1 := globalMassMatrix_mul_dgMatrix k N dx
  have h2 : (dgMatrix k N dx)ᵀ * globalMassMatrix k N = -(dx⁻¹ • globalFluxMatrix k N) := by
    calc (dgMatrix k N dx)ᵀ * globalMassMatrix k N
        = (dgMatrix k N dx)ᵀ * (globalMassMatrix k N)ᵀ := by rw [globalMassMatrix_isSymm k N]
      _ = (globalMassMatrix k N * dgMatrix k N dx)ᵀ := by rw [transpose_mul]
      _ = (dx⁻¹ • globalFluxMatrix k N)ᵀ := by rw [h1]
      _ = dx⁻¹ • (globalFluxMatrix k N)ᵀ := by rw [transpose_smul]
      _ = -(dx⁻¹ • globalFluxMatrix k N) := by rw [globalFluxMatrix_transpose, smul_neg]
  rw [h1, h2, add_neg_cancel]

/-- The skew-symmetric conjugate $S_A = \mathcal{M}^{1/2} A \mathcal{M}^{-1/2}$ of the DG matrix
$A$. -/
def skewSymmForm (k N : ℕ) [NeZero N] (dx : ℝ) :
    Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ :=
  CFC.sqrt (globalMassMatrix k N) * dgMatrix k N dx * (posDef_globalMassMatrix k N).invSqrt

/-- Definitional unfolding of `skewSymmForm`. -/
lemma skewSymmForm_def (k N : ℕ) [NeZero N] (dx : ℝ) :
    skewSymmForm k N dx =
      CFC.sqrt (globalMassMatrix k N) * dgMatrix k N dx *
        (posDef_globalMassMatrix k N).invSqrt := by
  rfl

/-- Scaling of `skewSymmForm` in $\Delta x$: $S_A(\Delta x) = \Delta x^{-1} S_A(1)$. -/
lemma skewSymmForm_eq_smul (k N : ℕ) [NeZero N] (dx : ℝ) :
    skewSymmForm k N dx = dx⁻¹ • skewSymmForm k N 1 := by
  simp only [skewSymmForm_def, dgMatrix_def, inv_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Explicit expression $S_A = \Delta x^{-1} \mathcal{M}^{-1/2} \mathcal{D} \mathcal{M}^{-1/2}$. -/
theorem skewSymmForm_eq_invSqrt_mul_flux_mul_invSqrt (k N : ℕ) [NeZero N] (dx : ℝ) :
    skewSymmForm k N dx =
      dx⁻¹ • ((posDef_globalMassMatrix k N).invSqrt * globalFluxMatrix k N *
        (posDef_globalMassMatrix k N).invSqrt) := by
  have hM := posDef_globalMassMatrix k N
  have hsq : CFC.sqrt (globalMassMatrix k N) = hM.invSqrt * globalMassMatrix k N := by
    calc CFC.sqrt (globalMassMatrix k N)
        = hM.invSqrt * CFC.sqrt (globalMassMatrix k N) * CFC.sqrt (globalMassMatrix k N) := by
          rw [hM.invSqrt_mul_sqrt, one_mul]
      _ = hM.invSqrt * (CFC.sqrt (globalMassMatrix k N) * CFC.sqrt (globalMassMatrix k N)) := by
          rw [Matrix.mul_assoc]
      _ = hM.invSqrt * globalMassMatrix k N := by
          rw [CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg]
  rw [skewSymmForm_def, hsq, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (globalMassMatrix k N), globalMassMatrix_mul_dgMatrix,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- `skewSymmForm` is a real skew-symmetric matrix: $S_A^T = -S_A$. -/
theorem skewSymmForm_transpose (k N : ℕ) [NeZero N] (dx : ℝ) :
    (skewSymmForm k N dx)ᵀ = -skewSymmForm k N dx := by
  have hM := posDef_globalMassMatrix k N
  rw [skewSymmForm_eq_invSqrt_mul_flux_mul_invSqrt]
  simp only [transpose_smul, transpose_mul, hM.isSymm_invSqrt.eq, globalFluxMatrix_transpose,
    Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]

/-- Similarity relation $A = \mathcal{M}^{-1/2} S_A \mathcal{M}^{1/2}$. -/
theorem dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt (k N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix k N dx =
      (posDef_globalMassMatrix k N).invSqrt * skewSymmForm k N dx *
        CFC.sqrt (globalMassMatrix k N) := by
  have hM := posDef_globalMassMatrix k N
  rw [skewSymmForm_def]
  calc dgMatrix k N dx
      = (hM.invSqrt * CFC.sqrt (globalMassMatrix k N)) * dgMatrix k N dx *
          (hM.invSqrt * CFC.sqrt (globalMassMatrix k N)) := by
        rw [hM.invSqrt_mul_sqrt, one_mul, mul_one]
    _ = hM.invSqrt * (CFC.sqrt (globalMassMatrix k N) * dgMatrix k N dx * hM.invSqrt) *
          CFC.sqrt (globalMassMatrix k N) := by
        simp only [Matrix.mul_assoc]

/-- Constant piecewise polynomials belong to $\ker(A)$: the constant vector
$u_1 = (1, 0, \dots, 0; \dots; 1, 0, \dots, 0)^T$ satisfies $A u_1 = 0$. -/
theorem dgMatrix_mulVec_const (k N : ℕ) [NeZero N] (dx c : ℝ) :
    dgMatrix k N dx *ᵥ (fun jm : Fin N × Fin (k + 1) ↦ if jm.2.1 = 0 then c else 0) = 0 := by
  set u : Fin N × Fin (k + 1) → ℝ := fun jm ↦ if jm.2.1 = 0 then c else 0
  suffices hD : globalFluxMatrix k N *ᵥ u = 0 by
    rw [dgMatrix_def, dgMatrixUnit_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hD,
      Matrix.mulVec_zero, smul_zero]
  ext ⟨j, l⟩
  simp only [globalFluxMatrix_def, Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply]
  have hkron : ∀ (S : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
      ((S ⊗ₖ B) *ᵥ u) (j, l) = (∑ i : Fin N, S j i) * B l 0 * c := by
    intro S B
    simp only [mulVec, dotProduct, kroneckerMap_apply, u, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin N,
        ∑ m : Fin (k + 1), S j i * B l m * (if m.1 = 0 then c else 0) =
          S j i * B l 0 * c := by
      intro i
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro m _ hm
        have hne : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
        simp [hne]
      · simp
    simp_rw [hinner, ← Finset.sum_mul]
  rw [hkron, hkron, hkron]
  have h1 : ∑ i : Fin N, (1 : Matrix (Fin N) (Fin N) ℝ) j i = 1 := by
    simp [Matrix.one_apply]
  have h2 : ∑ i : Fin N, cyclicShiftMatrix N j i = 1 := by
    simp [cyclicShiftMatrix_apply]
  have h3 : ∑ i : Fin N, (cyclicShiftMatrix N)ᵀ j i = 1 := by
    rw [Finset.sum_eq_single (j - 1)]
    · rw [cyclicShiftMatrix_transpose_apply]; simp
    · intro i _ hi
      rw [cyclicShiftMatrix_transpose_apply]; simp [hi]
    · simp
  rw [h1, h2, h3, one_mul, one_mul, one_mul]
  have hsum : localStiffFlux1 k l 0 + localFluxRight k l 0 + localFluxLeft k l 0 = 0 := by
    by_cases hl : l.1 = 0
    · have hl0 : l = 0 := Fin.ext hl
      subst hl0
      simp [localStiffFlux1_apply, localFluxRight_apply, localFluxLeft_apply]
    · simp only [localStiffFlux1_apply, localFluxRight_apply, localFluxLeft_apply,
        Fin.val_zero, add_zero, zero_add, hl, ↓reduceIte]
      have hne : (l.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
      have hdiv : (l.1 : ℝ) / (l.1 : ℝ) = 1 := div_self hne
      rw [hdiv]
      ring
  calc localStiffFlux1 k l 0 * c + localFluxRight k l 0 * c + localFluxLeft k l 0 * c
      = (localStiffFlux1 k l 0 + localFluxRight k l 0 + localFluxLeft k l 0) * c := by ring
    _ = 0 := by rw [hsum, zero_mul]

/-! ### 3. Equivalence of Semi-Discrete Central-Flux DG Scheme and Coefficient ODE (Appendix A) -/

/-- Cell center $x_j = x_a + (j + 1/2)\Delta x$ of the $j$-th cell of a uniform periodic mesh
on $[x_a, x_a + N \Delta x]$. -/
def uniformCellCenter {N : ℕ} (xa dx : ℝ) (j : Fin N) : ℝ :=
  xa + ((j.1 : ℝ) + 1 / 2) * dx

/-- Left endpoint $x_{j-1/2} = x_a + j\Delta x$ of cell $j$ in a uniform mesh. -/
def uniformCellLeft {N : ℕ} (xa dx : ℝ) (j : Fin N) : ℝ := xa + (j.1 : ℝ) * dx

/-- Right endpoint $x_{j+1/2} = x_a + (j+1)\Delta x$ of cell $j$ in a uniform mesh. -/
def uniformCellRight {N : ℕ} (xa dx : ℝ) (j : Fin N) : ℝ := xa + ((j.1 : ℝ) + 1) * dx

/-- Modal basis function $\xi_j^m(x) = ((x - x_j)/\Delta x)^m$ on cell $I_j$. -/
def dgModalBasis {N k : ℕ} (xa dx : ℝ) (j : Fin N) (m : Fin (k + 1)) (x : ℝ) : ℝ :=
  ((x - uniformCellCenter xa dx j) / dx) ^ m.1

/-- Piecewise-polynomial reconstruction on cell $I_j$ from modal coefficients
`u : Fin N × Fin (k+1) → ℝ`. -/
def dgModalReconstruct {N k : ℕ} (xa dx : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (x : ℝ) : ℝ :=
  ∑ m : Fin (k + 1), u (j, m) * dgModalBasis xa dx j m x

/-- Evaluation of the modal basis at the right endpoint $x_{j+1/2}$ equals $(1/2)^m$. -/
lemma dgModalBasis_right {N k : ℕ} {xa dx : ℝ} (hdx : dx ≠ 0) (j : Fin N) (m : Fin (k + 1)) :
    dgModalBasis xa dx j m (uniformCellRight xa dx j) = (1 / 2 : ℝ) ^ m.1 := by
  unfold dgModalBasis uniformCellRight uniformCellCenter
  congr 1
  field_simp [hdx]
  ring

/-- Evaluation of the modal basis at the left endpoint $x_{j-1/2}$ equals $(-1/2)^m$. -/
lemma dgModalBasis_left {N k : ℕ} {xa dx : ℝ} (hdx : dx ≠ 0) (j : Fin N) (m : Fin (k + 1)) :
    dgModalBasis xa dx j m (uniformCellLeft xa dx j) = (-1 / 2 : ℝ) ^ m.1 := by
  unfold dgModalBasis uniformCellLeft uniformCellCenter
  congr 1
  field_simp [hdx]
  ring

private lemma intervalIntegral_comp_affine_cell {N : ℕ} {xa dx : ℝ} (hdx : dx ≠ 0) (j : Fin N)
    (f : ℝ → ℝ) :
    ∫ x in uniformCellLeft xa dx j..uniformCellRight xa dx j,
      f ((x - uniformCellCenter xa dx j) / dx) =
      dx * ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f s := by
  have h1 := intervalIntegral.integral_comp_sub_right
    (f := fun y : ℝ ↦ f (y / dx)) (a := uniformCellLeft xa dx j)
    (b := uniformCellRight xa dx j) (uniformCellCenter xa dx j)
  have h2 := intervalIntegral.integral_comp_div
    (f := f) (a := uniformCellLeft xa dx j - uniformCellCenter xa dx j)
    (b := uniformCellRight xa dx j - uniformCellCenter xa dx j) hdx
  have hL : (uniformCellLeft xa dx j - uniformCellCenter xa dx j) / dx = -1 / 2 := by
    unfold uniformCellLeft uniformCellCenter; field_simp [hdx]; ring
  have hR : (uniformCellRight xa dx j - uniformCellCenter xa dx j) / dx = 1 / 2 := by
    unfold uniformCellRight uniformCellCenter; field_simp [hdx]; ring
  rw [h1, h2, hL, hR, smul_eq_mul]

/-- The local modal mass integral on cell $I_j$ equals $\Delta x M_{l,m}$. -/
lemma integral_dgModalBasis_mul {N k : ℕ} {xa dx : ℝ} (hdx : 0 < dx) (j : Fin N)
    (l m : Fin (k + 1)) :
    ∫ x in uniformCellLeft xa dx j..uniformCellRight xa dx j,
      dgModalBasis xa dx j m x * dgModalBasis xa dx j l x =
      dx * localMassMatrix k l m := by
  rw [localMassMatrix_eq_integral]
  have hsub : ∀ x : ℝ,
      dgModalBasis xa dx j m x * dgModalBasis xa dx j l x =
        ((x - uniformCellCenter xa dx j) / dx) ^ (l.1 + m.1) := by
    intro x
    unfold dgModalBasis
    rw [← pow_add, add_comm]
  simp_rw [hsub]
  exact intervalIntegral_comp_affine_cell hdx.ne' j (fun s : ℝ ↦ s ^ (l.1 + m.1))

/-- Semi-discrete central-flux DG weak formulation (eq. 208 / Appendix A) expressed on cell $j$
and test mode $l$, for coefficient curve `u` and its time derivative `u'`. -/
def IsSemiDiscreteDGModalWeakSol (k N : ℕ) [NeZero N] (xa dx : ℝ)
    (u u' : Fin N × Fin (k + 1) → ℝ) : Prop :=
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
            (((l.1 : ℝ) / dx) * ((x - uniformCellCenter xa dx j) / dx) ^ (l.1 - 1))

private lemma kronecker_mulVec_apply_single {N k : ℕ}
    (S : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (u : Fin N × Fin (k + 1) → ℝ) (j i₀ : Fin N)
    (hS : ∀ i : Fin N, S j i = if i = i₀ then 1 else 0) (l : Fin (k + 1)) :
    ((S ⊗ₖ B) *ᵥ u) (j, l) = ∑ m : Fin (k + 1), B l m * u (i₀, m) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₀]
  · refine Finset.sum_congr rfl fun m _ ↦ by simp [hS i₀]
  · intro i _ hi
    refine Finset.sum_eq_zero fun m _ ↦ by simp [hS i, hi]
  · simp

private lemma flux_row_eq_dg_rhs {k N : ℕ} [NeZero N] (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) (l : Fin (k + 1)) :
    -((1 / 2 : ℝ) *
        ((∑ m : Fin (k + 1), u (j, m) * (1 / 2 : ℝ) ^ m.1) +
          (∑ m : Fin (k + 1), u (j + 1, m) * (-1 / 2 : ℝ) ^ m.1)) *
        (1 / 2 : ℝ) ^ l.1) +
    (1 / 2 : ℝ) *
        ((∑ m : Fin (k + 1), u (j - 1, m) * (1 / 2 : ℝ) ^ m.1) +
          (∑ m : Fin (k + 1), u (j, m) * (-1 / 2 : ℝ) ^ m.1)) *
        (-1 / 2 : ℝ) ^ l.1 +
    (∑ m : Fin (k + 1), u (j, m) *
        ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), s ^ m.1 * ((l.1 : ℝ) * s ^ (l.1 - 1))) =
      (globalFluxMatrix k N *ᵥ u) (j, l) := by
  have hrhs : (globalFluxMatrix k N *ᵥ u) (j, l) =
      ∑ m : Fin (k + 1), localStiffFlux1 k l m * u (j, m) +
      ∑ m : Fin (k + 1), localFluxRight k l m * u (j + 1, m) +
      ∑ m : Fin (k + 1), localFluxLeft k l m * u (j - 1, m) := by
    rw [globalFluxMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec]
    simp only [Pi.add_apply]
    rw [kronecker_mulVec_apply_single _ _ _ j j (fun i ↦ by simp [Matrix.one_apply, eq_comm]),
      kronecker_mulVec_apply_single _ _ _ j (j + 1) (fun i ↦ by simp [cyclicShiftMatrix_apply]),
      kronecker_mulVec_apply_single _ _ _ j (j - 1)
        (fun i ↦ cyclicShiftMatrix_transpose_apply N j i)]
  rw [hrhs]
  simp_rw [localStiffFlux1_eq_integral_sub_flux, localFluxRight_apply, localFluxLeft_apply]
  have hR : ∀ m : Fin (k + 1), (-1 / 2 : ℝ) ^ m.1 = (-1 : ℝ) ^ m.1 * (1 / 2 : ℝ) ^ m.1 := by
    intro m; rw [← mul_pow]; norm_num
  have hL : (-1 / 2 : ℝ) ^ l.1 = (-1 : ℝ) ^ l.1 * (1 / 2 : ℝ) ^ l.1 := by
    rw [← mul_pow]; norm_num
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, neg_add,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hR m, hL, pow_succ (-1 : ℝ) m.1, pow_succ (1 / 2 : ℝ), pow_add (1 / 2 : ℝ) m.1 l.1]
  ring

/-- Appendix A equivalence: the semi-discrete central-flux DG weak formulation on a uniform
periodic mesh of spacing $\Delta x > 0$ holds if and only if $u' = A u$ where
$A = \mathrm{dgMatrix}$. -/
theorem dgWeakForm_iff_ode {k N : ℕ} [NeZero N] {xa dx : ℝ} (hdx : 0 < dx)
    (u u' : Fin N × Fin (k + 1) → ℝ) :
    IsSemiDiscreteDGModalWeakSol k N xa dx u u' ↔ u' = dgMatrix k N dx *ᵥ u := by
  have hstiff : ∀ (j : Fin N) (l m : Fin (k + 1)),
      ∫ x in uniformCellLeft xa dx j..uniformCellRight xa dx j,
        dgModalBasis xa dx j m x *
          (((l.1 : ℝ) / dx) * ((x - uniformCellCenter xa dx j) / dx) ^ (l.1 - 1)) =
      ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), s ^ m.1 * ((l.1 : ℝ) * s ^ (l.1 - 1)) := by
    intro j l m
    have hf : ∀ x : ℝ,
        dgModalBasis xa dx j m x *
          (((l.1 : ℝ) / dx) * ((x - uniformCellCenter xa dx j) / dx) ^ (l.1 - 1)) =
        dx⁻¹ * (((x - uniformCellCenter xa dx j) / dx) ^ m.1 *
          ((l.1 : ℝ) * ((x - uniformCellCenter xa dx j) / dx) ^ (l.1 - 1))) := by
      intro x; unfold dgModalBasis; ring
    simp_rw [hf]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_comp_affine_cell hdx.ne' j
        (fun s : ℝ ↦ s ^ m.1 * ((l.1 : ℝ) * s ^ (l.1 - 1))),
      ← mul_assoc, inv_mul_cancel₀ hdx.ne', one_mul]
  have hlhs_eq : ∀ (j : Fin N) (l : Fin (k + 1)),
      (∑ m : Fin (k + 1), u' (j, m) * (dx * localMassMatrix k l m)) =
        (dx • (globalMassMatrix k N *ᵥ u')) (j, l) := by
    intro j l
    rw [Pi.smul_apply, smul_eq_mul, globalMassMatrix_def,
      kronecker_mulVec_apply_single _ _ _ j j (fun i ↦ by simp [Matrix.one_apply, eq_comm]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hmat : IsSemiDiscreteDGModalWeakSol k N xa dx u u' ↔
      dx • (globalMassMatrix k N *ᵥ u') = globalFluxMatrix k N *ᵥ u := by
    unfold IsSemiDiscreteDGModalWeakSol
    simp_rw [integral_dgModalBasis_mul hdx, hstiff, dgModalReconstruct,
      dgModalBasis_right hdx.ne', dgModalBasis_left hdx.ne', hlhs_eq, flux_row_eq_dg_rhs]
    exact ⟨fun h ↦ funext fun ⟨j, l⟩ ↦ h j l, fun h j l ↦ congr_fun h (j, l)⟩
  rw [hmat]
  have hdet : IsUnit (globalMassMatrix k N).det :=
    (Matrix.isUnit_iff_isUnit_det (globalMassMatrix k N)).mp (isUnit_globalMassMatrix k N)
  constructor
  · intro h
    have h1 : globalMassMatrix k N *ᵥ u' = dx⁻¹ • (globalFluxMatrix k N *ᵥ u) := by
      rw [← h, inv_smul_smul₀ hdx.ne']
    calc u' = ((globalMassMatrix k N)⁻¹ * globalMassMatrix k N) *ᵥ u' := by
          rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
      _ = (globalMassMatrix k N)⁻¹ *ᵥ (globalMassMatrix k N *ᵥ u') := by rw [mulVec_mulVec]
      _ = (globalMassMatrix k N)⁻¹ *ᵥ (dx⁻¹ • (globalFluxMatrix k N *ᵥ u)) := by rw [h1]
      _ = dgMatrix k N dx *ᵥ u := by
          rw [dgMatrix_def, dgMatrixUnit_def, Matrix.mulVec_smul, Matrix.smul_mulVec, mulVec_mulVec]
  · intro h
    rw [h, mulVec_mulVec, globalMassMatrix_mul_dgMatrix, Matrix.smul_mulVec,
      smul_inv_smul₀ hdx.ne']

/-! ### 4. `L²`-Orthogonal (`ℳ`-Orthogonal) Projection `Π` onto `ker(A)` -/

/-- Orthogonal projection matrix $P_S$ onto $\ker(S_A)$ in the Euclidean inner product, where
$S_A = \mathcal{M}^{1/2} A_1 \mathcal{M}^{-1/2}$ is skew-symmetric. -/
def skewKernelProj (k N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
    (LinearMap.ker (skewSymmForm k N 1).toEuclideanLin).starProjection

/-- The $L^2$-orthogonal ($\mathcal{M}$-orthogonal / spectral) projection $\Pi$ onto $\ker(A)$
along $\mathrm{Range}(A)$, conjugating `skewKernelProj` via $\mathcal{M}^{-1/2}$. -/
def dgProjection (k N : ℕ) [NeZero N] :
    Matrix (Fin N × Fin (k + 1)) (Fin N × Fin (k + 1)) ℝ :=
  (posDef_globalMassMatrix k N).invSqrt * skewKernelProj k N * CFC.sqrt (globalMassMatrix k N)

/-- Definitional unfolding of `dgProjection`. -/
lemma dgProjection_def (k N : ℕ) [NeZero N] :
    dgProjection k N =
      (posDef_globalMassMatrix k N).invSqrt * skewKernelProj k N *
        CFC.sqrt (globalMassMatrix k N) := by
  rfl

private lemma toEuclideanCLM_skewKernelProj (k N : ℕ) [NeZero N] :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N) =
      (LinearMap.ker (skewSymmForm k N 1).toEuclideanLin).starProjection :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _

private lemma skewKernelProj_isSymm (k N : ℕ) [NeZero N] : (skewKernelProj k N).IsSymm := by
  have hself : IsSelfAdjoint (skewKernelProj k N) := by
    unfold skewKernelProj
    exact (isSelfAdjoint_starProjection _).map (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
  exact isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr hself)

private lemma skewKernelProj_mul_self (k N : ℕ) [NeZero N] :
    skewKernelProj k N * skewKernelProj k N = skewKernelProj k N := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N * skewKernelProj k N) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N)
  have hmap : Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N * skewKernelProj k N) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N) *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N) :=
    map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) _ _
  rw [hmap, toEuclideanCLM_skewKernelProj]
  ext x i
  have h := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (LinearMap.ker (skewSymmForm k N 1).toEuclideanLin) x)
  exact congr_arg (fun y : EuclideanSpace ℝ (Fin N × Fin (k + 1)) ↦ y.ofLp i) h

private lemma skewSymmForm_mul_skewKernelProj (k N : ℕ) [NeZero N] :
    skewSymmForm k N 1 * skewKernelProj k N = 0 := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (skewSymmForm k N 1 * skewKernelProj k N) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) 0
  have hmap : Matrix.toEuclideanCLM (𝕜 := ℝ) (skewSymmForm k N 1 * skewKernelProj k N) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (skewSymmForm k N 1) *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N) :=
    map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) _ _
  rw [hmap, map_zero, toEuclideanCLM_skewKernelProj]
  ext x i
  have hmem := Submodule.starProjection_apply_mem
    (LinearMap.ker (skewSymmForm k N 1).toEuclideanLin) x
  have hzero : (skewSymmForm k N 1).toEuclideanLin
      ((LinearMap.ker (skewSymmForm k N 1).toEuclideanLin).starProjection x) = 0 := hmem
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (skewSymmForm k N 1)
      ((LinearMap.ker (skewSymmForm k N 1).toEuclideanLin).starProjection x) = 0 := by
    simpa [Matrix.toEuclideanCLM_apply] using hzero
  exact congr_arg (fun y : EuclideanSpace ℝ (Fin N × Fin (k + 1)) ↦ y.ofLp i) hclm

private lemma skewKernelProj_mul_skewSymmForm (k N : ℕ) [NeZero N] :
    skewKernelProj k N * skewSymmForm k N 1 = 0 := by
  have h := congr_arg Matrix.transpose (skewSymmForm_mul_skewKernelProj k N)
  have hsymm : (skewKernelProj k N)ᵀ = skewKernelProj k N := skewKernelProj_isSymm k N
  rw [transpose_mul, transpose_zero, hsymm, skewSymmForm_transpose,
    Matrix.mul_neg, neg_eq_zero] at h
  exact h

private lemma isUnit_skewSymmForm_add_skewKernelProj {k N : ℕ} [NeZero N] {dx : ℝ}
    (hdx : dx ≠ 0) :
    IsUnit (skewSymmForm k N dx + skewKernelProj k N) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hPS : skewKernelProj k N * skewSymmForm k N dx = 0 := by
    rw [skewSymmForm_eq_smul, Matrix.mul_smul, skewKernelProj_mul_skewSymmForm, smul_zero]
  have hPv : skewKernelProj k N *ᵥ v = 0 := by
    have h1 := congr_arg (skewKernelProj k N *ᵥ ·) hv_zero
    rw [Matrix.mulVec_zero, Matrix.add_mulVec, Matrix.mulVec_add, mulVec_mulVec, mulVec_mulVec,
      hPS, skewKernelProj_mul_self, Matrix.zero_mulVec, zero_add] at h1
    exact h1
  have hSv : skewSymmForm k N dx *ᵥ v = 0 := by
    rw [Matrix.add_mulVec, hPv, add_zero] at hv_zero
    exact hv_zero
  have hS1v : skewSymmForm k N 1 *ᵥ v = 0 := by
    rw [skewSymmForm_eq_smul, Matrix.smul_mulVec] at hSv
    exact (smul_eq_zero.mp hSv).resolve_left (inv_ne_zero hdx)
  have hv_mem : WithLp.toLp 2 v ∈ LinearMap.ker (skewSymmForm k N 1).toEuclideanLin := by
    rw [LinearMap.mem_ker, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_toLp, hS1v]
    rfl
  have hPv_eq : skewKernelProj k N *ᵥ v = v := by
    have hclm := Submodule.starProjection_eq_self_iff.mpr hv_mem
    have hback : (Matrix.toEuclideanCLM (𝕜 := ℝ) (skewKernelProj k N)) (WithLp.toLp 2 v) =
        WithLp.toLp 2 v := by
      rw [toEuclideanCLM_skewKernelProj]; exact hclm
    rw [Matrix.toEuclideanCLM_toLp] at hback
    exact (WithLp.toLp_injective 2) hback
  exact hv_ne (hPv_eq.symm.trans hPv)

/-- Idempotence of the $L^2$-orthogonal kernel projection: $\Pi^2 = \Pi$. -/
theorem dgProjection_mul_self (k N : ℕ) [NeZero N] :
    dgProjection k N * dgProjection k N = dgProjection k N := by
  have hM := posDef_globalMassMatrix k N
  rw [dgProjection_def]
  calc (hM.invSqrt * skewKernelProj k N * CFC.sqrt (globalMassMatrix k N)) *
        (hM.invSqrt * skewKernelProj k N * CFC.sqrt (globalMassMatrix k N))
      = hM.invSqrt * skewKernelProj k N *
          (CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) *
          skewKernelProj k N * CFC.sqrt (globalMassMatrix k N) := by
        simp only [Matrix.mul_assoc]
    _ = hM.invSqrt * (skewKernelProj k N * skewKernelProj k N) *
          CFC.sqrt (globalMassMatrix k N) := by
        rw [hM.sqrt_mul_invSqrt, mul_one]; simp only [Matrix.mul_assoc]
    _ = hM.invSqrt * skewKernelProj k N * CFC.sqrt (globalMassMatrix k N) := by
        rw [skewKernelProj_mul_self]

/-- $A \Pi = 0$ (range of $\Pi$ is contained in $\ker(A)$). -/
theorem dgMatrix_mul_dgProjection (k N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix k N dx * dgProjection k N = 0 := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt, dgProjection_def]
  calc (hM.invSqrt * skewSymmForm k N dx * CFC.sqrt (globalMassMatrix k N)) *
        (hM.invSqrt * skewKernelProj k N * CFC.sqrt (globalMassMatrix k N))
      = hM.invSqrt * (skewSymmForm k N dx * (CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) *
          skewKernelProj k N) * CFC.sqrt (globalMassMatrix k N) := by
        simp only [Matrix.mul_assoc]
    _ = hM.invSqrt * (dx⁻¹ • (skewSymmForm k N 1 * skewKernelProj k N)) *
          CFC.sqrt (globalMassMatrix k N) := by
        rw [hM.sqrt_mul_invSqrt, mul_one, skewSymmForm_eq_smul, Matrix.smul_mul]
    _ = 0 := by rw [skewSymmForm_mul_skewKernelProj, smul_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- $\Pi A = 0$ ($\mathrm{Range}(A) \subseteq \ker(\Pi)$). -/
theorem dgProjection_mul_dgMatrix (k N : ℕ) [NeZero N] (dx : ℝ) :
    dgProjection k N * dgMatrix k N dx = 0 := by
  have hM := posDef_globalMassMatrix k N
  rw [dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt, dgProjection_def]
  calc (hM.invSqrt * skewKernelProj k N * CFC.sqrt (globalMassMatrix k N)) *
        (hM.invSqrt * skewSymmForm k N dx * CFC.sqrt (globalMassMatrix k N))
      = hM.invSqrt * (skewKernelProj k N * (CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) *
          skewSymmForm k N dx) * CFC.sqrt (globalMassMatrix k N) := by
        simp only [Matrix.mul_assoc]
    _ = hM.invSqrt * (dx⁻¹ • (skewKernelProj k N * skewSymmForm k N 1)) *
          CFC.sqrt (globalMassMatrix k N) := by
        rw [hM.sqrt_mul_invSqrt, mul_one, skewSymmForm_eq_smul, Matrix.mul_smul]
    _ = 0 := by rw [skewKernelProj_mul_skewSymmForm, smul_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- $\mathcal{M}$-self-adjointness of $\Pi$: $\mathcal{M} \Pi$ is symmetric ($\mathcal{M} \Pi =
\Pi^T \mathcal{M}$). -/
theorem globalMassMatrix_mul_dgProjection_isSymm (k N : ℕ) [NeZero N] :
    (globalMassMatrix k N * dgProjection k N).IsSymm := by
  have hM := posDef_globalMassMatrix k N
  have hsq : globalMassMatrix k N * hM.invSqrt = CFC.sqrt (globalMassMatrix k N) := by
    calc globalMassMatrix k N * hM.invSqrt
        = (CFC.sqrt (globalMassMatrix k N) * CFC.sqrt (globalMassMatrix k N)) * hM.invSqrt := by
          rw [CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg]
      _ = CFC.sqrt (globalMassMatrix k N) * (CFC.sqrt (globalMassMatrix k N) * hM.invSqrt) := by
          rw [Matrix.mul_assoc]
      _ = CFC.sqrt (globalMassMatrix k N) := by rw [hM.sqrt_mul_invSqrt, mul_one]
  have hprod : globalMassMatrix k N * dgProjection k N =
      CFC.sqrt (globalMassMatrix k N) * skewKernelProj k N * CFC.sqrt (globalMassMatrix k N) := by
    rw [dgProjection_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq]
  rw [hprod]
  have hsqrtSymm : (CFC.sqrt (globalMassMatrix k N))ᵀ = CFC.sqrt (globalMassMatrix k N) :=
    isHermitian_iff_isSymm.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (globalMassMatrix k N))).isHermitian
  have hprojSymm : (skewKernelProj k N)ᵀ = skewKernelProj k N := skewKernelProj_isSymm k N
  change (CFC.sqrt (globalMassMatrix k N) * skewKernelProj k N *
    CFC.sqrt (globalMassMatrix k N))ᵀ = _
  rw [transpose_mul, transpose_mul, hsqrtSymm, hprojSymm, Matrix.mul_assoc]

/-- Invertibility of $A + \Pi$ whenever $\Delta x \neq 0$. -/
theorem isUnit_dgMatrix_add_dgProjection {k N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    IsUnit (dgMatrix k N dx + dgProjection k N) := by
  have hM := posDef_globalMassMatrix k N
  have hfact : dgMatrix k N dx + dgProjection k N =
      hM.invSqrt * (skewSymmForm k N dx + skewKernelProj k N) *
        CFC.sqrt (globalMassMatrix k N) := by
    rw [dgMatrix_eq_invSqrt_mul_skewSymmForm_mul_sqrt, dgProjection_def,
      Matrix.mul_add, Matrix.add_mul]
  rw [hfact]
  have hsqrtUnit : IsUnit (CFC.sqrt (globalMassMatrix k N)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h1 := congr_arg Matrix.det hM.sqrt_mul_invSqrt
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  exact (hM.isUnit_invSqrt.mul (isUnit_skewSymmForm_add_skewKernelProj hdx)).mul hsqrtUnit

/-- Exact range characterization of $\Pi$: $\Pi v = v \iff A v = 0$. -/
theorem dgProjection_mulVec_eq_self_iff {k N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (v : Fin N × Fin (k + 1) → ℝ) :
    dgProjection k N *ᵥ v = v ↔ dgMatrix k N dx *ᵥ v = 0 := by
  constructor
  · intro hv
    rw [← hv, mulVec_mulVec, dgMatrix_mul_dgProjection, Matrix.zero_mulVec]
  · intro hv
    have hdet : IsUnit (dgMatrix k N dx + dgProjection k N).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dgMatrix_add_dgProjection (k := k) (N := N) hdx)
    have h1 : (dgMatrix k N dx + dgProjection k N) *ᵥ (dgProjection k N *ᵥ v - v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.add_mulVec, mulVec_mulVec, mulVec_mulVec,
        dgMatrix_mul_dgProjection, dgProjection_mul_self, Matrix.zero_mulVec, zero_add, hv,
        zero_add, sub_self]
    have h2 : dgProjection k N *ᵥ v - v = 0 := by
      calc dgProjection k N *ᵥ v - v
          = ((dgMatrix k N dx + dgProjection k N)⁻¹ * (dgMatrix k N dx + dgProjection k N)) *ᵥ
              (dgProjection k N *ᵥ v - v) := by
            rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
        _ = (dgMatrix k N dx + dgProjection k N)⁻¹ *ᵥ
              ((dgMatrix k N dx + dgProjection k N) *ᵥ (dgProjection k N *ᵥ v - v)) := by
            rw [mulVec_mulVec]
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    exact sub_eq_zero.mp h2

/-- Fundamental identity $(A + \Pi)(I - \Pi) = A$. -/
theorem dgMatrix_add_dgProjection_mul_one_sub (k N : ℕ) [NeZero N] (dx : ℝ) :
    (dgMatrix k N dx + dgProjection k N) * (1 - dgProjection k N) = dgMatrix k N dx := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, mul_one, mul_one,
    dgMatrix_mul_dgProjection, dgProjection_mul_self, sub_zero, sub_self, add_zero]

/-- Fundamental identity $(I - \Pi)(A + \Pi) = A$. -/
theorem one_sub_dgProjection_mul_dgMatrix_add (k N : ℕ) [NeZero N] (dx : ℝ) :
    (1 - dgProjection k N) * (dgMatrix k N dx + dgProjection k N) = dgMatrix k N dx := by
  rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, one_mul, one_mul,
    dgProjection_mul_dgMatrix, dgProjection_mul_self, sub_zero, sub_self, add_zero]

/-- Fundamental inverse identity $(A + \Pi)^{-1} A = I - \Pi$. -/
theorem dgMatrix_add_dgProjection_inv_mul_dgMatrix {k N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    (dgMatrix k N dx + dgProjection k N)⁻¹ * dgMatrix k N dx = 1 - dgProjection k N := by
  have hdet : IsUnit (dgMatrix k N dx + dgProjection k N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dgMatrix_add_dgProjection (k := k) (N := N) hdx)
  calc (dgMatrix k N dx + dgProjection k N)⁻¹ * dgMatrix k N dx
      = (dgMatrix k N dx + dgProjection k N)⁻¹ *
          ((dgMatrix k N dx + dgProjection k N) * (1 - dgProjection k N)) := by
        rw [dgMatrix_add_dgProjection_mul_one_sub]
    _ = ((dgMatrix k N dx + dgProjection k N)⁻¹ * (dgMatrix k N dx + dgProjection k N)) *
          (1 - dgProjection k N) := by
        rw [Matrix.mul_assoc]
    _ = 1 - dgProjection k N := by
        rw [Matrix.nonsing_inv_mul _ hdet, one_mul]

/-- Fundamental inverse identity $A (A + \Pi)^{-1} = I - \Pi$. -/
theorem dgMatrix_mul_dgMatrix_add_dgProjection_inv {k N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    dgMatrix k N dx * (dgMatrix k N dx + dgProjection k N)⁻¹ = 1 - dgProjection k N := by
  have hdet : IsUnit (dgMatrix k N dx + dgProjection k N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dgMatrix_add_dgProjection (k := k) (N := N) hdx)
  calc dgMatrix k N dx * (dgMatrix k N dx + dgProjection k N)⁻¹
      = ((1 - dgProjection k N) * (dgMatrix k N dx + dgProjection k N)) *
          (dgMatrix k N dx + dgProjection k N)⁻¹ := by
        rw [one_sub_dgProjection_mul_dgMatrix_add]
    _ = (1 - dgProjection k N) *
          ((dgMatrix k N dx + dgProjection k N) * (dgMatrix k N dx + dgProjection k N)⁻¹) := by
        rw [Matrix.mul_assoc]
    _ = 1 - dgProjection k N := by
        rw [Matrix.mul_nonsing_inv _ hdet, mul_one]

/-- Commutation of $A$ with $(A + \Pi)^{-1}$: $A (A + \Pi)^{-1} = (A + \Pi)^{-1} A$. -/
theorem commute_dgMatrix_dgMatrix_add_dgProjection_inv {k N : ℕ} [NeZero N] {dx : ℝ}
    (hdx : dx ≠ 0) :
    Commute (dgMatrix k N dx) (dgMatrix k N dx + dgProjection k N)⁻¹ := by
  change dgMatrix k N dx * (dgMatrix k N dx + dgProjection k N)⁻¹ =
    (dgMatrix k N dx + dgProjection k N)⁻¹ * dgMatrix k N dx
  rw [dgMatrix_mul_dgMatrix_add_dgProjection_inv hdx,
    dgMatrix_add_dgProjection_inv_mul_dgMatrix hdx]

end

end

end Papers.arxiv_2307_15899
