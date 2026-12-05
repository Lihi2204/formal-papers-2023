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

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2307_15899.DGMatrix

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Kernel Structure, Dimension, and Projection of the Central-Flux DG Matrix

Completely characterizes $\ker(A)$ for the 1D periodic central-flux modal Discontinuous Galerkin
(DG) matrix $A = (\Delta x \mathcal{M})^{-1} \mathcal{D}$ for every polynomial degree $k \ge 0$
and mesh size $N \ge 1$:

1. **Shifted Legendre polynomials on $[-1/2, 1/2]$**:
   - Defines `shiftedLegendreRef k` ($L_k(2s)$) from the canonical Legendre polynomial
     `Polynomial.legendre k` and its monomial modal vector `shiftedLegendreCoeffs k`.
   - Proves boundary evaluations $L_k(1) = 1$, $L_k(-1) = (-1)^k$, $L^2([-1/2, 1/2])$
     orthogonality to all polynomials of degree $< k$, and exact $L^2$ norm
     $\int_{-1/2}^{1/2} L_k(2s)^2 \, ds = (2k + 1)^{-1}$.
2. **Exact kernel dimension and basis for all $k, N$**:
   - Constructs the constant kernel vector `dgConstVec` ($u_1$) and the alternating shifted
     Legendre kernel vector `dgLegendreKernelVec` ($u_2$, when $(k+1)N$ is even).
   - Proves $\mathcal{M}$-orthogonality $u_1^T \mathcal{M} u_2 = 0$ and the exact kernel
     dimension theorem:
     $\dim_{\mathbb{R}} \ker(A) = 1$ if $(k+1)N$ is odd, and $\dim_{\mathbb{R}} \ker(A) = 2$ if
     $(k+1)N$ is even.
   - Derives the exact closed-form action of the $L^2$ ($\mathcal{M}$-orthogonal) kernel
     projection `dgProjection` ($\Pi$) in both parity cases.
3. **Explicit Appendix C kernel vectors for $k = 0, 1, 2, 3, 4, 5$**:
   - Formalizes the six explicit vectors of Appendix C verbatim (`appendixC_u2_k0` through
     `appendixC_u2_k5`) and proves for each $k \in \{0, \dots, 5\}$ that $A u_2 = 0$,
     $\{u_1, u_2\}$ is linearly independent, and $\mathrm{span}\{u_1, u_2\} = \ker(A)$.

## Main declarations

- `shiftedLegendreRef`, `shiftedLegendreCoeffs`, `integral_shiftedLegendreRef_mul_poly_eq_zero`,
  `integral_shiftedLegendreRef_sq`
- `dgConstVec`, `dgLegendreKernelVec`, `dgCellPoly`, `dgCellJump`
- `dgMatrix_mulVec_dgConstVec`, `dgMatrix_mulVec_dgLegendreKernelVec`,
  `dgConstVec_mass_orthogonal_dgLegendreKernelVec`
- `ker_dgMatrix_eq_span_odd`, `ker_dgMatrix_eq_span_even`, `finrank_ker_dgMatrix`
- `dgProjection_mulVec_odd`, `dgProjection_mulVec_even`
- `appendixC_u2_k0`, `appendixC_u2_k1`, `appendixC_u2_k2`, `appendixC_u2_k3`,
  `appendixC_u2_k4`, `appendixC_u2_k5` and their kernel/basis theorems

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 2, Remark 2 (`\label{remark_eigenA}`, L293–294): simple vs. double zero eigenvalue
  according to the parity of $(k+1)N$.
- Section 3.1, Remark 4 (L714–722): explicit construction of $\Pi$ from the kernel eigenvectors.
- Appendix C (`\label{appendixC}`, L2385–2419): $\ker(A) = \mathrm{span}(u_1)$ in the odd case,
  $\ker(A) = \mathrm{span}(u_1, u_2)$ in the even case, and explicit formulas for $u_2$ at
  $k = 0, 1, 2, 3, 4, 5$ (L2410–2416).
-/

namespace Papers.arxiv_2307_15899

open Matrix Polynomial MeasureTheory
open scoped Kronecker MatrixOrder

public section

noncomputable section

private lemma eval_sum_finset {α : Type*} (s : Finset α) (f : α → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  change Polynomial.evalRingHom x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.evalRingHom x (f i)
  exact map_sum (Polynomial.evalRingHom x) f s

private lemma coeff_sum_finset {α : Type*} (s : Finset α) (f : α → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  change (Polynomial.lcoeff ℝ n) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.lcoeff ℝ n) (f i)
  exact map_sum (Polynomial.lcoeff ℝ n) f s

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

private lemma degree_C_mul_le' (c : ℝ) (p : ℝ[X]) : (Polynomial.C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]

private lemma finOfNat_succ {N : ℕ} [NeZero N] (n : ℕ) :
    Fin.ofNat N (n + 1) = Fin.ofNat N n + 1 := by
  have hN0 : N ≠ 0 := NeZero.ne N
  rcases eq_or_ne N 1 with rfl | hN1
  · exact Subsingleton.elim _ _
  · apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one' N,
      show 1 % N = 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_add_mod]

private lemma finOfNat_val {N : ℕ} [NeZero N] (j : Fin N) : Fin.ofNat N j.1 = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

private lemma finOfNat_N {N : ℕ} [NeZero N] : Fin.ofNat N N = 0 :=
  Fin.ext (by simp)

/-! ### 1. Shifted Legendre Polynomials on $[-1/2, 1/2]$ -/

/-- Shifted Legendre polynomial $L_k(2s) \in \mathbb{R}[X]$ on the reference cell $[-1/2, 1/2]$,
defined from the canonical Legendre polynomial `Polynomial.legendre k`. -/
def shiftedLegendreRef (k : ℕ) : ℝ[X] :=
  (Polynomial.legendre k).comp (Polynomial.C (2 : ℝ) * Polynomial.X)

/-- Definitional unfolding of `shiftedLegendreRef`. -/
lemma shiftedLegendreRef_def (k : ℕ) :
    shiftedLegendreRef k = (Polynomial.legendre k).comp (Polynomial.C (2 : ℝ) * Polynomial.X) := by
  rfl

/-- Pointwise evaluation of `shiftedLegendreRef k` at $s \in \mathbb{R}$ equals $L_k(2s)$. -/
@[simp]
lemma shiftedLegendreRef_eval (k : ℕ) (s : ℝ) :
    (shiftedLegendreRef k).eval s = (Polynomial.legendre k).eval (2 * s) := by
  rw [shiftedLegendreRef_def, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]

/-- Natural degree of `shiftedLegendreRef k` equals $k$. -/
@[simp]
theorem natDegree_shiftedLegendreRef (k : ℕ) : (shiftedLegendreRef k).natDegree = k := by
  have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num)
  rw [shiftedLegendreRef_def, Polynomial.natDegree_comp, Polynomial.natDegree_legendre, hlin,
    mul_one]

/-- Right reference boundary value $L_k(1) = 1$. -/
theorem shiftedLegendreRef_eval_one_half (k : ℕ) :
    (shiftedLegendreRef k).eval (1 / 2 : ℝ) = 1 := by
  rw [shiftedLegendreRef_eval, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring,
    Polynomial.legendre_eval_one]

/-- Left reference boundary value $L_k(-1) = (-1)^k$. -/
theorem shiftedLegendreRef_eval_neg_one_half (k : ℕ) :
    (shiftedLegendreRef k).eval (-1 / 2 : ℝ) = (-1 : ℝ) ^ k := by
  rw [shiftedLegendreRef_eval, show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring,
    Polynomial.legendre_eval_neg_one]

/-- Monomial-basis modal coefficient vector of $L_k(2s)$ on $[-1/2, 1/2]$. -/
def shiftedLegendreCoeffs (k : ℕ) : Fin (k + 1) → ℝ :=
  fun m ↦ (shiftedLegendreRef k).coeff m.1

/-- Entry formula for `shiftedLegendreCoeffs`. -/
@[simp]
lemma shiftedLegendreCoeffs_apply (k : ℕ) (m : Fin (k + 1)) :
    shiftedLegendreCoeffs k m = (shiftedLegendreRef k).coeff m.1 := by
  rfl

/-- Expansion of `shiftedLegendreRef k` in the monomial basis $1, s, \dots, s^k$. -/
theorem sum_shiftedLegendreCoeffs_mul_pow (k : ℕ) (s : ℝ) :
    ∑ m : Fin (k + 1), shiftedLegendreCoeffs k m * s ^ m.1 = (shiftedLegendreRef k).eval s := by
  have hlt : (shiftedLegendreRef k).natDegree < k + 1 := by
    rw [natDegree_shiftedLegendreRef]; omega
  rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  rfl

private lemma exists_legendre_expansion :
    ∀ (d : ℕ) (q : ℝ[X]), q.degree < (d : WithBot ℕ) →
      ∃ c : Fin d → ℝ, q = ∑ i : Fin d, Polynomial.C (c i) * Polynomial.legendre i.1
  | 0, q, hq => by
    have hq0 : q = 0 := by
      by_contra hne
      have hle : (0 : WithBot ℕ) ≤ q.degree := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact_mod_cast Nat.zero_le q.natDegree
      exact not_lt_of_ge hle hq
    exact ⟨Fin.elim0, by simp [hq0]⟩
  | d + 1, q, hq => by
    have hlead : (Polynomial.legendre d).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero d)
    have hcoeff_d : (Polynomial.legendre d).coeff d = (Polynomial.legendre d).leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre]
    let a : ℝ := q.coeff d / (Polynomial.legendre d).leadingCoeff
    let r : ℝ[X] := q - Polynomial.C a * Polynomial.legendre d
    have hr_deg : r.degree < (d : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [hcoeff_d, div_mul_cancel₀ _ hlead, sub_self]
      · have hqm : q.coeff m = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).mp hq m (by omega)
        have hLm : (Polynomial.legendre d).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_legendre]; omega)
        rw [hqm, hLm, mul_zero, sub_zero]
    obtain ⟨c, hr⟩ := exists_legendre_expansion d r hr_deg
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) c a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin d, Polynomial.C (Fin.snoc (α := fun _ ↦ ℝ) c a i.castSucc) *
        Polynomial.legendre i.castSucc.1 = r := by
      rw [hr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.snoc_castSucc]
    rw [hcast, Fin.snoc_last, Fin.val_last]
    dsimp only [r]
    ring

/-- Orthogonality of the Legendre polynomial $L_k$ on $[-1, 1]$ to every polynomial of degree
strictly less than $k$. -/
theorem integral_legendre_mul_poly_eq_zero (k : ℕ) {q : ℝ[X]} (hq : q.degree < (k : WithBot ℕ)) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre k).eval t * q.eval t = 0 := by
  obtain ⟨c, rfl⟩ := exists_legendre_expansion k q hq
  have hexp : ∀ t : ℝ,
      (Polynomial.legendre k).eval t *
          (∑ i : Fin k, Polynomial.C (c i) * Polynomial.legendre i.1).eval t =
        ∑ i : Fin k, c i * ((Polynomial.legendre k).eval t * (Polynomial.legendre i.1).eval t) := by
    intro t
    rw [eval_sum_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simp_rw [hexp]
  rw [intervalIntegral_sum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
    have hne : k ≠ i.1 := ne_of_gt i.isLt
    simp [hne]
  · intro i _
    have hc : Continuous (fun t : ℝ ↦
        c i * ((Polynomial.legendre k).eval t * (Polynomial.legendre i.1).eval t)) :=
      continuous_const.mul
        ((Polynomial.legendre k).continuous.mul (Polynomial.legendre i.1).continuous)
    exact hc.intervalIntegrable _ _

/-- Orthogonality of `shiftedLegendreRef k` ($L_k(2s)$) on $[-1/2, 1/2]$ to every polynomial of
degree strictly less than $k$. -/
theorem integral_shiftedLegendreRef_mul_poly_eq_zero (k : ℕ) {q : ℝ[X]}
    (hq : q.degree < (k : WithBot ℕ)) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (shiftedLegendreRef k).eval s * q.eval s = 0 := by
  let q2 : ℝ[X] := q.comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X)
  have hq2_eval : ∀ s : ℝ, q.eval s = q2.eval (2 * s) := by
    intro s
    simp only [q2, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1; ring
  have hq2_deg : q2.degree < (k : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · simp [q2, hq0]
    · have hlin_deg : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X (1 / 2 : ℝ) (by norm_num)
      have hq2_nd : q2.natDegree = q.natDegree := by
        rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
      by_cases hq20 : q2 = 0
      · simp [hq20]
      · rw [Polynomial.degree_eq_natDegree hq20, hq2_nd]
        rwa [Polynomial.degree_eq_natDegree hq0] at hq
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ (Polynomial.legendre k).eval t * q2.eval t)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0)
  have hfn : (fun s : ℝ ↦ (shiftedLegendreRef k).eval s * q.eval s) =
      fun s : ℝ ↦ (Polynomial.legendre k).eval (2 * s) * q2.eval (2 * s) := by
    funext s; rw [shiftedLegendreRef_eval, hq2_eval]
  rw [hfn, hsub]
  have hL : (2 : ℝ) * (-1 / 2 : ℝ) = -1 := by norm_num
  have hR : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [hL, hR, integral_legendre_mul_poly_eq_zero k hq2_deg, smul_zero]

/-- Exact $L^2([-1/2, 1/2])$ squared norm of `shiftedLegendreRef k`:
$\int_{-1/2}^{1/2} L_k(2s)^2 \, ds = (2k + 1)^{-1}$. -/
theorem integral_shiftedLegendreRef_sq (k : ℕ) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((shiftedLegendreRef k).eval s) ^ 2 =
      1 / (2 * (k : ℝ) + 1) := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ (Polynomial.legendre k).eval t * (Polynomial.legendre k).eval t)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0)
  have hfn : (fun s : ℝ ↦ ((shiftedLegendreRef k).eval s) ^ 2) =
      fun s : ℝ ↦ (Polynomial.legendre k).eval (2 * s) * (Polynomial.legendre k).eval (2 * s) := by
    funext s; rw [shiftedLegendreRef_eval, sq]
  rw [hfn, hsub]
  have hL : (2 : ℝ) * (-1 / 2 : ℝ) = -1 := by norm_num
  have hR : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [hL, hR, Polynomial.integral_legendre_mul_legendre]
  simp only [↓reduceIte, smul_eq_mul]
  ring

/-- Local mass-matrix quadratic form evaluated on `shiftedLegendreCoeffs k`. -/
theorem dotProduct_localMassMatrix_shiftedLegendreCoeffs (k : ℕ) :
    shiftedLegendreCoeffs k ⬝ᵥ (localMassMatrix k *ᵥ shiftedLegendreCoeffs k) =
      1 / (2 * (k : ℝ) + 1) := by
  rw [dotProduct_localMassMatrix_mulVec]
  simp_rw [sum_shiftedLegendreCoeffs_mul_pow]
  exact integral_shiftedLegendreRef_sq k

/-! ### 2. Kernel Vectors, Weak-Form Integration by Parts, and Exact Kernel Dimension -/

/-- Constant modal kernel vector $u_1 \in \mathbb{R}^{N \times (k+1)}$ of Appendix C (L2400),
representing the constant function $1$ on every mesh cell. -/
def dgConstVec (k N : ℕ) : Fin N × Fin (k + 1) → ℝ :=
  fun jm ↦ if jm.2.1 = 0 then 1 else 0

/-- Entry formula for `dgConstVec`. -/
@[simp]
lemma dgConstVec_apply (k N : ℕ) (jm : Fin N × Fin (k + 1)) :
    dgConstVec k N jm = if jm.2.1 = 0 then 1 else 0 := by
  rfl

/-- Alternating shifted-Legendre modal kernel vector
$(u_{\mathrm{Leg}})_{j,m} = (-1)^{(k+1) j} (L_k(2s))_m$, spanning the second kernel direction
whenever $(k+1)N$ is even. -/
def dgLegendreKernelVec (k N : ℕ) : Fin N × Fin (k + 1) → ℝ :=
  fun jm ↦ (-1 : ℝ) ^ ((k + 1) * jm.1.1) * shiftedLegendreCoeffs k jm.2

/-- Entry formula for `dgLegendreKernelVec`. -/
@[simp]
lemma dgLegendreKernelVec_apply (k N : ℕ) (jm : Fin N × Fin (k + 1)) :
    dgLegendreKernelVec k N jm = (-1 : ℝ) ^ ((k + 1) * jm.1.1) * shiftedLegendreCoeffs k jm.2 := by
  rfl

/-- Reference-cell polynomial $p_j(s) = \sum_{m=0}^k u_{j,m} s^m \in \mathbb{R}[X]$ associated to a
modal coefficient vector $u$ on cell $j$. -/
def dgCellPoly {k N : ℕ} (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) : ℝ[X] :=
  ∑ m : Fin (k + 1), Polynomial.C (u (j, m)) * Polynomial.X ^ m.1

/-- Evaluation of `dgCellPoly u j` at $s \in \mathbb{R}$. -/
lemma dgCellPoly_eval {k N : ℕ} (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) (s : ℝ) :
    (dgCellPoly u j).eval s = ∑ m : Fin (k + 1), u (j, m) * s ^ m.1 := by
  rw [dgCellPoly, eval_sum_finset]
  refine Finset.sum_congr rfl fun m _ ↦ by simp

/-- Coefficients of `dgCellPoly u j` recover `u (j, m)` for $m \le k$. -/
lemma dgCellPoly_coeff {k N : ℕ} (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) (m : Fin (k + 1)) :
    (dgCellPoly u j).coeff m.1 = u (j, m) := by
  rw [dgCellPoly, coeff_sum_finset, Finset.sum_eq_single m]
  · simp
  · intro x _ hx
    have hne : m.1 ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · simp

/-- Degree bound for `dgCellPoly u j`: $\deg(p_j) \le k$. -/
lemma dgCellPoly_degree_le {k N : ℕ} (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) :
    (dgCellPoly u j).degree ≤ (k : WithBot ℕ) := by
  rw [dgCellPoly]
  refine (Polynomial.degree_sum_le Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro m _
  refine (degree_C_mul_le' _ _).trans ?_
  rw [Polynomial.degree_X_pow]
  exact_mod_cast Nat.le_of_lt_succ m.isLt

/-- Strict degree bound for the derivative of `dgCellPoly u j`: $\deg(p_j') < k$. -/
lemma dgCellPoly_derivative_degree_lt {k N : ℕ} (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) :
    (Polynomial.derivative (dgCellPoly u j)).degree < (k : WithBot ℕ) := by
  by_cases h0 : Polynomial.derivative (dgCellPoly u j) = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
  · have hp0 : dgCellPoly u j ≠ 0 := by
      intro hp; rw [hp, Polynomial.derivative_zero] at h0; exact h0 rfl
    have hnd_le : (dgCellPoly u j).natDegree ≤ k := by
      have hdeg := dgCellPoly_degree_le u j
      rw [Polynomial.degree_eq_natDegree hp0] at hdeg
      exact_mod_cast hdeg
    have hnd_pos : 0 < (dgCellPoly u j).natDegree := by
      by_contra hle
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero (show (dgCellPoly u j).natDegree = 0 by
        omega)
      rw [hconst, Polynomial.derivative_C] at h0
      exact h0 rfl
    rw [Polynomial.degree_eq_natDegree h0]
    have hder_le := Polynomial.natDegree_derivative_le (dgCellPoly u j)
    exact_mod_cast (show (Polynomial.derivative (dgCellPoly u j)).natDegree < k by omega)

/-- Half-jump across the right face of cell $j$:
$a_j(u) = \frac{1}{2}\big(p_j(1/2) - p_{j+1}(-1/2)\big)$. -/
def dgCellJump {k N : ℕ} [NeZero N] (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ((dgCellPoly u j).eval (1 / 2 : ℝ) - (dgCellPoly u (j + 1)).eval (-1 / 2 : ℝ))

/-- Definitional unfolding of `dgCellJump`. -/
lemma dgCellJump_def {k N : ℕ} [NeZero N] (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) :
    dgCellJump u j =
      (1 / 2 : ℝ) *
        ((dgCellPoly u j).eval (1 / 2 : ℝ) - (dgCellPoly u (j + 1)).eval (-1 / 2 : ℝ)) := by
  rfl

private lemma dgCellJump_sub {k N : ℕ} [NeZero N] (u v : Fin N × Fin (k + 1) → ℝ) (j : Fin N) :
    dgCellJump (u - v) j = dgCellJump u j - dgCellJump v j := by
  have hsub : ∀ i : Fin N, dgCellPoly (u - v) i = dgCellPoly u i - dgCellPoly v i := fun i ↦ by
    simp only [dgCellPoly, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  simp only [dgCellJump_def, hsub, Polynomial.eval_sub]; ring

private lemma dgCellJump_smul {k N : ℕ} [NeZero N] (c : ℝ) (u : Fin N × Fin (k + 1) → ℝ)
    (j : Fin N) :
    dgCellJump (c • u) j = c * dgCellJump u j := by
  have hsmul : ∀ i : Fin N, dgCellPoly (c • u) i = Polynomial.C c * dgCellPoly u i := fun i ↦ by
    simp only [dgCellPoly, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  simp only [dgCellJump_def, hsmul, Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- The constant vector $u_1$ lies in $\ker(A)$ for all $k, N, \Delta x$. -/
theorem dgMatrix_mulVec_dgConstVec (k N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix k N dx *ᵥ dgConstVec k N = 0 :=
  dgMatrix_mulVec_const k N dx 1

private lemma kronecker_mulVec_row {N k : ℕ}
    (S : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (u : Fin N × Fin (k + 1) → ℝ) (j i₀ : Fin N)
    (hS : ∀ i : Fin N, S j i = if i = i₀ then 1 else 0) (l : Fin (k + 1)) :
    ((S ⊗ₖ B) *ᵥ u) (j, l) = ∑ m : Fin (k + 1), B l m * u (i₀, m) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₀]
  · refine Finset.sum_congr rfl fun m _ ↦ by simp [hS i₀]
  · intro i _ hi
    refine Finset.sum_eq_zero fun m _ ↦ by simp [hS i, hi]
  · simp

private lemma globalFluxMatrix_mulVec_apply_eq {k N : ℕ} [NeZero N]
    (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) (l : Fin (k + 1)) :
    (globalFluxMatrix k N *ᵥ u) (j, l) =
      (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (dgCellPoly u j).eval s * (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).eval s) -
        (1 / 2 : ℝ) * ((dgCellPoly u j).eval (1 / 2 : ℝ) +
          (dgCellPoly u (j + 1)).eval (-1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ l.1 +
        (1 / 2 : ℝ) * ((dgCellPoly u (j - 1)).eval (1 / 2 : ℝ) +
          (dgCellPoly u j).eval (-1 / 2 : ℝ)) * (-1 / 2 : ℝ) ^ l.1 := by
  have hrow : (globalFluxMatrix k N *ᵥ u) (j, l) =
      ∑ m : Fin (k + 1), localStiffFlux1 k l m * u (j, m) +
      ∑ m : Fin (k + 1), localFluxRight k l m * u (j + 1, m) +
      ∑ m : Fin (k + 1), localFluxLeft k l m * u (j - 1, m) := by
    rw [globalFluxMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec]
    simp only [Pi.add_apply]
    rw [kronecker_mulVec_row _ _ _ j j (fun i ↦ by simp [Matrix.one_apply, eq_comm]),
      kronecker_mulVec_row _ _ _ j (j + 1) (fun i ↦ by simp [cyclicShiftMatrix_apply]),
      kronecker_mulVec_row _ _ _ j (j - 1)
        (fun i ↦ cyclicShiftMatrix_transpose_apply N j i)]
  have hvol : ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (dgCellPoly u j).eval s * (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).eval s =
      ∑ m : Fin (k + 1), u (j, m) *
        ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), s ^ m.1 * ((l.1 : ℝ) * s ^ (l.1 - 1)) := by
    have hexp : ∀ s : ℝ,
        (dgCellPoly u j).eval s * (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).eval s =
          ∑ m : Fin (k + 1), u (j, m) * (s ^ m.1 * ((l.1 : ℝ) * s ^ (l.1 - 1))) := by
      intro s
      rw [dgCellPoly_eval, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hexp]
    rw [intervalIntegral_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    · intro m _
      exact (continuous_const.mul ((continuous_pow m.1).mul
        (continuous_const.mul (continuous_pow (l.1 - 1))))).intervalIntegrable _ _
  rw [hrow, hvol, dgCellPoly_eval, dgCellPoly_eval, dgCellPoly_eval, dgCellPoly_eval]
  simp_rw [localStiffFlux1_eq_integral_sub_flux, localFluxRight_apply, localFluxLeft_apply]
  have hR : ∀ m : Fin (k + 1), (-1 / 2 : ℝ) ^ m.1 = (-1 : ℝ) ^ m.1 * (1 / 2 : ℝ) ^ m.1 := by
    intro m; rw [← mul_pow]; norm_num
  have hL : (-1 / 2 : ℝ) ^ l.1 = (-1 : ℝ) ^ l.1 * (1 / 2 : ℝ) ^ l.1 := by
    rw [← mul_pow]; norm_num
  simp only [mul_add, add_mul, sub_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hR m, hL, pow_succ (-1 : ℝ) m.1, pow_succ (1 / 2 : ℝ), pow_add (1 / 2 : ℝ) m.1 l.1]
  ring

private lemma intervalIntegral_poly_ibp (p q : ℝ[X]) (a b : ℝ) :
    ∫ s in a..b, p.eval s * (Polynomial.derivative q).eval s =
      p.eval b * q.eval b - p.eval a * q.eval a -
        ∫ s in a..b, (Polynomial.derivative p).eval s * q.eval s := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ p.eval x * q.eval x)
        ((Polynomial.derivative p).eval s * q.eval s +
          p.eval s * (Polynomial.derivative q).eval s) s :=
    fun s _ ↦ (p.hasDerivAt s).mul (q.hasDerivAt s)
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ (Polynomial.derivative p).eval s * q.eval s) volume a b :=
    ((Polynomial.derivative p).continuous.mul q.continuous).intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ p.eval s * (Polynomial.derivative q).eval s) volume a b :=
    (p.continuous.mul (Polynomial.derivative q).continuous).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

private lemma globalFluxMatrix_mulVec_ibp {k N : ℕ} [NeZero N]
    (u : Fin N × Fin (k + 1) → ℝ) (j : Fin N) (w : Fin (k + 1) → ℝ) :
    ∑ l : Fin (k + 1), w l * (globalFluxMatrix k N *ᵥ u) (j, l) =
      dgCellJump u j * (∑ l : Fin (k + 1), Polynomial.C (w l) * Polynomial.X ^ l.1).eval (1 / 2) +
      dgCellJump u (j - 1) *
        (∑ l : Fin (k + 1), Polynomial.C (w l) * Polynomial.X ^ l.1).eval (-1 / 2) -
      ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (Polynomial.derivative (dgCellPoly u j)).eval s *
          (∑ l : Fin (k + 1), Polynomial.C (w l) * Polynomial.X ^ l.1).eval s := by
  let q : ℝ[X] := ∑ l : Fin (k + 1), Polynomial.C (w l) * Polynomial.X ^ l.1
  have hq_eval : ∀ s : ℝ, q.eval s = ∑ l : Fin (k + 1), w l * s ^ l.1 := by
    intro s
    rw [eval_sum_finset]
    refine Finset.sum_congr rfl fun l _ ↦ by simp
  have hq_deriv : ∀ s : ℝ, (Polynomial.derivative q).eval s =
      ∑ l : Fin (k + 1), w l * (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).eval s := by
    intro s
    simp only [q, map_sum, Polynomial.derivative_C_mul]
    rw [eval_sum_finset]
    refine Finset.sum_congr rfl fun l _ ↦ by simp
  have hvol : ∑ l : Fin (k + 1), w l *
        (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (dgCellPoly u j).eval s * (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).eval s) =
      ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (dgCellPoly u j).eval s * (Polynomial.derivative q).eval s := by
    have h1 : ∀ l : Fin (k + 1),
        w l * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (dgCellPoly u j).eval s * (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).eval s) =
          ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            w l * ((dgCellPoly u j).eval s *
              (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).eval s) :=
      fun l ↦ (intervalIntegral.integral_const_mul _ _).symm
    simp_rw [h1]
    rw [← intervalIntegral_sum]
    · congr 1
      funext s
      rw [hq_deriv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · intro l _
      exact (continuous_const.mul ((dgCellPoly u j).continuous.mul
        (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).continuous)).intervalIntegrable _ _
  have hsum : ∑ l : Fin (k + 1), w l * (globalFluxMatrix k N *ᵥ u) (j, l) =
      (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (dgCellPoly u j).eval s * (Polynomial.derivative q).eval s) -
        (1 / 2 : ℝ) * ((dgCellPoly u j).eval (1 / 2 : ℝ) +
          (dgCellPoly u (j + 1)).eval (-1 / 2 : ℝ)) * q.eval (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * ((dgCellPoly u (j - 1)).eval (1 / 2 : ℝ) +
          (dgCellPoly u j).eval (-1 / 2 : ℝ)) * q.eval (-1 / 2 : ℝ) := by
    simp_rw [globalFluxMatrix_mulVec_apply_eq, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hvol, hq_eval, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum, intervalIntegral_poly_ibp, dgCellJump_def, dgCellJump_def, sub_add_cancel]
  ring

private lemma neg_one_pow_succ_fin {k N : ℕ} [NeZero N] (heven : Even ((k + 1) * N)) (j : Fin N) :
    (-1 : ℝ) ^ ((k + 1) * (j + 1 : Fin N).1) =
      (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ ((k + 1) * j.1) := by
  by_cases hj : j.1 + 1 < N
  · rw [Fin.val_add_one_of_lt' hj, mul_add, mul_one, pow_add, mul_comm]
  · have hjN : j.1 + 1 = N := by omega
    have hj0 : j + 1 = 0 := by
      rcases eq_or_ne N 1 with rfl | hN1
      · exact Subsingleton.elim _ _
      · apply Fin.ext
        rw [Fin.val_add, Fin.val_one' N, show 1 % N = 1 from Nat.mod_eq_of_lt (by omega),
          hjN, Nat.mod_self, Fin.val_zero]
    rw [hj0, Fin.val_zero, mul_zero, pow_zero, ← pow_add,
      show k + 1 + (k + 1) * j.1 = (k + 1) * (j.1 + 1) by ring, hjN, heven.neg_one_pow]

private lemma dgCellPoly_dgLegendreKernelVec (k N : ℕ) (j : Fin N) :
    dgCellPoly (dgLegendreKernelVec k N) j =
      Polynomial.C ((-1 : ℝ) ^ ((k + 1) * j.1)) * shiftedLegendreRef k := by
  apply Polynomial.funext
  intro s
  rw [dgCellPoly_eval, Polynomial.eval_mul, Polynomial.eval_C,
    ← sum_shiftedLegendreCoeffs_mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by simp [dgLegendreKernelVec_apply, mul_assoc]

private lemma dgCellJump_dgLegendreKernelVec {k N : ℕ} [NeZero N] (heven : Even ((k + 1) * N))
    (j : Fin N) :
    dgCellJump (dgLegendreKernelVec k N) j = (-1 : ℝ) ^ ((k + 1) * j.1) := by
  rw [dgCellJump_def, dgCellPoly_dgLegendreKernelVec, dgCellPoly_dgLegendreKernelVec,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    shiftedLegendreRef_eval_one_half, shiftedLegendreRef_eval_neg_one_half,
    neg_one_pow_succ_fin heven j]
  have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
  calc (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((k + 1) * j.1) * 1 -
          (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ ((k + 1) * j.1) * (-1 : ℝ) ^ k)
      = (1 / 2 : ℝ) * ((-1 : ℝ) ^ ((k + 1) * j.1) -
          ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ ((k + 1) * j.1)) := by ring
    _ = (-1 : ℝ) ^ ((k + 1) * j.1) := by rw [hsign]; ring

/-- When $(k+1)N$ is even, the alternating shifted-Legendre vector `dgLegendreKernelVec k N`
lies in $\ker(A)$ for every $\Delta x \in \mathbb{R}$. -/
theorem dgMatrix_mulVec_dgLegendreKernelVec {k N : ℕ} [NeZero N] (heven : Even ((k + 1) * N))
    (dx : ℝ) :
    dgMatrix k N dx *ᵥ dgLegendreKernelVec k N = 0 := by
  suffices hD : globalFluxMatrix k N *ᵥ dgLegendreKernelVec k N = 0 by
    rw [dgMatrix_def, dgMatrixUnit_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hD,
      Matrix.mulVec_zero, smul_zero]
  ext ⟨j, l⟩
  rw [Pi.zero_apply, globalFluxMatrix_mulVec_apply_eq]
  have hpair : ∀ i : Fin N,
      (dgCellPoly (dgLegendreKernelVec k N) i).eval (1 / 2 : ℝ) +
        (dgCellPoly (dgLegendreKernelVec k N) (i + 1)).eval (-1 / 2 : ℝ) = 0 := by
    intro i
    rw [dgCellPoly_dgLegendreKernelVec, dgCellPoly_dgLegendreKernelVec,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      shiftedLegendreRef_eval_one_half, shiftedLegendreRef_eval_neg_one_half,
      neg_one_pow_succ_fin heven i]
    have hsign : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
    calc (-1 : ℝ) ^ ((k + 1) * i.1) * 1 +
          (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ ((k + 1) * i.1) * (-1 : ℝ) ^ k
        = (-1 : ℝ) ^ ((k + 1) * i.1) +
          ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ ((k + 1) * i.1) := by ring
      _ = 0 := by rw [hsign]; ring
  have hpair_left : (dgCellPoly (dgLegendreKernelVec k N) (j - 1)).eval (1 / 2 : ℝ) +
      (dgCellPoly (dgLegendreKernelVec k N) j).eval (-1 / 2 : ℝ) = 0 := by
    simpa [sub_add_cancel] using hpair (j - 1)
  rw [hpair j, hpair_left]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, dgCellPoly_dgLegendreKernelVec,
    Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have hdeg : (Polynomial.derivative (Polynomial.X ^ l.1 : ℝ[X])).degree < (k : WithBot ℕ) := by
    rcases Nat.eq_zero_or_pos l.1 with hl0 | hlpos
    · rw [hl0, pow_zero, Polynomial.derivative_one, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe k
    · rw [Polynomial.derivative_X_pow]
      refine (degree_C_mul_le' _ _).trans_lt ?_
      rw [Polynomial.degree_X_pow]
      exact_mod_cast (show l.1 - 1 < k by omega)
  rw [integral_shiftedLegendreRef_mul_poly_eq_zero k hdeg, mul_zero]

private lemma globalMassMatrix_quadForm (k N : ℕ) (u v : Fin N × Fin (k + 1) → ℝ) :
    u ⬝ᵥ (globalMassMatrix k N *ᵥ v) =
      ∑ j : Fin N, (fun m ↦ u (j, m)) ⬝ᵥ (localMassMatrix k *ᵥ fun m ↦ v (j, m)) := by
  simp only [dotProduct, Matrix.mulVec, globalMassMatrix_def, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun m _ ↦ by simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hi]
  · simp

/-- Exact $\mathcal{M}$-norm squared of the constant kernel vector $u_1$:
$u_1^T \mathcal{M} u_1 = N$. -/
theorem dgConstVec_mass_norm_sq (k N : ℕ) :
    dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ dgConstVec k N) = (N : ℝ) := by
  rw [globalMassMatrix_quadForm]
  have hcell : ∀ j : Fin N,
      (fun m ↦ dgConstVec k N (j, m)) ⬝ᵥ
        (localMassMatrix k *ᵥ fun m ↦ dgConstVec k N (j, m)) = 1 := by
    intro j
    rw [dotProduct_localMassMatrix_mulVec]
    have hsum : ∀ s : ℝ, ∑ m : Fin (k + 1), dgConstVec k N (j, m) * s ^ m.1 = 1 := by
      intro s
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro m _ hm
        have hne : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
        simp [hne]
      · simp
    simp_rw [hsum]
    norm_num
  simp_rw [hcell]
  simp

/-- Exact $\mathcal{M}$-norm squared of the shifted-Legendre kernel vector:
$u_{\mathrm{Leg}}^T \mathcal{M} u_{\mathrm{Leg}} = N / (2k + 1)$. -/
theorem dgLegendreKernelVec_mass_norm_sq (k N : ℕ) :
    dgLegendreKernelVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ dgLegendreKernelVec k N) =
      (N : ℝ) / (2 * (k : ℝ) + 1) := by
  rw [globalMassMatrix_quadForm]
  have hcell : ∀ j : Fin N,
      (fun m ↦ dgLegendreKernelVec k N (j, m)) ⬝ᵥ
        (localMassMatrix k *ᵥ fun m ↦ dgLegendreKernelVec k N (j, m)) =
        1 / (2 * (k : ℝ) + 1) := by
    intro j
    have hvec : (fun m ↦ dgLegendreKernelVec k N (j, m)) =
        (-1 : ℝ) ^ ((k + 1) * j.1) • shiftedLegendreCoeffs k := by
      funext m; simp [dgLegendreKernelVec_apply]
    rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, ← pow_mul, show (k + 1) * j.1 * 2 = 2 * ((k + 1) * j.1) by ring,
      pow_mul, neg_one_sq, one_pow, one_mul, dotProduct_localMassMatrix_shiftedLegendreCoeffs]
  simp_rw [hcell]
  simp [div_eq_mul_inv]

/-- $\mathcal{M}$-orthogonality of $u_1$ and $u_{\mathrm{Leg}}$ whenever $(k+1)N$ is even:
$u_1^T \mathcal{M} u_{\mathrm{Leg}} = 0$. -/
theorem dgConstVec_mass_orthogonal_dgLegendreKernelVec {k N : ℕ}
    (heven : Even ((k + 1) * N)) :
    dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ dgLegendreKernelVec k N) = 0 := by
  rw [globalMassMatrix_quadForm]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hN_even : Even N := by simpa using heven
    obtain ⟨m, rfl⟩ := hN_even
    have hcell : ∀ j : Fin (m + m),
        (fun r ↦ dgConstVec 0 (m + m) (j, r)) ⬝ᵥ
          (localMassMatrix 0 *ᵥ fun r ↦ dgLegendreKernelVec 0 (m + m) (j, r)) =
          (-1 : ℝ) ^ j.1 := by
      intro j
      simp only [dotProduct, Matrix.mulVec, localMassMatrix_apply, dgConstVec_apply,
        dgLegendreKernelVec_apply, shiftedLegendreCoeffs_apply, shiftedLegendreRef_def,
        Polynomial.legendre_zero, Polynomial.one_comp, zero_add, one_mul]
      norm_num
    simp_rw [hcell]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (-1 : ℝ) ^ n)]
    clear heven hcell
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + (m + 1) = (m + m) + 2 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, zero_add]
      rw [show (-1 : ℝ) ^ (m + m) = 1 by rw [← two_mul, pow_mul]; norm_num,
        show (-1 : ℝ) ^ (m + m + 1) = -1 by rw [pow_succ, ← two_mul, pow_mul]; norm_num]
      ring
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hrow : (fun m ↦ dgConstVec k N (j, m)) ⬝ᵥ
          (localMassMatrix k *ᵥ fun m ↦ dgLegendreKernelVec k N (j, m)) =
        (-1 : ℝ) ^ ((k + 1) * j.1) *
          ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (shiftedLegendreRef k).eval s * (1 : ℝ[X]).eval s := by
      have hdot : (fun m ↦ dgConstVec k N (j, m)) ⬝ᵥ
            (localMassMatrix k *ᵥ fun m ↦ dgLegendreKernelVec k N (j, m)) =
          ∑ m : Fin (k + 1), localMassMatrix k 0 m * dgLegendreKernelVec k N (j, m) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp
        · intro l _ hl
          have hne : l.1 ≠ 0 := fun h ↦ hl (Fin.ext h)
          simp [hne]
        · simp
      rw [hdot]
      simp_rw [localMassMatrix_eq_integral, Fin.val_zero, zero_add, dgLegendreKernelVec_apply]
      have hint : ∀ m : Fin (k + 1),
          (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), s ^ m.1) *
              ((-1 : ℝ) ^ ((k + 1) * j.1) * shiftedLegendreCoeffs k m) =
            (-1 : ℝ) ^ ((k + 1) * j.1) *
              ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), shiftedLegendreCoeffs k m * s ^ m.1 := by
        intro m; rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [hint, ← Finset.mul_sum]
      congr 1
      rw [← intervalIntegral_sum]
      · congr 1
        funext s
        rw [sum_shiftedLegendreCoeffs_mul_pow, Polynomial.eval_one, mul_one]
      · intro m _
        exact (continuous_const.mul (continuous_pow m.1)).intervalIntegrable _ _
    rw [hrow]
    have hdeg : (1 : ℝ[X]).degree < (k : WithBot ℕ) := by
      rw [Polynomial.degree_one]; exact_mod_cast hkpos
    rw [integral_shiftedLegendreRef_mul_poly_eq_zero k hdeg, mul_zero]

private lemma globalFluxMatrix_mulVec_eq_zero_iff {k N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    (u : Fin N × Fin (k + 1) → ℝ) :
    dgMatrix k N dx *ᵥ u = 0 ↔ globalFluxMatrix k N *ᵥ u = 0 := by
  constructor
  · intro h
    have h1 := congr_arg (globalMassMatrix k N *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, globalMassMatrix_mul_dgMatrix, Matrix.smul_mulVec,
      Matrix.mulVec_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hdx)
  · intro h
    rw [dgMatrix_def, dgMatrixUnit_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_zero, smul_zero]

private lemma jump_recurrence_of_flux_zero {k N : ℕ} [NeZero N]
    {u : Fin N × Fin (k + 1) → ℝ} (hu : globalFluxMatrix k N *ᵥ u = 0) (j : Fin N) :
    dgCellJump u j = (-1 : ℝ) ^ (k + 1) * dgCellJump u (j - 1) := by
  have hibp := globalFluxMatrix_mulVec_ibp u j (shiftedLegendreCoeffs k)
  have hlhs : ∑ l : Fin (k + 1),
      shiftedLegendreCoeffs k l * (globalFluxMatrix k N *ᵥ u) (j, l) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ by rw [hu, Pi.zero_apply, mul_zero]
  have hq : ∑ l : Fin (k + 1), Polynomial.C (shiftedLegendreCoeffs k l) * Polynomial.X ^ l.1 =
      shiftedLegendreRef k := by
    apply Polynomial.funext
    intro s
    rw [eval_sum_finset, ← sum_shiftedLegendreCoeffs_mul_pow]
    refine Finset.sum_congr rfl fun l _ ↦ by simp
  rw [hlhs, hq, shiftedLegendreRef_eval_one_half, shiftedLegendreRef_eval_neg_one_half] at hibp
  have hint : ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (Polynomial.derivative (dgCellPoly u j)).eval s * (shiftedLegendreRef k).eval s = 0 := by
    have hcomm : (fun s : ℝ ↦ (Polynomial.derivative (dgCellPoly u j)).eval s *
        (shiftedLegendreRef k).eval s) =
        fun s : ℝ ↦ (shiftedLegendreRef k).eval s *
          (Polynomial.derivative (dgCellPoly u j)).eval s := by
      funext s; ring
    rw [hcomm]
    exact integral_shiftedLegendreRef_mul_poly_eq_zero k (dgCellPoly_derivative_degree_lt u j)
  rw [hint, sub_zero, mul_one] at hibp
  rw [pow_succ, mul_neg_one]
  linarith

private lemma jump_ofNat_of_flux_zero {k N : ℕ} [NeZero N]
    {u : Fin N × Fin (k + 1) → ℝ} (hu : globalFluxMatrix k N *ᵥ u = 0) (n : ℕ) :
    dgCellJump u (Fin.ofNat N n) = (-1 : ℝ) ^ ((k + 1) * n) * dgCellJump u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := jump_recurrence_of_flux_zero hu (Fin.ofNat N (n + 1))
    rw [finOfNat_succ, add_sub_cancel_right, ih] at hstep
    rw [finOfNat_succ, hstep, ← mul_assoc, ← pow_add,
      show k + 1 + (k + 1) * n = (k + 1) * (n + 1) by ring]

private lemma ker_eq_smul_dgConstVec_of_jump_zero {k N : ℕ} [NeZero N]
    {u : Fin N × Fin (k + 1) → ℝ} (hu : globalFluxMatrix k N *ᵥ u = 0)
    (h0 : dgCellJump u 0 = 0) :
    ∃ c : ℝ, u = c • dgConstVec k N := by
  have hall_jump : ∀ j : Fin N, dgCellJump u j = 0 := by
    intro j
    have hj := jump_ofNat_of_flux_zero hu j.1
    rw [finOfNat_val, h0, mul_zero] at hj
    exact hj
  have hderiv_zero : ∀ j : Fin N, Polynomial.derivative (dgCellPoly u j) = 0 := by
    intro j
    let d : ℝ[X] := Polynomial.derivative (dgCellPoly u j)
    let w : Fin (k + 1) → ℝ := fun l ↦ d.coeff l.1
    have hd_eq : ∑ l : Fin (k + 1), Polynomial.C (w l) * Polynomial.X ^ l.1 = d := by
      apply Polynomial.funext
      intro s
      have hd_nd : d.natDegree < k + 1 := by
        by_cases hd0 : d = 0
        · simp [hd0]
        · have hdeg := dgCellPoly_derivative_degree_lt u j
          rw [Polynomial.degree_eq_natDegree hd0] at hdeg
          have : d.natDegree < k := by exact_mod_cast hdeg
          omega
      rw [eval_sum_finset, Polynomial.eval_eq_sum_range' hd_nd, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ by simp [w]
    have hibp := globalFluxMatrix_mulVec_ibp u j w
    have hlhs : ∑ l : Fin (k + 1), w l * (globalFluxMatrix k N *ᵥ u) (j, l) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ by rw [hu, Pi.zero_apply, mul_zero]
    rw [hlhs, hd_eq, hall_jump j, hall_jump (j - 1), zero_mul, zero_mul, add_zero, zero_sub]
      at hibp
    have hint0 : ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), d.eval s * d.eval s = 0 := by linarith
    have hsq : w ⬝ᵥ (localMassMatrix k *ᵥ w) = 0 := by
      rw [dotProduct_localMassMatrix_mulVec]
      have hfn : ∀ s : ℝ, (∑ m : Fin (k + 1), w m * s ^ m.1) ^ 2 = d.eval s * d.eval s := by
        intro s
        have hev : ∑ m : Fin (k + 1), w m * s ^ m.1 = d.eval s := by
          rw [← hd_eq, eval_sum_finset]
          refine Finset.sum_congr rfl fun m _ ↦ by simp
        rw [hev, sq]
      simp_rw [hfn]
      exact hint0
    have hw0 : w = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_localMassMatrix k)).2 hne
      simp only [star_trivial] at hpos
      linarith
    change d = 0
    rw [← hd_eq, hw0]
    simp
  have hhigher_zero : ∀ (j : Fin N) (m : Fin (k + 1)), m.1 ≠ 0 → u (j, m) = 0 := by
    intro j m hm
    have hcoeff : (Polynomial.derivative (dgCellPoly u j)).coeff (m.1 - 1) = 0 := by
      rw [hderiv_zero j, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm),
      dgCellPoly_coeff] at hcoeff
    have hne : ((m.1 - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hcoeff).resolve_right hne
  have hpoly_const : ∀ (j : Fin N) (s : ℝ), (dgCellPoly u j).eval s = u (j, 0) := by
    intro j s
    rw [dgCellPoly_eval, Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp
    · intro m _ hm
      have hne : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
      rw [hhigher_zero j m hne, zero_mul]
    · simp
  have hstep_const : ∀ j : Fin N, u (j + 1, 0) = u (j, 0) := by
    intro j
    have hj := hall_jump j
    rw [dgCellJump_def, hpoly_const j, hpoly_const (j + 1)] at hj
    linarith
  have hnat_const : ∀ n : ℕ, u (Fin.ofNat N n, 0) = u (0, 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [finOfNat_succ, hstep_const, ih]
  refine ⟨u (0, 0), ?_⟩
  ext ⟨j, m⟩
  simp only [Pi.smul_apply, smul_eq_mul, dgConstVec_apply]
  by_cases hm : m.1 = 0
  · have hm0 : m = 0 := Fin.ext hm
    subst hm0
    have hj := hnat_const j.1
    rw [finOfNat_val] at hj
    simp [hj]
  · simp [hm, hhigher_zero j m hm]

/-- Exact span of $\ker(A)$ in the odd-dimension case:
when $(k+1)N$ is odd and $\Delta x \neq 0$, $\ker(A) = \mathrm{span}\{u_1\}$. -/
theorem ker_dgMatrix_eq_span_odd {k N : ℕ} [NeZero N] (hodd : Odd ((k + 1) * N))
    {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix k N dx).mulVecLin = Submodule.span ℝ {dgConstVec k N} := by
  apply le_antisymm
  · intro u hu
    have hflux : globalFluxMatrix k N *ᵥ u = 0 :=
      (globalFluxMatrix_mulVec_eq_zero_iff hdx u).mp hu
    have hwrap := jump_ofNat_of_flux_zero hflux N
    rw [finOfNat_N, hodd.neg_one_pow, neg_one_mul] at hwrap
    have h0 : dgCellJump u 0 = 0 := by linarith
    obtain ⟨c, rfl⟩ := ker_eq_smul_dgConstVec_of_jump_zero hflux h0
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact dgMatrix_mulVec_dgConstVec k N dx

/-- Exact span of $\ker(A)$ in the even-dimension case:
when $(k+1)N$ is even and $\Delta x \neq 0$, $\ker(A) = \mathrm{span}\{u_1, u_{\mathrm{Leg}}\}$. -/
theorem ker_dgMatrix_eq_span_even {k N : ℕ} [NeZero N] (heven : Even ((k + 1) * N))
    {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix k N dx).mulVecLin =
      Submodule.span ℝ {dgConstVec k N, dgLegendreKernelVec k N} := by
  apply le_antisymm
  · intro u hu
    have hflux_u : globalFluxMatrix k N *ᵥ u = 0 :=
      (globalFluxMatrix_mulVec_eq_zero_iff hdx u).mp hu
    have hflux_leg : globalFluxMatrix k N *ᵥ dgLegendreKernelVec k N = 0 :=
      (globalFluxMatrix_mulVec_eq_zero_iff hdx _).mp
        (dgMatrix_mulVec_dgLegendreKernelVec heven dx)
    let a₀ : ℝ := dgCellJump u 0
    let v : Fin N × Fin (k + 1) → ℝ := u - a₀ • dgLegendreKernelVec k N
    have hflux_v : globalFluxMatrix k N *ᵥ v = 0 := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hflux_u, hflux_leg, smul_zero, sub_self]
    have hjump_v : dgCellJump v 0 = 0 := by
      rw [dgCellJump_sub, dgCellJump_smul, dgCellJump_dgLegendreKernelVec heven 0]
      simp [a₀]
    obtain ⟨c, hv⟩ := ker_eq_smul_dgConstVec_of_jump_zero hflux_v hjump_v
    have hu_eq : u = c • dgConstVec k N + a₀ • dgLegendreKernelVec k N := eq_add_of_sub_eq hv
    rw [hu_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ a₀ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact dgMatrix_mulVec_dgConstVec k N dx
    · exact dgMatrix_mulVec_dgLegendreKernelVec heven dx

/-- Linear independence of the two kernel basis vectors $u_1$ and $u_{\mathrm{Leg}}$ whenever
$(k+1)N$ is even and $N \ge 1$. -/
theorem linearIndependent_dgConstVec_dgLegendreKernelVec {k N : ℕ} [NeZero N]
    (heven : Even ((k + 1) * N)) :
    LinearIndependent ℝ ![dgConstVec k N, dgLegendreKernelVec k N] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • dgConstVec k N + g 1 • dgLegendreKernelVec k N = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 := congr_arg (fun w ↦ dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ w)) hsum
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    Matrix.mulVec_zero, dotProduct_zero, smul_eq_mul, dgConstVec_mass_norm_sq,
    dgConstVec_mass_orthogonal_dgLegendreKernelVec heven, mul_zero, add_zero] at h1
  have hg0 : g 0 = 0 := (mul_eq_zero.mp h1).resolve_right hN_pos.ne'
  have h2 := congr_arg (fun w ↦ dgLegendreKernelVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ w)) hsum
  have horth_symm : dgLegendreKernelVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ dgConstVec k N) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← globalMassMatrix_isSymm k N, Matrix.vecMul_transpose,
      dotProduct_comm]
    exact dgConstVec_mass_orthogonal_dgLegendreKernelVec heven
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    Matrix.mulVec_zero, dotProduct_zero, smul_eq_mul, dgLegendreKernelVec_mass_norm_sq,
    horth_symm, mul_zero, zero_add] at h2
  have hnorm_pos : (0 : ℝ) < (N : ℝ) / (2 * (k : ℝ) + 1) := by positivity
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_right hnorm_pos.ne'
  intro i; fin_cases i
  · exact hg0
  · exact hg1

/-- Main kernel dimension theorem (Remark 2 L293–294 & Appendix C L2388–2391): for every degree
$k \ge 0$, mesh size $N \ge 1$, and mesh spacing $\Delta x \neq 0$,
$\dim_{\mathbb{R}} \ker(A) = 1$ if $(k+1)N$ is odd and $2$ if $(k+1)N$ is even. -/
theorem finrank_ker_dgMatrix (k N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (dgMatrix k N dx).mulVecLin) =
      if Odd ((k + 1) * N) then 1 else 2 := by
  by_cases hodd : Odd ((k + 1) * N)
  · simp only [hodd, ↓reduceIte]
    rw [ker_dgMatrix_eq_span_odd hodd hdx]
    have hne : dgConstVec k N ≠ 0 := by
      intro h0
      have := congr_fun h0 (0, 0)
      simp at this
    exact finrank_span_singleton hne
  · simp only [hodd, ↓reduceIte]
    have heven : Even ((k + 1) * N) := Nat.not_odd_iff_even.mp hodd
    rw [ker_dgMatrix_eq_span_even heven hdx]
    have hrange : Set.range ![dgConstVec k N, dgLegendreKernelVec k N] =
        {dgConstVec k N, dgLegendreKernelVec k N} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrange, finrank_span_eq_card (linearIndependent_dgConstVec_dgLegendreKernelVec heven)]
    simp

private lemma dgProjection_mulVec_eq_zero_of_mass_orthogonal {k N : ℕ} [NeZero N]
    {z : Fin N × Fin (k + 1) → ℝ}
    (horth : ∀ w : Fin N × Fin (k + 1) → ℝ,
      dgMatrix k N 1 *ᵥ w = 0 → w ⬝ᵥ (globalMassMatrix k N *ᵥ z) = 0) :
    dgProjection k N *ᵥ z = 0 := by
  set p := dgProjection k N *ᵥ z
  have hAp : dgMatrix k N 1 *ᵥ p = 0 := by
    rw [Matrix.mulVec_mulVec, dgMatrix_mul_dgProjection, Matrix.zero_mulVec]
  have hpz : p ⬝ᵥ (globalMassMatrix k N *ᵥ z) = 0 := horth p hAp
  have hsymm : (dgProjection k N)ᵀ * globalMassMatrix k N =
      globalMassMatrix k N * dgProjection k N := by
    calc (dgProjection k N)ᵀ * globalMassMatrix k N
        = (dgProjection k N)ᵀ * (globalMassMatrix k N)ᵀ := by rw [globalMassMatrix_isSymm k N]
      _ = (globalMassMatrix k N * dgProjection k N)ᵀ := by rw [Matrix.transpose_mul]
      _ = globalMassMatrix k N * dgProjection k N :=
          (globalMassMatrix_mul_dgProjection_isSymm k N).eq
  have hquad : p ⬝ᵥ (globalMassMatrix k N *ᵥ p) = 0 := by
    calc p ⬝ᵥ (globalMassMatrix k N *ᵥ p)
        = (z ᵥ* (dgProjection k N)ᵀ) ⬝ᵥ (globalMassMatrix k N *ᵥ p) := by
          rw [Matrix.vecMul_transpose]
      _ = z ⬝ᵥ ((dgProjection k N)ᵀ *ᵥ (globalMassMatrix k N *ᵥ p)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ (((dgProjection k N)ᵀ * globalMassMatrix k N * dgProjection k N) *ᵥ z) := by
          simp only [p, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = z ⬝ᵥ ((globalMassMatrix k N * (dgProjection k N * dgProjection k N)) *ᵥ z) := by
          rw [hsymm, Matrix.mul_assoc]
      _ = z ⬝ᵥ (((dgProjection k N)ᵀ * globalMassMatrix k N) *ᵥ z) := by
          rw [dgProjection_mul_self, ← hsymm]
      _ = (z ᵥ* (dgProjection k N)ᵀ) ⬝ᵥ (globalMassMatrix k N *ᵥ z) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = p ⬝ᵥ (globalMassMatrix k N *ᵥ z) := by rw [Matrix.vecMul_transpose]
      _ = 0 := hpz
  by_contra hne
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_globalMassMatrix k N)).2 hne
  simp only [star_trivial] at hpos
  linarith

/-- Explicit closed-form action of the $L^2$ ($\mathcal{M}$-orthogonal) kernel projection $\Pi$
in the odd-dimension case:
$\Pi x = \frac{u_1^T \mathcal{M} x}{N} u_1$. -/
theorem dgProjection_mulVec_odd {k N : ℕ} [NeZero N] (hodd : Odd ((k + 1) * N))
    (x : Fin N × Fin (k + 1) → ℝ) :
    dgProjection k N *ᵥ x =
      ((dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ x)) / (N : ℝ)) • dgConstVec k N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set c₁ := (dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ x)) / (N : ℝ)
  set y := c₁ • dgConstVec k N
  have hy_ker : dgMatrix k N 1 *ᵥ y = 0 := by
    rw [Matrix.mulVec_smul, dgMatrix_mulVec_dgConstVec, smul_zero]
  have hPy : dgProjection k N *ᵥ y = y :=
    (dgProjection_mulVec_eq_self_iff one_ne_zero y).mpr hy_ker
  have hPz : dgProjection k N *ᵥ (x - y) = 0 := by
    refine dgProjection_mulVec_eq_zero_of_mass_orthogonal fun w hw ↦ ?_
    have hw_mem : w ∈ Submodule.span ℝ {dgConstVec k N} := by
      rw [← ker_dgMatrix_eq_span_odd hodd one_ne_zero]; exact hw
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw_mem
    simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, dgConstVec_mass_norm_sq, c₁]
    field_simp [hN_ne]
    ring
  calc dgProjection k N *ᵥ x
      = dgProjection k N *ᵥ (y + (x - y)) := by rw [add_sub_cancel]
    _ = dgProjection k N *ᵥ y + dgProjection k N *ᵥ (x - y) := Matrix.mulVec_add _ _ _
    _ = y := by rw [hPy, hPz, add_zero]

/-- Explicit closed-form action of the $L^2$ ($\mathcal{M}$-orthogonal) kernel projection $\Pi$
in the even-dimension case:
$\Pi x = \frac{u_1^T \mathcal{M} x}{N} u_1 +
\frac{(2k+1)(u_{\mathrm{Leg}}^T \mathcal{M} x)}{N} u_{\mathrm{Leg}}$. -/
theorem dgProjection_mulVec_even {k N : ℕ} [NeZero N] (heven : Even ((k + 1) * N))
    (x : Fin N × Fin (k + 1) → ℝ) :
    dgProjection k N *ᵥ x =
      ((dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ x)) / (N : ℝ)) • dgConstVec k N +
      (((2 * (k : ℝ) + 1) * (dgLegendreKernelVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ x))) / (N : ℝ)) •
        dgLegendreKernelVec k N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2k_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  set c₁ := (dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ x)) / (N : ℝ)
  set c₂ := ((2 * (k : ℝ) + 1) *
    (dgLegendreKernelVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ x))) / (N : ℝ)
  set y := c₁ • dgConstVec k N + c₂ • dgLegendreKernelVec k N
  have hy_ker : dgMatrix k N 1 *ᵥ y = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dgMatrix_mulVec_dgConstVec, dgMatrix_mulVec_dgLegendreKernelVec heven, smul_zero,
      smul_zero, add_zero]
  have hPy : dgProjection k N *ᵥ y = y :=
    (dgProjection_mulVec_eq_self_iff one_ne_zero y).mpr hy_ker
  have horth_symm : dgLegendreKernelVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ dgConstVec k N) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← globalMassMatrix_isSymm k N, Matrix.vecMul_transpose,
      dotProduct_comm]
    exact dgConstVec_mass_orthogonal_dgLegendreKernelVec heven
  have hPz : dgProjection k N *ᵥ (x - y) = 0 := by
    refine dgProjection_mulVec_eq_zero_of_mass_orthogonal fun w hw ↦ ?_
    have hw_mem : w ∈ Submodule.span ℝ {dgConstVec k N, dgLegendreKernelVec k N} := by
      rw [← ker_dgMatrix_eq_span_even heven one_ne_zero]; exact hw
    rw [Submodule.mem_span_pair] at hw_mem
    obtain ⟨α, β, rfl⟩ := hw_mem
    have h1 : dgConstVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ (x - y)) = 0 := by
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul, dgConstVec_mass_norm_sq,
        dgConstVec_mass_orthogonal_dgLegendreKernelVec heven, mul_zero, add_zero, c₁]
      rw [div_mul_cancel₀ _ hN_ne, sub_self]
    have h2 : dgLegendreKernelVec k N ⬝ᵥ (globalMassMatrix k N *ᵥ (x - y)) = 0 := by
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul, dgLegendreKernelVec_mass_norm_sq,
        horth_symm, mul_zero, zero_add, c₂]
      field_simp [hN_ne, h2k_ne]
      ring
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h1, h2, mul_zero, add_zero]
  calc dgProjection k N *ᵥ x
      = dgProjection k N *ᵥ (y + (x - y)) := by rw [add_sub_cancel]
    _ = dgProjection k N *ᵥ y + dgProjection k N *ᵥ (x - y) := Matrix.mulVec_add _ _ _
    _ = y := by rw [hPy, hPz, add_zero]

/-! ### 3. Explicit Appendix C Kernel Vectors for $k = 0, 1, 2, 3, 4, 5$ -/

private lemma shiftedLegendreRef_eval_eq_sum (k : ℕ) (s : ℝ) :
    (shiftedLegendreRef k).eval s =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k + i).choose k : ℝ)) * (1 / 2 - s) ^ i := by
  rw [shiftedLegendreRef_eval, Polynomial.legendre_eval,
    show (1 - 2 * s) / 2 = 1 / 2 - s by ring, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hnd : ((Polynomial.shiftedLegendre k).map (algebraMap ℤ ℝ)).natDegree < k + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
      Polynomial.natDegree_shiftedLegendre]
    omega
  rw [Polynomial.eval_eq_sum_range' hnd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
  push_cast
  ring

private lemma shiftedLegendreRef_zero : shiftedLegendreRef 0 = 1 := by
  apply Polynomial.funext; intro s; simp

private lemma shiftedLegendreRef_one : shiftedLegendreRef 1 = Polynomial.C 2 * Polynomial.X := by
  apply Polynomial.funext; intro s; simp

private lemma shiftedLegendreRef_two :
    shiftedLegendreRef 2 = Polynomial.C 6 * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  apply Polynomial.funext; intro s
  rw [shiftedLegendreRef_eval, Polynomial.legendre_two]; simp; ring

private lemma shiftedLegendreRef_three :
    shiftedLegendreRef 3 = Polynomial.C 20 * Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X := by
  apply Polynomial.funext; intro s
  rw [shiftedLegendreRef_eval_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  norm_num [Nat.choose]; ring

private lemma shiftedLegendreRef_four :
    shiftedLegendreRef 4 =
      Polynomial.C 70 * Polynomial.X ^ 4 - Polynomial.C 15 * Polynomial.X ^ 2 +
        Polynomial.C (3 / 8 : ℝ) := by
  apply Polynomial.funext; intro s
  rw [shiftedLegendreRef_eval_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  norm_num [Nat.choose]; ring

private lemma shiftedLegendreRef_five :
    shiftedLegendreRef 5 =
      Polynomial.C 252 * Polynomial.X ^ 5 - Polynomial.C 70 * Polynomial.X ^ 3 +
        Polynomial.C (15 / 4 : ℝ) * Polynomial.X := by
  apply Polynomial.funext; intro s
  rw [shiftedLegendreRef_eval_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  norm_num [Nat.choose]; ring

private lemma neg_one_pow_odd_mul {a n : ℕ} (ha : Odd a) :
    (-1 : ℝ) ^ (a * n) = if Even n then 1 else -1 := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]; exact (hn.mul_left a).neg_one_pow
  · simp only [hn, ↓reduceIte]; exact (ha.mul (Nat.not_even_iff_odd.mp hn)).neg_one_pow

private lemma neg_one_pow_even_mul {a n : ℕ} (ha : Even a) :
    (-1 : ℝ) ^ (a * n) = 1 :=
  (ha.mul_right n).neg_one_pow

private lemma appendixC_kernel_basis {k N : ℕ} [NeZero N] (heven : Even ((k + 1) * N))
    (u₂ : Fin N × Fin (k + 1) → ℝ) (a b : ℝ) (ha : a ≠ 0)
    (hu₂ : u₂ = a • dgLegendreKernelVec k N + b • dgConstVec k N) :
    (∀ dx : ℝ, dgMatrix k N dx *ᵥ u₂ = 0) ∧
    LinearIndependent ℝ ![dgConstVec k N, u₂] ∧
    (∀ {dx : ℝ}, dx ≠ 0 →
      LinearMap.ker (dgMatrix k N dx).mulVecLin = Submodule.span ℝ {dgConstVec k N, u₂}) := by
  have hker : ∀ dx : ℝ, dgMatrix k N dx *ᵥ u₂ = 0 := by
    intro dx
    rw [hu₂, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dgMatrix_mulVec_dgLegendreKernelVec heven, dgMatrix_mulVec_dgConstVec,
      smul_zero, smul_zero, add_zero]
  have hli : LinearIndependent ℝ ![dgConstVec k N, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 + g 1 * b) • dgConstVec k N + (g 1 * a) • dgLegendreKernelVec k N = 0 := by
      have h1 : g 0 • dgConstVec k N + g 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hg
      rw [hu₂, smul_add, smul_smul, smul_smul] at h1
      rw [add_smul]
      linear_combination h1
    have hli0 := (Fintype.linearIndependent_iff.mp
      (linearIndependent_dgConstVec_dgLegendreKernelVec heven))
      ![g 0 + g 1 * b, g 1 * a] (by simpa [Fin.sum_univ_two] using hsum)
    have hg1a : g 1 * a = 0 := by simpa using hli0 1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1a).resolve_right ha
    have hg0 : g 0 = 0 := by
      have := hli0 0
      simp only [Matrix.cons_val_zero, hg1, zero_mul, add_zero] at this
      exact this
    intro i; fin_cases i
    · exact hg0
    · exact hg1
  refine ⟨hker, hli, fun {dx} hdx ↦ ?_⟩
  rw [ker_dgMatrix_eq_span_even heven hdx]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · have hleg : dgLegendreKernelVec k N = a⁻¹ • u₂ + (-(a⁻¹ * b)) • dgConstVec k N := by
        rw [hu₂, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
        ext i; simp
      rw [hleg]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · rw [hu₂]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Appendix C (L2410) second kernel vector for $k = 0$ ($N$ even):
$u_2 = [0, 1, 0, 1, \dots, 0, 1]^T \in \mathbb{R}^N$. -/
def appendixC_u2_k0 (N : ℕ) : Fin N × Fin 1 → ℝ :=
  fun jm ↦ if Even jm.1.1 then 0 else 1

/-- Entry evaluation of `appendixC_u2_k0`. -/
@[simp]
lemma appendixC_u2_k0_apply (N : ℕ) (jm : Fin N × Fin 1) :
    appendixC_u2_k0 N jm = if Even jm.1.1 then 0 else 1 := by
  rfl

/-- Appendix C (L2411) second kernel vector for $k = 1$:
$u_2 = [0, 1, \dots, 0, 1]^T \in \mathbb{R}^{2N}$. -/
def appendixC_u2_k1 (N : ℕ) : Fin N × Fin 2 → ℝ :=
  fun jm ↦ ![0, 1] jm.2

/-- Entry evaluation of `appendixC_u2_k1`. -/
@[simp]
lemma appendixC_u2_k1_apply (N : ℕ) (jm : Fin N × Fin 2) :
    appendixC_u2_k1 N jm = ![0, 1] jm.2 := by
  rfl

/-- Appendix C (L2412) second kernel vector for $k = 2$ ($N$ even):
$u_2 = [-1/6, 0, 1, 0, 0, -1, \dots]^T \in \mathbb{R}^{3N}$. -/
def appendixC_u2_k2 (N : ℕ) : Fin N × Fin 3 → ℝ :=
  fun jm ↦ if Even jm.1.1 then ![-1 / 6, 0, 1] jm.2 else ![0, 0, -1] jm.2

/-- Entry evaluation of `appendixC_u2_k2`. -/
@[simp]
lemma appendixC_u2_k2_apply (N : ℕ) (jm : Fin N × Fin 3) :
    appendixC_u2_k2 N jm = if Even jm.1.1 then ![-1 / 6, 0, 1] jm.2 else ![0, 0, -1] jm.2 := by
  rfl

/-- Appendix C (L2413) second kernel vector for $k = 3$:
$u_2 = [0, -3/20, 0, 1, \dots]^T \in \mathbb{R}^{4N}$. -/
def appendixC_u2_k3 (N : ℕ) : Fin N × Fin 4 → ℝ :=
  fun jm ↦ ![0, -3 / 20, 0, 1] jm.2

/-- Entry evaluation of `appendixC_u2_k3`. -/
@[simp]
lemma appendixC_u2_k3_apply (N : ℕ) (jm : Fin N × Fin 4) :
    appendixC_u2_k3 N jm = ![0, -3 / 20, 0, 1] jm.2 := by
  rfl

/-- Appendix C (L2414–2415) second kernel vector for $k = 4$ ($N$ even):
$v_2 = [-3/280, 0, 3/14, 0, -1, 0, 0, -3/14, 0, 1, \dots]^T \in \mathbb{R}^{5N}$. -/
def appendixC_u2_k4 (N : ℕ) : Fin N × Fin 5 → ℝ :=
  fun jm ↦
    if Even jm.1.1 then ![-3 / 280, 0, 3 / 14, 0, -1] jm.2
    else ![0, 0, -3 / 14, 0, 1] jm.2

/-- Entry evaluation of `appendixC_u2_k4`. -/
@[simp]
lemma appendixC_u2_k4_apply (N : ℕ) (jm : Fin N × Fin 5) :
    appendixC_u2_k4 N jm =
      if Even jm.1.1 then ![-3 / 280, 0, 3 / 14, 0, -1] jm.2
      else ![0, 0, -3 / 14, 0, 1] jm.2 := by
  rfl

/-- Appendix C (L2416) second kernel vector for $k = 5$:
$u_2 = [0, 5/336, 0, -5/18, 0, 1, \dots]^T \in \mathbb{R}^{6N}$. -/
def appendixC_u2_k5 (N : ℕ) : Fin N × Fin 6 → ℝ :=
  fun jm ↦ ![0, 5 / 336, 0, -5 / 18, 0, 1] jm.2

/-- Entry evaluation of `appendixC_u2_k5`. -/
@[simp]
lemma appendixC_u2_k5_apply (N : ℕ) (jm : Fin N × Fin 6) :
    appendixC_u2_k5 N jm = ![0, 5 / 336, 0, -5 / 18, 0, 1] jm.2 := by
  rfl

private lemma appendixC_u2_k0_eq (N : ℕ) :
    appendixC_u2_k0 N =
      (-1 / 2 : ℝ) • dgLegendreKernelVec 0 N + (1 / 2 : ℝ) • dgConstVec 0 N := by
  ext ⟨j, m⟩
  fin_cases m
  simp only [appendixC_u2_k0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dgLegendreKernelVec_apply,
    dgConstVec_apply, shiftedLegendreCoeffs_apply, shiftedLegendreRef_zero,
    neg_one_pow_odd_mul (by decide : Odd (0 + 1))]
  by_cases hj : Even j.1 <;> simp [hj] <;> norm_num

private lemma appendixC_u2_k1_eq (N : ℕ) :
    appendixC_u2_k1 N =
      (1 / 2 : ℝ) • dgLegendreKernelVec 1 N + (0 : ℝ) • dgConstVec 1 N := by
  ext ⟨j, m⟩
  simp only [appendixC_u2_k1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dgLegendreKernelVec_apply,
    shiftedLegendreCoeffs_apply, shiftedLegendreRef_one,
    neg_one_pow_even_mul (by decide : Even (1 + 1)), one_mul, zero_mul, add_zero]
  fin_cases m <;> simp [Polynomial.coeff_X]

private lemma appendixC_u2_k2_eq (N : ℕ) :
    appendixC_u2_k2 N =
      (1 / 6 : ℝ) • dgLegendreKernelVec 2 N + (-1 / 12 : ℝ) • dgConstVec 2 N := by
  ext ⟨j, m⟩
  simp only [appendixC_u2_k2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dgLegendreKernelVec_apply,
    dgConstVec_apply, shiftedLegendreCoeffs_apply, shiftedLegendreRef_two,
    neg_one_pow_odd_mul (by decide : Odd (2 + 1))]
  by_cases hj : Even j.1 <;> simp only [hj, ↓reduceIte] <;>
    fin_cases m <;>
    simp [Polynomial.coeff_X_pow] <;> norm_num

private lemma appendixC_u2_k3_eq (N : ℕ) :
    appendixC_u2_k3 N =
      (1 / 20 : ℝ) • dgLegendreKernelVec 3 N + (0 : ℝ) • dgConstVec 3 N := by
  ext ⟨j, m⟩
  simp only [appendixC_u2_k3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dgLegendreKernelVec_apply,
    shiftedLegendreCoeffs_apply, shiftedLegendreRef_three,
    neg_one_pow_even_mul (by decide : Even (3 + 1)), one_mul, zero_mul, add_zero]
  fin_cases m <;>
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]

private lemma appendixC_u2_k4_eq (N : ℕ) :
    appendixC_u2_k4 N =
      (-1 / 70 : ℝ) • dgLegendreKernelVec 4 N + (-3 / 560 : ℝ) • dgConstVec 4 N := by
  ext ⟨j, m⟩
  simp only [appendixC_u2_k4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dgLegendreKernelVec_apply,
    dgConstVec_apply, shiftedLegendreCoeffs_apply, shiftedLegendreRef_four,
    neg_one_pow_odd_mul (by decide : Odd (4 + 1))]
  by_cases hj : Even j.1 <;> simp only [hj, ↓reduceIte] <;>
    fin_cases m <;>
    norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow]

private lemma appendixC_u2_k5_eq (N : ℕ) :
    appendixC_u2_k5 N =
      (1 / 252 : ℝ) • dgLegendreKernelVec 5 N + (0 : ℝ) • dgConstVec 5 N := by
  ext ⟨j, m⟩
  simp only [appendixC_u2_k5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dgLegendreKernelVec_apply,
    shiftedLegendreCoeffs_apply, shiftedLegendreRef_five,
    neg_one_pow_even_mul (by decide : Even (5 + 1)), one_mul, zero_mul, add_zero]
  fin_cases m <;>
    norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X]

/-- Appendix C ($k = 0$, $N$ even): `appendixC_u2_k0 N` belongs to $\ker(A)$. -/
theorem dgMatrix_mulVec_appendixC_u2_k0 {N : ℕ} [NeZero N] (hN : Even N) (dx : ℝ) :
    dgMatrix 0 N dx *ᵥ appendixC_u2_k0 N = 0 :=
  (appendixC_kernel_basis (k := 0) (N := N) (by simpa using hN) (appendixC_u2_k0 N)
    (-1 / 2) (1 / 2) (by norm_num) (appendixC_u2_k0_eq N)).1 dx

/-- Appendix C ($k = 0$, $N$ even): $\{u_1, u_2\}$ is linearly independent. -/
theorem linearIndependent_appendixC_k0 {N : ℕ} [NeZero N] (hN : Even N) :
    LinearIndependent ℝ ![dgConstVec 0 N, appendixC_u2_k0 N] :=
  (appendixC_kernel_basis (k := 0) (N := N) (by simpa using hN) (appendixC_u2_k0 N)
    (-1 / 2) (1 / 2) (by norm_num) (appendixC_u2_k0_eq N)).2.1

/-- Appendix C ($k = 0$, $N$ even): $\ker(A) = \mathrm{span}\{u_1, u_2\}$. -/
theorem ker_dgMatrix_eq_span_appendixC_k0 {N : ℕ} [NeZero N] (hN : Even N)
    {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix 0 N dx).mulVecLin =
      Submodule.span ℝ {dgConstVec 0 N, appendixC_u2_k0 N} :=
  (appendixC_kernel_basis (k := 0) (N := N) (by simpa using hN) (appendixC_u2_k0 N)
    (-1 / 2) (1 / 2) (by norm_num) (appendixC_u2_k0_eq N)).2.2 hdx

/-- Appendix C ($k = 1$, $N \ge 1$): `appendixC_u2_k1 N` belongs to $\ker(A)$. -/
theorem dgMatrix_mulVec_appendixC_u2_k1 (N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix 1 N dx *ᵥ appendixC_u2_k1 N = 0 :=
  (appendixC_kernel_basis (k := 1) (N := N) ((by decide : Even 2).mul_right N) (appendixC_u2_k1 N)
    (1 / 2) 0 (by norm_num) (appendixC_u2_k1_eq N)).1 dx

/-- Appendix C ($k = 1$, $N \ge 1$): $\{u_1, u_2\}$ is linearly independent. -/
theorem linearIndependent_appendixC_k1 (N : ℕ) [NeZero N] :
    LinearIndependent ℝ ![dgConstVec 1 N, appendixC_u2_k1 N] :=
  (appendixC_kernel_basis (k := 1) (N := N) ((by decide : Even 2).mul_right N) (appendixC_u2_k1 N)
    (1 / 2) 0 (by norm_num) (appendixC_u2_k1_eq N)).2.1

/-- Appendix C ($k = 1$, $N \ge 1$): $\ker(A) = \mathrm{span}\{u_1, u_2\}$. -/
theorem ker_dgMatrix_eq_span_appendixC_k1 (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix 1 N dx).mulVecLin =
      Submodule.span ℝ {dgConstVec 1 N, appendixC_u2_k1 N} :=
  (appendixC_kernel_basis (k := 1) (N := N) ((by decide : Even 2).mul_right N) (appendixC_u2_k1 N)
    (1 / 2) 0 (by norm_num) (appendixC_u2_k1_eq N)).2.2 hdx

/-- Appendix C ($k = 2$, $N$ even): `appendixC_u2_k2 N` belongs to $\ker(A)$. -/
theorem dgMatrix_mulVec_appendixC_u2_k2 {N : ℕ} [NeZero N] (hN : Even N) (dx : ℝ) :
    dgMatrix 2 N dx *ᵥ appendixC_u2_k2 N = 0 :=
  (appendixC_kernel_basis (k := 2) (N := N) (hN.mul_left 3) (appendixC_u2_k2 N)
    (1 / 6) (-1 / 12) (by norm_num) (appendixC_u2_k2_eq N)).1 dx

/-- Appendix C ($k = 2$, $N$ even): $\{u_1, u_2\}$ is linearly independent. -/
theorem linearIndependent_appendixC_k2 {N : ℕ} [NeZero N] (hN : Even N) :
    LinearIndependent ℝ ![dgConstVec 2 N, appendixC_u2_k2 N] :=
  (appendixC_kernel_basis (k := 2) (N := N) (hN.mul_left 3) (appendixC_u2_k2 N)
    (1 / 6) (-1 / 12) (by norm_num) (appendixC_u2_k2_eq N)).2.1

/-- Appendix C ($k = 2$, $N$ even): $\ker(A) = \mathrm{span}\{u_1, u_2\}$. -/
theorem ker_dgMatrix_eq_span_appendixC_k2 {N : ℕ} [NeZero N] (hN : Even N)
    {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix 2 N dx).mulVecLin =
      Submodule.span ℝ {dgConstVec 2 N, appendixC_u2_k2 N} :=
  (appendixC_kernel_basis (k := 2) (N := N) (hN.mul_left 3) (appendixC_u2_k2 N)
    (1 / 6) (-1 / 12) (by norm_num) (appendixC_u2_k2_eq N)).2.2 hdx

/-- Appendix C ($k = 3$, $N \ge 1$): `appendixC_u2_k3 N` belongs to $\ker(A)$. -/
theorem dgMatrix_mulVec_appendixC_u2_k3 (N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix 3 N dx *ᵥ appendixC_u2_k3 N = 0 :=
  (appendixC_kernel_basis (k := 3) (N := N) ((by decide : Even 4).mul_right N) (appendixC_u2_k3 N)
    (1 / 20) 0 (by norm_num) (appendixC_u2_k3_eq N)).1 dx

/-- Appendix C ($k = 3$, $N \ge 1$): $\{u_1, u_2\}$ is linearly independent. -/
theorem linearIndependent_appendixC_k3 (N : ℕ) [NeZero N] :
    LinearIndependent ℝ ![dgConstVec 3 N, appendixC_u2_k3 N] :=
  (appendixC_kernel_basis (k := 3) (N := N) ((by decide : Even 4).mul_right N) (appendixC_u2_k3 N)
    (1 / 20) 0 (by norm_num) (appendixC_u2_k3_eq N)).2.1

/-- Appendix C ($k = 3$, $N \ge 1$): $\ker(A) = \mathrm{span}\{u_1, u_2\}$. -/
theorem ker_dgMatrix_eq_span_appendixC_k3 (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix 3 N dx).mulVecLin =
      Submodule.span ℝ {dgConstVec 3 N, appendixC_u2_k3 N} :=
  (appendixC_kernel_basis (k := 3) (N := N) ((by decide : Even 4).mul_right N) (appendixC_u2_k3 N)
    (1 / 20) 0 (by norm_num) (appendixC_u2_k3_eq N)).2.2 hdx

/-- Appendix C ($k = 4$, $N$ even): `appendixC_u2_k4 N` belongs to $\ker(A)$. -/
theorem dgMatrix_mulVec_appendixC_u2_k4 {N : ℕ} [NeZero N] (hN : Even N) (dx : ℝ) :
    dgMatrix 4 N dx *ᵥ appendixC_u2_k4 N = 0 :=
  (appendixC_kernel_basis (k := 4) (N := N) (hN.mul_left 5) (appendixC_u2_k4 N)
    (-1 / 70) (-3 / 560) (by norm_num) (appendixC_u2_k4_eq N)).1 dx

/-- Appendix C ($k = 4$, $N$ even): $\{u_1, v_2\}$ is linearly independent. -/
theorem linearIndependent_appendixC_k4 {N : ℕ} [NeZero N] (hN : Even N) :
    LinearIndependent ℝ ![dgConstVec 4 N, appendixC_u2_k4 N] :=
  (appendixC_kernel_basis (k := 4) (N := N) (hN.mul_left 5) (appendixC_u2_k4 N)
    (-1 / 70) (-3 / 560) (by norm_num) (appendixC_u2_k4_eq N)).2.1

/-- Appendix C ($k = 4$, $N$ even): $\ker(A) = \mathrm{span}\{u_1, v_2\}$. -/
theorem ker_dgMatrix_eq_span_appendixC_k4 {N : ℕ} [NeZero N] (hN : Even N)
    {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix 4 N dx).mulVecLin =
      Submodule.span ℝ {dgConstVec 4 N, appendixC_u2_k4 N} :=
  (appendixC_kernel_basis (k := 4) (N := N) (hN.mul_left 5) (appendixC_u2_k4 N)
    (-1 / 70) (-3 / 560) (by norm_num) (appendixC_u2_k4_eq N)).2.2 hdx

/-- Appendix C ($k = 5$, $N \ge 1$): `appendixC_u2_k5 N` belongs to $\ker(A)$. -/
theorem dgMatrix_mulVec_appendixC_u2_k5 (N : ℕ) [NeZero N] (dx : ℝ) :
    dgMatrix 5 N dx *ᵥ appendixC_u2_k5 N = 0 :=
  (appendixC_kernel_basis (k := 5) (N := N) ((by decide : Even 6).mul_right N) (appendixC_u2_k5 N)
    (1 / 252) 0 (by norm_num) (appendixC_u2_k5_eq N)).1 dx

/-- Appendix C ($k = 5$, $N \ge 1$): $\{u_1, u_2\}$ is linearly independent. -/
theorem linearIndependent_appendixC_k5 (N : ℕ) [NeZero N] :
    LinearIndependent ℝ ![dgConstVec 5 N, appendixC_u2_k5 N] :=
  (appendixC_kernel_basis (k := 5) (N := N) ((by decide : Even 6).mul_right N) (appendixC_u2_k5 N)
    (1 / 252) 0 (by norm_num) (appendixC_u2_k5_eq N)).2.1

/-- Appendix C ($k = 5$, $N \ge 1$): $\ker(A) = \mathrm{span}\{u_1, u_2\}$. -/
theorem ker_dgMatrix_eq_span_appendixC_k5 (N : ℕ) [NeZero N] {dx : ℝ} (hdx : dx ≠ 0) :
    LinearMap.ker (dgMatrix 5 N dx).mulVecLin =
      Submodule.span ℝ {dgConstVec 5 N, appendixC_u2_k5 N} :=
  (appendixC_kernel_basis (k := 5) (N := N) ((by decide : Even 6).mul_right N) (appendixC_u2_k5 N)
    (1 / 252) 0 (by norm_num) (appendixC_u2_k5_eq N)).2.2 hdx

end

end

end Papers.arxiv_2307_15899
