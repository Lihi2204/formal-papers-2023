module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17308.PowerSeries
public import Papers.arxiv_2303_17308.ReducedResolvent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Asymptotic Expansion of the Slow Invariant Manifold and Slow Dynamics

Perturbation series $(\mathbf{S}_d^{(n)})_{n \ge 0}$ and $(F^{(n)})_{n \ge 0}$, Hermiticity and
biorthogonality, Catalan-majorant bounds, real-analytic slow basis $\mathbf{S}_d(\epsilon)$ and
slow generator $F(\epsilon)$, exact invariance, slow subspace $\mathcal{D}_\epsilon$, reduced
propagator intertwining, recurrence/coordinate uniqueness, and the slow-manifold theorem.

## Main declarations

- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowBasisCoeff` and `slowGenCoeff`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowBasisCoeff_invariance_order`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowBasisCoeff_slowGenCoeff_unique`
- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowGrowthM`, `slowGrowthK`, `slowGenGrowthM`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowBasis` and `slowGen`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.lEps_slowBasis`
- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowEmbed`, `slowSubspace`, `slowPropagator`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.superopExp_lEps_slowEmbed`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.lemma_slowdyn`

## Source correspondence & errata

Cites Section 3 (`\label{sec:slowManifold}`, lines 222–330) of
`main.tex` (`arXiv:2303.17308v2`), including `\eqref{eq:InvCond}`,
`\eqref{eq:F1}`, `\eqref{eq:S1}`, `\eqref{eq:Fn}`, `\eqref{eq:Sn}`, `\eqref{eq:dynX}`, and Lemma 1
(`\label{lem:slowdyn}`). No errata.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_17308

open scoped Matrix ComplexOrder

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

section PrivateHelpers

private lemma isHermitian_ofReal_smul {n : Type*} {r : ℝ} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA.eq]
private lemma isHermitian_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).eq
private def conjTransposeCLM (n : Type*) [Fintype n] : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by ext; simp [Complex.real_smul] }
private def traceLeftMulCLM {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (A * X).trace, map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        change (A * ((r : ℂ) • X)).trace = (r : ℂ) * (A * X).trace
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [hf a (Finset.mem_insert_self a s),
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma frobenius_norm_real_le_sum {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ≤ ∑ i : m, ∑ j : n, ‖M i j‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have h1 : (∑ i : m, ∑ j : n, ‖M i j‖ ^ (2 : ℝ)) = ∑ p : m × n, ‖M p.1 p.2‖ ^ 2 := by
    simp_rw [Fintype.sum_prod_type, Real.rpow_two]
  rw [h1, ← Fintype.sum_prod_type (fun p : m × n ↦ ‖M p.1 p.2‖)]
  exact (Real.sqrt_le_sqrt (sum_sq_le_sq_sum_of_nonneg _ fun _ _ ↦ norm_nonneg _)).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
end PrivateHelpers

namespace HermitianQuasiBasis

variable {G : TwoScaleGKSL} (B : HermitianQuasiBasis G)

/-! ### Recursive slow-basis and slow-generator perturbation coefficients -/

/-- Recursive perturbation coefficients $\mathbf{S}_d^{(n)} \in M_n(\mathbb{C})$ of the slow
invariant subspace basis, starting from $\mathbf{S}_d^{(0)} = \mathbf{S}_d$. -/
def slowBasisCoeff : ℕ → Fin B.dBar → Matrix G.n G.n ℂ
  | 0, d => B.S d
  | m + 1, d => G.r0Bar (G.l1 (slowBasisCoeff m d) -
      ∑ d'' : Fin B.dBar, ∑ r ∈ (Finset.Icc 1 m).attach,
        (((B.J d'' * G.l1 (slowBasisCoeff (r.1 - 1) d)).trace).re : ℂ) •
          slowBasisCoeff (m + 1 - r.1) d'')
  termination_by n _ => n
  decreasing_by
    · omega
    · have := (Finset.mem_Icc.mp r.2).2; omega
    · have := (Finset.mem_Icc.mp r.2).1; omega

@[simp] theorem slowBasisCoeff_zero (d : Fin B.dBar) : B.slowBasisCoeff 0 d = B.S d := by
  simp [slowBasisCoeff]

theorem slowBasisCoeff_succ (m : ℕ) (d : Fin B.dBar) :
    B.slowBasisCoeff (m + 1) d = G.r0Bar (G.l1 (B.slowBasisCoeff m d) -
      ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 m,
        (((B.J d'' * G.l1 (B.slowBasisCoeff (r - 1) d)).trace).re : ℂ) •
          B.slowBasisCoeff (m + 1 - r) d'') := by
  conv_lhs => rw [slowBasisCoeff]
  exact congrArg G.r0Bar (congrArg _ (Finset.sum_congr rfl fun d'' _ ↦
    Finset.sum_attach (Finset.Icc 1 m) fun r ↦
      (((B.J d'' * G.l1 (B.slowBasisCoeff (r - 1) d)).trace).re : ℂ) •
        B.slowBasisCoeff (m + 1 - r) d''))

/-- Recursive real matrix coefficients $F^{(n)} \in M_{\bar{d}}(\mathbb{R})$ of the reduced slow
generator, with $F^{(0)} = 0$ and
$F^{(m+1)}_{d', d} = \mathrm{Re}\,\mathrm{Tr}(\mathbf{J}_{d'}\mathcal{L}_1(\mathbf{S}_d^{(m)}))$. -/
def slowGenCoeff : ℕ → Matrix (Fin B.dBar) (Fin B.dBar) ℝ
  | 0 => 0
  | m + 1 => Matrix.of fun d' d ↦ ((B.J d' * G.l1 (B.slowBasisCoeff m d)).trace).re

@[simp] theorem slowGenCoeff_zero : B.slowGenCoeff 0 = 0 := by rfl
@[simp] theorem slowGenCoeff_succ_apply (m : ℕ) (d' d : Fin B.dBar) :
    B.slowGenCoeff (m + 1) d' d = ((B.J d' * G.l1 (B.slowBasisCoeff m d)).trace).re := by rfl

/-- Every slow-basis perturbation coefficient $\mathbf{S}_d^{(n)}$ is Hermitian. -/
theorem isHermitian_slowBasisCoeff (n : ℕ) (d : Fin B.dBar) :
    (B.slowBasisCoeff n d).IsHermitian := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rcases n with _ | m
    · simpa using B.isHermitian d
    · rw [B.slowBasisCoeff_succ m d]
      refine G.isHermitian_r0Bar ((G.isHermitian_l1 (ih m (Nat.lt_succ_self m) d)).sub ?_)
      refine isHermitian_sum _ _ fun d'' _ ↦ isHermitian_sum _ _ fun r hr ↦ ?_
      have := (Finset.mem_Icc.mp hr).1
      exact isHermitian_ofReal_smul (ih (m + 1 - r) (by omega) d'')

/-- The complex trace $\mathrm{Tr}(\mathbf{J}_{d'} \mathcal{L}_1(\mathbf{S}_d^{(m)}))$ is real and
equals $F^{(m+1)}_{d', d}$. -/
theorem slowGenCoeff_succ_coe (m : ℕ) (d' d : Fin B.dBar) :
    ((B.slowGenCoeff (m + 1) d' d : ℝ) : ℂ) = (B.J d' * G.l1 (B.slowBasisCoeff m d)).trace := by
  have him := trace_mul_im_eq_zero_of_isHermitian (B.isHermitian_J d')
    (G.isHermitian_l1 (B.isHermitian_slowBasisCoeff m d))
  exact Complex.ext (by simp) (by simp [him])

theorem slowGenCoeff_eq_trace_of_pos {n : ℕ} (hn : 0 < n) (d' d : Fin B.dBar) :
    ((B.slowGenCoeff n d' d : ℝ) : ℂ) = (B.J d' * G.l1 (B.slowBasisCoeff (n - 1) d)).trace := by
  rcases n with _ | m; · cases hn
  simpa using B.slowGenCoeff_succ_coe m d' d
theorem slowGenCoeff_one_coe (d' d : Fin B.dBar) :
    ((B.slowGenCoeff 1 d' d : ℝ) : ℂ) = (B.J d' * G.l1 (B.S d)).trace := by
  simpa using B.slowGenCoeff_succ_coe 0 d' d
theorem slowBasisCoeff_one (d : Fin B.dBar) : B.slowBasisCoeff 1 d = G.r0Bar (G.l1 (B.S d)) := by
  simpa using B.slowBasisCoeff_succ 0 d

/-- Exact recursive formula for $\mathbf{S}_d^{(n)}$ ($n \ge 1$) summing $r$ from $1$ to $n$. -/
theorem slowBasisCoeff_eq_of_pos {n : ℕ} (hn : 0 < n) (d : Fin B.dBar) :
    B.slowBasisCoeff n d = G.r0Bar (G.l1 (B.slowBasisCoeff (n - 1) d) -
      ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 n,
        (B.slowGenCoeff r d'' d : ℂ) • B.slowBasisCoeff (n - r) d'') := by
  rcases n with _ | m; · cases hn
  rw [B.slowBasisCoeff_succ m d, Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hinner : ∀ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 (m + 1),
      (B.slowGenCoeff r d'' d : ℂ) • B.slowBasisCoeff (m + 1 - r) d'' =
      (B.slowGenCoeff (m + 1) d'' d : ℂ) • B.S d'' + ∑ r ∈ Finset.Icc 1 m,
        (((B.J d'' * G.l1 (B.slowBasisCoeff (r - 1) d)).trace).re : ℂ) •
          B.slowBasisCoeff (m + 1 - r) d'' := fun d'' ↦ by
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, B.slowBasisCoeff_zero]
    refine congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
    have hr1 : r = (r - 1) + 1 := by have := (Finset.mem_Icc.mp hr).1; omega
    conv_lhs => arg 1; arg 1; rw [hr1]
    rfl
  simp_rw [hinner, Finset.sum_add_distrib, ← sub_sub, map_sub, map_sum, map_smul, B.r0Bar_S,
    smul_zero, Finset.sum_const_zero, sub_zero]

theorem trace_J_mul_slowBasisCoeff_of_pos {n : ℕ} (hn : 0 < n) (d' d : Fin B.dBar) :
    (B.J d' * B.slowBasisCoeff n d).trace = 0 := by
  rcases n with _ | m; · cases hn
  rw [B.slowBasisCoeff_succ m d, B.trace_J_mul_r0Bar]
theorem k0Bar_slowBasisCoeff_of_pos {n : ℕ} (hn : 0 < n) (d : Fin B.dBar) :
    G.k0Bar (B.slowBasisCoeff n d) = 0 := by
  rcases n with _ | m; · cases hn
  rw [B.slowBasisCoeff_succ m d, G.k0Bar_r0Bar]
theorem trace_J_mul_l0 (d : Fin B.dBar) (W : Matrix G.n G.n ℂ) : (B.J d * G.l0 W).trace = 0 := by
  rw [← (B.isHermitian_J d).eq, ← trace_conjTranspose_mul_frobeniusAdjoint,
    ← TwoScaleGKSL.l0Adj_def, B.l0Adj_J, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.trace_zero]

/-- Order-$n$ invariance identity ($n \ge 1$):
$\sum_{d''=1}^{\bar{d}} \sum_{r=1}^n F^{(r)}_{d'', d} \mathbf{S}_{d''}^{(n-r)} =
\mathcal{L}_0(\mathbf{S}_d^{(n)}) + \mathcal{L}_1(\mathbf{S}_d^{(n-1)})$. -/
theorem slowBasisCoeff_invariance_order {n : ℕ} (hn : 0 < n) (d : Fin B.dBar) :
    ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 n,
        (B.slowGenCoeff r d'' d : ℂ) • B.slowBasisCoeff (n - r) d'' =
      G.l0 (B.slowBasisCoeff n d) + G.l1 (B.slowBasisCoeff (n - 1) d) := by
  set Ssum := ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 n,
    (B.slowGenCoeff r d'' d : ℂ) • B.slowBasisCoeff (n - r) d''
  have hkS : G.k0Bar Ssum = G.k0Bar (G.l1 (B.slowBasisCoeff (n - 1) d)) := by
    simp only [Ssum, map_sum, map_smul, B.k0Bar_eq_sum (G.l1 (B.slowBasisCoeff (n - 1) d))]
    refine Finset.sum_congr rfl fun d'' _ ↦ (Finset.sum_eq_single n (fun r hr _ ↦ ?_) ?_).trans ?_
    · have := (Finset.mem_Icc.mp hr).2
      simp [B.k0Bar_slowBasisCoeff_of_pos (by omega : 0 < n - r) d'']
    · exact fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    · simp [B.k0Bar_S, B.slowGenCoeff_eq_trace_of_pos hn d'' d]
  rw [B.slowBasisCoeff_eq_of_pos hn d, G.l0_r0Bar, map_sub, hkS, sub_self, zero_sub, neg_sub,
    sub_add_cancel]

private lemma slowBasisCoeff_invariance_range (n : ℕ) (d : Fin B.dBar) :
    ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.range (n + 1),
        (B.slowGenCoeff r d'' d : ℂ) • B.slowBasisCoeff (n - r) d'' =
      G.l0 (B.slowBasisCoeff n d) + (if n = 0 then 0 else G.l1 (B.slowBasisCoeff (n - 1) d)) := by
  rcases n with _ | m; · simp
  have hrange : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  refine (Finset.sum_congr rfl fun d'' _ ↦ ?_).trans
    (by simpa [Nat.add_sub_cancel] using B.slowBasisCoeff_invariance_order (Nat.succ_pos m) d)
  rw [hrange, Finset.sum_insert (by simp), B.slowGenCoeff_zero]; simp

/-- **Formal Recurrence Uniqueness**: any pair of coefficient sequences $(S', F')$ initialized by
$S'^{(0)} = \mathbf{S}$ and $F'^{(0)} = 0$, satisfying $\mathrm{Tr}(\mathbf{J}_{d'} S'^{(n)}_d) =
0$ and the order-$n$ invariance identity for all $n \ge 1$, equals
`(B.slowBasisCoeff, B.slowGenCoeff)`. -/
theorem slowBasisCoeff_slowGenCoeff_unique
    {S' : ℕ → Fin B.dBar → Matrix G.n G.n ℂ} {F' : ℕ → Matrix (Fin B.dBar) (Fin B.dBar) ℝ}
    (hS0 : S' 0 = B.S) (hF0 : F' 0 = 0)
    (htr : ∀ {n : ℕ}, 0 < n → ∀ d' d : Fin B.dBar, (B.J d' * S' n d).trace = 0)
    (hinv : ∀ {n : ℕ}, 0 < n → ∀ d : Fin B.dBar,
      ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 n, (F' r d'' d : ℂ) • S' (n - r) d'' =
        G.l0 (S' n d) + G.l1 (S' (n - 1) d)) :
    S' = B.slowBasisCoeff ∧ F' = B.slowGenCoeff := by
  have hmain : ∀ n : ℕ, S' n = B.slowBasisCoeff n ∧ F' n = B.slowGenCoeff n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · exact ⟨by ext d i j; simp [hS0], by rw [hF0, B.slowGenCoeff_zero]⟩
      · have hn : 0 < m + 1 := Nat.succ_pos m
        have hF_eq : F' (m + 1) = B.slowGenCoeff (m + 1) := by
          ext d' d; apply Complex.ofReal_injective
          have htr_lhs : (B.J d' * ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 (m + 1),
              (F' r d'' d : ℂ) • S' (m + 1 - r) d'').trace = (F' (m + 1) d' d : ℂ) := by
            simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
            have hinner : ∀ d'' : Fin B.dBar, (∑ r ∈ Finset.Icc 1 (m + 1),
                (F' r d'' d : ℂ) • (B.J d' * S' (m + 1 - r) d'').trace) =
                (F' (m + 1) d'' d : ℂ) • (if d' = d'' then (1 : ℂ) else 0) := fun d'' ↦ by
              refine (Finset.sum_eq_single (m + 1) (fun r hr _ ↦ ?_) ?_).trans ?_
              · have := (Finset.mem_Icc.mp hr).2; simp [htr (by omega : 0 < m + 1 - r) d' d'']
              · exact fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
              · simp [hS0, B.trace_J_mul_S]
            simp_rw [hinner]; simp
          rw [← htr_lhs, hinv hn d, Nat.add_sub_cancel, Matrix.mul_add, Matrix.trace_add,
            B.trace_J_mul_l0, zero_add, (ih m (Nat.lt_succ_self m)).1, B.slowGenCoeff_succ_coe]
        refine ⟨funext fun d ↦ ?_, hF_eq⟩
        have hsum_eq : (∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 (m + 1),
              (F' r d'' d : ℂ) • S' (m + 1 - r) d'') =
            ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 (m + 1),
              (B.slowGenCoeff r d'' d : ℂ) • B.slowBasisCoeff (m + 1 - r) d'' :=
          Finset.sum_congr rfl fun d'' _ ↦ Finset.sum_congr rfl fun r hr ↦ by
            have := (Finset.mem_Icc.mp hr).1; have hr2 := (Finset.mem_Icc.mp hr).2
            rw [(eq_or_lt_of_le hr2).elim (fun h ↦ h ▸ hF_eq) (fun h ↦ (ih r h).2),
              (ih (m + 1 - r) (by omega)).1]
        have hl0_eq : G.l0 (S' (m + 1) d) = G.l0 (B.slowBasisCoeff (m + 1) d) := by
          have h1 := hinv hn d; have h2 := B.slowBasisCoeff_invariance_order hn d
          simp only [Nat.add_sub_cancel, (ih m (Nat.lt_succ_self m)).1] at h1 h2
          rw [hsum_eq, h2] at h1; exact add_right_cancel h1.symm
        have hrhs := (B.slowBasisCoeff_eq_of_pos hn d).symm
        rw [Nat.add_sub_cancel] at hrhs
        refine (B.r0Bar_unique (W := G.l1 (B.slowBasisCoeff m d) -
          ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 (m + 1),
            (B.slowGenCoeff r d'' d : ℂ) • B.slowBasisCoeff (m + 1 - r) d'') ?_
          (fun d' ↦ htr hn d' d)).trans hrhs
        rw [hl0_eq, ← hrhs, G.l0_r0Bar]
  exact ⟨funext fun n ↦ (hmain n).1, funext fun n ↦ (hmain n).2⟩

/-! ### Geometric coefficient bounds, convergence radius, and real analyticity -/

private lemma norm_slowGenCoeff_succ_apply_le (m : ℕ) (d' d : Fin B.dBar) :
    ‖B.slowGenCoeff (m + 1) d' d‖ ≤ ‖B.J d'‖ * G.l1Norm * ‖B.slowBasisCoeff m d‖ := by
  rw [B.slowGenCoeff_succ_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((B.norm_trace_J_mul_le d' _).trans
    ((mul_le_mul_of_nonneg_left (G.norm_l1_apply_le _) (norm_nonneg _)).trans_eq (by ring)))

private lemma exists_slowGrowth_bound :
    ∃ M > 0, ∃ K > 0, ∀ n, (∑ d : Fin B.dBar, ‖B.slowBasisCoeff n d‖) ≤ M * K ^ n := by
  let a : ℕ → ℝ := fun n ↦ ∑ d : Fin B.dBar, ‖B.slowBasisCoeff n d‖
  have ha0 : ∀ n, 0 ≤ a n := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let Jsum : ℝ := ∑ d' : Fin B.dBar, ‖B.J d'‖
  have hJsum : 0 ≤ Jsum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine catalan_quadratic_bound ha0 (mul_nonneg G.r0BarBound_pos.le G.l1Norm_nonneg)
    (mul_nonneg (mul_nonneg G.r0BarBound_pos.le hJsum) G.l1Norm_nonneg) fun m ↦ ?_
  have hpt : ∀ d : Fin B.dBar, ‖B.slowBasisCoeff (m + 1) d‖ ≤
      (G.r0BarBound * G.l1Norm) * ‖B.slowBasisCoeff m d‖ +
      (G.r0BarBound * Jsum * G.l1Norm) *
        ∑ k ∈ Finset.range (m + 1), ‖B.slowBasisCoeff k d‖ * a (m - k) := fun d ↦ by
    rw [B.slowBasisCoeff_succ m d]
    set Q := ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 m,
      (((B.J d'' * G.l1 (B.slowBasisCoeff (r - 1) d)).trace).re : ℂ) •
        B.slowBasisCoeff (m + 1 - r) d''
    have hquad : ‖Q‖ ≤
        Jsum * G.l1Norm * ∑ k ∈ Finset.range (m + 1), ‖B.slowBasisCoeff k d‖ * a (m - k) := by
      dsimp only [Q]; rw [Finset.sum_comm]
      have h1 : ‖∑ r ∈ Finset.Icc 1 m, ∑ d'' : Fin B.dBar,
            (((B.J d'' * G.l1 (B.slowBasisCoeff (r - 1) d)).trace).re : ℂ) •
              B.slowBasisCoeff (m + 1 - r) d''‖ ≤
          ∑ r ∈ Finset.Icc 1 m,
            Jsum * G.l1Norm * (‖B.slowBasisCoeff (r - 1) d‖ * a (m - (r - 1))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ (norm_sum_le _ _).trans ?_)
        have := (Finset.mem_Icc.mp hr).1
        have h2 : ∑ d'' : Fin B.dBar,
              ‖(((B.J d'' * G.l1 (B.slowBasisCoeff (r - 1) d)).trace).re : ℂ) •
                B.slowBasisCoeff (m + 1 - r) d''‖ ≤
            ∑ d'' : Fin B.dBar, (Jsum * G.l1Norm * ‖B.slowBasisCoeff (r - 1) d‖) *
              ‖B.slowBasisCoeff (m - (r - 1)) d''‖ := Finset.sum_le_sum fun d'' _ ↦ by
          rw [norm_smul, Complex.norm_real, show m + 1 - r = m - (r - 1) by omega]
          have hJ : ‖B.J d''‖ ≤ Jsum :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ d'')
          have hgen := B.norm_slowGenCoeff_succ_apply_le (r - 1) d'' d
          rw [B.slowGenCoeff_succ_apply] at hgen
          exact mul_le_mul_of_nonneg_right (hgen.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hJ G.l1Norm_nonneg) (norm_nonneg _))) (norm_nonneg _)
        exact h2.trans_eq (by rw [← Finset.mul_sum]; ring)
      rw [← Finset.mul_sum] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_injOn (fun r ↦ r - 1)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ by
          dsimp only at heq
          have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega)
        (Finset.image_subset_iff.mpr fun r hr ↦ by
          have := (Finset.mem_Icc.mp hr).2; exact Finset.mem_range.mpr (by omega))
        (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (ha0 _)))
        (mul_nonneg hJsum G.l1Norm_nonneg))
    nlinarith [G.norm_r0Bar_le (G.l1 (B.slowBasisCoeff m d) - Q),
      norm_sub_le (G.l1 (B.slowBasisCoeff m d)) Q, G.norm_l1_apply_le (B.slowBasisCoeff m d),
      G.r0BarBound_pos.le]
  refine (Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦ hpt d).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm))

/-- Geometric prefactor $M > 0$ bounding the Frobenius norms of $\mathbf{S}_d^{(n)}$. -/
def slowGrowthM : ℝ := Classical.choose B.exists_slowGrowth_bound
theorem slowGrowthM_pos : 0 < B.slowGrowthM := (Classical.choose_spec B.exists_slowGrowth_bound).1
/-- Geometric growth rate $K > 0$ bounding $\mathbf{S}_d^{(n)}$ and $F^{(n)}$. -/
def slowGrowthK : ℝ := Classical.choose (Classical.choose_spec B.exists_slowGrowth_bound).2
theorem slowGrowthK_pos : 0 < B.slowGrowthK :=
  (Classical.choose_spec (Classical.choose_spec B.exists_slowGrowth_bound).2).1
private lemma sum_norm_slowBasisCoeff_le (n : ℕ) :
    ∑ d : Fin B.dBar, ‖B.slowBasisCoeff n d‖ ≤ B.slowGrowthM * B.slowGrowthK ^ n :=
  (Classical.choose_spec (Classical.choose_spec B.exists_slowGrowth_bound).2).2 n
theorem norm_slowBasisCoeff_le (n : ℕ) (d : Fin B.dBar) :
    ‖B.slowBasisCoeff n d‖ ≤ B.slowGrowthM * B.slowGrowthK ^ n :=
  (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ d)).trans
    (B.sum_norm_slowBasisCoeff_le n)
/-- Geometric prefactor $M_F > 0$ bounding the Frobenius norms of $F^{(n)}$. -/
def slowGenGrowthM : ℝ :=
  ((∑ d' : Fin B.dBar, ‖B.J d'‖) * G.l1Norm * B.slowGrowthM) / B.slowGrowthK + 1
theorem slowGenGrowthM_pos : 0 < B.slowGenGrowthM := by
  rw [slowGenGrowthM]
  have : 0 ≤ ∑ d' : Fin B.dBar, ‖B.J d'‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have := G.l1Norm_nonneg; have := B.slowGrowthM_pos.le; have := B.slowGrowthK_pos; positivity
theorem norm_slowGenCoeff_le (n : ℕ) :
    ‖B.slowGenCoeff n‖ ≤ B.slowGenGrowthM * B.slowGrowthK ^ n := by
  have hK := B.slowGrowthK_pos
  rcases n with _ | m; · simpa using B.slowGenGrowthM_pos.le
  let Jsum := ∑ d' : Fin B.dBar, ‖B.J d'‖
  have hJ : 0 ≤ Jsum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2 : ∑ d' : Fin B.dBar, ∑ d : Fin B.dBar, ‖B.slowGenCoeff (m + 1) d' d‖ ≤
      Jsum * G.l1Norm * ∑ d : Fin B.dBar, ‖B.slowBasisCoeff m d‖ := by
    refine (Finset.sum_le_sum fun d' _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul])
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ ↦ B.norm_slowGenCoeff_succ_apply_le m d' d
  have hM : (Jsum * G.l1Norm * B.slowGrowthM) / B.slowGrowthK ≤ B.slowGenGrowthM := by
    rw [slowGenGrowthM]; linarith
  refine (frobenius_norm_real_le_sum _).trans (h2.trans ?_)
  calc Jsum * G.l1Norm * ∑ d : Fin B.dBar, ‖B.slowBasisCoeff m d‖
      ≤ Jsum * G.l1Norm * (B.slowGrowthM * B.slowGrowthK ^ m) :=
        mul_le_mul_of_nonneg_left (B.sum_norm_slowBasisCoeff_le m) (mul_nonneg hJ G.l1Norm_nonneg)
    _ = ((Jsum * G.l1Norm * B.slowGrowthM) / B.slowGrowthK) * B.slowGrowthK ^ (m + 1) := by
        rw [pow_succ]; field_simp [hK.ne']
    _ ≤ B.slowGenGrowthM * B.slowGrowthK ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hM (pow_nonneg hK.le _)

/-- Perturbed slow-basis operator $\mathbf{S}_d(\epsilon) :=
\sum_{n=0}^\infty \epsilon^n \mathbf{S}_d^{(n)}$. -/
def slowBasis (ε : ℝ) (d : Fin B.dBar) : Matrix G.n G.n ℂ := ∑' n, (ε ^ n) • B.slowBasisCoeff n d
theorem slowBasis_def (ε : ℝ) (d : Fin B.dBar) :
    B.slowBasis ε d = ∑' n : ℕ, (ε ^ n) • B.slowBasisCoeff n d := by rfl
/-- Reduced slow-generator matrix $F(\epsilon) := \sum_{n=0}^\infty \epsilon^n F^{(n)}$. -/
def slowGen (ε : ℝ) : Matrix (Fin B.dBar) (Fin B.dBar) ℝ := ∑' n, (ε ^ n) • B.slowGenCoeff n
theorem slowGen_def (ε : ℝ) : B.slowGen ε = ∑' n : ℕ, (ε ^ n) • B.slowGenCoeff n := by rfl
theorem slowGen_eq_tsum_succ (ε : ℝ) :
    B.slowGen ε = ∑' n : ℕ, (ε ^ (n + 1)) • B.slowGenCoeff (n + 1) := by
  rw [slowGen_def]
  by_cases hsum : Summable (fun n : ℕ ↦ (ε ^ n) • B.slowGenCoeff n)
  · rw [hsum.tsum_eq_zero_add]; simp
  · rw [tsum_eq_zero_of_not_summable hsum,
      tsum_eq_zero_of_not_summable fun h ↦ hsum ((summable_nat_add_iff 1).mp h)]
theorem summable_norm_slowBasis {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d : Fin B.dBar) :
    Summable (fun n : ℕ ↦ ‖(ε ^ n) • B.slowBasisCoeff n d‖) :=
  summable_norm_pow_smul_of_bound B.slowGrowthK_pos (fun n ↦ B.norm_slowBasisCoeff_le n d) hε
theorem summable_slowBasis {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d : Fin B.dBar) :
    Summable (fun n : ℕ ↦ (ε ^ n) • B.slowBasisCoeff n d) :=
  (B.summable_norm_slowBasis hε d).of_norm
theorem summable_norm_slowGen {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) :
    Summable (fun n : ℕ ↦ ‖(ε ^ n) • B.slowGenCoeff n‖) :=
  summable_norm_pow_smul_of_bound B.slowGrowthK_pos B.norm_slowGenCoeff_le hε
theorem summable_slowGen {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) :
    Summable (fun n : ℕ ↦ (ε ^ n) • B.slowGenCoeff n) := (B.summable_norm_slowGen hε).of_norm
theorem slowGen_apply {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d' d : Fin B.dBar) :
    B.slowGen ε d' d = ∑' n : ℕ, (ε ^ n) * B.slowGenCoeff n d' d :=
  (matrixEntryCLM d' d).map_tsum (B.summable_slowGen hε)
theorem analyticAt_slowBasis {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d : Fin B.dBar) :
    AnalyticAt ℝ (fun x ↦ B.slowBasis x d) ε :=
  analyticAt_tsum_pow_smul_of_bound B.slowGrowthK_pos (fun n ↦ B.norm_slowBasisCoeff_le n d) hε
theorem analyticAt_slowGen {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) : AnalyticAt ℝ B.slowGen ε :=
  analyticAt_tsum_pow_smul_of_bound B.slowGrowthK_pos B.norm_slowGenCoeff_le hε
@[simp] theorem slowBasis_zero (d : Fin B.dBar) : B.slowBasis 0 d = B.S d := by
  rw [slowBasis_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
@[simp] theorem slowGen_zero : B.slowGen 0 = 0 := by
  rw [slowGen_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
theorem isHermitian_slowBasis (ε : ℝ) (d : Fin B.dBar) : (B.slowBasis ε d).IsHermitian := by
  rw [Matrix.IsHermitian, slowBasis_def]
  by_cases hsum : Summable (fun n : ℕ ↦ (ε ^ n) • B.slowBasisCoeff n d)
  · refine ((conjTransposeCLM G.n).map_tsum hsum).trans (tsum_congr fun n ↦ ?_)
    change (((ε ^ n : ℝ) : ℂ) • B.slowBasisCoeff n d)ᴴ = ((ε ^ n : ℝ) : ℂ) • B.slowBasisCoeff n d
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      (B.isHermitian_slowBasisCoeff n d).eq]
  · rw [tsum_eq_zero_of_not_summable hsum, Matrix.conjTranspose_zero]
@[simp] theorem trace_J_mul_slowBasis {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d' d : Fin B.dBar) :
    (B.J d' * B.slowBasis ε d).trace = if d' = d then 1 else 0 := by
  refine ((traceLeftMulCLM (B.J d')).map_tsum (B.summable_slowBasis hε d)).trans
    ((tsum_eq_single 0 fun n hn ↦ ?_).trans ?_)
  · change (B.J d' * (((ε ^ n : ℝ) : ℂ) • B.slowBasisCoeff n d)).trace = 0
    rw [Matrix.mul_smul, Matrix.trace_smul,
      B.trace_J_mul_slowBasisCoeff_of_pos (Nat.pos_of_ne_zero hn) d' d, smul_zero]
  · change (B.J d' * ((ε ^ 0) • B.slowBasisCoeff 0 d)).trace = _; simp [B.trace_J_mul_S]
theorem linearIndependent_slowBasis {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) :
    LinearIndependent ℂ (B.slowBasis ε) := by
  rw [linearIndependent_iff']; intro s c hc d hd
  have htr : (B.J d * ∑ d' ∈ s, c d' • B.slowBasis ε d').trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  simpa [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    B.trace_J_mul_slowBasis hε, hd] using htr

/-! ### Exact generator invariance, slow subspace, propagator, and slow-manifold theorem -/

/-- **Exact Slow-Basis Invariance Identity**: for $|\epsilon| < K^{-1}$ and every $d$,
$(\mathcal{L}_0 + \epsilon \mathcal{L}_1)(\mathbf{S}_d(\epsilon)) =
\sum_{d'=1}^{\bar{d}} F_{d', d}(\epsilon) \mathbf{S}_{d'}(\epsilon)$. -/
theorem lEps_slowBasis {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d : Fin B.dBar) :
    G.lEps ε (B.slowBasis ε d) =
      ∑ d' : Fin B.dBar, (B.slowGen ε d' d : ℂ) • B.slowBasis ε d' := by
  let L0c := (LinearMap.toContinuousLinearMap G.l0).restrictScalars ℝ
  let L1c := (LinearMap.toContinuousLinearMap G.l1).restrictScalars ℝ
  have hS := B.summable_slowBasis hε d
  have hl0_sum : Summable (fun n : ℕ ↦ (ε ^ n) • G.l0 (B.slowBasisCoeff n d)) :=
    (L0c.summable hS).congr fun _ ↦ by simp [L0c]
  have hl1_sum : Summable (fun n : ℕ ↦ (ε ^ n) • G.l1 (B.slowBasisCoeff n d)) :=
    (L1c.summable hS).congr fun _ ↦ by simp [L1c]
  have hl1_sh : Summable (fun n : ℕ ↦
      (ε ^ n) • (if n = 0 then (0 : Matrix G.n G.n ℂ) else G.l1 (B.slowBasisCoeff (n - 1) d))) := by
    rw [← summable_nat_add_iff 1]
    simpa [pow_succ, mul_comm ε, smul_smul] using hl1_sum.const_smul ε
  have hl0_eq : G.l0 (B.slowBasis ε d) = ∑' n : ℕ, (ε ^ n) • G.l0 (B.slowBasisCoeff n d) :=
    (L0c.map_tsum hS).trans (tsum_congr fun _ ↦ by simp [L0c])
  have hl1_eq : G.l1 (B.slowBasis ε d) = ∑' n : ℕ, (ε ^ n) • G.l1 (B.slowBasisCoeff n d) :=
    (L1c.map_tsum hS).trans (tsum_congr fun _ ↦ by simp [L1c])
  have hlhs : G.lEps ε (B.slowBasis ε d) = ∑' n : ℕ, (ε ^ n) • (G.l0 (B.slowBasisCoeff n d) +
      (if n = 0 then 0 else G.l1 (B.slowBasisCoeff (n - 1) d))) := by
    change G.l0 (B.slowBasis ε d) + ε • G.l1 (B.slowBasis ε d) = _
    rw [hl0_eq, hl1_eq, shift_tsum_pow_smul hl1_sum, ← hl0_sum.tsum_add hl1_sh]
    exact tsum_congr fun _ ↦ (smul_add _ _ _).symm
  let Bsmul : ℝ →L[ℝ] Matrix G.n G.n ℂ →L[ℝ] Matrix G.n G.n ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hf_norm : ∀ d' : Fin B.dBar,
      Summable (fun n : ℕ ↦ ‖(ε ^ n) • B.slowGenCoeff n d' d‖) := fun d' ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ by
      rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_frobenius_norm _ d' d) (norm_nonneg _))
      (B.summable_norm_slowGen hε)
  have hc_eq : ∀ d' : Fin B.dBar, (B.slowGen ε d' d : ℂ) • B.slowBasis ε d' =
      ∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1),
        (B.slowGenCoeff r d' d : ℂ) • B.slowBasisCoeff (n - r) d' := fun d' ↦ by
    change (B.slowGen ε d' d) • B.slowBasis ε d' = _
    rw [B.slowGen_apply hε d' d, B.slowBasis_def]
    exact bilinear_tsum_pow_smul_eq Bsmul (hf_norm d') (B.summable_norm_slowBasis hε d')
  have hc_sum : ∀ d' : Fin B.dBar, Summable (fun n : ℕ ↦ (ε ^ n) • ∑ r ∈ Finset.range (n + 1),
      (B.slowGenCoeff r d' d : ℂ) • B.slowBasisCoeff (n - r) d') := fun d' ↦
    (summable_norm_bilinear_cauchy Bsmul (hf_norm d') (B.summable_norm_slowBasis hε d')).of_norm
  rw [hlhs]; simp_rw [hc_eq]; rw [← Summable.tsum_finsetSum (fun d' _ ↦ hc_sum d')]
  exact tsum_congr fun n ↦ by rw [← Finset.smul_sum, B.slowBasisCoeff_invariance_range n d]

/-- Real coordinate embedding $x \mapsto \sum_{d=1}^{\bar{d}} x_d \mathbf{S}_d(\epsilon)$ from
$\mathbb{R}^{\bar{d}}$ into $M_n(\mathbb{C})$. -/
def slowEmbed (ε : ℝ) (x : EuclideanSpace ℝ (Fin B.dBar)) : Matrix G.n G.n ℂ :=
  ∑ d : Fin B.dBar, (x d : ℂ) • B.slowBasis ε d

theorem slowEmbed_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin B.dBar)) :
    B.slowEmbed ε x = ∑ d : Fin B.dBar, (x d : ℂ) • B.slowBasis ε d := by rfl
@[simp] theorem slowEmbed_zero_left (x : EuclideanSpace ℝ (Fin B.dBar)) :
    B.slowEmbed 0 x = ∑ d : Fin B.dBar, (x d : ℂ) • B.S d := by simp [slowEmbed_def]
@[simp] theorem slowEmbed_zero (ε : ℝ) : B.slowEmbed ε 0 = 0 := by simp [slowEmbed_def]
theorem slowEmbed_add (ε : ℝ) (x y : EuclideanSpace ℝ (Fin B.dBar)) :
    B.slowEmbed ε (x + y) = B.slowEmbed ε x + B.slowEmbed ε y := by
  simp only [slowEmbed_def, PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
theorem slowEmbed_smul (ε : ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin B.dBar)) :
    B.slowEmbed ε (c • x) = c • B.slowEmbed ε x := by
  change B.slowEmbed ε (c • x) = (c : ℂ) • B.slowEmbed ε x
  simp only [slowEmbed_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]
theorem isHermitian_slowEmbed (ε : ℝ) (x : EuclideanSpace ℝ (Fin B.dBar)) :
    (B.slowEmbed ε x).IsHermitian :=
  isHermitian_sum _ _ fun d _ ↦ isHermitian_ofReal_smul (B.isHermitian_slowBasis ε d)
@[simp] theorem trace_J_mul_slowEmbed {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d : Fin B.dBar)
    (x : EuclideanSpace ℝ (Fin B.dBar)) : (B.J d * B.slowEmbed ε x).trace = (x d : ℂ) := by
  simp [slowEmbed_def, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    B.trace_J_mul_slowBasis hε]
theorem slowEmbed_injective {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) :
    Function.Injective (B.slowEmbed ε) := fun x y hxy ↦ by
  ext d; apply Complex.ofReal_injective
  rw [← B.trace_J_mul_slowEmbed hε d x, hxy, B.trace_J_mul_slowEmbed hε d y]

theorem lEps_slowEmbed {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (x : EuclideanSpace ℝ (Fin B.dBar)) :
    G.lEps ε (B.slowEmbed ε x) =
      B.slowEmbed ε (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) x) := by
  rw [slowEmbed_def, map_sum]; simp_rw [map_smul, B.lEps_slowBasis hε, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, slowEmbed_def]; refine Finset.sum_congr rfl fun d' _ ↦ ?_
  have happ : (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) x) d' =
      ∑ d : Fin B.dBar, B.slowGen ε d' d * x d := by rw [Matrix.ofLp_toEuclideanCLM]; rfl
  rw [happ, Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_mul, mul_comm]

private def slowEmbedCLM (ε : ℝ) : EuclideanSpace ℝ (Fin B.dBar) →L[ℝ] Matrix G.n G.n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := B.slowEmbed ε, map_add' := B.slowEmbed_add ε,
      map_smul' := fun c x ↦ by rw [RingHom.id_apply]; exact B.slowEmbed_smul ε c x }

theorem hasDerivAt_slowEmbed_eq_lEps_iff {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹)
    {x : ℝ → EuclideanSpace ℝ (Fin B.dBar)} {x' : EuclideanSpace ℝ (Fin B.dBar)} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    B.slowEmbed ε x' = G.lEps ε (B.slowEmbed ε (x t)) ∧
      HasDerivAt (fun s ↦ B.slowEmbed ε (x s)) (B.slowEmbed ε x') t ↔
      ∀ d : Fin B.dBar, x' d = ∑ d' : Fin B.dBar, B.slowGen ε d d' * x t d' := by
  have hd : HasDerivAt (fun s ↦ B.slowEmbed ε (x s)) (B.slowEmbed ε x') t :=
    (B.slowEmbedCLM ε).hasFDerivAt.comp_hasDerivAt t hx
  rw [and_iff_left hd, B.lEps_slowEmbed hε, (B.slowEmbed_injective hε).eq_iff, PiLp.ext_iff]
  exact forall_congr' fun d ↦ by rw [Matrix.ofLp_toEuclideanCLM]; rfl

/-- The perturbed slow invariant subspace $\mathcal{D}_\epsilon :=
\mathrm{span}_{\mathbb{C}}\{\mathbf{S}_1(\epsilon), \ldots, \mathbf{S}_{\bar{d}}(\epsilon)\}$. -/
def slowSubspace (ε : ℝ) : Submodule ℂ (Matrix G.n G.n ℂ) :=
  Submodule.span ℂ (Set.range (B.slowBasis ε))
theorem slowSubspace_def (ε : ℝ) :
    B.slowSubspace ε = Submodule.span ℂ (Set.range (B.slowBasis ε)) := by rfl
@[simp] theorem slowSubspace_zero : B.slowSubspace 0 = LinearMap.range G.k0Bar := by
  rw [slowSubspace_def, show B.slowBasis 0 = B.S from funext B.slowBasis_zero, B.span_eq]
theorem slowBasis_mem_slowSubspace (ε : ℝ) (d : Fin B.dBar) :
    B.slowBasis ε d ∈ B.slowSubspace ε := Submodule.subset_span ⟨d, rfl⟩
theorem slowEmbed_mem_slowSubspace (ε : ℝ) (x : EuclideanSpace ℝ (Fin B.dBar)) :
    B.slowEmbed ε x ∈ B.slowSubspace ε :=
  Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (B.slowBasis_mem_slowSubspace ε d)
theorem eq_sum_trace_J_mul_of_mem_slowSubspace {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹)
    {ρ : Matrix G.n G.n ℂ} (hρ : ρ ∈ B.slowSubspace ε) :
    ρ = ∑ d : Fin B.dBar, (B.J d * ρ).trace • B.slowBasis ε d := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hρ
  have hsum : (c.sum fun d' a ↦ a • B.slowBasis ε d') = ∑ d, c d • B.slowBasis ε d :=
    Finsupp.sum_fintype _ _ fun _ ↦ zero_smul _ _
  rw [hsum]; refine Finset.sum_congr rfl fun d _ ↦ congrArg (· • B.slowBasis ε d) (Eq.symm ?_)
  simp [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    B.trace_J_mul_slowBasis hε]
theorem finrank_slowSubspace {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) :
    Module.finrank ℂ (B.slowSubspace ε) = B.dBar := by
  rw [slowSubspace_def,
    Module.finrank_eq_card_basis (Module.Basis.span (B.linearIndependent_slowBasis hε)),
    Fintype.card_fin]
theorem lEps_mem_slowSubspace {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) {ρ : Matrix G.n G.n ℂ}
    (hρ : ρ ∈ B.slowSubspace ε) : G.lEps ε ρ ∈ B.slowSubspace ε := by
  rw [B.eq_sum_trace_J_mul_of_mem_slowSubspace hε hρ, map_sum]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  rw [map_smul, B.lEps_slowBasis hε d]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d' _ ↦
    Submodule.smul_mem _ _ (B.slowBasis_mem_slowSubspace ε d'))

/-- The reduced slow propagator $\exp(T F(\epsilon))$ acting on Euclidean slow coordinates
$\mathbb{R}^{\bar{d}}$. -/
def slowPropagator (ε T : ℝ) :
    EuclideanSpace ℝ (Fin B.dBar) →L[ℝ] EuclideanSpace ℝ (Fin B.dBar) :=
  NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε))
theorem slowPropagator_def (ε T : ℝ) :
    B.slowPropagator ε T =
      NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)) := by rfl
@[simp] theorem slowPropagator_zero_right (ε : ℝ) :
    B.slowPropagator ε 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin B.dBar)) := by
  rw [slowPropagator_def, zero_smul ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)),
    NormedSpace.exp_zero]; rfl
theorem slowPropagator_add (ε s t : ℝ) :
    B.slowPropagator ε (s + t) = (B.slowPropagator ε s).comp (B.slowPropagator ε t) := by
  let +nondep : NormedAlgebra ℚ
      (EuclideanSpace ℝ (Fin B.dBar) →L[ℝ] EuclideanSpace ℝ (Fin B.dBar)) := .restrictScalars ℚ ℝ _
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)
  have hcomm : Commute (s • A) (t • A) := by
    ext x; simp [ContinuousLinearMap.mul_def, smul_smul, mul_comm]
  rw [slowPropagator_def, slowPropagator_def, slowPropagator_def, add_smul s t A,
    NormedSpace.exp_add_of_commute hcomm]; rfl
theorem hasDerivAt_slowPropagator (ε t : ℝ) (x₀ : EuclideanSpace ℝ (Fin B.dBar)) :
    HasDerivAt (fun s ↦ B.slowPropagator ε s x₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) (B.slowPropagator ε t x₀)) t :=
  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin B.dBar)) x₀).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)) t)

/-- **Slow Propagator Intertwining**: for $|\epsilon| < K^{-1}$,
$\exp(t(\mathcal{L}_0 + \epsilon \mathcal{L}_1))(\sum_d x_{0,d} \mathbf{S}_d(\epsilon)) =
\sum_d (\exp(t F(\epsilon)) x_0)_d \mathbf{S}_d(\epsilon)$. -/
theorem superopExp_lEps_slowEmbed {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin B.dBar)) :
    Matrix.superopExp t (G.lEps ε) (B.slowEmbed ε x₀) =
      B.slowEmbed ε (B.slowPropagator ε t x₀) := by
  let +nondep : CompleteSpace (Matrix G.n G.n ℂ →L[ℂ] Matrix G.n G.n ℂ) :=
    FiniteDimensional.completeSpace ℂ _
  let Lc := LinearMap.toContinuousLinearMap (G.lEps ε)
  let R : (Matrix G.n G.n ℂ →L[ℂ] Matrix G.n G.n ℂ) →L[ℝ]
      (Matrix G.n G.n ℂ →L[ℝ] Matrix G.n G.n ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.restrictScalars ℝ, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) f.le_opNorm).trans_eq
        (one_mul _).symm
  let E := fun s : ℝ ↦ R (NormedSpace.exp ((t - s) • Lc))
  let v : ℝ → Matrix G.n G.n ℂ := fun s ↦ B.slowEmbed ε (B.slowPropagator ε s x₀)
  let φ : ℝ → Matrix G.n G.n ℂ := fun s ↦ E s (v s)
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hE : HasDerivAt E (R ((-1 : ℝ) • (NormedSpace.exp ((t - s) • Lc) * Lc))) s :=
      R.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_exp_smul_const Lc (t - s)).scomp s ((hasDerivAt_id s).const_sub t))
    have hv : HasDerivAt v (G.lEps ε (v s)) s := by
      have hv0 := (B.slowEmbedCLM ε).hasFDerivAt.comp_hasDerivAt s
        (B.hasDerivAt_slowPropagator ε s x₀)
      rwa [show (B.slowEmbedCLM ε)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) (B.slowPropagator ε s x₀)) =
        G.lEps ε (v s) from (B.lEps_slowEmbed hε (B.slowPropagator ε s x₀)).symm] at hv0
    refine (hE.clm_apply hv).congr_deriv ?_
    have heq : (R (NormedSpace.exp ((t - s) • Lc) * Lc)) (v s) = (E s) (G.lEps ε (v s)) := rfl
    simp [heq]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt)
    (fun s ↦ (hφ s).deriv) 0 t
  have hφ0 : φ 0 = Matrix.superopExp t (G.lEps ε) (B.slowEmbed ε x₀) := by
    change (NormedSpace.exp ((t - 0) • Lc)) (B.slowEmbed ε (B.slowPropagator ε 0 x₀)) = _
    rw [sub_zero, B.slowPropagator_zero_right, ContinuousLinearMap.id_apply,
      ← Matrix.toContinuousLinearMap_superopExp]; rfl
  have hφt : φ t = B.slowEmbed ε (B.slowPropagator ε t x₀) := by
    change (NormedSpace.exp ((t - t) • Lc)) (B.slowEmbed ε (B.slowPropagator ε t x₀)) = _
    rw [sub_self, zero_smul ℝ Lc, NormedSpace.exp_zero]; rfl
  rwa [hφ0, hφt] at hconst

theorem superopExp_lEps_mem_slowSubspace {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (t : ℝ)
    {ρ : Matrix G.n G.n ℂ} (hρ : ρ ∈ B.slowSubspace ε) :
    Matrix.superopExp t (G.lEps ε) ρ ∈ B.slowSubspace ε := by
  let xRe : EuclideanSpace ℝ (Fin B.dBar) := WithLp.toLp 2 fun d ↦ ((B.J d * ρ).trace).re
  let xIm : EuclideanSpace ℝ (Fin B.dBar) := WithLp.toLp 2 fun d ↦ ((B.J d * ρ).trace).im
  have hdecomp : ρ = B.slowEmbed ε xRe + Complex.I • B.slowEmbed ε xIm := by
    conv_lhs => rw [B.eq_sum_trace_J_mul_of_mem_slowSubspace hε hρ]
    simp only [slowEmbed_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_smul, ← add_smul, mul_comm Complex.I]
    exact congrArg (· • B.slowBasis ε d) (Complex.re_add_im _).symm
  rw [hdecomp, map_add, map_smul, B.superopExp_lEps_slowEmbed hε t xRe,
    B.superopExp_lEps_slowEmbed hε t xIm]
  exact Submodule.add_mem _ (B.slowEmbed_mem_slowSubspace ε _)
    (Submodule.smul_mem _ Complex.I (B.slowEmbed_mem_slowSubspace ε _))

theorem slowBasis_unique_of_span_le {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹)
    {S' : Fin B.dBar → Matrix G.n G.n ℂ} (hmem : ∀ d : Fin B.dBar, S' d ∈ B.slowSubspace ε)
    (htr : ∀ d' d : Fin B.dBar, (B.J d' * S' d).trace = if d' = d then 1 else 0) :
    S' = B.slowBasis ε := by
  ext1 d; rw [B.eq_sum_trace_J_mul_of_mem_slowSubspace hε (hmem d)]; simp [htr]

/-- Uniqueness of the slow basis and reduced generator on $\mathcal{D}_\epsilon$ for
$|\epsilon| < K^{-1}$ under the coordinate gauge $\mathrm{Tr}(\mathbf{J}_{d'} S'_d) =
\delta_{d', d}$. -/
theorem slowBasis_slowGen_unique {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹)
    {S' : Fin B.dBar → Matrix G.n G.n ℂ} {F' : Matrix (Fin B.dBar) (Fin B.dBar) ℝ}
    (hspan : Submodule.span ℂ (Set.range S') = B.slowSubspace ε)
    (htr : ∀ d' d : Fin B.dBar, (B.J d' * S' d).trace = if d' = d then 1 else 0)
    (hinv : ∀ d : Fin B.dBar, G.lEps ε (S' d) = ∑ d' : Fin B.dBar, (F' d' d : ℂ) • S' d') :
    S' = B.slowBasis ε ∧ F' = B.slowGen ε := by
  have hS : S' = B.slowBasis ε :=
    B.slowBasis_unique_of_span_le hε (fun d ↦ hspan ▸ Submodule.subset_span ⟨d, rfl⟩) htr
  refine ⟨hS, ?_⟩; subst hS; ext d' d; apply Complex.ofReal_injective
  have h1 := congrArg (fun X ↦ (B.J d' * X).trace) (hinv d)
  rw [B.lEps_slowBasis hε d] at h1
  simpa [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    B.trace_J_mul_slowBasis hε] using h1.symm

/-- Existence, real analyticity, invariance, reduced coordinate dynamics, and coordinate uniqueness
of the $\bar{d}$-dimensional slow invariant subspace $\mathcal{D}_\epsilon$ for sufficiently small
$|\epsilon|$. -/
theorem lemma_slowdyn :
    ∃ ε₀ > (0 : ℝ), ∀ {ε : ℝ}, |ε| < ε₀ →
      (∀ d : Fin B.dBar, AnalyticAt ℝ (fun x ↦ B.slowBasis x d) ε) ∧
      AnalyticAt ℝ B.slowGen ε ∧
      Module.finrank ℂ (B.slowSubspace ε) = B.dBar ∧
      (∀ ρ ∈ B.slowSubspace ε, G.lEps ε ρ ∈ B.slowSubspace ε) ∧
      (∀ (x : EuclideanSpace ℝ (Fin B.dBar)) (d : Fin B.dBar),
        (B.J d * B.slowEmbed ε x).trace = (x d : ℂ)) ∧
      (∀ (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin B.dBar)),
        HasDerivAt (fun s ↦ B.slowPropagator ε s x₀)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) (B.slowPropagator ε t x₀)) t ∧
        Matrix.superopExp t (G.lEps ε) (B.slowEmbed ε x₀) =
          B.slowEmbed ε (B.slowPropagator ε t x₀)) ∧
      (∀ (S' : Fin B.dBar → Matrix G.n G.n ℂ) (F' : Matrix (Fin B.dBar) (Fin B.dBar) ℝ),
        Submodule.span ℂ (Set.range S') = B.slowSubspace ε →
        (∀ d' d : Fin B.dBar, (B.J d' * S' d).trace = if d' = d then 1 else 0) →
        (∀ d : Fin B.dBar, G.lEps ε (S' d) = ∑ d' : Fin B.dBar, (F' d' d : ℂ) • S' d') →
        S' = B.slowBasis ε ∧ F' = B.slowGen ε) := by
  refine ⟨B.slowGrowthK⁻¹, inv_pos.mpr B.slowGrowthK_pos, fun {ε} hε ↦ ?_⟩
  exact ⟨fun d ↦ B.analyticAt_slowBasis hε d, B.analyticAt_slowGen hε, B.finrank_slowSubspace hε,
    fun _ hρ ↦ B.lEps_mem_slowSubspace hε hρ, fun x d ↦ B.trace_J_mul_slowEmbed hε d x,
    fun t x₀ ↦ ⟨B.hasDerivAt_slowPropagator ε t x₀, B.superopExp_lEps_slowEmbed hε t x₀⟩,
    fun _ _ hspan htr hinv ↦ B.slowBasis_slowGen_unique hε hspan htr hinv⟩

end HermitianQuasiBasis

end Papers.arxiv_2303_17308
