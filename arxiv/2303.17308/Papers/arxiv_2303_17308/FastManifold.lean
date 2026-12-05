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
public import Papers.arxiv_2303_17308.SemigroupBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Asymptotic Expansion of the Invariant Fast Manifold

Recursive construction, Catalan-majorant convergence, real analyticity, biorthogonality, linear
independence, exact Heisenberg adjoint invariance, and uniform $\epsilon$-independent exponential
decay on the perturbed fast invariant subspace $\mathcal{F}_\epsilon$, together with a concrete
qubit GKSL witness and the mixed-index counterexample under standard Lean axioms.

## Main declarations
- `HermitianQuasiBasis.fastOpCoeff`, `HermitianQuasiBasis.fastGenCoeff`,
  `HermitianQuasiBasis.fastOpCoeff_invariance_of_pos`: recursive coefficients $\widehat{J}_d^{(n)}$,
  $G^{(n)}$, and order-$n$ adjoint invariance.
- `HermitianQuasiBasis.fastOp`, `HermitianQuasiBasis.fastGen`,
  `HermitianQuasiBasis.trace_fastOp_mul_S`, `HermitianQuasiBasis.linearIndependent_fastOp`,
  `HermitianQuasiBasis.lEpsAdj_fastOp`: real-analytic $\widehat{J}_d(\epsilon)$, $G(\epsilon)$,
  biorthogonality, linear independence, and adjoint invariance.
- `HermitianQuasiBasis.fastSubspace`, `HermitianQuasiBasis.fastEpsThreshold`,
  `HermitianQuasiBasis.norm_superopExp_lEps_le_of_mem_fastSubspace`,
  `HermitianQuasiBasis.lemma_fastInv`: perturbed fast subspace and uniform exponential decay.
- `qubitTwoScaleGKSL`, `qubitQuasiBasis`, `qubit_sec4_mixed_index_counterexample`: qubit GKSL
  witness and counterexample to mixing row-indexed $G^{(1)}$ with column-indexed recurrences.

## Source correspondence and errata
Cites Section 4 (`\label{sec:fastMani}`, lines 332–392) of `main.tex`
(`arXiv:2303.17308v2`): Eqs. `\eqref{eq:Rad}`, `\eqref{eq:Gn}`, `\eqref{eq:Jn}`, and Lemma 2
(`\label{lem:fastInv}`). Lines 353 and 362–366 write row-indexed $G_{d,d'}(\epsilon)$ and
$G_{d,d'}^{(1)} = \mathrm{Tr}(\widehat{S}_{d'}\mathcal{L}_1^*(\widehat{J}_d))$, whereas Eqs.
`\eqref{eq:Gn}` and `\eqref{eq:Jn}` use column-indexed $G_{d',d}^{(n)}$. Consistent column indexing
for all $n \ge 1$ makes `\eqref{eq:Gn}` and `\eqref{eq:Jn}` hold verbatim (while `(fastGen ε)ᵀ`
satisfies line 353); `qubit_sec4_mixed_index_counterexample` shows that substituting row-indexed
$G^{(1)}$ into `\eqref{eq:Jn}` at $n = 2$ violates order-$\epsilon^2$ adjoint invariance. See
`README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2303_17308
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

private lemma eq_exp_smul_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (M : E →L[ℝ] E) {u : ℝ → E} (hu : ∀ s : ℝ, HasDerivAt u (M (u s)) s)
    (t : ℝ) : u t = NormedSpace.exp (t • M) (u 0) := by
  let φ : ℝ → E := fun s ↦ NormedSpace.exp ((t - s) • M) (u s)
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hF : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • M))
        ((-1 : ℝ) • (NormedSpace.exp ((t - s) • M) * M)) s :=
      (hasDerivAt_exp_smul_const M (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    refine (hF.clm_apply (hu s)).congr_deriv ?_
    change ((-1 : ℝ) • (NormedSpace.exp ((t - s) • M) * M)) (u s) +
      NormedSpace.exp ((t - s) • M) (M (u s)) = 0
    rw [neg_smul, one_smul, neg_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, neg_add_cancel]
  simpa [φ, sub_self, zero_smul, NormedSpace.exp_zero, sub_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0
private lemma superopExp_apply_comm {n : Type*} [Fintype n] (ℒ : Module.End ℂ (Matrix n n ℂ))
    (s : ℝ) (X : Matrix n n ℂ) : Matrix.superopExp s ℒ (ℒ X) = ℒ (Matrix.superopExp s ℒ X) := by
  let Lc := LinearMap.toContinuousLinearMap ℒ
  change (NormedSpace.exp (s • Lc) * Lc) X = (Lc * NormedSpace.exp (s • Lc)) X
  rw [((Commute.refl Lc).smul_right s).exp_right]
private lemma real_smul_matrix {n : Type*} (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M := by
  ext; simp [Complex.real_smul]

namespace HermitianQuasiBasis
variable {G : TwoScaleGKSL} (B : HermitianQuasiBasis G)

/-! ### Recursive fast-manifold coefficients and order-by-order invariance -/

/-- Recursive Hermitian operator coefficients $\widehat{J}_d^{(n)}$ for the fast subspace. -/
def fastOpCoeff : ℕ → Fin B.dBar → Matrix G.n G.n ℂ
  | 0, d => B.J d
  | m + 1, d => G.r0BarAdj (G.l1Adj (fastOpCoeff m d) -
      ∑ d'' : Fin B.dBar, ∑ r ∈ (Finset.Icc 1 m).attach,
        (((B.S d'' * G.l1Adj (fastOpCoeff (r.1 - 1) d)).trace).re : ℂ) •
          fastOpCoeff (m + 1 - r.1) d'')
termination_by n _ => n
decreasing_by
  · exact Nat.lt_succ_self m
  · have := (Finset.mem_Icc.mp r.2).2; omega
  · have := (Finset.mem_Icc.mp r.2).1; omega
@[simp] theorem fastOpCoeff_zero (d : Fin B.dBar) : B.fastOpCoeff 0 d = B.J d := by rw [fastOpCoeff]
theorem fastOpCoeff_succ (m : ℕ) (d : Fin B.dBar) :
    B.fastOpCoeff (m + 1) d = G.r0BarAdj (G.l1Adj (B.fastOpCoeff m d) -
      ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 m,
        (((B.S d'' * G.l1Adj (B.fastOpCoeff (r - 1) d)).trace).re : ℂ) •
          B.fastOpCoeff (m + 1 - r) d'') := by
  rw [fastOpCoeff]; congr 2
  exact Finset.sum_congr rfl fun d'' _ ↦ Finset.sum_attach (Finset.Icc 1 m) fun r ↦
    (((B.S d'' * G.l1Adj (B.fastOpCoeff (r - 1) d)).trace).re : ℂ) • B.fastOpCoeff (m + 1 - r) d''

/-- Column-indexed real generator matrix coefficients $G^{(n)} \in M_{\bar{d}}(\mathbb{R})$ with
$G^{(0)} = 0$ and $G^{(m+1)}_{d',d} =
\mathrm{Re}\,\mathrm{Tr}(\mathbf{S}_{d'}\mathcal{L}_1^*(\widehat{J}_d^{(m)}))$. -/
def fastGenCoeff : ℕ → Matrix (Fin B.dBar) (Fin B.dBar) ℝ
  | 0 => 0
  | m + 1 => Matrix.of fun d' d ↦ ((B.S d' * G.l1Adj (B.fastOpCoeff m d)).trace).re
@[simp] theorem fastGenCoeff_zero : B.fastGenCoeff 0 = 0 := by rfl
@[simp] theorem fastGenCoeff_zero_apply (d' d : Fin B.dBar) : B.fastGenCoeff 0 d' d = 0 := by rfl
@[simp] theorem fastGenCoeff_succ_apply (m : ℕ) (d' d : Fin B.dBar) :
    B.fastGenCoeff (m + 1) d' d = ((B.S d' * G.l1Adj (B.fastOpCoeff m d)).trace).re := by rfl

/-- Every coefficient operator $\widehat{J}_d^{(n)}$ is Hermitian. -/
theorem isHermitian_fastOpCoeff (n : ℕ) (d : Fin B.dBar) : (B.fastOpCoeff n d).IsHermitian := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    cases n with
    | zero => rw [fastOpCoeff_zero]; exact B.isHermitian_J d
    | succ m =>
      rw [B.fastOpCoeff_succ]
      refine G.isHermitian_r0BarAdj ((G.isHermitian_l1Adj (ih m (Nat.lt_succ_self m) d)).sub ?_)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun d'' _ ↦ ?_
      rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := (Finset.mem_Icc.mp hr).1
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        (ih (m + 1 - r) (by omega) d'').eq]
theorem fastGenCoeff_re_of_pos {n : ℕ} (hn : 0 < n) (d' d : Fin B.dBar) :
    B.fastGenCoeff n d' d = ((B.S d' * G.l1Adj (B.fastOpCoeff (n - 1) d)).trace).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp

/-- Complex trace formula $(G^{(n)}_{d',d} : \mathbb{C}) =
\mathrm{Tr}(\mathbf{S}_{d'}\mathcal{L}_1^*(\widehat{J}_d^{(n-1)}))$ for $n > 0$. -/
theorem fastGenCoeff_eq_trace_of_pos {n : ℕ} (hn : 0 < n) (d' d : Fin B.dBar) :
    (B.fastGenCoeff n d' d : ℂ) = (B.S d' * G.l1Adj (B.fastOpCoeff (n - 1) d)).trace := by
  rw [B.fastGenCoeff_re_of_pos hn]
  have him := trace_mul_im_eq_zero_of_isHermitian (B.isHermitian d')
    (G.isHermitian_l1Adj (B.isHermitian_fastOpCoeff (n - 1) d))
  apply Complex.ext <;> simp [him]
theorem fastOpCoeff_one (d : Fin B.dBar) : B.fastOpCoeff 1 d = G.r0BarAdj (G.l1Adj (B.J d)) := by
  rw [B.fastOpCoeff_succ 0 d]; simp
theorem fastOpCoeff_one_eq_sub (d : Fin B.dBar) : B.fastOpCoeff 1 d =
    G.r0BarAdj (G.l1Adj (B.J d) - ∑ d' : Fin B.dBar, (B.fastGenCoeff 1 d' d : ℂ) • B.J d') := by
  rw [B.fastOpCoeff_one]; conv_rhs => rw [map_sub, map_sum]
  have h0 : ∑ x : Fin B.dBar, G.r0BarAdj ((B.fastGenCoeff 1 x d : ℂ) • B.J x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [map_smul, B.r0BarAdj_J, smul_zero]
  rw [h0, sub_zero]

/-- Recursive formula for $\widehat{J}_d^{(n)}$ ($n > 0$) summing over $r \in \{1, \ldots, n\}$. -/
theorem fastOpCoeff_eq_of_pos {n : ℕ} (hn : 0 < n) (d : Fin B.dBar) :
    B.fastOpCoeff n d = G.r0BarAdj (G.l1Adj (B.fastOpCoeff (n - 1) d) -
      ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 n,
        (B.fastGenCoeff r d'' d : ℂ) • B.fastOpCoeff (n - r) d'') := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [B.fastOpCoeff_succ m d]
  have hsplit (d'' : Fin B.dBar) :
      ∑ r ∈ Finset.Icc 1 (m + 1), (B.fastGenCoeff r d'' d : ℂ) • B.fastOpCoeff (m + 1 - r) d'' =
        (∑ r ∈ Finset.Icc 1 m, (((B.S d'' * G.l1Adj (B.fastOpCoeff (r - 1) d)).trace).re : ℂ) •
          B.fastOpCoeff (m + 1 - r) d'') + (B.fastGenCoeff (m + 1) d'' d : ℂ) • B.J d'' := by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, B.fastOpCoeff_zero, add_comm]
    congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have := (Finset.mem_Icc.mp hr).1; rw [B.fastGenCoeff_re_of_pos (by omega)]
  simp only [Nat.succ_sub_one, hsplit, Finset.sum_add_distrib]
  conv_rhs => rw [← sub_sub, map_sub, map_sum]
  have h0 : ∑ x : Fin B.dBar, G.r0BarAdj ((B.fastGenCoeff (m + 1) x d : ℂ) • B.J x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [map_smul, B.r0BarAdj_J, smul_zero]
  rw [h0, sub_zero]
theorem trace_S_mul_fastOpCoeff_of_pos {n : ℕ} (hn : 0 < n) (d' d : Fin B.dBar) :
    (B.S d' * B.fastOpCoeff n d).trace = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [B.fastOpCoeff_succ, B.trace_S_mul_r0BarAdj]
theorem trace_fastOpCoeff_mul_S_of_pos {n : ℕ} (hn : 0 < n) (d d' : Fin B.dBar) :
    (B.fastOpCoeff n d * B.S d').trace = 0 := by
  rw [Matrix.trace_mul_comm, B.trace_S_mul_fastOpCoeff_of_pos hn]
theorem k0BarAdj_fastOpCoeff_of_pos {n : ℕ} (hn : 0 < n) (d : Fin B.dBar) :
    G.k0BarAdj (B.fastOpCoeff n d) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [B.fastOpCoeff_succ, G.k0BarAdj_r0BarAdj]

/-- Order-$n$ Heisenberg adjoint invariance identity for $n > 0$. -/
theorem fastOpCoeff_invariance_of_pos {n : ℕ} (hn : 0 < n) (d : Fin B.dBar) :
    ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 n,
        (B.fastGenCoeff r d'' d : ℂ) • B.fastOpCoeff (n - r) d'' =
      G.l0Adj (B.fastOpCoeff n d) + G.l1Adj (B.fastOpCoeff (n - 1) d) := by
  set S_sum := ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 n,
    (B.fastGenCoeff r d'' d : ℂ) • B.fastOpCoeff (n - r) d''
  set W := G.l1Adj (B.fastOpCoeff (n - 1) d) - S_sum
  have hkW : G.k0BarAdj W = 0 := by
    have hk1 : G.k0BarAdj (G.l1Adj (B.fastOpCoeff (n - 1) d)) =
        ∑ d'' : Fin B.dBar, (B.fastGenCoeff n d'' d : ℂ) • B.J d'' := by
      rw [B.k0BarAdj_eq_sum]
      exact Finset.sum_congr rfl fun d'' _ ↦ by rw [B.fastGenCoeff_eq_trace_of_pos hn d'' d]
    have hk2 : G.k0BarAdj S_sum = ∑ d'' : Fin B.dBar, (B.fastGenCoeff n d'' d : ℂ) • B.J d'' := by
      simp only [S_sum, map_sum, map_smul]; refine Finset.sum_congr rfl fun d'' _ ↦ ?_
      rw [Finset.sum_eq_single n]; · simp
      · intro r hr hrn; have := (Finset.mem_Icc.mp hr).2
        rw [B.k0BarAdj_fastOpCoeff_of_pos (by omega), smul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    rw [map_sub, hk1, hk2, sub_self]
  have hJn : B.fastOpCoeff n d = G.r0BarAdj W := B.fastOpCoeff_eq_of_pos hn d
  rw [hJn, G.l0Adj_r0BarAdj, hkW, zero_sub]; simp [W, sub_eq_add_neg, add_comm]

/-! ### Catalan geometric bounds and real-analytic series -/

private lemma norm_fastGenCoeff_entry_le (m : ℕ) (d' d : Fin B.dBar) :
    |B.fastGenCoeff (m + 1) d' d| ≤ G.l1Norm * ‖B.fastOpCoeff m d‖ :=
  fastGenCoeff_succ_apply B m d' d ▸ (Complex.abs_re_le_norm _).trans
    ((B.norm_trace_S_mul_le d' _).trans (G.norm_l1Adj_apply_le _))
private lemma exists_fastOpCoeff_growth :
    ∃ M > 0, ∃ K > 0, ∀ (n : ℕ) (d : Fin B.dBar), ‖B.fastOpCoeff n d‖ ≤ M * K ^ n := by
  let a : ℕ → ℝ := fun n ↦ ∑ d : Fin B.dBar, ‖B.fastOpCoeff n d‖
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C : ℝ := G.r0BarBound * G.l1Norm
  have hC : 0 ≤ C := mul_nonneg G.r0BarBound_pos.le G.l1Norm_nonneg
  have hrec (m : ℕ) : a (m + 1) ≤ C * a m + C * ∑ k ∈ Finset.range (m + 1), a k * a (m - k) := by
    have hpt (d : Fin B.dBar) : ‖B.fastOpCoeff (m + 1) d‖ ≤ C * ‖B.fastOpCoeff m d‖ +
        C * ∑ r ∈ Finset.Icc 1 m, ‖B.fastOpCoeff (r - 1) d‖ * a (m + 1 - r) := by
      rw [B.fastOpCoeff_succ]
      have hsub : ‖G.l1Adj (B.fastOpCoeff m d) - ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 m,
          (((B.S d'' * G.l1Adj (B.fastOpCoeff (r - 1) d)).trace).re : ℂ) •
            B.fastOpCoeff (m + 1 - r) d''‖ ≤ G.l1Norm * ‖B.fastOpCoeff m d‖ +
          G.l1Norm * ∑ r ∈ Finset.Icc 1 m, ‖B.fastOpCoeff (r - 1) d‖ * a (m + 1 - r) := by
        refine (norm_sub_le _ _).trans (add_le_add (G.norm_l1Adj_apply_le _) ?_)
        rw [Finset.sum_comm, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [← mul_assoc]; dsimp only [a]; rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d'' _ ↦ ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (B.norm_fastGenCoeff_entry_le (r - 1) d'' d)
          (norm_nonneg _)
      exact (G.norm_r0BarAdj_le _).trans
        ((mul_le_mul_of_nonneg_left hsub G.r0BarBound_pos.le).trans_eq (by dsimp [C]; ring))
    have hsum_d := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) ↦ hpt d
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm] at hsum_d
    have heq : ∑ r ∈ Finset.Icc 1 m, a (r - 1) * a (m + 1 - r) =
        ∑ k ∈ Finset.range m, a k * a (m - k) :=
      Finset.sum_bij (fun r _ ↦ r - 1)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega))
        (fun r₁ hr₁ r₂ hr₂ _ ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun r hr ↦ by have := Finset.mem_Icc.mp hr; rw [show m + 1 - r = m - (r - 1) by omega])
    have hidx := heq.le.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ m)) fun k _ _ ↦ mul_nonneg (ha0 k) (ha0 (m - k)))
    exact hsum_d.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hidx hC))
  obtain ⟨M, hM, K, hK, habound⟩ := catalan_quadratic_bound ha0 hC hC hrec
  exact ⟨M, hM, K, hK, fun n d ↦
    (Finset.single_le_sum (fun d' _ ↦ norm_nonneg _) (Finset.mem_univ d)).trans (habound n)⟩

/-- Positive prefactor $M > 0$ bounding $\|\widehat{J}_d^{(n)}\|_F \le M K^n$. -/
def fastGrowthM : ℝ := Classical.choose B.exists_fastOpCoeff_growth
theorem fastGrowthM_pos : 0 < B.fastGrowthM := (Classical.choose_spec B.exists_fastOpCoeff_growth).1
/-- Positive geometric growth base $K > 0$ bounding $\|\widehat{J}_d^{(n)}\|_F \le M K^n$. -/
def fastGrowthK : ℝ := Classical.choose (Classical.choose_spec B.exists_fastOpCoeff_growth).2
theorem fastGrowthK_pos : 0 < B.fastGrowthK :=
  (Classical.choose_spec (Classical.choose_spec B.exists_fastOpCoeff_growth).2).1
/-- Geometric bound $\|\widehat{J}_d^{(n)}\|_F \le M K^n$ for all $n \ge 0$ and $d$. -/
theorem norm_fastOpCoeff_le (n : ℕ) (d : Fin B.dBar) :
    ‖B.fastOpCoeff n d‖ ≤ B.fastGrowthM * B.fastGrowthK ^ n :=
  (Classical.choose_spec (Classical.choose_spec B.exists_fastOpCoeff_growth).2).2 n d
/-- Positive prefactor bounding $\|G^{(n)}\|_F \le M_G K^n$ for all $n \ge 0$. -/
def fastGenGrowthM : ℝ := ((B.dBar : ℝ) ^ 2 * G.l1Norm * B.fastGrowthM) / B.fastGrowthK + 1
theorem fastGenGrowthM_pos : 0 < B.fastGenGrowthM := by
  rw [fastGenGrowthM]
  have : 0 ≤ ((B.dBar : ℝ) ^ 2 * G.l1Norm * B.fastGrowthM) / B.fastGrowthK :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) G.l1Norm_nonneg) B.fastGrowthM_pos.le)
      B.fastGrowthK_pos.le
  linarith
private lemma real_matrix_frobenius_norm_le_sum {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    ‖A‖ ≤ ∑ i : m, ∑ j : m, |A i j| := by
  classical
  have hA : A = ∑ i : m, ∑ j : m, A i j • Matrix.single i j (1 : ℝ) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single a fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi],
      Fintype.sum_eq_single b fun j hj ↦ by simp [hj]]; simp
  conv_lhs => rw [hA]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : (∑ x : m, ∑ y : m, ‖Matrix.single i j (1 : ℝ) x y‖ ^ (2 : ℝ)) = 1 := by
    rw [Fintype.sum_eq_single i fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx.symm],
      Fintype.sum_eq_single j fun y hy ↦ by simp [hy.symm]]; simp
  exact mul_le_of_le_one_right (abs_nonneg _) (by rw [Matrix.frobenius_norm_def, h1, Real.one_rpow])
/-- Geometric Frobenius norm bound $\|G^{(n)}\|_F \le M_G K^n$ for all $n \ge 0$. -/
theorem norm_fastGenCoeff_le (n : ℕ) :
    ‖B.fastGenCoeff n‖ ≤ B.fastGenGrowthM * B.fastGrowthK ^ n := by
  cases n with
  | zero => simp [B.fastGenGrowthM_pos.le]
  | succ m =>
    have hsum : ‖B.fastGenCoeff (m + 1)‖ ≤
        (B.dBar : ℝ) ^ 2 * (G.l1Norm * (B.fastGrowthM * B.fastGrowthK ^ m)) :=
      (real_matrix_frobenius_norm_le_sum _).trans ((Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ (B.norm_fastGenCoeff_entry_le m i j).trans
          (mul_le_mul_of_nonneg_left (B.norm_fastOpCoeff_le m j) G.l1Norm_nonneg)).trans_eq
        (by simp [sq, mul_assoc]))
    have heq : (B.dBar : ℝ) ^ 2 * (G.l1Norm * (B.fastGrowthM * B.fastGrowthK ^ m)) =
        (((B.dBar : ℝ) ^ 2 * G.l1Norm * B.fastGrowthM) / B.fastGrowthK) *
          B.fastGrowthK ^ (m + 1) := by field_simp [B.fastGrowthK_pos.ne']; rw [pow_succ]; ring
    exact hsum.trans (heq.le.trans (mul_le_mul_of_nonneg_right
      (by rw [fastGenGrowthM]; linarith) (pow_nonneg B.fastGrowthK_pos.le _)))

/-- Perturbed quasi-invariant operator $\widehat{J}_d(\epsilon) := \sum_{n=0}^\infty \epsilon^n
\widehat{J}_d^{(n)}$. -/
def fastOp (ε : ℝ) (d : Fin B.dBar) : Matrix G.n G.n ℂ := ∑' n : ℕ, (ε ^ n) • B.fastOpCoeff n d
theorem fastOp_def (ε : ℝ) (d : Fin B.dBar) :
    B.fastOp ε d = ∑' n : ℕ, (ε ^ n) • B.fastOpCoeff n d := by rfl
/-- Perturbed real generator matrix $G(\epsilon) := \sum_{n=0}^\infty \epsilon^n G^{(n)}$. -/
def fastGen (ε : ℝ) : Matrix (Fin B.dBar) (Fin B.dBar) ℝ := ∑' n : ℕ, (ε ^ n) • B.fastGenCoeff n
theorem fastGen_def (ε : ℝ) : B.fastGen ε = ∑' n : ℕ, (ε ^ n) • B.fastGenCoeff n := by rfl
theorem summable_norm_fastOp {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d : Fin B.dBar) :
    Summable (fun n : ℕ ↦ ‖(ε ^ n) • B.fastOpCoeff n d‖) :=
  summable_norm_pow_smul_of_bound B.fastGrowthK_pos (fun n ↦ B.norm_fastOpCoeff_le n d) hε
theorem summable_fastOp {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d : Fin B.dBar) :
    Summable (fun n : ℕ ↦ (ε ^ n) • B.fastOpCoeff n d) := (B.summable_norm_fastOp hε d).of_norm
theorem summable_norm_fastGen {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) :
    Summable (fun n : ℕ ↦ ‖(ε ^ n) • B.fastGenCoeff n‖) :=
  summable_norm_pow_smul_of_bound B.fastGrowthK_pos B.norm_fastGenCoeff_le hε
theorem summable_fastGen {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) :
    Summable (fun n : ℕ ↦ (ε ^ n) • B.fastGenCoeff n) := (B.summable_norm_fastGen hε).of_norm
/-- Real analyticity of $\epsilon \mapsto \widehat{J}_d(\epsilon)$ on $(-K^{-1}, K^{-1})$. -/
theorem analyticAt_fastOp {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d : Fin B.dBar) :
    AnalyticAt ℝ (fun x : ℝ ↦ B.fastOp x d) ε :=
  analyticAt_tsum_pow_smul_of_bound B.fastGrowthK_pos (fun n ↦ B.norm_fastOpCoeff_le n d) hε
/-- Real analyticity of $\epsilon \mapsto G(\epsilon)$ on $(-K^{-1}, K^{-1})$. -/
theorem analyticAt_fastGen {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) : AnalyticAt ℝ B.fastGen ε :=
  analyticAt_tsum_pow_smul_of_bound B.fastGrowthK_pos B.norm_fastGenCoeff_le hε
@[simp] theorem fastOp_zero (d : Fin B.dBar) : B.fastOp 0 d = B.J d := by
  rw [fastOp_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
@[simp] theorem fastGen_zero : B.fastGen 0 = 0 := by
  rw [fastGen_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
theorem norm_fastOp_sub_J_le {ε : ℝ} (hε : |ε| ≤ (2 * B.fastGrowthK)⁻¹) (d : Fin B.dBar) :
    ‖B.fastOp ε d - B.J d‖ ≤ 2 * B.fastGrowthM * B.fastGrowthK * |ε| := by
  simpa [fastOp_def] using norm_tsum_pow_smul_sub_zero_le B.fastGrowthK_pos
    (fun n ↦ B.norm_fastOpCoeff_le n d) hε

private def conjTransposeRealCLM (n : Type*) [Fintype n] : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by ext; simp [Complex.real_smul] }
private def traceMulLeftRealCLM {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).restrictScalars ℝ)
private def traceMulRightRealCLM {n : Type*} [Fintype n] (S : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ S)).restrictScalars ℝ)
/-- Every $\widehat{J}_d(\epsilon)$ is Hermitian for all $\epsilon \in \mathbb{R}$. -/
theorem isHermitian_fastOp (ε : ℝ) (d : Fin B.dBar) : (B.fastOp ε d).IsHermitian := by
  rw [fastOp_def]
  by_cases hsum : Summable (fun n : ℕ ↦ (ε ^ n) • B.fastOpCoeff n d)
  · rw [Matrix.IsHermitian]
    change conjTransposeRealCLM G.n (∑' n : ℕ, (ε ^ n) • B.fastOpCoeff n d) = _
    rw [(conjTransposeRealCLM G.n).map_tsum hsum]; refine tsum_congr fun n ↦ ?_
    change ((ε ^ n) • B.fastOpCoeff n d)ᴴ = (ε ^ n) • B.fastOpCoeff n d
    rw [real_smul_matrix, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      (B.isHermitian_fastOpCoeff n d).eq]
  · rw [tsum_eq_zero_of_not_summable hsum]; exact Matrix.isHermitian_zero
/-- Biorthogonality $\mathrm{Tr}(\widehat{J}_d(\epsilon)\mathbf{S}_{d'}) = \delta_{d,d'}$ for
$|\epsilon| < K^{-1}$. -/
theorem trace_fastOp_mul_S {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d d' : Fin B.dBar) :
    (B.fastOp ε d * B.S d').trace = if d = d' then 1 else 0 := by
  change traceMulRightRealCLM (B.S d') (B.fastOp ε d) = _
  rw [fastOp_def, (traceMulRightRealCLM (B.S d')).map_tsum (B.summable_fastOp hε d),
    tsum_eq_single 0]
  · change (((ε ^ 0) • B.fastOpCoeff 0 d) * B.S d').trace = _; simp [B.trace_J_mul_S]
  · intro n hn; change (((ε ^ n) • B.fastOpCoeff n d) * B.S d').trace = 0
    rw [real_smul_matrix, Matrix.smul_mul, Matrix.trace_smul,
      B.trace_fastOpCoeff_mul_S_of_pos (Nat.pos_of_ne_zero hn), smul_zero]
theorem trace_S_mul_fastOp {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d' d : Fin B.dBar) :
    (B.S d' * B.fastOp ε d).trace = if d = d' then 1 else 0 := by
  rw [Matrix.trace_mul_comm, B.trace_fastOp_mul_S hε]
/-- Linear independence over $\mathbb{C}$ of $(\widehat{J}_d(\epsilon))_{d=1}^{\bar{d}}$ for
$|\epsilon| < K^{-1}$. -/
theorem linearIndependent_fastOp {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) :
    LinearIndependent ℂ (B.fastOp ε) := by
  rw [linearIndependent_iff']; intro s c hc d hd
  have htr : ((∑ d' ∈ s, c d' • B.fastOp ε d') * B.S d).trace = 0 := by
    rw [hc, Matrix.zero_mul, Matrix.trace_zero]
  simpa [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    B.trace_fastOp_mul_S hε, hd] using htr

private def realScalarSmulMatrixBilinear (n : Type*) [Fintype n] :
    ℝ →L[ℝ] Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun r ↦
        { toFun := fun M ↦ (r : ℂ) • M, map_add' := smul_add (r : ℂ),
          map_smul' := fun _ _ ↦ by ext; simp [Complex.real_smul, mul_left_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp [Complex.real_smul, mul_assoc] }
    1 (fun _ _ ↦ by simp [norm_smul, Real.norm_eq_abs])
private def realMatrixEntryCLM {m : Type*} [Fintype m] (i j : m) : Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma summable_clm_pow_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) {v : ℕ → E}
    {ε : ℝ} (hv : Summable (fun n : ℕ ↦ ‖(ε ^ n) • v n‖)) :
    Summable (fun n : ℕ ↦ (ε ^ n) • L (v n)) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [← map_smul]; exact L.le_opNorm _) (hv.mul_left ‖L‖)
/-- Exact Heisenberg adjoint invariance for $|\epsilon| < K^{-1}$:
$(\mathcal{L}_0^* + \epsilon\mathcal{L}_1^*)(\widehat{J}_d(\epsilon)) =
\sum_{d'=1}^{\bar{d}} G_{d',d}(\epsilon)\widehat{J}_{d'}(\epsilon)$. -/
theorem lEpsAdj_fastOp {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d : Fin B.dBar) :
    G.lEpsAdj ε (B.fastOp ε d) = ∑ d' : Fin B.dBar, (B.fastGen ε d' d : ℂ) • B.fastOp ε d' := by
  let L0c := (LinearMap.toContinuousLinearMap G.l0Adj).restrictScalars ℝ
  let L1c := (LinearMap.toContinuousLinearMap G.l1Adj).restrictScalars ℝ
  have hsumJ := B.summable_fastOp hε d; have hnormJ := B.summable_norm_fastOp hε d
  have hl0_sum : Summable (fun n : ℕ ↦ (ε ^ n) • G.l0Adj (B.fastOpCoeff n d)) :=
    summable_clm_pow_smul L0c hnormJ
  have hl1_sum : Summable (fun n : ℕ ↦ (ε ^ n) • G.l1Adj (B.fastOpCoeff n d)) :=
    summable_clm_pow_smul L1c hnormJ
  have hl0 : G.l0Adj (B.fastOp ε d) = ∑' n : ℕ, (ε ^ n) • G.l0Adj (B.fastOpCoeff n d) :=
    (L0c.map_tsum hsumJ).trans (tsum_congr fun n ↦ map_smul L0c (ε ^ n) _)
  have hl1_raw : G.l1Adj (B.fastOp ε d) = ∑' n : ℕ, (ε ^ n) • G.l1Adj (B.fastOpCoeff n d) :=
    (L1c.map_tsum hsumJ).trans (tsum_congr fun n ↦ map_smul L1c (ε ^ n) _)
  have hl1 : (ε : ℂ) • G.l1Adj (B.fastOp ε d) =
      ∑' n : ℕ, (ε ^ n) • (if n = 0 then 0 else G.l1Adj (B.fastOpCoeff (n - 1) d)) := by
    rw [← real_smul_matrix, hl1_raw, shift_tsum_pow_smul hl1_sum]
  have hl1_shift : Summable (fun n : ℕ ↦
      (ε ^ n) • (if n = 0 then (0 : Matrix G.n G.n ℂ) else G.l1Adj (B.fastOpCoeff (n - 1) d))) := by
    rw [← summable_nat_add_iff 1]
    simpa [pow_succ, mul_comm ε, smul_smul] using hl1_sum.const_smul ε
  have hLHS : G.lEpsAdj ε (B.fastOp ε d) = ∑' n : ℕ, (ε ^ n) • (G.l0Adj (B.fastOpCoeff n d) +
      if n = 0 then 0 else G.l1Adj (B.fastOpCoeff (n - 1) d)) := by
    rw [TwoScaleGKSL.lEpsAdj_def, LinearMap.add_apply, LinearMap.smul_apply, hl0, hl1,
      ← hl0_sum.tsum_add hl1_shift]; exact tsum_congr fun n ↦ (smul_add _ _ _).symm
  have hentry_norm (d' : Fin B.dBar) : Summable (fun n : ℕ ↦ ‖(ε ^ n) • B.fastGenCoeff n d' d‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (realMatrixEntryCLM d' d).le_opNorm ((ε ^ n) • B.fastGenCoeff n))
      ((B.summable_norm_fastGen hε).mul_left ‖realMatrixEntryCLM d' d‖)
  have hterm (d' : Fin B.dBar) : (B.fastGen ε d' d : ℂ) • B.fastOp ε d' =
      ∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1),
        (B.fastGenCoeff r d' d : ℂ) • B.fastOpCoeff (n - r) d' := by
    have hG_entry : B.fastGen ε d' d = ∑' n : ℕ, (ε ^ n) • B.fastGenCoeff n d' d :=
      (realMatrixEntryCLM d' d).map_tsum (B.summable_fastGen hε)
    rw [hG_entry, fastOp_def]; exact bilinear_tsum_pow_smul_eq (realScalarSmulMatrixBilinear G.n)
      (hentry_norm d') (B.summable_norm_fastOp hε d')
  have hterm_sum (d' : Fin B.dBar) : Summable (fun n : ℕ ↦ (ε ^ n) • ∑ r ∈ Finset.range (n + 1),
      (B.fastGenCoeff r d' d : ℂ) • B.fastOpCoeff (n - r) d') :=
    (summable_norm_bilinear_cauchy (realScalarSmulMatrixBilinear G.n)
      (hentry_norm d') (B.summable_norm_fastOp hε d')).of_norm
  have hRHS : ∑ d' : Fin B.dBar, (B.fastGen ε d' d : ℂ) • B.fastOp ε d' =
      ∑' n : ℕ, (ε ^ n) • ∑ d' : Fin B.dBar, ∑ r ∈ Finset.range (n + 1),
        (B.fastGenCoeff r d' d : ℂ) • B.fastOpCoeff (n - r) d' := by
    simp_rw [hterm]; rw [← Summable.tsum_finsetSum fun d' _ ↦ hterm_sum d']
    exact tsum_congr fun n ↦ (Finset.smul_sum).symm
  rw [hLHS, hRHS]; refine tsum_congr fun n ↦ congrArg ((ε ^ n) • ·) ?_
  cases n with
  | zero =>
    conv_lhs => simp only [↓reduceIte, B.fastOpCoeff_zero, B.l0Adj_J, add_zero]
    symm; refine Finset.sum_eq_zero fun d' _ ↦ ?_
    rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, B.fastGenCoeff_zero_apply,
      Complex.ofReal_zero, zero_smul]
  | succ m =>
    conv_lhs => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hinv : ∑ d'' : Fin B.dBar, ∑ r ∈ Finset.Icc 1 (m + 1),
        (B.fastGenCoeff r d'' d : ℂ) • B.fastOpCoeff (m + 1 - r) d'' =
        G.l0Adj (B.fastOpCoeff (m + 1) d) + G.l1Adj (B.fastOpCoeff m d) :=
      B.fastOpCoeff_invariance_of_pos (Nat.succ_pos m) d
    rw [← hinv]; refine Finset.sum_congr rfl fun d' _ ↦ ?_
    have hrange : Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), B.fastGenCoeff_zero_apply,
      Complex.ofReal_zero, zero_smul, zero_add]

/-! ### Perturbed fast invariant subspace and uniform exponential decay -/

/-- Perturbed fast subspace $\mathcal{F}_\epsilon := \{\rho \mid \forall d,\,
\mathrm{Tr}(\widehat{J}_d(\epsilon)\rho) = 0\}$. -/
def fastSubspace (ε : ℝ) : Submodule ℂ (Matrix G.n G.n ℂ) where
  carrier := {ρ : Matrix G.n G.n ℂ | ∀ d : Fin B.dBar, (B.fastOp ε d * ρ).trace = 0}
  zero_mem' d := by simp
  add_mem' ha hb d := by rw [Matrix.mul_add, Matrix.trace_add, ha d, hb d, add_zero]
  smul_mem' c ρ hρ d := by rw [Matrix.mul_smul, Matrix.trace_smul, hρ d, smul_zero]
@[simp] theorem mem_fastSubspace {ε : ℝ} {ρ : Matrix G.n G.n ℂ} :
    ρ ∈ B.fastSubspace ε ↔ ∀ d : Fin B.dBar, (B.fastOp ε d * ρ).trace = 0 := Iff.rfl
@[simp] theorem fastSubspace_zero : B.fastSubspace 0 = B.fastSubspace0 := by ext ρ; simp
/-- Generator invariance of $\mathcal{F}_\epsilon$ under $\mathcal{L}_0 + \epsilon\mathcal{L}_1$ for
$|\epsilon| < K^{-1}$. -/
theorem lEps_mem_fastSubspace {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) {ρ : Matrix G.n G.n ℂ}
    (hρ : ρ ∈ B.fastSubspace ε) : G.lEps ε ρ ∈ B.fastSubspace ε := by
  rw [mem_fastSubspace] at hρ ⊢; intro d
  rw [← (B.isHermitian_fastOp ε d).eq, ← trace_conjTranspose_mul_frobeniusAdjoint,
    ← G.lEpsAdj_eq_frobeniusAdjoint, B.lEpsAdj_fastOp hε d, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (B.isHermitian_fastOp ε _).eq, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul]; exact Finset.sum_eq_zero fun d' _ ↦ by rw [hρ d', smul_zero]
/-- Semigroup invariance of $\mathcal{F}_\epsilon$ under $\exp(t(\mathcal{L}_0 +
\epsilon\mathcal{L}_1))$ for $|\epsilon| < K^{-1}$ and all $t \in \mathbb{R}$. -/
theorem superopExp_lEps_mem_fastSubspace {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹)
    {ρ : Matrix G.n G.n ℂ} (hρ : ρ ∈ B.fastSubspace ε) (t : ℝ) :
    Matrix.superopExp t (G.lEps ε) ρ ∈ B.fastSubspace ε := by
  let +nondep : CompleteSpace (Matrix G.n G.n ℂ →L[ℂ] Matrix G.n G.n ℂ) :=
    FiniteDimensional.completeSpace ℂ _
  let A := LinearMap.toContinuousLinearMap (G.lEps ε)
  have hpow (k : ℕ) : (((t : ℂ) • A) ^ k) ρ ∈ B.fastSubspace ε := by
    induction k with
    | zero => simpa using hρ
    | succ k ih =>
      rw [pow_succ']; exact (B.fastSubspace ε).smul_mem (t : ℂ) (B.lEps_mem_fastSubspace hε ih)
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • A) ^ k) ρ)
      (Matrix.superopExp t (G.lEps ε) ρ) := by
    rw [Matrix.superopExp_def]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).map
      (ContinuousLinearMap.apply ℂ (Matrix G.n G.n ℂ) ρ)
      (ContinuousLinearMap.apply ℂ _ ρ).continuous).congr_fun fun _ ↦ rfl
  rw [mem_fastSubspace]; intro d; let ev := traceMulLeftRealCLM (B.fastOp ε d)
  exact (hsum.map ev ev.continuous).unique (hasSum_zero.congr_fun fun k ↦
    (B.mem_fastSubspace.mp ((B.fastSubspace ε).smul_mem _ (hpow k))) d)
theorem superopExp_lEps_mem_hermitian_fastSubspace {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹)
    {ρ : Matrix G.n G.n ℂ} (hHerm : ρ.IsHermitian)
    (hfast : ∀ d : Fin B.dBar, (B.fastOp ε d * ρ).trace = 0) (t : ℝ) :
    (Matrix.superopExp t (G.lEps ε) ρ).IsHermitian ∧
      ∀ d : Fin B.dBar, (B.fastOp ε d * Matrix.superopExp t (G.lEps ε) ρ).trace = 0 :=
  ⟨by rw [Matrix.IsHermitian, ← G.superopExp_lEps_conjTranspose, hHerm.eq],
    B.mem_fastSubspace.mp (B.superopExp_lEps_mem_fastSubspace hε (B.mem_fastSubspace.mpr hfast) t)⟩

private def fastProjCLM (ε : ℝ) : Matrix G.n G.n ℂ →L[ℝ] Matrix G.n G.n ℂ :=
  LinearMap.toContinuousLinearMap ((∑ d : Fin B.dBar, ((Matrix.traceLinearMap G.n ℂ ℂ).comp
    (LinearMap.mulLeft ℂ (B.fastOp ε d))).smulRight (B.S d)).restrictScalars ℝ)
private lemma fastProjCLM_apply (ε : ℝ) (ρ : Matrix G.n G.n ℂ) :
    B.fastProjCLM ε ρ = ∑ d : Fin B.dBar, ((B.fastOp ε d * ρ).trace) • B.S d := by
  simp [fastProjCLM]
private def shiftedFastGen0 (G : TwoScaleGKSL) : Matrix G.n G.n ℂ →L[ℝ] Matrix G.n G.n ℂ :=
  (LinearMap.toContinuousLinearMap G.l0).restrictScalars ℝ -
    G.γ₀ • (LinearMap.toContinuousLinearMap G.k0Bar).restrictScalars ℝ
private def shiftedFastGenEps (ε : ℝ) : Matrix G.n G.n ℂ →L[ℝ] Matrix G.n G.n ℂ :=
  (LinearMap.toContinuousLinearMap (G.lEps ε)).restrictScalars ℝ - G.γ₀ • B.fastProjCLM ε
private lemma norm_exp_shiftedFastGen0_le (G : TwoScaleGKSL) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • shiftedFastGen0 G)‖ ≤
      (G.M₀ + 2 * (Fintype.card G.n : ℝ)) * Real.exp (-G.γ₀ * t) := by
  have hM : 0 ≤ G.M₀ := G.hM₀.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ ↦ ?_
  let u : ℝ → Matrix G.n G.n ℂ := fun s ↦
    (Matrix.superopExp s G.l0 ρ - G.k0Bar ρ) + Real.exp (-G.γ₀ * s) • G.k0Bar ρ
  have hu_deriv (s : ℝ) : HasDerivAt u (shiftedFastGen0 G (u s)) s := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ Matrix.superopExp r G.l0 ρ - G.k0Bar ρ)
        (G.l0 (Matrix.superopExp s G.l0 ρ)) s := by
      simpa [superopExp_apply_comm] using
        (Matrix.hasDerivAt_superopExp G.l0 ρ s).sub_const (G.k0Bar ρ)
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-G.γ₀ * r) • G.k0Bar ρ)
        ((Real.exp (-G.γ₀ * s) * (-G.γ₀)) • G.k0Bar ρ) s :=
      (by simpa using ((hasDerivAt_id s).const_mul (-G.γ₀)).exp :
        HasDerivAt (fun r : ℝ ↦ Real.exp (-G.γ₀ * r)) _ s).smul_const (G.k0Bar ρ)
    refine (hd1.add hd2).congr_deriv ?_
    have hl0_u : G.l0 (u s) = G.l0 (Matrix.superopExp s G.l0 ρ) := by simp [u]
    have hk0_u : G.k0Bar (u s) = Real.exp (-G.γ₀ * s) • G.k0Bar ρ := by simp [u]
    change G.l0 (Matrix.superopExp s G.l0 ρ) + (Real.exp (-G.γ₀ * s) * -G.γ₀) • G.k0Bar ρ =
      G.l0 (u s) - G.γ₀ • G.k0Bar (u s)
    rw [hl0_u, hk0_u, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; ring
  have hu0 : u 0 = ρ := by simp [u]
  have heq := eq_exp_smul_of_hasDerivAt (shiftedFastGen0 G) hu_deriv t; rw [hu0] at heq; rw [← heq]
  have h1 : ‖Matrix.superopExp t G.l0 ρ - G.k0Bar ρ‖ ≤ G.M₀ * Real.exp (-G.γ₀ * t) * ‖ρ‖ := by
    simpa [TwoScaleGKSL.l0_def] using G.exp_conv t ht ρ
  have h2 : ‖Real.exp (-G.γ₀ * t) • G.k0Bar ρ‖ ≤
      2 * (Fintype.card G.n : ℝ) * Real.exp (-G.γ₀ * t) * ‖ρ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (G.norm_k0Bar_le ρ) (Real.exp_pos _).le).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private def fastPertConst : ℝ :=
  G.l1Norm + 2 * G.γ₀ * (B.dBar : ℝ) * B.fastGrowthM * B.fastGrowthK + 1
private lemma fastPertConst_pos : 0 < B.fastPertConst := by
  rw [fastPertConst]
  have : 0 ≤ 2 * G.γ₀ * (B.dBar : ℝ) * B.fastGrowthM * B.fastGrowthK :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) G.hγ₀.le) (Nat.cast_nonneg _))
      B.fastGrowthM_pos.le) B.fastGrowthK_pos.le
  linarith [G.l1Norm_nonneg]
private lemma norm_shiftedFastGenEps_sub_le {ε : ℝ} (hε : |ε| ≤ (2 * B.fastGrowthK)⁻¹) :
    ‖B.shiftedFastGenEps ε - shiftedFastGen0 G‖ ≤ B.fastPertConst * |ε| := by
  have hpos := B.fastPertConst_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ ↦ ?_
  have hdiff : (B.shiftedFastGenEps ε - shiftedFastGen0 G) ρ = (ε : ℂ) • G.l1 ρ -
      G.γ₀ • ∑ d : Fin B.dBar, (((B.fastOp ε d - B.J d) * ρ).trace) • B.S d := by
    simp only [shiftedFastGenEps, shiftedFastGen0, sub_apply, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap',
      B.fastProjCLM_apply, TwoScaleGKSL.lEps_def, LinearMap.add_apply, LinearMap.smul_apply,
      B.k0Bar_eq_sum ρ]
    simp_rw [Matrix.sub_mul, Matrix.trace_sub, sub_smul, Finset.sum_sub_distrib, smul_sub]; abel
  rw [hdiff]
  have h1 : ‖(ε : ℂ) • G.l1 ρ‖ ≤ G.l1Norm * |ε| * ‖ρ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm |ε|]
    exact (mul_le_mul_of_nonneg_right (G.norm_l1_apply_le ρ) (abs_nonneg ε)).trans_eq (by ring)
  have h2 : ‖G.γ₀ • ∑ d : Fin B.dBar, (((B.fastOp ε d - B.J d) * ρ).trace) • B.S d‖ ≤
      (2 * G.γ₀ * (B.dBar : ℝ) * B.fastGrowthM * B.fastGrowthK) * |ε| * ‖ρ‖ := by
    rw [norm_smul, Real.norm_of_nonneg G.hγ₀.le]
    have hpt (d : Fin B.dBar) : ‖(((B.fastOp ε d - B.J d) * ρ).trace) • B.S d‖ ≤
        2 * B.fastGrowthM * B.fastGrowthK * |ε| * ‖ρ‖ := by
      rw [norm_smul, B.norm_S d, mul_one]
      have hcs := norm_trace_conjTranspose_mul_le (B.fastOp ε d - B.J d) ρ
      rw [((B.isHermitian_fastOp ε d).sub (B.isHermitian_J d)).eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (B.norm_fastOp_sub_J_le hε d) (norm_nonneg ρ))
    have hsum : ‖∑ d : Fin B.dBar, (((B.fastOp ε d - B.J d) * ρ).trace) • B.S d‖ ≤
        (B.dBar : ℝ) * (2 * B.fastGrowthM * B.fastGrowthK * |ε| * ‖ρ‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d _ ↦ hpt d).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum G.hγ₀.le).trans_eq (by ring)
  have hle_c : G.l1Norm + 2 * G.γ₀ * (B.dBar : ℝ) * B.fastGrowthM * B.fastGrowthK ≤
      B.fastPertConst := by rw [fastPertConst]; linarith
  have : 0 ≤ |ε| * ‖ρ‖ := mul_nonneg (abs_nonneg ε) (norm_nonneg ρ)
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (by nlinarith))

/-- Explicit positive perturbation threshold $\epsilon_0 > 0$ ensuring series convergence and
uniform exponential decay at rate $\gamma_0 / 2$ on $\mathcal{F}_\epsilon$. -/
def fastEpsThreshold : ℝ :=
  min (2 * B.fastGrowthK)⁻¹ (G.γ₀ / (2 * (G.M₀ + 2 * (Fintype.card G.n : ℝ)) * B.fastPertConst))
theorem fastEpsThreshold_pos : 0 < B.fastEpsThreshold := by
  rw [fastEpsThreshold]
  have hK := B.fastGrowthK_pos; have hC := B.fastPertConst_pos; have hγ := G.hγ₀
  have hM : 0 < G.M₀ + 2 * (Fintype.card G.n : ℝ) := by
    have : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _; linarith [G.hM₀]
  exact lt_min (by positivity) (by positivity)
theorem fastEpsThreshold_le_inv_two_mul : B.fastEpsThreshold ≤ (2 * B.fastGrowthK)⁻¹ :=
  min_le_left _ _
theorem fastEpsThreshold_lt_inv : B.fastEpsThreshold < B.fastGrowthK⁻¹ :=
  lt_of_le_of_lt B.fastEpsThreshold_le_inv_two_mul
    (inv_strictAnti₀ B.fastGrowthK_pos (by linarith [B.fastGrowthK_pos]))
/-- Uniform $\epsilon$-independent exponential decay on $\mathcal{F}_\epsilon$ at rate
$\gamma_0 / 2$ for $|\epsilon| \le \epsilon_0$ and $t \ge 0$. -/
theorem norm_superopExp_lEps_le_of_mem_fastSubspace {ε : ℝ} (hε : |ε| ≤ B.fastEpsThreshold)
    {ρ₀ : Matrix G.n G.n ℂ} (hρ₀ : ρ₀ ∈ B.fastSubspace ε) {t : ℝ} (ht : 0 ≤ t) :
    ‖Matrix.superopExp t (G.lEps ε) ρ₀‖ ≤
      (G.M₀ + 2 * (Fintype.card G.n : ℝ)) * Real.exp (-(G.γ₀ / 2) * t) * ‖ρ₀‖ := by
  have hε_two : |ε| ≤ (2 * B.fastGrowthK)⁻¹ := hε.trans B.fastEpsThreshold_le_inv_two_mul
  have hε_lt : |ε| < B.fastGrowthK⁻¹ := lt_of_le_of_lt hε B.fastEpsThreshold_lt_inv
  let u : ℝ → Matrix G.n G.n ℂ := fun s ↦ Matrix.superopExp s (G.lEps ε) ρ₀
  have hu_deriv (s : ℝ) : HasDerivAt u (B.shiftedFastGenEps ε (u s)) s := by
    have hd : HasDerivAt u (G.lEps ε (u s)) s := by
      simpa [u, superopExp_apply_comm] using Matrix.hasDerivAt_superopExp (G.lEps ε) ρ₀ s
    refine hd.congr_deriv ?_; have hmem := B.superopExp_lEps_mem_fastSubspace hε_lt hρ₀ s
    have hP0 : B.fastProjCLM ε (u s) = 0 := by
      rw [B.fastProjCLM_apply]
      exact Finset.sum_eq_zero fun d _ ↦ by rw [(B.mem_fastSubspace.mp hmem) d, zero_smul]
    simp [shiftedFastGenEps, hP0]
  have heq := eq_exp_smul_of_hasDerivAt (B.shiftedFastGenEps ε) hu_deriv t
  simp only [u, Matrix.superopExp_zero, LinearMap.id_apply] at heq; rw [heq]
  let K₀ : ℝ := G.M₀ + 2 * (Fintype.card G.n : ℝ)
  have hK₀ : 0 < K₀ := by
    have : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _; dsimp [K₀]; linarith [G.hM₀]
  let Δ := B.shiftedFastGenEps ε - shiftedFastGen0 G
  have hgron := norm_exp_add_le_of_exp_decay (A₀ := shiftedFastGen0 G) (B := Δ)
    hK₀ (fun _ hr ↦ norm_exp_shiftedFastGen0_le G hr) ht
  rw [add_sub_cancel] at hgron
  have hKB : K₀ * ‖Δ‖ ≤ G.γ₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (B.norm_shiftedFastGenEps_sub_le hε_two) hK₀.le
    have h2 := mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _))
      (mul_pos hK₀ B.fastPertConst_pos).le
    have h3 : (K₀ * B.fastPertConst) * (G.γ₀ / (2 * K₀ * B.fastPertConst)) = G.γ₀ / 2 := by
      field_simp [hK₀.ne', B.fastPertConst_pos.ne']
    linarith
  exact (ContinuousLinearMap.le_opNorm _ ρ₀).trans
    ((mul_le_mul_of_nonneg_right hgron (norm_nonneg ρ₀)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK₀.le) (norm_nonneg ρ₀)))
/-- Perturbed fast-manifold invariance, biorthogonality, and uniform exponential stability for
$|\epsilon| \le \epsilon_0$. -/
theorem lemma_fastInv :
    0 < B.fastEpsThreshold ∧ 0 < G.γ₀ / 2 ∧
      ∀ {ε : ℝ}, |ε| ≤ B.fastEpsThreshold →
        (∀ d : Fin B.dBar, AnalyticAt ℝ (fun x : ℝ ↦ B.fastOp x d) ε) ∧
        (∀ d : Fin B.dBar, (B.fastOp ε d).IsHermitian) ∧
        LinearIndependent ℂ (B.fastOp ε) ∧
        (∀ d d' : Fin B.dBar, (B.fastOp ε d * B.S d').trace = if d = d' then 1 else 0) ∧
        (∀ {ρ : Matrix G.n G.n ℂ}, ρ.IsHermitian →
          (∀ d : Fin B.dBar, (B.fastOp ε d * ρ).trace = 0) →
          ∀ t : ℝ, (Matrix.superopExp t (G.lEps ε) ρ).IsHermitian ∧
            ∀ d : Fin B.dBar, (B.fastOp ε d * Matrix.superopExp t (G.lEps ε) ρ).trace = 0) ∧
        (∀ {ρ₀ : Matrix G.n G.n ℂ}, (∀ d : Fin B.dBar, (B.fastOp ε d * ρ₀).trace = 0) →
          ∀ {t : ℝ}, 0 ≤ t → ‖Matrix.superopExp t (G.lEps ε) ρ₀‖ ≤
            (G.M₀ + 2 * (Fintype.card G.n : ℝ)) * Real.exp (-(G.γ₀ / 2) * t) * ‖ρ₀‖) := by
  refine ⟨B.fastEpsThreshold_pos, half_pos G.hγ₀, fun {ε} hε ↦ ?_⟩
  have hlt : |ε| < B.fastGrowthK⁻¹ := lt_of_le_of_lt hε B.fastEpsThreshold_lt_inv
  exact ⟨fun d ↦ B.analyticAt_fastOp hlt d, fun d ↦ B.isHermitian_fastOp ε d,
    B.linearIndependent_fastOp hlt, fun d d' ↦ B.trace_fastOp_mul_S hlt d d',
    fun hHerm hfast t ↦ B.superopExp_lEps_mem_hermitian_fastSubspace hlt hHerm hfast t,
    fun hfast _ ht ↦ B.norm_superopExp_lEps_le_of_mem_fastSubspace hε
      (B.mem_fastSubspace.mpr hfast) ht⟩
end HermitianQuasiBasis

/-! ### Concrete qubit two-time-scale GKSL witness and mixed-index counterexample -/

section QubitCounterexample
/-- Concrete qubit two-time-scale GKSL system with pure $\sigma_z$-dephasing fast dynamics
($\gamma_0 = 2$, $M_0 = 1$) and $\sigma_x$ drive plus $|1\rangle \to |0\rangle$ damping. -/
abbrev qubitTwoScaleGKSL : TwoScaleGKSL where
  n := Fin 2; ι₀ := Fin 1; H₀ := 0; hH₀ := Matrix.isHermitian_zero
  L₀ := fun _ ↦ Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else -1) else 0
  ι₁ := Fin 1; H₁ := Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0
  hH₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  L₁ := fun _ ↦ Matrix.single 0 1 (1 : ℂ)
  k0Bar := { toFun := fun ρ ↦ Matrix.of fun i j ↦ if i = j then ρ i j else 0
             map_add' := fun X Y ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
             map_smul' := fun c X ↦ by ext i j; by_cases hij : i = j <;> simp [hij] }
  M₀ := 1; hM₀ := zero_lt_one; γ₀ := 2; hγ₀ := by positivity
  exp_conv t _ht ρ := by
    let ℒ := Matrix.gklsGenerator (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (fun _ : Fin 1 ↦ Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else -1) else 0)
    let dρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then ρ i j else 0
    let oρ : Matrix (Fin 2) (Fin 2) ℂ := ρ - dρ
    have hℒ (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
        ℒ X i j = if i = j then 0 else (-2 : ℂ) * X i j := by
      fin_cases i <;> fin_cases j <;>
        simp [ℒ, Matrix.gklsGenerator_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hd : ℒ dρ = (0 : ℂ) • dρ := by ext i j; rw [hℒ]; fin_cases i <;> fin_cases j <;> simp [dρ]
    have ho : ℒ oρ = (-2 : ℂ) • oρ := by
      ext i j; rw [hℒ]; fin_cases i <;> fin_cases j <;> simp [oρ, dρ]
    have hexp : Matrix.superopExp t ℒ ρ - dρ = ((Real.exp (-2 * t) : ℝ) : ℂ) • oρ := by
      conv_lhs => arg 1; arg 2; rw [(add_sub_cancel dρ ρ).symm]
      rw [map_add, Matrix.superopExp_apply_of_eq_smul hd t,
        Matrix.superopExp_apply_of_eq_smul ho t]
      rw [show (t : ℂ) * (-2 : ℂ) = ((-2 * t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]; simp
    have hsq : ‖oρ‖ ^ 2 ≤ ‖ρ‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [oρ, dρ, hij, Complex.normSq_nonneg]
    change ‖Matrix.superopExp t ℒ ρ - dρ‖ ≤ 1 * Real.exp (-2 * t) * ‖ρ‖
    rw [hexp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg oρ, norm_nonneg ρ])
      (Real.exp_pos _).le
/-- Orthonormal Hermitian quasi-equilibrium basis $\mathbf{S}_0 = |0\rangle\langle 0|$,
$\mathbf{S}_1 = |1\rangle\langle 1|$ for the dephasing-driven qubit GKSL model. -/
abbrev qubitQuasiBasis : HermitianQuasiBasis qubitTwoScaleGKSL where
  dBar := 2; S := fun d ↦ Matrix.single d d (1 : ℂ)
  mem_range d := ⟨Matrix.single d d (1 : ℂ), by
    ext i j; fin_cases d <;> fin_cases i <;> fin_cases j <;> simp [qubitTwoScaleGKSL]⟩
  isHermitian d := by ext i j; fin_cases d <;> fin_cases i <;> fin_cases j <;> simp
  trace_mul d d' := by fin_cases d <;> fin_cases d' <;> simp [Matrix.trace]
  span_eq := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨d, h⟩ ↦ h ▸ ⟨Matrix.single d d (1 : ℂ), by
      ext i j; fin_cases d <;> fin_cases i <;> fin_cases j <;> simp [qubitTwoScaleGKSL]⟩)
      fun X ⟨Y, hY⟩ ↦ ?_
    have hdecomp : qubitTwoScaleGKSL.k0Bar Y =
        Y 0 0 • Matrix.single 0 0 (1 : ℂ) + Y 1 1 • Matrix.single 1 1 (1 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitTwoScaleGKSL]
    rw [← hY, hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private lemma qubit_k0BarAdj_eq : qubitTwoScaleGKSL.k0BarAdj = qubitTwoScaleGKSL.k0Bar := by
  symm; rw [TwoScaleGKSL.k0BarAdj_def, eq_frobeniusAdjoint_iff]; intro A B
  simp [qubitTwoScaleGKSL, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
private lemma qubit_J_eq (d : Fin 2) : qubitQuasiBasis.J d = Matrix.single d d (1 : ℂ) := by
  rw [HermitianQuasiBasis.J_def, qubit_k0BarAdj_eq]; exact qubitQuasiBasis.k0Bar_S d
private lemma qubit_r0BarAdj_eq (W : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTwoScaleGKSL.r0BarAdj W =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (1 / 2 : ℂ) * W i j := by
  symm; refine qubitQuasiBasis.r0BarAdj_unique ?_ ?_
  · rw [qubitTwoScaleGKSL.l0Adj_eq_gklsAdjoint, qubit_k0BarAdj_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitTwoScaleGKSL, gklsAdjoint_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro d; fin_cases d <;>
      simp [qubitQuasiBasis, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
/-- Counterexample showing that the row-indexed first-order matrix $G^{(1)}_{\mathrm{row}}(d, d') =
\mathrm{Re}\,\mathrm{Tr}(\mathbf{S}_{d'}\mathcal{L}_1^*(\mathbf{J}_d))$ is asymmetric on the qubit
two-time-scale GKSL model and, if substituted into the second-order operator recurrence for $d = 0$,
violates order-$\epsilon^2$ Heisenberg adjoint invariance. -/
theorem qubit_sec4_mixed_index_counterexample :
    let G1_row : Fin 2 → Fin 2 → ℝ := fun d d' ↦
      ((qubitQuasiBasis.S d' * qubitTwoScaleGKSL.l1Adj (qubitQuasiBasis.J d)).trace).re
    let J2_mixed : Matrix (Fin 2) (Fin 2) ℂ :=
      qubitTwoScaleGKSL.r0BarAdj (qubitTwoScaleGKSL.l1Adj (qubitQuasiBasis.fastOpCoeff 1 0) -
        ∑ d'' : Fin 2, (G1_row d'' 0 : ℂ) • qubitQuasiBasis.fastOpCoeff 1 d'')
    G1_row 0 1 = 1 ∧ G1_row 1 0 = 0 ∧
      qubitTwoScaleGKSL.l0Adj J2_mixed +
          qubitTwoScaleGKSL.l1Adj (qubitQuasiBasis.fastOpCoeff 1 0) ≠
        ∑ d'' : Fin 2, ((G1_row 0 d'' : ℂ) • qubitQuasiBasis.fastOpCoeff 1 d'' +
          ((qubitQuasiBasis.S d'' *
            qubitTwoScaleGKSL.l1Adj (qubitQuasiBasis.fastOpCoeff 1 0)).trace) •
            qubitQuasiBasis.J d'') := by
  intro G1_row J2_mixed
  have hG01 : G1_row 0 1 = 1 := by
    dsimp only [G1_row]; rw [qubit_J_eq, qubitTwoScaleGKSL.l1Adj_eq_gklsAdjoint]
    simp [qubitTwoScaleGKSL, gklsAdjoint_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hG10 : G1_row 1 0 = 0 := by
    dsimp only [G1_row]; rw [qubit_J_eq, qubitTwoScaleGKSL.l1Adj_eq_gklsAdjoint]
    simp [qubitTwoScaleGKSL, gklsAdjoint_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hG01, hG10, fun heq ↦ ?_⟩
  set U := qubitTwoScaleGKSL.l1Adj (qubitQuasiBasis.fastOpCoeff 1 0)
  have hkJ1 (d'' : Fin 2) : qubitTwoScaleGKSL.k0BarAdj (qubitQuasiBasis.fastOpCoeff 1 d'') = 0 :=
    qubitQuasiBasis.k0BarAdj_fastOpCoeff_of_pos Nat.one_pos d''
  have hl0J2 : qubitTwoScaleGKSL.l0Adj J2_mixed + U =
      (∑ d'' : Fin 2, (G1_row d'' 0 : ℂ) • qubitQuasiBasis.fastOpCoeff 1 d'') +
        ∑ d'' : Fin 2, (qubitQuasiBasis.S d'' * U).trace • qubitQuasiBasis.J d'' := by
    change qubitTwoScaleGKSL.l0Adj (qubitTwoScaleGKSL.r0BarAdj
      (U - ∑ d'' : Fin 2, (G1_row d'' 0 : ℂ) • qubitQuasiBasis.fastOpCoeff 1 d'')) + U = _
    rw [qubitTwoScaleGKSL.l0Adj_r0BarAdj, map_sub, map_sum]
    have hk0_sum : ∑ x : Fin 2,
        qubitTwoScaleGKSL.k0BarAdj ((G1_row x 0 : ℂ) • qubitQuasiBasis.fastOpCoeff 1 x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [map_smul, hkJ1 x, smul_zero]
    rw [hk0_sum, sub_zero, qubitQuasiBasis.k0BarAdj_eq_sum U]; abel
  rw [hl0J2, Finset.sum_add_distrib] at heq; have hsum_eq := add_right_cancel heq
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hG10, hG01,
    Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, add_zero] at hsum_eq
  have hJ11_zero : qubitQuasiBasis.fastOpCoeff 1 1 = 0 := by simpa using hsum_eq.symm
  have hJ11_val : (qubitQuasiBasis.fastOpCoeff 1 1 0 1).im = 1 / 2 := by
    rw [qubitQuasiBasis.fastOpCoeff_one 1, qubit_r0BarAdj_eq, qubit_J_eq,
      qubitTwoScaleGKSL.l1Adj_eq_gklsAdjoint]
    simp [qubitTwoScaleGKSL, gklsAdjoint_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hJ11_zero] at hJ11_val; norm_num at hJ11_val
end QubitCounterexample
end Papers.arxiv_2303_17308
