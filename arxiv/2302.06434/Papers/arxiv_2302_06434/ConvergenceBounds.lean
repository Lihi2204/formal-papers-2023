module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Medvedovsky, Eran Treister, Tirza
   Routtenberg, "Efficient Graph Laplacian Estimation by Proximal Newton", arXiv:2302.06434
   (v3), https://arxiv.org/abs/2302.06434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2302_06434.NewtonParameterization
public import Papers.arxiv_2302_06434.Theorem1

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Spectral Bounds, Sublevel Compactness, and Hessian Bounds (`arXiv:2302.06434v3`)

Trace coercivity (`\eqref{eq:traceBound}`), log-determinant upper bounds (`\eqref{41}`),
continuity of the MCP objective on the positive-definite cone, compact sublevel sets with uniform
two-sided spectral bounds `\beta_1 I \preceq L + J \preceq \beta_2 I`, and uniform Kronecker
Hessian upper bounds for Medvedovsky–Treister–Routtenberg
(`arXiv:2302.06434v3`).

## Main declarations

- `trace_mul_eq_dotProduct_laplacianParamAdjoint`, `trace_laplacianParam_eq_two_mul_sum`,
  `trace_bound_of_adjoint_pos`: inner-product identity and coercivity lower bound
  (`\eqref{eq:traceBound}`).
- `log_pseudoDet_le_of_mem_connected`, `log_det_add_Jmat_le`: pseudo-determinant and determinant
  growth bounds `\log |L|_+ \le (p - 1)\log(\lambda_{\max}(L))` on `\mathcal{L}` and
  `\log |L + J| \le (p - 1)\log(\lambda_{\max}(L) + 1)` on `\mathcal{F}` (`\eqref{41}`).
- `sublevelSet`, `continuous_mcpScalar`, `continuous_mcpMatrixPenalty`,
  `continuousOn_mcpObj_posDef`, `isClosed_feasibleLaplacianSet`: sublevel set `\mathcal{R}` and
  continuity/closedness results.
- `frobenius_norm_sq_eq_vec_dotProduct`, `kronecker_quadratic_bound`, `lemma1_spectral_bounds`:
  positive definiteness, uniform two-sided spectral sandwich `\beta_1 I \preceq L + J \preceq
  \beta_2 I`, compactness of the sublevel set, and Kronecker Hessian upper bound.

## Source correspondence

Corresponds to Appendix D.2 (`\label{sec10:spectral}`, lines 997–1032) of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md` for the standing positivity
assumption `\eqref{eq:assumption}` (`[\mathcal{P}^*(S)]_k > 0`) required in
`\label{lem:bounds}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Kronecker InnerProductSpace

/-! ### 1. Laplacian Parameterization Trace Identity and Coercivity -/

section TraceCoercivity

/-- Inner-product identity `\mathrm{Tr}(L S) = \langle w, \mathcal{P}^*(S)\rangle` when
`L = \mathcal{P}(w)`. -/
theorem trace_mul_eq_dotProduct_laplacianParamAdjoint {p : ℕ}
    {L S : Matrix (Fin p) (Fin p) ℝ} {w : Fin (p * (p - 1) / 2) → ℝ}
    (hLw : L = laplacianParam p w) :
    (L * S).trace = w ⬝ᵥ laplacianParamAdjoint p S := by
  rw [hLw, trace_laplacianParam_mul_eq_dotProduct]

/-- Trace of `\mathcal{P}(w)` equals twice the sum of edge weights `2 \sum_k w_k`. -/
lemma trace_laplacianParam_eq_two_mul_sum (p : ℕ) (w : Fin (p * (p - 1) / 2) → ℝ) :
    (laplacianParam p w).trace = 2 * ∑ k : Fin (p * (p - 1) / 2), w k := by
  have h1 :
      (laplacianParam p w).trace =
        ((laplacianParam p w) * (1 : Matrix (Fin p) (Fin p) ℝ)).trace := by
    rw [Matrix.mul_one]
  rw [h1, trace_laplacianParam_mul_eq_dotProduct]
  have hadj : laplacianParamAdjoint p (1 : Matrix (Fin p) (Fin p) ℝ) = fun _ ↦ 2 := by
    ext k
    have hne : ((lowerTriEquiv p).symm k).1.1 ≠ ((lowerTriEquiv p).symm k).1.2 :=
      ((lowerTriEquiv p).symm k).2.ne'
    simp [laplacianParamAdjoint_apply, hne, hne.symm]
    norm_num
  rw [hadj]
  simp [dotProduct, ← Finset.sum_mul, mul_comm]

/-- Trace coercivity bound (`\eqref{eq:traceBound}`): if `v_{\min} \le [\mathcal{P}^*(S)]_k` for
all `k` and `w \ge 0`, then `v_{\min} \sum_k w_k \le \mathrm{Tr}(\mathcal{P}(w) S)` and
`\frac{1}{2} v_{\min} \mathrm{Tr}(\mathcal{P}(w)) \le \mathrm{Tr}(\mathcal{P}(w) S)`. -/
theorem trace_bound_of_adjoint_pos {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {w : Fin (p * (p - 1) / 2) → ℝ} {vmin : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hv : ∀ k, vmin ≤ laplacianParamAdjoint p S k) :
    vmin * (∑ k, w k) ≤ ((laplacianParam p w) * S).trace ∧
      (1 / 2 : ℝ) * vmin * (laplacianParam p w).trace ≤ ((laplacianParam p w) * S).trace := by
  have hsum : vmin * (∑ k, w k) ≤ ((laplacianParam p w) * S).trace := by
    rw [trace_laplacianParam_mul_eq_dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [mul_comm vmin (w k)]
      exact mul_le_mul_of_nonneg_left (hv k) (hw k)
  refine ⟨hsum, ?_⟩
  rw [trace_laplacianParam_eq_two_mul_sum]
  linarith

end TraceCoercivity

/-! ### 2. Spectral and Log-Determinant Bounds on Feasible Laplacians -/

section SpectralBounds

private lemma maxEigenvalue_Jmat_le_one {p : ℕ} (hp : 0 < p) [Nonempty (Fin p)] :
    Matrix.IsHermitian.maxEigenvalue (isHermitian_Jmat p) ≤ 1 := by
  have hJ : (Jmat p).IsHermitian := isHermitian_Jmat p
  obtain ⟨i, hi⟩ := Matrix.IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue hJ |>.1
  rw [← hi]
  set v : Fin p → ℝ := (Matrix.IsHermitian.eigenvectorBasis hJ i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hn := (Matrix.IsHermitian.eigenvectorBasis hJ).norm_eq_one i
    have hsq : ‖Matrix.IsHermitian.eigenvectorBasis hJ i‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, dotProduct, Real.norm_eq_abs, sq]
    linarith [sq_eq_one_iff.mpr (Or.inl hn)]
  have heig : Matrix.IsHermitian.eigenvalues hJ i = v ⬝ᵥ Jmat p *ᵥ v := by
    have hv := Matrix.IsHermitian.mulVec_eigenvectorBasis hJ i
    have hdot : v ⬝ᵥ (Jmat p *ᵥ v) =
        v ⬝ᵥ ((Matrix.IsHermitian.eigenvalues hJ i : ℝ) • v) := by
      change v ⬝ᵥ (Jmat p *ᵥ (Matrix.IsHermitian.eigenvectorBasis hJ i).ofLp) = _
      rw [hv]
    rw [hdot, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  rw [heig]
  have hquad : v ⬝ᵥ Jmat p *ᵥ v = (p : ℝ)⁻¹ * (∑ k : Fin p, v k) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Jmat_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hquad]
  have hcs : (∑ k : Fin p, v k) ^ 2 ≤ (p : ℝ) * ∑ k : Fin p, v k ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin p ↦ (1 : ℝ)) v
  have hsum_sq : ∑ k : Fin p, v k ^ 2 = 1 := by
    simpa [dotProduct, sq] using hv_norm
  rw [hsum_sq, mul_one] at hcs
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  calc (p : ℝ)⁻¹ * (∑ k : Fin p, v k) ^ 2
      ≤ (p : ℝ)⁻¹ * p := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hp_pos.le)
    _ = 1 := inv_mul_cancel₀ hp_pos.ne'

private lemma exists_eigenvalue_add_Jmat_eq_one {p : ℕ} (hp : 0 < p)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ feasibleLaplacianSet p)
    (hLJ : (L + Jmat p).IsHermitian) :
    ∃ i₀ : Fin p, Matrix.IsHermitian.eigenvalues hLJ i₀ = 1 := by
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (1 : Fin p → ℝ)
  set b := Matrix.IsHermitian.eigenvectorBasis hLJ
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval : u.ofLp ⟨0, hp⟩ = 0 := congr_fun (congrArg WithLp.ofLp h0) ⟨0, hp⟩
    simp [u] at hval
  have hsum_ne : ∑ i : Fin p, ‖(b.repr u).ofLp i‖ ^ 2 ≠ 0 := by
    rw [← EuclideanSpace.norm_sq_eq (b.repr u), LinearIsometryEquiv.norm_map]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hcoeff_ne : (b.repr u).ofLp i₀ ≠ 0 := by
    intro h0
    exact hi₀ (by simp [h0])
  have hmul_u : (L + Jmat p) *ᵥ (1 : Fin p → ℝ) = 1 := by
    rw [Matrix.add_mulVec, hL.2.2, Jmat_mulVec_one p hp, zero_add]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hLJ
  have h1 : ⟪b i₀, (L + Jmat p).toEuclideanLin u⟫_ℝ = (b.repr u).ofLp i₀ := by
    have hlin : (L + Jmat p).toEuclideanLin u = u := by
      apply WithLp.ofLp_injective 2
      exact hmul_u
    rw [hlin, b.repr_apply_apply]
  have h2 : ⟪b i₀, (L + Jmat p).toEuclideanLin u⟫_ℝ =
      Matrix.IsHermitian.eigenvalues hLJ i₀ * (b.repr u).ofLp i₀ := by
    rw [← hsym (b i₀) u]
    have hmul_b : (L + Jmat p).toEuclideanLin (b i₀) =
        Matrix.IsHermitian.eigenvalues hLJ i₀ • b i₀ := by
      apply WithLp.ofLp_injective 2
      exact Matrix.IsHermitian.mulVec_eigenvectorBasis hLJ i₀
    rw [hmul_b, real_inner_smul_left, b.repr_apply_apply]
  refine ⟨i₀, ?_⟩
  have heq : Matrix.IsHermitian.eigenvalues hLJ i₀ * (b.repr u).ofLp i₀ =
      1 * (b.repr u).ofLp i₀ := by
    linarith
  exact mul_right_cancel₀ hcoeff_ne heq

/-- Log-pseudo-determinant upper bound (`\eqref{41}`): for `2 \le p` and
`L \in \mathcal{L}`, `\log |L|_+ \le (p - 1) \log(\lambda_{\max}(L))`. -/
theorem log_pseudoDet_le_of_mem_connected {p : ℕ} (hp : 2 ≤ p) {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ connectedLaplacianSet p) :
    ∀ [Nonempty (Fin p)],
      Real.log (Matrix.pseudoDet L) ≤
        (p - 1 : ℝ) * Real.log
          (Matrix.IsHermitian.maxEigenvalue
            (Matrix.isHermitian_iff_isSymm.mpr
              (connectedLaplacianSet_subset_feasibleLaplacianSet p hL).1)) := by
  intro _
  have hL_herm : L.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (connectedLaplacianSet_subset_feasibleLaplacianSet p hL).1
  set nzEigs : Finset (Fin p) := Finset.univ.filter (fun i ↦ hL_herm.eigenvalues i ≠ 0)
  have hcard : nzEigs.card = p - 1 := by
    have hrk := hL_herm.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype] at hrk
    simpa [nzEigs, hL.2.2.2] using hrk.symm
  have hpdet_eq : Matrix.pseudoDet L = ∏ i ∈ nzEigs, hL_herm.eigenvalues i := by
    simpa [nzEigs] using Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hL_herm
  have hpdet_le : Matrix.pseudoDet L ≤ (Matrix.IsHermitian.maxEigenvalue hL_herm) ^ (p - 1) := by
    rw [hpdet_eq]
    calc ∏ i ∈ nzEigs, hL_herm.eigenvalues i
        ≤ ∏ _i ∈ nzEigs, Matrix.IsHermitian.maxEigenvalue hL_herm :=
          Finset.prod_le_prod₀ (fun i _ ↦ hL.1.eigenvalues_nonneg i) fun i _ ↦
            Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hL_herm i
      _ = (Matrix.IsHermitian.maxEigenvalue hL_herm) ^ nzEigs.card := Finset.prod_const _
      _ = (Matrix.IsHermitian.maxEigenvalue hL_herm) ^ (p - 1) := by rw [hcard]
  calc Real.log (Matrix.pseudoDet L)
      ≤ Real.log ((Matrix.IsHermitian.maxEigenvalue hL_herm) ^ (p - 1)) :=
        Real.log_le_log hL.1.pseudoDet_pos hpdet_le
    _ = ((p - 1 : ℕ) : ℝ) * Real.log (Matrix.IsHermitian.maxEigenvalue hL_herm) :=
        Real.log_pow _ _
    _ = (p - 1 : ℝ) * Real.log (Matrix.IsHermitian.maxEigenvalue hL_herm) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]

/-- Log-determinant upper bound (`\eqref{41}`): for `2 \le p` and `L \in \mathcal{F}` with
`L + J \succ 0`, `\log |L + J| \le (p - 1) \log(\lambda_{\max}(L) + 1)`. -/
theorem log_det_add_Jmat_le {p : ℕ} (hp : 2 ≤ p) {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) (hpd : (L + Jmat p).PosDef) :
    ∀ [Nonempty (Fin p)],
      Real.log (L + Jmat p).det ≤
        (p - 1 : ℝ) * Real.log
          (Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hL.1) + 1) := by
  intro _
  have hL_herm : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL.1
  have hLJ : (L + Jmat p).IsHermitian := hpd.isHermitian
  have hL_psd : L.PosSemidef := feasibleLaplacianSet_posSemidef hL
  have hL_max_nonneg : 0 ≤ Matrix.IsHermitian.maxEigenvalue hL_herm :=
    (Matrix.IsHermitian.posSemidef_iff_minEigenvalue_nonneg hL_herm |>.mp hL_psd).trans
      (Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue hL_herm)
  have hbase_pos : 0 < Matrix.IsHermitian.maxEigenvalue hL_herm + 1 := by linarith
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_add_Jmat_eq_one (by omega) hL hLJ
  have heig_le : ∀ i : Fin p,
      Matrix.IsHermitian.eigenvalues hLJ i ≤ Matrix.IsHermitian.maxEigenvalue hL_herm + 1 := by
    intro i
    have hle := Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hLJ i
    have hadd := Matrix.IsHermitian.maxEigenvalue_add_le hL_herm (isHermitian_Jmat p)
    have hJ1 := maxEigenvalue_Jmat_le_one (p := p) (by omega)
    have hcongr : Matrix.IsHermitian.maxEigenvalue hLJ =
        Matrix.IsHermitian.maxEigenvalue (hL_herm.add (isHermitian_Jmat p)) := rfl
    linarith
  have hdet_eq : (L + Jmat p).det = ∏ i : Fin p, Matrix.IsHermitian.eigenvalues hLJ i := by
    simpa using Matrix.IsHermitian.det_eq_prod_eigenvalues hLJ
  have hdet_le : (L + Jmat p).det ≤ (Matrix.IsHermitian.maxEigenvalue hL_herm + 1) ^ (p - 1) := by
    rw [hdet_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, one_mul]
    calc ∏ i ∈ Finset.univ.erase i₀, Matrix.IsHermitian.eigenvalues hLJ i
        ≤ ∏ _i ∈ Finset.univ.erase i₀, (Matrix.IsHermitian.maxEigenvalue hL_herm + 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hpd.eigenvalues_pos i).le) fun i _ ↦ heig_le i
      _ = (Matrix.IsHermitian.maxEigenvalue hL_herm + 1) ^ (Finset.univ.erase i₀).card :=
          Finset.prod_const _
      _ = (Matrix.IsHermitian.maxEigenvalue hL_herm + 1) ^ (p - 1) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  calc Real.log (L + Jmat p).det
      ≤ Real.log ((Matrix.IsHermitian.maxEigenvalue hL_herm + 1) ^ (p - 1)) :=
        Real.log_le_log hpd.det_pos hdet_le
    _ = ((p - 1 : ℕ) : ℝ) * Real.log (Matrix.IsHermitian.maxEigenvalue hL_herm + 1) :=
        Real.log_pow _ _
    _ = (p - 1 : ℝ) * Real.log (Matrix.IsHermitian.maxEigenvalue hL_herm + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]

/-- Sublevel set `\mathcal{R} = \{L \in \mathcal{F} : F(L) \le F(L_0)\}`. -/
def sublevelSet (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L₀ : Matrix (Fin p) (Fin p) ℝ) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {L ∈ feasibleLaplacianSet p | mcpObjEReal p S γ lam L ≤ mcpObjEReal p S γ lam L₀}

/-- Definitional expansion of `sublevelSet`. -/
theorem sublevelSet_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    (L₀ : Matrix (Fin p) (Fin p) ℝ) :
    sublevelSet p S γ lam L₀ =
      {L ∈ feasibleLaplacianSet p | mcpObjEReal p S γ lam L ≤ mcpObjEReal p S γ lam L₀} := by
  unfold sublevelSet
  rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp]
theorem mem_sublevelSet_iff {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {γ lam : ℝ}
    {L₀ L : Matrix (Fin p) (Fin p) ℝ} :
    L ∈ sublevelSet p S γ lam L₀ ↔
      L ∈ feasibleLaplacianSet p ∧ mcpObjEReal p S γ lam L ≤ mcpObjEReal p S γ lam L₀ := by
  rw [sublevelSet_def]
  rfl

/-- Continuity of the scalar MCP penalty `mcpScalar γ lam`. -/
theorem continuous_mcpScalar (γ lam : ℝ) : Continuous (mcpScalar γ lam) := by
  have heq : mcpScalar γ lam = fun x ↦
      if |x| ≤ γ * lam then lam * |x| - x ^ 2 / (2 * γ) else (1 / 2 : ℝ) * γ * lam ^ 2 := by
    ext x
    exact mcpScalar_def γ lam x
  rw [heq]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_abs continuous_const ?_
  intro x hx
  by_cases hγ : γ = 0
  · subst hγ
    have hx0 : |x| = 0 := by simpa using hx
    simp [hx0]
  · have hxsq : x ^ 2 = (γ * lam) ^ 2 := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ = (γ * lam) ^ 2 := by rw [hx]
    rw [hx, hxsq]
    field_simp [hγ]
    ring

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hfin : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hfin Finset.univ

/-- Continuity of the matrix MCP penalty `mcpMatrixPenalty γ lam` on `Matrix (Fin p) (Fin p) ℝ`. -/
theorem continuous_mcpMatrixPenalty (p : ℕ) (γ lam : ℝ) :
    Continuous (mcpMatrixPenalty (n := Fin p) γ lam) := by
  have heq : mcpMatrixPenalty (n := Fin p) γ lam = fun L ↦
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then mcpScalar γ lam (L i j) else 0 := by
    ext L
    exact mcpMatrixPenalty_def γ lam L
  rw [heq]
  refine continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦ ?_
  by_cases hij : i ≠ j
  · have hfun :
        (fun L : Matrix (Fin p) (Fin p) ℝ ↦ if i ≠ j then mcpScalar γ lam (L i j) else 0) =
          fun L ↦ mcpScalar γ lam (L i j) := by
      ext L; split_ifs; rfl
    rw [hfun]
    exact (continuous_mcpScalar γ lam).comp ((continuous_apply j).comp (continuous_apply i))
  · have hfun :
        (fun L : Matrix (Fin p) (Fin p) ℝ ↦ if i ≠ j then mcpScalar γ lam (L i j) else 0) =
          fun _ ↦ 0 := by
      ext L; split_ifs; rfl
    rw [hfun]
    exact continuous_const

/-- Continuity of `mcpObj p S γ lam` on `{L | (L + Jmat p).PosDef}`. -/
theorem continuousOn_mcpObj_posDef (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ) :
    ContinuousOn (mcpObj p S γ lam) {L : Matrix (Fin p) (Fin p) ℝ | (L + Jmat p).PosDef} := by
  intro L hL
  have hdet : (L + Jmat p).det ≠ 0 := hL.det_pos.ne'
  have htr : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M * S).trace) L :=
    (continuous_id.mul continuous_const).matrix_trace.continuousAt
  have hlog : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ Real.log (M + Jmat p).det) L :=
    ((continuous_id.add continuous_const).matrix_det.continuousAt).log hdet
  have hpen : ContinuousAt (mcpMatrixPenalty (n := Fin p) γ lam) L :=
    (continuous_mcpMatrixPenalty p γ lam).continuousAt
  have hobj : ContinuousAt (mcpObj p S γ lam) L := by
    have heq : mcpObj p S γ lam = fun M ↦
        (M * S).trace - Real.log (M + Jmat p).det + mcpMatrixPenalty (n := Fin p) γ lam M := by
      ext M
      rw [mcpObj_def, smoothObj_def]
    rw [heq]
    exact (htr.sub hlog).add hpen
  exact hobj.continuousWithinAt

/-- Closedness of the relaxed feasible Laplacian cone `\mathcal{F}`. -/
theorem isClosed_feasibleLaplacianSet (p : ℕ) : IsClosed (feasibleLaplacianSet p) := by
  have heq : feasibleLaplacianSet p =
      (⋂ i : Fin p, ⋂ j : Fin p, {L : Matrix (Fin p) (Fin p) ℝ | L j i = L i j}) ∩
        ((⋂ i : Fin p, ⋂ j : Fin p, ⋂ (_ : i ≠ j), {L : Matrix (Fin p) (Fin p) ℝ | L i j ≤ 0}) ∩
          (⋂ i : Fin p, {L : Matrix (Fin p) (Fin p) ℝ | (L *ᵥ 1) i = 0})) := by
    ext L
    simp only [mem_feasibleLaplacianSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ h1.apply i j, h2, fun i ↦ congr_fun h3 i⟩, ?_⟩
    rintro ⟨h1, h2, h3⟩
    exact ⟨Matrix.ext fun i j ↦ h1 i j, h2, funext h3⟩
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
    · exact (continuous_apply i).comp (continuous_apply j)
    · exact (continuous_apply j).comp (continuous_apply i)
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_le ?_ ?_
    · exact (continuous_apply j).comp (continuous_apply i)
    · exact continuous_const
  · refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    exact (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)

private lemma isCompact_sublevelSet_of_entry_bound {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {γ lam : ℝ} {L₀ : Matrix (Fin p) (Fin p) ℝ} (hL₀pd : (L₀ + Jmat p).PosDef) {B : ℝ}
    (hbound : ∀ L ∈ sublevelSet p S γ lam L₀, ∀ i j : Fin p, |L i j| ≤ B) :
    IsCompact (sublevelSet p S γ lam L₀) := by
  set F₀ := mcpObj p S γ lam L₀
  have hF₀ : mcpObjEReal p S γ lam L₀ = (F₀ : EReal) := by
    rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hL₀pd, ← mcpObj_eq_regularizedObj]
  have hclosed : IsClosed (sublevelSet p S γ lam L₀) := by
    have hsub_eq : sublevelSet p S γ lam L₀ =
        feasibleLaplacianSet p ∩
          ({L : Matrix (Fin p) (Fin p) ℝ | (L + Jmat p).PosSemidef} ∩
            {L : Matrix (Fin p) (Fin p) ℝ |
              Real.exp (-(F₀ - ((L * S).trace + mcpMatrixPenalty γ lam L))) ≤
                (L + Jmat p).det}) := by
      ext L
      simp only [mem_sublevelSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, hF₀]
      refine and_congr_right fun _ ↦ ?_
      rw [mcpObjEReal_def, regularizedObjEReal_def]
      set a : ℝ := (L * S).trace + mcpMatrixPenalty γ lam L
      have hadd : ((L * S).trace : EReal) + Matrix.negLogDetEReal (L + Jmat p) +
          (mcpMatrixPenalty γ lam L : EReal) =
          (a : EReal) + Matrix.negLogDetEReal (L + Jmat p) := by
        rw [EReal.coe_add]
        ac_rfl
      rw [hadd]
      have hle_iff : (a : EReal) + Matrix.negLogDetEReal (L + Jmat p) ≤ (F₀ : EReal) ↔
          Matrix.negLogDetEReal (L + Jmat p) ≤ ((F₀ - a : ℝ) : EReal) := by
        cases h : Matrix.negLogDetEReal (L + Jmat p) using EReal.rec with
        | bot => simp
        | coe r =>
          rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
          constructor <;> intro h' <;> linarith
        | top =>
          rw [EReal.coe_add_top, top_le_iff, top_le_iff]
          exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_top _)
      rw [hle_iff, Matrix.negLogDetEReal_le_coe_iff]
    rw [hsub_eq]
    refine (isClosed_feasibleLaplacianSet p).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_setOfPred_posSemidef.preimage (continuous_id.add continuous_const)
    · refine isClosed_le ?_ ?_
      · have hcont_a : Continuous (fun L : Matrix (Fin p) (Fin p) ℝ ↦
            (L * S).trace + mcpMatrixPenalty γ lam L) :=
          (continuous_id.mul continuous_const).matrix_trace.add
            (continuous_mcpMatrixPenalty p γ lam)
        exact Real.continuous_exp.comp (continuous_const.sub hcont_a).neg
      · exact continuous_id.matrix_det.comp (continuous_id.add continuous_const)
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin p ↦ Set.univ.pi fun _ : Fin p ↦ Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun L hL i _ j _ ↦ abs_le.mp (hbound L hL i j)

section HessianBound

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm `‖V‖_F^2` equals the vectorized dot product `V.\mathrm{vec} \cdot
V.\mathrm{vec}`. -/
theorem frobenius_norm_sq_eq_vec_dotProduct {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) :
    ‖V‖ ^ 2 = V.vec ⬝ᵥ V.vec := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [dotProduct, Matrix.vec]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- If `Q \succ 0` has largest eigenvalue `\le c` (`c \ge 0`), then `Q \otimes Q \preceq c^2 I`
and `\mathrm{vec}(V)^T (Q \otimes Q) \mathrm{vec}(V) \le c^2 \|V\|_F^2` for all `V`. -/
theorem kronecker_quadratic_bound {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hmax : ∀ [Nonempty (Fin p)], Matrix.IsHermitian.maxEigenvalue hQ.isHermitian ≤ c) :
    ((c ^ 2) • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - Q ⊗ₖ Q).PosSemidef ∧
      ∀ V : Matrix (Fin p) (Fin p) ℝ,
        V.vec ⬝ᵥ (Q ⊗ₖ Q) *ᵥ V.vec ≤ c ^ 2 * ‖V‖ ^ 2 := by
  by_cases hp : p = 0
  · subst hp
    have hV0 : ∀ V : Matrix (Fin 0) (Fin 0) ℝ,
        V.vec ⬝ᵥ (Q ⊗ₖ Q) *ᵥ V.vec ≤ c ^ 2 * ‖V‖ ^ 2 := by
      intro V
      simp [dotProduct, Matrix.frobenius_norm_def]
    refine ⟨?_, hV0⟩
    have hH : ((c ^ 2) • (1 : Matrix (Fin 0 × Fin 0) (Fin 0 × Fin 0) ℝ) - Q ⊗ₖ Q).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext a
      exact a.1.elim0
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ by
      simp [dotProduct]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
  have hQ_herm : Q.IsHermitian := hQ.isHermitian
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_herm
  set b := Matrix.IsHermitian.eigenvectorBasis hQ_herm
  let U : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k i ↦ (b i).ofLp k
  have hUTU : Uᵀ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U]
    have hinner : ⟪b i, b j⟫_ℝ = ∑ k : Fin p, (b i).ofLp k * (b j).ofLp k := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← hinner, orthonormal_iff_ite.mp b.orthonormal i j, Matrix.one_apply]
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have hQU : Q * U = U * Matrix.diagonal (Matrix.IsHermitian.eigenvalues hQ_herm) := by
    ext k j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, U]
    have hv := congr_fun (Matrix.IsHermitian.mulVec_eigenvectorBasis hQ_herm j) k
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hv
  have hUTQU : Uᵀ * Q * U = Matrix.diagonal (Matrix.IsHermitian.eigenvalues hQ_herm) := by
    rw [Matrix.mul_assoc, hQU, ← Matrix.mul_assoc, hUTU, Matrix.one_mul]
  have hV_bound : ∀ V : Matrix (Fin p) (Fin p) ℝ,
      V.vec ⬝ᵥ (Q ⊗ₖ Q) *ᵥ V.vec ≤ c ^ 2 * ‖V‖ ^ 2 := by
    intro V
    rw [Matrix.IsSymm.vec_dotProduct_kronecker_mulVec_vec hQ_symm V Q V,
      frobenius_norm_sq_eq_vec_dotProduct]
    set W : Matrix (Fin p) (Fin p) ℝ := Uᵀ * V * U
    have hVW : V = U * W * Uᵀ := by
      calc V = (U * Uᵀ) * V * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᵀ * V * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    set D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (Matrix.IsHermitian.eigenvalues hQ_herm)
    have hspec : Q = U * D * Uᵀ := by
      calc Q = (U * Uᵀ) * Q := by rw [hUUT, Matrix.one_mul]
        _ = U * (Uᵀ * Q) * (U * Uᵀ) := by rw [Matrix.mul_assoc, hUUT, Matrix.mul_one]
        _ = U * (Uᵀ * Q * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * D * Uᵀ := by rw [hUTQU]
    have htrace_eq : (Vᵀ * Q * V * Q).trace = (Wᵀ * D * W * D).trace := by
      have hprod : Vᵀ * Q * V * Q = U * (Wᵀ * D * W * D) * Uᵀ := by
        calc Vᵀ * Q * V * Q
            = (U * W * Uᵀ)ᵀ * (U * D * Uᵀ) * (U * W * Uᵀ) * (U * D * Uᵀ) := by
              conv_lhs => rw [hVW, hspec]
          _ = (U * Wᵀ * Uᵀ) * (U * D * Uᵀ) * (U * W * Uᵀ) * (U * D * Uᵀ) := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = U * Wᵀ * (Uᵀ * U) * D * (Uᵀ * U) * W * (Uᵀ * U) * D * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * (Wᵀ * D * W * D) * Uᵀ := by
              rw [hUTU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.trace_mul_comm (U * (Wᵀ * D * W * D)) Uᵀ, ← Matrix.mul_assoc, hUTU,
        Matrix.one_mul]
    have hdiag_sum :
        (Wᵀ * D * W * D).trace =
          ∑ i : Fin p, ∑ j : Fin p,
            Matrix.IsHermitian.eigenvalues hQ_herm i * Matrix.IsHermitian.eigenvalues hQ_herm j *
              (W i j) ^ 2 := by
      simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hW_norm : ∑ i : Fin p, ∑ j : Fin p, (W i j) ^ 2 = V.vec ⬝ᵥ V.vec := by
      have h1 : ∑ i : Fin p, ∑ j : Fin p, (W i j) ^ 2 = (Wᵀ * W).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
        rw [Finset.sum_comm]
      have h2 : (Wᵀ * W).trace = (Vᵀ * V).trace := by
        calc (Wᵀ * W).trace
            = (Uᵀ * (Vᵀ * (U * Uᵀ) * V) * U).trace := by
              simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = (Uᵀ * (Vᵀ * V) * U).trace := by rw [hUUT, Matrix.mul_one]
          _ = (Vᵀ * V).trace := by
              rw [Matrix.trace_mul_comm (Uᵀ * (Vᵀ * V)) U, ← Matrix.mul_assoc, hUUT,
                Matrix.one_mul]
      have h3 : (Vᵀ * V).trace = V.vec ⬝ᵥ V.vec := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          dotProduct, Matrix.vec]
        rw [Fintype.sum_prod_type]
      rw [h1, h2, h3]
    rw [htrace_eq, hdiag_sum, ← hW_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hi_pos : 0 ≤ Matrix.IsHermitian.eigenvalues hQ_herm i := (hQ.eigenvalues_pos i).le
    have hj_pos : 0 ≤ Matrix.IsHermitian.eigenvalues hQ_herm j := (hQ.eigenvalues_pos j).le
    have hmax_c : Matrix.IsHermitian.maxEigenvalue hQ_herm ≤ c := hmax
    have hi_le : Matrix.IsHermitian.eigenvalues hQ_herm i ≤ c :=
      (Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQ_herm i).trans hmax_c
    have hj_le : Matrix.IsHermitian.eigenvalues hQ_herm j ≤ c :=
      (Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQ_herm j).trans hmax_c
    have hprod : Matrix.IsHermitian.eigenvalues hQ_herm i *
        Matrix.IsHermitian.eigenvalues hQ_herm j ≤ c ^ 2 := by
      rw [sq]
      exact mul_le_mul hi_le hj_le hj_pos hc
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  refine ⟨?_, hV_bound⟩
  have hH_kron :
      ((c ^ 2) • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - Q ⊗ₖ Q).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext a b
    simp [Matrix.kroneckerMap_apply, hQ_symm.apply, Matrix.one_apply, eq_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH_kron fun x ↦ ?_
  obtain ⟨V, hxV⟩ := Matrix.vec_bijective.surjective x
  subst hxV
  have hbound := hV_bound V
  rw [frobenius_norm_sq_eq_vec_dotProduct] at hbound
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, star_trivial, smul_eq_mul]
  linarith

/-- Spectral bounds, sublevel compactness, and Hessian upper bound:
assuming `2 \le p`, `\gamma > 0`, `\lambda \ge 0`, `[\mathcal{P}^*(S)]_k > 0` for all `k`
(`\eqref{eq:assumption}`), and `L_0 \in \mathcal{F}` with `L_0 + J \succ 0`, every `L` in the
sublevel set `\mathcal{R}` satisfies `L + J \succ 0` and `\beta_1 I \preceq L + J \preceq
\beta_2 I` for uniform constants `0 < \beta_1 \le \beta_2`, `\mathcal{R}` is compact, and the
smooth Hessian `(L + J)^{-1} \otimes (L + J)^{-1}` is bounded above by `\theta I` with
`\theta = \beta_1^{-2} > 0`. -/
theorem lemma1_spectral_bounds {p : ℕ} (hp : 2 ≤ p)
    {S L₀ : Matrix (Fin p) (Fin p) ℝ} {γ lam : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv : ∀ k : Fin (p * (p - 1) / 2), 0 < laplacianParamAdjoint p S k)
    (hL₀ : L₀ ∈ feasibleLaplacianSet p) (hL₀pd : (L₀ + Jmat p).PosDef) :
    L₀ ∈ sublevelSet p S γ lam L₀ ∧
      (∀ L ∈ sublevelSet p S γ lam L₀, (L + Jmat p).PosDef) ∧
      (∃ β₁ > 0, ∃ β₂ > 0,
        (∀ L ∈ sublevelSet p S γ lam L₀, ∀ (hL : (L + Jmat p).IsHermitian),
          (∀ [Nonempty (Fin p)],
            β₁ ≤ Matrix.IsHermitian.minEigenvalue hL ∧
              Matrix.IsHermitian.maxEigenvalue hL ≤ β₂) ∧
            ((L + Jmat p) - β₁ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef ∧
            (β₂ • (1 : Matrix (Fin p) (Fin p) ℝ) - (L + Jmat p)).PosSemidef) ∧
        (let θ : ℝ := (β₁ ^ 2)⁻¹
         0 < θ ∧ ∀ L ∈ sublevelSet p S γ lam L₀,
          let Q := (L + Jmat p)⁻¹
          (θ • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - Q ⊗ₖ Q).PosSemidef ∧
            ∀ V : Matrix (Fin p) (Fin p) ℝ,
              V.vec ⬝ᵥ (Q ⊗ₖ Q) *ᵥ V.vec ≤ θ * ‖V‖ ^ 2)) ∧
      IsCompact (sublevelSet p S γ lam L₀) := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hidx_pos : 0 < p * (p - 1) / 2 := by
    have h1 : 1 ≤ p - 1 := by omega
    have h2 : 2 ≤ p * (p - 1) := Nat.mul_le_mul hp h1
    omega
  have : Nonempty (Fin (p * (p - 1) / 2)) := ⟨⟨0, hidx_pos⟩⟩
  set F₀ : ℝ := mcpObj p S γ lam L₀
  have hF₀_ereal : mcpObjEReal p S γ lam L₀ = (F₀ : EReal) := by
    rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hL₀pd, ← mcpObj_eq_regularizedObj]
  have hpd_all : ∀ L ∈ sublevelSet p S γ lam L₀, (L + Jmat p).PosDef := by
    intro L hL
    by_contra hnpd
    have hle := hL.2
    rw [mcpObjEReal_def, regularizedObjEReal_of_not_posDef S _ hnpd, hF₀_ereal] at hle
    simp at hle
  set vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ laplacianParamAdjoint p S k)
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hv k
  have hvmin_le : ∀ k, vmin ≤ laplacianParamAdjoint p S k :=
    fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)
  have hp1_pos : (0 : ℝ) < (p - 1 : ℝ) := by
    have hp_cast : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
    linarith
  set c : ℝ := vmin / (4 * (p - 1 : ℝ))
  have hc_pos : 0 < c := by positivity
  set M_L : ℝ :=
    max 1 ((F₀ + vmin / 4 - (p - 1 : ℝ) * (1 + Real.log c)) / (vmin / 4))
  have hM_L_pos : 0 < M_L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_max_bound : ∀ L ∈ sublevelSet p S γ lam L₀,
      ∀ (hL : L.IsHermitian), Matrix.IsHermitian.maxEigenvalue hL ≤ M_L ∧ 0 ≤ (L * S).trace := by
    intro L hL_sub hL
    have hL_feas : L ∈ feasibleLaplacianSet p := hL_sub.1
    have hpd : (L + Jmat p).PosDef := hpd_all L hL_sub
    have hobj_le : mcpObj p S γ lam L ≤ F₀ := by
      have hle := hL_sub.2
      rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hpd, ← mcpObj_eq_regularizedObj,
        hF₀_ereal, EReal.coe_le_coe_iff] at hle
      exact hle
    have hpen_nonneg : 0 ≤ mcpMatrixPenalty γ lam L := by
      rw [mcpMatrixPenalty_def]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact mcpScalar_nonneg hγ hlam
      · exact le_rfl
    obtain ⟨w, hw_nonneg, hw_eq⟩ := laplacianParam_surjective_feasible p hL_feas
    have htr_bound := (trace_bound_of_adjoint_pos hw_nonneg hvmin_le).2
    rw [hw_eq] at htr_bound
    have hL_psd : L.PosSemidef := feasibleLaplacianSet_posSemidef hL_feas
    have htr_nonneg : 0 ≤ L.trace := by
      rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues hL]
      exact Finset.sum_nonneg fun i _ ↦ hL_psd.eigenvalues_nonneg i
    have htr_LS_nonneg : 0 ≤ (L * S).trace :=
      (mul_nonneg (mul_nonneg (by norm_num) hvmin_pos.le) htr_nonneg).trans htr_bound
    have hmax_le_tr : Matrix.IsHermitian.maxEigenvalue hL ≤ L.trace := by
      obtain ⟨i₀, hi₀⟩ := (Matrix.IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue hL).1
      rw [← hi₀, Matrix.IsHermitian.trace_eq_sum_eigenvalues hL]
      exact Finset.single_le_sum (fun i _ ↦ hL_psd.eigenvalues_nonneg i) (Finset.mem_univ i₀)
    have hlog_det := log_det_add_Jmat_le hp hL_feas hpd
    have hmax_nonneg : 0 ≤ Matrix.IsHermitian.maxEigenvalue hL :=
      (Matrix.IsHermitian.posSemidef_iff_minEigenvalue_nonneg hL |>.mp hL_psd).trans
        (Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue hL)
    have hy_pos : 0 < Matrix.IsHermitian.maxEigenvalue hL + 1 := by linarith
    have hlog_lin :
        Real.log (Matrix.IsHermitian.maxEigenvalue hL + 1) ≤
          c * (Matrix.IsHermitian.maxEigenvalue hL + 1) - 1 - Real.log c := by
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hc_pos hy_pos)
      rw [Real.log_mul hc_pos.ne' hy_pos.ne'] at h1
      linarith
    have hlog_scaled : (p - 1 : ℝ) * Real.log (Matrix.IsHermitian.maxEigenvalue hL + 1) ≤
        (vmin / 4) * (Matrix.IsHermitian.maxEigenvalue hL + 1) -
          (p - 1 : ℝ) * (1 + Real.log c) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_lin hp1_pos.le
      have hc_eq : (p - 1 : ℝ) * c = vmin / 4 := by
        dsimp only [c]
        field_simp [hp1_pos.ne']
      calc (p - 1 : ℝ) * Real.log (Matrix.IsHermitian.maxEigenvalue hL + 1)
          ≤ (p - 1 : ℝ) * (c * (Matrix.IsHermitian.maxEigenvalue hL + 1) - 1 - Real.log c) := hmul
        _ = ((p - 1 : ℝ) * c) * (Matrix.IsHermitian.maxEigenvalue hL + 1) -
              (p - 1 : ℝ) * (1 + Real.log c) := by ring
        _ = (vmin / 4) * (Matrix.IsHermitian.maxEigenvalue hL + 1) -
              (p - 1 : ℝ) * (1 + Real.log c) := by rw [hc_eq]
    have hlhs : (1 / 2 : ℝ) * vmin * Matrix.IsHermitian.maxEigenvalue hL ≤ (L * S).trace :=
      (mul_le_mul_of_nonneg_left hmax_le_tr (by positivity)).trans htr_bound
    have hrhs : (L * S).trace ≤ F₀ + Real.log (L + Jmat p).det := by
      rw [mcpObj_def, smoothObj_def] at hobj_le
      linarith
    have hcomb : (vmin / 4) * Matrix.IsHermitian.maxEigenvalue hL ≤
        F₀ + vmin / 4 - (p - 1 : ℝ) * (1 + Real.log c) := by
      have hcongr :
          Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hL_feas.1) =
            Matrix.IsHermitian.maxEigenvalue hL := rfl
      rw [hcongr] at hlog_det
      linarith
    have hdiv : Matrix.IsHermitian.maxEigenvalue hL ≤
        (F₀ + vmin / 4 - (p - 1 : ℝ) * (1 + Real.log c)) / (vmin / 4) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨hdiv.trans (le_max_right _ _), htr_LS_nonneg⟩
  set β₂ : ℝ := M_L + 1
  have hβ₂_pos : 0 < β₂ := by linarith
  have hLJ_max_le : ∀ L ∈ sublevelSet p S γ lam L₀, ∀ (hLJ : (L + Jmat p).IsHermitian),
      Matrix.IsHermitian.maxEigenvalue hLJ ≤ β₂ := by
    intro L hL_sub hLJ
    have hL : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL_sub.1.1
    have hcongr : Matrix.IsHermitian.maxEigenvalue hLJ =
        Matrix.IsHermitian.maxEigenvalue (hL.add (isHermitian_Jmat p)) := rfl
    rw [hcongr]
    linarith [Matrix.IsHermitian.maxEigenvalue_add_le hL (isHermitian_Jmat p),
      (hL_max_bound L hL_sub hL).1, maxEigenvalue_Jmat_le_one (p := p) (by omega)]
  set β₁ : ℝ := Real.exp (-F₀) / β₂ ^ (p - 1)
  have hβ₁_pos : 0 < β₁ := div_pos (Real.exp_pos _) (pow_pos hβ₂_pos _)
  have hLJ_min_ge : ∀ L ∈ sublevelSet p S γ lam L₀, ∀ (hLJ : (L + Jmat p).IsHermitian),
      β₁ ≤ Matrix.IsHermitian.minEigenvalue hLJ := by
    intro L hL_sub hLJ
    have hpd : (L + Jmat p).PosDef := hpd_all L hL_sub
    have hL : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL_sub.1.1
    have htr_nonneg : 0 ≤ (L * S).trace := (hL_max_bound L hL_sub hL).2
    have hpen_nonneg : 0 ≤ mcpMatrixPenalty γ lam L := by
      rw [mcpMatrixPenalty_def]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact mcpScalar_nonneg hγ hlam
      · exact le_rfl
    have hobj_le : mcpObj p S γ lam L ≤ F₀ := by
      have hle := hL_sub.2
      rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hpd, ← mcpObj_eq_regularizedObj,
        hF₀_ereal, EReal.coe_le_coe_iff] at hle
      exact hle
    have hneg_log : -F₀ ≤ Real.log (L + Jmat p).det := by
      rw [mcpObj_def, smoothObj_def] at hobj_le
      linarith
    have hexp_le : Real.exp (-F₀) ≤ (L + Jmat p).det := by
      simpa [Real.exp_log hpd.det_pos] using Real.exp_le_exp.mpr hneg_log
    obtain ⟨i₀, hi₀⟩ := (Matrix.IsHermitian.isLeast_range_eigenvalues_minEigenvalue hLJ).1
    have hdet_eq : (L + Jmat p).det = ∏ i : Fin p, Matrix.IsHermitian.eigenvalues hLJ i := by
      simpa using Matrix.IsHermitian.det_eq_prod_eigenvalues hLJ
    have hdet_le : (L + Jmat p).det ≤ Matrix.IsHermitian.minEigenvalue hLJ * β₂ ^ (p - 1) := by
      rw [hdet_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
      refine mul_le_mul_of_nonneg_left ?_ hpd.minEigenvalue_pos.le
      calc ∏ i ∈ Finset.univ.erase i₀, Matrix.IsHermitian.eigenvalues hLJ i
          ≤ ∏ _i ∈ Finset.univ.erase i₀, β₂ :=
            Finset.prod_le_prod₀ (fun i _ ↦ (hpd.eigenvalues_pos i).le) fun i _ ↦
              (Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hLJ i).trans
                (hLJ_max_le L hL_sub hLJ)
        _ = β₂ ^ (Finset.univ.erase i₀).card := Finset.prod_const _
        _ = β₂ ^ (p - 1) := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    exact (div_le_iff₀ (pow_pos hβ₂_pos _)).mpr (hexp_le.trans hdet_le)
  have hcomp : IsCompact (sublevelSet p S γ lam L₀) := by
    refine isCompact_sublevelSet_of_entry_bound hL₀pd (B := M_L) fun L hL_sub i j ↦ ?_
    have hL_feas : L ∈ feasibleLaplacianSet p := hL_sub.1
    have hL : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL_feas.1
    have hdiag_le : L i i ≤ M_L := by
      have hquad := Matrix.IsHermitian.dotProduct_le_maxEigenvalue_mul hL (Pi.single i 1)
      have h1 : (Pi.single i (1 : ℝ)) ⬝ᵥ L *ᵥ (Pi.single i 1) = L i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h2 : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i 1) = 1 := by
        simp [dotProduct, Pi.single_apply]
      rw [h1, h2, mul_one] at hquad
      exact hquad.trans (hL_max_bound L hL_sub hL).1
    have hdiag_nonneg : 0 ≤ L i i := by
      have h0 : ∑ l : Fin p, L i l = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hL_feas.2.2 i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h0
      have hsum_nonpos : ∑ l ∈ Finset.univ.erase i, L i l ≤ 0 :=
        Finset.sum_nonpos fun l hl ↦ hL_feas.2.1 i l (Finset.mem_erase.mp hl).1.symm
      linarith
    by_cases hij : i = j
    · subst hij
      rw [abs_of_nonneg hdiag_nonneg]
      exact hdiag_le
    · have hoff_nonpos : L i j ≤ 0 := hL_feas.2.1 i j hij
      have h0 : ∑ l : Fin p, L i l = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hL_feas.2.2 i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)] at h0
      have hrest_nonpos : ∑ l ∈ (Finset.univ.erase i).erase j, L i l ≤ 0 :=
        Finset.sum_nonpos fun l hl ↦
          hL_feas.2.1 i l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
      rw [abs_of_nonpos hoff_nonpos]
      linarith
  have hsmul_herm : ∀ c : ℝ, (c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
    intro c
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [Matrix.one_apply, eq_comm]
  refine ⟨⟨hL₀, le_rfl⟩, hpd_all, ⟨β₁, hβ₁_pos, β₂, hβ₂_pos, ?_, ?_⟩, hcomp⟩
  · intro L hL_sub hLJ
    have hlo : β₁ ≤ Matrix.IsHermitian.minEigenvalue hLJ := hLJ_min_ge L hL_sub hLJ
    have hhi : Matrix.IsHermitian.maxEigenvalue hLJ ≤ β₂ := hLJ_max_le L hL_sub hLJ
    refine ⟨fun [_] ↦ ⟨hlo, hhi⟩, ?_, ?_⟩
    · have hH1 : ((L + Jmat p) - β₁ • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian :=
        hLJ.sub (hsmul_herm β₁)
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH1 fun x ↦ ?_
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, star_trivial, smul_eq_mul]
      have hq := Matrix.IsHermitian.minEigenvalue_mul_dotProduct_le hLJ x
      have hx_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      nlinarith
    · have hH2 : (β₂ • (1 : Matrix (Fin p) (Fin p) ℝ) - (L + Jmat p)).IsHermitian :=
        (hsmul_herm β₂).sub hLJ
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2 fun x ↦ ?_
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, star_trivial, smul_eq_mul]
      have hq := Matrix.IsHermitian.dotProduct_le_maxEigenvalue_mul hLJ x
      have hx_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      nlinarith
  · dsimp only
    refine ⟨inv_pos.mpr (sq_pos_of_pos hβ₁_pos), fun L hL_sub ↦ ?_⟩
    have hpd : (L + Jmat p).PosDef := hpd_all L hL_sub
    have hQ_max : Matrix.IsHermitian.maxEigenvalue hpd.inv.isHermitian ≤ β₁⁻¹ := by
      rw [hpd.maxEigenvalue_inv]
      exact inv_anti₀ hβ₁_pos (hLJ_min_ge L hL_sub hpd.isHermitian)
    have hkb := kronecker_quadratic_bound hpd.inv (inv_nonneg.mpr hβ₁_pos.le) fun {_} ↦ hQ_max
    have hsq_eq : (β₁⁻¹) ^ 2 = (β₁ ^ 2)⁻¹ := inv_pow β₁ 2
    rw [hsq_eq] at hkb
    exact hkb

end HessianBound

end SpectralBounds

end Papers.arxiv_2302_06434
