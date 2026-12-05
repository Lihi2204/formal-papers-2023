module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.PseudoDet
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Matrix Calculus and Log-Pseudo-Determinant Derivatives

This module establishes the characteristic-polynomial / principal-minor derivative formula for
`Real.log (pseudoDet (L t))` without assuming eigenvalue differentiability across crossings,
together with the commutator reduction for left-diagonal-inverse families `D(t)⁻¹ L(t)` used for
the area-normalized cotangent Laplacian (`arXiv:2312.01782`, Section 3, Lemma `\ref{logdet}`).

## Main declarations

* `Papers.arxiv_2312_01782.hasDerivAt_matrix_of_entrywise`,
  `Papers.arxiv_2312_01782.hasDerivAt_matrix_entry`,
  `Papers.arxiv_2312_01782.hasDerivAt_diagonal`,
  `Papers.arxiv_2312_01782.hasDerivAt_matrix_mul`
* `Papers.arxiv_2312_01782.principalMinorSum_eq_zero_of_rank_lt_of_isSymm`,
  `Papers.arxiv_2312_01782.det_add_smul_eq_of_isSymm`,
  `Papers.arxiv_2312_01782.derivPrincipalMinorSum`,
  `Papers.arxiv_2312_01782.derivPrincipalMinorSum_def`,
  `Papers.arxiv_2312_01782.hasDerivAt_principalMinorSum`,
  `Papers.arxiv_2312_01782.hasDerivAt_log_pseudoDet`,
  `Papers.arxiv_2312_01782.tendsto_trace_mul_inv_add_smul_nhdsGT`,
  `Papers.arxiv_2312_01782.hasDerivAt_log_pseudoDet_global`,
  `Papers.arxiv_2312_01782.differentiableAt_log_pseudoDet_leftInvMul`,
  `Papers.arxiv_2312_01782.tendsto_trace_mul_inv_add_smul_leftInvMul`,
  `Papers.arxiv_2312_01782.hasDerivAt_log_pseudoDet_leftInvMul_zero`

## Source correspondence (`HafVer-final.tex`)

* Section 3, Lemma `\ref{logdet}` (lines 593–625): `hasDerivAt_log_pseudoDet`,
  `tendsto_trace_mul_inv_add_smul_nhdsGT`, `hasDerivAt_log_pseudoDet_global`,
  `differentiableAt_log_pseudoDet_leftInvMul`, `tendsto_trace_mul_inv_add_smul_leftInvMul`,
  `hasDerivAt_log_pseudoDet_leftInvMul_zero`.

## Formalization Notes

None for the statements in this module. (Proof-level remark: the text proof of Lemma `\ref{logdet}`
differentiates individual eigenvalues and eigenbasis matrices along `t`, which may fail at
eigenvalue crossings; the lemma statement holds unconditionally and is proved here via
characteristic-polynomial coefficients.)
-/

public section

namespace Papers.arxiv_2312_01782

open scoped Matrix Matrix.Norms.Operator

/-! ### Characteristic polynomial identity and derivative of `log (pseudoDet L(t))` -/

section MatrixDerivHelpers

private lemma hasDerivAt_vec_iff {V F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {d : ℝ → V → F} {d' : V → F} {t₀ : ℝ} :
    HasDerivAt d d' t₀ ↔ ∀ i, HasDerivAt (fun t ↦ d t i) (d' i) t₀ := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact Asymptotics.isLittleOTVS_pi

/-- A matrix family `L : ℝ → Matrix V V ℝ` has derivative `L'` at `t₀` if and only if each entry
`t ↦ L t i j` has derivative `L' i j` at `t₀`. -/
theorem hasDerivAt_matrix_of_entrywise {V : Type*} {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {t₀ : ℝ} (h : ∀ i j, HasDerivAt (fun t ↦ L t i j) (L' i j) t₀) :
    HasDerivAt L L' t₀ :=
  hasDerivAt_vec_iff.mpr fun i ↦ hasDerivAt_vec_iff.mpr (h i)

/-- Entrywise derivative of a differentiable matrix family `L : ℝ → Matrix V V ℝ`. -/
theorem hasDerivAt_matrix_entry {V : Type*} {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ} {t₀ : ℝ}
    (hL : HasDerivAt L L' t₀) (i j : V) :
    HasDerivAt (fun t ↦ L t i j) (L' i j) t₀ :=
  hasDerivAt_vec_iff.mp (hasDerivAt_vec_iff.mp hL i) j

/-- Derivative of `t ↦ Matrix.diagonal (d t)` along a differentiable vector family `d`. -/
theorem hasDerivAt_diagonal {V : Type*} [DecidableEq V] {d : ℝ → V → ℝ} {d' : V → ℝ} {t₀ : ℝ}
    (hd : HasDerivAt d d' t₀) :
    HasDerivAt (fun t ↦ Matrix.diagonal (d t)) (Matrix.diagonal d') t₀ := by
  refine hasDerivAt_matrix_of_entrywise fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simpa using hasDerivAt_vec_iff.mp hd i
  · simpa [hij] using hasDerivAt_const t₀ (0 : ℝ)

/-- Product rule for differentiable matrix families `A B : ℝ → Matrix V V ℝ`. -/
theorem hasDerivAt_matrix_mul {V : Type*} [Fintype V]
    {A B : ℝ → Matrix V V ℝ} {A' B' : Matrix V V ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B t₀ + A t₀ * B') t₀ := by
  refine hasDerivAt_matrix_of_entrywise fun i j ↦ ?_
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_matrix_entry hA i k).mul (hasDerivAt_matrix_entry hB k j)
  convert hsum using 1
  · ext t
    exact Matrix.mul_apply
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]

end MatrixDerivHelpers

section LogDetDerivative

open Filter Topology

private noncomputable def toOpNormCLM (V : Type*) [Fintype V] :
    (V → V → ℝ) →L[ℝ] Matrix V V ℝ :=
  LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℝ).toLinearMap : (V → V → ℝ) →ₗ[ℝ] Matrix V V ℝ)

private def restrictPiCLM {V : Type*} (s : Finset V) :
    (V → V → ℝ) →L[ℝ] (s → s → ℝ) where
  toFun M i j := M i.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private noncomputable def submatrixToOpNormCLM {V : Type*} (s : Finset V) :
    (V → V → ℝ) →L[ℝ] Matrix s s ℝ :=
  ContinuousLinearMap.comp (toOpNormCLM s) (restrictPiCLM s)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a real symmetric matrix `M`, all principal minor sums of order strictly greater than
`M.rank` vanish. -/
theorem principalMinorSum_eq_zero_of_rank_lt_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm)
    {k : ℕ} (hk : M.rank < k) : M.principalMinorSum k = 0 := by
  classical
  by_cases hkn : Fintype.card V < k
  · exact Matrix.principalMinorSum_eq_zero_of_card_lt M hkn
  · have hle : k ≤ Fintype.card V := Nat.le_of_not_lt hkn
    let hH := Matrix.isHermitian_iff_isSymm.mpr hM
    let n : ℕ := Fintype.card V
    let r : ℕ := M.rank
    let S : Finset V := Finset.univ.filter (fun i ↦ hH.eigenvalues i ≠ 0)
    let S₀ : Finset V := Finset.univ.filter (fun i ↦ ¬ (hH.eigenvalues i ≠ 0))
    have hS_card : S.card = r := by
      dsimp only [S, r]
      rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hsum_card : S.card + S₀.card = n :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun i ↦ hH.eigenvalues i ≠ 0)
    have hS₀_card : S₀.card = n - r := by omega
    have hzero : (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) =
        Polynomial.X ^ (n - r) := by
      calc (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (hH.eigenvalues i)))
          = ∏ _i ∈ S₀, Polynomial.X := Finset.prod_congr rfl fun i hi ↦ by
              have h0 : hH.eigenvalues i = 0 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
              simp [h0]
        _ = Polynomial.X ^ S₀.card := Finset.prod_const Polynomial.X
        _ = Polynomial.X ^ (n - r) := by rw [hS₀_card]
    have hcp : M.charpoly =
        Polynomial.X ^ (n - r) * ∏ i ∈ S, (Polynomial.X - Polynomial.C (hH.eigenvalues i)) := by
      rw [hH.charpoly_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i ↦ hH.eigenvalues i ≠ 0)]
      change (∏ i ∈ S, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) *
          (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) = _
      rw [hzero, mul_comm]
    have hlt : ¬ (n - r ≤ n - k) := by omega
    have hcoeff : M.charpoly.coeff (n - k) = 0 := by
      rw [hcp, Polynomial.coeff_X_pow_mul', ite_eq_right hlt]
    rw [Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum M hle] at hcoeff
    exact mul_eq_zero.mp hcoeff |>.resolve_left (pow_ne_zero k (by norm_num))

/-- Polynomial expansion of `(M + δ • 1).det` for a real symmetric matrix `M` of rank `r`, valid
for all `δ : ℝ` including `δ = 0`. -/
theorem det_add_smul_eq_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm) {r : ℕ}
    (hr : M.rank = r) (δ : ℝ) :
    (M + δ • (1 : Matrix V V ℝ)).det =
      δ ^ (Fintype.card V - r) *
        ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * M.principalMinorSum k := by
  let n : ℕ := Fintype.card V
  have hr_le : r ≤ n := hr ▸ M.rank_le_card_height
  have heval : M.charpoly.eval (-δ) =
      (-1 : ℝ) ^ n * (M + δ • (1 : Matrix V V ℝ)).det := by
    have hmap : (Matrix.scalar V Polynomial.X - M.map Polynomial.C).map
        (Polynomial.evalRingHom (-δ)) = (-δ) • (1 : Matrix V V ℝ) - M := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hij]
    have hdet := RingHom.map_det (Polynomial.evalRingHom (-δ))
      (Matrix.scalar V Polynomial.X - M.map Polynomial.C)
    change (Polynomial.evalRingHom (-δ))
      ((Matrix.scalar V Polynomial.X - M.map Polynomial.C).det) = _
    rw [hdet, RingHom.mapMatrix_apply, hmap]
    have hneg : (-δ) • (1 : Matrix V V ℝ) - M = -(M + δ • (1 : Matrix V V ℝ)) := by
      ext i j
      simp [neg_add_eq_sub, add_comm]
    rw [hneg, Matrix.det_neg]
  have hsum : M.charpoly.eval (-δ) =
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), δ ^ (n - k) * M.principalMinorSum k := by
    rw [Polynomial.eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim]
    change ∑ j ∈ Finset.range (n + 1), M.charpoly.coeff j * (-δ) ^ j = _
    rw [← Finset.sum_range_reflect (fun j ↦ M.charpoly.coeff j * (-δ) ^ j) (n + 1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_succ_sub_one, add_zero]
    rw [Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum M hkn, neg_pow δ (n - k)]
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    calc ((-1 : ℝ) ^ k * M.principalMinorSum k) * ((-1 : ℝ) ^ (n - k) * δ ^ (n - k))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k)) * (δ ^ (n - k) * M.principalMinorSum k) := by ring
      _ = (-1 : ℝ) ^ n * (δ ^ (n - k) * M.principalMinorSum k) := by rw [hpow]
  have htrunc : ∑ k ∈ Finset.range (n + 1), δ ^ (n - k) * M.principalMinorSum k =
      ∑ k ∈ Finset.range (r + 1), δ ^ (n - k) * M.principalMinorSum k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr_le)) fun k _ hkr ↦ ?_
    have hk_gt : r < k :=
      Nat.lt_of_not_ge (fun h ↦ hkr (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
    rw [principalMinorSum_eq_zero_of_rank_lt_of_isSymm hM (hr ▸ hk_gt), mul_zero]
  have hfactor : ∑ k ∈ Finset.range (r + 1), δ ^ (n - k) * M.principalMinorSum k =
      δ ^ (n - r) * ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * M.principalMinorSum k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : n - k = (n - r) + (r - k) := by omega
    rw [hexp, pow_add, mul_assoc]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (M + δ • (1 : Matrix V V ℝ)).det
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (M + δ • (1 : Matrix V V ℝ)).det := by
          rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ n * M.charpoly.eval (-δ) := by rw [mul_assoc, heval]
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
          (δ ^ (n - r) * ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * M.principalMinorSum k)) := by
          rw [hsum, htrunc, hfactor]
    _ = δ ^ (Fintype.card V - r) *
          ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * M.principalMinorSum k := by
          rw [← mul_assoc, hsign, one_mul]

/-- Directional derivative of `M ↦ M.principalMinorSum k` at `M` in direction `H`. -/
noncomputable def derivPrincipalMinorSum (M H : Matrix V V ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k,
    Matrix.trace ((M.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).adjugate *
      (H.submatrix (Subtype.val : s → V) (Subtype.val : s → V)))

/-- Definitional expansion of `derivPrincipalMinorSum`. -/
lemma derivPrincipalMinorSum_def (M H : Matrix V V ℝ) (k : ℕ) :
    derivPrincipalMinorSum M H k =
      ∑ s ∈ Finset.univ.powersetCard k,
        Matrix.trace ((M.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).adjugate *
          (H.submatrix (Subtype.val : s → V) (Subtype.val : s → V))) := by
  rfl

/-- Derivative of `t ↦ (L t).principalMinorSum k` along a differentiable matrix family `L`. -/
theorem hasDerivAt_principalMinorSum {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ} {t₀ : ℝ}
    (hL : HasDerivAt L L' t₀) (k : ℕ) :
    HasDerivAt (fun t ↦ (L t).principalMinorSum k) (derivPrincipalMinorSum (L t₀) L' k) t₀ := by
  simp_rw [Matrix.principalMinorSum_def, Matrix.principalMinor_def]
  rw [derivPrincipalMinorSum]
  have hsum : HasDerivAt
      (fun t ↦ ∑ s ∈ Finset.univ.powersetCard k,
        ((L t).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det)
      (∑ s ∈ Finset.univ.powersetCard k,
        Matrix.trace (((L t₀).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).adjugate *
          (L'.submatrix (Subtype.val : s → V) (Subtype.val : s → V)))) t₀ := by
    refine HasDerivAt.fun_sum fun s _ ↦ ?_
    have hsub : HasDerivAt
        (fun t ↦ (L t).submatrix (Subtype.val : s → V) (Subtype.val : s → V))
        (L'.submatrix (Subtype.val : s → V) (Subtype.val : s → V)) t₀ := by
      change HasDerivAt (fun t ↦ submatrixToOpNormCLM s (L t)) (submatrixToOpNormCLM s L') t₀
      exact (submatrixToOpNormCLM s).hasFDerivAt.comp_hasDerivAt t₀ hL
    have hdet := (Matrix.differentiable_det
      ((L t₀).submatrix (Subtype.val : s → V) (Subtype.val : s → V))).hasFDerivAt.comp_hasDerivAt
      t₀ hsub
    exact (Matrix.fderiv_det_apply_adjugate
      ((L t₀).submatrix (Subtype.val : s → V) (Subtype.val : s → V))
      (L'.submatrix (Subtype.val : s → V) (Subtype.val : s → V))).symm ▸ hdet
  exact hsum

private lemma sum_range_succ_zero_pow_sub {r : ℕ} (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (r + 1), (0 : ℝ) ^ (r - k) * f k) = f r := by
  rw [Finset.sum_range_succ]
  have hzero : (∑ k ∈ Finset.range r, (0 : ℝ) ^ (r - k) * f k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k < r := Finset.mem_range.mp hk
    rw [zero_pow (Nat.sub_ne_zero_of_lt hkr), zero_mul]
  rw [hzero, zero_add, Nat.sub_self, pow_zero, one_mul]

/-- Local derivative and resolvent-trace limit for `log (pseudoDet (L t))` along a differentiable
family of matrices that are positive semidefinite of constant rank `r` near `t₀`. -/
theorem hasDerivAt_log_pseudoDet {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {t₀ : ℝ} {r : ℕ}
    (hL : HasDerivAt L L' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, (L t).PosSemidef ∧ (L t).rank = r) :
    HasDerivAt (fun t ↦ Real.log (pseudoDet (L t)))
      (derivPrincipalMinorSum (L t₀) L' r / pseudoDet (L t₀)) t₀ ∧
    Filter.Tendsto (fun δ : ℝ ↦ Matrix.trace (L' * (L t₀ + δ • 1)⁻¹)) (𝓝[≠] 0)
      (𝓝 (deriv (fun t ↦ Real.log (pseudoDet (L t))) t₀)) := by
  obtain ⟨hL₀_psd, hL₀_rank⟩ := hr.self_of_nhds
  have hL₀_symm : (L t₀).IsSymm := hL₀_psd.isHermitian.isSymm
  have hpos : 0 < pseudoDet (L t₀) := pseudoDet_pos_of_posSemidef hL₀_psd
  have hpms₀ : (L t₀).principalMinorSum r = pseudoDet (L t₀) := by
    rw [pseudoDet_eq_principalMinorSum hL₀_symm, hL₀_rank]
  have hpms_ev : ∀ᶠ t in 𝓝 t₀, Real.log (pseudoDet (L t)) =
      Real.log ((L t).principalMinorSum r) := by
    refine hr.mono fun t ht ↦ ?_
    rw [pseudoDet_eq_principalMinorSum ht.1.isHermitian.isSymm, ht.2]
  have hlog_pms : HasDerivAt (fun t ↦ Real.log ((L t).principalMinorSum r))
      (derivPrincipalMinorSum (L t₀) L' r / pseudoDet (L t₀)) t₀ := by
    rw [← hpms₀]
    exact (hasDerivAt_principalMinorSum hL r).log (hpms₀ ▸ ne_of_gt hpos)
  have hlog : HasDerivAt (fun t ↦ Real.log (pseudoDet (L t)))
      (derivPrincipalMinorSum (L t₀) L' r / pseudoDet (L t₀)) t₀ :=
    hlog_pms.congr_of_eventuallyEq hpms_ev
  refine ⟨hlog, ?_⟩
  rw [hlog.deriv]
  let Q₀ : ℝ → ℝ := fun δ ↦
    ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * (L t₀).principalMinorSum k
  let Q₁ : ℝ → ℝ := fun δ ↦
    ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * derivPrincipalMinorSum (L t₀) L' k
  have hQ₀_cont : Continuous Q₀ := by fun_prop
  have hQ₁_cont : Continuous Q₁ := by fun_prop
  have hQ₀_zero : Q₀ 0 = pseudoDet (L t₀) := by
    dsimp [Q₀]
    rw [sum_range_succ_zero_pow_sub, hpms₀]
  have hQ₁_zero : Q₁ 0 = derivPrincipalMinorSum (L t₀) L' r := by
    dsimp [Q₁]
    exact sum_range_succ_zero_pow_sub _
  have htend_rat : Filter.Tendsto (fun δ : ℝ ↦ Q₁ δ / Q₀ δ) (𝓝[≠] 0)
      (𝓝 (derivPrincipalMinorSum (L t₀) L' r / pseudoDet (L t₀))) := by
    have h0 : Filter.Tendsto (fun δ : ℝ ↦ Q₁ δ / Q₀ δ) (𝓝 0)
        (𝓝 (Q₁ 0 / Q₀ 0)) :=
      hQ₁_cont.continuousAt.div hQ₀_cont.continuousAt (hQ₀_zero ▸ ne_of_gt hpos)
    rw [hQ₀_zero, hQ₁_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hL_op : HasDerivAt (fun t ↦ toOpNormCLM V (L t)) (toOpNormCLM V L') t₀ :=
    (toOpNormCLM V).hasFDerivAt.comp_hasDerivAt t₀ hL
  have heq_ev : ∀ᶠ δ : ℝ in 𝓝[≠] 0,
      Matrix.trace (L' * (L t₀ + δ • 1)⁻¹) = Q₁ δ / Q₀ δ := by
    have hQ₀_ne : ∀ᶠ δ : ℝ in 𝓝 0, Q₀ δ ≠ 0 :=
      hQ₀_cont.continuousAt.eventually_ne (hQ₀_zero ▸ ne_of_gt hpos)
    have hcomb : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ ≠ 0 ∧ Q₀ δ ≠ 0 :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hQ₀_ne)
    refine hcomb.mono fun δ ⟨hδ, hQ₀⟩ ↦ ?_
    let n : ℕ := Fintype.card V
    have hdet₀ : (L t₀ + δ • (1 : Matrix V V ℝ)).det = δ ^ (n - r) * Q₀ δ :=
      det_add_smul_eq_of_isSymm hL₀_symm hL₀_rank δ
    have hpow_ne : δ ^ (n - r) ≠ 0 := pow_ne_zero (n - r) hδ
    have hdet_ne : (L t₀ + δ • (1 : Matrix V V ℝ)).det ≠ 0 :=
      hdet₀ ▸ mul_ne_zero hpow_ne hQ₀
    have hunit : IsUnit (L t₀ + δ • (1 : Matrix V V ℝ)).det := hdet_ne.isUnit
    have hderiv₁ : HasDerivAt (fun t ↦ (L t + δ • (1 : Matrix V V ℝ)).det)
        ((L t₀ + δ • (1 : Matrix V V ℝ)).det *
          Matrix.trace (L' * (L t₀ + δ • (1 : Matrix V V ℝ))⁻¹)) t₀ := by
      have h1 := (Matrix.hasFDerivAt_det hunit).comp_hasDerivAt t₀ (hL_op.add_const (δ • 1))
      change HasDerivAt (fun t ↦ (L t + δ • (1 : Matrix V V ℝ)).det)
        ((L t₀ + δ • (1 : Matrix V V ℝ)).det *
          Matrix.trace ((L t₀ + δ • (1 : Matrix V V ℝ))⁻¹ * L')) t₀ at h1
      rw [Matrix.trace_mul_comm] at h1
      exact h1
    have hderiv₂ : HasDerivAt
        (fun t ↦ δ ^ (n - r) *
          ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * (L t).principalMinorSum k)
        (δ ^ (n - r) * Q₁ δ) t₀ := by
      refine HasDerivAt.const_mul (δ ^ (n - r)) ?_
      exact HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.const_mul (δ ^ (r - k))
        (hasDerivAt_principalMinorSum hL k)
    have hdet_ev : ∀ᶠ t in 𝓝 t₀,
        (L t + δ • (1 : Matrix V V ℝ)).det =
          δ ^ (n - r) * ∑ k ∈ Finset.range (r + 1), δ ^ (r - k) * (L t).principalMinorSum k :=
      hr.mono fun t ht ↦ det_add_smul_eq_of_isSymm ht.1.isHermitian.isSymm ht.2 δ
    have hderiv₂' := hderiv₂.congr_of_eventuallyEq hdet_ev
    have huniq := hderiv₁.unique hderiv₂'
    rw [hdet₀] at huniq
    calc Matrix.trace (L' * (L t₀ + δ • 1)⁻¹)
        = ((δ ^ (n - r) * Q₀ δ) * Matrix.trace (L' * (L t₀ + δ • 1)⁻¹)) /
            (δ ^ (n - r) * Q₀ δ) := by
            rw [mul_div_cancel_left₀ _ (mul_ne_zero hpow_ne hQ₀)]
      _ = (δ ^ (n - r) * Q₁ δ) / (δ ^ (n - r) * Q₀ δ) := by rw [huniq]
      _ = Q₁ δ / Q₀ δ := mul_div_mul_left (Q₁ δ) (Q₀ δ) hpow_ne
  exact htend_rat.congr' (EventuallyEq.symm heq_ev)

/-- Right-hand limit (`δ → 0⁺`) version of `hasDerivAt_log_pseudoDet`. -/
theorem tendsto_trace_mul_inv_add_smul_nhdsGT {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {t₀ : ℝ} {r : ℕ}
    (hL : HasDerivAt L L' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, (L t).PosSemidef ∧ (L t).rank = r) :
    Filter.Tendsto (fun δ : ℝ ↦ Matrix.trace (L' * (L t₀ + δ • 1)⁻¹)) (𝓝[>] 0)
      (𝓝 (deriv (fun t ↦ Real.log (pseudoDet (L t))) t₀)) :=
  (hasDerivAt_log_pseudoDet hL hr).2.mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)

/-- Global derivative and resolvent-trace limit for `log (pseudoDet (L t))` on any differentiable
family of positive semidefinite matrices of constant rank. -/
theorem hasDerivAt_log_pseudoDet_global {L : ℝ → Matrix V V ℝ} {r : ℕ}
    (hL_diff : Differentiable ℝ L)
    (hL_psd : ∀ t : ℝ, (L t).PosSemidef)
    (hL_rank : ∀ t : ℝ, (L t).rank = r) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (pseudoDet (L s)))
      (derivPrincipalMinorSum (L t) (deriv L t) r / pseudoDet (L t)) t ∧
    Filter.Tendsto (fun δ : ℝ ↦ Matrix.trace (deriv L t * (L t + δ • 1)⁻¹)) (𝓝[≠] 0)
      (𝓝 (deriv (fun s ↦ Real.log (pseudoDet (L s))) t)) :=
  hasDerivAt_log_pseudoDet (hL_diff t).hasDerivAt
    (Eventually.of_forall fun s ↦ ⟨hL_psd s, hL_rank s⟩)

omit [DecidableEq V] in
private lemma trace_commutator_mul_eq_zero (X Y R : Matrix V V ℝ) (hXR : X * R = R * X) :
    Matrix.trace ((Y * X - X * Y) * R) = 0 := by
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, hXR, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Y * R) X, Matrix.mul_assoc, sub_self]

private lemma hasDerivAt_diagHalfInv_conj
    {d : ℝ → V → ℝ} {d' : V → ℝ} {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {t₀ A : ℝ} (hd : HasDerivAt d d' t₀) (hL : HasDerivAt L L' t₀)
    (hA_pos : 0 < A) (hA_eq : ∀ i, d t₀ i = A) :
    HasDerivAt
      (fun t ↦ Matrix.diagonal (fun i ↦ (Real.sqrt (d t i))⁻¹) * L t *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d t i))⁻¹))
      (A⁻¹ • L' - (2⁻¹ * A⁻¹ ^ 2) • (Matrix.diagonal d' * L t₀) -
        (2⁻¹ * A⁻¹ ^ 2) • (L t₀ * Matrix.diagonal d')) t₀ := by
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have hsqrtA_ne : Real.sqrt A ≠ 0 := ne_of_gt hsqrtA_pos
  have hsqrtA_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hA_pos)
  let S : ℝ → Matrix V V ℝ := fun t ↦ Matrix.diagonal (fun i ↦ (Real.sqrt (d t i))⁻¹)
  have hS_deriv : HasDerivAt S
      (-((2 * Real.sqrt A * A)⁻¹) • Matrix.diagonal d') t₀ := by
    dsimp only [S]
    rw [← Matrix.diagonal_smul]
    refine hasDerivAt_diagonal (hasDerivAt_vec_iff.mpr fun i ↦ ?_)
    have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (d t i))
        (d' i / (2 * Real.sqrt A)) t₀ := by
      have h := (hasDerivAt_vec_iff.mp hd i).sqrt (by rw [hA_eq i]; exact hA_ne)
      simpa [hA_eq i] using h
    have hinv := hsqrt.inv (by rw [hA_eq i]; exact hsqrtA_ne)
    simp only [hA_eq i] at hinv
    have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA_pos)
    have heq : -(d' i / (2 * Real.sqrt A)) / Real.sqrt A ^ 2 =
        (-((2 * Real.sqrt A * A)⁻¹) • d') i := by
      rw [hsq]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact heq ▸ hinv
  have hS₀ : S t₀ = (Real.sqrt A)⁻¹ • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [S, hA_eq i]
    · simp [S, hij]
  have hmul1 := hasDerivAt_matrix_mul hS_deriv hL
  have hmul2 := hasDerivAt_matrix_mul hmul1 hS_deriv
  rw [hS₀] at hmul2
  have hc1 : -((2 * Real.sqrt A * A)⁻¹) * (Real.sqrt A)⁻¹ = -(2⁻¹ * A⁻¹ ^ 2) := by
    have hprod : (2 * Real.sqrt A * A) * Real.sqrt A = 2 * A ^ 2 := by
      calc (2 * Real.sqrt A * A) * Real.sqrt A
          = 2 * (Real.sqrt A * Real.sqrt A) * A := by ring
        _ = 2 * A * A := by rw [hsqrtA_sq]
        _ = 2 * A ^ 2 := by ring
    rw [neg_mul, ← mul_inv, hprod, mul_inv]
    ring
  have hc2 : (Real.sqrt A)⁻¹ * -((2 * Real.sqrt A * A)⁻¹) = -(2⁻¹ * A⁻¹ ^ 2) := by
    rw [mul_comm]
    exact hc1
  have hc3 : (Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹ = A⁻¹ := by
    rw [← mul_inv, hsqrtA_sq]
  have hM'_eq :
      (-((2 * Real.sqrt A * A)⁻¹) • Matrix.diagonal d' * L t₀ +
          (Real.sqrt A)⁻¹ • (1 : Matrix V V ℝ) * L') *
        ((Real.sqrt A)⁻¹ • (1 : Matrix V V ℝ)) +
      ((Real.sqrt A)⁻¹ • (1 : Matrix V V ℝ) * L t₀) *
        (-((2 * Real.sqrt A * A)⁻¹) • Matrix.diagonal d') =
      A⁻¹ • L' - (2⁻¹ * A⁻¹ ^ 2) • (Matrix.diagonal d' * L t₀) -
        (2⁻¹ * A⁻¹ ^ 2) • (L t₀ * Matrix.diagonal d') := by
    rw [Matrix.add_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [hc1, hc2, hc3]
    module
  exact hM'_eq ▸ hmul2

/-- Differentiability of `t ↦ Real.log (pseudoDet (Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t))`
at a point `t₀` where `d t₀` is constant (`∃ A > 0, ∀ i, d t₀ i = A`). -/
theorem differentiableAt_log_pseudoDet_leftInvMul
    {d : ℝ → V → ℝ} {d' : V → ℝ} {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {t₀ : ℝ} {r : ℕ}
    (hd : HasDerivAt d d' t₀) (hL : HasDerivAt L L' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, (∀ i, 0 < d t i) ∧ (L t).PosSemidef ∧ (L t).rank = r)
    (hd₀ : ∃ A > 0, ∀ i, d t₀ i = A) :
    DifferentiableAt ℝ
      (fun t ↦ Real.log (pseudoDet (Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t))) t₀ := by
  obtain ⟨A, hA_pos, hA_eq⟩ := hd₀
  let S : ℝ → Matrix V V ℝ := fun t ↦ Matrix.diagonal (fun i ↦ (Real.sqrt (d t i))⁻¹)
  let M : ℝ → Matrix V V ℝ := fun t ↦ S t * L t * S t
  have hM_deriv := hasDerivAt_diagHalfInv_conj hd hL hA_pos hA_eq
  have hM_ev : ∀ᶠ t in 𝓝 t₀, (M t).PosSemidef ∧ (M t).rank = r :=
    hr.mono fun t ⟨hd_pos, hL_psd, hL_rank⟩ ↦
      ⟨posSemidef_diagHalfInv_mul hL_psd, (rank_diagHalfInv_mul hd_pos (L t)).trans hL_rank⟩
  have hlog_ev : ∀ᶠ t in 𝓝 t₀,
      Real.log (pseudoDet (Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t)) =
        Real.log (pseudoDet (M t)) :=
    hr.mono fun t ⟨hd_pos, _, _⟩ ↦
      congrArg Real.log (pseudoDet_diagMul_eq hd_pos (L t))
  exact (hasDerivAt_log_pseudoDet hM_deriv hM_ev).1.differentiableAt.congr_of_eventuallyEq
    hlog_ev

/-- Extension of the resolvent-trace derivative formula to left-diagonal-inverse products
`N(t) = Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t` at a point `t₀` where `d t₀` is constant
(`∃ A > 0, ∀ i, d t₀ i = A`). -/
theorem tendsto_trace_mul_inv_add_smul_leftInvMul
    {d : ℝ → V → ℝ} {d' : V → ℝ} {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {t₀ : ℝ} {r : ℕ}
    (hd : HasDerivAt d d' t₀) (hL : HasDerivAt L L' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, (∀ i, 0 < d t i) ∧ (L t).PosSemidef ∧ (L t).rank = r)
    (hd₀ : ∃ A > 0, ∀ i, d t₀ i = A) :
    Filter.Tendsto
      (fun δ : ℝ ↦
        Matrix.trace
          (deriv (fun t ↦ Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t) t₀ *
            (Matrix.diagonal (fun i ↦ (d t₀ i)⁻¹) * L t₀ + δ • 1)⁻¹))
      (𝓝[>] 0)
      (𝓝 (deriv (fun t ↦
        Real.log (pseudoDet (Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t))) t₀)) := by
  obtain ⟨A, hA_pos, hA_eq⟩ := hd₀
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hsqrtA_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hA_pos)
  let N : ℝ → Matrix V V ℝ := fun t ↦ Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t
  let S : ℝ → Matrix V V ℝ := fun t ↦ Matrix.diagonal (fun i ↦ (Real.sqrt (d t i))⁻¹)
  let M : ℝ → Matrix V V ℝ := fun t ↦ S t * L t * S t
  have hd_inv : HasDerivAt (fun t ↦ Matrix.diagonal (fun i ↦ (d t i)⁻¹))
      (-(A⁻¹ ^ 2) • Matrix.diagonal d') t₀ := by
    rw [← Matrix.diagonal_smul]
    refine hasDerivAt_diagonal (hasDerivAt_vec_iff.mpr fun i ↦ ?_)
    have hdi := (hasDerivAt_vec_iff.mp hd i).inv (by rw [hA_eq i]; exact hA_ne)
    rw [hA_eq i] at hdi
    have heq : -d' i / A ^ 2 = (-(A⁻¹ ^ 2) • d') i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact heq ▸ hdi
  have hD₀_inv : Matrix.diagonal (fun i ↦ (d t₀ i)⁻¹) = A⁻¹ • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hA_eq i]
    · simp [hij]
  have hS₀ : S t₀ = (Real.sqrt A)⁻¹ • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [S, hA_eq i]
    · simp [S, hij]
  let N' : Matrix V V ℝ := A⁻¹ • L' - (A⁻¹ ^ 2) • (Matrix.diagonal d' * L t₀)
  have hN_deriv : HasDerivAt N N' t₀ := by
    have hmul := hasDerivAt_matrix_mul hd_inv hL
    rw [hD₀_inv] at hmul
    have hN'_eq : -(A⁻¹ ^ 2) • Matrix.diagonal d' * L t₀ +
        A⁻¹ • (1 : Matrix V V ℝ) * L' = N' := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, neg_smul, add_comm, ← sub_eq_add_neg]
    exact hN'_eq ▸ hmul
  let M' : Matrix V V ℝ := A⁻¹ • L' - (2⁻¹ * A⁻¹ ^ 2) • (Matrix.diagonal d' * L t₀) -
    (2⁻¹ * A⁻¹ ^ 2) • (L t₀ * Matrix.diagonal d')
  have hM_deriv : HasDerivAt M M' t₀ :=
    hasDerivAt_diagHalfInv_conj hd hL hA_pos hA_eq
  have hM_ev : ∀ᶠ t in 𝓝 t₀, (M t).PosSemidef ∧ (M t).rank = r := by
    refine hr.mono fun t ⟨hd_pos, hL_psd, hL_rank⟩ ↦ ?_
    exact ⟨posSemidef_diagHalfInv_mul hL_psd, (rank_diagHalfInv_mul hd_pos (L t)).trans hL_rank⟩
  have hlog_ev : ∀ᶠ t in 𝓝 t₀, Real.log (pseudoDet (N t)) = Real.log (pseudoDet (M t)) := by
    refine hr.mono fun t ⟨hd_pos, _, _⟩ ↦ ?_
    exact congrArg Real.log (pseudoDet_diagMul_eq hd_pos (L t))
  have hderiv_eq : deriv (fun t ↦ Real.log (pseudoDet (N t))) t₀ =
      deriv (fun t ↦ Real.log (pseudoDet (M t))) t₀ :=
    Filter.EventuallyEq.deriv_eq hlog_ev
  have htend_M := tendsto_trace_mul_inv_add_smul_nhdsGT hM_deriv hM_ev
  rw [← hderiv_eq] at htend_M
  have hMN₀ : M t₀ = N t₀ := by
    dsimp [M, N]
    rw [hS₀, hD₀_inv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      ← mul_inv, hsqrtA_sq, Matrix.smul_mul, Matrix.one_mul]
  have hM₀_psd : (M t₀).PosSemidef := hM_ev.self_of_nhds.1
  have hderN : deriv N t₀ = N' := hN_deriv.deriv
  have htrace_eq : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      Matrix.trace (deriv N t₀ * (N t₀ + δ • 1)⁻¹) =
        Matrix.trace (M' * (M t₀ + δ • 1)⁻¹) := by
    refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_
    have hderN' : deriv N t₀ = N' := hderN
    rw [hderN', ← hMN₀]
    let R := (M t₀ + δ • (1 : Matrix V V ℝ))⁻¹
    have hposdef : (M t₀ + δ • (1 : Matrix V V ℝ)).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (hM₀_psd.isHermitian.add (Matrix.isHermitian_one.smul (star_trivial δ))) fun x hx ↦ ?_
      have h1 : 0 ≤ star x ⬝ᵥ M t₀ *ᵥ x := hM₀_psd.dotProduct_mulVec_nonneg x
      have h2 : 0 < δ * (star x ⬝ᵥ x) := by
        refine mul_pos hδ ?_
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, ?_⟩
        simpa using mul_self_pos.mpr hi
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos h1 h2
    have hunit : IsUnit (M t₀ + δ • (1 : Matrix V V ℝ)).det := hposdef.det_pos.ne'.isUnit
    have hMR : M t₀ * R = R * M t₀ := by
      have h1 : (M t₀ + δ • (1 : Matrix V V ℝ)) * R = 1 := Matrix.mul_nonsing_inv _ hunit
      have h2 : R * (M t₀ + δ • (1 : Matrix V V ℝ)) = 1 := Matrix.nonsing_inv_mul _ hunit
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h1
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h2
      have h1' : M t₀ * R = 1 - δ • R := eq_sub_of_add_eq h1
      have h2' : R * M t₀ = 1 - δ • R := eq_sub_of_add_eq h2
      exact h1'.trans h2'.symm
    have hdiff : M' - N' =
        (2⁻¹ * A⁻¹) • (Matrix.diagonal d' * M t₀ - M t₀ * Matrix.diagonal d') := by
      have hL₀ : L t₀ = A • M t₀ := by
        rw [hMN₀]
        dsimp [N]
        rw [hD₀_inv, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hA_ne, one_smul]
      dsimp only [M', N']
      rw [hL₀]
      have ha1 : 2⁻¹ * A⁻¹ ^ 2 * A = 2⁻¹ * A⁻¹ := by field_simp
      have ha2 : A⁻¹ ^ 2 * A = A⁻¹ := by field_simp
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, smul_smul, ha1, ha2]
      module
    have htr0 : Matrix.trace ((M' - N') * R) = 0 := by
      rw [hdiff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        trace_commutator_mul_eq_zero (M t₀) (Matrix.diagonal d') R hMR, mul_zero]
    rw [Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero] at htr0
    exact htr0.symm
  exact htend_M.congr' (EventuallyEq.symm htrace_eq)

/-- Stationary-point criterion for left-diagonal-inverse products: if the resolvent trace
`Matrix.trace (deriv N t₀ * (N t₀ + δ • 1)⁻¹)` vanishes for all sufficiently small `δ > 0`, then
`t ↦ Real.log (pseudoDet (N t))` has derivative `0` at `t₀`. -/
theorem hasDerivAt_log_pseudoDet_leftInvMul_zero
    {d : ℝ → V → ℝ} {d' : V → ℝ} {L : ℝ → Matrix V V ℝ} {L' : Matrix V V ℝ}
    {t₀ : ℝ} {r : ℕ}
    (hd : HasDerivAt d d' t₀) (hL : HasDerivAt L L' t₀)
    (hr : ∀ᶠ t in 𝓝 t₀, (∀ i, 0 < d t i) ∧ (L t).PosSemidef ∧ (L t).rank = r)
    (hd₀ : ∃ A > 0, ∀ i, d t₀ i = A)
    (htr : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      Matrix.trace
        (deriv (fun t ↦ Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t) t₀ *
          (Matrix.diagonal (fun i ↦ (d t₀ i)⁻¹) * L t₀ + δ • 1)⁻¹) = 0) :
    HasDerivAt
      (fun t ↦ Real.log (pseudoDet (Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t))) 0 t₀ := by
  have htend1 := tendsto_trace_mul_inv_add_smul_leftInvMul hd hL hr hd₀
  have htend2 : Filter.Tendsto
      (fun δ : ℝ ↦
        Matrix.trace
          (deriv (fun t ↦ Matrix.diagonal (fun i ↦ (d t i)⁻¹) * L t) t₀ *
            (Matrix.diagonal (fun i ↦ (d t₀ i)⁻¹) * L t₀ + δ • 1)⁻¹))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm htr)
  have hderiv0 := tendsto_nhds_unique htend1 htend2
  exact hderiv0 ▸ (differentiableAt_log_pseudoDet_leftInvMul hd hL hr hd₀).hasDerivAt

end LogDetDerivative

end Papers.arxiv_2312_01782
