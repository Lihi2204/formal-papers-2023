module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan,
"A note on the Bures-Wasserstein metric", arXiv:2303.03883 (v1),
https://arxiv.org/abs/2303.03883v1. Original paper copyright (c) 2023 Shravan Mohan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2303_03883/README.md.
-/

public import Papers.arxiv_2303_03883.ConvexConstraint

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Minimum Frobenius Norm Over a Bures–Wasserstein Ball

This module formalizes Section II (`bare_jrnl.tex`, lines 276 and
291–295) and Section III Use Case 3 (Table 1 Row 3, lines 227–242 and 297) of Shravan Mohan,
*"A note on the Bures-Wasserstein metric"* (`arXiv:2303.03883v1`), resolving the minimum Frobenius
norm optimization problem $\min_{\rho(A, X) \le d} \|X\|_F$ across both the non-degenerate regime
$0 \le d < \sqrt{\mathrm{Tr}(A)}$ and the boundary/degenerate regime $d \ge \sqrt{\mathrm{Tr}(A)}$.

## Main declarations

- **Orthogonal invariance and compactness of PSD Bures–Wasserstein balls**:
  `Papers.arxiv_2303_03883.buresWassersteinSq_conj_orthogonal`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_conj_orthogonal`,
  `Papers.arxiv_2303_03883.isCompact_buresPosSemidefBall`.
- **Degenerate radius regime (`Real.sqrt A.trace ≤ d`)**:
  `Papers.arxiv_2303_03883.isLeast_frobenius_buresPosSemidefBall_of_sqrt_trace_le`,
  `Papers.arxiv_2303_03883.sInf_frobenius_buresPosDefBall_eq_zero_of_sqrt_trace_le`,
  `Papers.arxiv_2303_03883.no_isMinOn_frobenius_buresPosDefBall_of_sqrt_trace_le`,
  `Papers.arxiv_2303_03883.no_isMinOn_frobenius_buresPosDefBall_fin_two_witness`.
- **Non-degenerate radius regime (`0 ≤ d < Real.sqrt A.trace`) & spectral KKT characterization**:
  `Papers.arxiv_2303_03883.exists_isMinOn_frobenius_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.existsUnique_isMinOn_frobenius_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.commute_of_isMinOn_frobenius_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.posDef_of_isMinOn_frobenius_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.existsUnique_isMinOn_frobenius_buresPosDefBall`,
  `Papers.arxiv_2303_03883.spectral_kkt_of_isMinOn_frobenius_buresPosDefBall`,
  `Papers.arxiv_2303_03883.min_frobenius_buresPosDefBall_fin_two_witness`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2303.03883v1`), lines 227–242, 291–295,
  and 297 (minimum Frobenius norm over a Bures–Wasserstein ball and Table 1 Row 3 use case):
  `Papers.arxiv_2303_03883.isCompact_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.isLeast_frobenius_buresPosSemidefBall_of_sqrt_trace_le`,
  `Papers.arxiv_2303_03883.no_isMinOn_frobenius_buresPosDefBall_of_sqrt_trace_le`,
  `Papers.arxiv_2303_03883.existsUnique_isMinOn_frobenius_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.commute_of_isMinOn_frobenius_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.posDef_of_isMinOn_frobenius_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.existsUnique_isMinOn_frobenius_buresPosDefBall`,
  `Papers.arxiv_2303_03883.spectral_kkt_of_isMinOn_frobenius_buresPosDefBall`.

## Formalization Notes

- **Minimum Frobenius norm on the open positive-definite cone (`arXiv:2303.03883v1`, lines 276 and
  292–295)**: Because eq. (276) restricts $X$ to the open cone $\mathrm{PD}(n)$, the problem
  $\min_X \|X\|_F$ subject to $\rho(A, X) \le d$ attains a (unique) positive-definite minimizer
  precisely in the non-degenerate regime $0 \le d < \sqrt{\mathrm{Tr}(A)}$ (which holds in the
  Table 1 row 3 computation where $\mathrm{Tr}(A) = 30.0001 > 10 = d^2$; see
  `Papers.arxiv_2303_03883.existsUnique_isMinOn_frobenius_buresPosDefBall`). When
  $d \ge \sqrt{\mathrm{Tr}(A)}$, the zero matrix lies within Bures–Wasserstein distance $d$ of $A$,
  so the infimum over `Papers.arxiv_2303_03883.buresPosDefBall A d` is $0$ and is not attained in
  $\mathrm{PD}(n)$
  (`Papers.arxiv_2303_03883.no_isMinOn_frobenius_buresPosDefBall_of_sqrt_trace_le`,
  `Papers.arxiv_2303_03883.no_isMinOn_frobenius_buresPosDefBall_fin_two_witness`), whereas the
  positive-semidefinite relaxation `Papers.arxiv_2303_03883.buresPosSemidefBall A d` attains
  minimum $0$ at $X = 0$
  (`Papers.arxiv_2303_03883.isLeast_frobenius_buresPosSemidefBall_of_sqrt_trace_le`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### Private Matrix Square-Root, Norm, and Variational Helpers -/

section HelpersNoDec

private lemma sq_apply_le_trace_transpose_mul_self {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (i j : n) : M i j ^ 2 ≤ (Mᵀ * M).trace := by
  have hterm : M i j ^ 2 ≤ ∑ k : n, M k j ^ 2 :=
    Finset.single_le_sum (f := fun k : n ↦ M k j ^ 2)
      (fun k _ ↦ sq_nonneg (M k j)) (Finset.mem_univ i)
  have hcol : ∑ k : n, M k j ^ 2 = (Mᵀ * M) j j := by
    simp only [Matrix.mul_apply, transpose_apply, sq]
  refine (hterm.trans_eq hcol).trans (Finset.single_le_sum (f := fun l : n ↦ (Mᵀ * M) l l)
    (fun l _ ↦ ?_) (Finset.mem_univ j))
  simp only [Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (M k l)

private lemma sum_update_single_sub {n : Type*} [Fintype n] [DecidableEq n]
    (g : n → ℝ → ℝ) (y : n → ℝ) (i : n) (a : ℝ) :
    (∑ k : n, g k (Function.update y i a k)) - ∑ k : n, g k (y k) = g i a - g i (y i) := by
  rw [← Finset.add_sum_erase _ (fun k ↦ g k (Function.update y i a k)) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k ↦ g k (y k)) (Finset.mem_univ i)]
  have herase : ∑ k ∈ Finset.univ.erase i, g k (Function.update y i a k) =
      ∑ k ∈ Finset.univ.erase i, g k (y k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [Function.update_self, herase]; ring

private lemma sum_update_pair_sub {n : Type*} [Fintype n] [DecidableEq n]
    (g : n → ℝ → ℝ) (y : n → ℝ) {i j : n} (hij : i ≠ j) (a b : ℝ) :
    (∑ k : n, g k (Function.update (Function.update y i a) j b k)) - ∑ k : n, g k (y k) =
      (g i a + g j b) - (g i (y i) + g j (y j)) := by
  have h1 := sum_update_single_sub g (Function.update y i a) j b
  have h2 := sum_update_single_sub g y i a
  rw [Function.update_of_ne hij.symm] at h1; linarith

private lemma not_exists_two_coord_descent {n : Type*} [Fintype n] {α y : n → ℝ} {d : ℝ}
    (hy_nonneg : ∀ k, 0 ≤ y k) (hfeas : ∑ k, (α k - y k) ^ 2 ≤ d ^ 2)
    (hmin : ∀ z : n → ℝ, (∀ k, 0 ≤ z k) → ∑ k, (α k - z k) ^ 2 ≤ d ^ 2 →
      ∑ k, y k ^ 4 ≤ ∑ k, z k ^ 4)
    {i j : n} (hij : i ≠ j) (hyj : 0 < y j) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : (α j - y j) * v < (α i - y i) * u) (hf : y i ^ 3 * u < y j ^ 3 * v) : False := by
  classical
  set Δc : ℝ := (α i - y i) * u - (α j - y j) * v
  set Δf : ℝ := y j ^ 3 * v - y i ^ 3 * u
  have hΔc : 0 < Δc := sub_pos.mpr hc; have hΔf : 0 < Δf := sub_pos.mpr hf
  have huv_pos : 0 < u ^ 2 + v ^ 2 := by positivity
  set C₂ : ℝ := 6 * y i ^ 2 * u ^ 2 + 6 * y j ^ 2 * v ^ 2 + 4 * y i * u ^ 3 + u ^ 4 + v ^ 4 + 1
  have hC₂ : 0 < C₂ := by have hyi := hy_nonneg i; positivity
  set ε : ℝ := min (min 1 (y j / v)) (min (2 * Δc / (u ^ 2 + v ^ 2)) (2 * Δf / C₂))
  have hε_pos : 0 < ε := by positivity
  have hε_le_one : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_yj : ε ≤ y j / v := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_c : ε ≤ 2 * Δc / (u ^ 2 + v ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_f : ε ≤ 2 * Δf / C₂ := (min_le_right _ _).trans (min_le_right _ _)
  let z : n → ℝ := Function.update (Function.update y i (y i + u * ε)) j (y j - v * ε)
  have hz_nonneg : ∀ k, 0 ≤ z k := fun k ↦ by
    by_cases hkj : k = j
    · rw [hkj]; simp only [z, Function.update_self]
      have hvε : v * ε ≤ y j := (le_div_iff₀' hv).mp hε_le_yj; linarith
    · by_cases hki : k = i
      · rw [hki]; simp only [z, Function.update_of_ne hij, Function.update_self]
        have hyi := hy_nonneg i; positivity
      · simp only [z, Function.update_of_ne hkj, Function.update_of_ne hki]; exact hy_nonneg k
  have hz_feas : ∑ k, (α k - z k) ^ 2 ≤ d ^ 2 := by
    have hdiff := sum_update_pair_sub (fun k t ↦ (α k - t) ^ 2) y hij (y i + u * ε) (y j - v * ε)
    have hpoly : ((α i - (y i + u * ε)) ^ 2 + (α j - (y j - v * ε)) ^ 2) -
        ((α i - y i) ^ 2 + (α j - y j) ^ 2) = ε * (-2 * Δc + (u ^ 2 + v ^ 2) * ε) := by
      dsimp only [Δc]; ring
    have hc_bound : (u ^ 2 + v ^ 2) * ε ≤ 2 * Δc := (le_div_iff₀' huv_pos).mp hε_le_c
    have hneg : ε * (-2 * Δc + (u ^ 2 + v ^ 2) * ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε_pos.le (by linarith)
    change ∑ k, (α k - z k) ^ 2 ≤ d ^ 2; dsimp only [z] at hdiff ⊢; linarith
  have hz_obj : ∑ k, z k ^ 4 < ∑ k, y k ^ 4 := by
    have hdiff := sum_update_pair_sub (fun _ t ↦ t ^ 4) y hij (y i + u * ε) (y j - v * ε)
    have hpoly : ((y i + u * ε) ^ 4 + (y j - v * ε) ^ 4) - (y i ^ 4 + y j ^ 4) =
        -4 * Δf * ε + (6 * y i ^ 2 * u ^ 2 + 6 * y j ^ 2 * v ^ 2) * ε ^ 2 +
          4 * y i * u ^ 3 * ε ^ 3 - 4 * y j * v ^ 3 * ε ^ 3 + (u ^ 4 + v ^ 4) * ε ^ 4 := by
      dsimp only [Δf]; ring
    have hε3_le : ε ^ 3 ≤ ε ^ 2 := (by ring : ε ^ 3 = ε ^ 2 * ε).trans_le
      ((mul_le_mul_of_nonneg_left hε_le_one (sq_nonneg ε)).trans_eq (mul_one _))
    have hε4_le : ε ^ 4 ≤ ε ^ 2 := ((by ring : ε ^ 4 = ε ^ 3 * ε).trans_le
      ((mul_le_mul_of_nonneg_left hε_le_one (by positivity)).trans_eq (mul_one _))).trans hε3_le
    have hyi := hy_nonneg i
    have hterm1 : 4 * y i * u ^ 3 * ε ^ 3 ≤ 4 * y i * u ^ 3 * ε ^ 2 :=
      mul_le_mul_of_nonneg_left hε3_le (by positivity)
    have hterm2 : 0 ≤ 4 * y j * v ^ 3 * ε ^ 3 := by positivity
    have hterm3 : (u ^ 4 + v ^ 4) * ε ^ 4 ≤ (u ^ 4 + v ^ 4) * ε ^ 2 :=
      mul_le_mul_of_nonneg_left hε4_le (by positivity)
    have h1 : -4 * Δf * ε + (6 * y i ^ 2 * u ^ 2 + 6 * y j ^ 2 * v ^ 2) * ε ^ 2 +
          4 * y i * u ^ 3 * ε ^ 3 - 4 * y j * v ^ 3 * ε ^ 3 + (u ^ 4 + v ^ 4) * ε ^ 4 ≤
        -4 * Δf * ε + C₂ * ε ^ 2 := by
      have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε; dsimp only [C₂]; linarith
    have hub : ((y i + u * ε) ^ 4 + (y j - v * ε) ^ 4) - (y i ^ 4 + y j ^ 4) ≤
        ε * (-4 * Δf + C₂ * ε) := (hpoly ▸ h1).trans_eq (by ring)
    have hf_bound : C₂ * ε ≤ 2 * Δf := (le_div_iff₀' hC₂).mp hε_le_f
    have hstrict : ε * (-4 * Δf + C₂ * ε) < 0 := mul_neg_of_pos_of_neg hε_pos (by linarith)
    dsimp only [z] at hdiff ⊢; linarith
  exact hz_obj.not_ge (hmin z hz_nonneg hz_feas)

end HelpersNoDec

section Helpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma cfc_sqrt_conj_orthogonal {X Q : Matrix n n ℝ} (hX : X.PosSemidef)
    (hQ : Qᵀ * Q = 1) : CFC.sqrt (Q * X * Qᵀ) = Q * CFC.sqrt X * Qᵀ := by
  have hS_psd : (Q * CFC.sqrt X * Qᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).mul_mul_conjTranspose_same Q
  refine CFC.sqrt_unique ?_ hS_psd.nonneg
  calc (Q * CFC.sqrt X * Qᵀ) * (Q * CFC.sqrt X * Qᵀ)
      = Q * (CFC.sqrt X * (Qᵀ * Q) * CFC.sqrt X) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * X * Qᵀ := by rw [hQ, Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.nonneg]

private lemma posDef_conj_orthogonal_of_posDef {X Q : Matrix n n ℝ} (hX : X.PosDef)
    (hQ : Qᵀ * Q = 1) : (Q * X * Qᵀ).PosDef := by
  have hinj : Function.Injective Q.vecMul := fun u v huv ↦ by
    have h1 := congrArg (fun w ↦ w ᵥ* Qᵀ) huv; dsimp only at h1
    simpa only [vecMul_vecMul, mul_eq_one_comm.mp hQ, vecMul_one] using h1
  simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same hinj

private lemma posDef_of_orthogonal_diag {X U : Matrix n n ℝ} {σ : n → ℝ}
    (hU : Uᵀ * U = 1) (hσ : ∀ i, 0 < σ i) (hX : X = U * diagonal σ * Uᵀ) : X.PosDef := by
  rw [hX]; exact posDef_conj_orthogonal_of_posDef (PosDef.diagonal hσ) hU

private lemma trace_conj_orthogonal (X : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    (Q * X * Qᵀ).trace = X.trace := by
  calc (Q * X * Qᵀ).trace = (Qᵀ * (Q * X)).trace := trace_mul_comm _ _
    _ = ((Qᵀ * Q) * X).trace := by simp only [Matrix.mul_assoc]
    _ = X.trace := by rw [hQ, Matrix.one_mul]

private lemma nuclearNorm_conj_orthogonal (X : Matrix n n ℝ) {Q : Matrix n n ℝ}
    (hQ : Qᵀ * Q = 1) : nuclearNorm (Q * X * Qᵀ) = nuclearNorm X := by
  have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa only [transpose_transpose] using mul_eq_one_comm.mp hQ
  rw [nuclearNorm_mul_orthogonal hQt, ← nuclearNorm_transpose (Q * X), transpose_mul,
    nuclearNorm_mul_orthogonal hQt, nuclearNorm_transpose]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_conj_orthogonal (X : Matrix n n ℝ) {Q : Matrix n n ℝ}
    (hQ : Qᵀ * Q = 1) : ‖Q * X * Qᵀ‖ = ‖X‖ := by
  have hsq : ‖Q * X * Qᵀ‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self,
      transpose_mul, transpose_mul, transpose_transpose]
    calc (Q * (Xᵀ * Qᵀ) * (Q * X * Qᵀ)).trace
        = (Q * Xᵀ * (Qᵀ * Q) * X * Qᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (Xᵀ * X) * Qᵀ).trace := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Xᵀ * X).trace := trace_conj_orthogonal (Xᵀ * X) hQ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_diagonal_sq (x : n → ℝ) : ‖diagonal x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, diagonal_transpose, diagonal_mul_diagonal,
    trace_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_le_trace_of_posSemidef {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    ‖X‖ ≤ X.trace := by
  obtain ⟨U, σ, hU, hσ, hX_eq, _⟩ := exists_orthogonal_mul_diagonal_sqrt_mul_transpose hX
  have htr : X.trace = ∑ i, σ i := by
    rw [hX_eq, trace_conj_orthogonal (diagonal σ) hU, trace_diagonal]
  have hnorm : ‖X‖ ^ 2 = ∑ i, σ i ^ 2 := by
    rw [hX_eq, frobenius_norm_conj_orthogonal (diagonal σ) hU, frobenius_norm_diagonal_sq]
  refine (sq_le_sq₀ (norm_nonneg X) (htr ▸ Finset.sum_nonneg fun i _ ↦ hσ i)).mp ?_
  rw [hnorm, htr]
  calc ∑ i : n, σ i ^ 2 ≤ ∑ i : n, σ i * (∑ j : n, σ j) :=
        Finset.sum_le_sum fun i _ ↦ (sq (σ i)).symm ▸ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ hσ j) (Finset.mem_univ i)) (hσ i)
    _ = (∑ i : n, σ i) ^ 2 := by rw [← Finset.sum_mul, sq]

end Helpers

/-! ### 3. Minimum Frobenius Norm over a Bures–Wasserstein Ball -/

section MinFrobeniusNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Orthogonal conjugation invariance of `buresWassersteinSq`** on positive-semidefinite
matrices. -/
theorem buresWassersteinSq_conj_orthogonal {A B Q : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hQ : Qᵀ * Q = 1) :
    buresWassersteinSq (Q * A * Qᵀ) (Q * B * Qᵀ) = buresWassersteinSq A B := by
  have hQA : (Q * A * Qᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same Q
  have hQB : (Q * B * Qᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same Q
  rw [buresWassersteinSq_eq_nuclearNorm hQA hQB, buresWassersteinSq_eq_nuclearNorm hA hB,
    trace_conj_orthogonal A hQ, trace_conj_orthogonal B hQ,
    cfc_sqrt_conj_orthogonal hA hQ, cfc_sqrt_conj_orthogonal hB hQ]
  have hmul : (Q * CFC.sqrt A * Qᵀ) * (Q * CFC.sqrt B * Qᵀ) =
      Q * (CFC.sqrt A * CFC.sqrt B) * Qᵀ := by
    calc (Q * CFC.sqrt A * Qᵀ) * (Q * CFC.sqrt B * Qᵀ)
        = Q * (CFC.sqrt A * (Qᵀ * Q) * CFC.sqrt B) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (CFC.sqrt A * CFC.sqrt B) * Qᵀ := by rw [hQ, Matrix.mul_one]
  rw [hmul, nuclearNorm_conj_orthogonal _ hQ]

/-- **Orthogonal conjugation invariance of `buresWassersteinDist`** on positive-semidefinite
matrices. -/
theorem buresWassersteinDist_conj_orthogonal {A B Q : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hQ : Qᵀ * Q = 1) :
    buresWassersteinDist (Q * A * Qᵀ) (Q * B * Qᵀ) = buresWassersteinDist A B := by
  rw [buresWassersteinDist_def, buresWassersteinDist_def,
    buresWassersteinSq_conj_orthogonal hA hB hQ]

/-- **Compactness of `buresPosSemidefBall`**: for every positive-semidefinite `A` and radius `d`,
the positive-semidefinite Bures–Wasserstein ball `buresPosSemidefBall A d` is compact. -/
theorem isCompact_buresPosSemidefBall {A : Matrix n n ℝ} (hA : A.PosSemidef) (d : ℝ) :
    IsCompact (buresPosSemidefBall A d) := by
  rcases lt_or_ge d 0 with hd | hd
  · convert isCompact_empty; ext X
    simp only [mem_buresPosSemidefBall_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hle ↦ not_lt_of_ge ((buresWassersteinDist_nonneg A X).trans hle) hd
  · rw [← fst_image_buresPosSemidefLiftedConstraintSet_eq hA hd]
    let R : ℝ := (Real.sqrt A.trace + d) ^ 2
    let B : Set (Matrix n n ℝ) := {M | ∀ i j, M i j ∈ Set.Icc (-R) R}
    let BK : Set (Matrix n n ℝ) :=
      {M | ∀ i j, M i j ∈ Set.Icc (-(Real.sqrt A.trace + d)) (Real.sqrt A.trace + d)}
    have hB_comp : IsCompact B :=
      isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
    have hBK_comp : IsCompact BK :=
      isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
    have hfst : Continuous (Prod.fst : Matrix n n ℝ × Matrix n n ℝ → Matrix n n ℝ) := continuous_fst
    have hsnd : Continuous (Prod.snd : Matrix n n ℝ × Matrix n n ℝ → Matrix n n ℝ) := continuous_snd
    have hfb_cont : Continuous (fun p : Matrix n n ℝ × Matrix n n ℝ ↦
        fromBlocks p.1 p.2ᵀ p.2 (1 : Matrix n n ℝ)) := by
      refine continuous_matrix fun a b ↦ ?_
      cases a <;> cases b <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply]
      · exact hfst.matrix_elem _ _
      · exact hsnd.matrix_elem _ _
      · exact hsnd.matrix_elem _ _
      · exact continuous_const
    have htr_cont : Continuous (fun p : Matrix n n ℝ × Matrix n n ℝ ↦
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) :=
      (continuous_const.add hfst.matrix_trace).sub
        (continuous_const.mul (continuous_const.matrix_mul hsnd).matrix_trace)
    have hlifted_closed : IsClosed (buresPosSemidefLiftedConstraintSet A d) := by
      rw [buresPosSemidefLiftedConstraintSet_def]
      simp only [mem_scaledContractionBlockSet_iff, Set.ofPred_and]
      exact (isClosed_setOfPred_posSemidef.preimage hfst).inter
        ((isClosed_setOfPred_posSemidef.preimage hfb_cont).inter
          (isClosed_le htr_cont continuous_const))
    have hlifted_sub : buresPosSemidefLiftedConstraintSet A d ⊆ B ×ˢ BK := by
      rintro ⟨X, K⟩ hmem
      obtain ⟨hX, hdist⟩ := (mem_buresPosSemidefBall_iff_exists_lifted hA hd).mpr ⟨K, hmem⟩
      have hsqrt_le : Real.sqrt X.trace ≤ Real.sqrt A.trace + d := by
        calc Real.sqrt X.trace = buresWassersteinDist 0 X := (buresWassersteinDist_zero_left X).symm
          _ ≤ buresWassersteinDist 0 A + buresWassersteinDist A X :=
              buresWassersteinDist_triangle PosSemidef.zero hA hX
          _ ≤ Real.sqrt A.trace + d := by rw [buresWassersteinDist_zero_left]; linarith
      have hrad_nonneg : 0 ≤ Real.sqrt A.trace + d := add_nonneg (Real.sqrt_nonneg _) hd
      have htr_le : X.trace ≤ R :=
        Real.sq_sqrt hX.trace_nonneg ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · open scoped Matrix.Norms.Frobenius in
        have hij_sq : X i j ^ 2 ≤ R ^ 2 := by
          calc X i j ^ 2 ≤ (Xᵀ * X).trace := sq_apply_le_trace_transpose_mul_self X i j
            _ = ‖X‖ ^ 2 := (frobenius_norm_sq_eq_trace_transpose_mul_self X).symm
            _ ≤ X.trace ^ 2 := pow_le_pow_left₀ (norm_nonneg X)
                (frobenius_norm_le_trace_of_posSemidef hX) 2
            _ ≤ R ^ 2 := pow_le_pow_left₀ hX.trace_nonneg htr_le 2
        exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (sq_nonneg _)).mp (by rwa [sq_abs]))
      · have hK_sub : (X - Kᵀ * K).PosSemidef :=
          mem_scaledContractionBlockSet_iff_posSemidef_sub.mp hmem.2.1
        have hKtK_le : (Kᵀ * K).trace ≤ R := by
          have h0 : 0 ≤ (X - Kᵀ * K).trace := hK_sub.trace_nonneg
          rw [trace_sub] at h0; linarith
        have hij_sq : K i j ^ 2 ≤ (Real.sqrt A.trace + d) ^ 2 :=
          (sq_apply_le_trace_transpose_mul_self K i j).trans hKtK_le
        exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hrad_nonneg).mp (by rwa [sq_abs]))
    exact ((hB_comp.prod hBK_comp).of_isClosed_subset hlifted_closed hlifted_sub).image hfst

open scoped Matrix.Norms.Frobenius in
/-- **Degenerate radius regime on `PSD(n)` (`Real.sqrt A.trace ≤ d`)**: when
`Real.sqrt A.trace ≤ d`, the zero matrix belongs to `buresPosSemidefBall A d` and is the unique
global minimizer of the Frobenius norm on `buresPosSemidefBall A d`, with minimum value `0`. -/
theorem isLeast_frobenius_buresPosSemidefBall_of_sqrt_trace_le {A : Matrix n n ℝ} {d : ℝ}
    (hd : Real.sqrt A.trace ≤ d) :
    IsLeast ((fun X : Matrix n n ℝ ↦ ‖X‖) '' buresPosSemidefBall A d) 0 ∧
      ∀ X ∈ buresPosSemidefBall A d,
        IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X ↔ X = 0 := by
  have h0_mem : (0 : Matrix n n ℝ) ∈ buresPosSemidefBall A d := by
    rw [mem_buresPosSemidefBall_iff, buresWassersteinDist_zero_right]; exact ⟨PosSemidef.zero, hd⟩
  refine ⟨⟨⟨0, h0_mem, norm_zero⟩, ?_⟩, fun X _ ↦ ?_⟩
  · rintro _ ⟨X, -, rfl⟩; exact norm_nonneg X
  constructor
  · intro hmin; have hle : ‖X‖ ≤ ‖(0 : Matrix n n ℝ)‖ := hmin h0_mem
    rw [norm_zero] at hle; exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg X))
  · rintro rfl Y _; change ‖(0 : Matrix n n ℝ)‖ ≤ ‖Y‖; rw [norm_zero]; exact norm_nonneg Y

open scoped Matrix.Norms.Frobenius in
/-- **Infimum of the Frobenius norm on `buresPosDefBall` when `Real.sqrt A.trace ≤ d`**: if `A` is
positive definite and `Real.sqrt A.trace ≤ d`, `buresPosDefBall A d` is nonempty, bounded below in
Frobenius norm, and `sInf ((fun X ↦ ‖X‖) '' buresPosDefBall A d) = 0`. -/
theorem sInf_frobenius_buresPosDefBall_eq_zero_of_sqrt_trace_le {A : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosDef) (hd : Real.sqrt A.trace ≤ d) :
    (buresPosDefBall A d).Nonempty ∧
      BddBelow ((fun X : Matrix n n ℝ ↦ ‖X‖) '' buresPosDefBall A d) ∧
      sInf ((fun X : Matrix n n ℝ ↦ ‖X‖) '' buresPosDefBall A d) = 0 := by
  have hd0 : 0 ≤ d := (Real.sqrt_nonneg _).trans hd
  have hA_mem : A ∈ buresPosDefBall A d := by
    rw [mem_buresPosDefBall_iff, buresWassersteinDist_self hA.posSemidef]; exact ⟨hA, hd0⟩
  have hne : ((fun X : Matrix n n ℝ ↦ ‖X‖) '' buresPosDefBall A d).Nonempty := ⟨‖A‖, A, hA_mem, rfl⟩
  have hbdd : BddBelow ((fun X : Matrix n n ℝ ↦ ‖X‖) '' buresPosDefBall A d) :=
    ⟨0, by rintro _ ⟨X, -, rfl⟩; exact norm_nonneg X⟩
  refine ⟨⟨A, hA_mem⟩, hbdd, le_antisymm ?_ (le_csInf hne fun _ ⟨X, _, hX⟩ ↦ hX ▸ norm_nonneg X)⟩
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_; rw [zero_add]
  have hden : 0 < ‖A‖ + 1 := by positivity
  set ε : ℝ := min (1 / 2) (δ / (‖A‖ + 1))
  have hε_pos : 0 < ε := by positivity
  have hεA_mem : ε • A ∈ buresPosDefBall A d := by
    refine ⟨hA.smul hε_pos, ?_⟩
    have hsq : buresWassersteinSq A (ε • A) ≤ A.trace := by
      have hsame := buresWassersteinSq_smul_same zero_le_one hε_pos.le hA.posSemidef
      rw [one_smul, Real.sqrt_one] at hsame; rw [hsame]
      have hsqrt_le : Real.sqrt ε ≤ 1 :=
        Real.sqrt_le_one.mpr ((min_le_left _ _).trans (by norm_num))
      have hsub_le : (1 - Real.sqrt ε) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε; nlinarith
      exact (mul_le_mul_of_nonneg_right hsub_le hA.posSemidef.trace_nonneg).trans_eq (one_mul _)
    calc buresWassersteinDist A (ε • A)
        = Real.sqrt (buresWassersteinSq A (ε • A)) := buresWassersteinDist_def A (ε • A)
      _ ≤ Real.sqrt A.trace := Real.sqrt_le_sqrt hsq
      _ ≤ d := hd
  have hnorm_lt : ‖ε • A‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have h1 : ε * (‖A‖ + 1) ≤ δ := (le_div_iff₀ hden).mp (min_le_right _ _)
    exact (by linarith : ε * ‖A‖ < ε * (‖A‖ + 1)).trans_le h1
  exact (csInf_le hbdd ⟨ε • A, hεA_mem, rfl⟩).trans_lt hnorm_lt

open scoped Matrix.Norms.Frobenius in
/-- **Non-existence of a Frobenius-norm minimizer in `buresPosDefBall` when
`Real.sqrt A.trace ≤ d` (`arXiv:2303.03883v1`, lines 276 and 292–295)**: on a nonempty index type
`n`, if `A.PosDef` and `Real.sqrt A.trace ≤ d`, no positive-definite matrix in
`buresPosDefBall A d` attains the minimum Frobenius norm. -/
theorem no_isMinOn_frobenius_buresPosDefBall_of_sqrt_trace_le [Nonempty n]
    {A : Matrix n n ℝ} {d : ℝ} (hA : A.PosDef) (hd : Real.sqrt A.trace ≤ d) :
    ¬ ∃ X ∈ buresPosDefBall A d, IsMinOn (fun Y ↦ ‖Y‖) (buresPosDefBall A d) X := by
  rintro ⟨X, hX_mem, hmin⟩
  obtain ⟨_, _, hinf⟩ := sInf_frobenius_buresPosDefBall_eq_zero_of_sqrt_trace_le hA hd
  have hX_ne_zero : X ≠ 0 := by
    let i₀ : n := Classical.arbitrary n
    intro h0; have hpos : 0 < X i₀ i₀ := hX_mem.1.diag_pos; rw [h0] at hpos; simp at hpos
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX_ne_zero
  have hle_inf : ‖X‖ ≤ sInf ((fun Y : Matrix n n ℝ ↦ ‖Y‖) '' buresPosDefBall A d) :=
    le_csInf ⟨‖X‖, X, hX_mem, rfl⟩ fun _ ⟨Y, hY, hYeq⟩ ↦ hYeq ▸ hmin hY
  rw [hinf] at hle_inf; exact hX_pos.not_ge hle_inf

open scoped Matrix.Norms.Frobenius in
/-- **Concrete `Fin 2` non-attainment witness in `buresPosDefBall`**: for `A = 1` on `Fin 2` and
`d = 2`, `A` is positive definite, `Real.sqrt A.trace = Real.sqrt 2 ≤ 2`, `buresPosDefBall A 2` is
nonempty with Frobenius-norm infimum `0`, and no minimizer exists in `buresPosDefBall A 2`. -/
theorem no_isMinOn_frobenius_buresPosDefBall_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.PosDef ∧ Real.sqrt A.trace ≤ 2 ∧ (buresPosDefBall A 2).Nonempty ∧
      sInf ((fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖X‖) '' buresPosDefBall A 2) = 0 ∧
      ¬ ∃ X ∈ buresPosDefBall A 2, IsMinOn (fun Y ↦ ‖Y‖) (buresPosDefBall A 2) X := by
  dsimp only
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hd : Real.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ).trace ≤ 2 := by
    rw [trace_one, Fintype.card_fin]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨hne, _, hinf⟩ := sInf_frobenius_buresPosDefBall_eq_zero_of_sqrt_trace_le hA hd
  exact ⟨hA, hd, hne, hinf, no_isMinOn_frobenius_buresPosDefBall_of_sqrt_trace_le hA hd⟩

open scoped Matrix.Norms.Frobenius in
/-- **Existence of a Frobenius-norm minimizer on `buresPosSemidefBall`**: for any
positive-semidefinite `A` and `0 ≤ d`, `X ↦ ‖X‖_F` attains a global minimum on
`buresPosSemidefBall A d`. -/
theorem exists_isMinOn_frobenius_buresPosSemidefBall {A : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hd : 0 ≤ d) :
    ∃ X ∈ buresPosSemidefBall A d, IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X := by
  have hA_mem : A ∈ buresPosSemidefBall A d := by
    rw [mem_buresPosSemidefBall_iff, buresWassersteinDist_self hA]; exact ⟨hA, hd⟩
  exact (isCompact_buresPosSemidefBall hA d).exists_isMinOn ⟨A, hA_mem⟩
    continuous_norm.continuousOn

open scoped Matrix.Norms.Frobenius in
/-- **Existence and uniqueness of the Frobenius-norm minimizer on `buresPosSemidefBall`**: for any
positive-semidefinite `A` and `0 ≤ d`, there exists a unique `X ∈ buresPosSemidefBall A d`
minimizing `Y ↦ ‖Y‖_F` on `buresPosSemidefBall A d`. -/
theorem existsUnique_isMinOn_frobenius_buresPosSemidefBall {A : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hd : 0 ≤ d) :
    ∃! X : Matrix n n ℝ,
      X ∈ buresPosSemidefBall A d ∧ IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X := by
  obtain ⟨X₀, hX₀, hmin₀⟩ := exists_isMinOn_frobenius_buresPosSemidefBall hA hd
  refine ⟨X₀, ⟨hX₀, hmin₀⟩, fun X ⟨hX, hmin⟩ ↦ ?_⟩
  have hnorm_eq : ‖X‖ = ‖X₀‖ := le_antisymm (hmin hX₀) (hmin₀ hX)
  let M : Matrix n n ℝ := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X₀
  have hM_mem : M ∈ buresPosSemidefBall A d :=
    convex_buresPosSemidefBall hA d hX hX₀ (by norm_num) (by norm_num) (by norm_num)
  have hM_ge : ‖X₀‖ ^ 2 ≤ ‖M‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg X₀) (hmin₀ hM_mem) 2
  have hM_sq : 4 * ‖M‖ ^ 2 = ‖X + X₀‖ ^ 2 := by
    have hsmul : M = (1 / 2 : ℝ) • (X + X₀) := (smul_add (1 / 2 : ℝ) X X₀).symm
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have hpara : ‖X + X₀‖ ^ 2 + ‖X - X₀‖ ^ 2 = 2 * ‖X‖ ^ 2 + 2 * ‖X₀‖ ^ 2 := by
    have h1 := norm_add_sq_real X X₀; have h2 := norm_sub_sq_real X X₀; linarith
  have hsub_le : ‖X - X₀‖ ^ 2 ≤ 0 := by rw [hnorm_eq] at hpara; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub_le (sq_nonneg _))))

open scoped Matrix.Norms.Frobenius in
private lemma eq_orthogonal_diag_of_isMinOn_frobenius_buresPosSemidefBall
    {A X U : Matrix n n ℝ} {a : n → ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hU : Uᵀ * U = 1) (hA_eq : A = U * diagonal a * Uᵀ)
    (hX_mem : X ∈ buresPosSemidefBall A d)
    (hmin : IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X) :
    (∀ i, 0 ≤ (Uᵀ * X * U) i i) ∧
      X = U * diagonal (fun i ↦ (Uᵀ * X * U) i i) * Uᵀ := by
  have hd : 0 ≤ d := (buresWassersteinDist_nonneg A X).trans hX_mem.2
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  obtain ⟨X₀, -, huniq⟩ := existsUnique_isMinOn_frobenius_buresPosSemidefBall hA hd
  let Y : Matrix n n ℝ := Uᵀ * X * U
  have hY_psd : Y.PosSemidef := by
    simpa only [Y, conjTranspose_eq_transpose_of_trivial] using
      hX_mem.1.conjTranspose_mul_mul_same U
  have hY_diag : Y = diagonal fun i ↦ Y i i := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [diagonal_apply_ne _ hij]
      let s : n → ℝ := fun k ↦ if k = i then -1 else 1
      let S : Matrix n n ℝ := diagonal s
      let Q : Matrix n n ℝ := U * S * Uᵀ
      have hs_sq : ∀ k, s k * s k = 1 := fun k ↦ by dsimp only [s]; split_ifs <;> norm_num
      have hS_sq : S * S = 1 := by
        rw [diagonal_mul_diagonal]; ext k l; rcases eq_or_ne k l with rfl | hkl
        · simp [hs_sq k]
        · simp [hkl]
      have hQ_symm : Qᵀ = Q := by
        dsimp only [Q]; rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
          Matrix.mul_assoc]
      have hQ_orth : Qᵀ * Q = 1 := by
        rw [hQ_symm]; calc (U * S * Uᵀ) * (U * S * Uᵀ)
            = U * (S * (Uᵀ * U) * S) * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU, Matrix.mul_one, hS_sq, Matrix.mul_one, hUUt]
      have hQA : Q * A * Qᵀ = A := by
        rw [hQ_symm, hA_eq]
        have hSaS : S * diagonal a * S = diagonal a := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1; ext k; calc s k * a k * s k = (s k * s k) * a k := by ring
            _ = a k := by rw [hs_sq k, one_mul]
        calc (U * S * Uᵀ) * (U * diagonal a * Uᵀ) * (U * S * Uᵀ)
            = U * (S * (Uᵀ * U) * diagonal a * (Uᵀ * U) * S) * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * diagonal a * Uᵀ := by rw [hU, Matrix.mul_one, Matrix.mul_one, hSaS]
      have hQX_psd : (Q * X * Qᵀ).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          hX_mem.1.mul_mul_conjTranspose_same Q
      have hQX_mem : Q * X * Qᵀ ∈ buresPosSemidefBall A d := ⟨hQX_psd, by
        calc buresWassersteinDist A (Q * X * Qᵀ)
            = buresWassersteinDist (Q * A * Qᵀ) (Q * X * Qᵀ) := by conv_lhs => rw [← hQA]
          _ = buresWassersteinDist A X := buresWassersteinDist_conj_orthogonal hA hX_mem.1 hQ_orth
          _ ≤ d := hX_mem.2⟩
      have hQX_min : IsMinOn (fun Z ↦ ‖Z‖) (buresPosSemidefBall A d) (Q * X * Qᵀ) := by
        intro Z hZ; change ‖Q * X * Qᵀ‖ ≤ ‖Z‖
        rw [frobenius_norm_conj_orthogonal X hQ_orth]; exact hmin hZ
      have hQX_eq : Q * X * Qᵀ = X :=
        (huniq _ ⟨hQX_mem, hQX_min⟩).trans (huniq _ ⟨hX_mem, hmin⟩).symm
      have hSYS : S * Y * S = Y := by
        calc S * Y * S = (Uᵀ * U) * S * (Uᵀ * X * U) * S * (Uᵀ * U) := by
              rw [hU, Matrix.one_mul, Matrix.mul_one]
          _ = Uᵀ * (Q * X * Qᵀ) * U := by
              change _ = Uᵀ * ((U * S * Uᵀ) * X * (U * S * Uᵀ)ᵀ) * U
              rw [show (U * S * Uᵀ)ᵀ = U * S * Uᵀ from hQ_symm]
              simp only [Matrix.mul_assoc]
          _ = Y := by rw [hQX_eq]
      have hentry := congrFun (congrFun hSYS i) j
      rw [mul_diagonal, diagonal_mul] at hentry
      have hsi : s i = -1 := by simp [s]
      have hsj : s j = 1 := by simp [s, hij.symm]
      rw [hsi, hsj] at hentry; linarith
  refine ⟨fun i ↦ hY_psd.diag_nonneg, ?_⟩
  calc X = (U * Uᵀ) * X * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
    _ = U * Y * Uᵀ := by simp only [Y, Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ Y i i) * Uᵀ := by conv_lhs => rw [hY_diag]

open scoped Matrix.Norms.Frobenius in
/-- **Spectral alignment / commutativity of the Frobenius-norm minimizer**: if `A` is positive
semidefinite and `X ∈ buresPosSemidefBall A d` minimizes `Y ↦ ‖Y‖_F` on `buresPosSemidefBall A d`,
then `A` and `X` commute (`A * X = X * A`). -/
theorem commute_of_isMinOn_frobenius_buresPosSemidefBall {A X : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hX_mem : X ∈ buresPosSemidefBall A d)
    (hmin : IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X) :
    A * X = X * A := by
  obtain ⟨U, a, hU, -, hA_eq, -⟩ := exists_orthogonal_mul_diagonal_sqrt_mul_transpose hA
  obtain ⟨-, hX_eq⟩ :=
    eq_orthogonal_diag_of_isMinOn_frobenius_buresPosSemidefBall hA hU hA_eq hX_mem hmin
  set x : n → ℝ := fun i ↦ (Uᵀ * X * U) i i
  have hcomm_diag : diagonal a * diagonal x = diagonal x * diagonal a := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; exact mul_comm (a i) (x i)
  calc A * X = (U * diagonal a * Uᵀ) * (U * diagonal x * Uᵀ) := by rw [hA_eq, hX_eq]
    _ = U * (diagonal a * (Uᵀ * U) * diagonal x) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal x * (Uᵀ * U) * diagonal a) * Uᵀ := by
        rw [hU, Matrix.mul_one, Matrix.mul_one, hcomm_diag]
    _ = (U * diagonal x * Uᵀ) * (U * diagonal a * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = X * A := by rw [← hX_eq, ← hA_eq]

open scoped Matrix.Norms.Frobenius in
private lemma spectral_kkt_props_of_isMinOn_pos
    {A X U : Matrix n n ℝ} {a : n → ℝ} {d : ℝ}
    (hA : A.PosDef) (hd_pos : 0 < d) (hd : d < Real.sqrt A.trace)
    (hU : Uᵀ * U = 1) (ha : ∀ i, 0 < a i) (hA_eq : A = U * diagonal a * Uᵀ)
    (hX_mem : X ∈ buresPosSemidefBall A d)
    (hmin : IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X) :
    let x : n → ℝ := fun i ↦ (Uᵀ * X * U) i i
    let α : n → ℝ := fun i ↦ Real.sqrt (a i)
    let y : n → ℝ := fun i ↦ Real.sqrt (x i)
    X = U * diagonal x * Uᵀ ∧ buresWassersteinDist A X = d ∧ (∀ i, 0 < x i ∧ x i < a i) ∧
      ∃ lam : ℝ, 0 < lam ∧ ∀ i, 2 * y i ^ 3 = lam * (α i - y i) := by
  dsimp only
  obtain ⟨hx_nonneg, hX_eq⟩ :=
    eq_orthogonal_diag_of_isMinOn_frobenius_buresPosSemidefBall hA.posSemidef hU hA_eq hX_mem hmin
  set x : n → ℝ := fun i ↦ (Uᵀ * X * U) i i
  set α : n → ℝ := fun i ↦ Real.sqrt (a i)
  set y : n → ℝ := fun i ↦ Real.sqrt (x i)
  have hα_pos : ∀ i, 0 < α i := fun i ↦ Real.sqrt_pos.mpr (ha i)
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i ↦ Real.sqrt_nonneg (x i)
  have hy_sq : (fun i ↦ y i ^ 2) = x := funext fun i ↦ Real.sq_sqrt (hx_nonneg i)
  have htrA : A.trace = ∑ i, α i ^ 2 := by
    rw [hA_eq, trace_conj_orthogonal (diagonal a) hU, trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.sq_sqrt (ha i).le).symm
  have hd_sq_lt : d ^ 2 < ∑ i, α i ^ 2 := by
    have hlt := pow_lt_pow_left₀ hd hd_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hA.posSemidef.trace_nonneg, htrA] at hlt
  have hbw_cand (z : n → ℝ) (hz : ∀ i, 0 ≤ z i) :
      buresWassersteinSq A (U * diagonal (fun i ↦ z i ^ 2) * Uᵀ) = ∑ i, (α i - z i) ^ 2 := by
    rw [hA_eq, buresWassersteinSq_conj_orthogonal
      (PosSemidef.diagonal fun i ↦ (ha i).le) (PosSemidef.diagonal fun i ↦ sq_nonneg (z i)) hU,
      buresWassersteinSq_diagonal (fun i ↦ (ha i).le) (fun i ↦ sq_nonneg (z i))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.sqrt_sq (hz i)]
  have hnorm_cand (z : n → ℝ) :
      ‖U * diagonal (fun i ↦ z i ^ 2) * Uᵀ‖ ^ 2 = ∑ i, z i ^ 4 := by
    rw [frobenius_norm_conj_orthogonal _ hU, frobenius_norm_diagonal_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hy_feas : ∑ i, (α i - y i) ^ 2 ≤ d ^ 2 := by
    have hsq : buresWassersteinSq A X ≤ d ^ 2 := by
      rw [← sq_buresWassersteinDist hA.posSemidef hX_mem.1]
      exact pow_le_pow_left₀ (buresWassersteinDist_nonneg A X) hX_mem.2 2
    have hbw_y := hbw_cand y hy_nonneg
    rw [hy_sq, ← hX_eq] at hbw_y; exact hbw_y.symm.trans_le hsq
  have hy_min : ∀ z : n → ℝ, (∀ i, 0 ≤ z i) → ∑ i, (α i - z i) ^ 2 ≤ d ^ 2 →
      ∑ i, y i ^ 4 ≤ ∑ i, z i ^ 4 := by
    intro z hz hz_feas
    let Z : Matrix n n ℝ := U * diagonal (fun i ↦ z i ^ 2) * Uᵀ
    have hZ_psd : Z.PosSemidef := by
      simpa only [Z, conjTranspose_eq_transpose_of_trivial] using
        (PosSemidef.diagonal fun i ↦ sq_nonneg (z i)).mul_mul_conjTranspose_same U
    have hZ_mem : Z ∈ buresPosSemidefBall A d := ⟨hZ_psd, by
      rw [buresWassersteinDist_def, hbw_cand z hz]; exact Real.sqrt_le_iff.mpr ⟨hd_pos.le, hz_feas⟩⟩
    have hle : ‖X‖ ^ 2 ≤ ‖Z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg X) (hmin hZ_mem) 2
    have hny := hnorm_cand y; rw [hy_sq, ← hX_eq] at hny
    rw [← hny, ← hnorm_cand z]; exact hle
  have hy_le_α : ∀ i, y i ≤ α i := fun i ↦ by
    by_contra hgt; have hlt : α i < y i := lt_of_not_ge hgt
    let z : n → ℝ := Function.update y i (α i)
    have hz_nonneg : ∀ k, 0 ≤ z k := fun k ↦ by
      by_cases hk : k = i
      · rw [hk]; simp [z, (hα_pos i).le]
      · simp [z, hk, hy_nonneg k]
    have hz_feas : ∑ k, (α k - z k) ^ 2 ≤ d ^ 2 := by
      have hdiff := sum_update_single_sub (fun k t ↦ (α k - t) ^ 2) y i (α i)
      have hsq_nonneg : 0 ≤ (α i - y i) ^ 2 := sq_nonneg _
      dsimp only [z] at hdiff ⊢; linarith
    have hz_lt : ∑ k, z k ^ 4 < ∑ k, y k ^ 4 := by
      have hdiff := sum_update_single_sub (fun _ t ↦ t ^ 4) y i (α i)
      have hpow : α i ^ 4 < y i ^ 4 := pow_lt_pow_left₀ hlt (hα_pos i).le (by norm_num)
      dsimp only [z] at hdiff ⊢; linarith
    exact hz_lt.not_ge (hy_min z hz_nonneg hz_feas)
  have hy_nonzero : ∃ j, 0 < y j := by
    by_contra hall; push Not at hall
    have hy0 : ∀ j, y j = 0 := fun j ↦ le_antisymm (hall j) (hy_nonneg j)
    have hsum_eq : ∑ i, (α i - y i) ^ 2 = ∑ i, α i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hy0 i, sub_zero]
    linarith
  have hy_eq_d : ∑ i, (α i - y i) ^ 2 = d ^ 2 := by
    refine le_antisymm hy_feas ?_; by_contra hlt_d
    have hlt : ∑ i, (α i - y i) ^ 2 < d ^ 2 := lt_of_not_ge hlt_d
    obtain ⟨j, hyj⟩ := hy_nonzero
    set gap : ℝ := d ^ 2 - ∑ i, (α i - y i) ^ 2
    have hgap : 0 < gap := sub_pos.mpr hlt
    set B : ℝ := 2 * (α j - y j) + 1
    have hB : 0 < B := by have := hy_le_α j; linarith
    set ε : ℝ := min (min (y j) 1) (gap / B)
    have hε_pos : 0 < ε := by positivity
    have hε_le_yj : ε ≤ y j := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le_one : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hε_le_gap : ε ≤ gap / B := min_le_right _ _
    let z : n → ℝ := Function.update y j (y j - ε)
    have hz_nonneg : ∀ k, 0 ≤ z k := fun k ↦ by
      by_cases hk : k = j
      · rw [hk]; simp only [z, Function.update_self]; linarith
      · simp [z, hk, hy_nonneg k]
    have hz_feas : ∑ k, (α k - z k) ^ 2 ≤ d ^ 2 := by
      have hdiff := sum_update_single_sub (fun k t ↦ (α k - t) ^ 2) y j (y j - ε)
      have hpoly : (α j - (y j - ε)) ^ 2 - (α j - y j) ^ 2 = 2 * (α j - y j) * ε + ε ^ 2 := by
        ring
      have hε2 : ε ^ 2 ≤ ε :=
        (sq ε).trans_le ((mul_le_mul_of_nonneg_left hε_le_one hε_pos.le).trans_eq (mul_one _))
      have hBε : B * ε ≤ gap := (le_div_iff₀' hB).mp hε_le_gap
      dsimp only [z, B, gap] at hdiff hBε ⊢; linarith
    have hz_lt : ∑ k, z k ^ 4 < ∑ k, y k ^ 4 := by
      have hdiff := sum_update_single_sub (fun _ t ↦ t ^ 4) y j (y j - ε)
      have hpow : (y j - ε) ^ 4 < y j ^ 4 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      dsimp only [z] at hdiff ⊢; linarith
    exact hz_lt.not_ge (hy_min z hz_nonneg hz_feas)
  have hdist_eq : buresWassersteinDist A X = d := by
    have hbw_y := hbw_cand y hy_nonneg; rw [hy_sq, ← hX_eq, hy_eq_d] at hbw_y
    rw [buresWassersteinDist_def, hbw_y, Real.sqrt_sq hd_pos.le]
  have hy_pos : ∀ i, 0 < y i := fun i ↦ by
    refine lt_of_le_of_ne (hy_nonneg i) fun hyi0 ↦ ?_
    have hyi : y i = 0 := hyi0.symm; obtain ⟨j, hyj⟩ := hy_nonzero
    have hij : i ≠ j := fun heq ↦ hyj.ne' (heq ▸ hyi)
    have hu : 0 < α j - y j + 1 := by have := hy_le_α j; linarith
    refine not_exists_two_coord_descent hy_nonneg hy_feas hy_min hij hyj hu (hα_pos i) ?_ ?_
    · rw [hyi, sub_zero]
      calc (α j - y j) * α i = α i * (α j - y j) := mul_comm _ _
        _ < α i * (α j - y j + 1) := mul_lt_mul_of_pos_left (lt_add_one _) (hα_pos i)
    · rw [hyi, zero_pow (by norm_num), zero_mul]; exact mul_pos (pow_pos hyj 3) (hα_pos i)
  have hy_lt_α : ∀ j, y j < α j := fun j ↦ by
    refine lt_of_le_of_ne (hy_le_α j) fun heq ↦ ?_
    have hex_gap : ∃ i, 0 < α i - y i := by
      by_contra hall; push Not at hall
      have h0 : ∀ k, α k - y k = 0 := fun k ↦ le_antisymm (hall k) (sub_nonneg.mpr (hy_le_α k))
      have hsum0 : ∑ k, (α k - y k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [h0 k, zero_pow two_ne_zero]
      have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos; linarith
    obtain ⟨i, hgap_i⟩ := hex_gap
    have hij : i ≠ j := fun h ↦ by rw [h] at hgap_i; linarith
    have hu : 0 < y j ^ 3 / (2 * y i ^ 3) := by
      have := hy_pos i; have := hy_pos j; positivity
    refine not_exists_two_coord_descent hy_nonneg hy_feas hy_min hij (hy_pos j) hu zero_lt_one ?_ ?_
    · rw [heq, sub_self, zero_mul]; exact mul_pos hgap_i (by rw [← heq]; exact hu)
    · have hyi3 : 0 < y i ^ 3 := pow_pos (hy_pos i) 3
      have hcalc : y i ^ 3 * (y j ^ 3 / (2 * y i ^ 3)) = y j ^ 3 / 2 := by
        rw [mul_div_assoc', mul_comm (y i ^ 3) (y j ^ 3), mul_div_mul_right _ _ hyi3.ne']
      rw [hcalc, mul_one]; have hyj3 : 0 < y j ^ 3 := pow_pos (hy_pos j) 3; linarith
  have hx_bounds : ∀ i, 0 < x i ∧ x i < a i := fun i ↦ by
    have hlo : 0 < y i ^ 2 := sq_pos_of_pos (hy_pos i)
    have hhi : y i ^ 2 < α i ^ 2 := pow_lt_pow_left₀ (hy_lt_α i) (hy_nonneg i) (by norm_num)
    have hyi_eq : y i ^ 2 = x i := Real.sq_sqrt (hx_nonneg i)
    have hαi_eq : α i ^ 2 = a i := Real.sq_sqrt (ha i).le
    exact ⟨hyi_eq ▸ hlo, hyi_eq ▸ hαi_eq ▸ hhi⟩
  have hratio : ∀ i j, y i ^ 3 * (α j - y j) = y j ^ 3 * (α i - y i) := by
    have hle_ratio : ∀ i j, y i ^ 3 * (α j - y j) ≤ y j ^ 3 * (α i - y i) := fun i j ↦ by
      by_contra hgt; have hlt : y j ^ 3 * (α i - y i) < y i ^ 3 * (α j - y j) := lt_of_not_ge hgt
      have hji : j ≠ i := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hv : 0 < α j - y j := sub_pos.mpr (hy_lt_α j)
      have hyj3 : 0 < y j ^ 3 := pow_pos (hy_pos j) 3
      have hyi3 : 0 < y i ^ 3 := pow_pos (hy_pos i) 3
      set u : ℝ := ((α i - y i) + y i ^ 3 * (α j - y j) / y j ^ 3) / 2
      have hgap_i : 0 < α i - y i := sub_pos.mpr (hy_lt_α i); have hu : 0 < u := by positivity
      have hu_gt : α i - y i < u := by
        have hdiv_gt : α i - y i < y i ^ 3 * (α j - y j) / y j ^ 3 :=
          (lt_div_iff₀ hyj3).mpr (by linarith)
        dsimp only [u]; linarith
      refine not_exists_two_coord_descent hy_nonneg hy_feas hy_min hji (hy_pos i) hu hv ?_ ?_
      · calc (α i - y i) * (α j - y j) = (α j - y j) * (α i - y i) := mul_comm _ _
          _ < (α j - y j) * u := mul_lt_mul_of_pos_left hu_gt hv
      · have hcalc : y j ^ 3 * u = (y j ^ 3 * (α i - y i) + y i ^ 3 * (α j - y j)) / 2 := by
          dsimp only [u]; rw [mul_div_assoc', mul_add, mul_div_cancel₀ _ hyj3.ne']
        rw [hcalc]; linarith
    exact fun i j ↦ le_antisymm (hle_ratio i j) (hle_ratio j i)
  have hne : Nonempty n := by
    by_contra hemp; have : IsEmpty n := not_nonempty_iff.mp hemp
    have h0 : A.trace = 0 := by simp [trace]
    rw [h0, Real.sqrt_zero] at hd; exact hd.not_ge hd_pos.le
  let i₀ : n := Classical.arbitrary n
  let lam : ℝ := 2 * y i₀ ^ 3 / (α i₀ - y i₀)
  have hgap₀ : 0 < α i₀ - y i₀ := sub_pos.mpr (hy_lt_α i₀)
  have hlam_pos : 0 < lam := by have := hy_pos i₀; dsimp only [lam]; positivity
  refine ⟨hX_eq, hdist_eq, hx_bounds, lam, hlam_pos, fun i ↦ ?_⟩
  dsimp only [lam]; have hr := hratio i i₀
  rw [div_mul_eq_mul_div, eq_div_iff hgap₀.ne']; linarith

open scoped Matrix.Norms.Frobenius in
/-- **Strict positive definiteness in the non-degenerate radius regime
(`0 ≤ d < Real.sqrt A.trace`)**: if `A` is positive definite and `0 ≤ d < Real.sqrt A.trace`, then
every Frobenius-norm minimizer `X` on `buresPosSemidefBall A d` is strictly positive definite
(`X.PosDef`, hence `X ∈ buresPosDefBall A d`) and satisfies `buresWassersteinDist A X = d`. -/
theorem posDef_of_isMinOn_frobenius_buresPosSemidefBall {A X : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosDef) (hd₀ : 0 ≤ d) (hd : d < Real.sqrt A.trace)
    (hX_mem : X ∈ buresPosSemidefBall A d)
    (hmin : IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X) :
    X.PosDef ∧ buresWassersteinDist A X = d := by
  rcases hd₀.lt_or_eq with hd_pos | rfl
  · obtain ⟨U, a, hU, ha, hA_eq, -⟩ :=
      exists_orthogonal_mul_diagonal_sqrt_mul_transpose_of_posDef hA
    obtain ⟨hX_eq, hdist_eq, hx_bounds, -⟩ :=
      spectral_kkt_props_of_isMinOn_pos hA hd_pos hd hU ha hA_eq hX_mem hmin
    exact ⟨posDef_of_orthogonal_diag hU (fun i ↦ (hx_bounds i).1) hX_eq, hdist_eq⟩
  · have hdist0 : buresWassersteinDist A X = 0 :=
      le_antisymm hX_mem.2 (buresWassersteinDist_nonneg A X)
    have hXA : X = A := ((buresWassersteinDist_eq_zero_iff hA.posSemidef hX_mem.1).mp hdist0).symm
    exact ⟨hXA ▸ hA, hdist0⟩

open scoped Matrix.Norms.Frobenius in
/-- **Existence and uniqueness on the open positive-definite ball `buresPosDefBall` when
`0 ≤ d < Real.sqrt A.trace`**: in the non-degenerate regime `0 ≤ d < Real.sqrt A.trace` (including
Table 1 Row 3 of `arXiv:2303.03883v1`), `X ↦ ‖X‖_F` attains a unique global minimum on
`buresPosDefBall A d`, coinciding with the unique minimizer on `buresPosSemidefBall A d`. -/
theorem existsUnique_isMinOn_frobenius_buresPosDefBall {A : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosDef) (hd₀ : 0 ≤ d) (hd : d < Real.sqrt A.trace) :
    ∃! X : Matrix n n ℝ,
      X ∈ buresPosDefBall A d ∧ IsMinOn (fun Y ↦ ‖Y‖) (buresPosDefBall A d) X := by
  obtain ⟨X₀, ⟨hX₀_psd, hmin₀_psd⟩, huniq_psd⟩ :=
    existsUnique_isMinOn_frobenius_buresPosSemidefBall hA.posSemidef hd₀
  obtain ⟨hX₀_pd, -⟩ :=
    posDef_of_isMinOn_frobenius_buresPosSemidefBall hA hd₀ hd hX₀_psd hmin₀_psd
  have hX₀_mem : X₀ ∈ buresPosDefBall A d := ⟨hX₀_pd, hX₀_psd.2⟩
  have hmin₀ : IsMinOn (fun Y ↦ ‖Y‖) (buresPosDefBall A d) X₀ :=
    fun Y hY ↦ hmin₀_psd ⟨hY.1.posSemidef, hY.2⟩
  refine ⟨X₀, ⟨hX₀_mem, hmin₀⟩, fun X ⟨hX_mem, hmin⟩ ↦ ?_⟩
  exact huniq_psd X ⟨⟨hX_mem.1.posSemidef, hX_mem.2⟩,
    fun Y hY ↦ (hmin hX₀_mem).trans (hmin₀_psd hY)⟩

open scoped Matrix.Norms.Frobenius in
/-- **Exact spectral and KKT cubic characterization of `min_{ρ(A, X) ≤ d} ‖X‖_F` when
`0 < d < Real.sqrt A.trace`**: for any positive-definite `A = U * diagonal a * Uᵀ` (`Uᵀ * U = 1`,
`0 < a i`) and any `X ∈ buresPosDefBall A d` minimizing `Y ↦ ‖Y‖_F` on `buresPosDefBall A d`:
1. `X` commutes with `A` and shares the eigenbasis `X = U * diagonal x * Uᵀ`;
2. `buresWassersteinDist A X = d` (active boundary);
3. `0 < x i < a i` for every `i`;
4. there exists a strictly positive Lagrange multiplier `lam > 0` such that
   `2 * Real.sqrt (x i) ^ 3 = lam * (Real.sqrt (a i) - Real.sqrt (x i))` for every `i`. -/
theorem spectral_kkt_of_isMinOn_frobenius_buresPosDefBall {A X U : Matrix n n ℝ} {a : n → ℝ}
    {d : ℝ} (hA : A.PosDef) (hd_pos : 0 < d) (hd : d < Real.sqrt A.trace)
    (hU : Uᵀ * U = 1) (ha : ∀ i, 0 < a i) (hA_eq : A = U * diagonal a * Uᵀ)
    (hX_mem : X ∈ buresPosDefBall A d)
    (hmin : IsMinOn (fun Y ↦ ‖Y‖) (buresPosDefBall A d) X) :
    ∃ (x : n → ℝ) (lam : ℝ),
      X = U * diagonal x * Uᵀ ∧ A * X = X * A ∧ buresWassersteinDist A X = d ∧
        (∀ i, 0 < x i ∧ x i < a i) ∧ 0 < lam ∧
        ∀ i, 2 * Real.sqrt (x i) ^ 3 = lam * (Real.sqrt (a i) - Real.sqrt (x i)) := by
  obtain ⟨X₀, ⟨hX₀_psd, hmin₀_psd⟩, -⟩ :=
    existsUnique_isMinOn_frobenius_buresPosSemidefBall hA.posSemidef hd_pos.le
  obtain ⟨hX₀_pd, -⟩ :=
    posDef_of_isMinOn_frobenius_buresPosSemidefBall hA hd_pos.le hd hX₀_psd hmin₀_psd
  have hX_psd : X ∈ buresPosSemidefBall A d := ⟨hX_mem.1.posSemidef, hX_mem.2⟩
  have hX_min_psd : IsMinOn (fun Y ↦ ‖Y‖) (buresPosSemidefBall A d) X :=
    fun Y hY ↦ (hmin ⟨hX₀_pd, hX₀_psd.2⟩).trans (hmin₀_psd hY)
  have hcomm := commute_of_isMinOn_frobenius_buresPosSemidefBall hA.posSemidef hX_psd hX_min_psd
  obtain ⟨hX_eq, hdist_eq, hx_bounds, lam, hlam_pos, hlam_eq⟩ :=
    spectral_kkt_props_of_isMinOn_pos hA hd_pos hd hU ha hA_eq hX_psd hX_min_psd
  exact ⟨fun i ↦ (Uᵀ * X * U) i i, lam, hX_eq, hcomm, hdist_eq, hx_bounds, hlam_pos, hlam_eq⟩

open scoped Matrix.Norms.Frobenius in
/-- **Closed-form anisotropic `Fin 2` witness for `min_{ρ(A, X) ≤ d} ‖X‖_F`**: for
`A = diagonal ![100, 4]` and `d = Real.sqrt 65` (`0 < d < Real.sqrt 104 = Real.sqrt A.trace`),
the unique Frobenius-norm minimizer over `buresPosDefBall A d` (and `buresPosSemidefBall A d`) is
`X_opt = diagonal ![4, 1]`, with `buresWassersteinDist A X_opt = Real.sqrt 65`,
`‖X_opt‖_F = Real.sqrt 17`, and KKT multiplier `lam = 2`. -/
theorem min_frobenius_buresPosDefBall_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![100, 4]
    let d : ℝ := Real.sqrt 65
    let X_opt : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    A.PosDef ∧ 0 < d ∧ d < Real.sqrt A.trace ∧ X_opt ∈ buresPosDefBall A d ∧
      buresWassersteinDist A X_opt = d ∧ ‖X_opt‖ = Real.sqrt 17 ∧
      IsMinOn (fun Y ↦ ‖Y‖) (buresPosDefBall A d) X_opt ∧
      (∀ Y ∈ buresPosDefBall A d, IsMinOn (fun Z ↦ ‖Z‖) (buresPosDefBall A d) Y ↔ Y = X_opt) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![100, 4]
  set d : ℝ := Real.sqrt 65
  set X_opt : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  have ha : ∀ i : Fin 2, 0 < (![100, 4] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hA : A.PosDef := PosDef.diagonal ha
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by norm_num)
  have htrA : A.trace = 104 := by simp [A, trace_diagonal, Fin.sum_univ_two]; norm_num
  have hd_lt : d < Real.sqrt A.trace := by
    rw [htrA]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbw_X : buresWassersteinDist A X_opt = d := by
    rw [buresWassersteinDist_def,
      buresWassersteinSq_diagonal (fun i ↦ (ha i).le) (fun i ↦ by fin_cases i <;> norm_num),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsqrt100, hsqrt4, Real.sqrt_one]
    norm_num [d]
  have hX_pd : X_opt.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnorm_X : ‖X_opt‖ = Real.sqrt 17 := by
    have hsq : ‖X_opt‖ ^ 2 = 17 := by rw [frobenius_norm_diagonal_sq, Fin.sum_univ_two]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg X_opt), hsq]
  obtain ⟨M, ⟨hM_mem, hM_min⟩, hM_uniq⟩ :=
    existsUnique_isMinOn_frobenius_buresPosDefBall hA hd_pos.le hd_lt
  have h1_orth : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hA_one : A = 1 * diagonal ![100, 4] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by simp [A]
  obtain ⟨x, lam, hM_eq, -, hM_dist, hx_bounds, hlam_pos, hlam_eq⟩ :=
    spectral_kkt_of_isMinOn_frobenius_buresPosDefBall hA hd_pos hd_lt h1_orth ha hA_one
      hM_mem hM_min
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one] at hM_eq
  set y₀ : ℝ := Real.sqrt (x 0); set y₁ : ℝ := Real.sqrt (x 1)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (hx_bounds 0).1
  have hy₁_pos : 0 < y₁ := Real.sqrt_pos.mpr (hx_bounds 1).1
  have hy₀_lt : y₀ < 10 := by
    rw [← hsqrt100]; exact Real.sqrt_lt_sqrt (hx_bounds 0).1.le ((hx_bounds 0).2 : x 0 < 100)
  have hy₁_lt : y₁ < 2 := by
    rw [← hsqrt4]; exact Real.sqrt_lt_sqrt (hx_bounds 1).1.le ((hx_bounds 1).2 : x 1 < 4)
  have hkkt0 : 2 * y₀ ^ 3 = lam * (10 - y₀) := by
    have h0 : 2 * y₀ ^ 3 = lam * (Real.sqrt 100 - y₀) := hlam_eq 0; rwa [hsqrt100] at h0
  have hkkt1 : 2 * y₁ ^ 3 = lam * (2 - y₁) := by
    have h1 : 2 * y₁ ^ 3 = lam * (Real.sqrt 4 - y₁) := hlam_eq 1; rwa [hsqrt4] at h1
  have hcross : y₀ ^ 3 * (2 - y₁) = y₁ ^ 3 * (10 - y₀) := by
    have h2 : 2 * (lam * (y₀ ^ 3 * (2 - y₁))) = 2 * (lam * (y₁ ^ 3 * (10 - y₀))) := by
      calc 2 * (lam * (y₀ ^ 3 * (2 - y₁))) = lam * (2 * y₀ ^ 3) * (2 - y₁) := by ring
        _ = lam * (lam * (10 - y₀)) * (2 - y₁) := by rw [hkkt0]
        _ = lam * (lam * (2 - y₁)) * (10 - y₀) := by ring
        _ = lam * (2 * y₁ ^ 3) * (10 - y₀) := by rw [hkkt1]
        _ = 2 * (lam * (y₁ ^ 3 * (10 - y₀))) := by ring
    exact mul_left_cancel₀ hlam_pos.ne' (by linarith)
  have hdist65 : (10 - y₀) ^ 2 + (2 - y₁) ^ 2 = 65 := by
    have hsq : buresWassersteinSq A M = 65 := by
      have h1 := sq_buresWassersteinDist hA.posSemidef hM_mem.1.posSemidef
      rw [hM_dist] at h1; rw [← h1]; exact Real.sq_sqrt (by norm_num)
    rw [hM_eq, buresWassersteinSq_diagonal (fun i ↦ (ha i).le)
      (fun i ↦ (hx_bounds i).1.le), Fin.sum_univ_two] at hsq
    change (Real.sqrt 100 - y₀) ^ 2 + (Real.sqrt 4 - y₁) ^ 2 = 65 at hsq
    rwa [hsqrt100, hsqrt4] at hsq
  have hy₀_eq : y₀ = 2 := by
    rcases lt_trichotomy y₀ 2 with hlt | heq | hgt
    · exfalso
      have hy₁_lt1 : y₁ < 1 := by
        by_contra hge; have hy₁_ge : 1 ≤ y₁ := le_of_not_gt hge
        have h0 : y₀ ^ 3 < 8 :=
          (pow_lt_pow_left₀ hlt hy₀_pos.le (by norm_num)).trans_eq (by norm_num)
        have h1 : 1 ≤ y₁ ^ 3 :=
          (by norm_num : (1 : ℝ) = 1 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hy₁_ge 3)
        have h2 : y₀ ^ 3 * (2 - y₁) < 8 * 1 := by nlinarith
        have h3 : 8 * 1 < y₁ ^ 3 * (10 - y₀) := by nlinarith
        linarith
      nlinarith
    · exact heq
    · exfalso
      have hy₁_gt1 : 1 < y₁ := by
        by_contra hle; have hy₁_le : y₁ ≤ 1 := le_of_not_gt hle
        have h0 : 8 < y₀ ^ 3 :=
          (by norm_num : (8 : ℝ) = 2 ^ 3).trans_lt
            (pow_lt_pow_left₀ hgt (by norm_num) (by norm_num))
        have h1 : y₁ ^ 3 ≤ 1 :=
          (pow_le_pow_left₀ hy₁_pos.le hy₁_le 3).trans_eq (by norm_num)
        have h2 : 8 * 1 < y₀ ^ 3 * (2 - y₁) := by nlinarith
        have h3 : y₁ ^ 3 * (10 - y₀) < 8 * 1 := by nlinarith
        linarith
      nlinarith
  have hy₁_eq : y₁ = 1 := by
    rw [hy₀_eq] at hdist65
    have h2 : 2 - y₁ = 1 := (sq_eq_one_iff.mp (by linarith : (2 - y₁) ^ 2 = 1)).resolve_right
      (by linarith)
    linarith
  have hM_eq_X : M = X_opt := by
    rw [hM_eq]; congr 1; ext i; fin_cases i
    · have h0 : x 0 = y₀ ^ 2 := (Real.sq_sqrt (hx_bounds 0).1.le).symm
      change x 0 = 4; rw [h0, hy₀_eq]; norm_num
    · have h1 : x 1 = y₁ ^ 2 := (Real.sq_sqrt (hx_bounds 1).1.le).symm
      change x 1 = 1; rw [h1, hy₁_eq]; norm_num
  rw [hM_eq_X] at hM_min hM_uniq
  refine ⟨hA, hd_pos, hd_lt, ⟨hX_pd, hbw_X.le⟩, hbw_X, hnorm_X, hM_min, fun Y hY ↦ ?_⟩
  exact ⟨fun hY_min ↦ hM_uniq Y ⟨hY, hY_min⟩, fun hEq ↦ hEq ▸ hM_min⟩

end MinFrobeniusNorm

end Papers.arxiv_2303_03883

end

end
