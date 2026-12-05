module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Żuławiński, Aleksandra Grzesiek,
   Radosław Zimroz, Agnieszka Wyłomańska, "Identification and validation of periodic
   autoregressive model with additive noise: finite-variance case", arXiv:2308.11265 (v2),
   https://arxiv.org/abs/2308.11265v2, DOI: https://doi.org/10.1016/j.cam.2023.115131. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11265.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Residual Matrix Representation and Covariance Matrix Properties

This module establishes the noise-innovation representation of the residuals $R_t$ of a
finite-variance noise-corrupted $\mathrm{PAR}(p)$ model, the Appendix A matrix representation
$\mathbf{R}_n = \bm{\xi}_n + \mathbf{Z}_n \mathbf{A}$ of $T$-dimensional residual blocks, the
agreement of $\mathbf{\Gamma}^R = \sigma_\xi^2 \mathbf{I}_T + \sigma_Z^2 \mathbf{A}' \mathbf{A}$
with the explicit entrywise covariance formula $\gamma^R(k, l)$, the full column rank of
$\mathbf{A}$, positive semidefiniteness and positive definiteness of $\mathbf{\Gamma}^R$, and
the first- and second-moment identities $\mathbb{E}[\mathbf{R}_n] = \mathbf{0}$ and
$\mathrm{Cov}(\mathbf{R}_n) = \mathbf{\Gamma}^R$.

## Main declarations

- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.residual_eq_noise`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.residual_eq_innov_sub_extCoeff`: expansion of
  $R_t$ in terms of $\xi_t$ and $Z_t, \dots, Z_{t-p}$.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.memLp_residual`,
  `Papers.arxiv_2308_11265.aemeasurable_residualVec`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.aemeasurable_residualVec`: square-integrability
  of $R_t$ and a.e. measurability of $\mathbf{R}_n$.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.residualVec_eq_matrix_rep`: Appendix A identity
  $\mathbf{R}_n = \bm{\xi}_n + \mathbf{Z}_n \mathbf{A}$.
- `Papers.arxiv_2308_11265.residualCovMatrix_eq_residualCovEntry`,
  `Papers.arxiv_2308_11265.residualMatrix_mulVec_injective`,
  `Papers.arxiv_2308_11265.posSemidef_residualCovMatrix`,
  `Papers.arxiv_2308_11265.posDef_residualCovMatrix`: equivalence between matrix and piecewise
  covariance formulas, full column rank of $\mathbf{A}$, and positive definiteness of
  $\mathbf{\Gamma}^R$.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.integral_residualVec_eq_zero`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.cov_residualVec_eq_residualCovMatrix`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.integral_residual_mul_eq_residualCovEntry`:
  zero mean and exact covariance matrix $\mathbf{\Gamma}^R$ of each residual block
  $\mathbf{R}_n$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11265v2`):

- Section 2, Eqs. (4)–(5):
  `IsNoiseCorruptedPAR.residual_eq_noise`, `IsNoiseCorruptedPAR.residual_eq_innov_sub_extCoeff`,
  `IsNoiseCorruptedPAR.memLp_residual`, `aemeasurable_residualVec`, and
  `IsNoiseCorruptedPAR.aemeasurable_residualVec`.
- Appendix A, Eqs. (A.1)–(A.2):
  `IsNoiseCorruptedPAR.residualVec_eq_matrix_rep` and `residualMatrix_mulVec_injective`.
- Section 2, Eq. (7) and Appendix A, Eq. (A.3):
  `residualCovMatrix_eq_residualCovEntry`, `posSemidef_residualCovMatrix`,
  `posDef_residualCovMatrix`, `IsNoiseCorruptedPAR.integral_residualVec_eq_zero`,
  `IsNoiseCorruptedPAR.cov_residualVec_eq_residualCovMatrix`, and
  `IsNoiseCorruptedPAR.integral_residual_mul_eq_residualCovEntry`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace Papers.arxiv_2308_11265

/-! ### Residual representation in terms of innovations and additive noise -/

section ResidualRepresentation

/-- Expression of the residual $R_t$ of a noise-corrupted $\mathrm{PAR}(p)$ model in terms of
innovations $\xi_t$ and additive noise $Z_t, \dots, Z_{t-p}$:
$R_t = \xi_t + Z_t - \sum_{j=1}^p \phi_j(t) Z_{t-j}$. -/
theorem IsNoiseCorruptedPAR.residual_eq_noise {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) (ω : Ω) :
    residual p φ Y t ω = ξ t ω + Z t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * Z (t - (j : ℤ)) ω := by
  rw [residual_apply, h.add_eq t ω]
  have hsum :
      ∑ j ∈ Finset.Icc 1 p, φ j t * Y (t - (j : ℤ)) ω =
        (∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω) +
          ∑ j ∈ Finset.Icc 1 p, φ j t * Z (t - (j : ℤ)) ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h.add_eq (t - (j : ℤ)) ω]
    ring
  rw [hsum]
  have hpar := h.par.eq t ω
  linarith

/-- Extended-coefficient expansion $R_t = \xi_t - \sum_{j=0}^p \phi_j(t) Z_{t-j}$ using
$\phi_0(t) = -1$. -/
theorem IsNoiseCorruptedPAR.residual_eq_innov_sub_extCoeff {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) (ω : Ω) :
    residual p φ Y t ω =
      ξ t ω - ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω := by
  rw [h.residual_eq_noise t ω]
  have hsplit :
      Finset.Icc (0 : ℤ) (p : ℤ) = insert 0 (Finset.Icc (1 : ℤ) (p : ℤ)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (p : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hpos :
      ∑ j ∈ Finset.Icc (1 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω =
        ∑ j ∈ Finset.Icc 1 p, φ j t * Z (t - (j : ℤ)) ω := by
    symm
    refine Finset.sum_bij (fun j _ ↦ (j : ℤ)) (fun j hj ↦ ?_)
      (fun a _ b _ hab ↦ by omega) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hj
      exact ⟨j.natAbs, Finset.mem_Icc.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Icc] at hj
      rw [extCoeff_natCast p φ hj.1 hj.2 t]
  rw [hsplit, Finset.sum_insert hnot, extCoeff_zero, sub_zero, hpos]
  ring

/-- Every residual coordinate $R_t$ of a finite-variance noise-corrupted $\mathrm{PAR}(p)$ model
belongs to $L^2(P)$. -/
theorem IsNoiseCorruptedPAR.memLp_residual {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) :
    MemLp (residual p φ Y t) 2 P := by
  have heq :
      residual p φ Y t =
        (fun ω ↦ ξ t ω - ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω) :=
    funext (h.residual_eq_innov_sub_extCoeff t)
  rw [heq]
  refine (h.par.innov_iid.memLp t).sub ?_
  have hsum :
      (fun ω ↦ ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), extCoeff p φ j t * Z (t - j) ω) =
        ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), fun ω ↦ extCoeff p φ j t * Z (t - j) ω := by
    ext ω
    simp only [Finset.sum_apply]
  rw [hsum]
  exact memLp_finsetSum' (Finset.Icc (0 : ℤ) (p : ℤ)) fun j _ ↦
    (h.noise_iid.memLp (t - j)).const_mul (extCoeff p φ j t)

/-- If every coordinate $R_t$ is a.e. measurable, then each $T$-dimensional residual block
`residualVec T R n` is a.e. measurable. -/
theorem aemeasurable_residualVec (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] {R : ℤ → Ω → ℝ}
    {P : Measure Ω} (hR : ∀ t : ℤ, AEMeasurable (R t) P) (n : ℤ) :
    AEMeasurable (residualVec T R n) P := by
  have hpi : AEMeasurable (fun ω (l : Fin T) ↦ R (n * (T : ℤ) + (l : ℤ) + 1) ω) P :=
    AEMeasurable.of_eval fun l ↦ hR (n * (T : ℤ) + (l : ℤ) + 1)
  exact (WithLp.measurable_toLp 2 (Fin T → ℝ)).comp_aemeasurable hpi

/-- Every $T$-dimensional residual block vector of a finite-variance noise-corrupted
$\mathrm{PAR}(p)$ model is a.e. measurable. -/
theorem IsNoiseCorruptedPAR.aemeasurable_residualVec {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) :
    AEMeasurable (residualVec T (residual p φ Y) n) P :=
  Papers.arxiv_2308_11265.aemeasurable_residualVec T
    (fun t ↦ (h.memLp_residual t).aemeasurable) n

private lemma sum_noiseBlockVec_mul_residualMatrix (p T : ℕ) (φ : ℕ → ℤ → ℝ) (z : ℤ → ℝ)
    (n : ℤ) (l : Fin T) :
    ((fun k : Fin (p + T) ↦ z (n * (T : ℤ) + (T : ℤ) - (k : ℤ))) ᵥ* (residualMatrix p T φ)) l =
      -∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        extCoeff p φ j ((l : ℤ) + 1) * z (n * (T : ℤ) + (l : ℤ) + 1 - j) := by
  change (∑ k : Fin (p + T),
      z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) *
        (-extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1))) =
    -∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
      extCoeff p φ j ((l : ℤ) + 1) * z (n * (T : ℤ) + (l : ℤ) + 1 - j)
  let F := (Finset.univ : Finset (Fin (p + T))).filter fun k : Fin (p + T) ↦
    (0 : ℤ) ≤ (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) ∧ (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) ≤ (p : ℤ)
  have hsub :
      (∑ k : Fin (p + T),
          z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) *
            (-extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1))) =
        ∑ k ∈ F,
          -(extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1) *
            z (n * (T : ℤ) + (T : ℤ) - (k : ℤ))) := by
    dsimp only [F]
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin (p + T) ↦
      (0 : ℤ) ≤ (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) ∧
        (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) ≤ (p : ℤ))]
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
    · intro k _ hne
      by_contra hnot
      have hlt_or_gt : (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) < 0 ∨
          (p : ℤ) < (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) := by omega
      rcases hlt_or_gt with hlt | hgt
      · exact hne (by rw [extCoeff_of_lt_zero p φ hlt, neg_zero, mul_zero])
      · exact hne (by rw [extCoeff_of_gt p φ hgt, neg_zero, mul_zero])
  rw [hsub, Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) + (l : ℤ) + 1 - (T : ℤ))
    (fun k hk ↦ ?_) (fun a _ b _ hab ↦ Fin.ext (by omega)) (fun j hj ↦ ?_) (fun k _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hk
    exact Finset.mem_Icc.mpr hk
  · simp only [Finset.mem_Icc] at hj
    have hl_lt : l.1 < T := l.isLt
    let kNat : ℕ := (T - 1 - l.1) + j.natAbs
    have hk_lt : kNat < p + T := by omega
    refine ⟨⟨kNat, hk_lt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, kNat]
      omega
    · simp only [kNat]
      omega
  · have hidx : n * (T : ℤ) + (T : ℤ) - (k : ℤ) =
        n * (T : ℤ) + (l : ℤ) + 1 - ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) := by ring
    rw [hidx]

/-- Matrix representation of the $T$-dimensional residual block vectors (Appendix A):
$\mathbf{R}_n = \bm{\xi}_n + \mathbf{Z}_n \mathbf{A}$. -/
theorem IsNoiseCorruptedPAR.residualVec_eq_matrix_rep {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) (ω : Ω) (l : Fin T) :
    residualVec T (residual p φ Y) n ω l =
      innovBlockVec T ξ n ω l + (noiseBlockVec p T Z n ω ᵥ* residualMatrix p T φ) l := by
  rw [residualVec_apply, innovBlockVec_apply,
    h.residual_eq_innov_sub_extCoeff (n * (T : ℤ) + (l : ℤ) + 1) ω]
  have hmul :
      (noiseBlockVec p T Z n ω ᵥ* residualMatrix p T φ) l =
        -∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
          extCoeff p φ j ((l : ℤ) + 1) * Z (n * (T : ℤ) + (l : ℤ) + 1 - j) ω :=
    sum_noiseBlockVec_mul_residualMatrix p T φ (fun t ↦ Z t ω) n l
  rw [hmul, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hper : extCoeff p φ j (n * (T : ℤ) + (l : ℤ) + 1) = extCoeff p φ j ((l : ℤ) + 1) := by
    rw [show n * (T : ℤ) + (l : ℤ) + 1 = ((l : ℤ) + 1) + n * (T : ℤ) by ring]
    exact h.par.isPeriodicCoeff.extCoeff_add_zsmul j n ((l : ℤ) + 1)
  rw [hper]

end ResidualRepresentation

/-! ### Residual covariance matrix and positive definiteness -/

section ResidualCovariance

private lemma sum_residualMatrix_col_mul (p T : ℕ) (φ : ℕ → ℤ → ℝ) (k l : Fin T) :
    (∑ m : Fin (p + T), residualMatrix p T φ m k * residualMatrix p T φ m l) =
      ∑ j ∈ Finset.Icc (0 : ℤ) ((p : ℤ) + (k : ℤ) - (l : ℤ)),
        extCoeff p φ j ((k : ℤ) + 1) * extCoeff p φ (j + (l : ℤ) - (k : ℤ)) ((l : ℤ) + 1) := by
  have hneg :
      (∑ m : Fin (p + T), residualMatrix p T φ m k * residualMatrix p T φ m l) =
        ∑ m : Fin (p + T),
          extCoeff p φ ((m : ℤ) + (k : ℤ) + 1 - (T : ℤ)) ((k : ℤ) + 1) *
            extCoeff p φ ((m : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [residualMatrix_apply, neg_mul_neg]
  rw [hneg]
  let F := (Finset.univ : Finset (Fin (p + T))).filter fun m : Fin (p + T) ↦
    (0 : ℤ) ≤ (m : ℤ) + (k : ℤ) + 1 - (T : ℤ) ∧
      (m : ℤ) + (l : ℤ) + 1 - (T : ℤ) ≤ (p : ℤ)
  have hfilt :
      (∑ m : Fin (p + T),
          extCoeff p φ ((m : ℤ) + (k : ℤ) + 1 - (T : ℤ)) ((k : ℤ) + 1) *
            extCoeff p φ ((m : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1)) =
        ∑ m ∈ F,
          extCoeff p φ ((m : ℤ) + (k : ℤ) + 1 - (T : ℤ)) ((k : ℤ) + 1) *
            extCoeff p φ ((m : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1) := by
    dsimp only [F]
    rw [← Finset.sum_filter_of_ne (p := fun m : Fin (p + T) ↦
      (0 : ℤ) ≤ (m : ℤ) + (k : ℤ) + 1 - (T : ℤ) ∧
        (m : ℤ) + (l : ℤ) + 1 - (T : ℤ) ≤ (p : ℤ))]
    intro m _ hne
    by_contra hnot
    have hlt_or_gt : (m : ℤ) + (k : ℤ) + 1 - (T : ℤ) < 0 ∨
        (p : ℤ) < (m : ℤ) + (l : ℤ) + 1 - (T : ℤ) := by omega
    rcases hlt_or_gt with hlt | hgt
    · exact hne (by rw [extCoeff_of_lt_zero p φ hlt, zero_mul])
    · exact hne (by rw [extCoeff_of_gt p φ hgt, mul_zero])
  rw [hfilt]
  refine Finset.sum_bij (fun m _ ↦ (m : ℤ) + (k : ℤ) + 1 - (T : ℤ))
    (fun m hm ↦ ?_) (fun a _ b _ hab ↦ Fin.ext (by omega)) (fun j hj ↦ ?_) (fun m _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hm
    exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
  · simp only [Finset.mem_Icc] at hj
    have hk_lt : k.1 < T := k.isLt
    have hl_lt : l.1 < T := l.isLt
    let mNat : ℕ := (T - 1 - k.1) + j.natAbs
    have hm_lt : mNat < p + T := by omega
    refine ⟨⟨mNat, hm_lt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, mNat]
      omega
    · simp only [mNat]
      omega
  · have hidx : (m : ℤ) + (l : ℤ) + 1 - (T : ℤ) =
        ((m : ℤ) + (k : ℤ) + 1 - (T : ℤ)) + (l : ℤ) - (k : ℤ) := by ring
    rw [hidx]

/-- Agreement of the matrix formula `residualCovMatrix` with the explicit piecewise entry
formula `residualCovEntry`. -/
theorem residualCovMatrix_eq_residualCovEntry (p T : ℕ) (φ : ℕ → ℤ → ℝ) (σξSq σZSq : ℝ)
    (k l : Fin T) :
    residualCovMatrix p T φ σξSq σZSq k l = residualCovEntry p T φ σξSq σZSq k l := by
  rw [residualCovMatrix_apply, residualCovEntry_def]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hne : k ≠ l := hkl.ne
    rw [ite_eq_right hne, ite_eq_right hne, ite_eq_left hkl, mul_zero, zero_add,
      sum_residualMatrix_col_mul p T φ k l]
  · rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, sum_residualMatrix_col_mul p T φ k k]
    have hsimp : (p : ℤ) + (k : ℤ) - (k : ℤ) = (p : ℤ) := by ring
    rw [hsimp]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j + (k : ℤ) - (k : ℤ) = j := by ring
    rw [hj, sq]
  · have hne : k ≠ l := hlk.ne'
    have hnot : ¬ k < l := not_lt_of_gt hlk
    rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hnot, mul_zero, zero_add]
    have hcomm :
        (∑ m : Fin (p + T), residualMatrix p T φ m k * residualMatrix p T φ m l) =
          ∑ m : Fin (p + T), residualMatrix p T φ m l * residualMatrix p T φ m k :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hcomm, sum_residualMatrix_col_mul p T φ l k]

/-- The residual matrix $\mathbf{A} \in \mathbb{R}^{(p + T) \times T}$ has full column rank
(`mulVec` is injective) for all $p, T \in \mathbb{N}$ and any coefficients $\phi$. -/
theorem residualMatrix_mulVec_injective (p T : ℕ) (φ : ℕ → ℤ → ℝ) :
    Function.Injective (residualMatrix p T φ).mulVec := by
  intro x y hxy
  have hzero : (residualMatrix p T φ) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let z : Fin T → ℝ := x - y
  have hz : ∀ k : Fin (p + T), ((residualMatrix p T φ) *ᵥ z) k = 0 := fun k ↦
    congrFun hzero k
  have hback : ∀ r : ℕ, ∀ hr : r < T, z ⟨T - 1 - r, by omega⟩ = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      let k : Fin (p + T) := ⟨r, by omega⟩
      let l₀ : Fin T := ⟨T - 1 - r, by omega⟩
      have hrow := hz k
      rw [Matrix.mulVec, dotProduct] at hrow
      have hsingle :
          (∑ l : Fin T, residualMatrix p T φ k l * z l) = residualMatrix p T φ k l₀ * z l₀ := by
        refine Finset.sum_eq_single l₀ (fun l _ hl ↦ ?_)
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)
        have hl_lt_or_gt : l.1 < l₀.1 ∨ l₀.1 < l.1 :=
          lt_or_gt_of_ne (fun heq ↦ hl (Fin.ext heq))
        rcases hl_lt_or_gt with hlt | hgt
        · have hidx : (k : ℤ) + (l : ℤ) + 1 - (T : ℤ) < 0 := by
            change (r : ℤ) + (l.1 : ℤ) + 1 - (T : ℤ) < 0
            have h1 : l.1 < T - 1 - r := hlt
            omega
          rw [residualMatrix_apply, extCoeff_of_lt_zero p φ hidx, neg_zero, zero_mul]
        · let q : ℕ := T - 1 - l.1
          have hq_lt : q < r := by
            have h1 : T - 1 - r < l.1 := hgt
            have h2 : l.1 < T := l.isLt
            omega
          have hq_lt_T : q < T := by omega
          have hl_eq : (⟨T - 1 - q, by omega⟩ : Fin T) = l := by
            ext
            have h2 : l.1 < T := l.isLt
            dsimp only [q]
            omega
          have hzl : z l = 0 := by
            rw [← hl_eq]
            exact ih q hq_lt hq_lt_T
          rw [hzl, mul_zero]
      have hdiag : residualMatrix p T φ k l₀ = 1 := by
        have hidx : (k : ℤ) + (l₀ : ℤ) + 1 - (T : ℤ) = 0 := by
          change (r : ℤ) + ((T - 1 - r : ℕ) : ℤ) + 1 - (T : ℤ) = 0
          omega
        rw [residualMatrix_apply, hidx, extCoeff_zero, neg_neg]
      rw [hsingle, hdiag, one_mul] at hrow
      exact hrow
  have hz_zero : z = 0 := by
    ext l
    have hl_lt : l.1 < T := l.isLt
    let r : ℕ := T - 1 - l.1
    have hr_lt : r < T := by omega
    have hl_eq : (⟨T - 1 - r, by omega⟩ : Fin T) = l := by
      ext
      dsimp only [r]
      omega
    rw [← hl_eq]
    exact hback r hr_lt
  exact sub_eq_zero.mp hz_zero

/-- The residual covariance matrix $\mathbf{\Gamma}^R$ is positive semidefinite whenever
$\sigma_\xi^2 \ge 0$ and $\sigma_Z^2 \ge 0$. -/
theorem posSemidef_residualCovMatrix (p T : ℕ) (φ : ℕ → ℤ → ℝ) {σξSq σZSq : ℝ}
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq) :
    (residualCovMatrix p T φ σξSq σZSq).PosSemidef := by
  rw [residualCovMatrix_def]
  have h1 : (σξSq • (1 : Matrix (Fin T) (Fin T) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hσξ
  have h2_base : ((residualMatrix p T φ).transpose * residualMatrix p T φ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (residualMatrix p T φ)
  exact h1.add (h2_base.smul hσZ)

/-- The residual covariance matrix $\mathbf{\Gamma}^R$ is positive definite whenever
$\sigma_\xi^2 \ge 0$, $\sigma_Z^2 \ge 0$, and at least one variance is strictly positive. -/
theorem posDef_residualCovMatrix (p T : ℕ) (φ : ℕ → ℤ → ℝ) {σξSq σZSq : ℝ}
    (hσξ : 0 ≤ σξSq) (hσZ : 0 ≤ σZSq) (hpos : 0 < σξSq ∨ 0 < σZSq) :
    (residualCovMatrix p T φ σξSq σZSq).PosDef := by
  rw [residualCovMatrix_def]
  have hA_psd : ((residualMatrix p T φ).transpose * residualMatrix p T φ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (residualMatrix p T φ)
  rcases hpos with hξ_pos | hZ_pos
  · exact (Matrix.PosDef.one.smul hξ_pos).add_posSemidef (hA_psd.smul hσZ)
  · have hA_pd : ((residualMatrix p T φ).transpose * residualMatrix p T φ).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.conjTranspose_mul_self (residualMatrix p T φ)
          (residualMatrix_mulVec_injective p T φ)
    rw [add_comm]
    exact (hA_pd.smul hZ_pos).add_posSemidef (Matrix.PosSemidef.one.smul hσξ)

private lemma integrable_finset_sum_fn {Ω α E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (s : Finset α) {f : α → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hstep : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {Ω α E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} (s : Finset α) {f : α → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hsum,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Coordinatewise zero expectation $\mathbb{E}[(\mathbf{R}_n)_l] = 0$ for every residual block
$\mathbf{R}_n$ and coordinate $l \in \mathrm{Fin}\, T$. -/
theorem IsNoiseCorruptedPAR.integral_residualVec_coord_eq_zero {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) (l : Fin T) :
    ∫ ω, residualVec T (residual p φ Y) n ω l ∂P = 0 := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have heq :
      (fun ω ↦ residualVec T (residual p φ Y) n ω l) =
        fun ω ↦ innovBlockVec T ξ n ω l +
          ∑ k : Fin (p + T), residualMatrix p T φ k l * noiseBlockVec p T Z n ω k := by
    ext ω
    rw [h.residualVec_eq_matrix_rep n ω l]
    congr 1
    rw [Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hint_ξ : Integrable (fun ω ↦ innovBlockVec T ξ n ω l) P :=
    (h.par.innov_iid.memLp (n * (T : ℤ) + (l : ℤ) + 1)).integrable one_le_two
  have hint_Z : ∀ k : Fin (p + T),
      Integrable (fun ω ↦ residualMatrix p T φ k l * noiseBlockVec p T Z n ω k) P := fun k ↦
    ((h.noise_iid.memLp (n * (T : ℤ) + (T : ℤ) - (k : ℤ))).const_mul _).integrable one_le_two
  rw [heq, integral_add hint_ξ (integrable_finset_sum_fn Finset.univ fun k _ ↦ hint_Z k),
    integral_finset_sum_eq Finset.univ fun k _ ↦ hint_Z k]
  have hξ0 : ∫ ω, innovBlockVec T ξ n ω l ∂P = 0 :=
    h.par.innov_iid.integral_eq_zero (n * (T : ℤ) + (l : ℤ) + 1)
  have hZ0 : ∀ k : Fin (p + T),
      ∫ ω, residualMatrix p T φ k l * noiseBlockVec p T Z n ω k ∂P = 0 := by
    intro k
    rw [integral_const_mul]
    simp only [noiseBlockVec_apply, h.noise_iid.integral_eq_zero, mul_zero]
  simp only [hξ0, hZ0, Finset.sum_const_zero, add_zero]

/-- Every $T$-dimensional residual block $\mathbf{R}_n$ of a noise-corrupted $\mathrm{PAR}(p)$
model has zero expectation $\mathbb{E}[\mathbf{R}_n] = \mathbf{0}$. -/
theorem IsNoiseCorruptedPAR.integral_residualVec_eq_zero {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) :
    ∫ ω, residualVec T (residual p φ Y) n ω ∂P = 0 := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let b : Fin T → EuclideanSpace ℝ (Fin T) := fun l ↦ WithLp.toLp 2 (Pi.single l (1 : ℝ))
  have hdecomp :
      residualVec T (residual p φ Y) n =
        fun ω ↦ ∑ l : Fin T, (residualVec T (residual p φ Y) n ω l) • b l := by
    ext ω m
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hint_l (l : Fin T) :
      Integrable (fun ω ↦ (residualVec T (residual p φ Y) n ω l) • b l) P :=
    ((h.memLp_residual (n * (T : ℤ) + (l : ℤ) + 1)).integrable one_le_two).smul_const (b l)
  rw [hdecomp, integral_finset_sum_eq Finset.univ fun l _ ↦ hint_l l]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_smul_const, h.integral_residualVec_coord_eq_zero n l, zero_smul]

/-- Zero covariance $\mathrm{Cov}(\xi_t, Z_s) = 0$ between any innovation coordinate $\xi_t$ and
additive noise coordinate $Z_s$ in a noise-corrupted $\mathrm{PAR}(p)$ model. -/
theorem IsNoiseCorruptedPAR.cov_innov_noise_eq_zero {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t s : ℤ) :
    cov[ξ t, Z s; P] = 0 := by
  have hind : IndepFun (ξ t) (Z s) P :=
    h.indep_innov_noise.comp (measurable_pi_apply t) (measurable_pi_apply s)
  exact hind.covariance_eq_zero (h.par.innov_iid.memLp t) (h.noise_iid.memLp s)

/-- The covariance matrix of every $T$-dimensional residual block $\mathbf{R}_n$ coincides with
`residualCovMatrix`: $\mathrm{Cov}((\mathbf{R}_n)_k, (\mathbf{R}_n)_l) = (\mathbf{\Gamma}^R)_{kl}$
independently of $n$. -/
theorem IsNoiseCorruptedPAR.cov_residualVec_eq_residualCovMatrix {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) (k l : Fin T) :
    cov[fun ω ↦ residualVec T (residual p φ Y) n ω k,
        fun ω ↦ residualVec T (residual p φ Y) n ω l; P] =
      residualCovMatrix p T φ σξSq σZSq k l := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let A := residualMatrix p T φ
  have hrep (r : Fin T) :
      (fun ω ↦ residualVec T (residual p φ Y) n ω r) =
        ξ (n * (T : ℤ) + (r : ℤ) + 1) +
          ∑ m : Fin (p + T), fun ω ↦ A m r * Z (n * (T : ℤ) + (T : ℤ) - (m : ℤ)) ω := by
    ext ω
    rw [h.residualVec_eq_matrix_rep n ω r, innovBlockVec_apply, Pi.add_apply, Finset.sum_apply,
      Matrix.vecMul, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by rw [noiseBlockVec_apply, mul_comm]
  have hL_sum (r : Fin T) :
      MemLp (∑ m : Fin (p + T), fun ω ↦ A m r * Z (n * (T : ℤ) + (T : ℤ) - (m : ℤ)) ω) 2 P :=
    memLp_finsetSum' Finset.univ fun m _ ↦
      (h.noise_iid.memLp (n * (T : ℤ) + (T : ℤ) - (m : ℤ))).const_mul (A m r)
  have hL_ξ (r : Fin T) : MemLp (ξ (n * (T : ℤ) + (r : ℤ) + 1)) 2 P :=
    h.par.innov_iid.memLp _
  rw [hrep k, hrep l,
    covariance_add_left (hL_ξ k) (hL_sum k) ((hL_ξ l).add (hL_sum l)),
    covariance_add_right (hL_ξ k) (hL_ξ l) (hL_sum l),
    covariance_add_right (hL_sum k) (hL_ξ l) (hL_sum l)]
  have hξZ1 :
      cov[ξ (n * (T : ℤ) + (k : ℤ) + 1),
          ∑ m : Fin (p + T), fun ω ↦ A m l * Z (n * (T : ℤ) + (T : ℤ) - (m : ℤ)) ω; P] = 0 := by
    rw [covariance_sum_right (fun m ↦ (h.noise_iid.memLp _).const_mul _) (hL_ξ k)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [covariance_const_mul_right, h.cov_innov_noise_eq_zero, mul_zero]
  have hξZ2 :
      cov[∑ m : Fin (p + T), fun ω ↦ A m k * Z (n * (T : ℤ) + (T : ℤ) - (m : ℤ)) ω,
          ξ (n * (T : ℤ) + (l : ℤ) + 1); P] = 0 := by
    rw [covariance_sum_left (fun m ↦ (h.noise_iid.memLp _).const_mul _) (hL_ξ l)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [covariance_const_mul_left, covariance_comm, h.cov_innov_noise_eq_zero, mul_zero]
  have hξξ :
      cov[ξ (n * (T : ℤ) + (k : ℤ) + 1), ξ (n * (T : ℤ) + (l : ℤ) + 1); P] =
        σξSq * (if k = l then 1 else 0) := by
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, mul_one, covariance_self (hL_ξ k).aemeasurable,
        h.par.innov_iid.variance_eq]
    · rw [ite_eq_right hkl, mul_zero]
      have hne : n * (T : ℤ) + (k : ℤ) + 1 ≠ n * (T : ℤ) + (l : ℤ) + 1 := fun heq ↦
        hkl (Fin.ext (by omega))
      exact h.par.innov_iid.isWhiteNoise.cov_eq_zero hne
  have hZZ :
      cov[∑ m₁ : Fin (p + T), fun ω ↦ A m₁ k * Z (n * (T : ℤ) + (T : ℤ) - (m₁ : ℤ)) ω,
          ∑ m₂ : Fin (p + T), fun ω ↦ A m₂ l * Z (n * (T : ℤ) + (T : ℤ) - (m₂ : ℤ)) ω; P] =
        σZSq * ∑ m : Fin (p + T), A m k * A m l := by
    rw [covariance_sum_sum (fun m ↦ (h.noise_iid.memLp _).const_mul _)
      (fun m ↦ (h.noise_iid.memLp _).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_eq_single m₁]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (h.noise_iid.memLp _).aemeasurable, h.noise_iid.variance_eq]
      ring
    · intro m₂ _ hm21
      have hne : n * (T : ℤ) + (T : ℤ) - (m₁ : ℤ) ≠ n * (T : ℤ) + (T : ℤ) - (m₂ : ℤ) :=
        fun heq ↦ hm21 (Fin.ext (by omega)).symm
      rw [covariance_const_mul_left, covariance_const_mul_right,
        h.noise_iid.isWhiteNoise.cov_eq_zero hne, mul_zero, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hξZ1, hξZ2, hξξ, hZZ, residualCovMatrix_apply]
  ring

/-- Second-moment entry identity $\mathbb{E}[R_{nT+k+1} R_{nT+l+1}] = \gamma^R(k, l)$ for
every block $n \in \mathbb{Z}$ and $k, l \in \mathrm{Fin}\, T$. -/
theorem IsNoiseCorruptedPAR.integral_residual_mul_eq_residualCovEntry {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) (k l : Fin T) :
    ∫ ω, residual p φ Y (n * (T : ℤ) + (k : ℤ) + 1) ω *
        residual p φ Y (n * (T : ℤ) + (l : ℤ) + 1) ω ∂P =
      residualCovEntry p T φ σξSq σZSq k l := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hc := covariance_eq_sub (h.memLp_residual (n * (T : ℤ) + (k : ℤ) + 1))
    (h.memLp_residual (n * (T : ℤ) + (l : ℤ) + 1))
  have hk0 : ∫ ω, residualVec T (residual p φ Y) n ω k ∂P = 0 :=
    h.integral_residualVec_coord_eq_zero n k
  have hl0 : ∫ ω, residualVec T (residual p φ Y) n ω l ∂P = 0 :=
    h.integral_residualVec_coord_eq_zero n l
  simp only [residualVec_apply] at hk0 hl0
  have hcov := h.cov_residualVec_eq_residualCovMatrix n k l
  simp only [residualVec_apply] at hcov
  rw [hcov, residualCovMatrix_eq_residualCovEntry, hk0, hl0, mul_zero, sub_zero] at hc
  simpa only [Pi.mul_apply] using hc.symm

end ResidualCovariance

end Papers.arxiv_2308_11265
