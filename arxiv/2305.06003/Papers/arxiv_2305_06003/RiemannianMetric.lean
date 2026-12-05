module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On Riccati
   contraction in time-varying linear-quadratic control", arXiv:2305.06003 (v1),
   https://arxiv.org/abs/2305.06003. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import PaperLib.Analysis.Matrix.WeightedGeometricMean

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.SubmatrixSingularValues
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Riemannian Metric on Positive Definite Matrices and Translation Contraction

This module formalizes the Riemannian distance $\delta(U, V)$ on the cone of real symmetric
positive definite matrices (Section 2, Definition 1 of `arXiv:2305.06003v1`) on top of the
canonical Förstner–Moonen carrier `Matrix.forstnerDist` and establishes:

- Spectral characterization of `riemannianDist U V` in terms of the eigenvalues of $U V^{-1}$ and
  full metric properties (nonnegativity, separation, symmetry, triangle inequality via
  compound-matrix log-majorization and Karamata's inequality), as well as congruence and inversion
  invariance.
- Geodesic interpolation $Z(s) = X \#_s Y$ (`Matrix.weightedGeometricMean s X Y`), exact linear
  distance scaling $\delta(Z(a), Z(b)) = |b - a| \delta(X, Y)$, and Loewner upper-bound
  preservation along geodesics.
- Courant–Fischer generalized-eigenvalue contraction bounds for positive-semidefinite and strictly
  positive-definite translations $X \mapsto X + C$ on bounded positive definite intervals, providing
  the geometric core of Bougerol's Riccati contraction theorem.

## Main declarations

- `riemannianDist`, `riemannianDist_def`, `riemannianDist_nonneg`, `riemannianDist_self`,
  `riemannianDist_eq_zero_iff`, `riemannianDist_comm`, `riemannianDist_triangle`,
  `riemannianDist_inv`, `riemannianDist_conj_of_isUnit`,
  `riemannianDist_eq_sqrt_sum_sq_log_eigenvalues_mul_inv`.
- `riemannianDist_weightedGeometricMean_sub`, `weightedGeometricMean_le_of_le`.
- `riemannianDist_add_le_of_posSemidef`, `riemannianDist_add_le_of_le_of_smul_le`.

## Source correspondence

- `root.tex`, Section 2 (`\label{sec:contraction}`), Definition 1:
  `riemannianDist` and its metric/invariance properties.
- Foundation for `\label{prop:contraction}` (Bougerol 1993, Theorem 1.7):
  `riemannianDist_add_le_of_posSemidef` and `riemannianDist_add_le_of_le_of_smul_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06003

open Finset Set
open scoped BigOperators Matrix MatrixOrder InnerProductSpace RealInnerProductSpace
  Matrix.Norms.L2Operator

/-! ### Private Algebraic, Spectral, and Scalar Helpers -/

section Helpers

private lemma karamata_sq_of_antitone_prefixSum {m : ℕ} {u v : Fin m → ℝ}
    (hu : Antitone u) (hv : Antitone v)
    (hpref : ∀ k : ℕ, (∑ j : Fin m with j.val < k, u j) ≤ ∑ j : Fin m with j.val < k, v j)
    (hsum : (∑ j : Fin m, u j) = ∑ j : Fin m, v j) :
    (∑ j : Fin m, u j ^ 2) ≤ ∑ j : Fin m, v j ^ 2 := by
  have hpart : ∀ (S : ℕ → ℝ) (w : Fin m → ℝ),
      (∑ j : Fin m, (S (j.val + 1) - S j.val) * w j) =
        (if hm : 0 < m then S m * w ⟨m - 1, by omega⟩ - S 0 * w ⟨0, hm⟩ else 0) +
          ∑ j : Fin (m - 1), S (j.val + 1) *
            (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩) := by
    clear u v hu hv hpref hsum
    induction m with
    | zero => intro S w; simp
    | succ k ih =>
      intro S w
      rw [Fin.sum_univ_castSucc]
      simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel, Fin.val_castSucc,
        Fin.val_last]
      by_cases hk : k = 0
      · subst hk; simp; ring
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hkpos : 0 < r + 1 := Nat.succ_pos r
        have ih' := ih S (fun j : Fin (r + 1) ↦ w j.castSucc)
        simp only [hkpos, ↓reduceDIte] at ih'
        rw [ih']
        have hsum_cast :
            (∑ j : Fin (r.succ + 1 - 1),
              S (j.val + 1) * (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩)) =
            ∑ j : Fin (r + 1),
              S (j.val + 1) * (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩) :=
          Fintype.sum_equiv (finCongr (Nat.add_sub_cancel r.succ 1)) _ _ fun _ ↦ rfl
        rw [hsum_cast, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hcast : ∀ (a : ℕ) (ha : a < r + 1),
            (⟨a, ha⟩ : Fin (r + 1)).castSucc =
              (⟨a, by omega⟩ : Fin (r.succ + 1)) := fun _ _ ↦ Fin.ext rfl
        have hrsub : (⟨r.succ - 1, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := by
          ext; simp
        have htail2 : (⟨r + 1, by omega⟩ : Fin (r.succ + 1)) = Fin.last r.succ := by
          ext; simp
        simp only [hrsub, hcast, htail2]
        rw [show S (r + 1) = S r.succ from rfl]
        ring_nf
        abel_nf
        congr 3
        exact add_comm _ _
  let S : ℕ → ℝ := fun k ↦ ∑ j : Fin m with j.val < k, (v j - u j)
  have hS0 : S 0 = 0 := by simp [S]
  have hSm : S m = 0 := by
    have huniv : Finset.univ.filter (fun j : Fin m ↦ j.val < m) = Finset.univ := by
      ext j; simp
    simp [S, Finset.sum_sub_distrib, hsum]
  have hS_nonneg : ∀ k, 0 ≤ S k := fun k ↦ by
    simp only [S, Finset.sum_sub_distrib, sub_nonneg]
    exact hpref k
  have hS_diff : ∀ j : Fin m, S (j.val + 1) - S j.val = v j - u j := fun j ↦ by
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.val < j.val + 1) =
        insert j (Finset.univ.filter (fun i : Fin m ↦ i.val < j.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val) := by simp
    simp only [S, hfilt, Finset.sum_insert hnotmem, add_sub_cancel_right]
  have hid : (∑ j : Fin m, v j ^ 2) - ∑ j : Fin m, u j ^ 2 =
      ∑ j : Fin m, (S (j.val + 1) - S j.val) * (v j + u j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS_diff j]; ring
  rw [← sub_nonneg, hid, hpart S (fun j ↦ v j + u j), hS0, hSm]
  simp only [zero_mul, sub_zero, dite_eq_ite, ite_self, zero_add]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS_nonneg _) ?_
  have hle : (⟨j.val, by omega⟩ : Fin m) ≤ ⟨j.val + 1, by omega⟩ := by
    rw [Fin.le_def]; simp
  linarith [hv hle, hu hle]

private lemma log_add_div_one_add_antitone_in_s {r s₁ s₂ : ℝ} (hr : 0 < r) (hs₁ : 0 ≤ s₁)
    (hs : s₁ ≤ s₂) :
    |Real.log ((r + s₂) / (1 + s₂))| ≤ |Real.log ((r + s₁) / (1 + s₁))| := by
  have h1s₁ : 0 < 1 + s₁ := by linarith
  have h1s₂ : 0 < 1 + s₂ := by linarith
  have hrs₁ : 0 < r + s₁ := by linarith
  have hrs₂ : 0 < r + s₂ := by linarith
  rcases le_total 1 r with hr1 | hr1
  · have hge1 : 1 ≤ (r + s₂) / (1 + s₂) := (one_le_div h1s₂).mpr (by linarith)
    have hle : (r + s₂) / (1 + s₂) ≤ (r + s₁) / (1 + s₁) := by
      rw [div_le_div_iff₀ h1s₂ h1s₁]; nlinarith
    rw [abs_of_nonneg (Real.log_nonneg hge1),
      abs_of_nonneg (Real.log_nonneg ((one_le_div h1s₁).mpr (by linarith)))]
    exact Real.log_le_log (div_pos hrs₂ h1s₂) hle
  · have hle1 : (r + s₂) / (1 + s₂) ≤ 1 := (div_le_one h1s₂).mpr (by linarith)
    have hge : (r + s₁) / (1 + s₁) ≤ (r + s₂) / (1 + s₂) := by
      rw [div_le_div_iff₀ h1s₁ h1s₂]; nlinarith
    rw [abs_of_nonpos (Real.log_nonpos (div_pos hrs₂ h1s₂).le hle1),
      abs_of_nonpos (Real.log_nonpos (div_pos hrs₁ h1s₁).le ((div_le_one h1s₁).mpr (by linarith)))]
    exact neg_le_neg (Real.log_le_log (div_pos hrs₁ h1s₁) hge)

private lemma exists_nhds_one_abs_log_add_div_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ r : ℝ, |r - 1| ≤ δ →
      |Real.log ((r + α) / (1 + α))| ≤ (1 / (1 + α) + ε) * |Real.log r| := by
  have h1α : 0 < 1 + α := by linarith
  let δ : ℝ := min (1 / 2) (min ((1 + α) / 2) (min ((1 + α) ^ 2 * ε / 2) ((1 + α) * ε)))
  refine ⟨δ, by positivity, min_le_left _ _, fun r hr ↦ ?_⟩
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ (1 + α) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (1 + α) ^ 2 * ε / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ (1 + α) * ε :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_half : 1 / 2 ≤ r := by linarith [(abs_le.mp hr).1]
  have hr_pos : 0 < r := by linarith
  have hrs_pos : 0 < r + α := by linarith
  rcases le_total 1 r with hr1 | hr1
  · set t : ℝ := r - 1
    have ht_nn : 0 ≤ t := sub_nonneg.mpr hr1
    have ht_le : t ≤ δ := by
      have := (abs_le.mp hr).2; linarith
    have hge1 : 1 ≤ (r + α) / (1 + α) := (one_le_div h1α).mpr (by linarith)
    rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (Real.log_nonneg hr1)]
    have hlog_up : Real.log ((r + α) / (1 + α)) ≤ t / (1 + α) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hrs_pos h1α)
      have h2 : (r + α) / (1 + α) - 1 = t / (1 + α) := by
        dsimp [t]; field_simp [h1α.ne']; ring
      linarith
    have hlog_lo : t / r ≤ Real.log r := by
      have h1 := Real.one_sub_inv_le_log_of_pos hr_pos
      have h2 : 1 - r⁻¹ = t / r := by
        dsimp [t]; field_simp [hr_pos.ne']
      linarith
    have hr_le_one_add : r ≤ 1 + (1 + α) * ε := by linarith
    have hcoeff : t / (1 + α) ≤ (1 / (1 + α) + ε) * (t / r) := by
      rw [div_le_iff₀ h1α, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hr_pos]
      have hmul : (1 / (1 + α) + ε) * (1 + α) = 1 + (1 + α) * ε := by
        field_simp [h1α.ne']
      calc t * r ≤ t * (1 + (1 + α) * ε) := mul_le_mul_of_nonneg_left hr_le_one_add ht_nn
        _ = t * ((1 / (1 + α) + ε) * (1 + α)) := by rw [hmul]
        _ = (1 / (1 + α) + ε) * t * (1 + α) := by ring
    exact hlog_up.trans (hcoeff.trans (mul_le_mul_of_nonneg_left hlog_lo (by positivity)))
  · set s : ℝ := 1 - r
    have hs_nn : 0 ≤ s := sub_nonneg.mpr hr1
    have hs_le : s ≤ δ := by
      have := (abs_le.mp hr).1; linarith
    have hle1 : (r + α) / (1 + α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
    rw [abs_of_nonpos (Real.log_nonpos (div_pos hrs_pos h1α).le hle1),
      abs_of_nonpos (Real.log_nonpos hr_pos.le hr1)]
    have hlog_up : -Real.log ((r + α) / (1 + α)) ≤ s / (r + α) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hrs_pos h1α)
      have h2 : ((r + α) / (1 + α))⁻¹ - 1 = s / (r + α) := by
        dsimp [s]; field_simp [hrs_pos.ne', h1α.ne']; ring
      linarith
    have hlog_lo : s ≤ -Real.log r := by
      have h1 := Real.log_le_sub_one_of_pos hr_pos
      dsimp [s]; linarith
    have hra_ge : (1 + α) / 2 ≤ r + α := by linarith
    have hcoeff : s / (r + α) ≤ (1 / (1 + α) + ε) * s := by
      rw [div_le_iff₀ hrs_pos]
      have hdiff : (1 / (1 + α) + ε) * (r + α) - 1 =
          ε * (r + α) - s / (1 + α) := by
        dsimp [s]; field_simp [h1α.ne']; ring
      have hnonneg : 0 ≤ ε * (r + α) - s / (1 + α) := by
        rw [sub_nonneg, div_le_iff₀ h1α]
        nlinarith
      nlinarith
    exact hlog_up.trans (hcoeff.trans (mul_le_mul_of_nonneg_left hlog_lo (by positivity)))

end Helpers

/-! ### Section 1: Riemannian Distance on Positive Definite Matrices -/

section RiemannianDistance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The affine-invariant Riemannian distance
$\delta(U, V) = \left(\sum_{i=1}^n \log^2 \lambda_i\right)^{1/2}$ between positive definite
matrices $U, V \in \mathbb{S}_{++}^n$ (Section 2, Definition 1 of `arXiv:2305.06003v1`), defined
via the canonical Förstner–Moonen metric `Matrix.forstnerDist U V`. -/
def riemannianDist (U V : Matrix n n ℝ) : ℝ := Matrix.forstnerDist U V

/-- Definitional unfolding of `riemannianDist`. -/
theorem riemannianDist_def (U V : Matrix n n ℝ) :
    riemannianDist U V = Matrix.forstnerDist U V := by rfl

/-- Nonnegativity of `riemannianDist`. -/
theorem riemannianDist_nonneg (U V : Matrix n n ℝ) : 0 ≤ riemannianDist U V :=
  Matrix.forstnerDist_nonneg U V

/-- Zero self-distance `riemannianDist U U = 0` for positive definite `U`. -/
theorem riemannianDist_self {U : Matrix n n ℝ} (hU : U.PosDef) : riemannianDist U U = 0 :=
  Matrix.forstnerDist_self hU

/-- Zero-separation `riemannianDist U V = 0 ↔ U = V` for positive definite `U, V`. -/
theorem riemannianDist_eq_zero_iff {U V : Matrix n n ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    riemannianDist U V = 0 ↔ U = V :=
  Matrix.forstnerDist_eq_zero_iff hU hV

/-- Symmetry `riemannianDist U V = riemannianDist V U` for positive definite `U, V`. -/
theorem riemannianDist_comm {U V : Matrix n n ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    riemannianDist U V = riemannianDist V U :=
  Matrix.forstnerDist_comm hU hV

/-- Inversion invariance `riemannianDist U⁻¹ V⁻¹ = riemannianDist U V` for positive definite
`U, V`. -/
theorem riemannianDist_inv {U V : Matrix n n ℝ} (hU : U.PosDef) (hV : V.PosDef) :
    riemannianDist U⁻¹ V⁻¹ = riemannianDist U V :=
  Matrix.forstnerDist_inv hU hV

/-- Congruence invariance `riemannianDist (N * U * Nᵀ) (N * V * Nᵀ) = riemannianDist U V` for
positive definite `U, V` and invertible `N`. -/
theorem riemannianDist_conj_of_isUnit {U V N : Matrix n n ℝ} (hU : U.PosDef) (hV : V.PosDef)
    (hN : IsUnit N) :
    riemannianDist (N * U * Nᵀ) (N * V * Nᵀ) = riemannianDist U V := by
  simpa only [riemannianDist_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.forstnerDist_conj_of_isUnit hU hV hN

/-- **Spectral characterization of `riemannianDist` via eigenvalues of `U * V⁻¹`**:
if `lam : n → ℝ` lists the eigenvalues of `U * V⁻¹` (matching its characteristic polynomial),
then `riemannianDist U V = √(∑ i, (Real.log (lam i)) ^ 2)`. -/
theorem riemannianDist_eq_sqrt_sum_sq_log_eigenvalues_mul_inv {U V : Matrix n n ℝ}
    (hU : U.PosDef) (hV : V.PosDef) {lam : n → ℝ}
    (hchar : (U * V⁻¹).charpoly = (Matrix.diagonal lam).charpoly) :
    riemannianDist U V = Real.sqrt (∑ i : n, (Real.log (lam i)) ^ 2) := by
  rw [riemannianDist_def, Matrix.forstnerDist_def]
  congr 1
  let M : Matrix n n ℝ := Matrix.forstnerMiddle U V
  have hM : M.PosDef := Matrix.posDef_forstnerMiddle hU hV
  let S : Matrix n n ℝ := CFC.sqrt U
  have hS_pd : S.PosDef := by dsimp [S]; rw [CFC.sqrt_eq_rpow]; exact hU.rpow_posDef _
  have hS_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hSS : S * S = U := CFC.sqrt_mul_sqrt_self U hU.posSemidef.nonneg
  have hS_inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hS_inv' : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hMinv_eq : M⁻¹ = S * V⁻¹ * S := by
    refine Matrix.inv_eq_right_inv ?_
    calc M * (S * V⁻¹ * S) = S⁻¹ * (V * (S⁻¹ * S) * V⁻¹) * S := by
          simp only [M, S, Matrix.forstnerMiddle_def, Matrix.mul_assoc]
      _ = 1 := by
          rw [hS_inv, Matrix.mul_one, Matrix.mul_nonsing_inv V hV_unit, Matrix.mul_one, hS_inv]
  have hchar_sim : (U * V⁻¹).charpoly = M⁻¹.charpoly := by
    calc (U * V⁻¹).charpoly = ((S * S) * V⁻¹ * (S * S⁻¹)).charpoly := by
          rw [hSS, hS_inv', Matrix.mul_one]
      _ = (S * (S * V⁻¹ * S) * S⁻¹).charpoly := by simp only [Matrix.mul_assoc]
      _ = M⁻¹.charpoly := by
          rw [← hMinv_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hS_inv, Matrix.one_mul]
  have hchar_diag_inv :
      M⁻¹.charpoly = (Matrix.diagonal (fun i : n ↦ (hM.isHermitian.eigenvalues i)⁻¹)).charpoly := by
    let W : Matrix n n ℝ := hM.isHermitian.eigenvectorUnitary
    have hWW' : Wᴴ * W = 1 := by
      simpa [W, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
    have hWW : W * Wᴴ = 1 := by
      simpa [W, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
    have hM_spec : M = W * Matrix.diagonal (hM.isHermitian.eigenvalues) * Wᴴ := by
      have h0 := hM.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      simpa [W, Matrix.star_eq_conjTranspose] using h0
    have hMinv_spec :
        M⁻¹ = W * Matrix.diagonal (fun i : n ↦ (hM.isHermitian.eigenvalues i)⁻¹) * Wᴴ := by
      refine Matrix.inv_eq_right_inv ?_
      calc M * (W * Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) * Wᴴ)
          = (W * Matrix.diagonal (hM.isHermitian.eigenvalues) * Wᴴ) *
              (W * Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) * Wᴴ) :=
              congrArg
                (· * (W * Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) * Wᴴ))
                hM_spec
        _ = W * (Matrix.diagonal (hM.isHermitian.eigenvalues) * (Wᴴ * W) *
              Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹)) * Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun i ↦
              hM.isHermitian.eigenvalues i * (hM.isHermitian.eigenvalues i)⁻¹) * Wᴴ := by
              rw [hWW', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = 1 := by
              have hdiag1 : Matrix.diagonal (fun i : n ↦
                  hM.isHermitian.eigenvalues i * (hM.isHermitian.eigenvalues i)⁻¹) = 1 := by
                ext i j
                by_cases hij : i = j
                · subst hij; simp [(hM.eigenvalues_pos i).ne']
                · simp [hij]
              rw [hdiag1, Matrix.mul_one, hWW]
    rw [hMinv_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hWW', Matrix.one_mul]
  have hroots :
      Multiset.map (fun i : n ↦ (hM.isHermitian.eigenvalues i)⁻¹) Finset.univ.val =
        Multiset.map lam Finset.univ.val := by
    have h1 : (Matrix.diagonal (fun i : n ↦ (hM.isHermitian.eigenvalues i)⁻¹)).charpoly.roots =
        Multiset.map (fun i : n ↦ (hM.isHermitian.eigenvalues i)⁻¹) Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have h2 : (Matrix.diagonal lam).charpoly.roots = Multiset.map lam Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [← h1, ← h2, ← hchar_diag_inv, ← hchar_sim, hchar]
  rw [Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues hU hV]
  have hsum_eq :
      (∑ i : n, (Real.log ((hM.isHermitian.eigenvalues i)⁻¹)) ^ 2) =
        ∑ i : n, (Real.log (lam i)) ^ 2 := by
    change (Multiset.map ((fun t : ℝ ↦ (Real.log t) ^ 2) ∘
        fun i : n ↦ (hM.isHermitian.eigenvalues i)⁻¹) Finset.univ.val).sum =
      (Multiset.map ((fun t : ℝ ↦ (Real.log t) ^ 2) ∘ lam) Finset.univ.val).sum
    rw [← Multiset.map_map, ← Multiset.map_map, hroots]
  rw [← hsum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_inv, neg_sq]

/-- **Triangle inequality for `riemannianDist`**: for positive definite `U, W, V`,
`riemannianDist U V ≤ riemannianDist U W + riemannianDist W V`. -/
theorem riemannianDist_triangle {U W V : Matrix n n ℝ} (hU : U.PosDef) (hW : W.PosDef)
    (hV : V.PosDef) :
    riemannianDist U V ≤ riemannianDist U W + riemannianDist W V := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let U' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := U.submatrix e e
  let W' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := W.submatrix e e
  let V' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℝ := V.submatrix e e
  have hU' : U'.PosDef := hU.submatrix e.injective
  have hW' : W'.PosDef := hW.submatrix e.injective
  have hV' : V'.PosDef := hV.submatrix e.injective
  let m := Fintype.card n
  have hsub_dist : ∀ {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef),
      riemannianDist P Q = riemannianDist (P.submatrix e e) (Q.submatrix e e) := by
    intro P Q hP hQ
    let Emat : Matrix (Fin m) n ℝ := Matrix.of fun i j ↦ if e i = j then 1 else 0
    have hE_mul_Et : Emat * Ematᵀ = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Emat, Matrix.of_apply]
      rw [Finset.sum_eq_single (e j)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEt_mul_E : Ematᵀ * Emat = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Emat, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro b _ hb; simp [show e b ≠ i from fun h ↦ hb ((Equiv.symm_apply_eq e).mpr h.symm).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsub_eq : ∀ M : Matrix n n ℝ, M.submatrix e e = Emat * M * Ematᵀ := fun M ↦ by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Emat,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (e j)]
      · rw [Finset.sum_eq_single (e i)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; simp at h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; simp at h
    have hQinv_sub : (Q.submatrix e e)⁻¹ = Emat * Q⁻¹ * Ematᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hsub_eq Q]
      have hunit := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
      calc (Emat * Q * Ematᵀ) * (Emat * Q⁻¹ * Ematᵀ)
          = Emat * Q * (Ematᵀ * Emat) * Q⁻¹ * Ematᵀ := by simp only [Matrix.mul_assoc]
        _ = Emat * (Q * Q⁻¹) * Ematᵀ := by
              rw [hEt_mul_E, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv Q hunit, Matrix.mul_one, hE_mul_Et]
    let lam : n → ℝ := fun j ↦ ((Matrix.posDef_forstnerMiddle hP hQ).isHermitian.eigenvalues j)⁻¹
    have hchar_PQ : (P * Q⁻¹).charpoly = (Matrix.diagonal lam).charpoly := by
      let M0 := Matrix.forstnerMiddle P Q
      have hM0 : M0.PosDef := Matrix.posDef_forstnerMiddle hP hQ
      let S0 := CFC.sqrt P
      have hS0_pd : S0.PosDef := by dsimp [S0]; rw [CFC.sqrt_eq_rpow]; exact hP.rpow_posDef _
      have hS0_unit := (Matrix.isUnit_iff_isUnit_det S0).mp hS0_pd.isUnit
      have hSS0 : S0 * S0 = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
      have hS0_inv : S0⁻¹ * S0 = 1 := Matrix.nonsing_inv_mul S0 hS0_unit
      have hS0_inv' : S0 * S0⁻¹ = 1 := Matrix.mul_nonsing_inv S0 hS0_unit
      have hQ_unit := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
      have hM0inv : M0⁻¹ = S0 * Q⁻¹ * S0 := by
        refine Matrix.inv_eq_right_inv ?_
        calc M0 * (S0 * Q⁻¹ * S0) = S0⁻¹ * (Q * (S0⁻¹ * S0) * Q⁻¹) * S0 := by
              simp only [M0, S0, Matrix.forstnerMiddle_def, Matrix.mul_assoc]
          _ = 1 := by
              rw [hS0_inv, Matrix.mul_one, Matrix.mul_nonsing_inv Q hQ_unit, Matrix.mul_one,
                hS0_inv]
      have hsim : (P * Q⁻¹).charpoly = M0⁻¹.charpoly := by
        calc (P * Q⁻¹).charpoly = ((S0 * S0) * Q⁻¹ * (S0 * S0⁻¹)).charpoly := by
              rw [hSS0, hS0_inv', Matrix.mul_one]
          _ = (S0 * (S0 * Q⁻¹ * S0) * S0⁻¹).charpoly := by simp only [Matrix.mul_assoc]
          _ = M0⁻¹.charpoly := by
              rw [← hM0inv, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hS0_inv, Matrix.one_mul]
      let W0 : Matrix n n ℝ := hM0.isHermitian.eigenvectorUnitary
      have hWW0' : W0ᴴ * W0 = 1 := by
        simpa [W0, Matrix.star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hM0.isHermitian.eigenvectorUnitary
      have hWW0 : W0 * W0ᴴ = 1 := by
        simpa [W0, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hM0.isHermitian.eigenvectorUnitary
      have hM0_spec : M0 = W0 * Matrix.diagonal hM0.isHermitian.eigenvalues * W0ᴴ := by
        have h0 := hM0.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h0
        simpa [W0, Matrix.star_eq_conjTranspose] using h0
      have hM0inv_spec : M0⁻¹ = W0 * Matrix.diagonal lam * W0ᴴ := by
        refine Matrix.inv_eq_right_inv ?_
        conv_lhs => rw [hM0_spec]
        calc (W0 * Matrix.diagonal hM0.isHermitian.eigenvalues * W0ᴴ) *
                (W0 * Matrix.diagonal lam * W0ᴴ)
            = W0 * (Matrix.diagonal hM0.isHermitian.eigenvalues * (W0ᴴ * W0) *
                Matrix.diagonal lam) * W0ᴴ := by simp only [Matrix.mul_assoc]
          _ = W0 * Matrix.diagonal (fun j ↦ hM0.isHermitian.eigenvalues j * lam j) * W0ᴴ := by
                rw [hWW0', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          _ = 1 := by
                have hd1 :
                    Matrix.diagonal (fun j : n ↦ hM0.isHermitian.eigenvalues j * lam j) = 1 := by
                  ext i j; by_cases hij : i = j
                  · subst hij; simp [lam, (hM0.eigenvalues_pos i).ne']
                  · simp [hij]
                rw [hd1, Matrix.mul_one, hWW0]
      rw [hsim, hM0inv_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hWW0', Matrix.one_mul]
    have hchar_sub :
        (P.submatrix e e * (Q.submatrix e e)⁻¹).charpoly =
          (Matrix.diagonal (lam ∘ e)).charpoly := by
      have hprod : P.submatrix e e * (Q.submatrix e e)⁻¹ = (P * Q⁻¹).submatrix e e := by
        rw [hsub_eq P, hQinv_sub, hsub_eq (P * Q⁻¹)]
        calc (Emat * P * Ematᵀ) * (Emat * Q⁻¹ * Ematᵀ)
            = Emat * P * (Ematᵀ * Emat) * Q⁻¹ * Ematᵀ := by simp only [Matrix.mul_assoc]
          _ = Emat * (P * Q⁻¹) * Ematᵀ := by
              rw [hEt_mul_E, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hdiag_sub :
          Matrix.diagonal (lam ∘ e) = (Matrix.diagonal lam).submatrix e e := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h)]
      rw [hprod, ← Matrix.reindex_apply, Matrix.charpoly_reindex, hchar_PQ, hdiag_sub,
        ← Matrix.reindex_apply, Matrix.charpoly_reindex]
    rw [riemannianDist_eq_sqrt_sum_sq_log_eigenvalues_mul_inv hP hQ hchar_PQ,
      riemannianDist_eq_sqrt_sum_sq_log_eigenvalues_mul_inv (hP.submatrix e.injective)
        (hQ.submatrix e.injective) hchar_sub]
    congr 1
    exact (Equiv.sum_comp e fun j ↦ (Real.log (lam j)) ^ 2).symm
  rw [hsub_dist hU hV, hsub_dist hU hW, hsub_dist hW hV,
    riemannianDist_def, riemannianDist_def, riemannianDist_def,
    Matrix.forstnerDist_def, Matrix.forstnerDist_def, Matrix.forstnerDist_def]
  let X : Matrix (Fin m) (Fin m) ℝ := (CFC.sqrt U')⁻¹ * CFC.sqrt W'
  let Y : Matrix (Fin m) (Fin m) ℝ := (CFC.sqrt W')⁻¹ * CFC.sqrt V'
  have hW_pd : (CFC.sqrt W').PosDef := by rw [CFC.sqrt_eq_rpow]; exact hW'.rpow_posDef _
  have hW_unit : IsUnit (CFC.sqrt W').det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hW_pd.isUnit
  have hXY : X * Y = (CFC.sqrt U')⁻¹ * CFC.sqrt V' := by
    calc X * Y = (CFC.sqrt U')⁻¹ * (CFC.sqrt W' * (CFC.sqrt W')⁻¹) * CFC.sqrt V' := by
          simp only [X, Y, Matrix.mul_assoc]
      _ = (CFC.sqrt U')⁻¹ * CFC.sqrt V' := by
          rw [Matrix.mul_nonsing_inv _ hW_unit, Matrix.mul_one]
  have h_herm_inv_sqrt : ∀ {P : Matrix (Fin m) (Fin m) ℝ}, ((CFC.sqrt P)⁻¹).IsHermitian :=
    fun {P} ↦ by
    have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hs.eq]
  have h_herm_sqrt : ∀ {P : Matrix (Fin m) (Fin m) ℝ}, (CFC.sqrt P).IsHermitian := fun {P} ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hXXt : X * Xᴴ = Matrix.forstnerMiddle U' W' := by
    simp only [X, Matrix.conjTranspose_mul, h_herm_inv_sqrt.eq, h_herm_sqrt.eq,
      Matrix.forstnerMiddle_def]
    calc (CFC.sqrt U')⁻¹ * CFC.sqrt W' * (CFC.sqrt W' * (CFC.sqrt U')⁻¹)
        = (CFC.sqrt U')⁻¹ * (CFC.sqrt W' * CFC.sqrt W') * (CFC.sqrt U')⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt U')⁻¹ * W' * (CFC.sqrt U')⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self W' hW'.posSemidef.nonneg]
  have hYYt : Y * Yᴴ = Matrix.forstnerMiddle W' V' := by
    simp only [Y, Matrix.conjTranspose_mul, h_herm_inv_sqrt.eq, h_herm_sqrt.eq,
      Matrix.forstnerMiddle_def]
    calc (CFC.sqrt W')⁻¹ * CFC.sqrt V' * (CFC.sqrt V' * (CFC.sqrt W')⁻¹)
        = (CFC.sqrt W')⁻¹ * (CFC.sqrt V' * CFC.sqrt V') * (CFC.sqrt W')⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt W')⁻¹ * V' * (CFC.sqrt W')⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self V' hV'.posSemidef.nonneg]
  have hXYXYt : (X * Y) * (X * Y)ᴴ = Matrix.forstnerMiddle U' V' := by
    rw [hXY]; simp only [Matrix.conjTranspose_mul, h_herm_inv_sqrt.eq, h_herm_sqrt.eq,
      Matrix.forstnerMiddle_def]
    calc (CFC.sqrt U')⁻¹ * CFC.sqrt V' * (CFC.sqrt V' * (CFC.sqrt U')⁻¹)
        = (CFC.sqrt U')⁻¹ * (CFC.sqrt V' * CFC.sqrt V') * (CFC.sqrt U')⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt U')⁻¹ * V' * (CFC.sqrt U')⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self V' hV'.posSemidef.nonneg]
  let M_UV := Matrix.forstnerMiddle U' V'
  let M_UW := Matrix.forstnerMiddle U' W'
  let M_WV := Matrix.forstnerMiddle W' V'
  have hM_UV : M_UV.PosDef := Matrix.posDef_forstnerMiddle hU' hV'
  have hM_UW : M_UW.PosDef := Matrix.posDef_forstnerMiddle hU' hW'
  have hM_WV : M_WV.PosDef := Matrix.posDef_forstnerMiddle hW' hV'
  have hdet_full : ∀ {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef),
      (∏ j : Fin m,
        hP.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)) = P.det := by
    intro P hP
    let e0 : Fin m ≃ Fin m := (finCongr (Fintype.card_fin m).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
    have hprod : (∏ j : Fin m,
        hP.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)) =
        ∏ j : Fin m, hP.isHermitian.eigenvalues (e0 j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← hP.isHermitian.eigenvalues_apply_equivOfCardEq]
      rfl
    rw [hprod, Equiv.prod_comp e0 (fun x ↦ hP.isHermitian.eigenvalues x),
      hP.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hprod_le : ∀ k : ℕ,
      (∏ j : Fin m with j.val < k,
          hM_UV.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)) ≤
        (∏ j : Fin m with j.val < k,
            hM_UW.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)) *
          (∏ j : Fin m with j.val < k,
              hM_WV.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)) := by
    intro k
    classical
    by_cases hk : k ≤ m
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · have h_comp_norm : ∀ {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef),
            ‖TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k P‖ =
              ∏ j : Fin k, hP.isHermitian.eigenvalues₀
                (Fin.cast (Fintype.card_fin m).symm (Fin.castLE hk j)) := by
          intro P hP
          rw [← Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2OpNorm_compoundMatrix hk P]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact hP.posSemidef.singularValues_eq_eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm (Fin.castLE hk j))
        have hprod_fin : ∀ {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef),
            (∏ j : Fin m with j.val < k,
              hP.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)) =
              ∏ j : Fin k, hP.isHermitian.eigenvalues₀
                (Fin.cast (Fintype.card_fin m).symm (Fin.castLE hk j)) := by
          intro P hP
          refine (Finset.prod_bij
            (fun (j : Fin k) _ ↦ (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun j _ ↦ rfl)).symm
        have hnorm_sq : ∀ Z : Matrix (Fin m) (Fin m) ℝ,
            ‖TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k (Z * Zᴴ)‖ =
              ‖TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k Z‖ ^ 2 := fun Z ↦ by
          rw [TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix_mul,
            ← Matrix.compoundMatrix_conjTranspose, ← Matrix.star_eq_conjTranspose,
            CStarRing.norm_self_mul_star]
          ring
        have hCk_le : ‖TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k M_UV‖ ≤
            ‖TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k M_UW‖ *
              ‖TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k M_WV‖ := by
          rw [show M_UV = (X * Y) * (X * Y)ᴴ from hXYXYt.symm,
            show M_UW = X * Xᴴ from hXXt.symm, show M_WV = Y * Yᴴ from hYYt.symm,
            hnorm_sq (X * Y), hnorm_sq X, hnorm_sq Y,
            TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (NormedRing.norm_mul_le (TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k X)
              (TauCeti.AlgebraicGeometry.KempfFlag.compoundMatrix k Y)) 2
        rw [hprod_fin hM_UV, hprod_fin hM_UW, hprod_fin hM_WV,
          ← h_comp_norm hM_UV, ← h_comp_norm hM_UW, ← h_comp_norm hM_WV]
        exact hCk_le
    · have hlt : ∀ j : Fin m, j.val < k := fun j ↦ lt_of_lt_of_le j.isLt (Nat.le_of_not_ge hk)
      have huniv : Finset.univ.filter (fun j : Fin m ↦ j.val < k) = Finset.univ := by
        ext j; simp [hlt j]
      simp only [huniv, hdet_full hM_UV, hdet_full hM_UW, hdet_full hM_WV]
      rw [show M_UV = (X * Y) * (X * Y)ᴴ from hXYXYt.symm,
        show M_UW = X * Xᴴ from hXXt.symm, show M_WV = Y * Yᴴ from hYYt.symm,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      simp only [Matrix.det_conjTranspose, star_trivial, Matrix.det_mul]
      dsimp [X, Y]
      rw [Matrix.det_mul, Matrix.det_mul]
      exact le_of_eq (by ring)
  have hdet_eq : M_UV.det = M_UW.det * M_WV.det := by
    rw [show M_UV = (X * Y) * (X * Y)ᴴ from hXYXYt.symm,
      show M_UW = X * Xᴴ from hXXt.symm, show M_WV = Y * Yᴴ from hYYt.symm,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    simp only [Matrix.det_conjTranspose, star_trivial, Matrix.det_mul]
    dsimp [X, Y]
    rw [Matrix.det_mul, Matrix.det_mul]
    ring
  let u : Fin m → ℝ := fun j ↦
    Real.log (hM_UV.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j))
  let a : Fin m → ℝ := fun j ↦
    Real.log (hM_UW.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j))
  let b : Fin m → ℝ := fun j ↦
    Real.log (hM_WV.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j))
  have heig_pos : ∀ {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (j : Fin m),
      0 < hP.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) := fun {P} hP j ↦ by
    rw [← hP.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hP.eigenvalues_pos _
  have hu_anti : Antitone u := fun i j hij ↦
    Real.log_le_log (heig_pos hM_UV j) (hM_UV.isHermitian.eigenvalues₀_antitone hij)
  have hv_anti : Antitone (fun j ↦ a j + b j) := fun i j hij ↦
    add_le_add (Real.log_le_log (heig_pos hM_UW j) (hM_UW.isHermitian.eigenvalues₀_antitone hij))
      (Real.log_le_log (heig_pos hM_WV j) (hM_WV.isHermitian.eigenvalues₀_antitone hij))
  have hpref_log : ∀ k : ℕ,
      (∑ j : Fin m with j.val < k, u j) ≤ ∑ j : Fin m with j.val < k, (a j + b j) := by
    intro k
    rw [Finset.sum_add_distrib,
      ← Real.log_prod (hf := fun j _ ↦ (heig_pos hM_UV j).ne'),
      ← Real.log_prod (hf := fun j _ ↦ (heig_pos hM_UW j).ne'),
      ← Real.log_prod (hf := fun j _ ↦ (heig_pos hM_WV j).ne'),
      ← Real.log_mul (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (heig_pos hM_UW j).ne')
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (heig_pos hM_WV j).ne')]
    exact Real.log_le_log (Finset.prod_pos fun j _ ↦ heig_pos hM_UV j) (hprod_le k)
  have hsum_log : (∑ j : Fin m, u j) = ∑ j : Fin m, (a j + b j) := by
    rw [Finset.sum_add_distrib,
      ← Real.log_prod (hf := fun j _ ↦ (heig_pos hM_UV j).ne'),
      ← Real.log_prod (hf := fun j _ ↦ (heig_pos hM_UW j).ne'),
      ← Real.log_prod (hf := fun j _ ↦ (heig_pos hM_WV j).ne'),
      ← Real.log_mul (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (heig_pos hM_UW j).ne')
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (heig_pos hM_WV j).ne'),
      hdet_full hM_UV, hdet_full hM_UW, hdet_full hM_WV, hdet_eq]
  have hkar := karamata_sq_of_antitone_prefixSum hu_anti hv_anti hpref_log hsum_log
  let va : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
  let vb : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
  have hmink : ‖va + vb‖ ≤ ‖va‖ + ‖vb‖ := norm_add_le va vb
  have hnorm_eq : ∀ w : Fin m → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin m))‖ =
      Real.sqrt (∑ j : Fin m, w j ^ 2) := fun w ↦ by
    rw [EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  dsimp [va, vb] at hmink
  rw [← WithLp.toLp_add, hnorm_eq (a + b), hnorm_eq a, hnorm_eq b] at hmink
  rw [Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hU' hV',
    Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hU' hW',
    Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hW' hV']
  let e_fin : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm
  have hsum_cast : ∀ {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef),
      (∑ j : Fin m, (Real.log (hP.isHermitian.eigenvalues₀ (e_fin j))) ^ 2) =
        ∑ i : Fin (Fintype.card (Fin m)), (Real.log (hP.isHermitian.eigenvalues₀ i)) ^ 2 :=
    fun hP ↦ Fintype.sum_equiv e_fin _ _ fun _ ↦ rfl
  rw [← hsum_cast hM_UV, ← hsum_cast hM_UW, ← hsum_cast hM_WV]
  exact (Real.sqrt_le_sqrt hkar).trans hmink

/-! ### Section 2: Weighted Geometric Mean Geodesics -/

/-- Along the Riemannian geodesic $Z(s) = X \#_s Y = \text{Matrix.weightedGeometricMean } s X Y$,
the distance scales linearly: $\delta(Z(a), Z(b)) = |b - a| \delta(X, Y)$ for $a, b \in \mathbb{R}$.
-/
theorem riemannianDist_weightedGeometricMean_sub {X Y : Matrix n n ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (a b : ℝ) :
    riemannianDist (Matrix.weightedGeometricMean a X Y) (Matrix.weightedGeometricMean b X Y) =
      |b - a| * riemannianDist X Y := by
  let S : Matrix n n ℝ := X ^ ((1 : ℝ) / 2)
  let M : Matrix n n ℝ := Matrix.forstnerMiddle X Y
  have hM : M.PosDef := Matrix.posDef_forstnerMiddle hX hY
  have hS_pd : S.PosDef := hX.rpow_posDef _
  have hS_symm : S.IsSymm := hS_pd.isHermitian.isSymm
  have hS_unit : IsUnit S := hS_pd.isUnit
  have hM_eq : M = X ^ (-(1 : ℝ) / 2) * Y * X ^ (-(1 : ℝ) / 2) := by
    dsimp [M]
    rw [Matrix.forstnerMiddle_def, CFC.sqrt_eq_rpow, Matrix.nonsing_inv_eq_ringInverse,
      CFC.inverse_rpow X _ hX.isStrictlyPositive, neg_div]
  have hZ_eq : ∀ s : ℝ, Matrix.weightedGeometricMean s X Y = S * (M ^ s) * Sᵀ := fun s ↦ by
    rw [Matrix.weightedGeometricMean_def, hS_symm.eq, ← hM_eq]
  rw [hZ_eq a, hZ_eq b, riemannianDist_conj_of_isUnit (hM.rpow_posDef a) (hM.rpow_posDef b) hS_unit]
  let W : Matrix n n ℝ := hM.isHermitian.eigenvectorUnitary
  have hWW' : Wᴴ * W = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hWW : W * Wᴴ = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hW_unit : IsUnit W := ⟨⟨W, Wᴴ, hWW, hWW'⟩, rfl⟩
  have hM_rpow : ∀ s : ℝ, M ^ s =
      W * Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ s) * Wᵀ := fun s ↦ by
    rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, hM.isHermitian.cfc_eq,
      Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [W, Matrix.star_eq_conjTranspose]
    rfl
  have hdiag_pd : ∀ s : ℝ,
      (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ s)).PosDef := fun s ↦
    Matrix.posDef_diagonal_iff.mpr fun i ↦ Real.rpow_pos_of_pos (hM.eigenvalues_pos i) s
  rw [hM_rpow a, hM_rpow b, riemannianDist_conj_of_isUnit (hdiag_pd a) (hdiag_pd b) hW_unit,
    riemannianDist_def, Matrix.forstnerDist_def,
    Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues (hdiag_pd a) (hdiag_pd b),
    riemannianDist_def, Matrix.forstnerDist_def,
    Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues hX hY]
  have hmid_diag :
      Matrix.forstnerMiddle (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ a))
        (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ b)) =
      Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ (b - a)) := by
    have hsqrt_d : CFC.sqrt (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ a)) =
        Matrix.diagonal (fun i : n ↦ Real.sqrt (hM.isHermitian.eigenvalues i ^ a)) := by
      refine (CFC.sqrt_eq_iff _ _ (hdiag_pd a).posSemidef.nonneg
        (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg _).nonneg).mpr ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [Real.mul_self_sqrt (Real.rpow_nonneg (hM.eigenvalues_pos i).le a)]
      · simp [hij]
    have hsqrt_d_inv :
        (CFC.sqrt (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ a)))⁻¹ =
        Matrix.diagonal (fun i : n ↦ (Real.sqrt (hM.isHermitian.eigenvalues i ^ a))⁻¹) := by
      rw [hsqrt_d]; refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (hM.eigenvalues_pos i) a)
        simp [mul_inv_cancel₀ hpos.ne']
      · simp [hij]
    rw [Matrix.forstnerMiddle_def, hsqrt_d_inv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      have hpos := hM.eigenvalues_pos i
      have hsq : (Real.sqrt (hM.isHermitian.eigenvalues i ^ a))⁻¹ *
          (Real.sqrt (hM.isHermitian.eigenvalues i ^ a))⁻¹ =
          (hM.isHermitian.eigenvalues i ^ a)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Real.rpow_nonneg hpos.le a)]
      calc (Real.sqrt (hM.isHermitian.eigenvalues i ^ a))⁻¹ *
              hM.isHermitian.eigenvalues i ^ b *
              (Real.sqrt (hM.isHermitian.eigenvalues i ^ a))⁻¹
          = hM.isHermitian.eigenvalues i ^ b *
              ((Real.sqrt (hM.isHermitian.eigenvalues i ^ a))⁻¹ *
                (Real.sqrt (hM.isHermitian.eigenvalues i ^ a))⁻¹) := by ring
        _ = hM.isHermitian.eigenvalues i ^ b * (hM.isHermitian.eigenvalues i ^ a)⁻¹ := by rw [hsq]
        _ = hM.isHermitian.eigenvalues i ^ (b - a) := by
              rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, sub_eq_add_neg]
    · simp [hij]
  have hchar : (Matrix.forstnerMiddle
      (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ a))
      (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ b))).charpoly =
      (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ (b - a))).charpoly := by
    rw [hmid_diag]
  have heig_pow : (∑ i : n, (Real.log ((Matrix.posDef_forstnerMiddle (hdiag_pd a)
      (hdiag_pd b)).isHermitian.eigenvalues i)) ^ 2) =
      ∑ i : n, (Real.log (hM.isHermitian.eigenvalues i ^ (b - a))) ^ 2 := by
    have hroots : Multiset.map
        ((Matrix.posDef_forstnerMiddle (hdiag_pd a) (hdiag_pd b)).isHermitian.eigenvalues)
        Finset.univ.val =
        Multiset.map (fun i : n ↦ hM.isHermitian.eigenvalues i ^ (b - a)) Finset.univ.val := by
      have h1 := (Matrix.posDef_forstnerMiddle (hdiag_pd a)
        (hdiag_pd b)).isHermitian.roots_charpoly_eq_eigenvalues
      have h2 :
          (Matrix.diagonal (fun i : n ↦ hM.isHermitian.eigenvalues i ^ (b - a))).charpoly.roots =
          Multiset.map (fun i : n ↦ hM.isHermitian.eigenvalues i ^ (b - a)) Finset.univ.val := by
        rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
        · simp
        · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
      simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at h1
      rw [← h1, hchar, h2]
    change (Multiset.map ((fun t : ℝ ↦ (Real.log t) ^ 2) ∘ _) Finset.univ.val).sum =
      (Multiset.map ((fun t : ℝ ↦ (Real.log t) ^ 2) ∘ _) Finset.univ.val).sum
    rw [← Multiset.map_map, ← Multiset.map_map, hroots]
  rw [heig_pow]
  have hsum_ba : (∑ i : n, (Real.log (hM.isHermitian.eigenvalues i ^ (b - a))) ^ 2) =
      (b - a) ^ 2 * ∑ i : n, (Real.log (hM.isHermitian.eigenvalues i)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_rpow (hM.eigenvalues_pos i)]
    ring
  rw [hsum_ba, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- If `X ≤ K` and `Y ≤ K` in the Loewner order for positive definite `X, Y, K` and
`s ∈ [0, 1]`, then the geodesic point `Matrix.weightedGeometricMean s X Y ≤ K`. -/
theorem weightedGeometricMean_le_of_le {X Y K : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hK : K.PosDef) (hXK : X ≤ K) (hYK : Y ≤ K) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.weightedGeometricMean s X Y ≤ K := by
  have hmono : Matrix.weightedGeometricMean s X Y ≤ Matrix.weightedGeometricMean s K K :=
    hX.weightedGeometricMean_mono hs hK hY hK hXK hYK
  rwa [hK.weightedGeometricMean_self s] at hmono

/-! ### Section 3: Courant–Fischer Translation Contraction Bounds -/

private lemma eigenvalues₀_forstnerMiddle_add_bound {X Y C : Matrix n n ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hC : C.PosSemidef) {α : ℝ} (hα : 0 ≤ α)
    (hαX : α • X ≤ C) (k : Fin (Fintype.card n)) :
    |Real.log ((Matrix.posDef_forstnerMiddle (hX.add_posSemidef hC)
      (hY.add_posSemidef hC)).isHermitian.eigenvalues₀ k)| ≤
    |Real.log (((Matrix.posDef_forstnerMiddle hX hY).isHermitian.eigenvalues₀ k + α) /
      (1 + α))| := by
  have hXC : (X + C).PosDef := hX.add_posSemidef hC
  have hYC : (Y + C).PosDef := hY.add_posSemidef hC
  let M : Matrix n n ℝ := Matrix.forstnerMiddle X Y
  let MC : Matrix n n ℝ := Matrix.forstnerMiddle (X + C) (Y + C)
  have hM : M.PosDef := Matrix.posDef_forstnerMiddle hX hY
  have hMC : MC.PosDef := Matrix.posDef_forstnerMiddle hXC hYC
  let m := Fintype.card n
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = m := finrank_euclideanSpace
  have hM_symm : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hMC_symm : MC.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hMC.isHermitian
  have hlamM_pos : 0 < hM.isHermitian.eigenvalues₀ k := by
    have h := hM.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin m) k)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM.isHermitian] at h
  have hlamMC_pos : 0 < hMC.isHermitian.eigenvalues₀ k := by
    have h := hMC.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin m) k)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hMC.isHermitian] at h
  have hS_pd : ∀ {P : Matrix n n ℝ} (hP : P.PosDef), (CFC.sqrt P).PosDef := fun hP ↦ by
    rw [CFC.sqrt_eq_rpow]; exact hP.rpow_posDef _
  have hS_unit : ∀ {P : Matrix n n ℝ} (hP : P.PosDef), IsUnit (CFC.sqrt P) := fun hP ↦
    (hS_pd hP).isUnit
  have hS_inv_unit : ∀ {P : Matrix n n ℝ} (hP : P.PosDef), IsUnit (CFC.sqrt P)⁻¹ := fun hP ↦
    (hS_pd hP).inv.isUnit
  have hquad_forst : ∀ {P Q : Matrix n n ℝ} (hP : P.PosDef) (v : EuclideanSpace ℝ n),
      ⟪(Matrix.forstnerMiddle P Q).toEuclideanLin v, v⟫_ℝ =
        (CFC.sqrt P)⁻¹.mulVec v.ofLp ⬝ᵥ Q.mulVec ((CFC.sqrt P)⁻¹.mulVec v.ofLp) := by
    intro P Q hP v
    rw [real_inner_comm]
    have hclm : ⟪v, (Matrix.forstnerMiddle P Q).toEuclideanLin v⟫_ℝ =
        v.ofLp ⬝ᵥ (Matrix.forstnerMiddle P Q).mulVec v.ofLp := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        Matrix.inner_toEuclideanCLM (Matrix.forstnerMiddle P Q) v v
    rw [hclm, Matrix.forstnerMiddle_def]
    have hsymm : ((CFC.sqrt P)⁻¹).IsSymm := (hS_pd hP).inv.isHermitian.isSymm
    calc v.ofLp ⬝ᵥ (((CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹).mulVec v.ofLp)
        = v.ofLp ⬝ᵥ (((CFC.sqrt P)⁻¹)ᵀ * (Q * (CFC.sqrt P)⁻¹)).mulVec v.ofLp := by
            rw [hsymm.eq, Matrix.mul_assoc]
      _ = (CFC.sqrt P)⁻¹.mulVec v.ofLp ⬝ᵥ Q.mulVec ((CFC.sqrt P)⁻¹.mulVec v.ofLp) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hquad_id : ∀ {P : Matrix n n ℝ} (hP : P.PosDef) (v : EuclideanSpace ℝ n),
      (CFC.sqrt P)⁻¹.mulVec v.ofLp ⬝ᵥ P.mulVec ((CFC.sqrt P)⁻¹.mulVec v.ofLp) = ‖v‖ ^ 2 := by
    intro P hP v
    have h := hquad_forst (Q := P) hP v
    rw [Matrix.forstnerMiddle_self hP, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq] at h
    exact h.symm
  have h1α : 0 < 1 + α := by linarith
  rcases le_total 1 (hMC.isHermitian.eigenvalues₀ k) with hge1 | hle1
  · obtain ⟨V, hVdim, hVlow⟩ :=
      hMC_symm.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
    let T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
      (CFC.sqrt X * (CFC.sqrt (X + C))⁻¹).toEuclideanLin
    have hT_inj : Function.Injective T := by
      intro x y hxy
      apply WithLp.ofLp_injective 2
      exact Matrix.mulVec_injective_of_isUnit ((hS_unit hX).mul (hS_inv_unit hXC))
        (congrArg WithLp.ofLp hxy)
    let W : Submodule ℝ (EuclideanSpace ℝ n) := V.map T
    have hWdim : Module.finrank ℝ W = k.val + 1 := by
      have heq := (LinearEquiv.ofInjective (T.domRestrict V)
        (hT_inj.comp Subtype.val_injective)).finrank_eq
      have hW_eq : W = LinearMap.range (T.domRestrict V) := by
        dsimp [W]; exact (LinearMap.range_domRestrict V T).symm
      rw [hW_eq, ← heq, hVdim]
    obtain ⟨w, hwW, hw1, hwle⟩ :=
      hM_symm.exists_unit_vector_re_inner_le_eigenvalue hn k W hWdim
    rcases Submodule.mem_map.mp hwW with ⟨v, hvV, rfl⟩
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hw1
    have hv1_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℝ n := ‖v‖⁻¹ • v
    have huV : u ∈ V := V.smul_mem _ hvV
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv1_pos.ne']
    have hMC_u := hVlow u huV hu1
    simp only [RCLike.re_to_real] at hMC_u hwle
    let z : n → ℝ := (CFC.sqrt (X + C))⁻¹.mulVec u.ofLp
    have hz_eq : (CFC.sqrt X)⁻¹.mulVec (T u).ofLp = z := by
      change (CFC.sqrt X)⁻¹.mulVec ((CFC.sqrt X * (CFC.sqrt (X + C))⁻¹).mulVec u.ofLp) = _
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hS_unit hX)),
        Matrix.one_mulVec]
    have hTu_norm : ‖T u‖ ^ 2 = z ⬝ᵥ X.mulVec z := by
      rw [← hquad_id hX (T u), hz_eq]
    have hu_norm : 1 = z ⬝ᵥ (X + C).mulVec z := by
      have := hquad_id hXC u; rw [hu1, one_pow] at this; exact this.symm
    have hMC_quad : hMC.isHermitian.eigenvalues₀ k ≤ z ⬝ᵥ (Y + C).mulVec z := by
      rw [hquad_forst hXC u] at hMC_u; exact hMC_u
    have hM_quad : z ⬝ᵥ Y.mulVec z ≤ hM.isHermitian.eigenvalues₀ k * (z ⬝ᵥ X.mulVec z) := by
      have hw_eq : T v = ‖v‖ • T u := by simp [u, map_smul, smul_smul, mul_inv_cancel₀ hv1_pos.ne']
      have hTu1 : ‖T u‖ ^ 2 = (‖v‖⁻¹) ^ 2 := by
        have : ‖v‖ * ‖T u‖ = 1 := by
          have := congrArg norm hw_eq
          rw [hw1, norm_smul, Real.norm_of_nonneg hv1_pos.le] at this; exact this.symm
        rw [eq_inv_of_mul_eq_one_right this]
      rw [hw_eq, map_smul, inner_smul_left, inner_smul_right] at hwle
      simp only [conj_trivial] at hwle
      rw [hquad_forst hX (T u), hz_eq] at hwle
      have h1 : ‖v‖ ^ 2 * (z ⬝ᵥ X.mulVec z) = 1 := by
        rw [← hTu_norm, hTu1]; field_simp [hv1_pos.ne']
      have h1' : (‖v‖ * (‖v‖ * (z ⬝ᵥ Y.mulVec z))) * (z ⬝ᵥ X.mulVec z) =
          (z ⬝ᵥ Y.mulVec z) * (‖v‖ ^ 2 * (z ⬝ᵥ X.mulVec z)) := by ring
      have hwle' : ‖v‖ * (‖v‖ * (z ⬝ᵥ Y.mulVec z)) ≤ hM.isHermitian.eigenvalues₀ k := hwle
      calc z ⬝ᵥ Y.mulVec z
          = (‖v‖ * (‖v‖ * (z ⬝ᵥ Y.mulVec z))) * (z ⬝ᵥ X.mulVec z) := by
              rw [h1', h1, mul_one]
        _ ≤ hM.isHermitian.eigenvalues₀ k * (z ⬝ᵥ X.mulVec z) :=
              mul_le_mul_of_nonneg_right hwle' (by rw [← hTu_norm]; exact sq_nonneg _)
    have hzX_pos : 0 < z ⬝ᵥ X.mulVec z := by
      rw [← hTu_norm]; exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
        have : u = 0 := hT_inj (by simpa using h)
        simp [this] at hu1)
    have hzC_ge : α * (z ⬝ᵥ X.mulVec z) ≤ z ⬝ᵥ C.mulVec z := by
      have hpsd : (C - α • X).PosSemidef := Matrix.le_iff.mp hαX
      have hq : 0 ≤ z ⬝ᵥ (C - α • X).mulVec z := hpsd.dotProduct_mulVec_nonneg z
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
      linarith
    have ha : z ⬝ᵥ (Y + C).mulVec z = z ⬝ᵥ Y.mulVec z + z ⬝ᵥ C.mulVec z := by
      rw [Matrix.add_mulVec, dotProduct_add]
    have hb : z ⬝ᵥ (X + C).mulVec z = z ⬝ᵥ X.mulVec z + z ⬝ᵥ C.mulVec z := by
      rw [Matrix.add_mulVec, dotProduct_add]
    rw [ha] at hMC_quad; rw [hb] at hu_norm
    let s : ℝ := (z ⬝ᵥ C.mulVec z) / (z ⬝ᵥ X.mulVec z)
    have hs_ge : α ≤ s := (le_div_iff₀ hzX_pos).mpr hzC_ge
    have hs_nn : 0 ≤ s := hα.trans hs_ge
    have hMC_le_s : hMC.isHermitian.eigenvalues₀ k ≤
        (hM.isHermitian.eigenvalues₀ k + s) / (1 + s) := by
      have h1s : 0 < 1 + s := by linarith
      rw [le_div_iff₀ h1s]
      have hprod : (z ⬝ᵥ X.mulVec z) * (1 + s) = 1 := by
        dsimp [s]; field_simp [hzX_pos.ne']; linarith
      have hnum : (z ⬝ᵥ X.mulVec z) * (hM.isHermitian.eigenvalues₀ k + s) =
          hM.isHermitian.eigenvalues₀ k * (z ⬝ᵥ X.mulVec z) + z ⬝ᵥ C.mulVec z := by
        dsimp [s]; field_simp [hzX_pos.ne']
      nlinarith
    have h1_le_M : 1 ≤ hM.isHermitian.eigenvalues₀ k := by
      have h1s : 0 < 1 + s := by linarith
      have h1 := (one_le_div h1s).mp (hge1.trans hMC_le_s)
      linarith
    have hs_le_α : (hM.isHermitian.eigenvalues₀ k + s) / (1 + s) ≤
        (hM.isHermitian.eigenvalues₀ k + α) / (1 + α) := by
      rw [div_le_div_iff₀ (by linarith) h1α]; nlinarith
    have hcomp : hMC.isHermitian.eigenvalues₀ k ≤
        (hM.isHermitian.eigenvalues₀ k + α) / (1 + α) := hMC_le_s.trans hs_le_α
    rw [abs_of_nonneg (Real.log_nonneg hge1),
      abs_of_nonneg (Real.log_nonneg (hge1.trans hcomp))]
    exact Real.log_le_log hlamMC_pos hcomp
  · obtain ⟨V, hVdim, hVlow⟩ :=
      hM_symm.exists_submodule_forall_unit_eigenvalue_le_re_inner hn k
    let T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
      (CFC.sqrt (X + C) * (CFC.sqrt X)⁻¹).toEuclideanLin
    have hT_inj : Function.Injective T := by
      intro x y hxy
      apply WithLp.ofLp_injective 2
      exact Matrix.mulVec_injective_of_isUnit ((hS_unit hXC).mul (hS_inv_unit hX))
        (congrArg WithLp.ofLp hxy)
    let W : Submodule ℝ (EuclideanSpace ℝ n) := V.map T
    have hWdim : Module.finrank ℝ W = k.val + 1 := by
      have heq := (LinearEquiv.ofInjective (T.domRestrict V)
        (hT_inj.comp Subtype.val_injective)).finrank_eq
      have hW_eq : W = LinearMap.range (T.domRestrict V) := by
        dsimp [W]; exact (LinearMap.range_domRestrict V T).symm
      rw [hW_eq, ← heq, hVdim]
    obtain ⟨w, hwW, hw1, hwle⟩ :=
      hMC_symm.exists_unit_vector_re_inner_le_eigenvalue hn k W hWdim
    rcases Submodule.mem_map.mp hwW with ⟨v, hvV, rfl⟩
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hw1
    have hv1_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℝ n := ‖v‖⁻¹ • v
    have huV : u ∈ V := V.smul_mem _ hvV
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv1_pos.ne']
    have hM_u := hVlow u huV hu1
    simp only [RCLike.re_to_real] at hM_u hwle
    let z : n → ℝ := (CFC.sqrt X)⁻¹.mulVec u.ofLp
    have hz_eq : (CFC.sqrt (X + C))⁻¹.mulVec (T u).ofLp = z := by
      change (CFC.sqrt (X + C))⁻¹.mulVec ((CFC.sqrt (X + C) * (CFC.sqrt X)⁻¹).mulVec u.ofLp) = _
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hS_unit hXC)),
        Matrix.one_mulVec]
    have hTu_norm : ‖T u‖ ^ 2 = z ⬝ᵥ (X + C).mulVec z := by
      rw [← hquad_id hXC (T u), hz_eq]
    have hu_norm : 1 = z ⬝ᵥ X.mulVec z := by
      have := hquad_id hX u; rw [hu1, one_pow] at this; exact this.symm
    have hM_quad : hM.isHermitian.eigenvalues₀ k ≤ z ⬝ᵥ Y.mulVec z := by
      rw [hquad_forst hX u] at hM_u; exact hM_u
    have hMC_quad : z ⬝ᵥ (Y + C).mulVec z ≤
        hMC.isHermitian.eigenvalues₀ k * (z ⬝ᵥ (X + C).mulVec z) := by
      have hw_eq : T v = ‖v‖ • T u := by simp [u, map_smul, smul_smul, mul_inv_cancel₀ hv1_pos.ne']
      have hTu1 : ‖T u‖ ^ 2 = (‖v‖⁻¹) ^ 2 := by
        have : ‖v‖ * ‖T u‖ = 1 := by
          have := congrArg norm hw_eq
          rw [hw1, norm_smul, Real.norm_of_nonneg hv1_pos.le] at this; exact this.symm
        rw [eq_inv_of_mul_eq_one_right this]
      rw [hw_eq, map_smul, inner_smul_left, inner_smul_right] at hwle
      simp only [conj_trivial] at hwle
      rw [hquad_forst hXC (T u), hz_eq] at hwle
      have h1 : ‖v‖ ^ 2 * (z ⬝ᵥ (X + C).mulVec z) = 1 := by
        rw [← hTu_norm, hTu1]; field_simp [hv1_pos.ne']
      have h1' : (‖v‖ * (‖v‖ * (z ⬝ᵥ (Y + C).mulVec z))) * (z ⬝ᵥ (X + C).mulVec z) =
          (z ⬝ᵥ (Y + C).mulVec z) * (‖v‖ ^ 2 * (z ⬝ᵥ (X + C).mulVec z)) := by ring
      have hwle' : ‖v‖ * (‖v‖ * (z ⬝ᵥ (Y + C).mulVec z)) ≤ hMC.isHermitian.eigenvalues₀ k := hwle
      calc z ⬝ᵥ (Y + C).mulVec z
          = (‖v‖ * (‖v‖ * (z ⬝ᵥ (Y + C).mulVec z))) * (z ⬝ᵥ (X + C).mulVec z) := by
              rw [h1', h1, mul_one]
        _ ≤ hMC.isHermitian.eigenvalues₀ k * (z ⬝ᵥ (X + C).mulVec z) :=
              mul_le_mul_of_nonneg_right hwle' (by rw [← hTu_norm]; exact sq_nonneg _)
    have hzC_ge : α ≤ z ⬝ᵥ C.mulVec z := by
      have hpsd : (C - α • X).PosSemidef := Matrix.le_iff.mp hαX
      have hq : 0 ≤ z ⬝ᵥ (C - α • X).mulVec z := hpsd.dotProduct_mulVec_nonneg z
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        ← hu_norm, mul_one] at hq
      linarith
    have ha : z ⬝ᵥ (Y + C).mulVec z = z ⬝ᵥ Y.mulVec z + z ⬝ᵥ C.mulVec z := by
      rw [Matrix.add_mulVec, dotProduct_add]
    have hb : z ⬝ᵥ (X + C).mulVec z = z ⬝ᵥ X.mulVec z + z ⬝ᵥ C.mulVec z := by
      rw [Matrix.add_mulVec, dotProduct_add]
    rw [ha] at hMC_quad; rw [hb] at hMC_quad
    let s : ℝ := z ⬝ᵥ C.mulVec z
    have h1s : 0 < 1 + s := by linarith
    have hs_ge_MC : (hM.isHermitian.eigenvalues₀ k + s) / (1 + s) ≤
        hMC.isHermitian.eigenvalues₀ k := by
      rw [div_le_iff₀ h1s]; nlinarith
    have hM_le_1 : hM.isHermitian.eigenvalues₀ k ≤ 1 := by
      have h1 := (div_le_one h1s).mp (hs_ge_MC.trans hle1)
      linarith
    have hα_le_s : (hM.isHermitian.eigenvalues₀ k + α) / (1 + α) ≤
        (hM.isHermitian.eigenvalues₀ k + s) / (1 + s) := by
      rw [div_le_div_iff₀ h1α h1s]; nlinarith
    have hcomp : (hM.isHermitian.eigenvalues₀ k + α) / (1 + α) ≤
        hMC.isHermitian.eigenvalues₀ k := hα_le_s.trans hs_ge_MC
    have hpos_num : 0 < (hM.isHermitian.eigenvalues₀ k + α) / (1 + α) :=
      div_pos (by linarith) h1α
    rw [abs_of_nonpos (Real.log_nonpos hlamMC_pos.le hle1),
      abs_of_nonpos (Real.log_nonpos hpos_num.le (hcomp.trans hle1))]
    exact neg_le_neg (Real.log_le_log hpos_num hcomp)

/-- **Non-expansiveness of positive semidefinite translations**: for `X, Y` positive definite and
`C` positive semidefinite, `riemannianDist (X + C) (Y + C) ≤ riemannianDist X Y`. -/
theorem riemannianDist_add_le_of_posSemidef {X Y C : Matrix n n ℝ} (hX : X.PosDef)
    (hY : Y.PosDef) (hC : C.PosSemidef) :
    riemannianDist (X + C) (Y + C) ≤ riemannianDist X Y := by
  by_cases hne : Nonempty n
  · have hXC : (X + C).PosDef := hX.add_posSemidef hC
    have hYC : (Y + C).PosDef := hY.add_posSemidef hC
    have h0X : (0 : ℝ) • X ≤ C := by rw [zero_smul]; exact Matrix.le_iff.mpr (by simpa using hC)
    rw [riemannianDist_def, riemannianDist_def, Matrix.forstnerDist_def, Matrix.forstnerDist_def,
      Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hXC hYC,
      Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hX hY]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    have hlog := eigenvalues₀_forstnerMiddle_add_bound hX hY hC le_rfl h0X k
    simp only [add_zero, div_one] at hlog
    exact sq_le_sq.mpr hlog
  · have : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim (X + C) (Y + C), riemannianDist_self (hY.add_posSemidef hC)]
    exact riemannianDist_nonneg X Y

/-- **Strict contraction of translations on a Loewner-bounded domain**: if `X, Y, B, D` are
positive definite (`[Nonempty n]`), `X ≤ B`, `Y ≤ B`, and `α • B ≤ D` for `α > 0`, then
`riemannianDist (X + D) (Y + D) ≤ (1 / (1 + α)) * riemannianDist X Y`. -/
theorem riemannianDist_add_le_of_le_of_smul_le [Nonempty n] {X Y B D : Matrix n n ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hB : B.PosDef) (hD : D.PosDef)
    (hXB : X ≤ B) (hYB : Y ≤ B) {α : ℝ} (hα : 0 < α) (hBD : α • B ≤ D) :
    riemannianDist (X + D) (Y + D) ≤ (1 / (1 + α)) * riemannianDist X Y := by
  have h1α : 0 < 1 + α := by linarith
  by_cases hXY_eq : X = Y
  · subst hXY_eq; simp [riemannianDist_self hX, riemannianDist_self (hX.add hD)]
  have hdist_pos : 0 < riemannianDist X Y :=
    lt_of_le_of_ne (riemannianDist_nonneg X Y)
      (Ne.symm (mt (riemannianDist_eq_zero_iff hX hY).mp hXY_eq))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := ε / riemannianDist X Y
  have hη : 0 < η := div_pos hε hdist_pos
  obtain ⟨δ, hδ_pos, hδ_half, hδ⟩ := exists_nhds_one_abs_log_add_div_le hα hη
  let M : Matrix n n ℝ := Matrix.forstnerMiddle X Y
  have hM : M.PosDef := Matrix.posDef_forstnerMiddle hX hY
  let c_eig : ℝ := Real.log (max ‖M‖ ‖M⁻¹‖)
  have hmax_ge1 : 1 ≤ max ‖M‖ ‖M⁻¹‖ := by
    have hmul : 1 ≤ ‖M‖ * ‖M⁻¹‖ := by
      have : (1 : Matrix n n ℝ) = M * M⁻¹ :=
        (Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)).symm
      calc (1 : ℝ) = ‖(1 : Matrix n n ℝ)‖ := norm_one.symm
        _ = ‖M * M⁻¹‖ := by rw [← this]
        _ ≤ ‖M‖ * ‖M⁻¹‖ := norm_mul_le M M⁻¹
    rcases le_total ‖M‖ 1 with h1 | h1
    · have : 1 ≤ ‖M⁻¹‖ := by nlinarith [norm_nonneg M, norm_nonneg M⁻¹]
      exact this.trans (le_max_right _ _)
    · exact h1.trans (le_max_left _ _)
  have hc_nonneg : 0 ≤ c_eig := Real.log_nonneg hmax_ge1
  let C_scale : ℝ := Real.sqrt (Fintype.card n) * c_eig
  have hC_nonneg : 0 ≤ C_scale := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C_scale / δ + 1)
  let N : ℕ := max N0 1
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hCN_le : C_scale / (N : ℝ) ≤ δ / 2 := by
    have hN_gt : 2 * C_scale / δ + 1 < (N : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * C_scale < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp (by linarith)
    linarith
  let Z : ℕ → Matrix n n ℝ := fun k ↦ Matrix.weightedGeometricMean ((k : ℝ) / (N : ℝ)) X Y
  have hZ_pd : ∀ k, (Z k).PosDef := fun k ↦ hX.weightedGeometricMean_posDef hY _
  have hZ0 : Z 0 = X := by
    simpa [Z] using hX.posSemidef.weightedGeometricMean_zero hY.posSemidef
  have hZN : Z N = Y := by
    simpa [Z, div_self hN_pos.ne'] using hX.weightedGeometricMean_one hY.posSemidef
  have hZ_le_B : ∀ k ≤ N, Z k ≤ B := fun k hk ↦
    weightedGeometricMean_le_of_le hX hY hB hXB hYB
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
  have htele : riemannianDist (X + D) (Y + D) ≤
      ∑ k ∈ Finset.range N, riemannianDist (Z k + D) (Z (k + 1) + D) := by
    rw [← hZ0, ← hZN]
    have hind : ∀ M0 ≤ N, riemannianDist (Z 0 + D) (Z M0 + D) ≤
        ∑ k ∈ Finset.range M0, riemannianDist (Z k + D) (Z (k + 1) + D) := by
      intro M0 hM0; induction M0 with
      | zero => simp [riemannianDist_self ((hZ_pd 0).add hD)]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have htri := riemannianDist_triangle ((hZ_pd 0).add hD) ((hZ_pd k).add hD)
          ((hZ_pd (k + 1)).add hD)
        linarith [ih (Nat.le_of_succ_le hM0)]
    exact hind N le_rfl
  have hdistXY_le : riemannianDist X Y ≤ C_scale := by
    rw [riemannianDist_def, Matrix.forstnerDist_def,
      Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hX hY]
    have hterm : ∀ j : Fin (Fintype.card n),
        (Real.log (hM.isHermitian.eigenvalues₀ j)) ^ 2 ≤ c_eig ^ 2 := fun j ↦ by
      have hj_pos : 0 < hM.isHermitian.eigenvalues₀ j := by
        have h := hM.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) j)
        rwa [hM.isHermitian.eigenvalues_apply_equivOfCardEq] at h
      have hj_le : hM.isHermitian.eigenvalues₀ j ≤ max ‖M‖ ‖M⁻¹‖ := by
        have h0 : hM.isHermitian.eigenvalues₀ j ≤
            hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
          hM.isHermitian.eigenvalues₀_antitone (Fin.zero_le j)
        rw [← hM.posSemidef.l2_opNorm_eq_eigenvalues₀_zero] at h0
        exact h0.trans (le_max_left _ _)
      have hj_ge : (max ‖M‖ ‖M⁻¹‖)⁻¹ ≤ hM.isHermitian.eigenvalues₀ j := by
        have hinv_le : hM.isHermitian.minEigenvalue⁻¹ ≤ max ‖M‖ ‖M⁻¹‖ :=
          hM.l2_opNorm_inv_eq_inv_minEigenvalue ▸ le_max_right ‖M‖ ‖M⁻¹‖
        exact ((inv_le_comm₀ hM.minEigenvalue_pos (by positivity)).mp hinv_le).trans
          (hM.isHermitian.minEigenvalue_le_eigenvalues₀ j)
      have habs : |Real.log (hM.isHermitian.eigenvalues₀ j)| ≤ c_eig := by
        rw [abs_le]; refine ⟨?_, Real.log_le_log hj_pos hj_le⟩
        have h1 := Real.log_le_log (inv_pos.mpr (by positivity)) hj_ge
        rw [Real.log_inv] at h1; linarith
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hc_nonneg])
    have hsum_le :
        (∑ j : Fin (Fintype.card n), (Real.log (hM.isHermitian.eigenvalues₀ j)) ^ 2) ≤
          (Fintype.card n : ℝ) * c_eig ^ 2 := by
      calc _ ≤ ∑ _j : Fin (Fintype.card n), c_eig ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (Fintype.card n : ℝ) * c_eig ^ 2 := by simp
    calc Real.sqrt (∑ j, (Real.log (hM.isHermitian.eigenvalues₀ j)) ^ 2)
        ≤ Real.sqrt ((Fintype.card n : ℝ) * c_eig ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = C_scale := by
          dsimp [C_scale]; rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc_nonneg]
  have hstep : ∀ k < N,
      riemannianDist (Z k + D) (Z (k + 1) + D) ≤
        (1 / (1 + α) + η) * riemannianDist (Z k) (Z (k + 1)) := by
    intro k hk
    let P := Z k
    let Q := Z (k + 1)
    have hP : P.PosDef := hZ_pd k
    have hQ : Q.PosDef := hZ_pd (k + 1)
    have hPB : P ≤ B := hZ_le_B k hk.le
    have hPD : α • P ≤ D := by
      have hsmul : α • P ≤ α • B := by
        rw [Matrix.le_iff] at hPB ⊢
        have h1 : α • B - α • P = α • (B - P) := (smul_sub α B P).symm
        rw [h1]; exact hPB.smul hα.le
      exact hsmul.trans hBD
    let MPQ := Matrix.forstnerMiddle P Q
    have hMPQ : MPQ.PosDef := Matrix.posDef_forstnerMiddle hP hQ
    have hdistPQ : riemannianDist P Q = (1 / (N : ℝ)) * riemannianDist X Y := by
      have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
        push_cast; ring
      dsimp [P, Q, Z]
      rw [riemannianDist_weightedGeometricMean_sub hX hY, hsub,
        abs_of_pos (inv_pos.mpr hN_pos), one_div]
    have hMPQ_eig_close : ∀ i : Fin (Fintype.card n),
        |hMPQ.isHermitian.eigenvalues₀ i - 1| ≤ δ := by
      intro i
      have heig_pos : 0 < hMPQ.isHermitian.eigenvalues₀ i := by
        have h := hMPQ.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) i)
        rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hMPQ.isHermitian] at h
      have hlog_sq_le : (Real.log (hMPQ.isHermitian.eigenvalues₀ i)) ^ 2 ≤
          riemannianDist P Q ^ 2 := by
        rw [riemannianDist_def, Matrix.forstnerDist_sq,
          Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hP hQ]
        exact Finset.single_le_sum
          (f := fun j ↦ (Real.log (hMPQ.isHermitian.eigenvalues₀ j)) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have habs_log_le : |Real.log (hMPQ.isHermitian.eigenvalues₀ i)| ≤ δ / 2 := by
        have h1 := Real.sqrt_le_sqrt hlog_sq_le
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (riemannianDist_nonneg P Q), hdistPQ] at h1
        have h2 : (1 / (N : ℝ)) * riemannianDist X Y ≤ C_scale / (N : ℝ) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hdistXY_le hN_pos.le
        exact h1.trans (h2.trans hCN_le)
      set r : ℝ := hMPQ.isHermitian.eigenvalues₀ i
      rcases le_total 1 r with hr1 | hr1
      · rw [abs_of_nonneg (sub_nonneg.mpr hr1)]
        rw [abs_of_nonneg (Real.log_nonneg hr1)] at habs_log_le
        have h1_sub : 1 - δ / 2 ≤ r⁻¹ := by
          have hexp := Real.add_one_le_exp (-Real.log r)
          rw [Real.exp_neg, Real.exp_log heig_pos] at hexp
          linarith
        have hr_le : r ≤ 1 + δ := by
          have hpos1 : 0 < 1 - δ / 2 := by linarith
          have hinv : r ≤ (1 - δ / 2)⁻¹ := by
            rw [← inv_inv r]
            exact inv_anti₀ hpos1 h1_sub
          have hfrac : (1 - δ / 2)⁻¹ ≤ 1 + δ := by
            rw [← one_div, div_le_iff₀ hpos1]
            nlinarith
          exact hinv.trans hfrac
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hr1)]
        rw [abs_of_nonpos (Real.log_nonpos heig_pos.le hr1)] at habs_log_le
        have hlog_le := Real.log_le_sub_one_of_pos heig_pos
        linarith
    rw [riemannianDist_def, riemannianDist_def, Matrix.forstnerDist_def, Matrix.forstnerDist_def,
      Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ (hP.add hD) (hQ.add hD),
      Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀ hP hQ]
    have hcoeff_nn : 0 ≤ 1 / (1 + α) + η := by positivity
    calc Real.sqrt (∑ i, (Real.log ((Matrix.posDef_forstnerMiddle (hP.add hD)
            (hQ.add hD)).isHermitian.eigenvalues₀ i)) ^ 2)
        ≤ Real.sqrt (∑ i, ((1 / (1 + α) + η) *
            |Real.log (hMPQ.isHermitian.eigenvalues₀ i)|) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have h1 := eigenvalues₀_forstnerMiddle_add_bound hP hQ hD.posSemidef hα.le hPD i
          have h2 := hδ (hMPQ.isHermitian.eigenvalues₀ i) (hMPQ_eig_close i)
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg hcoeff_nn (abs_nonneg _))]
            exact h1.trans h2)
      _ = Real.sqrt ((1 / (1 + α) + η) ^ 2 *
            ∑ i, (Real.log (hMPQ.isHermitian.eigenvalues₀ i)) ^ 2) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, sq_abs]
      _ = (1 / (1 + α) + η) *
            Real.sqrt (∑ i, (Real.log (hMPQ.isHermitian.eigenvalues₀ i)) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff_nn]
  have hsum_step :
      (∑ k ∈ Finset.range N, riemannianDist (Z k + D) (Z (k + 1) + D)) ≤
        (1 / (1 + α) + η) * riemannianDist X Y := by
    calc (∑ k ∈ Finset.range N, riemannianDist (Z k + D) (Z (k + 1) + D))
        ≤ ∑ k ∈ Finset.range N, (1 / (1 + α) + η) * riemannianDist (Z k) (Z (k + 1)) :=
          Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
      _ = ∑ _k ∈ Finset.range N, (1 / (1 + α) + η) * ((1 / (N : ℝ)) * riemannianDist X Y) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
            push_cast; ring
          have hdist_k : riemannianDist (Z k) (Z (k + 1)) = (1 / (N : ℝ)) * riemannianDist X Y := by
            dsimp [Z]
            rw [riemannianDist_weightedGeometricMean_sub hX hY, hsub,
              abs_of_pos (inv_pos.mpr hN_pos), one_div]
          rw [hdist_k]
      _ = (N : ℝ) * ((1 / (1 + α) + η) * ((1 / (N : ℝ)) * riemannianDist X Y)) := by
          simp
      _ = (1 / (1 + α) + η) * riemannianDist X Y := by
          field_simp [hN_pos.ne']
  have hfinal := htele.trans hsum_step
  have hη_eq : (1 / (1 + α) + η) * riemannianDist X Y =
      (1 / (1 + α)) * riemannianDist X Y + ε := by
    dsimp [η]; field_simp [hdist_pos.ne']
  linarith

end RiemannianDistance

end Papers.arxiv_2305_06003
