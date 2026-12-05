module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_13184.EigenvalueDensity
public import Papers.arxiv_2305_13184.LanczosReconstruction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Single-Eigenvalue Asymptotics of the Complex Lanczos Recurrence

Formalization of the single-eigenvalue asymptotic regime $\lambda_k \to \infty$
(`Bornology.cobounded ℂ`) of the complex Lanczos reconstruction map on `hankelNonzeroDomain m`
from Francesco Mezzadri and Henry Taylor, *A matrix model of a non-Hermitian $\beta$-ensemble*
(`arXiv:2305.13184v2`, `betaEnsembles_revised.tex`).

Fixing `(r', lam) ∈ hankelNonzeroDomain m` and `k : Fin (m + 1)`, we vary `z : ℂ` via
`Function.update lam k z` and establish eventual membership in `hankelNonzeroDomain m`,
unconditional `O(z^2)`, `O(z)`, and `O(z^j)` growth bounds for `lanczosB`, `lanczosA`, and
`lanczosRow` via a Hankel-adjugate degree-defect analysis on `subHankelMat`, the resulting
$O(|\lambda_k|^4)$ growth bound for `specExponent` (`\label{order}`), and
repaired `O(z⁻¹)` left-eigenvector decay bounds together with an explicit `3 × 3` positive-weight
counterexample showing `lanczosCol 2` is `Θ(z⁻¹)` rather than `O(z⁻²)`.

## Main declarations

- **Punctured moments and sub-Hankel matrices**: `Papers.«arxiv-2305.13184».subMoment`,
  `Papers.«arxiv-2305.13184».subMoment_def`, `Papers.«arxiv-2305.13184».subHankelMat`,
  `Papers.«arxiv-2305.13184».subHankelMat_def`.
- **Eventual domain membership**:
  `Papers.«arxiv-2305.13184».eventually_mem_hankelNonzeroDomain_update`.
- **Universal `O(z^2)`, `O(z)`, `O(z^j)`, and `O(‖z‖^4)` bounds** (`\label{order}`,
  `Section 4`, `\label{abrl_1}`, `\label{abrl_2}`):
  `Papers.«arxiv-2305.13184».lanczosB_update_isBigO`,
  `Papers.«arxiv-2305.13184».lanczosA_update_isBigO`,
  `Papers.«arxiv-2305.13184».lanczosRow_update_isBigO`,
  `Papers.«arxiv-2305.13184».reconstructTridiag_fst_update_isBigO`,
  `Papers.«arxiv-2305.13184».reconstructTridiag_snd_update_isBigO`,
  `Papers.«arxiv-2305.13184».specExponent_update_isBigO`.
- **Left-eigenvector `O(z⁻¹)` bounds and `n = 3, j = 2` counterexample** (`Section 4`,
  `\label{abrl_1}`): `Papers.«arxiv-2305.13184».lanczosCol_update_isBigO_inv`,
  `Papers.«arxiv-2305.13184».lanczosCol_one_update_isBigO`,
  `Papers.«arxiv-2305.13184».lanczosColCounterexample_mem_hankelNonzeroDomain`,
  `Papers.«arxiv-2305.13184».lanczosCol_two_not_isBigO_zpow_neg_two`.

## Source correspondence

- `betaEnsembles_revised.tex`: Theorem 1.1(1) and Sec. 4, Eqs. (4.5), (4.6a), (4.6b)
  -> `Papers.«arxiv-2305.13184».eventually_mem_hankelNonzeroDomain_update`,
  `Papers.«arxiv-2305.13184».lanczosRow_update_isBigO`,
  `Papers.«arxiv-2305.13184».lanczosA_update_isBigO`,
  `Papers.«arxiv-2305.13184».lanczosB_update_isBigO`,
  `Papers.«arxiv-2305.13184».reconstructTridiag_fst_update_isBigO`,
  `Papers.«arxiv-2305.13184».reconstructTridiag_snd_update_isBigO`,
  `Papers.«arxiv-2305.13184».specExponent_update_isBigO`,
  `Papers.«arxiv-2305.13184».lanczosCol_one_update_isBigO`,
  `Papers.«arxiv-2305.13184».lanczosCol_update_isBigO_inv`,
  `Papers.«arxiv-2305.13184».lanczosCol_two_not_isBigO_zpow_neg_two`.
  Note that in Eq. (4.6a), the auxiliary left-vector estimate is written as
  $\mathbf{l}_{j+1} = O(\lambda_k^{-j})$ for $j = 1, \dotsc, n - 1$; for $j \ge 2$ in the
  nonsingular sub-Hankel regime it decays as $O(\lambda_k^{-1})$ (`lanczosCol_update_isBigO_inv`)
  rather than $O(\lambda_k^{-j})$ (`lanczosCol_two_not_isBigO_zpow_neg_two`), while Eq. (4.6b)
  and Eq. (4.5) hold unconditionally on `hankelNonzeroDomain m`.
-/

public section

namespace Papers.arxiv_2305_13184

open Asymptotics Bornology Filter Matrix
open scoped Matrix Polynomial

/-! ### Punctured spectral moments and sub-Hankel matrices -/

/-- The `p`-th punctured complex spectral moment omitting index `k`, equal to
`∑ s ∈ Finset.univ.erase k, r s * lam s ^ p`. -/
@[expose] def subMoment {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (p : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.erase k, r s * lam s ^ p

/-- Definitional unfolding of `subMoment`. -/
theorem subMoment_def {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (p : ℕ) :
    subMoment r lam k p = ∑ s ∈ Finset.univ.erase k, r s * lam s ^ p := rfl

@[simp] theorem subMoment_zero {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) :
    subMoment r lam k 0 = ∑ s ∈ Finset.univ.erase k, r s := by simp [subMoment_def]

/-- The `d × d` punctured Hankel moment matrix omitting eigenvalue index `k`, with `(i, j)` entry
`subMoment r lam k (i + j)`. -/
@[expose] def subHankelMat {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ subMoment r lam k (i.1 + j.1)

/-- Definitional unfolding of `subHankelMat`. -/
theorem subHankelMat_def {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    subHankelMat r lam k d = Matrix.of fun i j ↦ subMoment r lam k (i.1 + j.1) := rfl

@[simp] theorem subHankelMat_apply {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) (i j : Fin d) :
    subHankelMat r lam k d i j = subMoment r lam k (i.1 + j.1) := rfl

private lemma isSymm_subHankelMat {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    (subHankelMat r lam k d).IsSymm := by ext i j; simp [add_comm]

private lemma complexMoment_update {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (z : ℂ) (p : ℕ) :
    complexMoment (Function.update lam k z) r p = subMoment r lam k p + r k * z ^ p := by
  rw [complexMoment_def, subMoment_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    Function.update_self, add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun s hs ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hs).1])

/-! ### Univariate polynomial Hankel determinants and eventual domain membership -/

private noncomputable def hankelUpdatePolyMat {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ[X] :=
  Matrix.of fun i j ↦
    Polynomial.C (subMoment r lam k (i.1 + j.1)) + Polynomial.C (r k) * Polynomial.X ^ (i.1 + j.1)

private noncomputable def hankelUpdatePoly {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    ℂ[X] := (hankelUpdatePolyMat r lam k d).det

private lemma eval_hankelUpdatePoly {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) (z : ℂ) :
    (hankelUpdatePoly r lam k d).eval z = hankelDet (Function.update lam k z) r d := by
  rw [hankelUpdatePoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, hankelDet_def]
  congr 1; ext i j; simp [hankelUpdatePolyMat, complexMoment_update]

private lemma hankelUpdatePoly_zero {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) :
    hankelUpdatePoly r lam k 0 = 1 := Matrix.det_isEmpty

private lemma hankelUpdatePoly_one {m : ℕ} (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ)
    (k : Fin (m + 1)) : hankelUpdatePoly (fullWeightsC r') lam k 1 = 1 := by
  rw [hankelUpdatePoly, Matrix.det_fin_one]
  simp only [hankelUpdatePolyMat, Matrix.of_apply, Fin.val_zero, add_zero, pow_zero, mul_one,
    ← map_add]
  have h := complexMoment_update (fullWeightsC r') lam k 0 0
  simp only [complexMoment_zero, sum_fullWeightsC, pow_zero, mul_one] at h; rw [← h, map_one]

private lemma hankelUpdatePoly_ne_zero {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) {d : ℕ} (hd : d ≤ m + 1) :
    hankelUpdatePoly (fullWeightsC r') lam k d ≠ 0 := by
  rcases d with _ | d
  · rw [hankelUpdatePoly_zero]; exact one_ne_zero
  · intro h0; have hev := eval_hankelUpdatePoly (fullWeightsC r') lam k (d + 1) (lam k)
    rw [h0, Polynomial.eval_zero, Function.update_eq_self] at hev
    exact (((mem_hankelNonzeroDomain_iff _).mp hp).2.2 ⟨d, by omega⟩) hev.symm

private lemma eventually_eval_ne_zero_cobounded {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in cobounded ℂ, p.eval z ≠ 0 := by
  classical
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (1 + ∑ w ∈ p.roots.toFinset, ‖w‖)]
    with z hz heval
  have hle := Finset.single_le_sum (fun w _ ↦ norm_nonneg w)
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr heval))
  linarith

/-- Varying a single eigenvalue `lam k` along `Bornology.cobounded ℂ` keeps `(r', Function.update
lam k z)` inside `hankelNonzeroDomain m` for all sufficiently large `z`. -/
theorem eventually_mem_hankelNonzeroDomain_update {m : ℕ} {r' : Fin m → ℂ}
    {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
      (r', Function.update lam k z) ∈ hankelNonzeroDomain m := by
  obtain ⟨hinj, hr_ne, _⟩ := (mem_hankelNonzeroDomain_iff _).mp hp
  have hinj_ev : ∀ᶠ z : ℂ in cobounded ℂ, Function.Injective (Function.update lam k z) := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ)
      (1 + ∑ u : Fin (m + 1), ‖lam u‖)] with z hz i j hij
    have hz_ne : ∀ s : Fin (m + 1), z ≠ lam s := fun s hs ↦ by
      have hle := Finset.single_le_sum (fun u _ ↦ norm_nonneg (lam u)) (Finset.mem_univ s)
      rw [hs] at hz; linarith
    by_cases hik : i = k <;> by_cases hjk : j = k
    · rw [hik, hjk]
    · rw [hik, Function.update_self, Function.update_of_ne hjk] at hij; exact (hz_ne j hij).elim
    · rw [hjk, Function.update_of_ne hik, Function.update_self] at hij
      exact (hz_ne i hij.symm).elim
    · rw [Function.update_of_ne hik, Function.update_of_ne hjk] at hij; exact hinj hij
  have hhankel_ev : ∀ d : Fin (m + 1), ∀ᶠ z : ℂ in cobounded ℂ,
      hankelDet (Function.update lam k z) (fullWeightsC r') (d.1 + 1) ≠ 0 := fun d ↦ by
    filter_upwards [eventually_eval_ne_zero_cobounded
      (hankelUpdatePoly_ne_zero hp k (d := d.1 + 1) (by omega))] with z hz
    rwa [eval_hankelUpdatePoly] at hz
  filter_upwards [hinj_ev, eventually_all.mpr hhankel_ev] with z hz₁ hz₂
  exact (mem_hankelNonzeroDomain_iff _).mpr ⟨hz₁, hr_ne, hz₂⟩

/-! ### Rank-1 determinant expansion and polynomial Hankel coefficients -/

private lemma det_add_rows_updateRow {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (u w : Fin d → R) (a : Fin d)
    (t : Finset (Fin d)) (hat : a ∉ t) :
    ((Matrix.of fun i j ↦ A i j + if i ∈ t then u i * w j else 0).updateRow a w).det =
      (A.updateRow a w).det := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [show (Matrix.of fun i j ↦ A i j + if i ∈ (∅ : Finset (Fin d)) then u i * w j else 0) = A
      by ext i j; simp]
  | insert b t hbt ih =>
    have hba : b ≠ a := fun h ↦ hat (h ▸ Finset.mem_insert_self b t)
    let N := (Matrix.of fun i j ↦ A i j + if i ∈ t then u i * w j else 0).updateRow a w
    have hEq : (Matrix.of fun i j ↦ A i j + if i ∈ insert b t then u i * w j else 0).updateRow a
        w = N.updateRow b (N b + u b • N a) := by
      ext i j; by_cases hia : i = a
      · subst hia; simp [N, hba.symm]
      · by_cases hib : i = b
        · subst hib; simp [N, hba, hbt]
        · simp [N, hia, hib]
    rw [hEq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
    have hzero : (N.updateRow b (N a)).det = 0 :=
      Matrix.det_zero_of_row_eq hba (by ext j; simp [N, hba.symm])
    rw [hzero, mul_zero, add_zero, ih (fun h ↦ hat (Finset.mem_insert_of_mem h))]

private lemma det_add_rankOne {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (u w : Fin d → R) :
    (A + Matrix.of fun i j ↦ u i * w j).det =
      A.det + ∑ i : Fin d, ∑ j : Fin d, u i * A.adjugate j i * w j := by
  classical
  suffices h : ∀ s : Finset (Fin d),
      (Matrix.of fun i j ↦ A i j + if i ∈ s then u i * w j else 0).det =
        A.det + ∑ i ∈ s, ∑ j : Fin d, u i * A.adjugate j i * w j by
    have h1 := h Finset.univ
    rwa [show (Matrix.of fun i j ↦ A i j + if i ∈ (Finset.univ : Finset (Fin d)) then u i * w j
      else 0) = A + Matrix.of fun i j ↦ u i * w j by ext i j; simp] at h1
  intro s; induction s using Finset.induction with
  | empty =>
    rw [show (Matrix.of fun i j ↦ A i j + if i ∈ (∅ : Finset (Fin d)) then u i * w j else 0) = A
      by ext i j; simp, Finset.sum_empty, add_zero]
  | insert a s has ih =>
    let M := Matrix.of fun i j ↦ A i j + if i ∈ s then u i * w j else 0
    have hEq : (Matrix.of fun i j ↦ A i j + if i ∈ insert a s then u i * w j else 0) =
        M.updateRow a (M a + u a • w) := by
      ext i j; by_cases hia : i = a <;> simp [M, hia, has]
    have hcramer : (A.updateRow a w).det = ∑ j : Fin d, A.adjugate j a * w j := by
      rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
        ← Matrix.adjugate_transpose, Matrix.mulVec_apply_eq_sum]; rfl
    rw [hEq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
      det_add_rows_updateRow A u w a s has, hcramer, ih, Finset.mul_sum, Finset.sum_insert has]
    simp_rw [← mul_assoc]; ring

private lemma hankelUpdatePoly_eq_sum {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    hankelUpdatePoly r lam k d = Polynomial.C (subHankelMat r lam k d).det +
      ∑ i : Fin d, ∑ j : Fin d,
        Polynomial.C (r k * (subHankelMat r lam k d).adjugate j i) *
          Polynomial.X ^ (i.1 + j.1) := by
  let A := subHankelMat r lam k d
  have hmat : hankelUpdatePolyMat r lam k d = Polynomial.C.mapMatrix A +
      Matrix.of fun i j ↦ (Polynomial.C (r k) * Polynomial.X ^ i.1) * Polynomial.X ^ j.1 := by
    ext i j; simp [hankelUpdatePolyMat, A, pow_add, mul_assoc]
  rw [hankelUpdatePoly, hmat, det_add_rankOne, ← RingHom.map_det]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : (Polynomial.C.mapMatrix A).adjugate j i = Polynomial.C (A.adjugate j i) := by
    rw [← RingHom.map_adjugate]; rfl
  rw [hadj]; simp only [pow_add, map_mul]; ring

private lemma coeff_hankelUpdatePoly_of_pos {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ)
    {q : ℕ} (hq : 1 ≤ q) :
    (hankelUpdatePoly r lam k d).coeff q =
      ∑ i : Fin d, ∑ j : Fin d,
        if i.1 + j.1 = q then r k * (subHankelMat r lam k d).adjugate j i else 0 := by
  rw [hankelUpdatePoly_eq_sum, ← Polynomial.lcoeff_apply, map_add, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_of_ne_zero (by omega), zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases heq : i.1 + j.1 = q <;> simp [heq, Ne.symm]

private lemma natDegree_hankelUpdatePoly_le {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    (hankelUpdatePoly r lam k d).natDegree ≤ 2 * (d - 1) := by
  rcases d with _ | d
  · simp [hankelUpdatePoly_zero]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun q hq ↦ ?_
    rw [coeff_hankelUpdatePoly_of_pos r lam k (d + 1) (by omega)]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [show i.1 + j.1 ≠ q by omega]

private lemma natDegree_le_of_top_one {p : ℂ[X]} {N : ℕ} (hup : p.natDegree ≤ N + 1)
    (h1 : p.coeff (N + 1) = 0) : p.natDegree ≤ N :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun q hq ↦
    if hgt : N + 1 < q then Polynomial.coeff_eq_zero_of_natDegree_lt (hup.trans_lt hgt)
    else (show q = N + 1 by omega) ▸ h1

private lemma natDegree_le_of_top_two {p : ℂ[X]} {N : ℕ} (hup : p.natDegree ≤ N + 2)
    (h2 : p.coeff (N + 2) = 0) (h1 : p.coeff (N + 1) = 0) : p.natDegree ≤ N :=
  natDegree_le_of_top_one (natDegree_le_of_top_one hup h2) h1

private lemma eval_monic_eq_sum {p : ℂ[X]} {d : ℕ} (hdeg : p.natDegree = d)
    (hmon : p.Monic) (x : ℂ) : p.eval x = (∑ q : Fin d, p.coeff q.1 * x ^ q.1) + x ^ d := by
  have hlc : p.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  rw [Polynomial.eval_eq_sum_range' (hdeg.trans_lt (Nat.lt_succ_self d)), Finset.sum_range_succ,
    ← Fin.sum_univ_eq_sum_range, hlc, one_mul]

private lemma sum_prod_ite_single {d : ℕ} (p : Fin d → Fin d → Prop)
    [∀ i j, Decidable (p i j)] (f : Fin d → Fin d → ℂ) (i₀ j₀ : Fin d)
    (hp : ∀ i j, p i j ↔ i = i₀ ∧ j = j₀) :
    (∑ i : Fin d, ∑ j : Fin d, if p i j then f i j else 0) = f i₀ j₀ := by
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left_iff.mpr fun h ↦ (h ((hp i₀ j₀).mpr ⟨rfl, rfl⟩)).elim
    · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj ((hp i₀ j).mp h).2).elim
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  · exact fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hi ((hp i j).mp h).1).elim
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

private lemma coeff_hankelUpdatePoly_top {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    (hankelUpdatePoly r lam k (d + 2)).coeff (2 * d + 2) =
      r k * (subHankelMat r lam k (d + 2)).adjugate ⟨d + 1, by omega⟩ ⟨d + 1, by omega⟩ := by
  rw [coeff_hankelUpdatePoly_of_pos r lam k (d + 2) (by omega)]
  refine sum_prod_ite_single _ _ ⟨d + 1, by omega⟩ ⟨d + 1, by omega⟩ fun i j ↦ ?_
  simp only [Fin.ext_iff]; omega

private lemma coeff_hankelUpdatePoly_subtop {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    (hankelUpdatePoly r lam k (d + 2)).coeff (2 * d + 1) =
      2 * r k * (subHankelMat r lam k (d + 2)).adjugate ⟨d + 1, by omega⟩ ⟨d, by omega⟩ := by
  rw [coeff_hankelUpdatePoly_of_pos r lam k (d + 2) (by omega)]
  let i₁ : Fin (d + 2) := ⟨d + 1, by omega⟩; let i₂ : Fin (d + 2) := ⟨d, by omega⟩
  have h1 : ∀ i j : Fin (d + 2),
      (if i.1 + j.1 = 2 * d + 1 then r k * (subHankelMat r lam k (d + 2)).adjugate j i else 0) =
        (if i = i₁ ∧ j = i₂ then r k * (subHankelMat r lam k (d + 2)).adjugate j i else 0) +
          (if i = i₂ ∧ j = i₁ then r k * (subHankelMat r lam k (d + 2)).adjugate j i else 0) :=
    fun i j ↦ by
      have := i.2; have := j.2; simp only [Fin.ext_iff, i₁, i₂]; split_ifs <;> first | omega | ring
  simp_rw [h1, Finset.sum_add_distrib]
  rw [sum_prod_ite_single _ _ i₁ i₂ (fun _ _ ↦ Iff.rfl),
    sum_prod_ite_single _ _ i₂ i₁ (fun _ _ ↦ Iff.rfl),
    (isSymm_subHankelMat r lam k (d + 2)).adjugate.apply i₁ i₂]; ring

private lemma coeff_hankelUpdatePoly_subsubtop {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) :
    (hankelUpdatePoly r lam k (d + 3)).coeff (2 * d + 2) =
      r k * ((subHankelMat r lam k (d + 3)).adjugate ⟨d + 1, by omega⟩ ⟨d + 1, by omega⟩ +
        2 * (subHankelMat r lam k (d + 3)).adjugate ⟨d + 2, by omega⟩ ⟨d, by omega⟩) := by
  rw [coeff_hankelUpdatePoly_of_pos r lam k (d + 3) (by omega)]
  let i₁ : Fin (d + 3) := ⟨d + 2, by omega⟩; let i₂ : Fin (d + 3) := ⟨d + 1, by omega⟩
  let i₃ : Fin (d + 3) := ⟨d, by omega⟩
  have h1 : ∀ i j : Fin (d + 3),
      (if i.1 + j.1 = 2 * d + 2 then r k * (subHankelMat r lam k (d + 3)).adjugate j i else 0) =
        ((if i = i₁ ∧ j = i₃ then r k * (subHankelMat r lam k (d + 3)).adjugate j i else 0) +
          (if i = i₂ ∧ j = i₂ then r k * (subHankelMat r lam k (d + 3)).adjugate j i else 0)) +
          (if i = i₃ ∧ j = i₁ then r k * (subHankelMat r lam k (d + 3)).adjugate j i else 0) :=
    fun i j ↦ by
      have := i.2; have := j.2; simp only [Fin.ext_iff, i₁, i₂, i₃]
      split_ifs <;> first | omega | ring
  simp_rw [h1, Finset.sum_add_distrib]
  rw [sum_prod_ite_single _ _ i₁ i₃ (fun _ _ ↦ Iff.rfl),
    sum_prod_ite_single _ _ i₂ i₂ (fun _ _ ↦ Iff.rfl),
    sum_prod_ite_single _ _ i₃ i₁ (fun _ _ ↦ Iff.rfl),
    (isSymm_subHankelMat r lam k (d + 3)).adjugate.apply i₁ i₃]; ring

private lemma natDegree_hankelUpdatePoly_le_of_adjugate_zero {n d : ℕ} (r lam : Fin n → ℂ)
    (k : Fin n)
    (h1 : (subHankelMat r lam k (d + 2)).adjugate (Fin.last (d + 1)) (Fin.last (d + 1)) = 0)
    (h2 : (subHankelMat r lam k (d + 2)).adjugate (Fin.last (d + 1)) ⟨d, by omega⟩ = 0) :
    (hankelUpdatePoly r lam k (d + 2)).natDegree ≤ 2 * d :=
  natDegree_le_of_top_two (natDegree_hankelUpdatePoly_le r lam k (d + 2))
    (by rw [coeff_hankelUpdatePoly_top]; exact mul_eq_zero_of_right _ h1)
    (by rw [coeff_hankelUpdatePoly_subtop]; exact mul_eq_zero_of_right _ h2)

/-! ### Corank-1 structure and Hankel degree-defect bounds -/

private lemma det_eq_zero_of_mulVec_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    {v : Fin d → ℂ} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) : M.det = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have h := congrFun (congrArg (M.adjugate *ᵥ ·) hMv) i
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hi

private lemma mulVec_adjugate_col {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    A *ᵥ (fun i ↦ A.adjugate i j) = A.det • Pi.single j 1 := by
  ext i; have hm := congrFun (congrFun (Matrix.mul_adjugate A) i) j
  rw [Matrix.mul_apply] at hm; rw [Matrix.mulVec_apply_eq_sum, hm]
  by_cases hi : i = j <;> simp [hi]

private lemma adjugate_col_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hdet : A.det ≠ 0)
    (j : Fin d) : (fun i ↦ A.adjugate i j) ≠ 0 := fun h0 ↦ hdet <| by
  have h1 := congrFun (mulVec_adjugate_col A j) j
  rw [h0, Matrix.mulVec_zero, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h1; exact h1.symm

private lemma mulVec_subHankelMat_castSucc {n d : ℕ} (r lam : Fin n → ℂ) (k : Fin n)
    {w : Fin (d + 1) → ℂ} (hw : w (Fin.last d) = 0) (i : Fin d) :
    (subHankelMat r lam k d *ᵥ fun j : Fin d ↦ w j.castSucc) i =
      (subHankelMat r lam k (d + 1) *ᵥ w) i.castSucc := by
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc, hw,
    mul_zero, add_zero]; rfl

private lemma castSucc_comp_ne_zero {d : ℕ} {w : Fin (d + 1) → ℂ} (hw_ne : w ≠ 0)
    (hw_last : w (Fin.last d) = 0) : (fun j : Fin d ↦ w j.castSucc) ≠ 0 := fun h0 ↦
  hw_ne (funext (Fin.lastCases (by rw [hw_last, Pi.zero_apply]) (fun j ↦ congrFun h0 j)))

private lemma adjugate_last_castSucc_ker {n d : ℕ} {r lam : Fin n → ℂ} {k : Fin n}
    (hdet : (subHankelMat r lam k (d + 2)).det ≠ 0)
    (hadj1 : (subHankelMat r lam k (d + 2)).adjugate (Fin.last (d + 1)) (Fin.last (d + 1)) = 0) :
    (fun i : Fin (d + 1) ↦
        (subHankelMat r lam k (d + 2)).adjugate i.castSucc (Fin.last (d + 1))) ≠ 0 ∧
      subHankelMat r lam k (d + 1) *ᵥ
        (fun i : Fin (d + 1) ↦
          (subHankelMat r lam k (d + 2)).adjugate i.castSucc (Fin.last (d + 1))) = 0 := by
  refine ⟨castSucc_comp_ne_zero (adjugate_col_ne_zero hdet _) hadj1, ?_⟩; ext i
  have hm := congrFun (mulVec_adjugate_col (subHankelMat r lam k (d + 2)) (Fin.last (d + 1)))
    i.castSucc
  rw [Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_zero] at hm
  exact (mulVec_subHankelMat_castSucc r lam k
    (w := fun p ↦ (subHankelMat r lam k (d + 2)).adjugate p (Fin.last (d + 1))) hadj1 i).trans hm

private lemma adjugate_subHankelMat_ne_zero_of_det_eq_zero {m : ℕ} {r' : Fin m → ℂ}
    {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1))
    {e : ℕ} (he : e ≤ m + 1) (hdet : (subHankelMat (fullWeightsC r') lam k e).det = 0) :
    (subHankelMat (fullWeightsC r') lam k e).adjugate ≠ 0 := fun hadj ↦
  hankelUpdatePoly_ne_zero hp k he (by rw [hankelUpdatePoly_eq_sum, hdet, hadj]; simp)

private lemma subHankelMat_corank_le_one {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1))
    {e : ℕ} (he1 : 1 ≤ e) (hem : e ≤ m + 1) {w₁ w₂ : Fin e → ℂ}
    (hw₁ : subHankelMat (fullWeightsC r') lam k e *ᵥ w₁ = 0)
    (hw₂ : subHankelMat (fullWeightsC r') lam k e *ᵥ w₂ = 0) (hw₁_ne : w₁ ≠ 0) :
    ∃ α : ℂ, w₂ = α • w₁ := by
  by_contra hnot; push Not at hnot; rcases e with _ | n; · omega
  let A := subHankelMat (fullWeightsC r') lam k (n + 1)
  refine adjugate_subHankelMat_ne_zero_of_det_eq_zero hp k hem
    (det_eq_zero_of_mulVec_eq_zero hw₁_ne hw₁) ?_
  ext i j; rw [Matrix.zero_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  obtain ⟨w, hw_ker, hw_ne, hwi⟩ : ∃ w : Fin (n + 1) → ℂ, A *ᵥ w = 0 ∧ w ≠ 0 ∧ w i = 0 := by
    by_cases hwi1 : w₁ i = 0
    · exact ⟨w₁, hw₁, hw₁_ne, hwi1⟩
    · exact ⟨w₂ - (w₂ i / w₁ i) • w₁,
        by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw₂, hw₁, smul_zero, sub_zero],
        fun hsub ↦ hnot (w₂ i / w₁ i) (sub_eq_zero.mp hsub), by simp [div_mul_cancel₀ (w₂ i) hwi1]⟩
  let v : Fin n → ℂ := fun q ↦ w (i.succAbove q)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (funext fun x ↦ by
    by_cases hxi : x = i
    · rw [hxi, hwi, Pi.zero_apply]
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hxi; exact congrFun hv0 q)
  have hsub_ker : (A.submatrix j.succAbove i.succAbove) *ᵥ v = 0 := by
    ext p; rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply]
    have hrow := congrFun hw_ker (j.succAbove p)
    rwa [Matrix.mulVec_apply_eq_sum, Pi.zero_apply, Fin.sum_univ_succAbove _ i, hwi, mul_zero,
      zero_add] at hrow
  rw [det_eq_zero_of_mulVec_eq_zero hv_ne hsub_ker, mul_zero]

private lemma adjugate_last_eq_zero_of_rankOne {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {c : ℂ} {u : Fin d → ℂ} (hc : c ≠ 0) (hadj_eq : ∀ i j, A.adjugate i j = c * u i * u j)
    {i₀ : Fin d} (h0 : A.adjugate i₀ i₀ = 0) : u i₀ = 0 := by
  have h := hadj_eq i₀ i₀; rw [h0, mul_assoc] at h
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hc)

private lemma natDegree_hankelUpdatePoly_le_of_adjugate_zero_pair {n d : ℕ} (r lam : Fin n → ℂ)
    (k : Fin n) {u : Fin (d + 2) → ℂ} (c : ℂ)
    (hadj : ∀ i j, (subHankelMat r lam k (d + 2)).adjugate i j = c * u i * u j)
    (hu : u (Fin.last (d + 1)) = 0) : (hankelUpdatePoly r lam k (d + 2)).natDegree ≤ 2 * d :=
  natDegree_hankelUpdatePoly_le_of_adjugate_zero r lam k
    (by rw [hadj, hu]; ring) (by rw [hadj, hu]; ring)

private lemma subHankelMat_adjugate_rank_one_of_det_eq_zero {m : ℕ} {r' : Fin m → ℂ}
    {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1))
    {e : ℕ} (he1 : 1 ≤ e) (hem : e ≤ m + 1)
    (hdet : (subHankelMat (fullWeightsC r') lam k e).det = 0) :
    ∃ (c : ℂ) (u : Fin e → ℂ), c ≠ 0 ∧ u ≠ 0 ∧
      subHankelMat (fullWeightsC r') lam k e *ᵥ u = 0 ∧
        ∀ i j : Fin e, (subHankelMat (fullWeightsC r') lam k e).adjugate i j = c * u i * u j := by
  let A := subHankelMat (fullWeightsC r') lam k e
  have hex : ∃ i₀ j₀ : Fin e, A.adjugate i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact adjugate_subHankelMat_ne_zero_of_det_eq_zero hp k hem hdet (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex; let u : Fin e → ℂ := fun i ↦ A.adjugate i j₀
  have hu_ne : u ≠ 0 := fun h ↦ hij₀ (congrFun h i₀)
  have hcol_ker : ∀ j : Fin e, A *ᵥ (fun i ↦ A.adjugate i j) = 0 := fun j ↦ by
    rw [mulVec_adjugate_col, hdet, zero_smul]
  choose α hα using fun j : Fin e ↦
    subHankelMat_corank_le_one hp k he1 hem (hcol_ker j₀) (hcol_ker j) hu_ne
  have hα_apply : ∀ i j : Fin e, A.adjugate i j = α j * u i := fun i j ↦ congrFun (hα j) i
  have hα_j0 : α j₀ = 1 :=
    mul_right_cancel₀ hij₀ ((hα_apply i₀ j₀).symm.trans (one_mul _).symm)
  let c : ℂ := α i₀ / u i₀
  have hα_eq : ∀ j : Fin e, α j = c * u j := fun j ↦ by
    have hs := (isSymm_subHankelMat (fullWeightsC r') lam k e).adjugate.apply j i₀
    rw [hα_apply, hα_apply] at hs; dsimp [c]
    rw [div_mul_eq_mul_div, ← hs, mul_div_cancel_right₀ _ hij₀]
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have h1 := hα_eq j₀; rw [hα_j0, hc0, zero_mul] at h1; exact one_ne_zero h1
  refine ⟨c, u, hc_ne, hu_ne, hcol_ker j₀, fun i j ↦ ?_⟩; rw [hα_apply, hα_eq]; ring

private lemma ker_subHankelMat_subtwo_ne_zero {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1))
    {d : ℕ} (hdm : d + 2 ≤ m + 1) {u : Fin (d + 2) → ℂ} (hu_ne : u ≠ 0)
    (hu_ker : subHankelMat (fullWeightsC r') lam k (d + 2) *ᵥ u = 0)
    (hu_last : u (Fin.last (d + 1)) = 0) : u ⟨d, by omega⟩ ≠ 0 := by
  classical
  intro hu_sub; rcases d with _ | n
  · exact hu_ne (funext fun i ↦ by fin_cases i <;> assumption)
  · let w₁ : Fin (n + 2) → ℂ := fun i ↦ u i.castSucc
    let w₂ : Fin (n + 2) → ℂ := Fin.cons 0 fun q : Fin (n + 1) ↦ u q.castSucc.castSucc
    have hw₁_ne : w₁ ≠ 0 := castSucc_comp_ne_zero hu_ne hu_last
    have hw₁_ker : subHankelMat (fullWeightsC r') lam k (n + 2) *ᵥ w₁ = 0 := by
      ext i; rw [mulVec_subHankelMat_castSucc _ _ _ hu_last, hu_ker]; rfl
    have hsub_eq : (Fin.castSucc (Fin.last (n + 1)) : Fin (n + 3)) = ⟨n + 1, by omega⟩ :=
      Fin.ext (by simp)
    have hw₂_ker : subHankelMat (fullWeightsC r') lam k (n + 2) *ᵥ w₂ = 0 := by
      ext i; have hrow := congrFun hu_ker i.succ
      rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, hu_last, mul_zero, add_zero, hsub_eq, hu_sub, mul_zero,
        add_zero] at hrow
      rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply, Fin.sum_univ_succ]
      simp only [w₂, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]; rw [← hrow]
      exact Finset.sum_congr rfl fun (q : Fin (n + 1)) _ ↦ by simp [add_assoc, add_comm 1 q.1]
    obtain ⟨α, hα⟩ :=
      subHankelMat_corank_le_one hp k (by omega) (by omega) hw₁_ker hw₂_ker hw₁_ne
    have hex_nz : ∃ p : ℕ, ∃ hp_lt : p < n + 2, w₁ ⟨p, hp_lt⟩ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw₁_ne (funext fun i ↦ hall i.1 i.2)
    obtain ⟨hp₀_lt, hp₀_ne⟩ := Nat.find_spec hex_nz
    have hw₂_p0 : ∀ p (hp_lt : p < n + 2), p = Nat.find hex_nz → w₂ ⟨p, hp_lt⟩ = 0 := by
      rintro (_ | p') hp_lt hp_eq
      · simp [w₂]
      · have hmin := Nat.find_min hex_nz (m := p') (by omega); push Not at hmin
        rw [show (⟨p' + 1, hp_lt⟩ : Fin (n + 2)) = (⟨p', by omega⟩ : Fin (n + 1)).succ from
          Fin.ext (by simp)]; exact hmin (by omega)
    have hα0 : α = 0 := by
      have heq := congrFun hα ⟨Nat.find hex_nz, hp₀_lt⟩
      rw [hw₂_p0 _ hp₀_lt rfl, Pi.smul_apply, smul_eq_mul] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_right hp₀_ne
    refine hu_ne (funext (Fin.lastCases (by rw [hu_last, Pi.zero_apply]) ?_))
    exact Fin.lastCases (by rw [hsub_eq, hu_sub, Pi.zero_apply]) fun q ↦ by
      simpa [w₂] using congrFun (show w₂ = 0 by rw [hα, hα0, zero_smul]) q.succ

private lemma two_mul_pred_le_natDegree_hankelUpdatePoly_add_two {m : ℕ} {r' : Fin m → ℂ}
    {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1))
    {d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m + 1) :
    2 * (d - 1) ≤ (hankelUpdatePoly (fullWeightsC r') lam k d).natDegree + 2 := by
  rcases d with _ | _ | _ | n; · omega
  · omega
  · omega
  change 2 * (n + 3 - 1) ≤ (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).natDegree + 2
  have hrk : fullWeightsC r' k ≠ 0 := ((mem_hankelNonzeroDomain_iff _).mp hp).2.1 k
  suffices h : (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).coeff (2 * n + 4) ≠ 0 ∨
      (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).coeff (2 * n + 3) ≠ 0 ∨
      (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).coeff (2 * n + 2) ≠ 0 by
    rcases h with h1 | h2 | h3 <;> (have := Polynomial.le_natDegree_of_ne_zero ‹_›; omega)
  by_cases hc1 : (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).coeff (2 * n + 4) ≠ 0
  · exact Or.inl hc1
  push Not at hc1
  by_cases hc2 : (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).coeff (2 * n + 3) ≠ 0
  · exact Or.inr (Or.inl hc2)
  push Not at hc2; refine Or.inr (Or.inr ?_); let A := subHankelMat (fullWeightsC r') lam k (n + 3)
  have hadj1 : A.adjugate (Fin.last (n + 2)) (Fin.last (n + 2)) = 0 := by
    have h := coeff_hankelUpdatePoly_top (fullWeightsC r') lam k (n + 1)
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega, hc1] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hrk
  have hadj2 : A.adjugate (Fin.last (n + 2)) ⟨n + 1, by omega⟩ = 0 := by
    have h := coeff_hankelUpdatePoly_subtop (fullWeightsC r') lam k (n + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, hc2] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero two_ne_zero hrk)
  have hsymm := (isSymm_subHankelMat (fullWeightsC r') lam k (n + 3)).adjugate
  by_cases hdet : A.det = 0
  · obtain ⟨c, u, hc_ne, hu_ne, hu_ker, hadj_eq⟩ :=
      subHankelMat_adjugate_rank_one_of_det_eq_zero hp k (by omega) hdm hdet
    have hu_last : u (Fin.last (n + 2)) = 0 := adjugate_last_eq_zero_of_rankOne hc_ne hadj_eq hadj1
    have hu_sub : u ⟨n + 1, by omega⟩ ≠ 0 :=
      ker_subHankelMat_subtwo_ne_zero hp k hdm hu_ne hu_ker hu_last
    rw [coeff_hankelUpdatePoly_subsubtop, hadj_eq, hadj_eq,
      show (⟨n + 2, by omega⟩ : Fin (n + 3)) = Fin.last (n + 2) from rfl, hu_last]
    have hprod : fullWeightsC r' k *
        (c * u ⟨n + 1, by omega⟩ * u ⟨n + 1, by omega⟩ + 2 * (c * 0 * u ⟨n, by omega⟩)) =
        fullWeightsC r' k * c * u ⟨n + 1, by omega⟩ * u ⟨n + 1, by omega⟩ := by ring
    rw [hprod]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hrk hc_ne) hu_sub) hu_sub
  · let w : Fin (n + 3) → ℂ := fun i ↦ A.adjugate i (Fin.last (n + 2))
    have hw_sub : w ⟨n + 1, by omega⟩ = 0 :=
      (hsymm.apply (Fin.last (n + 2)) ⟨n + 1, by omega⟩).trans hadj2
    obtain ⟨hw'_ne, hw'_ker⟩ := adjugate_last_castSucc_ker (d := n + 1) hdet hadj1
    let w' : Fin (n + 2) → ℂ := fun i ↦ w i.castSucc
    have hw_sub3 : w ⟨n, by omega⟩ ≠ 0 :=
      ker_subHankelMat_subtwo_ne_zero hp k (by omega) hw'_ne hw'_ker hw_sub
    let wShift : Fin (n + 3) → ℂ := Fin.cons 0 w'; let γ : ℂ := (A *ᵥ wShift) (Fin.last (n + 2))
    have hAwShift : A *ᵥ wShift =
        A.det • Pi.single ⟨n + 1, by omega⟩ 1 + γ • Pi.single (Fin.last (n + 2)) 1 := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [γ, show (Fin.last (n + 2) : Fin (n + 3)) ≠ ⟨n + 1, by omega⟩ from
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
      · have hlhs : (A *ᵥ wShift) j.castSucc = (A *ᵥ w) j.succ := by
          rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_castSucc]
          rw [show w (Fin.last (n + 2)) = 0 from hadj1, mul_zero, add_zero]
          simp only [wShift, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, w']
          exact Finset.sum_congr rfl fun q _ ↦ by simp [A, add_assoc, add_comm 1 q.1]
        rw [hlhs, mulVec_adjugate_col A _, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), smul_zero, add_zero]
        by_cases hj : j = Fin.last (n + 1)
        · subst hj; rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from Fin.ext (by simp),
            show (Fin.last (n + 1)).castSucc = (⟨n + 1, by omega⟩ : Fin (n + 3)) from
              Fin.ext (by simp), Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))),
            Pi.single_eq_of_ne (fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h)))]
    have hadj_mul := congrArg (fun v ↦ (A.adjugate *ᵥ v) ⟨n + 1, by omega⟩) hAwShift
    have hlhs : (A.adjugate *ᵥ (A *ᵥ wShift)) ⟨n + 1, by omega⟩ = A.det * w ⟨n, by omega⟩ := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]; rfl
    have hrhs : (A.adjugate *ᵥ
        (A.det • Pi.single ⟨n + 1, by omega⟩ 1 + γ • Pi.single (Fin.last (n + 2)) 1))
          ⟨n + 1, by omega⟩ = A.det * A.adjugate ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Matrix.mulVec_single_one, smul_eq_mul]
      change A.det * A.adjugate ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ + γ * w ⟨n + 1, by omega⟩ = _
      rw [hw_sub, mul_zero, add_zero]
    rw [hlhs, hrhs] at hadj_mul
    have hadj_mid : A.adjugate ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ = w ⟨n, by omega⟩ :=
      (mul_left_cancel₀ hdet hadj_mul).symm
    have hadj_13 : A.adjugate ⟨n + 2, by omega⟩ ⟨n, by omega⟩ = w ⟨n, by omega⟩ :=
      hsymm.apply ⟨n, by omega⟩ (Fin.last (n + 2))
    rw [coeff_hankelUpdatePoly_subsubtop]
    change fullWeightsC r' k * (A.adjugate ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ +
      2 * A.adjugate ⟨n + 2, by omega⟩ ⟨n, by omega⟩) ≠ 0
    rw [hadj_mid, hadj_13,
      show w ⟨n, by omega⟩ + 2 * w ⟨n, by omega⟩ = 3 * w ⟨n, by omega⟩ by ring, ← mul_assoc]
    exact mul_ne_zero (mul_ne_zero hrk (by norm_num)) hw_sub3

private lemma natDegree_hankelUpdatePoly_second_diff_le {m : ℕ} {r' : Fin m → ℂ}
    {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1))
    {t : ℕ} (htm : t < m) :
    (hankelUpdatePoly (fullWeightsC r') lam k (t + 2)).natDegree +
        (hankelUpdatePoly (fullWeightsC r') lam k t).natDegree ≤
      2 * (hankelUpdatePoly (fullWeightsC r') lam k (t + 1)).natDegree + 2 := by
  have hrk : fullWeightsC r' k ≠ 0 := ((mem_hankelNonzeroDomain_iff _).mp hp).2.1 k
  rcases t with _ | n
  · simp only [Nat.zero_add, hankelUpdatePoly_zero, hankelUpdatePoly_one, Polynomial.natDegree_one]
    have h2 := natDegree_hankelUpdatePoly_le (fullWeightsC r') lam k 2; omega
  · change (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).natDegree +
        (hankelUpdatePoly (fullWeightsC r') lam k (n + 1)).natDegree ≤
      2 * (hankelUpdatePoly (fullWeightsC r') lam k (n + 2)).natDegree + 2
    have hd_up2 := natDegree_hankelUpdatePoly_le (fullWeightsC r') lam k (n + 3)
    have hd_up0 := natDegree_hankelUpdatePoly_le (fullWeightsC r') lam k (n + 1)
    have hd_low1 :=
      two_mul_pred_le_natDegree_hankelUpdatePoly_add_two hp k (d := n + 2) (by omega) (by omega)
    by_cases hdeg1 : 2 * n + 1 ≤ (hankelUpdatePoly (fullWeightsC r') lam k (n + 2)).natDegree
    · omega
    push Not at hdeg1
    have hc_top : (hankelUpdatePoly (fullWeightsC r') lam k (n + 2)).coeff (2 * n + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc_sub : (hankelUpdatePoly (fullWeightsC r') lam k (n + 2)).coeff (2 * n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let A₁ := subHankelMat (fullWeightsC r') lam k (n + 2)
    have hadj1 : A₁.adjugate (Fin.last (n + 1)) (Fin.last (n + 1)) = 0 := by
      rw [coeff_hankelUpdatePoly_top] at hc_top; exact (mul_eq_zero.mp hc_top).resolve_left hrk
    have hadj2 : A₁.adjugate (Fin.last (n + 1)) ⟨n, by omega⟩ = 0 := by
      rw [coeff_hankelUpdatePoly_subtop] at hc_sub
      exact (mul_eq_zero.mp hc_sub).resolve_left (mul_ne_zero two_ne_zero hrk)
    by_cases hdet1 : A₁.det = 0
    · obtain ⟨c, u, hc_ne, hu_ne, hu_ker, hadj_eq⟩ :=
        subHankelMat_adjugate_rank_one_of_det_eq_zero hp k (by omega) (by omega) hdet1
      have hu_last : u (Fin.last (n + 1)) = 0 :=
        adjugate_last_eq_zero_of_rankOne hc_ne hadj_eq hadj1
      let uExt : Fin (n + 3) → ℂ := Fin.snoc (α := fun _ ↦ ℂ) u 0
      have huExt_ne : uExt ≠ 0 := fun h0 ↦
        hu_ne (funext fun i ↦ by simpa [uExt] using congrFun h0 i.castSucc)
      have huExt_t : uExt ⟨n + 1, by omega⟩ = 0 := by
        rw [show (⟨n + 1, by omega⟩ : Fin (n + 3)) = (Fin.last (n + 1)).castSucc from
          Fin.ext (by simp)]; simp [uExt, hu_last]
      have huExt_t1 : uExt (Fin.last (n + 2)) = 0 := Fin.snoc_last _ _
      let A₂ := subHankelMat (fullWeightsC r') lam k (n + 3)
      let α : ℂ := (A₂ *ᵥ uExt) (Fin.last (n + 2))
      have hA₂_uExt : A₂ *ᵥ uExt = α • Pi.single (Fin.last (n + 2)) 1 := by
        ext i; refine Fin.lastCases (by simp [α]) (fun j ↦ ?_) i
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), smul_zero,
          ← mulVec_subHankelMat_castSucc _ _ _ huExt_t1,
          show (fun q : Fin (n + 2) ↦ uExt q.castSucc) = u from
            funext fun q ↦ Fin.snoc_castSucc _ _ _, hu_ker, Pi.zero_apply]
      have hdeg2_le : (hankelUpdatePoly (fullWeightsC r') lam k (n + 3)).natDegree ≤ 2 * n + 2 := by
        by_cases hdet2 : A₂.det = 0
        · obtain ⟨c', v, _, hv_ne, hv_ker, hadj2_eq⟩ :=
            subHankelMat_adjugate_rank_one_of_det_eq_zero hp k (by omega) (by omega) hdet2
          have hv_last : v (Fin.last (n + 2)) = 0 := by
            by_cases hα0 : α = 0
            · rw [hα0, zero_smul] at hA₂_uExt
              obtain ⟨β, hβ⟩ :=
                subHankelMat_corank_le_one hp k (by omega) (by omega) hv_ker hA₂_uExt hv_ne
              have hv_eq := congrFun hβ (Fin.last (n + 2))
              rw [huExt_t1, Pi.smul_apply, smul_eq_mul] at hv_eq
              exact (mul_eq_zero.mp hv_eq.symm).resolve_left fun h ↦
                huExt_ne (by rw [h, zero_smul] at hβ; exact hβ)
            · have hdot : (A₂ *ᵥ uExt) ⬝ᵥ v = 0 := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  isSymm_subHankelMat (fullWeightsC r') lam k (n + 3), hv_ker, zero_dotProduct]
              rw [hA₂_uExt, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hdot
              exact (mul_eq_zero.mp hdot).resolve_left hα0
          exact natDegree_hankelUpdatePoly_le_of_adjugate_zero_pair _ lam k c' hadj2_eq hv_last
        · have hmul := congrArg (A₂.adjugate *ᵥ ·) hA₂_uExt
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_smul, Matrix.mulVec_single_one] at hmul
          have hα_ne : α ≠ 0 := fun hα0 ↦ by
            rw [hα0, zero_smul] at hmul; obtain ⟨i, hi⟩ := Function.ne_iff.mp huExt_ne
            have h := congrFun hmul i; rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
            exact hdet2 ((mul_eq_zero.mp h).resolve_right hi)
          have h1 := congrFun hmul (Fin.last (n + 2)); have h2 := congrFun hmul ⟨n + 1, by omega⟩
          simp only [Pi.smul_apply, huExt_t1, huExt_t, smul_eq_mul, mul_zero,
            Matrix.col_apply] at h1 h2
          dsimp only [A₂] at h1 h2
          have hsymm2 := (isSymm_subHankelMat (fullWeightsC r') lam k (n + 3)).adjugate
          exact natDegree_hankelUpdatePoly_le_of_adjugate_zero (d := n + 1) _ lam k
            ((mul_eq_zero.mp h1.symm).resolve_left hα_ne)
            ((hsymm2.apply ⟨n + 1, by omega⟩ (Fin.last (n + 2))).trans
              ((mul_eq_zero.mp h2.symm).resolve_left hα_ne))
      omega
    · let w : Fin (n + 2) → ℂ := fun i ↦ A₁.adjugate i (Fin.last (n + 1))
      have hw_ne : w ≠ 0 := adjugate_col_ne_zero hdet1 _
      have hw_sub : w ⟨n, by omega⟩ = 0 :=
        ((isSymm_subHankelMat (fullWeightsC r') lam k (n + 2)).adjugate.apply
          (Fin.last (n + 1)) ⟨n, by omega⟩).trans hadj2
      rcases n with _ | m'
      · exact (hw_ne (funext fun i ↦ by fin_cases i <;> assumption)).elim
      · change (hankelUpdatePoly (fullWeightsC r') lam k (m' + 4)).natDegree +
            (hankelUpdatePoly (fullWeightsC r') lam k (m' + 2)).natDegree ≤
          2 * (hankelUpdatePoly (fullWeightsC r') lam k (m' + 3)).natDegree + 2
        have hd_up4 := natDegree_hankelUpdatePoly_le (fullWeightsC r') lam k (m' + 4)
        have hd_low3 := two_mul_pred_le_natDegree_hankelUpdatePoly_add_two hp k
          (d := m' + 3) (by omega) (by omega)
        have hdeg3 : (hankelUpdatePoly (fullWeightsC r') lam k (m' + 3)).natDegree < 2 * m' + 3 :=
          by rw [← show m' + 1 + 2 = m' + 3 by omega]; omega
        obtain ⟨hw'_ne, hw'_ker⟩ := adjugate_last_castSucc_ker (d := m' + 1) hdet1 hadj1
        have hdet0 := det_eq_zero_of_mulVec_eq_zero hw'_ne hw'_ker
        obtain ⟨c₀, v, _, hv_ne, hv_ker, hadj0_eq⟩ :=
          subHankelMat_adjugate_rank_one_of_det_eq_zero hp k (by omega) (by omega) hdet0
        obtain ⟨β, hβ⟩ :=
          subHankelMat_corank_le_one hp k (by omega) (by omega) hv_ker hw'_ker hv_ne
        have hβ_ne : β ≠ 0 := fun h ↦ by rw [h, zero_smul] at hβ; exact hw'_ne hβ
        have hv_last : v (Fin.last (m' + 1)) = 0 := by
          have h := congrFun hβ (Fin.last (m' + 1))
          change w ⟨m' + 1, by omega⟩ = β * v (Fin.last (m' + 1)) at h
          rw [hw_sub] at h; exact (mul_eq_zero.mp h.symm).resolve_left hβ_ne
        have hdeg0_le : (hankelUpdatePoly (fullWeightsC r') lam k (m' + 2)).natDegree ≤ 2 * m' :=
          natDegree_hankelUpdatePoly_le_of_adjugate_zero_pair _ lam k c₀ hadj0_eq hv_last
        omega

/-! ### Bordered Hankel Cramer polynomials and degree bounds -/

private def subBorderedMat {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ) (q : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  (subHankelMat r lam k d).updateCol q (fun i ↦ subMoment r lam k (i.1 + d))

private noncomputable def borderedUpdatePolyMat {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ)
    (q : Fin d) : Matrix (Fin d) (Fin d) ℂ[X] :=
  (hankelUpdatePolyMat r lam k d).updateCol q fun i ↦
    Polynomial.C (subMoment r lam k (i.1 + d)) + Polynomial.C (r k) * Polynomial.X ^ (i.1 + d)

private noncomputable def borderedUpdatePoly {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ)
    (q : Fin d) : ℂ[X] := (borderedUpdatePolyMat r lam k d q).det

private lemma eval_borderedUpdatePoly {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ)
    (q : Fin d) (z : ℂ) : (borderedUpdatePoly r lam k d q).eval z =
      (hankelMat (Function.update lam k z) r d).cramer
        (fun i : Fin d ↦ complexMoment (Function.update lam k z) r (i.1 + d)) q := by
  rw [borderedUpdatePoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, Matrix.cramer_apply]
  congr 1; ext i p; by_cases hp : p = q <;>
    simp [borderedUpdatePolyMat, hankelUpdatePolyMat, hp, complexMoment_update]

private lemma adjugate_updateCol_row_self {R : Type*} [CommRing R] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (q i : Fin d) (v : Fin d → R) :
    (A.updateCol q v).adjugate q i = A.adjugate q i := by
  have htr : ∀ w : Fin d → R, (A.updateCol q w)ᵀ = Aᵀ.updateRow q w := fun w ↦ by
    ext x y; by_cases hx : x = q <;> simp [hx]
  change ((A.updateCol q v).adjugate)ᵀ i q = (A.adjugate)ᵀ i q
  rw [Matrix.adjugate_transpose, Matrix.adjugate_transpose, Matrix.adjugate_apply, htr,
    Matrix.updateRow_idem, ← Matrix.adjugate_apply]

private lemma borderedUpdatePoly_eq_sum {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ)
    (q : Fin d) : borderedUpdatePoly r lam k d q = Polynomial.C (subBorderedMat r lam k d q).det +
      ∑ i : Fin d, ∑ p : Fin d, Polynomial.C (r k * (subBorderedMat r lam k d q).adjugate p i) *
        Polynomial.X ^ (i.1 + if p = q then d else p.1) := by
  let B := subBorderedMat r lam k d q
  let w : Fin d → ℂ[X] := fun p ↦ Polynomial.X ^ (if p = q then d else p.1)
  have hmat : borderedUpdatePolyMat r lam k d q = Polynomial.C.mapMatrix B +
      Matrix.of fun i p ↦ (Polynomial.C (r k) * Polynomial.X ^ i.1) * w p := by
    ext i p; by_cases hp : p = q <;>
      simp [borderedUpdatePolyMat, hankelUpdatePolyMat, B, subBorderedMat, w, hp, pow_add,
        mul_assoc]
  rw [borderedUpdatePoly, hmat, det_add_rankOne, ← RingHom.map_det]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have hadj : (Polynomial.C.mapMatrix B).adjugate p i = Polynomial.C (B.adjugate p i) := by
    rw [← RingHom.map_adjugate]; rfl
  rw [hadj]; dsimp [w]; rw [pow_add, map_mul]; ring

private lemma coeff_borderedUpdatePoly_of_pos {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) (d : ℕ)
    (q : Fin d) {s : ℕ} (hs : 1 ≤ s) : (borderedUpdatePoly r lam k d q).coeff s =
      ∑ i : Fin d, ∑ p : Fin d, if i.1 + (if p = q then d else p.1) = s then
        r k * (subBorderedMat r lam k d q).adjugate p i else 0 := by
  rw [borderedUpdatePoly_eq_sum, ← Polynomial.lcoeff_apply, map_add, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_of_ne_zero (by omega), zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases heq : i.1 + (if p = q then d else p.1) = s <;> simp [heq, Ne.symm]

private lemma natDegree_borderedUpdatePoly_le {n : ℕ} (r lam : Fin n → ℂ) (k : Fin n) {d : ℕ}
    (hd : 1 ≤ d) (q : Fin d) : (borderedUpdatePoly r lam k d q).natDegree ≤ 2 * d - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs ↦ ?_
  rw [coeff_borderedUpdatePoly_of_pos r lam k d q (by omega)]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
  have hle : i.1 + (if p = q then d else p.1) ≤ 2 * d - 1 := by split_ifs <;> omega
  simp [show i.1 + (if p = q then d else p.1) ≠ s by omega]

private lemma coeff_borderedUpdatePoly_last {n d : ℕ} (r lam : Fin n → ℂ) (k : Fin n)
    {i₀ : Fin (d + 2)} (hi₀ : d ≤ i₀.1) :
    (borderedUpdatePoly r lam k (d + 2) ⟨d + 1, by omega⟩).coeff (i₀.1 + d + 2) =
      r k * (subHankelMat r lam k (d + 2)).adjugate ⟨d + 1, by omega⟩ i₀ := by
  rw [coeff_borderedUpdatePoly_of_pos _ _ _ _ _ (by omega), sum_prod_ite_single
    (fun i p : Fin (d + 2) ↦ i.1 + (if p = ⟨d + 1, by omega⟩ then d + 2 else p.1) = i₀.1 + d + 2)
    _ i₀ ⟨d + 1, by omega⟩]
  · rw [subBorderedMat, adjugate_updateCol_row_self]
  · intro i p; by_cases hpq : p = ⟨d + 1, by omega⟩
    · subst hpq; simp [Fin.ext_iff]; omega
    · have hp_ne : p.1 ≠ d + 1 := fun h ↦ hpq (Fin.ext h); simp [hpq]; omega

private lemma natDegree_borderedUpdatePoly_last_le {m : ℕ} {r' : Fin m → ℂ}
    {lam : Fin (m + 1) → ℂ} (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1))
    {d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m + 1) :
    (borderedUpdatePoly (fullWeightsC r') lam k d ⟨d - 1, by omega⟩).natDegree ≤
      (hankelUpdatePoly (fullWeightsC r') lam k d).natDegree + 1 := by
  rcases d with _ | _ | n; · omega
  · change (borderedUpdatePoly (fullWeightsC r') lam k 1 ⟨0, by omega⟩).natDegree ≤
        (hankelUpdatePoly (fullWeightsC r') lam k 1).natDegree + 1
    have hup :=
      natDegree_borderedUpdatePoly_le (fullWeightsC r') lam k (d := 1) le_rfl ⟨0, by omega⟩
    rw [hankelUpdatePoly_one, Polynomial.natDegree_one]; omega
  · change (borderedUpdatePoly (fullWeightsC r') lam k (n + 2) ⟨n + 1, by omega⟩).natDegree ≤
        (hankelUpdatePoly (fullWeightsC r') lam k (n + 2)).natDegree + 1
    have hup := natDegree_borderedUpdatePoly_le (fullWeightsC r') lam k (d := n + 2) (by omega)
      ⟨n + 1, by omega⟩
    have hlow :=
      two_mul_pred_le_natDegree_hankelUpdatePoly_add_two hp k (d := n + 2) (by omega) hdm
    have htop_coeff := coeff_borderedUpdatePoly_last (fullWeightsC r') lam k
      (i₀ := (⟨n + 1, by omega⟩ : Fin (n + 2))) (by dsimp; omega)
    have hsub_coeff := coeff_borderedUpdatePoly_last (fullWeightsC r') lam k
      (i₀ := (⟨n, by omega⟩ : Fin (n + 2))) le_rfl
    simp only [show (⟨n + 1, by omega⟩ : Fin (n + 2)).1 + n + 2 = 2 * n + 3 by dsimp; omega,
      show (⟨n, by omega⟩ : Fin (n + 2)).1 + n + 2 = 2 * n + 2 by dsimp; omega]
      at htop_coeff hsub_coeff
    by_cases hdeg_top : 2 * n + 2 ≤ (hankelUpdatePoly (fullWeightsC r') lam k (n + 2)).natDegree
    · omega
    push Not at hdeg_top
    have hc1 := Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_top
    rw [coeff_hankelUpdatePoly_top] at hc1
    have hb1 : (borderedUpdatePoly (fullWeightsC r') lam k (n + 2) ⟨n + 1, by omega⟩).coeff
        (2 * n + 3) = 0 := htop_coeff.trans hc1
    by_cases hdeg_sub : 2 * n + 1 ≤ (hankelUpdatePoly (fullWeightsC r') lam k (n + 2)).natDegree
    · have hb_le := natDegree_le_of_top_one (N := 2 * n + 2) (by omega) hb1; omega
    · push Not at hdeg_sub
      have hc2 := Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_sub
      rw [coeff_hankelUpdatePoly_subtop, mul_assoc] at hc2
      have hb2 : (borderedUpdatePoly (fullWeightsC r') lam k (n + 2) ⟨n + 1, by omega⟩).coeff
          (2 * n + 2) = 0 := hsub_coeff.trans ((mul_eq_zero.mp hc2).resolve_left two_ne_zero)
      have hb_le := natDegree_le_of_top_two (N := 2 * n + 1) (by omega) hb1 hb2; omega

/-! ### Universal `O(z^2)`, `O(z)`, and `O(z^j)` single-eigenvalue asymptotics -/

private lemma isBigO_eval_div_pow_cobounded {P Q : ℂ[X]} (hQ : Q ≠ 0) {k : ℕ}
    (hdeg : P.natDegree ≤ Q.natDegree + k) :
    (fun z : ℂ ↦ P.eval z / Q.eval z) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ k) := by
  have hle : P.degree ≤ (Q * Polynomial.X ^ k).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hQ, Polynomial.degree_X_pow]
    exact le_trans Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
  obtain ⟨c, hc⟩ := (Polynomial.isBigO_cobounded_of_degree_le hle).bound
  refine IsBigO.of_bound c ?_
  filter_upwards [hc, eventually_eval_ne_zero_cobounded hQ] with z hz hQz
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul,
    norm_div] at hz ⊢
  rw [div_le_iff₀ (norm_pos_iff.mpr hQz)]; linarith

private lemma isBigO_eval_div_inv_cobounded {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hdeg : P.natDegree + 1 ≤ Q.natDegree) :
    (fun z : ℂ ↦ P.eval z / Q.eval z) =O[cobounded ℂ] (fun z : ℂ ↦ z⁻¹) := by
  have hle : (P * Polynomial.X).degree ≤ Q.degree := by
    by_cases hP : P = 0; · simp [hP]
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hP, Polynomial.degree_X,
      Polynomial.degree_eq_natDegree hQ]; exact_mod_cast hdeg
  obtain ⟨c, hc⟩ := (Polynomial.isBigO_cobounded_of_degree_le hle).bound
  refine IsBigO.of_bound c ?_
  filter_upwards [hc, eventually_eval_ne_zero_cobounded hQ,
    eventually_cobounded_le_norm (E := ℂ) 1] with z hz hQz hz1
  simp only [Polynomial.eval_mul, Polynomial.eval_X, norm_mul, norm_div, norm_inv] at hz ⊢
  rw [div_le_iff₀ (norm_pos_iff.mpr hQz), mul_right_comm, le_mul_inv_iff₀ (by linarith)]; linarith

private lemma hankelDet_succ_eq_mul_prod_lanczosB {m : ℕ} {r' : Fin m → ℂ}
    {lam' : Fin (m + 1) → ℂ} (hp : (r', lam') ∈ hankelNonzeroDomain m) {d : ℕ} (hd : d ≤ m) :
    hankelDet lam' (fullWeightsC r') (d + 1) = hankelDet lam' (fullWeightsC r') d *
      ∏ s : Fin d, lanczosB (fullWeightsC r') lam' s.1 := by
  obtain ⟨_, _, R, hR_can, hR0, hT⟩ := reconstructTridiag_spec hp
  have h1 := hankelDet_first_row_eq_prod_subdiag hR_can hT (k := d + 1) (by omega)
  have h2 := hankelDet_first_row_eq_prod_subdiag hR_can hT (k := d) (by omega)
  rw [hR0] at h1 h2; rw [h1, h2, Fin.prod_univ_castSucc]; congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hs := s.2; rw [reconstructTridiag_snd_apply]; congr 1; dsimp at hs ⊢; omega

/-- Universal `O(z^2)` single-eigenvalue growth bound for every subdiagonal Lanczos coefficient
`lanczosB (fullWeightsC r') (Function.update lam k z) t` (`t < m`) on `hankelNonzeroDomain m`. -/
theorem lanczosB_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) {t : ℕ} (htm : t < m) :
    (fun z : ℂ ↦ lanczosB (fullWeightsC r') (Function.update lam k z) t) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ 2) := by
  let r := fullWeightsC r'
  let P := hankelUpdatePoly r lam k (t + 2) * hankelUpdatePoly r lam k t
  let Q := hankelUpdatePoly r lam k (t + 1) ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 (hankelUpdatePoly_ne_zero hp k (by omega))
  have hdeg : P.natDegree ≤ Q.natDegree + 2 := by
    have hP_le := Polynomial.natDegree_mul_le (p := hankelUpdatePoly r lam k (t + 2))
      (q := hankelUpdatePoly r lam k t)
    have hQ_eq : Q.natDegree = 2 * (hankelUpdatePoly r lam k (t + 1)).natDegree :=
      Polynomial.natDegree_pow _ 2
    have hdiff := natDegree_hankelUpdatePoly_second_diff_le hp k htm
    dsimp only [P, r] at hP_le hQ_eq ⊢; omega
  refine (isBigO_eval_div_pow_cobounded hQ hdeg).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_hankelNonzeroDomain_update hp k] with z hz
  obtain ⟨_, _, hhankel⟩ := (mem_hankelNonzeroDomain_iff _).mp hz
  have hH1_ne : hankelDet (Function.update lam k z) r (t + 1) ≠ 0 := hhankel ⟨t, by omega⟩
  have hs1 := hankelDet_succ_eq_mul_prod_lanczosB hz (d := t) (by omega)
  have hs2 := hankelDet_succ_eq_mul_prod_lanczosB hz (d := t + 1) (by omega)
  rw [Fin.prod_univ_castSucc] at hs2; simp only [Fin.val_castSucc, Fin.val_last] at hs2
  have hrel : hankelDet (Function.update lam k z) r (t + 2) *
      hankelDet (Function.update lam k z) r t =
      hankelDet (Function.update lam k z) r (t + 1) ^ 2 *
        lanczosB r (Function.update lam k z) t := by
    dsimp only [r] at hs1 hs2 ⊢; rw [hs2]
    linear_combination -hankelDet (Function.update lam k z) (fullWeightsC r') (t + 1) *
      lanczosB (fullWeightsC r') (Function.update lam k z) t * hs1
  simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_pow, eval_hankelUpdatePoly]
  rw [hrel, mul_div_cancel_left₀ _ (pow_ne_zero 2 hH1_ne)]

private lemma conj_diagonal_pow_apply {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : IsUnit R.det)
    (lam : Fin n → ℂ) (p : ℕ) :
    (R * Matrix.diagonal lam * R⁻¹) ^ p = R * Matrix.diagonal (fun s ↦ lam s ^ p) * R⁻¹ := by
  induction p with
  | zero => simp [Matrix.mul_nonsing_inv _ hR]
  | succ p ih =>
    rw [pow_succ, ih]
    have hmid : (R * Matrix.diagonal (fun s ↦ lam s ^ p) * R⁻¹) * (R * Matrix.diagonal lam * R⁻¹) =
        R * (Matrix.diagonal (fun s ↦ lam s ^ p) * (R⁻¹ * R) * Matrix.diagonal lam) * R⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp_rw [pow_succ]

private lemma hankelDet_mul_leadingCharpoly_coeff {m : ℕ} {r' : Fin m → ℂ}
    {lam' : Fin (m + 1) → ℂ} (hp : (r', lam') ∈ hankelNonzeroDomain m) {d : ℕ} (hd : d ≤ m)
    (q : Fin d) : hankelDet lam' (fullWeightsC r') d *
      (leadingCharpoly (reconstructTridiag r' lam').1 (reconstructTridiag r' lam').2
        (fun _ ↦ 1) d (by omega)).coeff q.1 =
      -(hankelMat lam' (fullWeightsC r') d).cramer
        (fun i : Fin d ↦ complexMoment lam' (fullWeightsC r') (i.1 + d)) q := by
  let r := fullWeightsC r'
  let a := (reconstructTridiag r' lam').1; let b := (reconstructTridiag r' lam').2
  let χ := leadingCharpoly a b (fun _ ↦ 1) d (by omega)
  obtain ⟨_, _, R, hR_can, hR0, hT⟩ := reconstructTridiag_spec hp
  have horth : ∀ i : Fin d, ∑ s : Fin (m + 1), r s * lam' s ^ i.1 * χ.eval (lam' s) = 0 :=
    fun i ↦ by
      have hv := vecMul_single_zero_pow_eq_zero a b (fun _ ↦ 1) (j := i.1) (k := ⟨d, by omega⟩) i.2
      rw [← tridiagMat_def, hT, conj_diagonal_pow_apply hR_can.1, Matrix.vecMul_apply_eq_sum,
        Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        Pi.single_eq_same, one_mul, Matrix.mul_apply] at hv
      have hmul : (∏ t : Fin d, b ⟨m - 1 - t.1, by omega⟩) *
          (∑ s : Fin (m + 1), (R * Matrix.diagonal (fun u ↦ lam' u ^ i.1)) 0 s *
            R⁻¹ s ⟨d, by omega⟩) = 0 := by rw [hv, mul_zero]
      rw [Finset.mul_sum] at hmul; rw [← hmul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcol := subdiagProd_mul_inv_eigenbasis_apply_eq_leadingCharpoly hR_can hT ⟨d, by omega⟩ s
      have hrow : (R * Matrix.diagonal (fun u ↦ lam' u ^ i.1)) 0 s = r s * lam' s ^ i.1 := by
        rw [Matrix.mul_diagonal, hR0]
      dsimp [χ]; rw [hrow, ← hcol]; ring
  have hsys : hankelMat lam' r d *ᵥ (fun p : Fin d ↦ χ.coeff p.1) =
      -(fun i : Fin d ↦ complexMoment lam' r (i.1 + d)) := by
    ext i; have hi := horth i
    have heval : ∀ s : Fin (m + 1),
        χ.eval (lam' s) = (∑ p : Fin d, χ.coeff p.1 * lam' s ^ p.1) + lam' s ^ d := fun s ↦
      eval_monic_eq_sum (leadingCharpoly_natDegree a b (fun _ ↦ 1) d (by omega))
        (leadingCharpoly_monic a b (fun _ ↦ 1) d (by omega)) (lam' s)
    simp_rw [heval, mul_add, Finset.sum_add_distrib] at hi
    have h1 : (∑ s : Fin (m + 1), r s * lam' s ^ i.1 * ∑ p : Fin d, χ.coeff p.1 * lam' s ^ p.1) =
        (hankelMat lam' r d *ᵥ fun p : Fin d ↦ χ.coeff p.1) i := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hankelMat_apply, complexMoment_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_add]; ring
    have h2 : (∑ s : Fin (m + 1), r s * lam' s ^ i.1 * lam' s ^ d) =
        complexMoment lam' r (i.1 + d) := by
      rw [complexMoment_def]; exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_add]; ring
    rw [h1, h2] at hi; exact eq_neg_of_add_eq_zero_left hi
  have hadj := congrFun (congrArg ((hankelMat lam' r d).adjugate *ᵥ ·) hsys) q
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_neg, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, ← hankelDet_def] at hadj

private lemma isBigO_update_apply {n : ℕ} (lam : Fin n → ℂ) (k s : Fin n) :
    (fun z : ℂ ↦ Function.update lam k z s) =O[cobounded ℂ] (fun z : ℂ ↦ z) := by
  by_cases hsk : s = k
  · subst hsk; simp_rw [Function.update_self]; exact isBigO_refl _ _
  · simp_rw [Function.update_of_ne hsk]; refine IsBigO.of_bound ‖lam s‖ ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    nlinarith [norm_nonneg (lam s)]

private lemma sum_lanczosA_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) {d : ℕ} (hd : d ≤ m + 1) :
    (fun z : ℂ ↦ ∑ i : Fin d, lanczosA (fullWeightsC r') (Function.update lam k z) i.1)
      =O[cobounded ℂ] (fun z : ℂ ↦ z) := by
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact isBigO_zero _ _
  · by_cases hdm : d ≤ m
    · let r := fullWeightsC r'
      let P := borderedUpdatePoly r lam k d ⟨d - 1, by omega⟩; let Q := hankelUpdatePoly r lam k d
      have hQ : Q ≠ 0 := hankelUpdatePoly_ne_zero hp k (by omega)
      refine (isBigO_eval_div_pow_cobounded hQ
        (natDegree_borderedUpdatePoly_last_le hp k hd_pos (by omega))).congr' ?_
        (Eventually.of_forall fun z ↦ pow_one z)
      filter_upwards [eventually_mem_hankelNonzeroDomain_update hp k] with z hz
      obtain ⟨_, _, hhankel⟩ := (mem_hankelNonzeroDomain_iff _).mp hz
      let lam' := Function.update lam k z
      have hHd_ne : hankelDet lam' r d ≠ 0 := by
        simpa [r, lam', Nat.sub_add_cancel hd_pos] using hhankel ⟨d - 1, by omega⟩
      have hcramer := hankelDet_mul_leadingCharpoly_coeff hz hdm ⟨d - 1, by omega⟩
      have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      let M := leadingPrincipalSubmat
        (genTridiagMat (reconstructTridiag r' lam').1 (reconstructTridiag r' lam').2 (fun _ ↦ 1))
        d (by omega)
      have htr1 : M.trace = -(leadingCharpoly (reconstructTridiag r' lam').1
          (reconstructTridiag r' lam').2 (fun _ ↦ 1) d (by omega)).coeff (d - 1) := by
        simpa [M, leadingCharpoly_def, Fintype.card_fin] using Matrix.trace_eq_neg_charpoly_coeff M
      have htr2 : M.trace = ∑ i : Fin d, lanczosA r lam' i.1 := by
        rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [M, leadingPrincipalSubmat_apply, genTridiagMat_diag, Matrix.diag_apply,
          reconstructTridiag_fst_apply]; congr 1; simp [Fin.val_rev]; omega
      have hmul : hankelDet lam' r d * (∑ i : Fin d, lanczosA r lam' i.1) = P.eval z := by
        rw [← htr2, htr1, mul_neg, hcramer, neg_neg, eval_borderedUpdatePoly]
      simp only [Q, eval_hankelUpdatePoly]
      exact hmul ▸ mul_div_cancel_left₀ (∑ i : Fin d, lanczosA r lam' i.1) hHd_ne
    · obtain rfl : d = m + 1 := by omega
      refine (IsBigO.sum (s := (Finset.univ : Finset (Fin (m + 1))))
        fun s _ ↦ isBigO_update_apply lam k s).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_mem_hankelNonzeroDomain_update hp k] with z hz
      rw [Finset.sum_apply]; let lam' := Function.update lam k z
      obtain ⟨_, _, R, hR_can, _, hT⟩ := reconstructTridiag_spec hz
      have htr1 : (tridiagMat (reconstructTridiag r' lam').1 (reconstructTridiag r' lam').2).trace =
          ∑ s : Fin (m + 1), lam' s := by
        rw [hT, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_can.1,
          Matrix.one_mul, Matrix.trace_diagonal]
      have htr2 : (tridiagMat (reconstructTridiag r' lam').1 (reconstructTridiag r' lam').2).trace =
          ∑ i : Fin (m + 1), lanczosA (fullWeightsC r') lam' i.1 := by
        rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, tridiagMat_diag, reconstructTridiag_fst_apply]
        congr 1; simp [Fin.val_rev]; omega
      exact htr1.symm.trans htr2

/-- Universal `O(z)` single-eigenvalue growth bound for every diagonal Lanczos coefficient
`lanczosA (fullWeightsC r') (Function.update lam k z) t` (`t ≤ m`) on `hankelNonzeroDomain m`. -/
theorem lanczosA_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) {t : ℕ} (htm : t ≤ m) :
    (fun z : ℂ ↦ lanczosA (fullWeightsC r') (Function.update lam k z) t) =O[cobounded ℂ]
      (fun z : ℂ ↦ z) := by
  refine ((sum_lanczosA_update_isBigO hp k (d := t + 1) (by omega)).sub
    (sum_lanczosA_update_isBigO hp k (d := t) (by omega))).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun z ↦ by dsimp only; rw [Fin.sum_univ_castSucc]; simp

/-- Universal `O(z^j)` single-eigenvalue growth bound for the `j`-th right Lanczos row vector
`lanczosRow` (`j ≤ m`) on `hankelNonzeroDomain m`. -/
theorem lanczosRow_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) {j : ℕ} (hjm : j ≤ m)
    (s : Fin (m + 1)) :
    (fun z : ℂ ↦ lanczosRow (fullWeightsC r') (Function.update lam k z) j s) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | n
    · simp only [lanczosRow_zero, pow_zero]; exact isBigO_const_const _ one_ne_zero _
    · simp only [Nat.zero_add, lanczosRow_one, pow_one]
      have h1 := (isBigO_const_const (fullWeightsC r' s) one_ne_zero _).mul
        (isBigO_update_apply lam k s)
      have h2 := (lanczosA_update_isBigO hp k (t := 0) (by omega)).mul
        (isBigO_const_const (fullWeightsC r' s) one_ne_zero _)
      simp only [one_mul, mul_one] at h1 h2; exact h1.sub h2
    · simp_rw [lanczosRow_succ_succ]
      have ih1 := ih (n + 1) (Nat.lt_succ_self _) (by omega); have ih0 := ih n (by omega) (by omega)
      exact (((ih1.mul (isBigO_update_apply lam k s)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun z ↦ by ring)).sub
        (((lanczosA_update_isBigO hp k (by omega)).mul ih1).congr' EventuallyEq.rfl
          (Eventually.of_forall fun z ↦ by ring))).sub
        (((lanczosB_update_isBigO hp k (t := n) (by omega)).mul ih0).congr' EventuallyEq.rfl
          (Eventually.of_forall fun z ↦ by ring))

/-- Coordinatewise `O(z)` growth of the reconstructed tridiagonal diagonal `(reconstructTridiag r'
(Function.update lam k z)).1` along `Bornology.cobounded ℂ` on `hankelNonzeroDomain m`. -/
theorem reconstructTridiag_fst_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k i : Fin (m + 1)) :
    (fun z : ℂ ↦ (reconstructTridiag r' (Function.update lam k z)).1 i) =O[cobounded ℂ]
      (fun z : ℂ ↦ z) := by
  simp_rw [reconstructTridiag_fst_apply]; exact lanczosA_update_isBigO hp k (by omega)

/-- Coordinatewise `O(z^2)` growth of the reconstructed tridiagonal subdiagonal
`(reconstructTridiag r' (Function.update lam k z)).2` along `Bornology.cobounded ℂ` on
`hankelNonzeroDomain m`. -/
theorem reconstructTridiag_snd_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) (j : Fin m) :
    (fun z : ℂ ↦ (reconstructTridiag r' (Function.update lam k z)).2 j) =O[cobounded ℂ]
      (fun z : ℂ ↦ z ^ 2) := by
  simp_rw [reconstructTridiag_snd_apply]; exact lanczosB_update_isBigO hp k (by omega)

private lemma isBigO_norm_sq_of_isBigO_id {f : ℂ → ℂ}
    (hf : f =O[cobounded ℂ] (fun z : ℂ ↦ z)) :
    (fun z : ℂ ↦ ‖f z‖ ^ 2) =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ 4) := by
  have h2 : (fun z : ℂ ↦ ‖f z‖ ^ 2) =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ 2) := hf.norm_norm.pow 2
  refine h2.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
  have h1 : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  calc
    ‖z‖ ^ 2 = ‖z‖ ^ 2 * 1 := (mul_one _).symm
    _ ≤ ‖z‖ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = ‖z‖ ^ 4 := by ring

/-- Universal `O(‖z‖^4)` single-eigenvalue growth bound for `specExponent` along
`Bornology.cobounded ℂ` (`\label{order}`). -/
theorem specExponent_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) :
    (fun z : ℂ ↦ specExponent m r' (Function.update lam k z)) =O[Bornology.cobounded ℂ]
      (fun z : ℂ ↦ ‖z‖ ^ 4) := by
  simp_rw [specExponent_def]
  have ha : (fun z : ℂ ↦ ∑ i : Fin (m + 1),
      ‖(reconstructTridiag r' (Function.update lam k z)).1 i‖ ^ 2) =O[cobounded ℂ]
      (fun z : ℂ ↦ ‖z‖ ^ 4) :=
    (IsBigO.sum (s := (Finset.univ : Finset (Fin (m + 1)))) fun i _ ↦
      isBigO_norm_sq_of_isBigO_id (reconstructTridiag_fst_update_isBigO hp k i)).congr'
      (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _) EventuallyEq.rfl
  have hb : (fun z : ℂ ↦ ∑ j : Fin m,
      ‖(reconstructTridiag r' (Function.update lam k z)).2 j‖ ^ 2) =O[cobounded ℂ]
      (fun z : ℂ ↦ ‖z‖ ^ 4) :=
    (IsBigO.sum (s := (Finset.univ : Finset (Fin m))) fun j _ ↦
      ((reconstructTridiag_snd_update_isBigO hp k j).norm_norm.pow 2).congr'
        EventuallyEq.rfl (Eventually.of_forall fun z ↦ by dsimp only; rw [norm_pow]; ring)).congr'
      (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _) EventuallyEq.rfl
  have hl : (fun z : ℂ ↦ ∑ i : Fin (m + 1), ‖Function.update lam k z i‖ ^ 2) =O[cobounded ℂ]
      (fun z : ℂ ↦ ‖z‖ ^ 4) :=
    (IsBigO.sum (s := (Finset.univ : Finset (Fin (m + 1)))) fun i _ ↦
      isBigO_norm_sq_of_isBigO_id (isBigO_update_apply lam k i)).congr'
      (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _) EventuallyEq.rfl
  exact ((ha.add hb).sub hl).const_mul_left (1 / 2 : ℝ)

/-! ### Left-eigenvector `O(z⁻¹)` bounds and the `m = 2, j = 2` counterexample -/

private lemma hankelDet_succ_mul_lanczosCol {m : ℕ} {r' : Fin m → ℂ} {lam' : Fin (m + 1) → ℂ}
    (hp : (r', lam') ∈ hankelNonzeroDomain m) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (∀ s : Fin (m + 1),
      hankelDet lam' (fullWeightsC r') (j + 1) * lanczosCol (fullWeightsC r') lam' j s =
        hankelDet lam' (fullWeightsC r') j *
          (leadingCharpoly (reconstructTridiag r' lam').1 (reconstructTridiag r' lam').2
            (fun _ ↦ 1) j (by omega)).eval (lam' s)) ∧
    (∑ s : Fin (m + 1), fullWeightsC r' s * lanczosCol (fullWeightsC r') lam' j s = 0) := by
  let r := fullWeightsC r'
  let a := (reconstructTridiag r' lam').1; let b := (reconstructTridiag r' lam').2
  obtain ⟨hb_all, _, R, hR_can, hR0, hT⟩ := reconstructTridiag_spec hp
  have hRT : R⁻¹ * tridiagMat a b = Matrix.diagonal lam' * R⁻¹ := by
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_can.1,
      Matrix.one_mul]
  have hcol : ∀ d (hd : d ≤ m) (s : Fin (m + 1)), R⁻¹ s ⟨d, by omega⟩ = lanczosCol r lam' d s := by
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd s; rcases d with _ | _ | n
      · rw [lanczosCol_zero]; exact hR_can.2 s
      · simp only [Nat.zero_add] at hd ⊢; have hm0 : 0 < m := by omega
        have heq := congrFun (congrFun hRT s) 0
        rw [mul_tridiagMat_col_eq, Matrix.diagonal_mul] at heq
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, hm0, Nat.sub_zero,
          hR_can.2 s, one_mul] at heq
        have ha0 : a ⟨m, by omega⟩ = lanczosA r lam' 0 := by
          simp [a, r, reconstructTridiag_fst_apply]
        have hb0 : b ⟨m - 1, by omega⟩ = lanczosB r lam' 0 := by
          simp [b, r, reconstructTridiag_snd_apply]
        rw [ha0, hb0] at heq; rw [lanczosCol_one]
        exact (eq_inv_mul_iff_mul_eq₀ (hb0 ▸ hb_all ⟨m - 1, by omega⟩)).mpr
          (by linear_combination heq)
      · have hnm : n + 1 < m := by omega
        have heq := congrFun (congrFun hRT s) ⟨n + 1, by omega⟩
        rw [mul_tridiagMat_col_eq, Matrix.diagonal_mul] at heq
        have hpos : 0 < (⟨n + 1, by omega⟩ : Fin (m + 1)).1 := by dsimp; omega
        simp only [hpos, show (⟨n + 1, by omega⟩ : Fin (m + 1)).1 < m from hnm, ↓reduceDIte] at heq
        have hi0 : R⁻¹ s ⟨(⟨n + 1, by omega⟩ : Fin (m + 1)).1 - 1, by omega⟩ =
            lanczosCol r lam' n s := ih n (by omega) (by omega) s
        have hi1 := ih (n + 1) (Nat.lt_succ_self _) (by omega) s
        have ha1 : a ⟨m - (n + 1), by omega⟩ = lanczosA r lam' (n + 1) := by
          simp [a, r, reconstructTridiag_fst_apply, show m - (m - (n + 1)) = n + 1 by omega]
        have hb1 : b ⟨m - 1 - (n + 1), by omega⟩ = lanczosB r lam' (n + 1) := by
          simp [b, r, reconstructTridiag_snd_apply, show m - 1 - (m - 1 - (n + 1)) = n + 1 by omega]
        dsimp only at hi0 heq; rw [hi0, hi1, ha1, hb1] at heq; rw [lanczosCol_succ_succ]
        exact (eq_inv_mul_iff_mul_eq₀ (hb1 ▸ hb_all ⟨m - 1 - (n + 1), by omega⟩)).mpr
          (by linear_combination heq)
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [hankelDet_succ_eq_mul_prod_lanczosB hp hjm, mul_assoc]; congr 1
    have hsub := subdiagProd_mul_inv_eigenbasis_apply_eq_leadingCharpoly hR_can hT ⟨j, by omega⟩ s
    rw [hcol j hjm s] at hsub; rw [← hsub]; congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have ht := t.2; rw [reconstructTridiag_snd_apply]; congr 1; dsimp at ht ⊢; omega
  · have h0 := congrFun (congrFun (Matrix.mul_nonsing_inv R hR_can.1) 0) ⟨j, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply_ne (fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega)] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hR0, hcol j hjm s]

/-- Repaired `O(z⁻¹)` single-eigenvalue decay bound for the `j`-th left Lanczos column vector
`lanczosCol` (`1 ≤ j ≤ m`) whenever the `j × j` punctured sub-Hankel matrix is nonsingular. -/
theorem lanczosCol_update_isBigO_inv {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (k : Fin (m + 1)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hdet : (subHankelMat (fullWeightsC r') lam k j).det ≠ 0) (s : Fin (m + 1)) :
    (fun z : ℂ ↦ lanczosCol (fullWeightsC r') (Function.update lam k z) j s) =O[cobounded ℂ]
      (fun z : ℂ ↦ z⁻¹) := by
  let r := fullWeightsC r'; have hrk : r k ≠ 0 := ((mem_hankelNonzeroDomain_iff _).mp hp).2.1 k
  let Q := hankelUpdatePoly r lam k (j + 1)
  have hQ : Q ≠ 0 := hankelUpdatePoly_ne_zero hp k (by omega)
  have hQ_deg : Q.natDegree = 2 * j := by
    rcases j with _ | d; · omega
    have hup := natDegree_hankelUpdatePoly_le r lam k (d + 2)
    have htop := coeff_hankelUpdatePoly_top r lam k d
    have hadj : (subHankelMat r lam k (d + 2)).adjugate (Fin.last (d + 1)) (Fin.last (d + 1)) =
        (subHankelMat r lam k (d + 1)).det := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last,
        ← two_mul, Even.neg_one_pow ⟨d + 1, two_mul (d + 1)⟩, one_mul]; rfl
    change (hankelUpdatePoly r lam k (d + 2)).coeff (2 * d + 2) =
      r k * (subHankelMat r lam k (d + 2)).adjugate (Fin.last (d + 1)) (Fin.last (d + 1)) at htop
    have hlow := Polynomial.le_natDegree_of_ne_zero (p := hankelUpdatePoly r lam k (d + 2))
      (n := 2 * d + 2) (by rw [htop, hadj]; exact mul_ne_zero hrk hdet)
    change (hankelUpdatePoly r lam k (d + 2)).natDegree = 2 * (d + 1); omega
  have hoff : ∀ u : Fin (m + 1), u ≠ k →
      (fun z : ℂ ↦ lanczosCol r (Function.update lam k z) j u) =O[cobounded ℂ]
        (fun z : ℂ ↦ z⁻¹) := fun u huk ↦ by
    let P : ℂ[X] := Polynomial.C (lam u ^ j) * hankelUpdatePoly r lam k j -
      ∑ q : Fin j, Polynomial.C (lam u ^ q.1) * borderedUpdatePoly r lam k j q
    have hP_deg : P.natDegree ≤ 2 * j - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun p hp_gt ↦ ?_
      rw [← Polynomial.lcoeff_apply, map_sub, map_sum]
      have h1 : (hankelUpdatePoly r lam k j).coeff p = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_hankelUpdatePoly_le r lam k j) (by omega))
      have h2 : ∀ q : Fin j, (borderedUpdatePoly r lam k j q).coeff p = 0 := fun q ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_borderedUpdatePoly_le r lam k hj1 q) hp_gt)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, h1, h2, mul_zero,
        Finset.sum_const_zero, sub_self]
    refine (isBigO_eval_div_inv_cobounded (P := P) hQ (by omega)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_mem_hankelNonzeroDomain_update hp k] with z hz
    obtain ⟨_, _, hhankel⟩ := (mem_hankelNonzeroDomain_iff _).mp hz
    let lam' := Function.update lam k z
    have hHj1_ne : hankelDet lam' r (j + 1) ≠ 0 := hhankel ⟨j, by omega⟩
    have hrel := (hankelDet_succ_mul_lanczosCol hz hj1 hjm).1 u
    let χ := leadingCharpoly (reconstructTridiag r' lam').1 (reconstructTridiag r' lam').2
      (fun _ ↦ 1) j (by omega)
    have hnum : P.eval z = hankelDet lam' r j * χ.eval (lam u) := by
      rw [← Polynomial.coe_evalRingHom, map_sub, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        eval_hankelUpdatePoly]
      rw [eval_monic_eq_sum (leadingCharpoly_natDegree _ _ _ j (by omega))
        (leadingCharpoly_monic _ _ _ j (by omega)) (lam u), mul_add, Finset.mul_sum]
      have hsum_eq : (∑ q : Fin j, lam u ^ q.1 * (borderedUpdatePoly r lam k j q).eval z) =
          -(∑ q : Fin j, hankelDet lam' r j * (χ.coeff q.1 * lam u ^ q.1)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hc := hankelDet_mul_leadingCharpoly_coeff hz hjm q
        rw [eval_borderedUpdatePoly]; dsimp only [r, lam', χ] at hc ⊢
        linear_combination lam u ^ q.1 * hc
      rw [hsum_eq]; dsimp only [r, lam']; ring
    change P.eval z / Q.eval z = lanczosCol r lam' j u
    rw [hnum, show Q.eval z = hankelDet lam' r (j + 1) from eval_hankelUpdatePoly _ _ _ _ _,
      ← Function.update_of_ne huk z lam]
    dsimp only [r, lam', χ] at hrel hHj1_ne ⊢; rw [← hrel, mul_div_cancel_left₀ _ hHj1_ne]
  by_cases hsk : s = k
  · subst hsk
    have hsum : (∑ u ∈ Finset.univ.erase s,
        fun z : ℂ ↦ r u * lanczosCol r (Function.update lam s z) j u) =O[cobounded ℂ]
        (fun z : ℂ ↦ z⁻¹) :=
      IsBigO.sum fun u hu ↦ (hoff u (Finset.ne_of_mem_erase hu)).const_mul_left (r u)
    refine (hsum.const_mul_left (-(r s)⁻¹)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_mem_hankelNonzeroDomain_update hp s] with z hz
    dsimp only [r] at hrk ⊢; rw [Finset.sum_apply]
    have horth := (hankelDet_succ_mul_lanczosCol hz hj1 hjm).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at horth
    have hmul := eq_neg_of_add_eq_zero_left horth
    have h1 : -(fullWeightsC r' s)⁻¹ * ∑ u ∈ Finset.univ.erase s,
        fullWeightsC r' u * lanczosCol (fullWeightsC r') (Function.update lam s z) j u =
        (fullWeightsC r' s)⁻¹ * (fullWeightsC r' s *
          lanczosCol (fullWeightsC r') (Function.update lam s z) j s) := by rw [hmul]; ring
    exact h1.trans (inv_mul_cancel_left₀ hrk _)
  · exact hoff s hsk

/-- At `j = 1`, `lanczosCol (fullWeightsC r') (Function.update lam k z) 1 s = O(z⁻¹)` holds
whenever `(r', lam) ∈ hankelNonzeroDomain m` (`1 ≤ m`) and `fullWeightsC r' k ≠ 1`. -/
theorem lanczosCol_one_update_isBigO {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) (hm : 1 ≤ m) {k : Fin (m + 1)}
    (hrk : fullWeightsC r' k ≠ 1) (s : Fin (m + 1)) :
    (fun z : ℂ ↦ lanczosCol (fullWeightsC r') (Function.update lam k z) 1 s) =O[cobounded ℂ]
      (fun z : ℂ ↦ z⁻¹) := by
  refine lanczosCol_update_isBigO_inv hp k le_rfl hm ?_ s
  rw [Matrix.det_fin_one, subHankelMat_apply, Fin.val_zero, add_zero, subMoment_zero,
    Finset.sum_erase_eq_sub (Finset.mem_univ k), sum_fullWeightsC]; exact sub_ne_zero.mpr hrk.symm

private lemma ceWeights_eval :
    fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)] 0 = 1 / 4 ∧
      fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)] 1 = 1 / 4 ∧
      fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)] 2 = 1 / 2 := by
  refine ⟨fullWeightsC_castSucc _ 0, fullWeightsC_castSucc _ 1, ?_⟩
  change fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)] (Fin.last 2) = 1 / 2
  rw [fullWeightsC_last, Fin.sum_univ_two]; norm_num

/-- The positive-weight configuration `r' = ![1/4, 1/4]`, `lam₀ = ![2, 0, 1]` belongs to
`hankelNonzeroDomain 2` (with `fullWeightsC r' = ![1/4, 1/4, 1/2]`). -/
theorem lanczosColCounterexample_mem_hankelNonzeroDomain :
    (![(1 / 4 : ℂ), (1 / 4 : ℂ)], ![(2 : ℂ), 0, 1]) ∈ hankelNonzeroDomain 2 := by
  rcases ceWeights_eval with ⟨hr0, hr1, hr2⟩
  refine (mem_hankelNonzeroDomain_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; fin_cases i <;> [change fullWeightsC _ 0 ≠ 0; change fullWeightsC _ 1 ≠ 0;
      change fullWeightsC _ 2 ≠ 0] <;> [rw [hr0]; rw [hr1]; rw [hr2]] <;> norm_num
  · intro i; fin_cases i
    · simp
    · change hankelDet ![(2 : ℂ), 0, 1] (fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)]) 2 ≠ 0
      rw [hankelDet_def, Matrix.det_fin_two]
      simp only [hankelMat_apply, complexMoment_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one]
      rw [hr0, hr1, hr2]; norm_num
    · change hankelDet ![(2 : ℂ), 0, 1] (fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)]) 3 ≠ 0
      rw [hankelDet_def, Matrix.det_fin_three]
      simp only [hankelMat_apply, complexMoment_def, Fin.sum_univ_three, Fin.val_zero,
        Fin.val_one, Fin.val_two]; rw [hr0, hr1, hr2]; norm_num

private lemma lanczosCol_counterexample_eval {z : ℂ} (hz0 : z ≠ 0) (hz1 : z - 1 ≠ 0)
    (hzD : 3 * z ^ 2 - 4 * z + 4 ≠ 0) :
    lanczosCol (fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)])
      (Function.update ![(2 : ℂ), 0, 1] 0 z) 2 1 = 4 / z := by
  let r := fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)]
  let lam_z := Function.update ![(2 : ℂ), 0, 1] 0 z; let D : ℂ := 3 * z ^ 2 - 4 * z + 4
  have hr : r 0 = 1 / 4 ∧ r 1 = 1 / 4 ∧ r 2 = 1 / 2 := ceWeights_eval
  have hlam : lam_z 0 = z ∧ lam_z 1 = 0 ∧ lam_z 2 = 1 := by simp [lam_z]
  have ha0 : lanczosA r lam_z 0 = (z + 2) / 4 := by
    rw [lanczosA_def, Fin.sum_univ_three]; simp [hr.1, hr.2.1, hr.2.2, hlam.1, hlam.2.1, hlam.2.2]
    ring
  have hr1 : lanczosRow r lam_z 1 0 = (3 * z - 2) / 16 ∧
      lanczosRow r lam_z 1 1 = -(z + 2) / 16 ∧ lanczosRow r lam_z 1 2 = (2 - z) / 8 := by
    simp only [lanczosRow_one, hr.1, hr.2.1, hr.2.2, hlam.1, hlam.2.1, hlam.2.2, ha0]
    exact ⟨by ring, by ring, by ring⟩
  have hb0 : lanczosB r lam_z 0 = D / 16 := by
    rw [lanczosB_def, Fin.sum_univ_three]
    simp [hr1.1, hr1.2.1, hr1.2.2, hlam.1, hlam.2.1, hlam.2.2, D]; ring
  have hD_ne : D ≠ 0 := hzD
  have hl1 : lanczosCol r lam_z 1 0 = 4 * (3 * z - 2) / D ∧
      lanczosCol r lam_z 1 1 = -4 * (z + 2) / D ∧ lanczosCol r lam_z 1 2 = 4 * (2 - z) / D := by
    simp only [lanczosCol_one, hb0, hlam.1, hlam.2.1, hlam.2.2, ha0]
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  have ha1 : lanczosA r lam_z 1 = (9 * z ^ 3 - 10 * z ^ 2 - 4 * z + 8) / (4 * D) := by
    rw [lanczosA_def, Fin.sum_univ_three, hr1.1, hr1.2.1, hr1.2.2, hl1.1, hl1.2.1, hl1.2.2,
      hlam.1, hlam.2.1, hlam.2.2]; field_simp; ring
  have hb1 : lanczosB r lam_z 1 = 8 * z ^ 2 * (z - 1) ^ 2 / D ^ 2 := by
    rw [lanczosB_def, Fin.sum_univ_three]
    simp only [lanczosRow_succ_succ, lanczosRow_zero, hr1.1, hr1.2.1, hr1.2.2, hl1.1, hl1.2.1,
      hl1.2.2, hr.1, hr.2.1, hr.2.2, hlam.1, hlam.2.1, hlam.2.2, ha1, hb0]; field_simp; ring
  change lanczosCol r lam_z 2 1 = 4 / z
  rw [lanczosCol_succ_succ, hb1, hlam.2.1, hl1.2.1, ha1, lanczosCol_zero]; field_simp; ring

/-- Counterexample showing that at `(r', lam₀) = (![1/4, 1/4], ![2, 0, 1]) ∈ hankelNonzeroDomain
2`, `lanczosCol ... 2 1 = 4 / z` decays as `Θ(z⁻¹)` and is not `O((z ^ 2)⁻¹)` along
`Bornology.cobounded ℂ`. -/
theorem lanczosCol_two_not_isBigO_zpow_neg_two :
    ¬ (fun z : ℂ ↦ lanczosCol (fullWeightsC ![(1 / 4 : ℂ), (1 / 4 : ℂ)])
      (Function.update ![(2 : ℂ), 0, 1] 0 z) 2 1) =O[cobounded ℂ] (fun z : ℂ ↦ (z ^ 2)⁻¹) := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨R, _, hR⟩ := ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff).mp hC
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (max R C))
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNR : R < N := lt_of_le_of_lt (le_trans (le_max_left R C) (le_max_right 2 _)) hN
  have hNC : C < N := lt_of_le_of_lt (le_trans (le_max_right R C) (le_max_right 2 _)) hN
  have hz_mem : (N : ℂ) ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
    simpa [Complex.norm_natCast] using not_le.mpr hNR
  have hbound := hR hz_mem
  rw [lanczosCol_counterexample_eval (by exact_mod_cast (by linarith : (N : ℝ) ≠ 0))
    (by exact_mod_cast (by linarith : ((N : ℝ) - 1 : ℝ) ≠ 0))
    (by exact_mod_cast (by nlinarith : (3 * (N : ℝ) ^ 2 - 4 * (N : ℝ) + 4 : ℝ) ≠ 0))] at hbound
  simp only [norm_div, Complex.norm_ofNat, norm_inv, norm_pow, Complex.norm_natCast] at hbound
  have h1 := mul_le_mul_of_nonneg_right hbound (sq_pos_of_pos (by linarith : (0 : ℝ) < N)).le
  have hlhs : 4 / (N : ℝ) * (N : ℝ) ^ 2 = 4 * (N : ℝ) := by field_simp
  have hrhs : C * ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 = C := by field_simp
  linarith

end Papers.arxiv_2305_13184
