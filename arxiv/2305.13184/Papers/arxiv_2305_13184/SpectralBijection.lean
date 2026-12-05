module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2305_13184.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spectral Parametrization, Tridiagonal Uniqueness, and Vandermonde Identity

Formalization of Section 2 (canonical eigenbasis representatives, boundary eigenvector
nonvanishing, and uniqueness of the tridiagonal matrix and canonical eigenbasis from spectral
data) and Section 3's moment equations, Hankel determinant formulas, and main-text proof of the
Vandermonde--subdiagonal--weight identity from Francesco Mezzadri and Henry Taylor,
*A matrix model of a non-Hermitian $\beta$-ensemble* (`arXiv:2305.13184v1`,
`betaEnsembles.tex`).

## Main declarations

- **Simple-spectrum tridiagonal space and boundary eigenvector coordinates** (`Section 2`):
  - `Papers.«arxiv-2305.13184».isSimpleSpectrum`, `Papers.«arxiv-2305.13184».IsSimpleTridiag`,
    `Papers.«arxiv-2305.13184».charpoly_eq_prod_of_conj_diagonal`,
    `Papers.«arxiv-2305.13184».isSimpleTridiag_iff_charpoly_separable`,
    `Papers.«arxiv-2305.13184».first_row_ne_zero_of_tridiagMat`,
    `Papers.«arxiv-2305.13184».inv_first_col_ne_zero_of_tridiagMat`.
- **Canonical eigenbasis normalization** (`Section 2`, `\label{parametrazion}`):
  - `Papers.«arxiv-2305.13184».fullWeightsC`, `Papers.«arxiv-2305.13184».IsCanonicalEigenbasis`,
    `Papers.«arxiv-2305.13184».sum_first_row_eq_one_of_isCanonicalEigenbasis`,
    `Papers.«arxiv-2305.13184».existsUnique_canonical_diagonalization`,
    `Papers.«arxiv-2305.13184».exists_canonical_diagonalization_of_isSimpleTridiag`,
    `Papers.«arxiv-2305.13184».canonical_eigenbasis_unique`.
- **Moments, Hankel determinants, and Vandermonde--weight identity**
  (`Section 3`, `\label{eq:lem235}`, `\label{lem:jac1}`, `\label{eq:Taylor_exps}`):
  - `Papers.«arxiv-2305.13184».complexMoment`, `Papers.«arxiv-2305.13184».hankelMat`,
    `Papers.«arxiv-2305.13184».hankelDet`,
    `Papers.«arxiv-2305.13184».hankelDet_full_eq_vandermonde_sq_mul_prod`,
    `Papers.«arxiv-2305.13184».tridiagMat_pow_zero_zero_eq_moment`,
    `Papers.«arxiv-2305.13184».resolvent_tridiagMat_zero_zero_eq`,
    `Papers.«arxiv-2305.13184».eigenbasis_apply_eq_first_row_mul_leadingCharpoly`,
    `Papers.«arxiv-2305.13184».subdiagProd_mul_inv_eigenbasis_apply_eq_leadingCharpoly`,
    `Papers.«arxiv-2305.13184».sum_mul_leadingCharpoly_eval_eq`,
    `Papers.«arxiv-2305.13184».hankelDet_eq_prod_diag_of_orthog`,
    `Papers.«arxiv-2305.13184».hankelDet_first_row_eq_prod_subdiag`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_mul_prod_r_eq_prod_b`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_eq_prod_b_div_prod_r`.
- **Three-term row and column recurrences and tridiagonal uniqueness**
  (`Section 2`, `\label{eq:rec_r}`, `\label{theorem:bijection}`):
  - `Papers.«arxiv-2305.13184».tridiagMat_mul_row_eq`,
    `Papers.«arxiv-2305.13184».mul_tridiagMat_col_eq`,
    `Papers.«arxiv-2305.13184».tridiagMat_eq_of_canonical_first_row_eq`.

## Source correspondence

- `betaEnsembles.tex`:
  - Sec. 2 spectral spaces (lines 338–391) -> `Papers.«arxiv-2305.13184».isSimpleSpectrum`,
    `Papers.«arxiv-2305.13184».IsSimpleTridiag`,
    `Papers.«arxiv-2305.13184».isSimpleTridiag_iff_charpoly_separable`,
    `Papers.«arxiv-2305.13184».first_row_ne_zero_of_tridiagMat`,
    `Papers.«arxiv-2305.13184».inv_first_col_ne_zero_of_tridiagMat`.
  - Lemma `\label{parametrazion}` and Eqs. `\label{setrep}`, `\label{one_vec}` (lines 393–435) ->
    `Papers.«arxiv-2305.13184».fullWeightsC`, `Papers.«arxiv-2305.13184».IsCanonicalEigenbasis`,
    `Papers.«arxiv-2305.13184».sum_first_row_eq_one_of_isCanonicalEigenbasis`,
    `Papers.«arxiv-2305.13184».existsUnique_canonical_diagonalization`,
    `Papers.«arxiv-2305.13184».canonical_eigenbasis_unique`.
  - Theorem `\label{theorem:bijection}` uniqueness and Eqs. `\label{eq:rec_r}` (lines 437–542) ->
    `Papers.«arxiv-2305.13184».tridiagMat_mul_row_eq`,
    `Papers.«arxiv-2305.13184».mul_tridiagMat_col_eq`,
    `Papers.«arxiv-2305.13184».tridiagMat_eq_of_canonical_first_row_eq`.
  - Eq. `\label{eq:lem235}` and Lemma `\label{lem:jac1}` (lines 645–720) ->
    `Papers.«arxiv-2305.13184».sum_mul_leadingCharpoly_eval_eq`,
    `Papers.«arxiv-2305.13184».hankelDet_first_row_eq_prod_subdiag`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_mul_prod_r_eq_prod_b`,
    `Papers.«arxiv-2305.13184».vandermonde_sq_eq_prod_b_div_prod_r`.
  - Eq. `\label{eq:Taylor_exps}` (lines 736–753) ->
    `Papers.«arxiv-2305.13184».tridiagMat_pow_zero_zero_eq_moment`,
    `Papers.«arxiv-2305.13184».resolvent_tridiagMat_zero_zero_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2305_13184

open Matrix

open scoped Matrix Polynomial

/-! ### Simple-spectrum tridiagonal space and boundary eigenvector coordinates -/

/-- A tuple of complex eigenvalues `lam : Fin n → ℂ` has simple spectrum when all entries are
pairwise distinct. -/
def isSimpleSpectrum {n : ℕ} (lam : Fin n → ℂ) : Prop :=
  Function.Injective lam

/-- Definitional unfolding of `isSimpleSpectrum`. -/
theorem isSimpleSpectrum_def {n : ℕ} (lam : Fin n → ℂ) :
    isSimpleSpectrum lam = Function.Injective lam := rfl

@[simp]
theorem isSimpleSpectrum_iff {n : ℕ} (lam : Fin n → ℂ) :
    isSimpleSpectrum lam ↔ Function.Injective lam := Iff.rfl

/-- Predicate defining the space $\mathcal{T}(n)$ (`n = m + 1`) of normalized complex tridiagonal
matrices with nonzero subdiagonal entries and simple (pairwise distinct) spectrum. -/
def IsSimpleTridiag {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ) : Prop :=
  (∀ j : Fin m, b j ≠ 0) ∧
    ∃ (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (lam : Fin (m + 1) → ℂ),
      IsUnit R.det ∧ Function.Injective lam ∧ tridiagMat a b = R * Matrix.diagonal lam * R⁻¹

/-- Definitional unfolding of `IsSimpleTridiag`. -/
theorem isSimpleTridiag_def {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ) :
    IsSimpleTridiag a b ↔
      (∀ j : Fin m, b j ≠ 0) ∧
        ∃ (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (lam : Fin (m + 1) → ℂ),
          IsUnit R.det ∧ Function.Injective lam ∧
            tridiagMat a b = R * Matrix.diagonal lam * R⁻¹ := Iff.rfl

/-- Any matrix conjugate to `Matrix.diagonal lam` via an invertible matrix `R` has characteristic
polynomial `∏ i, (X - C (lam i))`. -/
theorem charpoly_eq_prod_of_conj_diagonal {n : ℕ} {M R : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hR : IsUnit R.det) (hM : M = R * Matrix.diagonal lam * R⁻¹) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
  have hmul : M * R = R * Matrix.diagonal lam := by
    rw [hM, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hR.ne_zero hmul, Matrix.charpoly_diagonal]

private lemma aeval_mulVec_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {v : Fin n → ℂ}
    {μ : ℂ} (hv : M *ᵥ v = μ • v) (p : ℂ[X]) :
    Polynomial.aeval M p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def,
      Matrix.smul_mulVec]
    have hpow : ∀ t : ℕ, M ^ t *ᵥ v = (μ ^ t) • v := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
          mul_comm, ← pow_succ']
    rw [hpow k, smul_smul]

private lemma exists_diagonalization_of_charpoly_separable {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hsep : M.charpoly.Separable) :
    ∃ (R : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ),
      IsUnit R.det ∧ Function.Injective lam ∧ M = R * Matrix.diagonal lam * R⁻¹ := by
  have hsp : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hmon : M.charpoly.Monic := Matrix.charpoly_monic M
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard : M.charpoly.roots.card = n := by
    rw [← hsp.natDegree_eq_card_roots, hdeg]
  let l : List ℂ := M.charpoly.roots.toList
  have hl : (l : Multiset ℂ) = M.charpoly.roots := Multiset.coe_toList _
  have hlen : l.length = n := by rw [Multiset.length_toList, hcard]
  let lam : Fin n → ℂ := fun i ↦ l[i.1]'(by omega)
  have hprod : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) := by
    have hlist : List.ofFn (fun i : Fin n ↦ Polynomial.X - Polynomial.C (lam i)) =
        l.map (fun r ↦ Polynomial.X - Polynomial.C r) := by
      refine List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [lam]
    rw [hsp.eq_prod_roots_of_monic hmon, ← hl, Multiset.map_coe, Multiset.prod_coe, ← hlist,
      List.prod_ofFn]
  have hinj : Function.Injective lam :=
    Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hsep)
  have hex_eig : ∀ k : Fin n, ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = lam k • v := fun k ↦ by
    have heval : M.charpoly.eval (lam k) = 0 := by
      rw [hprod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [Matrix.eval_charpoly] at heval
    have hsc : Matrix.scalar (Fin n) (lam k) = lam k • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsc] at heval
    have hdet : (M - lam k • 1).det = 0 := by
      have hneg : M - lam k • 1 = -(lam k • 1 - M) := by abel
      rw [hneg, Matrix.det_neg, heval, mul_zero]
    obtain ⟨v, hv0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact ⟨v, hv0, hker⟩
  choose v hv_ne hv_eig using hex_eig
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k ↦ v k i
  have hMR : M * R = R * Matrix.diagonal lam := by
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hk := congrFun (hv_eig k) i
    rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at hk
    simpa [R, mul_comm] using hk
  have hdet_ne : R.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hRc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨k, hck⟩ : ∃ k, c k ≠ 0 := Function.ne_iff.mp hc_ne
    have hsum : ∑ j : Fin n, c j • v j = 0 := by
      ext i
      have hi := congrFun hRc i
      rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at hi
      simpa [R, mul_comm] using hi
    let p : ℂ[X] := ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (lam j))
    have hp_act : Polynomial.aeval M p *ᵥ (∑ j : Fin n, c j • v j) = 0 := by
      rw [hsum, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum, Finset.sum_eq_single k] at hp_act
    · rw [Matrix.mulVec_smul, aeval_mulVec_eigenvector M (hv_eig k) p, smul_smul,
        smul_eq_zero] at hp_act
      have hp_ne : p.eval (lam k) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro j hj
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact fun heq ↦ (Finset.mem_erase.mp hj).1 (hinj heq).symm
      exact hv_ne k (hp_act.resolve_left (mul_ne_zero hck hp_ne))
    · intro j _ hjk
      rw [Matrix.mulVec_smul, aeval_mulVec_eigenvector M (hv_eig j) p]
      have hpj : p.eval (lam j) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) (by simp)
      rw [hpj, zero_smul, smul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
  have hR : IsUnit R.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨R, lam, hR, hinj, ?_⟩
  rw [← hMR, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]

/-- When all subdiagonal entries `b j` are nonzero, `tridiagMat a b` belongs to `IsSimpleTridiag`
if and only if its characteristic polynomial is separable. -/
theorem isSimpleTridiag_iff_charpoly_separable {m : ℕ} (a : Fin (m + 1) → ℂ)
    {b : Fin m → ℂ} (hb : ∀ j, b j ≠ 0) :
    IsSimpleTridiag a b ↔ (tridiagMat a b).charpoly.Separable := by
  rw [isSimpleTridiag_def]
  refine ⟨fun ⟨_, R, lam, hR, hinj, hT⟩ ↦ ?_, fun hsep ↦
    ⟨hb, exists_diagonalization_of_charpoly_separable _ hsep⟩⟩
  rw [charpoly_eq_prod_of_conj_diagonal hR hT]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr hinj

/-- Every entry in the first row of any invertible matrix `R` diagonalizing `tridiagMat a b` is
nonzero. -/
theorem first_row_ne_zero_of_tridiagMat {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsUnit R.det) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    (k : Fin (m + 1)) :
    R 0 k ≠ 0 := by
  intro h0
  have hTR : tridiagMat a b * R = R * Matrix.diagonal lam := by
    rw [hT, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]
  have hcol : ∀ r : ℕ, ∀ hr : r < m + 1, R ⟨r, hr⟩ k = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      cases r with
      | zero => exact h0
      | succ r =>
        have hr0 : r < m + 1 := by omega
        have hrow := congrFun (congrFun hTR ⟨r, hr0⟩) k
        rw [Matrix.mul_apply, Matrix.mul_diagonal, ih r (Nat.lt_succ_self r) hr0,
          zero_mul] at hrow
        rw [Finset.sum_eq_single ⟨r + 1, hr⟩] at hrow
        · have hsup : (⟨r, hr0⟩ : Fin (m + 1)).1 + 1 = (⟨r + 1, hr⟩ : Fin (m + 1)).1 := rfl
          rwa [tridiagMat_superdiag a b hsup, one_mul] at hrow
        · intro s _ hne
          by_cases hs : s.1 < r + 1
          · rw [ih s.1 hs s.2, mul_zero]
          · have h1 : (⟨r, hr0⟩ : Fin (m + 1)) ≠ s := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h2 : (⟨r, hr0⟩ : Fin (m + 1)).1 + 1 ≠ s.1 := fun heq ↦ hne (Fin.ext heq.symm)
            have h3 : s.1 + 1 ≠ (⟨r, hr0⟩ : Fin (m + 1)).1 := by dsimp; omega
            rw [tridiagMat_apply_eq_zero a b h1 h2 h3, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  exact hR.ne_zero (Matrix.det_eq_zero_of_column_eq_zero k (fun i ↦ hcol i.1 i.2))

/-- When all subdiagonal entries `b j` are nonzero, every entry in the first column of `R⁻¹` is
nonzero for any invertible matrix `R` diagonalizing `tridiagMat a b`. -/
theorem inv_first_col_ne_zero_of_tridiagMat {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    (hb : ∀ j, b j ≠ 0) {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsUnit R.det) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    (k : Fin (m + 1)) :
    R⁻¹ k 0 ≠ 0 := by
  intro h0
  have hRT : R⁻¹ * tridiagMat a b = Matrix.diagonal lam * R⁻¹ := by
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
  have hrow : ∀ c : ℕ, ∀ hc : c < m + 1, R⁻¹ k ⟨c, hc⟩ = 0 := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc
      cases c with
      | zero => exact h0
      | succ c =>
        have hc0 : c < m + 1 := by omega
        have hcol := congrFun (congrFun hRT k) ⟨c, hc0⟩
        rw [Matrix.mul_apply, Matrix.diagonal_mul, ih c (Nat.lt_succ_self c) hc0,
          mul_zero] at hcol
        rw [Finset.sum_eq_single ⟨c + 1, hc⟩] at hcol
        · have hsub : (⟨c, hc0⟩ : Fin (m + 1)).1 + 1 = (⟨c + 1, hc⟩ : Fin (m + 1)).1 := rfl
          rw [tridiagMat_subdiag a b hsub] at hcol
          exact (mul_eq_zero.mp hcol).resolve_right (hb ⟨m - 1 - c, by omega⟩)
        · intro s _ hne
          by_cases hs : s.1 < c + 1
          · rw [ih s.1 hs s.2, zero_mul]
          · have h1 : s ≠ (⟨c, hc0⟩ : Fin (m + 1)) := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have h2 : s.1 + 1 ≠ (⟨c, hc0⟩ : Fin (m + 1)).1 := by dsimp; omega
            have h3 : (⟨c, hc0⟩ : Fin (m + 1)).1 + 1 ≠ s.1 := fun heq ↦ hne (Fin.ext heq.symm)
            rw [tridiagMat_apply_eq_zero a b h1 h2 h3, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hdet0 : R⁻¹.det = 0 := Matrix.det_eq_zero_of_row_eq_zero k (fun j ↦ hrow j.1 j.2)
  have hmul : (R * R⁻¹).det = 0 := by rw [Matrix.det_mul, hdet0, mul_zero]
  rw [Matrix.mul_nonsing_inv _ hR, Matrix.det_one] at hmul
  exact one_ne_zero hmul

/-! ### Canonical eigenbasis representatives and weight parametrization (`\label{parametrazion}`) -/

/-- Extend `m` independent complex weights `r' : Fin m → ℂ` to `Fin (m + 1) → ℂ` by setting the
final coordinate to `1 - ∑ j : Fin m, r' j` so that all coordinates sum to `1`. -/
def fullWeightsC {m : ℕ} (r' : Fin m → ℂ) : Fin (m + 1) → ℂ :=
  Fin.snoc r' (1 - ∑ j : Fin m, r' j)

/-- Definitional unfolding of `fullWeightsC`. -/
theorem fullWeightsC_def {m : ℕ} (r' : Fin m → ℂ) :
    fullWeightsC r' = Fin.snoc r' (1 - ∑ j : Fin m, r' j) := rfl

@[simp]
theorem fullWeightsC_castSucc {m : ℕ} (r' : Fin m → ℂ) (j : Fin m) :
    fullWeightsC r' j.castSucc = r' j := by
  rw [fullWeightsC_def, Fin.snoc_castSucc]

@[simp]
theorem fullWeightsC_last {m : ℕ} (r' : Fin m → ℂ) :
    fullWeightsC r' (Fin.last m) = 1 - ∑ j : Fin m, r' j := by
  rw [fullWeightsC_def, Fin.snoc_last]

@[simp]
theorem sum_fullWeightsC {m : ℕ} (r' : Fin m → ℂ) :
    ∑ k : Fin (m + 1), fullWeightsC r' k = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- Reconstructing `fullWeightsC` from the first `m` entries of any vector `r` whose coordinates
sum to `1` recovers `r`. -/
theorem fullWeightsC_init_eq_of_sum_eq_one {m : ℕ} {r : Fin (m + 1) → ℂ}
    (hsum : ∑ k : Fin (m + 1), r k = 1) :
    fullWeightsC (fun j : Fin m ↦ r j.castSucc) = r := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ by simp) k
  rw [fullWeightsC_last]
  rw [Fin.sum_univ_castSucc] at hsum
  linear_combination -hsum

/-- Canonical normalization predicate for an invertible eigenbasis matrix `R`: `R` has unit
determinant and every entry in the first column of `R⁻¹` equals `1`. -/
def IsCanonicalEigenbasis {m : ℕ} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : Prop :=
  IsUnit R.det ∧ ∀ k : Fin (m + 1), R⁻¹ k 0 = 1

/-- Definitional unfolding of `IsCanonicalEigenbasis`. -/
theorem isCanonicalEigenbasis_def {m : ℕ} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    IsCanonicalEigenbasis R ↔ IsUnit R.det ∧ ∀ k : Fin (m + 1), R⁻¹ k 0 = 1 := Iff.rfl

/-- For any canonical eigenbasis matrix `R`, the entries of its first row sum to `1`. -/
theorem sum_first_row_eq_one_of_isCanonicalEigenbasis {m : ℕ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hR : IsCanonicalEigenbasis R) :
    ∑ k : Fin (m + 1), R 0 k = 1 := by
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv R hR.1) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
  simpa [hR.2] using hmul

/-- Applying `fullWeightsC` to the first `m` entries of `R 0` recovers `R 0` whenever `R` is a
canonical eigenbasis matrix. -/
theorem fullWeightsC_first_row_of_isCanonicalEigenbasis {m : ℕ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hR : IsCanonicalEigenbasis R) :
    fullWeightsC (fun j : Fin m ↦ R 0 j.castSucc) = R 0 :=
  fullWeightsC_init_eq_of_sum_eq_one (sum_first_row_eq_one_of_isCanonicalEigenbasis hR)

private lemma inv_diagonal_eq {n : ℕ} {d : Fin n → ℂ} (hd : ∀ k, d k ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (hd i)
  · simp [hij]

/-- Unique diagonal rescaling to a canonical eigenbasis representative: for any invertible `R₀`
diagonalizing `tridiagMat a b` (`∀ j, b j ≠ 0`), there is a unique diagonal vector `d` such that
`R = R₀ * Matrix.diagonal d` satisfies `IsCanonicalEigenbasis R` (namely `d k = R₀⁻¹ k 0 ≠ 0`),
and `R` continues to diagonalize `tridiagMat a b` with the same `lam`. -/
theorem existsUnique_canonical_diagonalization {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    (hb : ∀ j, b j ≠ 0) {R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR₀ : IsUnit R₀.det) (hT : tridiagMat a b = R₀ * Matrix.diagonal lam * R₀⁻¹) :
    ∃! d : Fin (m + 1) → ℂ, IsCanonicalEigenbasis (R₀ * Matrix.diagonal d) ∧
      (∀ k, d k ≠ 0) ∧
      tridiagMat a b =
        (R₀ * Matrix.diagonal d) * Matrix.diagonal lam * (R₀ * Matrix.diagonal d)⁻¹ := by
  let d₀ : Fin (m + 1) → ℂ := fun k ↦ R₀⁻¹ k 0
  have hd₀_ne : ∀ k, d₀ k ≠ 0 := inv_first_col_ne_zero_of_tridiagMat hb hR₀ hT
  have hD₀ : IsUnit (Matrix.diagonal d₀).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ hd₀_ne k
  have hRD₀_det : IsUnit (R₀ * Matrix.diagonal d₀).det := by
    rw [Matrix.det_mul]; exact hR₀.mul hD₀
  have hRD₀_inv : (R₀ * Matrix.diagonal d₀)⁻¹ =
      Matrix.diagonal (fun k ↦ (d₀ k)⁻¹) * R₀⁻¹ := by
    rw [Matrix.mul_inv_rev, inv_diagonal_eq hd₀_ne]
  refine ⟨d₀, ⟨⟨hRD₀_det, fun k ↦ ?_⟩, hd₀_ne, ?_⟩, ?_⟩
  · rw [hRD₀_inv, Matrix.diagonal_mul]
    exact inv_mul_cancel₀ (hd₀_ne k)
  · have hdiag_eq :
        Matrix.diagonal d₀ * Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (d₀ k)⁻¹) =
          Matrix.diagonal lam := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext k
      rw [mul_right_comm, mul_inv_cancel₀ (hd₀_ne k), one_mul]
    calc
      tridiagMat a b = R₀ * Matrix.diagonal lam * R₀⁻¹ := hT
      _ = R₀ * (Matrix.diagonal d₀ * Matrix.diagonal lam *
            Matrix.diagonal (fun k ↦ (d₀ k)⁻¹)) * R₀⁻¹ := by rw [hdiag_eq]
      _ = (R₀ * Matrix.diagonal d₀) * Matrix.diagonal lam *
            (Matrix.diagonal (fun k ↦ (d₀ k)⁻¹) * R₀⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (R₀ * Matrix.diagonal d₀) * Matrix.diagonal lam *
            (R₀ * Matrix.diagonal d₀)⁻¹ := by rw [← hRD₀_inv]
  · rintro d ⟨⟨_, hRD_col⟩, hd_ne, _⟩
    ext k
    have hk := hRD_col k
    rw [Matrix.mul_inv_rev, inv_diagonal_eq hd_ne, Matrix.diagonal_mul] at hk
    exact (inv_mul_eq_one₀ (hd_ne k)).mp hk

/-- Every simple-spectrum tridiagonal matrix admits a canonical eigenbasis decomposition. -/
theorem exists_canonical_diagonalization_of_isSimpleTridiag {m : ℕ} {a : Fin (m + 1) → ℂ}
    {b : Fin m → ℂ} (hT : IsSimpleTridiag a b) :
    ∃ (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (lam : Fin (m + 1) → ℂ),
      Function.Injective lam ∧ IsCanonicalEigenbasis R ∧
        tridiagMat a b = R * Matrix.diagonal lam * R⁻¹ := by
  rcases hT with ⟨hb, R₀, lam, hR₀, hinj, hEq⟩
  obtain ⟨d, ⟨hcan, _, hconj⟩, _⟩ := existsUnique_canonical_diagonalization hb hR₀ hEq
  exact ⟨R₀ * Matrix.diagonal d, lam, hinj, hcan, hconj⟩

/-- When `lam` is injective, at most one canonical eigenbasis matrix `R` can conjugate
`Matrix.diagonal lam` to a given matrix. -/
theorem canonical_eigenbasis_unique {m : ℕ} {R₁ R₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {lam : Fin (m + 1) → ℂ} (hinj : Function.Injective lam)
    (hR₁ : IsCanonicalEigenbasis R₁) (hR₂ : IsCanonicalEigenbasis R₂)
    (hEq : R₁ * Matrix.diagonal lam * R₁⁻¹ = R₂ * Matrix.diagonal lam * R₂⁻¹) :
    R₁ = R₂ := by
  let C := R₁⁻¹ * R₂
  have hcomm : Matrix.diagonal lam * C = C * Matrix.diagonal lam := by
    have h1 : R₁ * (Matrix.diagonal lam * C) = R₁ * (C * Matrix.diagonal lam) := by
      calc
        R₁ * (Matrix.diagonal lam * C)
            = (R₁ * Matrix.diagonal lam * R₁⁻¹) * R₂ := by simp only [C, Matrix.mul_assoc]
        _ = (R₂ * Matrix.diagonal lam * R₂⁻¹) * R₂ := by rw [hEq]
        _ = R₂ * Matrix.diagonal lam := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR₂.1, Matrix.mul_one]
        _ = R₁ * (C * Matrix.diagonal lam) := by
            simp only [C, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR₁.1, Matrix.one_mul]
    calc
      Matrix.diagonal lam * C = (R₁⁻¹ * R₁) * (Matrix.diagonal lam * C) := by
          rw [Matrix.nonsing_inv_mul _ hR₁.1, Matrix.one_mul]
      _ = R₁⁻¹ * (R₁ * (Matrix.diagonal lam * C)) := by rw [Matrix.mul_assoc]
      _ = R₁⁻¹ * (R₁ * (C * Matrix.diagonal lam)) := by rw [h1]
      _ = (R₁⁻¹ * R₁) * (C * Matrix.diagonal lam) := by rw [← Matrix.mul_assoc]
      _ = C * Matrix.diagonal lam := by rw [Matrix.nonsing_inv_mul _ hR₁.1, Matrix.one_mul]
  have hC_diag : C = Matrix.diagonal (fun k ↦ C k k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hij_eq := congrFun (congrFun hcomm i) j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij_eq
      have hsub : (lam i - lam j) * C i j = 0 := by linear_combination hij_eq
      have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hinj h)
      rw [(mul_eq_zero.mp hsub).resolve_left hne, Matrix.diagonal_apply_ne _ hij]
  have hR₂_eq : R₂ = R₁ * Matrix.diagonal (fun k ↦ C k k) := by
    rw [← hC_diag]
    simp only [C, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR₁.1, Matrix.one_mul]
  have hC_mul_inv : C * (R₂⁻¹ * R₁) = 1 := by
    simp only [C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R₂, Matrix.mul_nonsing_inv _ hR₂.1, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hR₁.1]
  have hC_inv : R₂⁻¹ * R₁ = Matrix.diagonal (fun k ↦ (R₂⁻¹ * R₁) k k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have h0 := congrFun (congrFun hC_mul_inv i) j
      rw [hC_diag, Matrix.diagonal_mul, Matrix.one_apply_ne hij] at h0
      have hCi : C i i ≠ 0 := fun hCi0 ↦ by
        have hi := congrFun (congrFun hC_mul_inv i) i
        rw [hC_diag, Matrix.diagonal_mul, hCi0, zero_mul, Matrix.one_apply_eq] at hi
        exact zero_ne_one hi
      rw [(mul_eq_zero.mp h0).resolve_left hCi, Matrix.diagonal_apply_ne _ hij]
  have hd_one : ∀ k : Fin (m + 1), C k k = 1 := fun k ↦ by
    have hk_prod := congrFun (congrFun hC_mul_inv k) k
    rw [hC_diag, hC_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq] at hk_prod
    have hk_col : (R₂⁻¹ * R₁) k k = 1 := by
      have h1 : (R₂⁻¹ * (R₁ * R₁⁻¹)) k 0 = R₂⁻¹ k 0 := by
        rw [Matrix.mul_nonsing_inv _ hR₁.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hC_inv, Matrix.diagonal_mul, hR₁.2 k, hR₂.2 k, mul_one] at h1
      exact h1
    rwa [hk_col, mul_one] at hk_prod
  have hdiag1 : Matrix.diagonal (fun k ↦ C k k) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_one i]
    · simp [hij]
  rw [hR₂_eq, hdiag1, Matrix.mul_one]

/-! ### Moments, resolvent, orthogonality (`\label{prop}`), and `\label{lem:jac1}` -/

/-- The `d`-th complex spectral moment `∑ l, r l * lam l ^ d`. -/
def complexMoment {n : ℕ} (lam r : Fin n → ℂ) (d : ℕ) : ℂ :=
  ∑ l : Fin n, r l * lam l ^ d

/-- Definitional unfolding of `complexMoment`. -/
theorem complexMoment_def {n : ℕ} (lam r : Fin n → ℂ) (d : ℕ) :
    complexMoment lam r d = ∑ l : Fin n, r l * lam l ^ d := rfl

@[simp]
theorem complexMoment_zero {n : ℕ} (lam r : Fin n → ℂ) :
    complexMoment lam r 0 = ∑ l : Fin n, r l := by
  simp [complexMoment_def]

/-- The `k × k` Hankel moment matrix with `(i, j)` entry `complexMoment lam r (i + j)`. -/
def hankelMat {n : ℕ} (lam r : Fin n → ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ complexMoment lam r (i.1 + j.1)

/-- Definitional entry formula for `hankelMat`. -/
@[simp]
theorem hankelMat_apply {n : ℕ} (lam r : Fin n → ℂ) (k : ℕ) (i j : Fin k) :
    hankelMat lam r k i j = complexMoment lam r (i.1 + j.1) := rfl

/-- The `k`-th Hankel moment determinant `det (hankelMat lam r k)`. -/
def hankelDet {n : ℕ} (lam r : Fin n → ℂ) (k : ℕ) : ℂ :=
  (hankelMat lam r k).det

/-- Definitional unfolding of `hankelDet`. -/
theorem hankelDet_def {n : ℕ} (lam r : Fin n → ℂ) (k : ℕ) :
    hankelDet lam r k = (hankelMat lam r k).det := rfl

@[simp]
theorem hankelDet_zero {n : ℕ} (lam r : Fin n → ℂ) :
    hankelDet lam r 0 = 1 := by
  rw [hankelDet_def, Matrix.det_isEmpty]

@[simp]
theorem hankelDet_one {n : ℕ} (lam r : Fin n → ℂ) :
    hankelDet lam r 1 = ∑ l : Fin n, r l := by
  rw [hankelDet_def, Matrix.det_fin_one, hankelMat_apply, Fin.val_zero, add_zero,
    complexMoment_zero]

/-- Full `(n × n)` Hankel determinant identity:
`hankelDet lam r n = (Matrix.vandermonde lam).det ^ 2 * ∏ l, r l`. -/
theorem hankelDet_full_eq_vandermonde_sq_mul_prod {n : ℕ} (lam r : Fin n → ℂ) :
    hankelDet lam r n = (Matrix.vandermonde lam).det ^ 2 * ∏ l : Fin n, r l := by
  have hfac : hankelMat lam r n =
      (Matrix.vandermonde lam)ᵀ * Matrix.diagonal r * Matrix.vandermonde lam := by
    ext i j
    rw [hankelMat_apply, complexMoment_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.vandermonde_apply, pow_add]
    ring
  rw [hankelDet_def, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  ring

private lemma conj_diagonal_pow {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : IsUnit R.det)
    (lam : Fin n → ℂ) (k : ℕ) :
    (R * Matrix.diagonal lam * R⁻¹) ^ k = R * Matrix.diagonal (fun i ↦ lam i ^ k) * R⁻¹ := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv _ hR]
  | succ k ih =>
    calc
      (R * Matrix.diagonal lam * R⁻¹) ^ (k + 1)
          = (R * Matrix.diagonal (fun i ↦ lam i ^ k) * R⁻¹) *
              (R * Matrix.diagonal lam * R⁻¹) := by rw [pow_succ, ih]
      _ = R * (Matrix.diagonal (fun i ↦ lam i ^ k) * (R⁻¹ * R) *
            Matrix.diagonal lam) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R * (Matrix.diagonal (fun i ↦ lam i ^ k) * Matrix.diagonal lam) * R⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]
      _ = R * Matrix.diagonal (fun i ↦ lam i ^ (k + 1)) * R⁻¹ := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [pow_succ]

/-- Moment identity (`\label{eq:Taylor_exps}`): for any canonical eigenbasis decomposition
`tridiagMat a b = R * Matrix.diagonal lam * R⁻¹`, the `(0, 0)` entry of `(tridiagMat a b) ^ k`
equals `∑ i, R 0 i * lam i ^ k`. -/
theorem tridiagMat_pow_zero_zero_eq_moment {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    (k : ℕ) :
    (tridiagMat a b ^ k) 0 0 = ∑ i : Fin (m + 1), R 0 i * lam i ^ k := by
  rw [hT, conj_diagonal_pow hR.1 lam k, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, hR.2 i, mul_one]

/-- Resolvent `(0, 0)` generating-function identity (`((I - z T)⁻¹)_{0,0} = ∑_i r_i / (1 - z λ_i)`)
underlying the Taylor expansion in Section 3. -/
theorem resolvent_tridiagMat_zero_zero_eq {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    {z : ℂ} (hz : ∀ i : Fin (m + 1), 1 - z * lam i ≠ 0) :
    (1 - z • tridiagMat a b)⁻¹ 0 0 = ∑ i : Fin (m + 1), R 0 i / (1 - z * lam i) := by
  let d : Fin (m + 1) → ℂ := fun i ↦ 1 - z * lam i
  have h1 : 1 - z • tridiagMat a b = R * Matrix.diagonal d * R⁻¹ := by
    have hdiag : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - z • Matrix.diagonal lam =
        Matrix.diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [hij, d]
    calc
      1 - z • tridiagMat a b
          = R * 1 * R⁻¹ - R * (z • Matrix.diagonal lam) * R⁻¹ := by
              rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hR.1, hT, Matrix.mul_smul,
                Matrix.smul_mul]
      _ = R * (1 - z • Matrix.diagonal lam) * R⁻¹ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = R * Matrix.diagonal d * R⁻¹ := by rw [hdiag]
  have hmul : (1 - z • tridiagMat a b) *
      (R * Matrix.diagonal (fun i ↦ (d i)⁻¹) * R⁻¹) = 1 := by
    rw [h1]
    have hd1 : Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ (hz i)
      · simp [hij]
    calc
      (R * Matrix.diagonal d * R⁻¹) * (R * Matrix.diagonal (fun i ↦ (d i)⁻¹) * R⁻¹)
          = R * (Matrix.diagonal d * (R⁻¹ * R) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * R⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = R * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * R⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hR.1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = R * 1 * R⁻¹ := by rw [hd1]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hR.1]
  rw [Matrix.inv_eq_right_inv hmul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, hR.2 i, mul_one, div_eq_mul_inv]

private lemma aeval_conj_diagonal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : IsUnit R.det)
    (lam : Fin n → ℂ) (ψ : ℂ[X]) :
    Polynomial.aeval (R * Matrix.diagonal lam * R⁻¹) ψ =
      R * Matrix.diagonal (fun l ↦ ψ.eval (lam l)) * R⁻¹ := by
  induction ψ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    have hdiag : Matrix.diagonal (fun l ↦ (p + q).eval (lam l)) =
        Matrix.diagonal (fun l ↦ p.eval (lam l)) +
          Matrix.diagonal (fun l ↦ q.eval (lam l)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, conj_diagonal_pow hR lam k, ← Algebra.smul_def,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Expressing every row of a diagonalizing matrix `R` of `tridiagMat a b` in terms of its first
row and the leading characteristic polynomials
(`\mathbf{r}_{j+1}^t = \mathbf{r}_1^t \chi_j(\Lambda)`). -/
theorem eigenbasis_apply_eq_first_row_mul_leadingCharpoly {m : ℕ} {a : Fin (m + 1) → ℂ}
    {b : Fin m → ℂ} {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsUnit R.det) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    (j l : Fin (m + 1)) :
    R j l = R 0 l * (leadingCharpoly a b (fun _ ↦ 1) j.1 j.2.le).eval (lam l) := by
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq; simp
  · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
    have hjm : j.1 ≤ m := by omega
    let χ := leadingCharpoly a b (fun _ ↦ 1) j.1 (Nat.le_succ_of_le hjm)
    have hvec := vecMul_single_zero_aeval_leadingCharpoly a b (fun _ ↦ 1) hj1 hjm
    simp only [Finset.prod_const_one, one_smul] at hvec
    have hmulR : ((Pi.single 0 1 ᵥ* Polynomial.aeval (tridiagMat a b) χ) ᵥ* R) l =
        (Pi.single j 1 ᵥ* R) l := by
      have hj_fin : (⟨j.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
      rw [tridiagMat_def, hvec, hj_fin]
    have hlhs : ((Pi.single 0 1 ᵥ* Polynomial.aeval (tridiagMat a b) χ) ᵥ* R) l =
        R 0 l * χ.eval (lam l) := by
      rw [Matrix.vecMul_vecMul, hT, aeval_conj_diagonal hR lam χ, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hR, Matrix.mul_one, Matrix.vecMul_apply_eq_sum,
        Finset.sum_eq_single 0]
      · rw [Pi.single_eq_same, one_mul, Matrix.mul_diagonal]
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hrhs : (Pi.single j 1 ᵥ* R) l = R j l := by
      rw [Matrix.vecMul_apply_eq_sum, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, one_mul]
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hlhs, hrhs] at hmulR
    exact hmulR.symm

/-- Expressing every column of `R⁻¹` for a canonical eigenbasis `R` of `tridiagMat a b` in terms of
the leading characteristic polynomials and subdiagonal products. -/
theorem subdiagProd_mul_inv_eigenbasis_apply_eq_leadingCharpoly {m : ℕ} {a : Fin (m + 1) → ℂ}
    {b : Fin m → ℂ} {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    (k l : Fin (m + 1)) :
    (∏ t : Fin k.1, b ⟨m - 1 - t.1, by omega⟩) * R⁻¹ l k =
      (leadingCharpoly a b (fun _ ↦ 1) k.1 k.2.le).eval (lam l) := by
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    have hprod1 : (∏ t : Fin (0 : Fin (m + 1)).1, b ⟨m - 1 - t.1, by omega⟩) = 1 :=
      Finset.prod_eq_one fun t _ ↦ Fin.elim0 t
    rw [hprod1, one_mul, hR.2 l]; simp
  · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
    have hkm : k.1 ≤ m := by omega
    let χ := leadingCharpoly a b (fun _ ↦ 1) k.1 (Nat.le_succ_of_le hkm)
    have hcol := aeval_leadingCharpoly_mulVec_single_zero a b (fun _ ↦ 1) hk1 hkm
    have hmulL : (R⁻¹ *ᵥ (Polynomial.aeval (tridiagMat a b) χ *ᵥ Pi.single 0 1)) l =
        (R⁻¹ *ᵥ ((∏ t : Fin k.1, b ⟨m - 1 - t.1, by omega⟩) • Pi.single k 1)) l := by
      have hk_fin : (⟨k.1, by omega⟩ : Fin (m + 1)) = k := Fin.ext rfl
      rw [tridiagMat_def, hcol, hk_fin]
    have hlhs : (R⁻¹ *ᵥ (Polynomial.aeval (tridiagMat a b) χ *ᵥ Pi.single 0 1)) l =
        χ.eval (lam l) := by
      rw [Matrix.mulVec_mulVec, hT, aeval_conj_diagonal hR.1 lam χ, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR.1, Matrix.one_mul,
        Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single 0]
      · rw [Pi.single_eq_same, mul_one, Matrix.diagonal_mul, hR.2 l, mul_one]
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hrhs : (R⁻¹ *ᵥ ((∏ t : Fin k.1, b ⟨m - 1 - t.1, by omega⟩) • Pi.single k 1)) l =
        (∏ t : Fin k.1, b ⟨m - 1 - t.1, by omega⟩) * R⁻¹ l k := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
        Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one]
      · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hlhs, hrhs] at hmulL
    exact hmulL.symm

/-- Complex polynomial orthogonality relation (`\label{eq:lem235}`) for the leading characteristic
polynomials of `tridiagMat a b` against the canonical spectral weights `r = R 0`. -/
theorem sum_mul_leadingCharpoly_eval_eq {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) :
    ∑ l : Fin (m + 1),
        R 0 l * (leadingCharpoly a b (fun _ ↦ 1) j (by omega)).eval (lam l) *
          (leadingCharpoly a b (fun _ ↦ 1) k (by omega)).eval (lam l) =
      if j = k then ∏ t : Fin j, b ⟨m - 1 - t.1, by omega⟩ else 0 := by
  let jf : Fin (m + 1) := ⟨j, by omega⟩
  let kf : Fin (m + 1) := ⟨k, by omega⟩
  have hterm : ∀ l : Fin (m + 1),
      R 0 l * (leadingCharpoly a b (fun _ ↦ 1) j (by omega)).eval (lam l) *
          (leadingCharpoly a b (fun _ ↦ 1) k (by omega)).eval (lam l) =
        (∏ t : Fin k, b ⟨m - 1 - t.1, by omega⟩) * (R jf l * R⁻¹ l kf) := fun l ↦ by
    have h1 := eigenbasis_apply_eq_first_row_mul_leadingCharpoly hR.1 hT jf l
    have h2 := subdiagProd_mul_inv_eigenbasis_apply_eq_leadingCharpoly hR hT kf l
    dsimp [jf, kf] at h1 h2
    rw [← h1, ← h2]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have horth : ∑ l : Fin (m + 1), R jf l * R⁻¹ l kf = (1 : Matrix _ _ ℂ) jf kf := by
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hR.1]
  rw [horth]
  by_cases hjk : j = k
  · subst hjk; simp [jf, kf]
  · have hne : jf ≠ kf := fun h ↦ hjk (congrArg Fin.val h)
    simp [hjk, hne]

/-- General Hankel determinant identity from monic polynomial orthogonality: if `p_0, ..., p_{k-1}`
are monic of degree `0, ..., k - 1` and orthogonal with diagonal weights `d_j`, then
`hankelDet lam r k = ∏ j, d j`. -/
theorem hankelDet_eq_prod_diag_of_orthog {n k : ℕ} (lam r : Fin n → ℂ)
    (p : Fin k → ℂ[X]) (d : Fin k → ℂ)
    (hdeg : ∀ j : Fin k, (p j).natDegree = j.1)
    (hmonic : ∀ j : Fin k, (p j).Monic)
    (horth : ∀ i j : Fin k,
      ∑ l : Fin n, r l * (p i).eval (lam l) * (p j).eval (lam l) =
        if i = j then d i else 0) :
    hankelDet lam r k = ∏ j : Fin k, d j := by
  let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ (p j).coeff i.1
  let V : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun l i ↦ lam l ^ i.1
  let W : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun l j ↦ (p j).eval (lam l)
  have hVU : V * U = W := by
    ext l j; rw [Matrix.mul_apply]; dsimp [V, U, W]
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hdeg j).le j.2),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hH : hankelMat lam r k = Vᵀ * Matrix.diagonal r * V := by
    ext i j; rw [hankelMat_apply, complexMoment_def, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; dsimp [V]; rw [pow_add]; ring
  have hUHU : Uᵀ * hankelMat lam r k * U = Matrix.diagonal d := by
    have hprod : Uᵀ * (Vᵀ * Matrix.diagonal r * V) * U = Wᵀ * Matrix.diagonal r * W := by
      rw [← hVU, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hH, hprod]; ext i j
    have hlhs : (Wᵀ * Matrix.diagonal r * W) i j =
        ∑ l : Fin n, r l * (p i).eval (lam l) * (p j).eval (lam l) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; dsimp [W]; ring
    rw [hlhs, horth i j]
    by_cases hij : i = j <;> simp [hij]
  have hdet := congrArg Matrix.det hUHU
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_matrixOfPolynomials p hdeg hmonic, one_mul, mul_one, Matrix.det_diagonal] at hdet
  exact hdet

/-- Exact Hankel determinant formula of order `k ≤ m + 1` for the canonical spectral weights
`R 0` of `tridiagMat a b`. -/
theorem hankelDet_first_row_eq_prod_subdiag {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹)
    {k : ℕ} (hk : k ≤ m + 1) :
    hankelDet lam (R 0) k =
      ∏ j : Fin k, ∏ t : Fin j.1, b ⟨m - 1 - t.1, by omega⟩ := by
  refine hankelDet_eq_prod_diag_of_orthog lam (R 0)
    (fun j : Fin k ↦ leadingCharpoly a b (fun _ ↦ 1) j.1 (by omega))
    (fun j : Fin k ↦ ∏ t : Fin j.1, b ⟨m - 1 - t.1, by omega⟩)
    (fun j ↦ leadingCharpoly_natDegree a b (fun _ ↦ 1) j.1 (by omega))
    (fun j ↦ leadingCharpoly_monic a b (fun _ ↦ 1) j.1 (by omega)) fun i j ↦ ?_
  rw [sum_mul_leadingCharpoly_eval_eq hR hT (j := i.1) (k := j.1) (by omega) (by omega)]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

private lemma prod_triangular_subdiag_eq_prod_pow {m : ℕ} (b : Fin m → ℂ) :
    (∏ j : Fin (m + 1), ∏ t : Fin j.1, b ⟨m - 1 - t.1, by omega⟩) =
      ∏ k : Fin m, b k ^ (k.1 + 1) := by
  induction m with
  | zero =>
    rw [Finset.prod_eq_one, Finset.prod_eq_one]
    · intro k _; exact Fin.elim0 k
    · intro j _; refine Finset.prod_eq_one fun t _ ↦ False.elim ?_
      have hj := j.2; have ht := t.2; omega
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    have hfirst : (∏ t : Fin (0 : Fin (m + 2)).1, b ⟨m + 1 - 1 - t.1, by omega⟩) = 1 :=
      Finset.prod_eq_one fun t _ ↦ Fin.elim0 t
    rw [hfirst, one_mul]
    have hstep : ∀ i : Fin (m + 1),
        (∏ t : Fin (i.succ).1, b ⟨m + 1 - 1 - t.1, by omega⟩) =
          b (Fin.last m) *
            ∏ t : Fin i.1, b (Fin.castSucc ⟨m - 1 - t.1, by omega⟩) := fun i ↦ by
      have hsucc : ∀ n : ℕ, (hn : n < m + 1) →
          (∏ t : Fin (n + 1), b ⟨m + 1 - 1 - t.1, by omega⟩) =
            b (Fin.last m) *
              ∏ t : Fin n, b (Fin.castSucc ⟨m - 1 - t.1, by omega⟩) := fun n hn ↦ by
        rw [Fin.prod_univ_succ]
        refine congrArg₂ HMul.hMul ?_ (Finset.prod_congr rfl fun t _ ↦ ?_)
        · exact congrArg b (Fin.ext (by simp))
        · exact congrArg b (Fin.ext (by simp; omega))
      exact hsucc i.1 i.2
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ih (fun k : Fin m ↦ b k.castSucc), Fin.prod_univ_castSucc, mul_comm]
    simp

/-- Polynomial-form Vandermonde--weight--subdiagonal identity (`\label{lem:jac1}`): for any
canonical eigenbasis decomposition `tridiagMat a b = R * Matrix.diagonal lam * R⁻¹`,
`(Matrix.vandermonde lam).det ^ 2 * ∏ j, R 0 j = ∏ j : Fin m, b j ^ (j + 1)`. -/
theorem vandermonde_sq_mul_prod_r_eq_prod_b {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) :
    (Matrix.vandermonde lam).det ^ 2 * (∏ j : Fin (m + 1), R 0 j) =
      ∏ j : Fin m, b j ^ (j.1 + 1) := by
  rw [← hankelDet_full_eq_vandermonde_sq_mul_prod,
    hankelDet_first_row_eq_prod_subdiag hR hT le_rfl,
    prod_triangular_subdiag_eq_prod_pow]

/-- Division-form Vandermonde--weight--subdiagonal identity (`\label{lem:jac1}`):
`(Matrix.vandermonde lam).det ^ 2 = (∏ j : Fin m, b j ^ (j + 1)) / ∏ j, R 0 j`. -/
theorem vandermonde_sq_eq_prod_b_div_prod_r {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) :
    (Matrix.vandermonde lam).det ^ 2 =
      (∏ j : Fin m, b j ^ (j.1 + 1)) / ∏ j : Fin (m + 1), R 0 j := by
  have hprod_ne : (∏ j : Fin (m + 1), R 0 j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ first_row_ne_zero_of_tridiagMat hR.1 hT j
  rw [eq_div_iff hprod_ne]
  exact vandermonde_sq_mul_prod_r_eq_prod_b hR hT

/-! ### Three-term recurrences and tridiagonal uniqueness (`\label{theorem:bijection}`) -/

/-- Three-term row recurrence (`\label{eq:rec_ra}`) for `tridiagMat a b * R`. -/
theorem tridiagMat_mul_row_eq {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (j k : Fin (m + 1)) :
    (tridiagMat a b * R) j k =
      (if hj : 0 < j.1 then b ⟨m - j.1, by omega⟩ * R ⟨j.1 - 1, by omega⟩ k else 0) +
      a ⟨m - j.1, by omega⟩ * R j k +
      (if hj : j.1 < m then R ⟨j.1 + 1, by omega⟩ k else 0) := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ s : Fin (m + 1),
      tridiagMat a b j s * R s k =
        ((if s.1 + 1 = j.1 then tridiagMat a b j s * R s k else 0) +
          (if s = j then tridiagMat a b j s * R s k else 0)) +
        (if j.1 + 1 = s.1 then tridiagMat a b j s * R s k else 0) := fun s ↦ by
    by_cases h1 : s = j
    · subst h1
      have h2 : ¬ s.1 + 1 = s.1 := by omega
      simp only [h2, ↓reduceIte, zero_add, add_zero]
    · by_cases h2 : j.1 + 1 = s.1
      · have h3 : ¬ s.1 + 1 = j.1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, zero_add]
      · by_cases h3 : s.1 + 1 = j.1
        · simp only [h1, h2, h3, ↓reduceIte, add_zero]
        · have hne : j ≠ s := fun h ↦ h1 h.symm
          rw [tridiagMat_apply_eq_zero a b hne h2 h3, zero_mul]
          simp only [h1, h2, h3, ↓reduceIte, add_zero]
  have hsum : (∑ s : Fin (m + 1), tridiagMat a b j s * R s k) =
      ((∑ s : Fin (m + 1), if s.1 + 1 = j.1 then tridiagMat a b j s * R s k else 0) +
        (∑ s : Fin (m + 1), if s = j then tridiagMat a b j s * R s k else 0)) +
      (∑ s : Fin (m + 1), if j.1 + 1 = s.1 then tridiagMat a b j s * R s k else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ hsplit s
  rw [hsum]
  congr 1
  · congr 1
    · split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · have hsub : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).1 + 1 = j.1 := by dsimp; omega
          simp only [hsub, ↓reduceIte, tridiagMat_subdiag a b hsub]
          congr 2; ext; dsimp; omega
        · intro s _ hne
          have hns : ¬ s.1 + 1 = j.1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp only [hns, ↓reduceIte]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hns : ¬ s.1 + 1 = j.1 := by omega
        simp only [hns, ↓reduceIte]
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, tridiagMat_diag]
        congr 2; ext; simp [Fin.val_rev]
      · intro s _ hne; simp only [hne, ↓reduceIte]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
      · have hsup : j.1 + 1 = (⟨j.1 + 1, by omega⟩ : Fin (m + 1)).1 := rfl
        have hval : tridiagMat a b j ⟨j.1 + 1, by omega⟩ = 1 := tridiagMat_superdiag a b hsup
        simp only [↓reduceIte, hval, one_mul]
      · intro s _ hne
        have hns : ¬ j.1 + 1 = s.1 := fun h ↦ hne (Fin.ext h.symm)
        simp only [hns, ↓reduceIte]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hns : ¬ j.1 + 1 = s.1 := by omega
      simp only [hns, ↓reduceIte]

/-- Three-term column recurrence (`\label{eq:rec_rb}`) for `L * tridiagMat a b`. -/
theorem mul_tridiagMat_col_eq {m : ℕ} (a : Fin (m + 1) → ℂ) (b : Fin m → ℂ)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (k j : Fin (m + 1)) :
    (L * tridiagMat a b) k j =
      (if hj : 0 < j.1 then L k ⟨j.1 - 1, by omega⟩ else 0) +
      L k j * a ⟨m - j.1, by omega⟩ +
      (if hj : j.1 < m then L k ⟨j.1 + 1, by omega⟩ * b ⟨m - 1 - j.1, by omega⟩ else 0) := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ s : Fin (m + 1),
      L k s * tridiagMat a b s j =
        ((if s.1 + 1 = j.1 then L k s * tridiagMat a b s j else 0) +
          (if s = j then L k s * tridiagMat a b s j else 0)) +
        (if j.1 + 1 = s.1 then L k s * tridiagMat a b s j else 0) := fun s ↦ by
    by_cases h1 : s = j
    · subst h1
      have h2 : ¬ s.1 + 1 = s.1 := by omega
      simp only [h2, ↓reduceIte, zero_add, add_zero]
    · by_cases h2 : s.1 + 1 = j.1
      · have h3 : ¬ j.1 + 1 = s.1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
      · by_cases h3 : j.1 + 1 = s.1
        · simp only [h1, h2, h3, ↓reduceIte, zero_add]
        · rw [tridiagMat_apply_eq_zero a b h1 h2 h3, mul_zero]
          simp only [h1, h2, h3, ↓reduceIte, add_zero]
  have hsum : (∑ s : Fin (m + 1), L k s * tridiagMat a b s j) =
      ((∑ s : Fin (m + 1), if s.1 + 1 = j.1 then L k s * tridiagMat a b s j else 0) +
        (∑ s : Fin (m + 1), if s = j then L k s * tridiagMat a b s j else 0)) +
      (∑ s : Fin (m + 1), if j.1 + 1 = s.1 then L k s * tridiagMat a b s j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ hsplit s
  rw [hsum]
  congr 1
  · congr 1
    · split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · have hsup : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).1 + 1 = j.1 := by dsimp; omega
          simp only [hsup, ↓reduceIte, tridiagMat_superdiag a b hsup, mul_one]
        · intro s _ hne
          have hns : ¬ s.1 + 1 = j.1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp only [hns, ↓reduceIte]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hns : ¬ s.1 + 1 = j.1 := by omega
        simp only [hns, ↓reduceIte]
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, tridiagMat_diag]
        congr 2; ext; simp [Fin.val_rev]
      · intro s _ hne; simp only [hne, ↓reduceIte]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
      · have hsub : j.1 + 1 = (⟨j.1 + 1, by omega⟩ : Fin (m + 1)).1 := rfl
        have hval : tridiagMat a b ⟨j.1 + 1, by omega⟩ j = b ⟨m - 1 - j.1, by omega⟩ :=
          tridiagMat_subdiag a b hsub
        simp only [↓reduceIte, hval]
      · intro s _ hne
        have hns : ¬ j.1 + 1 = s.1 := fun h ↦ hne (Fin.ext h.symm)
        simp only [hns, ↓reduceIte]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hns : ¬ j.1 + 1 = s.1 := by omega
      simp only [hns, ↓reduceIte]

/-- Uniqueness of the tridiagonal matrix and canonical eigenbasis (`\label{theorem:bijection}`):
two normalized tridiagonal matrices with nonzero subdiagonal entries `b₁` admitting canonical
spectral decompositions with the same eigenvalues `lam` and the same first row `R₁ 0 = R₂ 0` have
identical entries and identical canonical eigenbases. -/
theorem tridiagMat_eq_of_canonical_first_row_eq {m : ℕ}
    {a₁ a₂ : Fin (m + 1) → ℂ} {b₁ b₂ : Fin m → ℂ}
    (hb₁ : ∀ j, b₁ j ≠ 0)
    {R₁ R₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR₁ : IsCanonicalEigenbasis R₁) (hR₂ : IsCanonicalEigenbasis R₂)
    (hT₁ : tridiagMat a₁ b₁ = R₁ * Matrix.diagonal lam * R₁⁻¹)
    (hT₂ : tridiagMat a₂ b₂ = R₂ * Matrix.diagonal lam * R₂⁻¹)
    (hfirst : R₁ 0 = R₂ 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ R₁ = R₂ ∧ tridiagMat a₁ b₁ = tridiagMat a₂ b₂ := by
  have hTR₁ : tridiagMat a₁ b₁ * R₁ = R₁ * Matrix.diagonal lam := by
    rw [hT₁, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR₁.1, Matrix.mul_one]
  have hTR₂ : tridiagMat a₂ b₂ * R₂ = R₂ * Matrix.diagonal lam := by
    rw [hT₂, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR₂.1, Matrix.mul_one]
  have hRT₁ : R₁⁻¹ * tridiagMat a₁ b₁ = Matrix.diagonal lam * R₁⁻¹ := by
    rw [hT₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR₁.1,
      Matrix.one_mul]
  have hRT₂ : R₂⁻¹ * tridiagMat a₂ b₂ = Matrix.diagonal lam * R₂⁻¹ := by
    rw [hT₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR₂.1,
      Matrix.one_mul]
  have hstep : ∀ n : ℕ, ∀ hn : n ≤ m,
      (∀ j ≤ n, ∀ hj : j < m + 1, ∀ k, R₁ ⟨j, hj⟩ k = R₂ ⟨j, hj⟩ k) ∧
      (∀ j ≤ n, ∀ hj : j < m + 1, ∀ k, R₁⁻¹ k ⟨j, hj⟩ = R₂⁻¹ k ⟨j, hj⟩) ∧
      (∀ j ≤ n, a₁ ⟨m - j, by omega⟩ = a₂ ⟨m - j, by omega⟩) ∧
      (∀ j, ∀ hj : j < n, b₁ ⟨m - 1 - j, by omega⟩ = b₂ ⟨m - 1 - j, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      have ha0 : a₁ ⟨m, by omega⟩ = a₂ ⟨m, by omega⟩ := by
        have h1 := congrFun (congrFun hT₁ 0) 0
        have h2 := congrFun (congrFun hT₂ 0) 0
        rw [tridiagMat_diag, Matrix.mul_apply] at h1 h2
        have hrev : (0 : Fin (m + 1)).rev = ⟨m, by omega⟩ := by ext; simp
        rw [hrev] at h1 h2
        rw [h1, h2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal, congrFun hfirst k, hR₁.2 k, hR₂.2 k]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj _ k; have hj0 : j = 0 := by omega
        subst hj0; exact congrFun hfirst k
      · intro j hj hjlt k; have hj0 : j = 0 := by omega
        subst hj0
        have h0eq : (⟨0, hjlt⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0eq, hR₁.2 k, hR₂.2 k]
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using ha0
      · intro j hj; omega
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨hR_prev, hL_prev, ha_prev, hb_prev⟩
      have hRn1 : ∀ k : Fin (m + 1), R₁ ⟨n + 1, by omega⟩ k = R₂ ⟨n + 1, by omega⟩ k := fun k ↦ by
        have h1 := congrFun (congrFun hTR₁ ⟨n, by omega⟩) k
        have h2 := congrFun (congrFun hTR₂ ⟨n, by omega⟩) k
        rw [tridiagMat_mul_row_eq, Matrix.mul_diagonal] at h1 h2
        have hlt : n < m := by omega
        simp only [hlt, ↓reduceDIte] at h1 h2
        have hprev_term :
            (if hj : 0 < n then b₁ ⟨m - n, by omega⟩ * R₁ ⟨n - 1, by omega⟩ k else 0) =
              (if hj : 0 < n then b₂ ⟨m - n, by omega⟩ * R₂ ⟨n - 1, by omega⟩ k else 0) := by
          split_ifs with hj
          · have hb_eq := hb_prev (n - 1) (by omega)
            have hidx : (⟨m - 1 - (n - 1), by omega⟩ : Fin m) = ⟨m - n, by omega⟩ := by
              ext; dsimp; omega
            rw [hidx] at hb_eq
            rw [hb_eq, hR_prev (n - 1) (by omega) (by omega) k]
          · rfl
        have hdiag_eq : a₁ ⟨m - n, by omega⟩ * R₁ ⟨n, by omega⟩ k =
            a₂ ⟨m - n, by omega⟩ * R₂ ⟨n, by omega⟩ k := by
          rw [ha_prev n le_rfl, hR_prev n le_rfl (by omega) k]
        have hrhs_eq : R₁ ⟨n, by omega⟩ k * lam k = R₂ ⟨n, by omega⟩ k * lam k := by
          rw [hR_prev n le_rfl (by omega) k]
        linear_combination h1 - h2 - hprev_term - hdiag_eq + hrhs_eq
      have hbn : b₁ ⟨m - 1 - n, by omega⟩ = b₂ ⟨m - 1 - n, by omega⟩ := by
        have h1 := congrFun (congrFun hT₁ ⟨n + 1, by omega⟩) ⟨n, by omega⟩
        have h2 := congrFun (congrFun hT₂ ⟨n + 1, by omega⟩) ⟨n, by omega⟩
        have hsub : (⟨n, by omega⟩ : Fin (m + 1)).1 + 1 =
            (⟨n + 1, by omega⟩ : Fin (m + 1)).1 := rfl
        rw [tridiagMat_subdiag a₁ b₁ hsub, Matrix.mul_apply] at h1
        rw [tridiagMat_subdiag a₂ b₂ hsub, Matrix.mul_apply] at h2
        rw [h1, h2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal, hRn1 k, hL_prev n le_rfl (by omega) k]
      have hLn1 : ∀ k : Fin (m + 1), R₁⁻¹ k ⟨n + 1, by omega⟩ = R₂⁻¹ k ⟨n + 1, by omega⟩ :=
        fun k ↦ by
          have h1 := congrFun (congrFun hRT₁ k) ⟨n, by omega⟩
          have h2 := congrFun (congrFun hRT₂ k) ⟨n, by omega⟩
          rw [mul_tridiagMat_col_eq, Matrix.diagonal_mul] at h1 h2
          have hlt : n < m := by omega
          simp only [hlt, ↓reduceDIte] at h1 h2
          have hprev_term :
              (if hj : 0 < n then R₁⁻¹ k ⟨n - 1, by omega⟩ else 0) =
                (if hj : 0 < n then R₂⁻¹ k ⟨n - 1, by omega⟩ else 0) := by
            split_ifs with hj
            · exact hL_prev (n - 1) (by omega) (by omega) k
            · rfl
          have hdiag_eq : R₁⁻¹ k ⟨n, by omega⟩ * a₁ ⟨m - n, by omega⟩ =
              R₂⁻¹ k ⟨n, by omega⟩ * a₂ ⟨m - n, by omega⟩ := by
            rw [hL_prev n le_rfl (by omega) k, ha_prev n le_rfl]
          have hrhs_eq : lam k * R₁⁻¹ k ⟨n, by omega⟩ = lam k * R₂⁻¹ k ⟨n, by omega⟩ := by
            rw [hL_prev n le_rfl (by omega) k]
          have hmul_eq : (R₁⁻¹ k ⟨n + 1, by omega⟩ - R₂⁻¹ k ⟨n + 1, by omega⟩) *
              b₁ ⟨m - 1 - n, by omega⟩ = 0 := by
            rw [← hbn] at h2
            linear_combination h1 - h2 - hprev_term - hdiag_eq + hrhs_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_right (hb₁ _))
      have han1 : a₁ ⟨m - (n + 1), by omega⟩ = a₂ ⟨m - (n + 1), by omega⟩ := by
        have h1 := congrFun (congrFun hT₁ ⟨n + 1, by omega⟩) ⟨n + 1, by omega⟩
        have h2 := congrFun (congrFun hT₂ ⟨n + 1, by omega⟩) ⟨n + 1, by omega⟩
        rw [tridiagMat_diag, Matrix.mul_apply] at h1 h2
        have hrev : (⟨n + 1, by omega⟩ : Fin (m + 1)).rev = ⟨m - (n + 1), by omega⟩ := by
          ext; simp [Fin.val_rev]
        rw [hrev] at h1 h2
        rw [h1, h2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal, hRn1 k, hLn1 k]
      refine ⟨fun j hj hjlt k ↦ ?_, fun j hj hjlt k ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjn : j ≤ n
        · exact hR_prev j hjn hjlt k
        · have heq : j = n + 1 := by omega
          subst heq; exact hRn1 k
      · by_cases hjn : j ≤ n
        · exact hL_prev j hjn hjlt k
        · have heq : j = n + 1 := by omega
          subst heq; exact hLn1 k
      · by_cases hjn : j ≤ n
        · exact ha_prev j hjn
        · have heq : j = n + 1 := by omega
          subst heq; exact han1
      · by_cases hjn : j < n
        · exact hb_prev j hjn
        · have heq : j = n := by omega
          subst heq; exact hbn
  rcases hstep m le_rfl with ⟨hR_all, _, ha_all, hb_all⟩
  have ha_eq : a₁ = a₂ := by
    ext i
    have h := ha_all (m - i.1) (by omega)
    have hidx : (⟨m - (m - i.1), by omega⟩ : Fin (m + 1)) = i := by ext; dsimp; omega
    rwa [hidx] at h
  have hb_eq : b₁ = b₂ := by
    ext j
    have h := hb_all (m - 1 - j.1) (by omega)
    have hidx : (⟨m - 1 - (m - 1 - j.1), by omega⟩ : Fin m) = j := by ext; dsimp; omega
    rwa [hidx] at h
  have hR_eq : R₁ = R₂ := by ext i k; exact hR_all i.1 (by omega) i.2 k
  exact ⟨ha_eq, hb_eq, hR_eq, by rw [ha_eq, hb_eq]⟩

end Papers.arxiv_2305_13184
