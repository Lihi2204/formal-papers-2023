module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v1), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2312_09667.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Eigenpairs of Corner-Perturbed 2-Toeplitz and Defect Capacitance Matrices

This module proves the Section 3 spectral characterizations of arXiv:2312.09667v1 under standard
Lean axioms, together with formal counterexamples for the boundary cases recorded in
`README.md#formalization-notes`:

- Bridge between `scaledChebyshevPoly` in `ℝ[X]` and `Polynomial.Chebyshev.U`.
- Proposition 3.1: exact `ℝ[X]` characteristic polynomial formulas `(3.4)`–`(3.5)` for
  `oddTwoToeplitz` and `evenTwoToeplitz` and their Chebyshev `U_k` evaluation corollaries.
- Simplicity of eigenvalues (`finrank ≤ 1` eigenspaces, injective spectral values, and separable
  characteristic polynomials) for symmetric tridiagonal matrices with non-vanishing off-diagonal
  entries, specialized to `capacitanceMatrix` and `defectCapacitanceMatrix`.
- Proposition 3.2: explicit eigenvector formulas `(3.8)`–`(3.9)` for `oddTwoToeplitz` and
  `evenTwoToeplitz` when `λ ≠ α`, accompanied by counterexamples showing `x = 0` when `λ = α`.
- Non-eigenvalue theorem proving `alphaParam s₁ s₂` is never an eigenvalue of
  `defectCapacitanceMatrix m s₁ s₂` for `1 ≤ m` and `0 < s₁ < s₂`.
- Proposition 3.3: mirror-symmetric/antisymmetric eigenvector decomposition `(3.10)` of
  `defectCapacitanceMatrix`, proving `x ∈ span {1} ↔ λ = 0` with `σ = 0`, accompanied by a
  counterexample refuting `σ = 1` at `λ = 0`.
-/

public section

namespace Papers.arxiv_2312_09667

open Matrix Polynomial
open scoped BigOperators

/-! ## Private Tridiagonal Entry and `mulVec` Helpers -/

private theorem oddTwoToeplitz_eq_zero_of_dist {k : ℕ} (a b α β₁ β₂ : ℝ)
    {i j : Fin (2 * k + 1)} (hij : i ≠ j) (h12 : i.1 + 1 ≠ j.1) (h21 : j.1 + 1 ≠ i.1) :
    oddTwoToeplitz k a b α β₁ β₂ i j = 0 := by simp [oddTwoToeplitz_apply, hij, h12, h21]

private theorem evenTwoToeplitz_eq_zero_of_dist {k : ℕ} (a b α β₁ β₂ : ℝ)
    {i j : Fin (2 * k)} (hij : i ≠ j) (h12 : i.1 + 1 ≠ j.1) (h21 : j.1 + 1 ≠ i.1) :
    evenTwoToeplitz k a b α β₁ β₂ i j = 0 := by simp [evenTwoToeplitz_apply, hij, h12, h21]

private theorem oddTwoToeplitz_superdiag {k : ℕ} (a b α β₁ β₂ : ℝ) {r : ℕ} (hr : r < 2 * k) :
    oddTwoToeplitz k a b α β₁ β₂ ⟨r, by omega⟩ ⟨r + 1, by omega⟩ =
      if Even r then β₁ else β₂ := by
  have hne : (⟨r, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨r + 1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [oddTwoToeplitz_apply, hne]

private theorem oddTwoToeplitz_subdiag {k : ℕ} (a b α β₁ β₂ : ℝ) {r : ℕ} (hr : r < 2 * k) :
    oddTwoToeplitz k a b α β₁ β₂ ⟨r + 1, by omega⟩ ⟨r, by omega⟩ =
      if Even r then β₁ else β₂ := by
  have hne : (⟨r + 1, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨r, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [oddTwoToeplitz_apply, hne, show ¬ (r + 1 + 1 = r) by omega]

private theorem evenTwoToeplitz_superdiag {k : ℕ} (a b α β₁ β₂ : ℝ) {r : ℕ} (hr : r + 1 < 2 * k) :
    evenTwoToeplitz k a b α β₁ β₂ ⟨r, by omega⟩ ⟨r + 1, by omega⟩ =
      if Even r then β₁ else β₂ := by
  have hne : (⟨r, by omega⟩ : Fin (2 * k)) ≠ ⟨r + 1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [evenTwoToeplitz_apply, hne]

private theorem evenTwoToeplitz_subdiag {k : ℕ} (a b α β₁ β₂ : ℝ) {r : ℕ} (hr : r + 1 < 2 * k) :
    evenTwoToeplitz k a b α β₁ β₂ ⟨r + 1, by omega⟩ ⟨r, by omega⟩ =
      if Even r then β₁ else β₂ := by
  have hne : (⟨r + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨r, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [evenTwoToeplitz_apply, hne, show ¬ (r + 1 + 1 = r) by omega]

private theorem tridiagonal_mulVec_zero {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (htri : ∀ i j : Fin n, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → M i j = 0) (v : Fin n → ℝ) :
    (M *ᵥ v) ⟨0, by omega⟩ =
      M ⟨0, by omega⟩ ⟨0, by omega⟩ * v ⟨0, by omega⟩ +
        M ⟨0, by omega⟩ ⟨1, by omega⟩ * v ⟨1, by omega⟩ := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ {i0, i1}) fun j _ hj ↦ ?_).symm.trans
    (Finset.sum_pair h01)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [htri i0 j (Ne.symm hj.1) (fun h ↦ hj.2 (Fin.ext h.symm)) (by dsimp [i0]; omega), zero_mul]

private theorem tridiagonal_mulVec_interior {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (htri : ∀ i j : Fin n, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → M i j = 0)
    (v : Fin n → ℝ) {r : ℕ} (hr0 : 0 < r) (hrn : r + 1 < n) :
    (M *ᵥ v) ⟨r, by omega⟩ =
      M ⟨r, by omega⟩ ⟨r - 1, by omega⟩ * v ⟨r - 1, by omega⟩ +
        M ⟨r, by omega⟩ ⟨r, by omega⟩ * v ⟨r, by omega⟩ +
        M ⟨r, by omega⟩ ⟨r + 1, by omega⟩ * v ⟨r + 1, by omega⟩ := by
  classical
  let iP : Fin n := ⟨r - 1, by omega⟩; let iC : Fin n := ⟨r, by omega⟩
  let iN : Fin n := ⟨r + 1, by omega⟩
  have hPC : iP ≠ iC := fun h ↦ by have := congrArg Fin.val h; dsimp [iP, iC] at this; omega
  have hPN : iP ≠ iN := fun h ↦ by have := congrArg Fin.val h; dsimp [iP, iN] at this; omega
  have hCN : iC ≠ iN := fun h ↦ by have := congrArg Fin.val h; dsimp [iC, iN] at this; omega
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ {iP, iC, iN}) fun j _ hj ↦ ?_).symm.trans (by
    rw [Finset.sum_insert (by simp [hPC, hPN]), Finset.sum_insert (by simp [hCN]),
      Finset.sum_singleton, add_assoc])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [htri iC j (Ne.symm hj.2.1) (fun h ↦ hj.2.2 (Fin.ext h.symm))
    (fun h ↦ hj.1 (Fin.ext (by dsimp [iP, iC] at *; omega))), zero_mul]

private theorem tridiagonal_mulVec_last {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (htri : ∀ i j : Fin n, i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 → M i j = 0) (v : Fin n → ℝ) :
    (M *ᵥ v) ⟨n - 1, by omega⟩ =
      M ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ * v ⟨n - 2, by omega⟩ +
        M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * v ⟨n - 1, by omega⟩ := by
  classical
  let iP : Fin n := ⟨n - 2, by omega⟩; let iL : Fin n := ⟨n - 1, by omega⟩
  have hPL : iP ≠ iL := fun h ↦ by have := congrArg Fin.val h; dsimp [iP, iL] at this; omega
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ {iP, iL}) fun j _ hj ↦ ?_).symm.trans
    (Finset.sum_pair hPL)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have hjN := j.2
  rw [htri iL j (Ne.symm hj.2) (by dsimp [iL]; omega)
    (fun h ↦ hj.1 (Fin.ext (by dsimp [iP, iL] at *; omega))), zero_mul]

/-! ## Scaled Chebyshev Polynomials and Chebyshev `U_k` Evaluation -/

private theorem scaledChebyshevPoly_nat_eval {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (α x : ℝ) (n : ℕ) :
    (scaledChebyshevPoly (n : ℤ) α β₁ β₂).eval x =
      (β₁ * β₂) ^ n * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (yMap β₁ β₂ (x - α)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [Polynomial.Chebyshev.U_zero]
    · rw [zero_add]
      simp only [Nat.cast_one, scaledChebyshevPoly_one, Polynomial.Chebyshev.U_one, yMap_apply,
        pow_one, eval_sub, eval_pow, eval_X, eval_C, eval_mul, eval_ofNat]
      field_simp; ring
    · have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hcast2 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      rw [hcast2, scaledChebyshevPoly_add_two (by omega), Polynomial.Chebyshev.U_add_two]
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
      rw [← hcast1, ih1, ih0, yMap_apply]
      field_simp; ring

/-- Evaluation of `scaledChebyshevPoly k α β₁ β₂` at `x` equals `(β₁ β₂)^k U_k(y(x - α))` for all
`k ≥ -1` whenever `β₁ ≠ 0` and `β₂ ≠ 0`. -/
theorem scaledChebyshevPoly_eval_eq_chebyshev_U {k : ℤ} (hk : -1 ≤ k) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (α x : ℝ) :
    (scaledChebyshevPoly k α β₁ β₂).eval x =
      (β₁ * β₂) ^ k * (Polynomial.Chebyshev.U ℝ k).eval (yMap β₁ β₂ (x - α)) := by
  rcases eq_or_lt_of_le hk with rfl | hk0
  · simp [Polynomial.Chebyshev.U_neg_one]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    rw [zpow_natCast]
    exact scaledChebyshevPoly_nat_eval hβ₁ hβ₂ α x n

/-! ## Proposition 3.1: Characteristic Polynomials of Corner-Perturbed 2-Toeplitz Matrices -/

private theorem charmatrix_submatrix {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin m ↪ Fin n) :
    M.charmatrix.submatrix f f = (M.submatrix f f).charmatrix := by
  ext i j : 2
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · have hfij : f i ≠ f j := fun h ↦ hij (f.injective h)
    simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hfij]

private theorem tridiagonal_charpoly_succ_succ {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (γ : ℝ)
    (hrow : ∀ j : Fin (n + 2), j.1 < n → M (Fin.last (n + 1)) j = 0)
    (hcol : ∀ i : Fin (n + 2), i.1 < n → M i (Fin.last (n + 1)) = 0)
    (hsub : M (Fin.last (n + 1)) ⟨n, by omega⟩ = γ)
    (hsup : M ⟨n, by omega⟩ (Fin.last (n + 1)) = γ) :
    M.charpoly =
      (X - C (M (Fin.last (n + 1)) (Fin.last (n + 1)))) *
        (M.submatrix Fin.castSucc Fin.castSucc).charpoly -
      C (γ ^ 2) *
        (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).charpoly := by
  classical
  change M.charmatrix.det = _
  rw [Matrix.det_succ_row M.charmatrix (Fin.last (n + 1))]
  let j₀ : Fin (n + 2) := ⟨n, by omega⟩
  let j₁ : Fin (n + 2) := Fin.last (n + 1)
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
  have hlast_succAbove : (Fin.last (n + 1)).succAbove = Fin.castSucc := Fin.succAbove_last
  rw [(Finset.sum_subset (Finset.subset_univ {j₀, j₁}) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hjlt : j.1 < n := by
        have := j.2
        have hne0 : j.1 ≠ n := fun h ↦ hj.1 (Fin.ext h)
        have hne1 : j.1 ≠ n + 1 := fun h ↦ hj.2 (Fin.ext h)
        omega
      have hjne : Fin.last (n + 1) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [Matrix.charmatrix_apply_ne M (Fin.last (n + 1)) j hjne, hrow j hjlt,
        map_zero, neg_zero, mul_zero, zero_mul]).symm.trans (Finset.sum_pair hj₀₁)]
  have hpow1 : (-1 : ℝ[X]) ^ ((Fin.last (n + 1) : ℕ) + (j₁ : ℕ)) = 1 := by
    simp only [j₁, Fin.val_last]; exact Even.neg_one_pow ⟨n + 1, rfl⟩
  have hpow0 : (-1 : ℝ[X]) ^ ((Fin.last (n + 1) : ℕ) + (j₀ : ℕ)) = -1 := by
    simp only [j₀, Fin.val_last]; exact Odd.neg_one_pow ⟨n, by omega⟩
  have hsub1_det :
      (M.charmatrix.submatrix (Fin.last (n + 1)).succAbove j₁.succAbove).det =
        (M.submatrix Fin.castSucc Fin.castSucc).charpoly := by
    simp only [j₁, hlast_succAbove]
    change (M.charmatrix.submatrix Fin.castSuccEmb Fin.castSuccEmb).det =
      (M.submatrix Fin.castSuccEmb Fin.castSuccEmb).charmatrix.det
    rw [charmatrix_submatrix]
  have hminor0 :
      (M.charmatrix.submatrix (Fin.last (n + 1)).succAbove j₀.succAbove).det =
        -C γ *
          (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).charpoly := by
    let B := M.charmatrix.submatrix (Fin.last (n + 1)).succAbove j₀.succAbove
    change B.det = _
    rw [Matrix.det_succ_column B (Fin.last n)]
    have hj0_last : j₀.succAbove (Fin.last n) = Fin.last (n + 1) :=
      Fin.ext (by simp [j₀, Fin.succAbove, Fin.lt_def])
    rw [Finset.sum_eq_single (Fin.last n)
      (fun i _ hi ↦ by
        have hilt : i.1 < n := by
          have := i.2; have hne : i.1 ≠ n := fun h ↦ hi (Fin.ext h); omega
        have hne_i : (Fin.last (n + 1)).succAbove i ≠ Fin.last (n + 1) := by
          rw [hlast_succAbove]; intro h; have := congrArg Fin.val h; simp at this; omega
        have hBi : B i (Fin.last n) = 0 := by
          simp only [B, Matrix.submatrix_apply, hj0_last]
          rw [Matrix.charmatrix_apply_ne M _ _ hne_i, hlast_succAbove, hcol i.castSucc hilt,
            map_zero, neg_zero]
        rw [hBi, mul_zero, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hpowB : (-1 : ℝ[X]) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
      simp only [Fin.val_last]; exact Even.neg_one_pow ⟨n, rfl⟩
    have hBlast : B (Fin.last n) (Fin.last n) = -C γ := by
      simp only [B, Matrix.submatrix_apply, hj0_last, hlast_succAbove]
      have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [Matrix.charmatrix_apply_ne M _ _ hne]
      have harg : (Fin.last n).castSucc = ⟨n, by omega⟩ := Fin.ext (by simp)
      rw [harg, hsup]
    have hj0_cast : ∀ r : Fin n, j₀.succAbove r.castSucc = r.castSucc.castSucc := fun r ↦
      Fin.ext (by have hr := r.2; simp [j₀, Fin.succAbove, Fin.lt_def, hr])
    have hBsub : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
        (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).charmatrix := by
      ext r s : 2
      simp only [B, Matrix.submatrix_apply, Fin.succAbove_last, hlast_succAbove, hj0_cast]
      by_cases hrs : r = s
      · subst hrs; simp [Matrix.charmatrix_apply_eq]
      · have hne : r.castSucc.castSucc ≠ s.castSucc.castSucc :=
          fun h ↦ hrs (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
        simp [Matrix.charmatrix_apply_ne _ _ _ hrs, Matrix.charmatrix_apply_ne _ _ _ hne]
    rw [hpowB, one_mul, hBlast, hBsub]; rfl
  have hMj0 : M.charmatrix (Fin.last (n + 1)) j₀ = -C γ := by
    rw [Matrix.charmatrix_apply_ne M _ _ hj₀₁.symm, hsub]
  have hMj1 : M.charmatrix (Fin.last (n + 1)) j₁ =
      X - C (M (Fin.last (n + 1)) (Fin.last (n + 1))) := Matrix.charmatrix_apply_eq _ _
  rw [hpow0, hMj0, hminor0, hpow1, hMj1, hsub1_det]; simp only [map_pow]; ring

private theorem oddTwoToeplitz_succ_charpoly_rec (k : ℕ) (a b α β₁ β₂ : ℝ) :
    (oddTwoToeplitz (k + 1) a b α β₁ β₂).charpoly =
      (X - C (α + b)) * (evenTwoToeplitz (k + 1) a 0 α β₁ β₂).charpoly -
        C (β₂ ^ 2) * (oddTwoToeplitz k a 0 α β₁ β₂).charpoly := by
  let M : Matrix (Fin ((2 * k + 1) + 2)) (Fin ((2 * k + 1) + 2)) ℝ :=
    oddTwoToeplitz (k + 1) a b α β₁ β₂
  change M.charpoly = _; rw [tridiagonal_charpoly_succ_succ M β₂]
  · have hdiag : M (Fin.last (2 * k + 2)) (Fin.last (2 * k + 2)) = α + b := by
      dsimp only [M]; rw [oddTwoToeplitz_apply]; simp only [↓reduceIte, Fin.val_last]
      split_ifs <;> first | contradiction | omega | ring
    have hsub1 : M.submatrix Fin.castSucc Fin.castSucc = evenTwoToeplitz (k + 1) a 0 α β₁ β₂ := by
      ext i j; have hi := i.2; have hj := j.2; dsimp only [M, Matrix.submatrix_apply]
      rw [oddTwoToeplitz_apply, evenTwoToeplitz_apply]; simp only [Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> first | omega | ring
    have hsub2 : M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) =
        oddTwoToeplitz k a 0 α β₁ β₂ := by
      ext i j; have hi := i.2; have hj := j.2
      dsimp only [M, Matrix.submatrix_apply, Function.comp_apply]
      rw [oddTwoToeplitz_apply, oddTwoToeplitz_apply]; simp only [Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> first | omega | ring
    rw [hdiag, hsub1, hsub2]
  · exact fun j hj ↦ oddTwoToeplitz_eq_zero_of_dist a b α β₁ β₂
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) (by simp; omega)
      (by simp; omega)
  · exact fun i hi ↦ oddTwoToeplitz_eq_zero_of_dist a b α β₁ β₂
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) (by simp; omega)
      (by simp; omega)
  · have hodd : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
    have hlast : Fin.last (2 * k + 2) = ⟨2 * k + 1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hlast]; dsimp only [M]
    rw [oddTwoToeplitz_subdiag (k := k + 1) a b α β₁ β₂ (r := 2 * k + 1) (by omega)]; simp [hodd]
  · have hodd : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
    have hlast : Fin.last (2 * k + 2) = ⟨2 * k + 1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hlast]; dsimp only [M]
    rw [oddTwoToeplitz_superdiag (k := k + 1) a b α β₁ β₂ (by omega)]; simp [hodd]

private theorem evenTwoToeplitz_succ_succ_charpoly_rec (k : ℕ) (a b α β₁ β₂ : ℝ) :
    (evenTwoToeplitz (k + 2) a b α β₁ β₂).charpoly =
      (X - C (α + b)) * (oddTwoToeplitz (k + 1) a 0 α β₁ β₂).charpoly -
        C (β₁ ^ 2) * (evenTwoToeplitz (k + 1) a 0 α β₁ β₂).charpoly := by
  let M : Matrix (Fin ((2 * k + 2) + 2)) (Fin ((2 * k + 2) + 2)) ℝ :=
    evenTwoToeplitz (k + 2) a b α β₁ β₂
  change M.charpoly = _; rw [tridiagonal_charpoly_succ_succ M β₁]
  · have hdiag : M (Fin.last (2 * k + 3)) (Fin.last (2 * k + 3)) = α + b := by
      dsimp only [M]; rw [evenTwoToeplitz_apply]; simp only [↓reduceIte, Fin.val_last]
      split_ifs <;> first | contradiction | omega | ring
    have hsub1 : M.submatrix Fin.castSucc Fin.castSucc = oddTwoToeplitz (k + 1) a 0 α β₁ β₂ := by
      ext i j; have hi := i.2; have hj := j.2; dsimp only [M, Matrix.submatrix_apply]
      rw [evenTwoToeplitz_apply, oddTwoToeplitz_apply]; simp only [Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> first | omega | ring
    have hsub2 : M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) =
        evenTwoToeplitz (k + 1) a 0 α β₁ β₂ := by
      ext i j; have hi := i.2; have hj := j.2
      dsimp only [M, Matrix.submatrix_apply, Function.comp_apply]
      rw [evenTwoToeplitz_apply, evenTwoToeplitz_apply]; simp only [Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> first | omega | ring
    rw [hdiag, hsub1, hsub2]
  · exact fun j hj ↦ evenTwoToeplitz_eq_zero_of_dist a b α β₁ β₂
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) (by simp; omega)
      (by simp; omega)
  · exact fun i hi ↦ evenTwoToeplitz_eq_zero_of_dist a b α β₁ β₂
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) (by simp; omega)
      (by simp; omega)
  · have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hlast : Fin.last (2 * k + 3) = ⟨2 * k + 2 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hlast]; dsimp only [M]
    rw [evenTwoToeplitz_subdiag (k := k + 2) a b α β₁ β₂ (r := 2 * k + 2) (by omega)]; simp [hev]
  · have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hlast : Fin.last (2 * k + 3) = ⟨2 * k + 2 + 1, by omega⟩ := Fin.ext (by simp)
    rw [hlast]; dsimp only [M]
    rw [evenTwoToeplitz_superdiag (k := k + 2) a b α β₁ β₂ (by omega)]; simp [hev]

private theorem charpoly_odd_and_even_succ (k : ℕ) :
    (∀ a b α β₁ β₂ : ℝ,
      (oddTwoToeplitz k a b α β₁ β₂).charpoly =
        (X - C (α + a + b)) * scaledChebyshevPoly k α β₁ β₂ +
          (C (a * b) * (X - C α) - C (a * β₁ ^ 2 + b * β₂ ^ 2)) *
            scaledChebyshevPoly ((k : ℤ) - 1) α β₁ β₂) ∧
    (∀ a b α β₁ β₂ : ℝ,
      (evenTwoToeplitz (k + 1) a b α β₁ β₂).charpoly =
        scaledChebyshevPoly (k + 1 : ℕ) α β₁ β₂ +
          (C (a + b) * (C α - X) + C (a * b + β₂ ^ 2)) * scaledChebyshevPoly k α β₁ β₂ +
          C (a * b * β₁ ^ 2) * scaledChebyshevPoly ((k : ℤ) - 1) α β₁ β₂) := by
  induction k with
  | zero =>
    constructor
    · intro a b α β₁ β₂
      have hdiag : oddTwoToeplitz 0 a b α β₁ β₂ =
          Matrix.diagonal (fun _ : Fin 1 ↦ α + a + b) := by
        ext i j; fin_cases i; fin_cases j; simp [oddTwoToeplitz_apply]
      rw [hdiag, Matrix.charpoly_diagonal]; simp
    · intro a b α β₁ β₂
      let E := evenTwoToeplitz 1 a b α β₁ β₂
      change E.charmatrix.det = _; rw [Matrix.det_fin_two]
      have h00 : E.charmatrix 0 0 = X - C (α + a) := by
        rw [Matrix.charmatrix_apply_eq]; simp [E, evenTwoToeplitz_apply]
      have h11 : E.charmatrix 1 1 = X - C (α + b) := by
        rw [Matrix.charmatrix_apply_eq]; simp [E, evenTwoToeplitz_apply]
      have h01 : E.charmatrix 0 1 = -C β₁ := by
        rw [Matrix.charmatrix_apply_ne E 0 1 (by decide)]
        simp [E, evenTwoToeplitz_apply, Even.zero]
      have h10 : E.charmatrix 1 0 = -C β₁ := by
        rw [Matrix.charmatrix_apply_ne E 1 0 (by decide)]
        simp [E, evenTwoToeplitz_apply, Even.zero]
      rw [h00, h11, h01, h10]
      simp only [zero_add, Nat.cast_zero, zero_sub, scaledChebyshevPoly_neg_one,
        scaledChebyshevPoly_zero, Nat.cast_one, scaledChebyshevPoly_one, map_add, map_mul,
        map_pow]; ring
  | succ k ih =>
    obtain ⟨ih_odd, ih_even⟩ := ih
    have h_odd_next : ∀ a b α β₁ β₂ : ℝ,
        (oddTwoToeplitz (k + 1) a b α β₁ β₂).charpoly =
          (X - C (α + a + b)) * scaledChebyshevPoly (k + 1 : ℕ) α β₁ β₂ +
            (C (a * b) * (X - C α) - C (a * β₁ ^ 2 + b * β₂ ^ 2)) *
              scaledChebyshevPoly ((k + 1 : ℕ) - 1 : ℤ) α β₁ β₂ := by
      intro a b α β₁ β₂
      rw [oddTwoToeplitz_succ_charpoly_rec, ih_even a 0 α β₁ β₂, ih_odd a 0 α β₁ β₂]
      have hrec := scaledChebyshevPoly_add_two (k := (k : ℤ) - 1) (by omega) α β₁ β₂
      have hk1 : (k : ℤ) - 1 + 1 = (k : ℤ) := by omega
      have hk2 : (k : ℤ) - 1 + 2 = ((k + 1 : ℕ) : ℤ) := by push_cast; omega
      have hk3 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; omega
      rw [hk1, hk2] at hrec; rw [hk3]
      simp only [map_add, map_mul, map_pow, map_zero, mul_zero, zero_mul, add_zero, zero_add]
        at hrec ⊢
      linear_combination C a * hrec
    refine ⟨h_odd_next, fun a b α β₁ β₂ ↦ ?_⟩
    rw [evenTwoToeplitz_succ_succ_charpoly_rec, h_odd_next a 0 α β₁ β₂, ih_even a 0 α β₁ β₂]
    have hrec := scaledChebyshevPoly_add_two (k := (k : ℤ)) (by omega) α β₁ β₂
    have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    have hk2 : (k : ℤ) + 2 = ((k + 1 + 1 : ℕ) : ℤ) := by push_cast; omega
    have hk3 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; omega
    rw [hk1, hk2] at hrec; rw [hk3]
    simp only [map_add, map_mul, map_pow, map_zero, mul_zero, zero_mul, add_zero, zero_add]
      at hrec ⊢
    linear_combination -hrec

/-- Characteristic polynomial of the odd-size `(2k + 1) × (2k + 1)` corner-perturbed `2`-Toeplitz
matrix in `ℝ[X]`. -/
theorem charpoly_oddTwoToeplitz (k : ℕ) (a b α β₁ β₂ : ℝ) :
    (oddTwoToeplitz k a b α β₁ β₂).charpoly =
      (X - C (α + a + b)) * scaledChebyshevPoly k α β₁ β₂ +
        (C (a * b) * (X - C α) - C (a * β₁ ^ 2 + b * β₂ ^ 2)) *
          scaledChebyshevPoly ((k : ℤ) - 1) α β₁ β₂ :=
  (charpoly_odd_and_even_succ k).1 a b α β₁ β₂

/-- Characteristic polynomial of the even-size `2k × 2k` corner-perturbed `2`-Toeplitz matrix in
`ℝ[X]` for `1 ≤ k`. -/
theorem charpoly_evenTwoToeplitz {k : ℕ} (hk : 1 ≤ k) (a b α β₁ β₂ : ℝ) :
    (evenTwoToeplitz k a b α β₁ β₂).charpoly =
      scaledChebyshevPoly k α β₁ β₂ +
        (C (a + b) * (C α - X) + C (a * b + β₂ ^ 2)) *
          scaledChebyshevPoly ((k : ℤ) - 1) α β₁ β₂ +
        C (a * b * β₁ ^ 2) * scaledChebyshevPoly ((k : ℤ) - 2) α β₁ β₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; omega
  have hm2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; omega
  rw [hm1, hm2]
  exact (charpoly_odd_and_even_succ m).2 a b α β₁ β₂

/-- Evaluation of the characteristic polynomial of `oddTwoToeplitz` in terms of Chebyshev
polynomials `U_k`. -/
theorem eval_charpoly_oddTwoToeplitz (k : ℕ) (a b α : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (x : ℝ) :
    (oddTwoToeplitz k a b α β₁ β₂).charpoly.eval x =
      (x - α - a - b) * ((β₁ * β₂) ^ (k : ℤ) *
          (Polynomial.Chebyshev.U ℝ k).eval (yMap β₁ β₂ (x - α))) +
        (a * b * (x - α) - a * β₁ ^ 2 - b * β₂ ^ 2) *
          ((β₁ * β₂) ^ ((k : ℤ) - 1) *
            (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (yMap β₁ β₂ (x - α))) := by
  rw [charpoly_oddTwoToeplitz]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  rw [scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α x,
    scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α x]
  ring

/-- Evaluation of the characteristic polynomial of `evenTwoToeplitz` in terms of Chebyshev
polynomials `U_k` for `1 ≤ k`. -/
theorem eval_charpoly_evenTwoToeplitz {k : ℕ} (hk : 1 ≤ k) (a b α : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (x : ℝ) :
    (evenTwoToeplitz k a b α β₁ β₂).charpoly.eval x =
      (β₁ * β₂) ^ (k : ℤ) * (Polynomial.Chebyshev.U ℝ k).eval (yMap β₁ β₂ (x - α)) +
        ((a + b) * (α - x) + a * b + β₂ ^ 2) *
          ((β₁ * β₂) ^ ((k : ℤ) - 1) *
            (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (yMap β₁ β₂ (x - α))) +
        a * b * β₁ ^ 2 *
          ((β₁ * β₂) ^ ((k : ℤ) - 2) *
            (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval (yMap β₁ β₂ (x - α))) := by
  rw [charpoly_evenTwoToeplitz hk]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  rw [scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α x,
    scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α x,
    scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α x]
  ring

/-! ## Simplicity of Eigenvalues for Unreduced Symmetric Tridiagonal Matrices -/

/-- Forward-sweep uniqueness for tridiagonal/upper-Hessenberg recurrences: if rows `0 .. m - 1`
of `(M - lam • 1) v` vanish and `v 0 = 0`, then `v` vanishes on `0 .. m`. -/
private theorem eq_zero_upto_of_tridiagonal_rows {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hupper : ∀ i j : Fin n, i.1 + 1 < j.1 → M i j = 0)
    (hsup : ∀ i : Fin (n - 1),
      M ⟨i.1, by have := i.2; omega⟩ ⟨i.1 + 1, by have := i.2; omega⟩ ≠ 0)
    (lam : ℝ) {v : Fin n → ℝ} {m : ℕ} (hm : m < n)
    (hrows : ∀ k : ℕ, (hk : k < m) → (M *ᵥ v) ⟨k, by omega⟩ = lam * v ⟨k, by omega⟩)
    (hv0 : v ⟨0, hn⟩ = 0) :
    ∀ k : ℕ, (hk : k ≤ m) → v ⟨k, by omega⟩ = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | r
    · exact hv0
    · have hrow := hrows r (by omega)
      have hr0 : v ⟨r, by omega⟩ = 0 := ih r (by omega) (by omega)
      rw [hr0, mul_zero] at hrow
      simp only [Matrix.mulVec, dotProduct] at hrow
      have hsingle :
          (∑ j : Fin n, M ⟨r, by omega⟩ j * v j) =
            M ⟨r, by omega⟩ ⟨r + 1, by omega⟩ * v ⟨r + 1, by omega⟩ := by
        refine Finset.sum_eq_single (⟨r + 1, by omega⟩ : Fin n) (fun j _ hj ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ _)).elim)
        have hjne : j.1 ≠ r + 1 := fun h ↦ hj (Fin.ext h)
        by_cases hle : j.1 ≤ r
        · have hvj : v j = 0 := by simpa using ih j.1 (by omega) (by omega)
          rw [hvj, mul_zero]
        · rw [hupper ⟨r, by omega⟩ j (by dsimp; omega), zero_mul]
      rw [hsingle] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (hsup ⟨r, by omega⟩)

/-- Any eigenvector `v` of an unreduced tridiagonal matrix with `v 0 = 0` is identically zero. -/
theorem eq_zero_of_mulVec_eq_smul_of_tridiagonal {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hupper : ∀ i j : Fin n, i.1 + 1 < j.1 → M i j = 0)
    (hsup : ∀ i : Fin (n - 1),
      M ⟨i.1, by have := i.2; omega⟩ ⟨i.1 + 1, by have := i.2; omega⟩ ≠ 0)
    {lam : ℝ} {v : Fin n → ℝ} (hv : M *ᵥ v = lam • v) (hv0 : v ⟨0, hn⟩ = 0) :
    v = 0 := by
  ext i
  exact eq_zero_upto_of_tridiagonal_rows hn M hupper hsup lam (m := n - 1) (by omega)
    (fun k hk ↦ congrFun hv ⟨k, by omega⟩) hv0 i.1 (by have := i.2; omega)

/-- Every eigenspace of an unreduced symmetric tridiagonal matrix has dimension at most `1`, its
ordered Hermitian eigenvalues are injective, and its characteristic polynomial is separable. -/
theorem simple_eigenvalues_of_tridiagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian)
    (hupper : ∀ i j : Fin n, i.1 + 1 < j.1 → M i j = 0)
    (hsup : ∀ i : Fin (n - 1),
      M ⟨i.1, by have := i.2; omega⟩ ⟨i.1 + 1, by have := i.2; omega⟩ ≠ 0) :
    (∀ lam : ℝ, ∀ v w : Fin n → ℝ,
      M *ᵥ v = lam • v → M *ᵥ w = lam • w → v ≠ 0 → ∃ c : ℝ, w = c • v) ∧
    Function.Injective hM.eigenvalues ∧
    M.charpoly.Separable ∧
    (∀ x : ℝ, M.charpoly.rootMultiplicity x ≤ 1) := by
  have h1d : ∀ lam : ℝ, ∀ v w : Fin n → ℝ,
      M *ᵥ v = lam • v → M *ᵥ w = lam • w → v ≠ 0 → ∃ c : ℝ, w = c • v := by
    intro lam v w hv hw hvnz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hvnz (Subsingleton.elim _ _)).elim
    · have hv0 : v ⟨0, hn⟩ ≠ 0 :=
        fun h0 ↦ hvnz (eq_zero_of_mulVec_eq_smul_of_tridiagonal hn M hupper hsup hv h0)
      refine ⟨w ⟨0, hn⟩ / v ⟨0, hn⟩, ?_⟩
      have hdiff : M *ᵥ (v ⟨0, hn⟩ • w - w ⟨0, hn⟩ • v) =
          lam • (v ⟨0, hn⟩ • w - w ⟨0, hn⟩ • v) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, hw, smul_sub,
          smul_comm (v ⟨0, hn⟩) lam w, smul_comm (w ⟨0, hn⟩) lam v]
      have hzero := eq_zero_of_mulVec_eq_smul_of_tridiagonal hn M hupper hsup hdiff
        (by simp [mul_comm])
      ext i
      have hi : v ⟨0, hn⟩ * w i - w ⟨0, hn⟩ * v i = 0 := congrFun hzero i
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linarith
  have hinj : Function.Injective hM.eigenvalues := by
    intro i j hij
    by_contra hne
    let ui : EuclideanSpace ℝ (Fin n) := hM.eigenvectorBasis i
    let uj : EuclideanSpace ℝ (Fin n) := hM.eigenvectorBasis j
    have hui_norm : ‖ui‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have huj_norm : ‖uj‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
    have hui_nz : (⇑ui : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
      have hu0 : ui = 0 := by ext k; exact congrFun h0 k
      rw [hu0, norm_zero] at hui_norm; norm_num at hui_norm
    obtain ⟨c, hc⟩ := h1d (hM.eigenvalues i) ⇑ui ⇑uj
      (hM.mulVec_eigenvectorBasis i) (hij ▸ hM.mulVec_eigenvectorBasis j) hui_nz
    have huj_eq : uj = c • ui := by ext k; exact congrFun hc k
    have horth : inner ℝ ui uj = 0 := hM.eigenvectorBasis.orthonormal.2 hne
    rw [huj_eq, inner_smul_right, real_inner_self_eq_norm_sq, hui_norm, one_pow, mul_one] at horth
    rw [huj_eq, horth, zero_smul, norm_zero] at huj_norm; norm_num at huj_norm
  have hsep : M.charpoly.Separable := by
    rw [hM.charpoly_eq]; simpa using Polynomial.separable_prod_X_sub_C_iff.mpr hinj
  exact ⟨h1d, hinj, hsep, fun x ↦ Polynomial.rootMultiplicity_le_one_of_separable hsep x⟩

/-- Every capacitance matrix with positive spacings has `≤ 1`-dimensional eigenspaces, injective
Hermitian eigenvalues, and separable characteristic polynomial. -/
theorem simple_eigenvalues_capacitanceMatrix {N : ℕ} {s : Fin (N - 1) → ℝ}
    (hs : ∀ i, 0 < s i) :
    (∀ lam : ℝ, ∀ v w : Fin N → ℝ,
      capacitanceMatrix s *ᵥ v = lam • v → capacitanceMatrix s *ᵥ w = lam • w →
        v ≠ 0 → ∃ c : ℝ, w = c • v) ∧
    Function.Injective (isHermitian_capacitanceMatrix s).eigenvalues ∧
    (capacitanceMatrix s).charpoly.Separable ∧
    (∀ x : ℝ, (capacitanceMatrix s).charpoly.rootMultiplicity x ≤ 1) := by
  refine simple_eigenvalues_of_tridiagonal (capacitanceMatrix s) (isHermitian_capacitanceMatrix s)
    (fun i j hij ↦ capacitanceMatrix_eq_zero_of_dist s
      (fun h ↦ by have := congrArg Fin.val h; omega) (by omega) (by omega))
    (fun i ↦ by rw [capacitanceMatrix_superdiag]; exact neg_ne_zero.mpr (inv_ne_zero (hs i).ne'))

/-- The defect capacitance matrix has simple eigenvalues whenever `0 < s₁` and `0 < s₂`. -/
theorem simple_eigenvalues_defectCapacitanceMatrix {m : ℕ} {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    (∀ lam : ℝ, ∀ v w : Fin (4 * m + 1) → ℝ,
      defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v →
        defectCapacitanceMatrix m s₁ s₂ *ᵥ w = lam • w → v ≠ 0 → ∃ c : ℝ, w = c • v) ∧
    (defectCapacitanceMatrix m s₁ s₂).charpoly.Separable ∧
    (∀ x : ℝ, (defectCapacitanceMatrix m s₁ s₂).charpoly.rootMultiplicity x ≤ 1) := by
  rw [defectCapacitanceMatrix_def]
  have h := simple_eigenvalues_capacitanceMatrix (N := 4 * m + 1)
    (defectDimerSpacings_pos hs₁ hs₂)
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-! ## Proposition 3.2: Explicit Eigenvectors of Corner-Perturbed 2-Toeplitz Matrices -/

private theorem hasEigenvalue_toLin'_iff_isRoot_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) lam ↔ M.charpoly.IsRoot lam := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_isRoot_charpoly]

private theorem pHat_eq_chebyshev_U (ξp ξq β μ : ℝ) (r : ℕ) :
    pHat ξp ξq β r μ =
      ξp * (Polynomial.Chebyshev.U ℝ r).eval μ +
        ((ξp - ξq) / β) * (Polynomial.Chebyshev.U ℝ ((r : ℤ) - 1)).eval μ := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | k
    · simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one]
    · rw [zero_add]
      simp only [Nat.cast_one, pHat_one, sub_self, Polynomial.Chebyshev.U_one,
        Polynomial.Chebyshev.U_zero, eval_mul, eval_ofNat, eval_X, eval_one, mul_one]
      ring
    · have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hk2 : ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1_sub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      have hk2_sub : (k : ℤ) + 2 - 1 = (k : ℤ) + 1 := by ring
      rw [pHat_add_two, ih1, ih0, hk1_sub, hk1, hk2, hk2_sub,
        Polynomial.Chebyshev.U_add_two, Polynomial.Chebyshev.U_add_one ℝ (k : ℤ)]
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]; ring

private theorem qHat_succ_sub_pHat_succ (ξp ξq : ℝ) {β : ℝ} (hβ : β ≠ 0) (μ : ℝ) (r : ℕ) :
    qHat ξp ξq β (r + 1) μ - pHat ξp ξq β (r + 1) μ = β * pHat ξp ξq β r μ := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | k
    · rw [zero_add]; simp only [qHat_one, pHat_one, pHat_zero]; ring
    · rw [zero_add]
      simp only [show (1 : ℕ) + 1 = 0 + 2 from rfl, qHat_add_two, pHat_add_two, zero_add,
        qHat_one, pHat_one, qHat_zero, pHat_zero]
      field_simp; ring
    · have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
      rw [pHat_add_two _ _ _ k, show k + 1 + 1 + 1 = (k + 1) + 2 from rfl,
        qHat_add_two _ _ _ (k + 1), pHat_add_two _ _ _ (k + 1)]
      linear_combination 2 * μ * ih1 - ih0

private theorem odd_row_recurrence_pHat_qHat (a α : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (lam : ℝ) (r : ℕ) :
    let μ := yMap β₁ β₂ (lam - α)
    let β := β₂ / β₁
    let ξq := α - lam
    let ξp := α + a - lam
    β₁ * qHat ξp ξq β r μ - (lam - α) ^ 2 / β₁ * pHat ξp ξq β r μ +
      β₂ * qHat ξp ξq β (r + 1) μ = 0 := by
  dsimp only
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | k
    · rw [zero_add]; simp only [qHat_zero, pHat_zero, qHat_one, yMap_apply]; field_simp; ring
    · rw [zero_add]
      simp only [show (1 : ℕ) + 1 = 0 + 2 from rfl, qHat_add_two, zero_add,
        qHat_one, pHat_one, qHat_zero, yMap_apply]
      field_simp; ring
    · have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
      rw [qHat_add_two _ _ _ k, pHat_add_two _ _ _ k,
        show k + 1 + 1 + 1 = (k + 1) + 2 from rfl, qHat_add_two _ _ _ (k + 1)]
      linear_combination 2 * yMap β₁ β₂ (lam - α) * ih1 - ih0

private theorem scaled_pHat_eq_scaledChebyshevPoly (a α : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (lam : ℝ) (r : ℕ) :
    (β₁ * β₂) ^ (r : ℤ) *
        pHat (α + a - lam) (α - lam) (β₂ / β₁) r (yMap β₁ β₂ (lam - α)) =
      (α + a - lam) * (scaledChebyshevPoly r α β₁ β₂).eval lam +
        a * β₁ ^ 2 * (scaledChebyshevPoly ((r : ℤ) - 1) α β₁ β₂).eval lam := by
  rw [pHat_eq_chebyshev_U,
    scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α lam,
    scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α lam]
  have hpow : (β₁ * β₂) ^ (r : ℤ) = (β₁ * β₂) ^ ((r : ℤ) - 1) * (β₁ * β₂) := by
    rw [← zpow_add_one₀ (mul_ne_zero hβ₁ hβ₂)]; congr 1; omega
  rw [hpow]; field_simp; ring

/-- Interior rows `0 .. 2k - 1` of `(oddTwoToeplitz k a b α β₁ β₂ - lam • 1) *ᵥ oddTwoToeplitzVec`
vanish identically for every `lam : ℝ` whenever `β₁ ≠ 0` and `β₂ ≠ 0`. -/
private theorem oddTwoToeplitz_mulVec_vec_interior (k : ℕ) (a b α : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (lam : ℝ) {i : Fin (2 * k + 1)} (hi : i.1 < 2 * k) :
    (oddTwoToeplitz k a b α β₁ β₂ *ᵥ oddTwoToeplitzVec k a α β₁ β₂ lam) i =
      lam * oddTwoToeplitzVec k a α β₁ β₂ lam i := by
  have hβ : β₂ / β₁ ≠ 0 := div_ne_zero hβ₂ hβ₁
  have htri := fun p q (h1 : p ≠ q) h2 h3 ↦
    oddTwoToeplitz_eq_zero_of_dist (k := k) a b α β₁ β₂ h1 h2 h3
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, tridiagonal_mulVec_zero (by omega) _ htri]
    have hA00 : oddTwoToeplitz k a b α β₁ β₂ ⟨0, by omega⟩ ⟨0, by omega⟩ = α + a := by
      have h2k : (0 : ℕ) ≠ 2 * k := by omega
      simp [oddTwoToeplitz_apply, h2k]
    have hA01 : oddTwoToeplitz k a b α β₁ β₂ ⟨0, by omega⟩ ⟨1, by omega⟩ = β₁ := by
      rw [oddTwoToeplitz_superdiag (k := k) a b α β₁ β₂ (r := 0) (by omega)]
      simp [Even.zero]
    have hv0 : oddTwoToeplitzVec k a α β₁ β₂ lam ⟨0, by omega⟩ = α - lam := by
      simp [oddTwoToeplitzVec_apply, Even.zero]
    have hv1 : oddTwoToeplitzVec k a α β₁ β₂ lam ⟨1, by omega⟩ =
        -((α - lam) / β₁) * (α + a - lam) := by
      simp [oddTwoToeplitzVec_apply, Nat.not_even_one, show (1 : ℕ) / 2 = 0 from rfl]
    rw [hA00, hA01, hv0, hv1]; field_simp; ring
  · have hi_eq : i = ⟨i.1, i.2⟩ := Fin.ext rfl
    rw [hi_eq, tridiagonal_mulVec_interior _ htri _ (by omega) (by omega)]
    have hdiag : oddTwoToeplitz k a b α β₁ β₂ ⟨i.1, i.2⟩ ⟨i.1, i.2⟩ = α := by
      simp [oddTwoToeplitz_apply, hi0, hi.ne]
    have hsub : oddTwoToeplitz k a b α β₁ β₂ ⟨i.1, i.2⟩ ⟨i.1 - 1, by omega⟩ =
        if Even (i.1 - 1) then β₁ else β₂ :=
      (congrArg₂ _ (Fin.ext (by dsimp; omega)) (Fin.ext rfl)).trans
        (oddTwoToeplitz_subdiag (k := k) a b α β₁ β₂ (r := i.1 - 1) (by omega))
    have hsup := oddTwoToeplitz_superdiag (k := k) a b α β₁ β₂ (r := i.1) hi
    rw [hdiag, hsub, hsup]
    by_cases he : Even i.1
    · have ⟨r, hr⟩ := he
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
      have hPrev_odd : ¬ Even (i.1 - 1) := by rw [hr, Nat.even_iff]; omega
      have hNext_odd : ¬ Even (i.1 + 1) := by rw [hr, Nat.even_iff]; omega
      have hdp : (i.1 - 1) / 2 = m := by omega
      have hdc : i.1 / 2 = m + 1 := by omega
      have hdn : (i.1 + 1) / 2 = m + 1 := by omega
      simp only [oddTwoToeplitzVec_apply, hPrev_odd, he, hNext_odd, ↓reduceIte, hdp, hdc, hdn]
      have hq := qHat_succ_sub_pHat_succ (α + a - lam) (α - lam) hβ (yMap β₁ β₂ (lam - α)) m
      have hq' : qHat (α + a - lam) (α - lam) (β₂ / β₁) (m + 1) (yMap β₁ β₂ (lam - α)) =
          pHat (α + a - lam) (α - lam) (β₂ / β₁) (m + 1) (yMap β₁ β₂ (lam - α)) +
            (β₂ / β₁) * pHat (α + a - lam) (α - lam) (β₂ / β₁) m (yMap β₁ β₂ (lam - α)) := by
        linarith [hq]
      rw [hq']; field_simp; ring
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
      have hPrev_ev : Even (i.1 - 1) := ⟨m, by omega⟩
      have hNext_ev : Even (i.1 + 1) := ⟨m + 1, by omega⟩
      have hdp : (i.1 - 1) / 2 = m := by omega
      have hdc : i.1 / 2 = m := by omega
      have hdn : (i.1 + 1) / 2 = m + 1 := by omega
      simp only [oddTwoToeplitzVec_apply, hPrev_ev, he, hNext_ev, ↓reduceIte, hdp, hdc, hdn]
      have hrec := odd_row_recurrence_pHat_qHat a α hβ₁ hβ₂ lam m
      dsimp only at hrec; linear_combination hrec

/-- Explicit eigenvector theorem for `oddTwoToeplitz`: for every eigenvalue `lam`, the profile
`oddTwoToeplitzVec` satisfies `A x = lam • x`, and if `lam ≠ α` it is a non-zero eigenvector. -/
theorem oddTwoToeplitzVec_is_eigenvector (k : ℕ) (a b α : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {lam : ℝ}
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' (oddTwoToeplitz k a b α β₁ β₂)) lam) :
    oddTwoToeplitz k a b α β₁ β₂ *ᵥ oddTwoToeplitzVec k a α β₁ β₂ lam =
      lam • oddTwoToeplitzVec k a α β₁ β₂ lam ∧
    (lam ≠ α →
      Module.End.HasEigenvector (Matrix.toLin' (oddTwoToeplitz k a b α β₁ β₂)) lam
        (oddTwoToeplitzVec k a α β₁ β₂ lam)) := by
  have hroot : (oddTwoToeplitz k a b α β₁ β₂).charpoly.eval lam = 0 :=
    (hasEigenvalue_toLin'_iff_isRoot_charpoly _ _).mp hlam
  have hmul : oddTwoToeplitz k a b α β₁ β₂ *ᵥ oddTwoToeplitzVec k a α β₁ β₂ lam =
      lam • oddTwoToeplitzVec k a α β₁ β₂ lam := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.1 < 2 * k
    · exact oddTwoToeplitz_mulVec_vec_interior k a b α hβ₁ hβ₂ lam hi
    · rcases k with _ | m
      · have hi0 : i = 0 := Fin.ext (by have := i.2; omega)
        rw [hi0]; rw [charpoly_oddTwoToeplitz 0 a b α β₁ β₂] at hroot
        simp only [Nat.cast_zero, zero_sub, scaledChebyshevPoly_zero, scaledChebyshevPoly_neg_one,
          mul_one, mul_zero, add_zero, eval_sub, eval_X, eval_C] at hroot
        have hlam_eq : lam = α + a + b := sub_eq_zero.mp hroot
        simp [Matrix.mulVec, dotProduct, oddTwoToeplitz_apply, hlam_eq]
      · let n := 2 * (m + 1) + 1
        have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp [n]; omega)
        rw [hi_eq]
        have htri := fun p q (h1 : p ≠ q) h2 h3 ↦
          oddTwoToeplitz_eq_zero_of_dist (k := m + 1) a b α β₁ β₂ h1 h2 h3
        rw [tridiagonal_mulVec_last (n := n) (by omega) _ htri]
        have hPrev_odd : ¬ Even (n - 2) := by dsimp [n]; rw [Nat.even_iff]; omega
        have hLast_ev : Even (n - 1) := ⟨m + 1, by dsimp [n]; omega⟩
        have hA_prev : oddTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ =
            β₂ := by
          have he1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨(2 * m + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp [n]; omega)
          have he2 : (⟨n - 2, by omega⟩ : Fin n) = ⟨2 * m + 1, by omega⟩ :=
            Fin.ext (by dsimp [n]; omega)
          have ho : ¬ Even (2 * m + 1) := by rw [Nat.even_iff]; omega
          rw [he1, he2, oddTwoToeplitz_subdiag (k := m + 1) a b α β₁ β₂ (by omega)]; simp [ho]
        have hA_last : oddTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
            α + b := by
          have h2k : n - 1 = 2 * (m + 1) := rfl
          simp [oddTwoToeplitz_apply, h2k]
        have hdp : (n - 2) / 2 = m := by dsimp [n]; omega
        have hdl : (n - 1) / 2 = m + 1 := by dsimp [n]; omega
        change oddTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ *
            oddTwoToeplitzVec (m + 1) a α β₁ β₂ lam ⟨n - 2, by omega⟩ +
          oddTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ *
            oddTwoToeplitzVec (m + 1) a α β₁ β₂ lam ⟨n - 1, by omega⟩ =
          lam * oddTwoToeplitzVec (m + 1) a α β₁ β₂ lam ⟨n - 1, by omega⟩
        rw [hA_prev, hA_last]
        simp only [oddTwoToeplitzVec_apply, hPrev_odd, hLast_ev, ↓reduceIte, hdp, hdl]
        let μ := yMap β₁ β₂ (lam - α)
        let P := fun r ↦ pHat (α + a - lam) (α - lam) (β₂ / β₁) r μ
        let Q := fun r ↦ qHat (α + a - lam) (α - lam) (β₂ / β₁) r μ
        change β₂ * (-((α - lam) / β₁) * P m) + (α + b) * Q (m + 1) = lam * Q (m + 1)
        have hq : Q (m + 1) = P (m + 1) + (β₂ / β₁) * P m := by
          linarith [qHat_succ_sub_pHat_succ (α + a - lam) (α - lam) (div_ne_zero hβ₂ hβ₁) μ m]
        have hm3 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; omega
        have hp_k : (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) * P (m + 1) =
            (α + a - lam) * (scaledChebyshevPoly (m + 1 : ℕ) α β₁ β₂).eval lam +
              a * β₁ ^ 2 * (scaledChebyshevPoly (m : ℤ) α β₁ β₂).eval lam := by
          have h := scaled_pHat_eq_scaledChebyshevPoly a α hβ₁ hβ₂ lam (m + 1); rwa [hm3] at h
        have hp_m := scaled_pHat_eq_scaledChebyshevPoly a α hβ₁ hβ₂ lam m
        have hrec := congrArg (Polynomial.eval lam)
          (scaledChebyshevPoly_add_two (k := (m : ℤ) - 1) (by omega) α β₁ β₂)
        have hm1 : (m : ℤ) - 1 + 1 = (m : ℤ) := by omega
        have hm2 : (m : ℤ) - 1 + 2 = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [hm1, hm2] at hrec
        have hchar_eval := hroot
        rw [charpoly_oddTwoToeplitz (m + 1) a b α β₁ β₂, hm3] at hchar_eval
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hrec hchar_eval
        have hpow_nz : (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ (mul_ne_zero hβ₁ hβ₂)
        have hpow_step : (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) = (β₁ * β₂) ^ (m : ℤ) * (β₁ * β₂) := by
          rw [← zpow_add_one₀ (mul_ne_zero hβ₁ hβ₂)]; rfl
        suffices hdiff : (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) *
            ((β₂ * (-((α - lam) / β₁) * P m) + (α + b) * Q (m + 1)) - lam * Q (m + 1)) = 0 by
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpow_nz)
        rw [hq]
        have hscale2 : (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) * (β₂ / β₁) * P m =
            β₂ ^ 2 * ((β₁ * β₂) ^ (m : ℤ) * P m) := by rw [hpow_step]; field_simp
        linear_combination (α + b - lam) * hp_k + b * hscale2 + b * β₂ ^ 2 * hp_m +
          a * b * hrec + (lam - α) * hchar_eval
  refine ⟨hmul, fun hne ↦ ?_⟩
  rw [Module.End.hasEigenvector_iff]
  refine ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hmul), fun hzero ↦ ?_⟩
  have h0 := congrFun hzero ⟨0, by omega⟩
  simp only [oddTwoToeplitzVec_apply, Even.zero, ↓reduceIte, Nat.zero_div, qHat_zero,
    Pi.zero_apply] at h0
  exact hne (sub_eq_zero.mp h0).symm

/-- Explicit eigenvector theorem for `evenTwoToeplitz` (`1 ≤ k`): for every eigenvalue `lam`, the
profile `evenTwoToeplitzVec` satisfies `A x = lam • x`, and if `lam ≠ α` it is non-zero. -/
theorem evenTwoToeplitzVec_is_eigenvector {k : ℕ} (hk : 1 ≤ k) (a b α : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {lam : ℝ}
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' (evenTwoToeplitz k a b α β₁ β₂)) lam) :
    evenTwoToeplitz k a b α β₁ β₂ *ᵥ evenTwoToeplitzVec k a α β₁ β₂ lam =
      lam • evenTwoToeplitzVec k a α β₁ β₂ lam ∧
    (lam ≠ α →
      Module.End.HasEigenvector (Matrix.toLin' (evenTwoToeplitz k a b α β₁ β₂)) lam
        (evenTwoToeplitzVec k a α β₁ β₂ lam)) := by
  classical
  have hroot : (evenTwoToeplitz k a b α β₁ β₂).charpoly.eval lam = 0 :=
    (hasEigenvalue_toLin'_iff_isRoot_charpoly _ _).mp hlam
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmul : evenTwoToeplitz (m + 1) a b α β₁ β₂ *ᵥ evenTwoToeplitzVec (m + 1) a α β₁ β₂ lam =
      lam • evenTwoToeplitzVec (m + 1) a α β₁ β₂ lam := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.1 < 2 * m + 1
    · have h_int := oddTwoToeplitz_mulVec_vec_interior (m + 1) a 0 α hβ₁ hβ₂ lam
        (i := ⟨i.1, by omega⟩) (by dsimp; omega)
      have hvec_i : evenTwoToeplitzVec (m + 1) a α β₁ β₂ lam i =
          oddTwoToeplitzVec (m + 1) a α β₁ β₂ lam ⟨i.1, by omega⟩ := by
        simp [evenTwoToeplitzVec_apply, oddTwoToeplitzVec_apply]
      rw [hvec_i, ← h_int]; simp only [Matrix.mulVec, dotProduct]
      let emb : Fin (2 * (m + 1)) ↪ Fin (2 * (m + 1) + 1) :=
        ⟨fun j ↦ ⟨j.1, by have := j.2; omega⟩,
          fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub :
          (∑ x : Fin (2 * (m + 1) + 1),
            oddTwoToeplitz (m + 1) a 0 α β₁ β₂ ⟨i.1, by omega⟩ x *
              oddTwoToeplitzVec (m + 1) a α β₁ β₂ lam x) =
          ∑ x ∈ Finset.map emb Finset.univ,
            oddTwoToeplitz (m + 1) a 0 α β₁ β₂ ⟨i.1, by omega⟩ x *
              oddTwoToeplitzVec (m + 1) a α β₁ β₂ lam x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
        have hx_last : x.1 = 2 * (m + 1) := by
          by_contra hne
          exact hx (Finset.mem_map.mpr ⟨⟨x.1, by have := x.2; omega⟩, Finset.mem_univ _,
            Fin.ext rfl⟩)
        rw [oddTwoToeplitz_eq_zero_of_dist a 0 α β₁ β₂
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (by dsimp; omega) (by dsimp; omega), zero_mul]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := j.2
      have hA : oddTwoToeplitz (m + 1) a 0 α β₁ β₂ ⟨i.1, by omega⟩ (emb j) =
          evenTwoToeplitz (m + 1) a b α β₁ β₂ i j := by
        dsimp only [emb]; rw [oddTwoToeplitz_apply, evenTwoToeplitz_apply]
        simp only [Fin.ext_iff]; split_ifs <;> first | contradiction | omega | ring
      have hv : oddTwoToeplitzVec (m + 1) a α β₁ β₂ lam (emb j) =
          evenTwoToeplitzVec (m + 1) a α β₁ β₂ lam j := by
        have hemb : (emb j).1 = j.1 := rfl
        simp [oddTwoToeplitzVec_apply, evenTwoToeplitzVec_apply, hemb]
      rw [hA, hv]
    · let n := 2 * (m + 1)
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp [n]; omega)
      rw [hi_eq]
      have htri := fun p q (h1 : p ≠ q) h2 h3 ↦
        evenTwoToeplitz_eq_zero_of_dist (k := m + 1) a b α β₁ β₂ h1 h2 h3
      rw [tridiagonal_mulVec_last (n := n) (by omega) _ htri]
      have hPrev_ev : Even (n - 2) := ⟨m, by dsimp [n]; omega⟩
      have hLast_odd : ¬ Even (n - 1) := by dsimp [n]; rw [Nat.even_iff]; omega
      have hA_prev : evenTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ =
          β₁ := by
        have he1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨2 * m + 1, by omega⟩ :=
          Fin.ext (by dsimp [n]; omega)
        have he2 : (⟨n - 2, by omega⟩ : Fin n) = ⟨2 * m, by omega⟩ :=
          Fin.ext (by dsimp [n]; omega)
        have he : Even (2 * m) := ⟨m, by omega⟩
        rw [he1, he2, evenTwoToeplitz_subdiag (k := m + 1) a b α β₁ β₂ (r := 2 * m) (by omega)]
        simp [he]
      have hA_last : evenTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
          α + b := by
        have h0 : n - 1 ≠ 0 := by dsimp [n]; omega
        have h2k : n - 1 + 1 = 2 * (m + 1) := by dsimp [n]; omega
        simp [evenTwoToeplitz_apply, h0, h2k]
      have hdp : (n - 2) / 2 = m := by dsimp [n]; omega
      have hdl : (n - 1) / 2 = m := by dsimp [n]; omega
      change evenTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ *
          evenTwoToeplitzVec (m + 1) a α β₁ β₂ lam ⟨n - 2, by omega⟩ +
        evenTwoToeplitz (m + 1) a b α β₁ β₂ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ *
          evenTwoToeplitzVec (m + 1) a α β₁ β₂ lam ⟨n - 1, by omega⟩ =
        lam * evenTwoToeplitzVec (m + 1) a α β₁ β₂ lam ⟨n - 1, by omega⟩
      rw [hA_prev, hA_last]
      simp only [evenTwoToeplitzVec_apply, hPrev_ev, hLast_odd, ↓reduceIte, hdp, hdl]
      let μ := yMap β₁ β₂ (lam - α)
      let P := fun r ↦ pHat (α + a - lam) (α - lam) (β₂ / β₁) r μ
      let Q := fun r ↦ qHat (α + a - lam) (α - lam) (β₂ / β₁) r μ
      change β₁ * Q m + (α + b) * (-((α - lam) / β₁) * P m) = lam * (-((α - lam) / β₁) * P m)
      have h_odd : β₁ * Q m - (lam - α) ^ 2 / β₁ * P m + β₂ * Q (m + 1) = 0 :=
        odd_row_recurrence_pHat_qHat a α hβ₁ hβ₂ lam m
      have hq : Q (m + 1) - P (m + 1) = (β₂ / β₁) * P m :=
        qHat_succ_sub_pHat_succ (α + a - lam) (α - lam) (div_ne_zero hβ₂ hβ₁) μ m
      have hm3 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; omega
      have hm4 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; omega
      have hp_k : (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) * P (m + 1) =
          (α + a - lam) * (scaledChebyshevPoly (m + 1 : ℕ) α β₁ β₂).eval lam +
            a * β₁ ^ 2 * (scaledChebyshevPoly (m : ℤ) α β₁ β₂).eval lam := by
        have h := scaled_pHat_eq_scaledChebyshevPoly a α hβ₁ hβ₂ lam (m + 1); rwa [hm3] at h
      have hp_m := scaled_pHat_eq_scaledChebyshevPoly a α hβ₁ hβ₂ lam m
      have hrec := congrArg (Polynomial.eval lam)
        (scaledChebyshevPoly_add_two (k := (m : ℤ) - 1) (by omega) α β₁ β₂)
      have hm1 : (m : ℤ) - 1 + 1 = (m : ℤ) := by omega
      have hm2 : (m : ℤ) - 1 + 2 = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hm1, hm2] at hrec
      have hchar_eval := hroot
      rw [charpoly_evenTwoToeplitz (k := m + 1) (by omega) a b α β₁ β₂, hm3, hm4] at hchar_eval
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hrec hchar_eval
      have hrow_simp :
          β₁ * ((β₁ * Q m + (α + b) * (-((α - lam) / β₁) * P m)) -
              lam * (-((α - lam) / β₁) * P m)) =
            (b * (lam - α) - β₂ ^ 2) * P m - β₁ * β₂ * P (m + 1) := by
        have h1 : β₁ * (β₁ * Q m - (lam - α) ^ 2 / β₁ * P m + β₂ * Q (m + 1)) = 0 := by
          rw [h_odd, mul_zero]
        have h2 : β₁ * ((lam - α) ^ 2 / β₁) = (lam - α) ^ 2 := by field_simp
        have h3 : β₁ * β₂ * (β₂ / β₁) = β₂ ^ 2 := by field_simp
        have h4 : β₁ * (-((α - lam) / β₁)) = -(α - lam) := by field_simp
        linear_combination h1 + h2 * P m - β₁ * β₂ * hq - h3 * P m + (α + b - lam) * h4 * P m
      have hpow_nz : β₁ * (β₁ * β₂) ^ (m : ℤ) ≠ 0 :=
        mul_ne_zero hβ₁ (zpow_ne_zero _ (mul_ne_zero hβ₁ hβ₂))
      have hpow_step : (β₁ * β₂) ^ (m : ℤ) * (β₁ * β₂) = (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) := by
        rw [← zpow_add_one₀ (mul_ne_zero hβ₁ hβ₂)]; rfl
      suffices hdiff : (β₁ * (β₁ * β₂) ^ (m : ℤ)) *
          ((β₁ * Q m + (α + b) * (-((α - lam) / β₁) * P m)) -
            lam * (-((α - lam) / β₁) * P m)) = 0 by
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpow_nz)
      have hmul_row : (β₁ * (β₁ * β₂) ^ (m : ℤ)) *
          ((β₁ * Q m + (α + b) * (-((α - lam) / β₁) * P m)) -
            lam * (-((α - lam) / β₁) * P m)) =
          (b * (lam - α) - β₂ ^ 2) * ((β₁ * β₂) ^ (m : ℤ) * P m) -
            (β₁ * β₂) ^ ((m + 1 : ℕ) : ℤ) * P (m + 1) := by
        linear_combination (β₁ * β₂) ^ (m : ℤ) * hrow_simp - hpow_step * P (m + 1)
      rw [hmul_row]
      linear_combination (b * (lam - α) - β₂ ^ 2) * hp_m - hp_k - a * hrec +
        (lam - α) * hchar_eval
  refine ⟨hmul, fun hne ↦ ?_⟩
  rw [Module.End.hasEigenvector_iff]
  refine ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hmul), fun hzero ↦ ?_⟩
  have h0 := congrFun hzero ⟨0, by omega⟩
  simp only [evenTwoToeplitzVec_apply, Even.zero, ↓reduceIte, Nat.zero_div, qHat_zero,
    Pi.zero_apply] at h0
  exact hne (sub_eq_zero.mp h0).symm

private theorem qHat_eq_zero_at_alpha (a β₁ β₂ : ℝ) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (r : ℕ) :
    qHat a 0 (β₂ / β₁) r (yMap β₁ β₂ 0) = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | k
    · simp
    · rw [zero_add, qHat_one, yMap_apply]; field_simp; ring
    · rw [qHat_add_two, ih (k + 1) (by omega), ih k (by omega)]; ring

/-- Boundary counterexample for `oddTwoToeplitzVec`: at `k = 1, α = 3/2, β₁ = -1, β₂ = -1/2,
a = -1/2, b = 1/8`, `α` is a genuine eigenvalue of `oddTwoToeplitz`, yet `oddTwoToeplitzVec`
evaluates to the zero vector. -/
theorem oddTwoToeplitzVec_zero_at_alpha_counterexample :
    Module.End.HasEigenvalue
      (Matrix.toLin' (oddTwoToeplitz 1 (-1 / 2) (1 / 8) (3 / 2) (-1) (-1 / 2))) (3 / 2) ∧
    oddTwoToeplitzVec 1 (-1 / 2) (3 / 2) (-1) (-1 / 2) (3 / 2) = 0 := by
  constructor
  · rw [hasEigenvalue_toLin'_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_oddTwoToeplitz]
    simp only [Nat.cast_one, sub_self, scaledChebyshevPoly_one, scaledChebyshevPoly_zero,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    norm_num
  · ext j
    simp only [oddTwoToeplitzVec_apply, sub_self, zero_div, neg_zero, zero_mul, Pi.zero_apply]
    split_ifs with he
    · simpa using qHat_eq_zero_at_alpha (-1 / 2) (-1) (-1 / 2) (by norm_num) (by norm_num)
        (j.1 / 2)
    · rfl

/-- Boundary counterexample for `evenTwoToeplitzVec`: at `k = 1, α = 3/2, β₁ = -1, β₂ = -1/2,
a = 1, b = 1`, `α` is a genuine eigenvalue of `evenTwoToeplitz`, yet `evenTwoToeplitzVec`
evaluates to the zero vector. -/
theorem evenTwoToeplitzVec_zero_at_alpha_counterexample :
    Module.End.HasEigenvalue
      (Matrix.toLin' (evenTwoToeplitz 1 1 1 (3 / 2) (-1) (-1 / 2))) (3 / 2) ∧
    evenTwoToeplitzVec 1 1 (3 / 2) (-1) (-1 / 2) (3 / 2) = 0 := by
  constructor
  · rw [hasEigenvalue_toLin'_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      charpoly_evenTwoToeplitz (by decide)]
    simp only [Nat.cast_one, sub_self, scaledChebyshevPoly_one, scaledChebyshevPoly_zero,
      show (1 : ℤ) - 2 = -1 by decide, scaledChebyshevPoly_neg_one,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_zero]
    norm_num
  · ext j
    simp only [evenTwoToeplitzVec_apply, sub_self, zero_div, neg_zero, zero_mul, Pi.zero_apply]
    split_ifs with he
    · simpa using qHat_eq_zero_at_alpha 1 (-1) (-1 / 2) (by norm_num) (by norm_num) (j.1 / 2)
    · rfl

/-! ## Non-Eigenvalue of `alphaParam` and Proposition 3.3 for the Defect Capacitance Matrix -/

private theorem defectCapacitanceMatrix_eigenvector_zero_ne_zero {m : ℕ} {s₁ s₂ lam : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {v : Fin (4 * m + 1) → ℝ} (hv_nz : v ≠ 0)
    (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) :
    v ⟨0, by omega⟩ ≠ 0 := by
  intro h0
  refine hv_nz (eq_zero_of_mulVec_eq_smul_of_tridiagonal (by omega)
    (defectCapacitanceMatrix m s₁ s₂) ?_ ?_ hv h0)
  · intro i j hij; rw [defectCapacitanceMatrix_def]
    exact capacitanceMatrix_eq_zero_of_dist _
      (fun h ↦ by have := congrArg Fin.val h; omega) (by omega) (by omega)
  · intro i; rw [defectCapacitanceMatrix_def, capacitanceMatrix_superdiag]
    exact neg_ne_zero.mpr (inv_ne_zero (defectDimerSpacings_pos hs₁ hs₂ i).ne')

private theorem parity_of_defectCapacitanceMatrix_eigenvector {m : ℕ} {s₁ s₂ lam : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) {v : Fin (4 * m + 1) → ℝ} (hv_nz : v ≠ 0)
    (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) :
    antiDiagMatrix (4 * m + 1) *ᵥ v = v ∨ antiDiagMatrix (4 * m + 1) *ᵥ v = -v := by
  let S := antiDiagMatrix (4 * m + 1)
  let C := defectCapacitanceMatrix m s₁ s₂
  have hCS : C * S = S * C := by
    calc
      C * S = (S * C * S) * S := by rw [antiDiagMatrix_conj_defectCapacitanceMatrix]
      _ = S * C * (S * S) := by simp [Matrix.mul_assoc]
      _ = S * C := by rw [antiDiagMatrix_mul_self, Matrix.mul_one]
  have hSv_eig : C *ᵥ (S *ᵥ v) = lam • (S *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hCS, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  obtain ⟨c, hc⟩ := (simple_eigenvalues_defectCapacitanceMatrix hs₁ hs₂).1 lam v (S *ᵥ v)
    hv hSv_eig hv_nz
  have hS2 : S *ᵥ (S *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, antiDiagMatrix_mul_self, Matrix.one_mulVec]
  have hc2 : (c ^ 2 - 1) • v = 0 := by
    have h1 : S *ᵥ (S *ᵥ v) = (c ^ 2) • v := by rw [hc, Matrix.mulVec_smul, hc, smul_smul, sq]
    rw [sub_smul, one_smul, ← h1, hS2, sub_self]
  rcases smul_eq_zero.mp hc2 with hsq | h0
  · rcases sq_eq_one_iff.mp (sub_eq_zero.mp hsq) with rfl | rfl
    · left; simpa [S] using hc
    · right; simpa [S] using hc
  · exact (hv_nz h0).elim

private theorem defectCapacitanceMatrix_top_row_eq_oddTwoToeplitz (m : ℕ) (s₁ s₂ : ℝ)
    {i : Fin (2 * m + 1)} (hi : i.1 < 2 * m) (v : Fin (4 * m + 1) → ℝ) :
    (defectCapacitanceMatrix m s₁ s₂ *ᵥ v) ⟨i.1, by omega⟩ =
      (oddTwoToeplitz m (beta2 s₂) 0 (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) *ᵥ
        fun j : Fin (2 * m + 1) ↦ v ⟨j.1, by omega⟩) i := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  let emb : Fin (2 * m + 1) ↪ Fin (4 * m + 1) :=
    ⟨fun j ↦ ⟨j.1, by have := j.2; omega⟩,
      fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsub :
      (∑ x : Fin (4 * m + 1), defectCapacitanceMatrix m s₁ s₂ ⟨i.1, by omega⟩ x * v x) =
      ∑ x ∈ Finset.map emb Finset.univ,
        defectCapacitanceMatrix m s₁ s₂ ⟨i.1, by omega⟩ x * v x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
    have hx_gt : 2 * m < x.1 := by
      by_contra hle
      refine hx (Finset.mem_map.mpr ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [defectCapacitanceMatrix_def,
      capacitanceMatrix_eq_zero_of_dist _
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (by dsimp; omega) (by dsimp; omega), zero_mul]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hj := j.2
  by_cases hij : i = j
  · subst hij
    have hemb : emb i = ⟨i.1, by omega⟩ := rfl
    rw [defectCapacitanceMatrix_def, hemb, capacitanceMatrix_diag, oddTwoToeplitz_apply]
    by_cases hi0 : i.1 = 0
    · have hm_pos : 0 < m := by omega
      simp [hi0, hm_pos, defectDimerSpacings_apply, Even.zero, alphaParam_apply, beta2_apply]
    · have hpos : 0 < i.1 := by omega
      have hlt : i.1 < 4 * m := by omega
      have hlt1 : i.1 - 1 < 2 * m := by omega
      have hpar : Even (i.1 - 1) ↔ ¬ Even i.1 := by rw [Nat.even_iff, Nat.even_iff]; omega
      by_cases he : Even i.1
      · simp [hi0, hi.ne, hpos, hlt, defectDimerSpacings_apply, hlt1, hi, he, hpar,
          alphaParam_apply]; ring
      · simp [hi0, hi.ne, hpos, hlt, defectDimerSpacings_apply, hlt1, hi, he, hpar,
          alphaParam_apply]
  · have hij_emb : (⟨i.1, by omega⟩ : Fin (4 * m + 1)) ≠ emb j :=
      fun h ↦ by have hv := congrArg Fin.val h; exact hij (Fin.ext hv)
    by_cases h12 : i.1 + 1 = j.1
    · have heq2 : emb j = ⟨i.1 + 1, by omega⟩ := Fin.ext h12.symm
      rw [defectCapacitanceMatrix_def, heq2,
        capacitanceMatrix_superdiag (N := 4 * m + 1) (defectDimerSpacings m s₁ s₂)
          ⟨i.1, by omega⟩]
      simp only [oddTwoToeplitz_apply, hij, h12, ↓reduceIte, defectDimerSpacings_apply, hi,
        beta1_apply, beta2_apply]
      split_ifs <;> rfl
    · by_cases h21 : j.1 + 1 = i.1
      · have hj_lt : j.1 < 2 * m := by omega
        have heq1 : (⟨i.1, by omega⟩ : Fin (4 * m + 1)) = ⟨j.1 + 1, by omega⟩ := Fin.ext h21.symm
        have heq2 : emb j = ⟨j.1, by omega⟩ := rfl
        rw [defectCapacitanceMatrix_def, heq1, heq2,
          capacitanceMatrix_subdiag (N := 4 * m + 1) (defectDimerSpacings m s₁ s₂)
            ⟨j.1, by omega⟩]
        simp only [oddTwoToeplitz_apply, hij, h12, h21, ↓reduceIte, defectDimerSpacings_apply,
          hj_lt, beta1_apply, beta2_apply]
        split_ifs <;> rfl
      · rw [defectCapacitanceMatrix_def, capacitanceMatrix_eq_zero_of_dist _ hij_emb h12 h21]
        simp [oddTwoToeplitz_apply, hij, h12, h21]

private theorem top_half_unique_of_oddTwoToeplitz {m : ℕ} {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (lam : ℝ) {d : Fin (2 * m + 1) → ℝ}
    (hd_rows : ∀ k : ℕ, (hk : k < 2 * m) →
      (oddTwoToeplitz m (beta2 s₂) 0 (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) *ᵥ d)
        ⟨k, by omega⟩ = lam * d ⟨k, by omega⟩)
    (hd0 : d ⟨0, by omega⟩ = 0) :
    ∀ j : Fin (2 * m + 1), d j = 0 := by
  have hβ₁ : beta1 s₁ ≠ 0 := by simp [beta1_apply, hs₁.ne']
  have hβ₂ : beta2 s₂ ≠ 0 := by simp [beta2_apply, hs₂.ne']
  have hzero := eq_zero_upto_of_tridiagonal_rows (by omega)
    (oddTwoToeplitz m (beta2 s₂) 0 (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂))
    (fun i j hij ↦ oddTwoToeplitz_eq_zero_of_dist _ _ _ _ _
      (fun h ↦ by have := congrArg Fin.val h; omega) (by omega) (by omega))
    (fun i ↦ by
      rw [oddTwoToeplitz_superdiag _ _ _ _ _ (by have := i.2; omega)]
      split_ifs <;> assumption)
    lam (m := 2 * m) (by omega) hd_rows hd0
  exact fun j ↦ by simpa using hzero j.1 (by have := j.2; omega)

/-- For `1 ≤ m` and `0 < s₁ < s₂`, the interior diagonal value `alphaParam s₁ s₂` is never an
eigenvalue of `defectCapacitanceMatrix m s₁ s₂`. -/
theorem not_hasEigenvalue_alphaParam_defectCapacitanceMatrix {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' (defectCapacitanceMatrix m s₁ s₂))
        (alphaParam s₁ s₂) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  intro hEig
  obtain ⟨v, hvEig⟩ := hEig.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hvEig
  obtain ⟨hv_lin, hv_nz⟩ := hvEig
  have hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = alphaParam s₁ s₂ • v := by simpa using hv_lin
  have hv0_nz := defectCapacitanceMatrix_eigenvector_zero_ne_zero hs₁ hs₂ hv_nz hv
  let A := oddTwoToeplitz m (beta2 s₂) 0 (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)
  let w : Fin (2 * m + 1) → ℝ := fun j ↦
    if Even j.1 then (-(s₂ / s₁)) ^ (j.1 / 2) * v ⟨0, by omega⟩
    else (-(s₁ / s₂)) ^ (j.1 / 2 + 1) * v ⟨0, by omega⟩
  have htriA : ∀ p q : Fin (2 * m + 1), p ≠ q → p.1 + 1 ≠ q.1 → q.1 + 1 ≠ p.1 → A p q = 0 :=
    fun _ _ h1 h2 h3 ↦ oddTwoToeplitz_eq_zero_of_dist _ _ _ _ _ h1 h2 h3
  have hw_rows : ∀ k : ℕ, (hk : k < 2 * m) →
      (A *ᵥ w) ⟨k, by omega⟩ = alphaParam s₁ s₂ * w ⟨k, by omega⟩ := by
    intro k hk
    have := hs₁.ne'; have := hs₂.ne'
    by_cases hk0 : k = 0
    · subst hk0
      rw [tridiagonal_mulVec_zero (by omega) A htriA]
      have hA00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = alphaParam s₁ s₂ + beta2 s₂ := by
        have h2m : (0 : ℕ) ≠ 2 * m := by omega
        simp [A, oddTwoToeplitz_apply, h2m]
      have hA01 : A ⟨0, by omega⟩ ⟨1, by omega⟩ = beta1 s₁ := by
        dsimp only [A]
        rw [oddTwoToeplitz_superdiag _ _ _ _ _ (r := 0) (by omega)]
        simp [Even.zero]
      have hw0 : w ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by simp [w, Even.zero]
      have hw1 : w ⟨1, by omega⟩ = -(s₁ / s₂) * v ⟨0, by omega⟩ := by
        simp [w, Nat.not_even_one, show (1 : ℕ) / 2 = 0 from rfl]
      rw [hA00, hA01, hw0, hw1, alphaParam_apply, beta1_apply, beta2_apply]; field_simp; ring
    · rw [tridiagonal_mulVec_interior A htriA _ (by omega) (by omega)]
      have hdiag : A ⟨k, by omega⟩ ⟨k, by omega⟩ = alphaParam s₁ s₂ := by
        simp [A, oddTwoToeplitz_apply, hk0, hk.ne]
      have hsub : A ⟨k, by omega⟩ ⟨k - 1, by omega⟩ =
          if Even (k - 1) then beta1 s₁ else beta2 s₂ :=
        (congrArg₂ A (Fin.ext (by dsimp; omega)) (Fin.ext rfl)).trans
          (oddTwoToeplitz_subdiag _ _ _ _ _ (r := k - 1) (by omega))
      have hsup : A ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = if Even k then beta1 s₁ else beta2 s₂ :=
        oddTwoToeplitz_superdiag _ _ _ _ _ hk
      rw [hdiag, hsub, hsup]
      by_cases he : Even k
      · have ⟨r, hr⟩ := he
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
        have hPrev_odd : ¬ Even (k - 1) := by rw [hr, Nat.even_iff]; omega
        have hNext_odd : ¬ Even (k + 1) := by rw [hr, Nat.even_iff]; omega
        have hdp : (k - 1) / 2 = q := by omega
        have hdc : k / 2 = q + 1 := by omega
        have hdn : (k + 1) / 2 = q + 1 := by omega
        simp only [w, hPrev_odd, he, hNext_odd, ↓reduceIte, hdp, hdc, hdn,
          beta1_apply, beta2_apply, pow_succ]; field_simp; ring
      · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp he
        have hPrev_ev : Even (k - 1) := ⟨q, by omega⟩
        have hNext_ev : Even (k + 1) := ⟨q + 1, by omega⟩
        have hdp : (k - 1) / 2 = q := by omega
        have hdc : k / 2 = q := by omega
        have hdn : (k + 1) / 2 = q + 1 := by omega
        simp only [w, hPrev_ev, he, hNext_ev, ↓reduceIte, hdp, hdc, hdn,
          beta1_apply, beta2_apply, pow_succ]; field_simp; ring
  have hv_eq_w : ∀ j : Fin (2 * m + 1), v ⟨j.1, by omega⟩ = w j := by
    let vTop : Fin (2 * m + 1) → ℝ := fun j ↦ v ⟨j.1, by omega⟩
    have hzero := top_half_unique_of_oddTwoToeplitz hs₁ hs₂ (alphaParam s₁ s₂) (d := vTop - w)
      (fun k hk ↦ by
        rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, mul_sub, hw_rows k hk]
        have hv_row := congrFun hv ⟨k, by omega⟩
        rw [defectCapacitanceMatrix_top_row_eq_oddTwoToeplitz m s₁ s₂ (i := ⟨k, by omega⟩) hk v]
          at hv_row
        simpa [vTop] using congrArg (fun x ↦ x - alphaParam s₁ s₂ * w ⟨k, by omega⟩) hv_row)
      (by simp [vTop, w, Even.zero])
    exact fun j ↦ sub_eq_zero.mp (hzero j)
  let iMid : Fin (4 * m + 1) := ⟨2 * m, by omega⟩
  have hvM : v iMid = (-(s₂ / s₁)) ^ m * v ⟨0, by omega⟩ := by
    have hev : Even (2 * m) := ⟨m, by omega⟩
    have hdiv : (2 * m) / 2 = m := by omega
    simpa [iMid, w, hev, hdiv] using hv_eq_w ⟨2 * m, by omega⟩
  rcases parity_of_defectCapacitanceMatrix_eigenvector hs₁ hs₂ hv_nz hv with hEven | hOdd
  · have htriC : ∀ i j : Fin (4 * m + 1), i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 →
        defectCapacitanceMatrix m s₁ s₂ i j = 0 := fun i j h1 h2 h3 ↦ by
      rw [defectCapacitanceMatrix_def]; exact capacitanceMatrix_eq_zero_of_dist _ h1 h2 h3
    have hmid_row := congrFun hv iMid
    simp only [Pi.smul_apply, smul_eq_mul] at hmid_row
    rw [show iMid = ⟨2 * m, by omega⟩ from rfl,
      tridiagonal_mulVec_interior _ htriC _ (r := 2 * m) (by omega) (by omega)] at hmid_row
    let iL : Fin (4 * m + 1) := ⟨2 * m - 1, by omega⟩
    let iR : Fin (4 * m + 1) := ⟨2 * m + 1, by omega⟩
    have hvR_eq_vL : v iR = v iL := by
      have hrev := congrFun hEven iR
      rw [antiDiagMatrix_mulVec_apply,
        show iR.rev = iL from Fin.ext (by simp [iR, iL, Fin.val_rev]; omega)] at hrev
      exact hrev.symm
    have hC_L : defectCapacitanceMatrix m s₁ s₂ iMid iL = -s₂⁻¹ := by
      have he1 : iMid = ⟨(2 * m - 1) + 1, by omega⟩ := Fin.ext (by dsimp [iMid]; omega)
      rw [defectCapacitanceMatrix_def, he1,
        capacitanceMatrix_subdiag (N := 4 * m + 1) (defectDimerSpacings m s₁ s₂)
          ⟨2 * m - 1, by omega⟩]
      have hlt : 2 * m - 1 < 2 * m := by omega
      have hodd : ¬ Even (2 * m - 1) := by rw [Nat.even_iff]; omega
      simp [defectDimerSpacings_apply, hlt, hodd]
    have hC_R : defectCapacitanceMatrix m s₁ s₂ iMid iR = -s₂⁻¹ := by
      rw [defectCapacitanceMatrix_def,
        capacitanceMatrix_superdiag (N := 4 * m + 1) (defectDimerSpacings m s₁ s₂)
          ⟨2 * m, by omega⟩]
      have hev : Even (2 * m) := ⟨m, by omega⟩
      simp [defectDimerSpacings_apply, hev]
    have hC_M : defectCapacitanceMatrix m s₁ s₂ iMid iMid = 2 * s₂⁻¹ := by
      rw [defectCapacitanceMatrix_def, capacitanceMatrix_diag]
      have hlt2 : 2 * m - 1 < 2 * m := by omega
      have hodd : ¬ Even (2 * m - 1) := by rw [Nat.even_iff]; omega
      have hev : Even (2 * m) := ⟨m, by omega⟩
      dsimp only [iMid]
      split_ifs
      · simp [defectDimerSpacings_apply, hlt2, hodd, hev]; ring
      all_goals omega
    have hvL : v iL = (-(s₁ / s₂)) ^ m * v ⟨0, by omega⟩ := by
      have hodd : ¬ Even (2 * m - 1) := by rw [Nat.even_iff]; omega
      have hdiv : (2 * m - 1) / 2 + 1 = m := by omega
      simpa [iL, w, hodd, hdiv] using hv_eq_w ⟨2 * m - 1, by omega⟩
    change defectCapacitanceMatrix m s₁ s₂ iMid iL * v iL +
        defectCapacitanceMatrix m s₁ s₂ iMid iMid * v iMid +
        defectCapacitanceMatrix m s₁ s₂ iMid iR * v iR =
      alphaParam s₁ s₂ * v iMid at hmid_row
    rw [hvR_eq_vL, hC_L, hC_R, hC_M, hvL, hvM, alphaParam_apply] at hmid_row
    have hsign1 : (-(s₁ / s₂)) ^ m = (-1 : ℝ) ^ m * (s₁ / s₂) ^ m := by
      rw [← mul_pow]; congr 1; ring
    have hsign2 : (-(s₂ / s₁)) ^ m = (-1 : ℝ) ^ m * (s₂ / s₁) ^ m := by
      rw [← mul_pow]; congr 1; ring
    rw [hsign1, hsign2] at hmid_row
    have hfac_nz : (-1 : ℝ) ^ m * v ⟨0, by omega⟩ ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (by norm_num)) hv0_nz
    have hcomb : ((-1 : ℝ) ^ m * v ⟨0, by omega⟩) *
        (-2 * s₂⁻¹ * (s₁ / s₂) ^ m + (s₂⁻¹ - s₁⁻¹) * (s₂ / s₁) ^ m) = 0 := by
      linear_combination hmid_row
    have hneg_sum := (mul_eq_zero.mp hcomb).resolve_left hfac_nz
    have ht1 : -2 * s₂⁻¹ * (s₁ / s₂) ^ m < 0 := by
      have hp1 : 0 < 2 * s₂⁻¹ * (s₁ / s₂) ^ m :=
        mul_pos (mul_pos zero_lt_two (inv_pos.mpr hs₂)) (pow_pos (div_pos hs₁ hs₂) m)
      linarith
    have ht2 : (s₂⁻¹ - s₁⁻¹) * (s₂ / s₁) ^ m < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (inv_strictAnti₀ hs₁ hs₁₂))
        (pow_pos (div_pos hs₂ hs₁) m)
    linarith
  · have hrev := congrFun hOdd iMid
    rw [antiDiagMatrix_mulVec_apply, Pi.neg_apply,
      show iMid.rev = iMid from Fin.ext (by simp [iMid, Fin.val_rev]; omega)] at hrev
    have hvM_zero : v iMid = 0 := by linarith
    rw [hvM] at hvM_zero
    exact hv0_nz ((mul_eq_zero.mp hvM_zero).resolve_left
      (pow_ne_zero m (neg_ne_zero.mpr (div_ne_zero hs₂.ne' hs₁.ne'))))

/-- Eigenvector structure of the defect capacitance matrix: for `1 ≤ m` and `0 < s₁ < s₂`, every
eigenpair `(lam, v)` (`v ≠ 0`) takes the glued `2`-Toeplitz form `c • defectEigenvectorProfile`
for some `c ≠ 0` and `σ ∈ {0, 1}`, and `oddTwoToeplitzVec ... ∈ span {1} ↔ lam = 0`, in which
case `σ = 0`. -/
theorem eigenvectors_of_defectCapacitanceMatrix {m : ℕ} (hm : 1 ≤ m)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    {lam : ℝ} {v : Fin (4 * m + 1) → ℝ} (hv_nz : v ≠ 0)
    (hv : defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v) :
    let x := oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) lam
    (∃ c : ℝ, c ≠ 0 ∧ ∃ σ ∈ ({0, 1} : Set ℕ),
      v = c • defectEigenvectorProfile m s₁ s₂ lam σ) ∧
    (x ∈ Submodule.span ℝ {(1 : Fin (2 * m + 1) → ℝ)} ↔ lam = 0) ∧
    (lam = 0 → ∃ c : ℝ, c ≠ 0 ∧ v = c • defectEigenvectorProfile m s₁ s₂ 0 0) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hβ₁ : beta1 s₁ ≠ 0 := by simp [beta1_apply, hs₁.ne']
  have hβ₂ : beta2 s₂ ≠ 0 := by simp [beta2_apply, hs₂.ne']
  have hEig : Module.End.HasEigenvalue (Matrix.toLin' (defectCapacitanceMatrix m s₁ s₂)) lam :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hv),
        hv_nz⟩)
  have hlam_ne_alpha : lam ≠ alphaParam s₁ s₂ :=
    fun h ↦ not_hasEigenvalue_alphaParam_defectCapacitanceMatrix hm hs₁ hs₁₂ (h ▸ hEig)
  let x := oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) lam
  have hx0 : x ⟨0, by omega⟩ = alphaParam s₁ s₂ - lam := by
    simp [x, oddTwoToeplitzVec_apply, Even.zero]
  have hx0_nz : x ⟨0, by omega⟩ ≠ 0 := by rw [hx0]; exact sub_ne_zero.mpr hlam_ne_alpha.symm
  have hv0_nz := defectCapacitanceMatrix_eigenvector_zero_ne_zero hs₁ hs₂ hv_nz hv
  let c : ℝ := v ⟨0, by omega⟩ / x ⟨0, by omega⟩
  have hc_nz : c ≠ 0 := div_ne_zero hv0_nz hx0_nz
  have hv_top : ∀ j : Fin (2 * m + 1), v ⟨j.1, by omega⟩ = c * x j := by
    let vTop : Fin (2 * m + 1) → ℝ := fun j ↦ v ⟨j.1, by omega⟩
    have hzero := top_half_unique_of_oddTwoToeplitz hs₁ hs₂ lam (d := vTop - c • x)
      (fun k hk ↦ by
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, mul_sub]
        have hx_row := oddTwoToeplitz_mulVec_vec_interior m (beta2 s₂) 0 (alphaParam s₁ s₂)
          hβ₁ hβ₂ lam (i := ⟨k, by omega⟩) hk
        have hv_row := congrFun hv ⟨k, by omega⟩
        rw [defectCapacitanceMatrix_top_row_eq_oddTwoToeplitz m s₁ s₂ (i := ⟨k, by omega⟩) hk v]
          at hv_row
        simp only [Pi.smul_apply, smul_eq_mul] at hv_row
        rw [hv_row, hx_row]; ring)
      (by simp only [vTop, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring)
    exact fun j ↦ sub_eq_zero.mp (hzero j)
  have h_of_even : antiDiagMatrix (4 * m + 1) *ᵥ v = v →
      v = c • defectEigenvectorProfile m s₁ s₂ lam 0 := fun hEven ↦ by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply, pow_zero, one_mul]
    split_ifs with hle
    · exact hv_top ⟨i.1, by omega⟩
    · have hrev := congrFun hEven i
      rw [antiDiagMatrix_mulVec_apply,
        show i.rev = ⟨4 * m - i.1, by omega⟩ from Fin.ext (by simp [Fin.val_rev])] at hrev
      rw [← hrev]; exact hv_top ⟨4 * m - i.1, by omega⟩
  have hex_sigma : ∃ c' : ℝ, c' ≠ 0 ∧ ∃ σ ∈ ({0, 1} : Set ℕ),
      v = c' • defectEigenvectorProfile m s₁ s₂ lam σ := by
    rcases parity_of_defectCapacitanceMatrix_eigenvector hs₁ hs₂ hv_nz hv with hEven | hOdd
    · exact ⟨c, hc_nz, 0, by simp, h_of_even hEven⟩
    · refine ⟨c, hc_nz, 1, by simp, ?_⟩
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, defectEigenvectorProfile_apply, pow_one, neg_one_mul]
      split_ifs with hle
      · exact hv_top ⟨i.1, by omega⟩
      · have hrev := congrFun hOdd i
        rw [antiDiagMatrix_mulVec_apply, Pi.neg_apply,
          show i.rev = ⟨4 * m - i.1, by omega⟩ from Fin.ext (by simp [Fin.val_rev])] at hrev
        have hvi : v i = -v ⟨4 * m - i.1, by omega⟩ := by linarith
        rw [hvi, hv_top ⟨4 * m - i.1, by omega⟩]; ring
  have hspan_iff : x ∈ Submodule.span ℝ {(1 : Fin (2 * m + 1) → ℝ)} ↔ lam = 0 := by
    constructor
    · intro hmem
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      have hr0 := congrFun hr ⟨0, by omega⟩; have hr1 := congrFun hr ⟨1, by omega⟩
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hr0 hr1
      have hx10 : x ⟨1, by omega⟩ = x ⟨0, by omega⟩ := hr1.symm.trans hr0
      have hx1 : x ⟨1, by omega⟩ =
          -((alphaParam s₁ s₂ - lam) / beta1 s₁) * (alphaParam s₁ s₂ + beta2 s₂ - lam) := by
        simp [x, oddTwoToeplitzVec_apply, Nat.not_even_one, show (1 : ℕ) / 2 = 0 from rfl]
      rw [hx1, hx0, alphaParam_apply, beta1_apply, beta2_apply] at hx10
      have hsub_nz : s₁⁻¹ + s₂⁻¹ - lam ≠ 0 := by rwa [← alphaParam_apply, ← hx0]
      have hlin : (s₁⁻¹ + s₂⁻¹ - lam) * (s₁ * lam) = 0 := by
        have htmp := sub_eq_zero.mpr hx10
        have hsimp : -((s₁⁻¹ + s₂⁻¹ - lam) / -s₁⁻¹) * (s₁⁻¹ + s₂⁻¹ + -s₂⁻¹ - lam) -
            (s₁⁻¹ + s₂⁻¹ - lam) = -(s₁⁻¹ + s₂⁻¹ - lam) * (s₁ * lam) := by field_simp; ring
        linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hsub_nz)).resolve_left hs₁.ne'
    · rintro rfl
      let xZero := oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) 0
      change xZero ∈ Submodule.span ℝ {(1 : Fin (2 * m + 1) → ℝ)}
      rw [Submodule.mem_span_singleton]
      refine ⟨alphaParam s₁ s₂, ?_⟩
      have h1_top : ∀ k : ℕ, (hk : k < 2 * m) →
          (oddTwoToeplitz m (beta2 s₂) 0 (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) *ᵥ
            (1 : Fin (2 * m + 1) → ℝ)) ⟨k, by omega⟩ = 0 := fun k hk ↦ by
        have htop := defectCapacitanceMatrix_top_row_eq_oddTwoToeplitz m s₁ s₂
          (i := ⟨k, by omega⟩) hk (1 : Fin (4 * m + 1) → ℝ)
        rw [defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_one, Pi.zero_apply] at htop
        exact htop.symm
      have hzero := top_half_unique_of_oddTwoToeplitz hs₁ hs₂ 0
        (d := alphaParam s₁ s₂ • (1 : Fin (2 * m + 1) → ℝ) - xZero)
        (fun k hk ↦ by
          have hx_row := oddTwoToeplitz_mulVec_vec_interior m (beta2 s₂) 0 (alphaParam s₁ s₂)
            hβ₁ hβ₂ 0 (i := ⟨k, by omega⟩) hk
          rw [zero_mul] at hx_row
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            h1_top k hk, hx_row, mul_zero, sub_zero, zero_mul])
        (by simp [xZero, oddTwoToeplitzVec_apply, Even.zero])
      ext j
      exact sub_eq_zero.mp (hzero j)
  refine ⟨hex_sigma, hspan_iff, ?_⟩
  rintro rfl
  have h1_eig : defectCapacitanceMatrix m s₁ s₂ *ᵥ 1 = (0 : ℝ) • 1 := by
    rw [zero_smul, defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_one]
  have h1_nz : (1 : Fin (4 * m + 1) → ℝ) ≠ 0 :=
    fun h0 ↦ by have := congrFun h0 ⟨0, by omega⟩; norm_num at this
  obtain ⟨c1, hc1⟩ := (simple_eigenvalues_defectCapacitanceMatrix hs₁ hs₂).1 0 1 v
    h1_eig hv h1_nz
  exact ⟨c, hc_nz, h_of_even (by ext i; simp [hc1])⟩

/-- Counterexample for `σ = 1` when `x ∈ span {1}` (`lam = 0`): for `m = 1, s₁ = 1, s₂ = 2`,
`0` is an eigenvalue of `defectCapacitanceMatrix 1 1 2` with `x ∈ span {1}`, the symmetric
profile `σ = 0` is a genuine eigenvector, whereas `σ = 1` is not in the kernel. -/
theorem defectEigenvectorProfile_span_one_sigma_one_counterexample :
    Module.End.HasEigenvalue (Matrix.toLin' (defectCapacitanceMatrix 1 1 2)) 0 ∧
    oddTwoToeplitzVec 1 (beta2 2) (alphaParam 1 2) (beta1 1) (beta2 2) 0 ∈
      Submodule.span ℝ {(1 : Fin 3 → ℝ)} ∧
    defectEigenvectorProfile 1 1 2 0 0 ≠ 0 ∧
    defectCapacitanceMatrix 1 1 2 *ᵥ defectEigenvectorProfile 1 1 2 0 0 = 0 ∧
    defectCapacitanceMatrix 1 1 2 *ᵥ defectEigenvectorProfile 1 1 2 0 1 ≠ 0 := by
  have h1_eig : defectCapacitanceMatrix 1 1 2 *ᵥ (1 : Fin 5 → ℝ) = (0 : ℝ) • 1 := by
    rw [zero_smul, defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_one]
  have h1_nz : (1 : Fin 5 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
  obtain ⟨_, hspan_iff, h0_prof⟩ := eigenvectors_of_defectCapacitanceMatrix (m := 1) (by decide)
    (s₁ := 1) (s₂ := 2) (by norm_num) (by norm_num) h1_nz h1_eig
  obtain ⟨c, hc_nz, hc_eq⟩ := h0_prof rfl
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h1_eig), h1_nz⟩),
    hspan_iff.mpr rfl,
    fun h0 ↦ h1_nz (by rw [h0, smul_zero] at hc_eq; exact hc_eq),
    by
      have hinv : defectEigenvectorProfile 1 1 2 0 0 = c⁻¹ • (1 : Fin 5 → ℝ) := by
        rw [hc_eq, inv_smul_smul₀ hc_nz]
      rw [hinv, Matrix.mulVec_smul, defectCapacitanceMatrix_def, capacitanceMatrix_mulVec_one,
        smul_zero],
    fun hzero ↦ ?_⟩
  have htriC : ∀ i j : Fin (4 * 1 + 1), i ≠ j → i.1 + 1 ≠ j.1 → j.1 + 1 ≠ i.1 →
      defectCapacitanceMatrix 1 1 2 i j = 0 := fun i j h1 h2 h3 ↦ by
    rw [defectCapacitanceMatrix_def]; exact capacitanceMatrix_eq_zero_of_dist _ h1 h2 h3
  have h2 : (defectCapacitanceMatrix 1 1 2 *ᵥ defectEigenvectorProfile 1 1 2 0 1)
      ⟨2, by decide⟩ = 0 := congrFun hzero ⟨2, by decide⟩
  rw [tridiagonal_mulVec_interior _ htriC _ (r := 2) (by decide) (by decide)] at h2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hspan_iff.mpr rfl)
  have hr_val : r = 3 / 2 := by
    have hr0 := congrFun hr ⟨0, by decide⟩
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, oddTwoToeplitzVec_apply,
      Even.zero, ↓reduceIte, Nat.zero_div, qHat_zero, alphaParam_apply, sub_zero] at hr0
    norm_num at hr0; exact hr0
  have hval : ∀ j : Fin 3,
      oddTwoToeplitzVec 1 (beta2 2) (alphaParam 1 2) (beta1 1) (beta2 2) 0 j = 3 / 2 :=
    fun j ↦ by rw [← hr]; simp [hr_val]
  have hp1 : defectEigenvectorProfile 1 1 2 0 1 ⟨2 - 1, by decide⟩ = 3 / 2 := by
    simp only [defectEigenvectorProfile_apply, show 2 - 1 ≤ 2 * 1 by decide, ↓reduceDIte]
    exact hval _
  have hp2 : defectEigenvectorProfile 1 1 2 0 1 ⟨2, by decide⟩ = 3 / 2 := by
    simp only [defectEigenvectorProfile_apply, show 2 ≤ 2 * 1 by decide, ↓reduceDIte]
    exact hval _
  have hp3 : defectEigenvectorProfile 1 1 2 0 1 ⟨2 + 1, by decide⟩ = -(3 / 2) := by
    rw [defectEigenvectorProfile_apply]; split_ifs with h
    · exfalso; dsimp at h; omega
    · rw [pow_one, hval]; norm_num
  have hsp1 : defectDimerSpacings 1 1 2 ⟨1, by decide⟩ = 2 := by
    simp [defectDimerSpacings_apply, Nat.not_even_one]
  have hsp2 : defectDimerSpacings 1 1 2 ⟨2, by decide⟩ = 2 := by simp [defectDimerSpacings_apply]
  have hc21 : defectCapacitanceMatrix 1 1 2 ⟨2, by decide⟩ ⟨2 - 1, by decide⟩ = -(1 / 2) := by
    rw [defectCapacitanceMatrix_def]
    have hsub := capacitanceMatrix_subdiag (N := 4 * 1 + 1) (defectDimerSpacings 1 1 2)
      ⟨1, by decide⟩
    rw [hsp1] at hsub; exact hsub.trans (by norm_num)
  have hc23 : defectCapacitanceMatrix 1 1 2 ⟨2, by decide⟩ ⟨2 + 1, by decide⟩ = -(1 / 2) := by
    rw [defectCapacitanceMatrix_def]
    have hsup := capacitanceMatrix_superdiag (N := 4 * 1 + 1) (defectDimerSpacings 1 1 2)
      ⟨2, by decide⟩
    rw [hsp2] at hsup; exact hsup.trans (by norm_num)
  have hc22 : defectCapacitanceMatrix 1 1 2 ⟨2, by decide⟩ ⟨2, by decide⟩ = 1 := by
    rw [defectCapacitanceMatrix_def, capacitanceMatrix_diag]; norm_num [hsp1, hsp2]
  rw [hp1, hp2, hp3, hc21, hc22, hc23] at h2
  norm_num at h2

end Papers.arxiv_2312_09667
