module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Rui Yan, Ziyan Luo, Hong Yan,
   Gaohang Yu, "Variable T-Product and Zero-Padding Tensor Completion with Applications",
   arXiv:2305.07837, https://arxiv.org/abs/2305.07837. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import Papers.arxiv_2305_07837.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Zero-Padding Discrete Fourier Transform, Variable Tubal Rank, and H-Product

Formalization of the Zero-Padding Discrete Fourier Transform (ZDFT), the Fourier and truncated
T-product interpretations of the variable T-product, variable mode-3 ZDFT and inverse ZDFT,
Parseval identity, variable tensor tubal rank, the H-product, and the H-product factorization
theorem from Sections 3.2–3.3 and Appendices A–C of Qi, Yan, Luo, Yan, and Yu
(`arXiv:2305.07837`), together with a counterexample and sharp repairs for the variable tubal rank
bound on a variable T-product in Lean with standard axioms.

## Main declarations

1. **ZDFT matrix and mappings (§3.2)**:
   `zdftMatrix`, `zdftMatrix_eq_dftMatrix`, `zdftMatrix_eq_submatrix_dftMatrix`,
   `zdftMatrix_conjTranspose_mul_self`, `zdftMatrix_rank_eq`, `dftMatrix_inv_submatrix_eq`,
   `zeroPadVec`, `zdftMatrix_mulVec_eq_dftMatrix_zeroPadVec`, `zdftMap`, `zdftAdjMap`,
   `zdftMap_eq_dftMatrix_zeroPadVec`, and `zdftAdjMap_zdftMap`.
2. **Fourier and truncated T-product interpretations (§3.2, App. A–B)**:
   `varVecProd_eq_zdft_complex`, `varVecProd_eq_zdft`, `varVecProd_eq_zdft_re`,
   `zeroPadTensor3`, `tensor3FrobSq_zeroPadTensor3`, and `varTProd_eq_subTensorSlices_tProd`.
3. **Variable mode-3 ZDFT, variable tubal rank, H-product, and factorization (§3.3, App. C)**:
   `zdftAlongMode3`, `zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3`, `izdftAlongMode3`,
   `izdftAlongMode3_zdftAlongMode3`, `izdftAlongMode3_eq_subTensorSlices_idftAlongMode3`,
   `tensor3FrobSq_eq_div_zdftAlongMode3`, `zdftBlockDiagMatrix`, `varTubalRank`,
   `varTubalRank_eq_tubalRank_of_eq`, `hProd`, `hProd_assoc`, `dftAlongMode3_tProd`,
   `varTubalRank_le_iff_exists_hProd`, `erratum_varTubalRank_varTProd_gt`,
   `erratum_varTubalRank_varTProd_three`, `varTubalRank_varTProd_le_of_eq_or_le_one`,
   `varTubalRank_varTProd_le_of_trailing_zero`, and `varTubalRank_varTProd_le_mul`.

## Source correspondence

Corresponds to `ex_article.tex`:
- Section 3.2 (lines 233–279): ZDFT matrix $T = T_{vp}$, zero-padding vector identity, ZDFT
  mappings $\phi$ and $\phi^H$, Fourier interpretation of $\odot_v$ (`varVecProd_eq_zdft`), and
  truncated classical T-product representation (`varTProd_eq_subTensorSlices_tProd`).
- Section 3.3 (lines 280–318): mode-3 ZDFT and inverse ZDFT, Parseval identity, Fourier
  block-diagonal matrix $\bar{C}(T)$, variable tensor tubal rank, H-product $*_H$, and
  H-product factorization (`varTubalRank_le_iff_exists_hProd` and repairs).
- Appendices A–C (lines 710–754): proofs of the Fourier and truncated T-product identities and
  the H-product factorization theorem. (Note: the display in Appendix A writes $\frac{1}{v}$ inside
  $\phi^H(\mathbf{c})(k)$ while §3.2 defines $\phi^H(\mathbf{c}) := T^H \mathbf{c}$ and places
  $\frac{1}{v}$ externally in the Fourier product formula; this formalization follows §3.2.)

## Formalization Notes

1. **Failure of $\mathrm{Rank}_v(\mathcal{A} *_v \mathcal{B}) \le r$ for $v > p \ge 2$
   (Section 3.3 / Appendix C)**:
   Section 3.3 claims that if $\mathcal{C} = \mathcal{A} *_v \mathcal{B}$ with
   $\mathcal{A} \in \mathbb{R}^{m \times r \times p}$ and
   $\mathcal{B} \in \mathbb{R}^{r \times n \times p}$, then $\mathrm{Rank}_v(\mathcal{C}) \le r$.
   The argument in Appendix C claims $\mathrm{Rank}_v(\mathcal{C}) \le \mathrm{Rank}_t(\mathcal{D})$
   for $\mathcal{D} = \mathcal{A}_0 * \mathcal{B}_0$, overlooking that truncating $\mathcal{D}$ to
   its first $p$ frontal slices and re-zero-padding can increase Fourier slice ranks. For
   $m = n = p = 2$, $r = 1$, and every $v \ge 3$ (including $v = 2p - 1 = 3$),
   `erratum_varTubalRank_varTProd_gt` exhibits $\mathcal{A}, \mathcal{B}$ whose product
   $\mathcal{A} *_v \mathcal{B}$ has zeroth ZDFT slice
   $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ of rank $2 > 1$. Sharp sufficient conditions
   and the sharp general bound $p r$ are given by `varTubalRank_varTProd_le_of_eq_or_le_one`,
   `varTubalRank_varTProd_le_of_trailing_zero`, and `varTubalRank_varTProd_le_mul`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2305_07837

/-! ### Auxiliary Index and Character Helpers -/

private lemma sum_fin_eq_sum_castLE_of_ge_eq_zero {v p : ℕ} (hpv : p ≤ v) {M : Type*}
    [AddCommMonoid M] (f : Fin v → M) (hf : ∀ k : Fin v, p ≤ k.1 → f k = 0) :
    ∑ k : Fin v, f k = ∑ i : Fin p, f (Fin.castLE hpv i) := by
  classical
  let s : Finset (Fin v) := Finset.image (Fin.castLE hpv) Finset.univ
  have himg : ∑ k ∈ s, f k = ∑ i : Fin p, f (Fin.castLE hpv i) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.castLE_injective hpv hab
  rw [← himg]
  refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ ?_).symm
  apply hf k
  by_contra hk
  push Not at hk
  exact hks (Finset.mem_image.mpr ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private def finEquivZMod (v : ℕ) [NeZero v] : Fin v ≃ ZMod v where
  toFun i := (i.1 : ZMod v)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv x := ZMod.natCast_zmod_val x

private lemma dftOmega_pow_eq_stdAddChar {v : ℕ} [NeZero v] (n : ℕ) :
    dftOmega v ^ n = ZMod.stdAddChar (-(n : ZMod v)) := by
  rw [dftOmega_def, ← Complex.exp_nat_mul]
  have hcast : (-(n : ZMod v)) = (((-(n : ℤ) : ℤ)) : ZMod v) := by push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma star_dftOmega_pow_eq_stdAddChar {v : ℕ} [NeZero v] (n : ℕ) :
    star (dftOmega v ^ n) = ZMod.stdAddChar (n : ZMod v) := by
  rw [dftOmega_def, ← Complex.exp_nat_mul, RCLike.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ ((n : ℂ) * (-2 * Real.pi * Complex.I / (v : ℂ))) =
      2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) / (v : ℂ) := by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    push_cast; ring
  rw [hconj, ← ZMod.stdAddChar_coe]; push_cast; ring_nf

private lemma sum_dftOmega_triple {v : ℕ} (hv : 0 < v) (a b c : ℕ) :
    ∑ l : Fin v, star (dftOmega v) ^ (l.1 * c) *
      (dftOmega v ^ (l.1 * a) * dftOmega v ^ (l.1 * b)) =
      if (a + b) % v = c % v then (v : ℂ) else 0 := by
  have hne : NeZero v := ⟨hv.ne'⟩
  have hterm (l : Fin v) :
      star (dftOmega v) ^ (l.1 * c) * (dftOmega v ^ (l.1 * a) * dftOmega v ^ (l.1 * b)) =
        ZMod.stdAddChar (((c : ZMod v) - (a : ZMod v) - (b : ZMod v)) * (l.1 : ZMod v)) := by
    rw [← star_pow, star_dftOmega_pow_eq_stdAddChar, dftOmega_pow_eq_stdAddChar,
      dftOmega_pow_eq_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  change (∑ l : Fin v, ZMod.stdAddChar (((c : ZMod v) - (a : ZMod v) - (b : ZMod v)) *
    finEquivZMod v l)) = _
  rw [Fintype.sum_equiv (finEquivZMod v) _
    (fun l : ZMod v ↦ ZMod.stdAddChar (((c : ZMod v) - (a : ZMod v) - (b : ZMod v)) * l))
    fun _ ↦ rfl]
  have hmod : (a + b) % v = c % v ↔ (c : ZMod v) - (a : ZMod v) - (b : ZMod v) = 0 := by
    rw [sub_sub, sub_eq_zero, eq_comm, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  by_cases h : (a + b) % v = c % v
  · have hz := hmod.mp h
    simp [h, hz]
  · have hnz : (c : ZMod v) - (a : ZMod v) - (b : ZMod v) ≠ 0 := mt hmod.mpr h
    simp only [h, ↓reduceIte]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar v hnz)

private lemma tensor3_ext_frontalSlice {m n p : ℕ} {R : Type*} {A B : Tensor3 m n p R}
    (h : ∀ k : Fin p, frontalSlice A k = frontalSlice B k) : A = B := by
  ext i j k
  rw [← frontalSlice_apply A k i j, ← frontalSlice_apply B k i j, h k]

/-! ### Section 3.2: Zero-Padding Discrete Fourier Transform -/

section ZDFTMatrixAndMaps

/-- The `v × p` Zero-Padding Discrete Fourier Transform (ZDFT) matrix with `(l, i)` entry
`dftOmega v ^ (l * i)`. -/
noncomputable def zdftMatrix (v p : ℕ) : Matrix (Fin v) (Fin p) ℂ :=
  Matrix.of fun l i ↦ dftOmega v ^ (l.1 * i.1)

/-- Definitional formula for `zdftMatrix`. -/
theorem zdftMatrix_def (v p : ℕ) :
    zdftMatrix v p = Matrix.of fun l i ↦ dftOmega v ^ (l.1 * i.1) := rfl

/-- Entrywise evaluation of `zdftMatrix`. -/
@[simp, grind =] theorem zdftMatrix_apply (v p : ℕ) (l : Fin v) (i : Fin p) :
    zdftMatrix v p l i = dftOmega v ^ (l.1 * i.1) := rfl

/-- When `v = p`, `zdftMatrix v v` coincides with `dftMatrix v`. -/
theorem zdftMatrix_eq_dftMatrix (v : ℕ) : zdftMatrix v v = dftMatrix v := rfl

/-- For `p ≤ v`, `zdftMatrix v p` consists of the first `p` columns of `dftMatrix v`. -/
theorem zdftMatrix_eq_submatrix_dftMatrix {v p : ℕ} (hpv : p ≤ v) :
    zdftMatrix v p = (dftMatrix v).submatrix id (Fin.castLE hpv) := by
  ext l i; simp [zdftMatrix_apply, dftMatrix_apply]

/-- Column orthogonality of the ZDFT matrix: `(zdftMatrix v p)ᴴ * zdftMatrix v p = v • 1`
whenever `0 < v` and `p ≤ v`. -/
theorem zdftMatrix_conjTranspose_mul_self {v p : ℕ} (hv : 0 < v) (hpv : p ≤ v) :
    (zdftMatrix v p)ᴴ * zdftMatrix v p = (v : ℂ) • 1 := by
  have hcol := dftMatrix_conjTranspose_mul_self hv
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hentry :
      ∑ l : Fin v, (zdftMatrix v p)ᴴ i l * zdftMatrix v p l j =
        ((dftMatrix v)ᴴ * dftMatrix v) (Fin.castLE hpv i) (Fin.castLE hpv j) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [Matrix.conjTranspose_apply, zdftMatrix_apply, dftMatrix_apply]
  rw [hentry, hcol, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, Fin.castLE_inj]

/-- The `v × p` ZDFT matrix has full column rank `p` whenever `0 < v` and `p ≤ v`. -/
theorem zdftMatrix_rank_eq {v p : ℕ} (hv : 0 < v) (hpv : p ≤ v) :
    (zdftMatrix v p).rank = p := by
  refine ((Matrix.rank_eq_card_iff_mulVec_injective (zdftMatrix v p)).mpr ?_).trans
    (Fintype.card_fin p)
  intro x y hxy
  have hvne : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hleft := congrArg ((zdftMatrix v p)ᴴ *ᵥ ·) hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, zdftMatrix_conjTranspose_mul_self hv hpv]
    at hleft
  simp_rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hleft
  exact smul_right_injective (Fin p → ℂ) hvne hleft

/-- The first `p` rows of `(dftMatrix v)⁻¹` equal `(1 / v) • (zdftMatrix v p)ᴴ` when `0 < v`
and `p ≤ v`. -/
theorem dftMatrix_inv_submatrix_eq {v p : ℕ} (hv : 0 < v) (hpv : p ≤ v) :
    (dftMatrix v)⁻¹.submatrix (Fin.castLE hpv) id = ((v : ℂ)⁻¹) • (zdftMatrix v p)ᴴ := by
  rw [dftMatrix_inv_eq hv, zdftMatrix_eq_submatrix_dftMatrix hpv]
  ext i l
  simp [Matrix.conjTranspose_apply]

/-- Zero-padding of a `p`-dimensional vector `a` to length `v`. -/
def zeroPadVec (v : ℕ) {R : Type*} [Zero R] {p : ℕ} (a : Fin p → R) : Fin v → R :=
  fun k ↦ if h : k.1 < p then a ⟨k.1, h⟩ else 0

/-- Definitional formula for `zeroPadVec`. -/
theorem zeroPadVec_def (v : ℕ) {R : Type*} [Zero R] {p : ℕ} (a : Fin p → R) :
    zeroPadVec v a = fun k ↦ if h : k.1 < p then a ⟨k.1, h⟩ else 0 := rfl

/-- Pointwise evaluation formula for `zeroPadVec`. -/
@[simp, grind =] theorem zeroPadVec_apply (v : ℕ) {R : Type*} [Zero R] {p : ℕ}
    (a : Fin p → R) (k : Fin v) :
    zeroPadVec v a k = if h : k.1 < p then a ⟨k.1, h⟩ else 0 := rfl

/-- Value of `zeroPadVec v a` at an index `k < p`. -/
theorem zeroPadVec_apply_of_lt {v p : ℕ} {R : Type*} [Zero R] (a : Fin p → R)
    {k : Fin v} (hk : k.1 < p) : zeroPadVec v a k = a ⟨k.1, hk⟩ := by
  rw [zeroPadVec_apply]; split_ifs; rfl

/-- Value of `zeroPadVec v a` at a padded index `p ≤ k`. -/
theorem zeroPadVec_apply_of_le {v p : ℕ} {R : Type*} [Zero R] (a : Fin p → R)
    {k : Fin v} (hk : p ≤ k.1) : zeroPadVec v a k = 0 := by
  rw [zeroPadVec_apply]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

/-- Zero-padding to the original dimension `p` returns the original vector. -/
@[simp] theorem zeroPadVec_eq_self {p : ℕ} {R : Type*} [Zero R] (a : Fin p → R) :
    zeroPadVec p a = a := by
  ext k; simp [k.isLt]

/-- Zero-padding commutes with zero-preserving maps applied entrywise. -/
theorem zeroPadVec_comp {v p : ℕ} {R S : Type*} [Zero R] [Zero S] {f : R → S}
    (hf : f 0 = 0) (a : Fin p → R) :
    zeroPadVec v (fun k ↦ f (a k)) = fun k ↦ f (zeroPadVec v a k) := by
  ext k
  by_cases hk : k.1 < p <;> simp [hk, hf]

/-- Zero-padding identity: `zdftMatrix v p *ᵥ a = dftMatrix v *ᵥ zeroPadVec v a` for `p ≤ v`. -/
theorem zdftMatrix_mulVec_eq_dftMatrix_zeroPadVec {v p : ℕ} (hpv : p ≤ v) (a : Fin p → ℂ) :
    zdftMatrix v p *ᵥ a = dftMatrix v *ᵥ zeroPadVec v a := by
  ext l
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  symm
  refine (sum_fin_eq_sum_castLE_of_ge_eq_zero hpv _ fun k hk ↦ ?_).trans ?_
  · rw [zeroPadVec_apply_of_le a hk, mul_zero]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [dftMatrix_apply, zdftMatrix_apply]

/-- Linear ZDFT mapping `ϕ(a) = zdftMatrix v p *ᵥ a` from `Fin p → ℂ` to `Fin v → ℂ`. -/
noncomputable def zdftMap (v : ℕ) {p : ℕ} (a : Fin p → ℂ) : Fin v → ℂ :=
  zdftMatrix v p *ᵥ a

/-- Definitional formula for `zdftMap`. -/
theorem zdftMap_def (v : ℕ) {p : ℕ} (a : Fin p → ℂ) :
    zdftMap v a = zdftMatrix v p *ᵥ a := rfl

/-- Pointwise evaluation formula for `zdftMap`. -/
@[simp, grind =] theorem zdftMap_apply (v : ℕ) {p : ℕ} (a : Fin p → ℂ) (l : Fin v) :
    zdftMap v a l = ∑ i : Fin p, dftOmega v ^ (l.1 * i.1) * a i := by
  rw [zdftMap_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [zdftMatrix_apply]

/-- Zero preservation for `zdftMap`. -/
@[simp] theorem zdftMap_zero (v p : ℕ) : zdftMap v (0 : Fin p → ℂ) = 0 := by
  rw [zdftMap_def, Matrix.mulVec_zero]

/-- Additivity of `zdftMap`. -/
theorem zdftMap_add (v : ℕ) {p : ℕ} (a b : Fin p → ℂ) :
    zdftMap v (a + b) = zdftMap v a + zdftMap v b := by
  rw [zdftMap_def, Matrix.mulVec_add, ← zdftMap_def, ← zdftMap_def]

/-- Scalar homogeneity of `zdftMap`. -/
theorem zdftMap_smul (v : ℕ) {p : ℕ} (s : ℂ) (a : Fin p → ℂ) :
    zdftMap v (s • a) = s • zdftMap v a := by
  ext l; simp [zdftMap_apply, Finset.mul_sum, mul_left_comm]

/-- Zero-padded DFT representation of `zdftMap` for `p ≤ v`. -/
theorem zdftMap_eq_dftMatrix_zeroPadVec {v p : ℕ} (hpv : p ≤ v) (a : Fin p → ℂ) :
    zdftMap v a = dftMatrix v *ᵥ zeroPadVec v a :=
  zdftMatrix_mulVec_eq_dftMatrix_zeroPadVec hpv a

/-- Conjugate-transpose ZDFT mapping `ϕᴴ(c) = (zdftMatrix v p)ᴴ *ᵥ c` from `Fin v → ℂ`
to `Fin p → ℂ`. -/
noncomputable def zdftAdjMap (v p : ℕ) (c : Fin v → ℂ) : Fin p → ℂ :=
  (zdftMatrix v p)ᴴ *ᵥ c

/-- Definitional formula for `zdftAdjMap`. -/
theorem zdftAdjMap_def (v p : ℕ) (c : Fin v → ℂ) :
    zdftAdjMap v p c = (zdftMatrix v p)ᴴ *ᵥ c := rfl

/-- Pointwise evaluation formula for `zdftAdjMap`. -/
@[simp, grind =] theorem zdftAdjMap_apply (v p : ℕ) (c : Fin v → ℂ) (k : Fin p) :
    zdftAdjMap v p c k = ∑ l : Fin v, star (dftOmega v) ^ (l.1 * k.1) * c l := by
  rw [zdftAdjMap_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.conjTranspose_apply, zdftMatrix_apply, star_pow]

/-- Zero preservation for `zdftAdjMap`. -/
@[simp] theorem zdftAdjMap_zero (v p : ℕ) : zdftAdjMap v p (0 : Fin v → ℂ) = 0 := by
  rw [zdftAdjMap_def, Matrix.mulVec_zero]

/-- Additivity of `zdftAdjMap`. -/
theorem zdftAdjMap_add (v p : ℕ) (c₁ c₂ : Fin v → ℂ) :
    zdftAdjMap v p (c₁ + c₂) = zdftAdjMap v p c₁ + zdftAdjMap v p c₂ := by
  rw [zdftAdjMap_def, Matrix.mulVec_add, ← zdftAdjMap_def, ← zdftAdjMap_def]

/-- Scalar homogeneity of `zdftAdjMap`. -/
theorem zdftAdjMap_smul (v p : ℕ) (s : ℂ) (c : Fin v → ℂ) :
    zdftAdjMap v p (s • c) = s • zdftAdjMap v p c := by
  ext k; simp [zdftAdjMap_apply, Finset.mul_sum, mul_left_comm]

/-- Left-inverse relation `zdftAdjMap v p (zdftMap v a) = v • a` when `0 < v` and `p ≤ v`. -/
theorem zdftAdjMap_zdftMap {v p : ℕ} (hv : 0 < v) (hpv : p ≤ v) (a : Fin p → ℂ) :
    zdftAdjMap v p (zdftMap v a) = (v : ℂ) • a := by
  rw [zdftAdjMap_def, zdftMap_def, Matrix.mulVec_mulVec,
    zdftMatrix_conjTranspose_mul_self hv hpv, Matrix.smul_mulVec, Matrix.one_mulVec]

end ZDFTMatrixAndMaps

/-! ### Fourier and Truncated T-Product Interpretations (Section 3.2, Appendices A–B) -/

section FourierInterpretation

/-- Complex Fourier interpretation of the variable vector product: for any `0 < v` and
`a, b : Fin p → ℂ`, `a ⊙_v b = v⁻¹ • zdftAdjMap v p (hadamardProd (zdftMap v a) (zdftMap v b))`. -/
theorem varVecProd_eq_zdft_complex {v p : ℕ} (hv : 0 < v) (a b : Fin p → ℂ) :
    varVecProd v a b = ((v : ℂ)⁻¹) • zdftAdjMap v p (hadamardProd (zdftMap v a) (zdftMap v b)) := by
  have hvne : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  ext k
  rw [varVecProd_apply, Pi.smul_apply, smul_eq_mul, zdftAdjMap_apply]
  have hsum :
      ∑ l : Fin v, star (dftOmega v) ^ (l.1 * k.1) *
        hadamardProd (zdftMap v a) (zdftMap v b) l =
        ∑ i : Fin p, ∑ j : Fin p, (a i * b j) *
          ∑ l : Fin v, star (dftOmega v) ^ (l.1 * k.1) *
            (dftOmega v ^ (l.1 * i.1) * dftOmega v ^ (l.1 * j.1)) := by
    simp_rw [hadamardProd_apply, zdftMap_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, sum_dftOmega_triple hv i.1 j.1 k.1]
  by_cases hmod : (i.1 + j.1) % v = k.1 % v
  · simp [hv, hmod, inv_mul_cancel₀ hvne]
  · simp [hv, hmod]

/-- Real Fourier interpretation of the variable vector product embedded in `ℂ`: for `0 < v`,
`a ⊙_v b = v⁻¹ • zdftAdjMap v p (hadamardProd (zdftMap v a) (zdftMap v b))`. -/
theorem varVecProd_eq_zdft {v p : ℕ} (hv : 0 < v) (a b : Fin p → ℝ) :
    (fun k ↦ ((varVecProd v a b k : ℝ) : ℂ)) =
      ((v : ℂ)⁻¹) •
        zdftAdjMap v p (hadamardProd (zdftMap v fun i ↦ (a i : ℂ))
          (zdftMap v fun i ↦ (b i : ℂ))) := by
  have hcast :
      (fun k ↦ ((varVecProd v a b k : ℝ) : ℂ)) =
        varVecProd v (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ)) := by
    ext k
    simp only [varVecProd_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hcast]
  exact varVecProd_eq_zdft_complex hv _ _

/-- Real-part entry formula for `varVecProd` via ZDFT when `0 < v`. -/
theorem varVecProd_eq_zdft_re {v p : ℕ} (hv : 0 < v) (a b : Fin p → ℝ) (k : Fin p) :
    varVecProd v a b k =
      ((v : ℂ)⁻¹ *
        zdftAdjMap v p (hadamardProd (zdftMap v fun i ↦ (a i : ℂ))
          (zdftMap v fun i ↦ (b i : ℂ))) k).re := by
  have hk := congrFun (varVecProd_eq_zdft hv a b) k
  have hk_re := congrArg Complex.re hk
  simpa [Pi.smul_apply, smul_eq_mul] using hk_re

/-- Zero-padding of a third-order tensor `A` from `m × n × p` to `m × n × v` along mode 3. -/
def zeroPadTensor3 (v : ℕ) {m n p : ℕ} {R : Type*} [Zero R] (A : Tensor3 m n p R) :
    Tensor3 m n v R :=
  fun i j ↦ zeroPadVec v (tubalScalar A i j)

/-- Definitional formula for `zeroPadTensor3`. -/
theorem zeroPadTensor3_def (v : ℕ) {m n p : ℕ} {R : Type*} [Zero R] (A : Tensor3 m n p R) :
    zeroPadTensor3 v A = fun i j k ↦ if h : k.1 < p then A i j ⟨k.1, h⟩ else 0 := rfl

/-- Pointwise entry evaluation of `zeroPadTensor3`. -/
@[simp, grind =] theorem zeroPadTensor3_apply (v : ℕ) {m n p : ℕ} {R : Type*} [Zero R]
    (A : Tensor3 m n p R) (i : Fin m) (j : Fin n) (k : Fin v) :
    zeroPadTensor3 v A i j k = if h : k.1 < p then A i j ⟨k.1, h⟩ else 0 := rfl

/-- Frontal slice of `zeroPadTensor3 v A` at index `k < p` coincides with `frontalSlice A k`. -/
@[simp] theorem frontalSlice_zeroPadTensor3_lt {v m n p : ℕ} {R : Type*} [Zero R]
    (A : Tensor3 m n p R) {k : Fin v} (hk : k.1 < p) :
    frontalSlice (zeroPadTensor3 v A) k = frontalSlice A ⟨k.1, hk⟩ := by
  ext i j; simp [frontalSlice_apply, hk]

/-- Frontal slice of `zeroPadTensor3 v A` at index `p ≤ k` vanishes. -/
@[simp] theorem frontalSlice_zeroPadTensor3_ge {v m n p : ℕ} {R : Type*} [Zero R]
    (A : Tensor3 m n p R) {k : Fin v} (hk : p ≤ k.1) :
    frontalSlice (zeroPadTensor3 v A) k = 0 := by
  ext i j; simp [frontalSlice_apply, not_lt.mpr hk]

/-- Tubal scalar formula for `zeroPadTensor3`. -/
theorem tubalScalar_zeroPadTensor3 (v : ℕ) {m n p : ℕ} {R : Type*} [Zero R]
    (A : Tensor3 m n p R) (i : Fin m) (j : Fin n) :
    tubalScalar (zeroPadTensor3 v A) i j = zeroPadVec v (tubalScalar A i j) := rfl

/-- Zero-padding to the original tubal dimension `p` returns the original tensor. -/
@[simp] theorem zeroPadTensor3_self {m n p : ℕ} {R : Type*} [Zero R] (A : Tensor3 m n p R) :
    zeroPadTensor3 p A = A := by
  ext i j k; simp [zeroPadTensor3_apply, k.isLt]

/-- Taking the first `p` slices of `zeroPadTensor3 v A` recovers `A` when `p ≤ v`. -/
@[simp] theorem subTensorSlices_zeroPadTensor3 {v m n p : ℕ} (hpv : p ≤ v) {R : Type*} [Zero R]
    (A : Tensor3 m n p R) : subTensorSlices p hpv (zeroPadTensor3 v A) = A := by
  ext i j k; simp [subTensorSlices_apply, zeroPadTensor3_apply, k.isLt]

/-- Preservation of squared Frobenius norm under zero-padding when `p ≤ v`. -/
theorem tensor3FrobSq_zeroPadTensor3 {v m n p : ℕ} (hpv : p ≤ v) (A : RealTensor3 m n p) :
    tensor3FrobSq (zeroPadTensor3 v A) = tensor3FrobSq A := by
  rw [tensor3FrobSq_def, tensor3FrobSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine (sum_fin_eq_sum_castLE_of_ge_eq_zero hpv _ fun k hk ↦ ?_).trans ?_
  · rw [zeroPadTensor3_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hk)), sq,
      mul_zero]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp [zeroPadTensor3_apply, k.isLt]

/-- Truncated classical T-product representation of the variable T-product:
for `p ≤ v`, `A *_v B = (zeroPadTensor3 v A * zeroPadTensor3 v B)(:, :, [1:p])`. -/
theorem varTProd_eq_subTensorSlices_tProd {v p m q n : ℕ} (hpv : p ≤ v) {R : Type*} [Semiring R]
    (A : Tensor3 m q p R) (B : Tensor3 q n p R) :
    varTProd v A B = subTensorSlices p hpv (tProd (zeroPadTensor3 v A) (zeroPadTensor3 v B)) := by
  ext i j k
  have hv : 0 < v := lt_of_lt_of_le (Nat.zero_lt_of_lt k.isLt) hpv
  rw [varTProd_apply, subTensorSlices_apply, tProd_def, varTProd_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [varVecProd_apply_of_le hv hpv, varVecProd_apply_of_le hv le_rfl]
  symm
  dsimp only
  refine (sum_fin_eq_sum_castLE_of_ge_eq_zero hpv _ fun x hx ↦ ?_).trans ?_
  · refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [not_lt.mpr hx]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine (sum_fin_eq_sum_castLE_of_ge_eq_zero hpv _ fun y hy ↦ ?_).trans ?_
    · simp [not_lt.mpr hy]
    · exact Finset.sum_congr rfl fun y _ ↦ by simp [x.isLt, y.isLt]

/-- Real specialization of `varTProd_eq_subTensorSlices_tProd`. -/
theorem varTProd_real_eq_subTensorSlices_tProd {v p m q n : ℕ} (hpv : p ≤ v)
    (A : RealTensor3 m q p) (B : RealTensor3 q n p) :
    varTProd v A B = subTensorSlices p hpv (tProd (zeroPadTensor3 v A) (zeroPadTensor3 v B)) :=
  varTProd_eq_subTensorSlices_tProd hpv A B

end FourierInterpretation

/-! ### Section 3.3: Variable Mode-3 ZDFT, Variable Tubal Rank, H-Product, and Factorization -/

section VariableTubalRankAndHProd

/-- Mode-3 ZDFT of a real third-order tensor `C` to `ℂ^{m × n × v}`. -/
noncomputable def zdftAlongMode3 (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p) :
    ComplexTensor3 m n v :=
  fun i j ↦ zdftMap v (fun k ↦ (C i j k : ℂ))

/-- Definitional formula for `zdftAlongMode3`. -/
theorem zdftAlongMode3_def (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p) :
    zdftAlongMode3 v C = fun i j ↦ zdftMap v (fun k ↦ (C i j k : ℂ)) := rfl

/-- Pointwise entry evaluation of `zdftAlongMode3`. -/
@[simp, grind =] theorem zdftAlongMode3_apply (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p)
    (i : Fin m) (j : Fin n) (l : Fin v) :
    zdftAlongMode3 v C i j l = ∑ k : Fin p, dftOmega v ^ (l.1 * k.1) * (C i j k : ℂ) := by
  change zdftMap v (fun k ↦ (C i j k : ℂ)) l = _
  rw [zdftMap_apply]

/-- Zero preservation for `zdftAlongMode3`. -/
@[simp] theorem zdftAlongMode3_zero (v m n p : ℕ) :
    zdftAlongMode3 v (0 : RealTensor3 m n p) = 0 := by
  ext i j l; simp [zdftAlongMode3_apply]

/-- Additivity of `zdftAlongMode3`. -/
theorem zdftAlongMode3_add (v : ℕ) {m n p : ℕ} (A B : RealTensor3 m n p) :
    zdftAlongMode3 v (A + B) = zdftAlongMode3 v A + zdftAlongMode3 v B := by
  ext i j l; simp [zdftAlongMode3_apply, mul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `zdftAlongMode3`. -/
theorem zdftAlongMode3_smul (v : ℕ) {m n p : ℕ} (s : ℝ) (A : RealTensor3 m n p) :
    zdftAlongMode3 v (s • A) = (s : ℂ) • zdftAlongMode3 v A := by
  ext i j l; simp [zdftAlongMode3_apply, Finset.mul_sum, mul_left_comm]

/-- For `p ≤ v`, `zdftAlongMode3 v C` equals `dftAlongMode3 (zeroPadTensor3 v C)`. -/
theorem zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 {v m n p : ℕ} (hpv : p ≤ v)
    (C : RealTensor3 m n p) :
    zdftAlongMode3 v C = dftAlongMode3 (zeroPadTensor3 v C) := by
  ext i j l
  rw [zdftAlongMode3_apply, dftAlongMode3_apply]
  symm
  refine (sum_fin_eq_sum_castLE_of_ge_eq_zero hpv _ fun k hk ↦ ?_).trans ?_
  · simp [zeroPadTensor3_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hk))]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp [zeroPadTensor3_apply, k.isLt]

/-- At `v = p`, `zdftAlongMode3` reduces to `dftAlongMode3`. -/
@[simp] theorem zdftAlongMode3_self {m n p : ℕ} (C : RealTensor3 m n p) :
    zdftAlongMode3 p C = dftAlongMode3 C := by
  rw [zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 le_rfl, zeroPadTensor3_self]

/-- At `v = p`, `zdftAlongMode3` reduces to `dftAlongMode3` modulo index cast. -/
theorem zdftAlongMode3_eq_dftAlongMode3_of_eq {v m n p : ℕ} (hv : v = p)
    (C : RealTensor3 m n p) :
    zdftAlongMode3 v C =
      fun i j l ↦ dftAlongMode3 C i j (Fin.cast hv l) := by
  subst hv
  rw [zdftAlongMode3_self]
  rfl

/-- Inverse mode-3 ZDFT `(1 / v) * zdftAdjMap v p` from `ℂ^{m × n × v}` to `ℂ^{m × n × p}`. -/
noncomputable def izdftAlongMode3 (v p : ℕ) {m n : ℕ} (Cbar : ComplexTensor3 m n v) :
    ComplexTensor3 m n p :=
  fun i j ↦ ((v : ℂ)⁻¹) • zdftAdjMap v p (Cbar i j)

/-- Definitional formula for `izdftAlongMode3`. -/
theorem izdftAlongMode3_def (v p : ℕ) {m n : ℕ} (Cbar : ComplexTensor3 m n v) :
    izdftAlongMode3 v p Cbar = fun i j ↦ ((v : ℂ)⁻¹) • zdftAdjMap v p (Cbar i j) := rfl

/-- Pointwise entry evaluation of `izdftAlongMode3`. -/
@[simp, grind =] theorem izdftAlongMode3_apply (v p : ℕ) {m n : ℕ} (Cbar : ComplexTensor3 m n v)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    izdftAlongMode3 v p Cbar i j k = (v : ℂ)⁻¹ * zdftAdjMap v p (Cbar i j) k := rfl

/-- Left inverse identity `izdftAlongMode3 v p (zdftAlongMode3 v C) = C` (embedded into `ℂ`)
whenever `0 < v` and `p ≤ v`. -/
theorem izdftAlongMode3_zdftAlongMode3 {v m n p : ℕ} (hv : 0 < v) (hpv : p ≤ v)
    (C : RealTensor3 m n p) :
    izdftAlongMode3 v p (zdftAlongMode3 v C) = fun i j k ↦ (C i j k : ℂ) := by
  have hvne : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  ext i j k
  rw [izdftAlongMode3_apply, zdftAlongMode3_def]
  change (v : ℂ)⁻¹ * (zdftAdjMap v p (zdftMap v fun t ↦ (C i j t : ℂ))) k = (C i j k : ℂ)
  rw [zdftAdjMap_zdftMap hv hpv, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvne,
    one_mul]

/-- Pointwise roundtrip identity for `izdftAlongMode3 v p (zdftAlongMode3 v C)`. -/
theorem izdftAlongMode3_zdftAlongMode3_apply {v m n p : ℕ} (hv : 0 < v) (hpv : p ≤ v)
    (C : RealTensor3 m n p) (i : Fin m) (j : Fin n) (k : Fin p) :
    izdftAlongMode3 v p (zdftAlongMode3 v C) i j k = (C i j k : ℂ) :=
  congrFun (congrFun (congrFun (izdftAlongMode3_zdftAlongMode3 hv hpv C) i) j) k

/-- For `p ≤ v`, `izdftAlongMode3 v p Cbar` equals the first `p` frontal slices of
`idftAlongMode3 Cbar`. -/
theorem izdftAlongMode3_eq_subTensorSlices_idftAlongMode3 {v p m n : ℕ} (hpv : p ≤ v)
    (Cbar : ComplexTensor3 m n v) :
    izdftAlongMode3 v p Cbar = subTensorSlices p hpv (idftAlongMode3 Cbar) :=
  rfl

/-- Mode-3 ZDFT Parseval identity: `‖C‖_F^2 = (1 / v) ‖zdftAlongMode3 v C‖_F^2`
for `0 < v` and `p ≤ v`. -/
theorem tensor3FrobSq_eq_div_zdftAlongMode3 {v m n p : ℕ} (hv : 0 < v) (hpv : p ≤ v)
    (C : RealTensor3 m n p) :
    tensor3FrobSq C = (1 / (v : ℝ)) * complexTensor3FrobSq (zdftAlongMode3 v C) := by
  rw [← tensor3FrobSq_zeroPadTensor3 hpv C, tensor3FrobSq_eq_div_dftAlongMode3 hv,
    zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 hpv]

/-- Block-diagonal matrix formed from the frontal slices of `zdftAlongMode3 v C`. -/
noncomputable def zdftBlockDiagMatrix (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p) :
    Matrix (Fin v × Fin m) (Fin v × Fin n) ℂ :=
  Matrix.blockDiagRect fun l ↦ frontalSlice (zdftAlongMode3 v C) l

/-- Definitional formula for `zdftBlockDiagMatrix`. -/
theorem zdftBlockDiagMatrix_def (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p) :
    zdftBlockDiagMatrix v C =
      Matrix.blockDiagRect fun l ↦ frontalSlice (zdftAlongMode3 v C) l := rfl

/-- Entrywise evaluation of `zdftBlockDiagMatrix`. -/
@[simp, grind =] theorem zdftBlockDiagMatrix_apply (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p)
    (l₁ l₂ : Fin v) (i : Fin m) (j : Fin n) :
    zdftBlockDiagMatrix v C (l₁, i) (l₂, j) =
      if l₁ = l₂ then zdftAlongMode3 v C i j l₁ else 0 := rfl

/-- For `p ≤ v`, `zdftBlockDiagMatrix v C` agrees with `dftBlockDiagMatrix (zeroPadTensor3 v C)`. -/
theorem zdftBlockDiagMatrix_eq_dftBlockDiagMatrix_zeroPadTensor3 {v m n p : ℕ} (hpv : p ≤ v)
    (C : RealTensor3 m n p) :
    zdftBlockDiagMatrix v C = dftBlockDiagMatrix (zeroPadTensor3 v C) := by
  ext ⟨l₁, i⟩ ⟨l₂, j⟩
  rw [zdftBlockDiagMatrix_apply, dftBlockDiagMatrix_apply,
    zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 hpv]

/-- At `v = p`, `zdftBlockDiagMatrix` reduces to `dftBlockDiagMatrix`. -/
@[simp] theorem zdftBlockDiagMatrix_self {m n p : ℕ} (C : RealTensor3 m n p) :
    zdftBlockDiagMatrix p C = dftBlockDiagMatrix C := by
  rw [zdftBlockDiagMatrix_eq_dftBlockDiagMatrix_zeroPadTensor3 le_rfl, zeroPadTensor3_self]

/-- Variable tensor tubal rank `max_l rank((zdftAlongMode3 v C)(:, :, l))`. -/
noncomputable def varTubalRank (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p) : ℕ :=
  Finset.univ.sup fun l ↦ (frontalSlice (zdftAlongMode3 v C) l).rank

/-- Definitional formula for `varTubalRank`. -/
theorem varTubalRank_def (v : ℕ) {m n p : ℕ} (C : RealTensor3 m n p) :
    varTubalRank v C = Finset.univ.sup fun l ↦ (frontalSlice (zdftAlongMode3 v C) l).rank := rfl

/-- Every ZDFT frontal slice rank is bounded above by `varTubalRank v C`. -/
theorem rank_frontalSlice_le_varTubalRank {v m n p : ℕ} (C : RealTensor3 m n p) (l : Fin v) :
    (frontalSlice (zdftAlongMode3 v C) l).rank ≤ varTubalRank v C := by
  rw [varTubalRank_def]
  exact Finset.le_sup (f := fun l ↦ (frontalSlice (zdftAlongMode3 v C) l).rank) (Finset.mem_univ l)

/-- Upper-bound characterization of `varTubalRank v C ≤ r`. -/
theorem varTubalRank_le_iff {v m n p : ℕ} (C : RealTensor3 m n p) (r : ℕ) :
    varTubalRank v C ≤ r ↔ ∀ l : Fin v, (frontalSlice (zdftAlongMode3 v C) l).rank ≤ r := by
  rw [varTubalRank_def, Finset.sup_le_iff]; simp

/-- For `p ≤ v`, `varTubalRank v C` equals `tubalRank (zeroPadTensor3 v C)`. -/
theorem varTubalRank_eq_tubalRank_zeroPadTensor3 {v m n p : ℕ} (hpv : p ≤ v)
    (C : RealTensor3 m n p) :
    varTubalRank v C = tubalRank (zeroPadTensor3 v C) := by
  rw [varTubalRank_def, tubalRank_def, zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 hpv]

/-- When `v = p`, `varTubalRank v C` reduces to `tubalRank C`. -/
theorem varTubalRank_eq_tubalRank_of_eq {v m n p : ℕ} (hv : v = p) (C : RealTensor3 m n p) :
    varTubalRank v C = tubalRank C := by
  subst hv
  rw [varTubalRank_eq_tubalRank_zeroPadTensor3 le_rfl, zeroPadTensor3_self]

/-- Hadamard tensor product (H-product) `A *_H B` computed slicewise by frontal matrix
multiplication, or fiberwise via `hadamardProd`. -/
def hProd {R : Type*} [Semiring R] {m q n v : ℕ}
    (A : Tensor3 m q v R) (B : Tensor3 q n v R) : Tensor3 m n v R :=
  fun i j ↦ ∑ l : Fin q, hadamardProd (tubalScalar A i l) (tubalScalar B l j)

/-- Definitional formula for `hProd`. -/
theorem hProd_def {R : Type*} [Semiring R] {m q n v : ℕ}
    (A : Tensor3 m q v R) (B : Tensor3 q n v R) :
    hProd A B = fun i j ↦ ∑ l : Fin q, hadamardProd (tubalScalar A i l) (tubalScalar B l j) :=
  rfl

/-- Pointwise entry evaluation of `hProd`. -/
@[simp, grind =] theorem hProd_apply {R : Type*} [Semiring R] {m q n v : ℕ}
    (A : Tensor3 m q v R) (B : Tensor3 q n v R) (i : Fin m) (j : Fin n) (k : Fin v) :
    hProd A B i j k = ∑ l : Fin q, A i l k * B l j k := by
  change (∑ l : Fin q, hadamardProd (tubalScalar A i l) (tubalScalar B l j)) k = _
  simp [Finset.sum_apply, hadamardProd_apply, tubalScalar_apply]

/-- Tubal scalar formula for `hProd`. -/
theorem hProd_tubalScalar {R : Type*} [Semiring R] {m q n v : ℕ}
    (A : Tensor3 m q v R) (B : Tensor3 q n v R) (i : Fin m) (j : Fin n) :
    tubalScalar (hProd A B) i j =
      ∑ l : Fin q, hadamardProd (tubalScalar A i l) (tubalScalar B l j) := rfl

/-- Frontal slice formula for `hProd`: `(A *_H B)(:, :, k) = A(:, :, k) * B(:, :, k)`. -/
@[simp] theorem frontalSlice_hProd {R : Type*} [Semiring R] {m q n v : ℕ}
    (A : Tensor3 m q v R) (B : Tensor3 q n v R) (k : Fin v) :
    frontalSlice (hProd A B) k = frontalSlice A k * frontalSlice B k := by
  ext i j
  rw [frontalSlice_apply, hProd_apply, Matrix.mul_apply]
  rfl

/-- Left zero absorption for `hProd`. -/
@[simp] theorem hProd_zero_left {R : Type*} [Semiring R] {m q n v : ℕ}
    (B : Tensor3 q n v R) : hProd (0 : Tensor3 m q v R) B = 0 := by
  ext i j k; simp [hProd_apply]

/-- Right zero absorption for `hProd`. -/
@[simp] theorem hProd_zero_right {R : Type*} [Semiring R] {m q n v : ℕ}
    (A : Tensor3 m q v R) : hProd A (0 : Tensor3 q n v R) = 0 := by
  ext i j k; simp [hProd_apply]

/-- Left additivity of `hProd`. -/
theorem hProd_add_left {R : Type*} [Semiring R] {m q n v : ℕ}
    (A₁ A₂ : Tensor3 m q v R) (B : Tensor3 q n v R) :
    hProd (A₁ + A₂) B = hProd A₁ B + hProd A₂ B := by
  ext i j k; simp [hProd_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `hProd`. -/
theorem hProd_add_right {R : Type*} [Semiring R] {m q n v : ℕ}
    (A : Tensor3 m q v R) (B₁ B₂ : Tensor3 q n v R) :
    hProd A (B₁ + B₂) = hProd A B₁ + hProd A B₂ := by
  ext i j k; simp [hProd_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `hProd`. -/
theorem hProd_smul_left {R S : Type*} [Semiring R] [DistribSMul S R] [IsScalarTower S R R]
    {m q n v : ℕ} (s : S) (A : Tensor3 m q v R) (B : Tensor3 q n v R) :
    hProd (s • A) B = s • hProd A B := by
  ext i j k; simp only [hProd_apply, Pi.smul_apply, smul_mul_assoc]; rw [← Finset.smul_sum]

/-- Right scalar homogeneity of `hProd`. -/
theorem hProd_smul_right {R S : Type*} [Semiring R] [DistribSMul S R] [SMulCommClass S R R]
    {m q n v : ℕ} (s : S) (A : Tensor3 m q v R) (B : Tensor3 q n v R) :
    hProd A (s • B) = s • hProd A B := by
  ext i j k; simp only [hProd_apply, Pi.smul_apply, mul_smul_comm]; rw [← Finset.smul_sum]

/-- Associativity of the H-product. -/
theorem hProd_assoc {R : Type*} [Semiring R] {m q r n v : ℕ}
    (A : Tensor3 m q v R) (B : Tensor3 q r v R) (C : Tensor3 r n v R) :
    hProd (hProd A B) C = hProd A (hProd B C) := by
  refine tensor3_ext_frontalSlice fun k ↦ ?_
  simp only [frontalSlice_hProd, Matrix.mul_assoc]

/-- Fourier convolution theorem for the classical T-product:
`dftAlongMode3 (tProd A B) = hProd (dftAlongMode3 A) (dftAlongMode3 B)`. -/
theorem dftAlongMode3_tProd {m q n p : ℕ} (A : RealTensor3 m q p) (B : RealTensor3 q n p) :
    dftAlongMode3 (tProd A B) = hProd (dftAlongMode3 A) (dftAlongMode3 B) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext i j k; exact k.elim0
  · have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    ext i j k
    rw [dftAlongMode3_def, hProd_apply]
    change (dftMatrix p *ᵥ fun t ↦ ((tProd A B i j t : ℝ) : ℂ)) k = _
    have hfiber :
        (fun t : Fin p ↦ ((tProd A B i j t : ℝ) : ℂ)) =
          ∑ l : Fin q, ((p : ℂ)⁻¹) • ((dftMatrix p)ᴴ *ᵥ
            hadamardProd (zdftMap p fun t ↦ (A i l t : ℂ))
              (zdftMap p fun t ↦ (B l j t : ℂ))) := by
      ext t
      rw [tProd_def, varTProd_apply, Complex.ofReal_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hvec := congrFun (varVecProd_eq_zdft hp (tubalScalar A i l) (tubalScalar B l j)) t
      rw [zdftAdjMap_def, zdftMatrix_eq_dftMatrix] at hvec
      exact hvec
    rw [hfiber, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, dftMatrix_mul_conjTranspose hp,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hpne, one_smul,
      hadamardProd_apply, zdftMap_def, zdftMap_def, zdftMatrix_eq_dftMatrix, dftAlongMode3_def]
    rfl

/-- Characterization of `varTubalRank v C ≤ r` via H-product factorization:
`varTubalRank v C ≤ r` if and only if `zdftAlongMode3 v C` factors as `Xbar *_H Ybar` for some
`Xbar : ComplexTensor3 m r v` and `Ybar : ComplexTensor3 r n v`. -/
theorem varTubalRank_le_iff_exists_hProd {v m n p : ℕ} (C : RealTensor3 m n p) (r : ℕ) :
    varTubalRank v C ≤ r ↔
      ∃ (Xbar : ComplexTensor3 m r v) (Ybar : ComplexTensor3 r n v),
        zdftAlongMode3 v C = hProd Xbar Ybar := by
  rw [varTubalRank_le_iff]
  constructor
  · intro hrank
    choose Xslice Yslice hfac using fun l : Fin v ↦
      (Matrix.rank_le_iff_exists_eq_mul (frontalSlice (zdftAlongMode3 v C) l) r).mp (hrank l)
    refine ⟨fun i s l ↦ Xslice l i s, fun s j l ↦ Yslice l s j, ?_⟩
    refine tensor3_ext_frontalSlice fun l ↦ ?_
    rw [frontalSlice_hProd]
    exact hfac l
  · rintro ⟨Xbar, Ybar, hfac⟩ l
    refine (Matrix.rank_le_iff_exists_eq_mul _ r).mpr
      ⟨frontalSlice Xbar l, frontalSlice Ybar l, ?_⟩
    rw [← frontalSlice_hProd, ← hfac]

/-- Counterexample showing that `varTubalRank v (varTProd v A B) ≤ r` can fail for all `v ≥ 3`
at `m = n = p = 2, r = 1`: `varTProd v A B` has zeroth ZDFT slice `!![1, 1; 1, 0]` of
rank `2 > 1`. -/
theorem erratum_varTubalRank_varTProd_gt {v : ℕ} (hv : 3 ≤ v) :
    let A : RealTensor3 2 1 2 := fun i _ ↦ if i = 0 then ![1, 0] else ![0, 1]
    let B : RealTensor3 1 2 2 := fun _ j ↦ if j = 0 then ![1, 0] else ![0, 1]
    1 < varTubalRank v (varTProd v A B) := by
  intro A B
  let C : RealTensor3 2 2 2 := varTProd v A B
  have hvpos : 0 < v := by omega
  have h2lt : 2 < v := by omega
  have hC : ∀ i j k : Fin 2, C i j k =
      if i = 0 ∧ j = 0 ∧ k = 0 then 1
      else if i = 0 ∧ j = 1 ∧ k = 1 then 1
      else if i = 1 ∧ j = 0 ∧ k = 1 then 1
      else 0 := by
    intro i j k
    change varTProd v A B i j k = _
    rw [varTProd_apply, Fin.sum_univ_one, varVecProd_apply_of_le hvpos (by omega)]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [A, B, Fin.sum_univ_two, Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt (by omega : 1 < v)]
  let l₀ : Fin v := ⟨0, hvpos⟩
  have hslice : frontalSlice (zdftAlongMode3 v C) l₀ = !![(1 : ℂ), 1; 1, 0] := by
    ext i j
    rw [frontalSlice_apply, zdftAlongMode3_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [l₀, hC]
  have hdet : (frontalSlice (zdftAlongMode3 v C) l₀).det ≠ 0 := by
    rw [hslice, Matrix.det_fin_two]
    norm_num
  have hrank : (frontalSlice (zdftAlongMode3 v C) l₀).rank = 2 := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hle := rank_frontalSlice_le_varTubalRank C l₀
  rw [hrank] at hle
  change 1 < varTubalRank v C
  omega

/-- Concrete counterexample showing `1 < varTubalRank 3 (varTProd 3 A B)` at `p = 2`,
`v = 3 = 2p - 1`, `m = n = 2`, `r = 1`. -/
theorem erratum_varTubalRank_varTProd_three :
    let A : RealTensor3 2 1 2 := fun i _ ↦ if i = 0 then ![1, 0] else ![0, 1]
    let B : RealTensor3 1 2 2 := fun _ j ↦ if j = 0 then ![1, 0] else ![0, 1]
    1 < varTubalRank 3 (varTProd 3 A B) :=
  erratum_varTubalRank_varTProd_gt le_rfl

private lemma varTubalRank_le_min_of_eq_hProd {v m r n p q s : ℕ} {C : RealTensor3 m n p}
    {Xbar : ComplexTensor3 m r v} {Ybar : ComplexTensor3 r n v}
    (A : RealTensor3 m r q) (B : RealTensor3 r n s)
    (hfac : zdftAlongMode3 v C = hProd Xbar Ybar)
    (hX : Xbar = zdftAlongMode3 v A) (hY : Ybar = zdftAlongMode3 v B) :
    varTubalRank v C ≤ min (varTubalRank v A) (varTubalRank v B) := by
  rw [varTubalRank_le_iff]
  intro l
  have hslice :
      frontalSlice (zdftAlongMode3 v C) l =
        frontalSlice (zdftAlongMode3 v A) l * frontalSlice (zdftAlongMode3 v B) l := by
    rw [hfac, frontalSlice_hProd, hX, hY]
  rw [hslice]
  exact le_min
    ((Matrix.rank_mul_le_left _ _).trans (rank_frontalSlice_le_varTubalRank A l))
    ((Matrix.rank_mul_le_right _ _).trans (rank_frontalSlice_le_varTubalRank B l))

private lemma zdftAlongMode3_varTProd_of_eq_or_le_one {v p m r n : ℕ} (hpv : p ≤ v)
    (hv : v = p ∨ p ≤ 1) (A : RealTensor3 m r p) (B : RealTensor3 r n p) :
    zdftAlongMode3 v (varTProd v A B) = hProd (zdftAlongMode3 v A) (zdftAlongMode3 v B) := by
  rcases hv with rfl | hp1
  · rw [varTProd_eq_tProd_of_eq rfl, zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 le_rfl,
      zeroPadTensor3_self, dftAlongMode3_tProd,
      zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 le_rfl, zeroPadTensor3_self,
      zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 le_rfl, zeroPadTensor3_self]
  · rcases Nat.eq_zero_or_pos p with rfl | hppos
    · ext i j l; simp [zdftAlongMode3_apply, hProd_apply]
    · have hp1eq : p = 1 := Nat.le_antisymm hp1 hppos
      subst hp1eq
      have hvpos : 0 < v := hpv
      ext i j l
      rw [zdftAlongMode3_apply, hProd_apply, Fin.sum_univ_one]
      simp only [Fin.val_zero, mul_zero, pow_zero, one_mul, zdftAlongMode3_apply,
        Fin.sum_univ_one]
      rw [varTProd_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [varVecProd_apply_of_le hvpos hpv, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [Nat.mod_eq_of_lt hvpos]

/-- When `v = p` or `p ≤ 1` (with `p ≤ v`), the variable tubal rank of `A *_v B` is at most
`min (varTubalRank v A) (varTubalRank v B)`. -/
theorem varTubalRank_varTProd_le_min_of_eq_or_le_one {v p m r n : ℕ} (hpv : p ≤ v)
    (hv : v = p ∨ p ≤ 1) (A : RealTensor3 m r p) (B : RealTensor3 r n p) :
    varTubalRank v (varTProd v A B) ≤ min (varTubalRank v A) (varTubalRank v B) :=
  varTubalRank_le_min_of_eq_hProd A B (zdftAlongMode3_varTProd_of_eq_or_le_one hpv hv A B) rfl rfl

/-- When `v = p` or `p ≤ 1` (with `p ≤ v`), the variable tubal rank of `A *_v B` is at most
the inner dimension `r`. -/
theorem varTubalRank_varTProd_le_of_eq_or_le_one {v p m r n : ℕ} (hpv : p ≤ v)
    (hv : v = p ∨ p ≤ 1) (A : RealTensor3 m r p) (B : RealTensor3 r n p) :
    varTubalRank v (varTProd v A B) ≤ r :=
  (varTubalRank_le_iff_exists_hProd (varTProd v A B) r).mpr
    ⟨zdftAlongMode3 v A, zdftAlongMode3 v B, zdftAlongMode3_varTProd_of_eq_or_le_one hpv hv A B⟩

private lemma zdftAlongMode3_varTProd_of_trailing_zero {v p m r n : ℕ} (hpv : p ≤ v)
    (A : RealTensor3 m r p) (B : RealTensor3 r n p)
    (htrail : ∀ k : Fin v, p ≤ k.1 →
      frontalSlice (tProd (zeroPadTensor3 v A) (zeroPadTensor3 v B)) k = 0) :
    zdftAlongMode3 v (varTProd v A B) = hProd (zdftAlongMode3 v A) (zdftAlongMode3 v B) := by
  have hzero :
      zeroPadTensor3 v (varTProd v A B) = tProd (zeroPadTensor3 v A) (zeroPadTensor3 v B) := by
    ext i j k
    by_cases hk : k.1 < p
    · simp only [zeroPadTensor3_apply, hk, ↓reduceDIte]
      rw [varTProd_eq_subTensorSlices_tProd hpv, subTensorSlices_apply]
    · have hkge : p ≤ k.1 := not_lt.mp hk
      simp only [zeroPadTensor3_apply, hk, ↓reduceDIte]
      have hslice := congrFun (congrFun (htrail k hkge) i) j
      simpa [frontalSlice_apply] using hslice.symm
  rw [zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 hpv, hzero, dftAlongMode3_tProd,
    zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 hpv,
    zdftAlongMode3_eq_dftAlongMode3_zeroPadTensor3 hpv]

/-- If `p ≤ v` and all trailing slices `p ≤ k` of `zeroPadTensor3 v A * zeroPadTensor3 v B`
vanish, then `varTubalRank v (A *_v B) ≤ min (varTubalRank v A) (varTubalRank v B)`. -/
theorem varTubalRank_varTProd_le_min_of_trailing_zero {v p m r n : ℕ} (hpv : p ≤ v)
    (A : RealTensor3 m r p) (B : RealTensor3 r n p)
    (htrail : ∀ k : Fin v, p ≤ k.1 →
      frontalSlice (tProd (zeroPadTensor3 v A) (zeroPadTensor3 v B)) k = 0) :
    varTubalRank v (varTProd v A B) ≤ min (varTubalRank v A) (varTubalRank v B) :=
  varTubalRank_le_min_of_eq_hProd A B
    (zdftAlongMode3_varTProd_of_trailing_zero hpv A B htrail) rfl rfl

/-- If `p ≤ v` and all trailing slices `p ≤ k` of `zeroPadTensor3 v A * zeroPadTensor3 v B`
vanish, then `varTubalRank v (A *_v B) ≤ r`. -/
theorem varTubalRank_varTProd_le_of_trailing_zero {v p m r n : ℕ} (hpv : p ≤ v)
    (A : RealTensor3 m r p) (B : RealTensor3 r n p)
    (htrail : ∀ k : Fin v, p ≤ k.1 →
      frontalSlice (tProd (zeroPadTensor3 v A) (zeroPadTensor3 v B)) k = 0) :
    varTubalRank v (varTProd v A B) ≤ r :=
  (varTubalRank_le_iff_exists_hProd (varTProd v A B) r).mpr
    ⟨zdftAlongMode3 v A, zdftAlongMode3 v B,
      zdftAlongMode3_varTProd_of_trailing_zero hpv A B htrail⟩

/-- Sharp general bound for the variable tubal rank of a variable T-product:
for all dimensions `m, r, n, p, v`, `varTubalRank v (A *_v B) ≤ min (min m n) (p * r)`. -/
theorem varTubalRank_varTProd_le_mul {m r n p v : ℕ}
    (A : RealTensor3 m r p) (B : RealTensor3 r n p) :
    varTubalRank v (varTProd v A B) ≤ min (min m n) (p * r) := by
  rw [varTubalRank_le_iff]
  intro l
  let S := frontalSlice (zdftAlongMode3 v (varTProd v A B)) l
  let L : Matrix (Fin m) (Fin r × Fin p) ℂ :=
    Matrix.of fun i sy ↦
      ∑ k : Fin p, ∑ x : Fin p,
        if 0 < v ∧ (x.1 + sy.2.1) % v = k.1 % v then
          dftOmega v ^ (l.1 * k.1) * (A i sy.1 x : ℂ)
        else 0
  let R : Matrix (Fin r × Fin p) (Fin n) ℂ :=
    Matrix.of fun sy j ↦ (B sy.1 j sy.2 : ℂ)
  have hfac : S = L * R := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    change zdftAlongMode3 v (varTProd v A B) i j l = _
    rw [zdftAlongMode3_apply]
    have hinner (k : Fin p) :
        dftOmega v ^ (l.1 * k.1) * ((varTProd v A B i j k : ℝ) : ℂ) =
          ∑ s : Fin r, ∑ y : Fin p, ∑ x : Fin p,
            if 0 < v ∧ (x.1 + y.1) % v = k.1 % v then
              dftOmega v ^ (l.1 * k.1) * (A i s x : ℂ) * (B s j y : ℂ)
            else 0 := by
      rw [varTProd_apply, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [varVecProd_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp [mul_assoc]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [L, R]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hm : S.rank ≤ m := by
    simpa [Fintype.card_fin] using S.rank_le_card_height
  have hn : S.rank ≤ n := by
    simpa [Fintype.card_fin] using S.rank_le_card_width
  have hpr : S.rank ≤ p * r := by
    rw [hfac]
    refine (Matrix.rank_mul_le_left L R).trans ?_
    simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using L.rank_le_card_width
  exact le_min (le_min hm hn) hpr

end VariableTubalRankAndHProd

end Papers.arxiv_2305_07837
