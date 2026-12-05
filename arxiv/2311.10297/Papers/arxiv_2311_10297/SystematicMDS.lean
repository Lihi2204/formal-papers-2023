module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v1), https://arxiv.org/abs/2311.10297v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Systematic Superregular / MDS Wiretap-II Matrices and Linear Layer Coding

Formalization of Lemma 6 (`\Label{L425}`) and its wiretap-II linear layer encoder/decoder from
Masahito Hayashi, *"Secure network coding with adaptive and active attack"* (`arXiv:2311.10297v1`),
Section 10.2 (`\Label{S8}`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2311_10297.vandermondeRect`,
  `Papers.arxiv_2311_10297.systematicMDSMatrix`,
  `Papers.arxiv_2311_10297.systematicMDSMatrix_castLE`,
  `Papers.arxiv_2311_10297.isUnit_systematicMDSMatrix_submatrix`,
  `Papers.arxiv_2311_10297.exists_systematicMDSMatrix_field`,
  `Papers.arxiv_2311_10297.exists_systematicMDSMatrix_galoisField`:
  systematic $r \times k$ MDS wiretap-II matrices over any field with at least $k$ elements and
  over finite extension fields $\mathbb{F}_{q^{n_{k,r}}}$.
- `Papers.arxiv_2311_10297.not_exists_allSubmatrix_isUnit_zmod_two_pow`,
  `Papers.arxiv_2311_10297.not_exists_allSubmatrix_isUnit_of_lt_m`:
  counterexamples documenting the ring-carrier ($\mathbb{Z}_{q^{n_{k,r}}}$ vs.
  $\mathbb{F}_{q^{n_{k,r}}}$) and identity-prefix dimension ($m = r$) errata in Lemma 6.
- `Papers.arxiv_2311_10297.unicastLayerLinearEncode`,
  `Papers.arxiv_2311_10297.unicastLayerLinearDecode`,
  `Papers.arxiv_2311_10297.unicastLayerLinearDecode_encode`,
  `Papers.arxiv_2311_10297.unicastLayerLinearEncode_wiretap_bijective`:
  wiretap-II linear layer encoder, exact linear decoder, and bijective masking on arbitrary
  $r$-subsets of edges.

## Source correspondence

In `Hayashi2.tex` (`\Label{S8}`, `\Label{L425}`, lines 947–976):
- Lemma 6 (`\Label{L425}`): `systematicMDSMatrix`, `systematicMDSMatrix_castLE`,
  `isUnit_systematicMDSMatrix_submatrix`, `exists_systematicMDSMatrix_field`,
  `exists_systematicMDSMatrix_galoisField`, `not_exists_allSubmatrix_isUnit_zmod_two_pow`,
  `not_exists_allSubmatrix_isUnit_of_lt_m`.
- Wiretap-II $(k, r)$ linear layer code: `unicastLayerLinearEncode`, `unicastLayerLinearDecode`,
  `unicastLayerLinearDecode_encode`, `unicastLayerLinearEncode_wiretap_bijective`.

## Formalization Notes

See `Papers/arxiv_2311_10297/README.md` (`## Formalization Notes`):
1. Over $\mathbb{Z}_{q^n}$ (`ZMod (2 ^ n)` for $q = 2, k = 4, r = 2$), no $2 \times 4$ matrix has
   all $2 \times 2$ submatrices invertible (`not_exists_allSubmatrix_isUnit_zmod_two_pow`); over
   $\mathbb{F}_{q^{n_{k,r}}}$ (`GaloisField p (a * n)`), such a matrix exists
   (`exists_systematicMDSMatrix_galoisField`).
2. The unbound variable $m$ in "$v_{i,j} = \delta_{i,j}$ for $j = 1, \dots, m$" must satisfy
   $m = r$; if $m > r$, column $r + 1$ is zero (`not_exists_allSubmatrix_isUnit_of_lt_m`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2311_10297

section SystematicMDSMatrix

variable {K : Type*} [Field K]

/-- Rectangular $r \times k$ Vandermonde matrix with $(i, j)$-entry $\alpha_j^i$. -/
def vandermondeRect {r k : ℕ} (α : Fin k → K) : Matrix (Fin r) (Fin k) K :=
  Matrix.of fun i j ↦ (α j) ^ (i : ℕ)

/-- Definitional unfolding of `vandermondeRect`. -/
@[simp, grind =]
lemma vandermondeRect_apply {r k : ℕ} (α : Fin k → K) (i : Fin r) (j : Fin k) :
    vandermondeRect α i j = (α j) ^ (i : ℕ) := by rfl

/-- Selecting $r$ columns of `vandermondeRect α` via `s : Fin r → Fin k` yields the transpose of
the square Vandermonde matrix `Matrix.vandermonde (α ∘ s)`. -/
lemma vandermondeRect_submatrix_eq_transpose {r k : ℕ} (α : Fin k → K) (s : Fin r → Fin k) :
    (vandermondeRect α).submatrix id s = (Matrix.vandermonde (α ∘ s))ᵀ := by
  ext i j; simp [vandermondeRect, Matrix.vandermonde]

/-- For injective `α : Fin k → K` and injective `s : Fin r → Fin k`, the $r \times r$ submatrix
`(vandermondeRect α).submatrix id s` has nonzero determinant. -/
theorem det_vandermondeRect_submatrix_ne_zero {r k : ℕ} {α : Fin k → K}
    (hα : Function.Injective α) {s : Fin r → Fin k} (hs : Function.Injective s) :
    ((vandermondeRect α).submatrix id s).det ≠ 0 := by
  rw [vandermondeRect_submatrix_eq_transpose, Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : j ≠ i := (Finset.mem_Ioi.mp hj).ne'
  exact sub_ne_zero.mpr fun hEq ↦ hij (hs (hα hEq))

/-- For injective `α : Fin k → K` and injective `s : Fin r → Fin k`, the $r \times r$ submatrix
`(vandermondeRect α).submatrix id s` is a unit in `Matrix (Fin r) (Fin r) K`. -/
theorem isUnit_vandermondeRect_submatrix {r k : ℕ} {α : Fin k → K}
    (hα : Function.Injective α) {s : Fin r → Fin k} (hs : Function.Injective s) :
    IsUnit ((vandermondeRect α).submatrix (id : Fin r → Fin r) s) :=
  (Matrix.isUnit_iff_isUnit_det ((vandermondeRect α).submatrix (id : Fin r → Fin r) s)).mpr
    (isUnit_iff_ne_zero.mpr (det_vandermondeRect_submatrix_ne_zero hα hs))

/-- Systematic $r \times k$ MDS / superregular matrix normalized so that its leading $r \times r$
block on the first $r$ columns is the identity matrix. -/
def systematicMDSMatrix {r k : ℕ} (hkr : r < k) (α : Fin k → K) : Matrix (Fin r) (Fin k) K :=
  ((vandermondeRect α).submatrix id (Fin.castLE hkr.le))⁻¹ * vandermondeRect α

/-- Definitional unfolding of `systematicMDSMatrix`. -/
lemma systematicMDSMatrix_def {r k : ℕ} (hkr : r < k) (α : Fin k → K) :
    systematicMDSMatrix hkr α =
      ((vandermondeRect α).submatrix id (Fin.castLE hkr.le))⁻¹ * vandermondeRect α := by rfl

private lemma mul_submatrix_id {r k : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (B : Matrix (Fin r) (Fin k) K) (s : Fin r → Fin k) :
    (A * B).submatrix id s = A * (B.submatrix id s) := by
  ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply]

/-- For injective `α : Fin k → K`, the leading $r \times r$ submatrix of `systematicMDSMatrix hkr α`
on the first $r$ columns is the identity matrix `1`. -/
theorem systematicMDSMatrix_submatrix_castLE {r k : ℕ} (hkr : r < k) {α : Fin k → K}
    (hα : Function.Injective α) :
    (systematicMDSMatrix hkr α).submatrix id (Fin.castLE hkr.le) = 1 := by
  rw [systematicMDSMatrix_def, mul_submatrix_id]
  have hdet := det_vandermondeRect_submatrix_ne_zero hα (Fin.castLE_injective hkr.le)
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)

/-- The first $r$ columns of `systematicMDSMatrix hkr α` satisfy $v_{i,j} = \delta_{i,j}$ for all
$i, j \in \mathrm{Fin}\,r$. -/
@[simp, grind =]
theorem systematicMDSMatrix_castLE {r k : ℕ} (hkr : r < k) {α : Fin k → K}
    (hα : Function.Injective α) (i j : Fin r) :
    systematicMDSMatrix hkr α i (Fin.castLE hkr.le j) = if i = j then 1 else 0 := by
  have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) K ↦ M i j)
    (systematicMDSMatrix_submatrix_castLE hkr hα)
  simpa [Matrix.submatrix_apply, Matrix.one_apply] using h1

/-- Every $r \times r$ submatrix of `systematicMDSMatrix hkr α` selected by an injective column map
`s : Fin r → Fin k` is invertible (`IsUnit`). -/
theorem isUnit_systematicMDSMatrix_submatrix {r k : ℕ} (hkr : r < k) {α : Fin k → K}
    (hα : Function.Injective α) {s : Fin r → Fin k} (hs : Function.Injective s) :
    IsUnit ((systematicMDSMatrix hkr α).submatrix (id : Fin r → Fin r) s) := by
  rw [systematicMDSMatrix_def, mul_submatrix_id]
  let A : Matrix (Fin r) (Fin r) K :=
    (vandermondeRect α).submatrix (id : Fin r → Fin r) (Fin.castLE hkr.le)
  have hdet0 : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_vandermondeRect_submatrix_ne_zero hα (Fin.castLE_injective hkr.le))
  have hinv : IsUnit A⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det A⁻¹).mpr ((Matrix.det_nonsing_inv A).symm ▸ hdet0.ringInverse)
  exact hinv.mul (isUnit_vandermondeRect_submatrix hα hs)

/-- Existential form of the systematic MDS matrix lemma over any field `K` containing at least `k`
distinct elements (`k > r`). -/
theorem exists_systematicMDSMatrix_field {r k : ℕ} (hkr : r < k)
    (hcard : ∃ α : Fin k → K, Function.Injective α) :
    ∃ v : Fin r → Fin k → K,
      (∀ i j : Fin r, v i (Fin.castLE hkr.le j) = if i = j then 1 else 0) ∧
      (∀ s : Fin r → Fin k, Function.Injective s →
        IsUnit (Matrix.of fun i j : Fin r ↦ v i (s j))) := by
  rcases hcard with ⟨α, hα⟩
  exact ⟨systematicMDSMatrix hkr α, systematicMDSMatrix_castLE hkr hα,
    fun _ hs ↦ isUnit_systematicMDSMatrix_submatrix hkr hα hs⟩

/-- **Repaired Systematic MDS Matrix Lemma over Finite Extension Fields**: for any prime power
$q = p^a$ (`p` prime, $a \ge 1$) and any natural numbers $k > r$, there exist an extension degree
$n_{k,r} \ge 1$ and an $r \times k$ matrix $v$ over $\mathbb{F}_{q^{n_{k,r}}}$
(`GaloisField p (a * n)`) such that $v_{i,j} = \delta_{i,j}$ for $1 \le i, j \le r$ and every
$r \times r$ submatrix $(v_{i, s(j)})_{i, j}$ indexed by an injective map
$s : \mathrm{Fin}\,r \to \mathrm{Fin}\,k$ is invertible. -/
theorem exists_systematicMDSMatrix_galoisField (p a : ℕ) [Fact (Nat.Prime p)] (ha : 1 ≤ a)
    {r k : ℕ} (hkr : r < k) :
    ∃ n : ℕ, ∃ _ : NeZero (a * n),
      ∃ v : Fin r → Fin k → GaloisField p (a * n),
        (∀ i j : Fin r, v i (Fin.castLE hkr.le j) = if i = j then 1 else 0) ∧
        (∀ s : Fin r → Fin k, Function.Injective s →
          IsUnit (Matrix.of fun i j : Fin r ↦ v i (s j))) := by
  let n : ℕ := k + 1
  have hn_pos : 0 < a * n := Nat.mul_pos (by omega) (by omega)
  let _ : NeZero (a * n) := ⟨hn_pos.ne'⟩
  let _ : Fintype (GaloisField p (a * n)) := Fintype.ofFinite (GaloisField p (a * n))
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hcard_le : Fintype.card (Fin k) ≤ Fintype.card (GaloisField p (a * n)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card p (a * n) hn_pos.ne']
    have h1 : k < 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k)).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : 2 ^ (k + 1) ≤ p ^ (a * n) :=
      (Nat.pow_le_pow_left hp2 (k + 1)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left n (by omega)))
    exact (h1.trans_le h2).le
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  obtain ⟨v, hv1, hv2⟩ := exists_systematicMDSMatrix_field (K := GaloisField p (a * n)) hkr
    ⟨emb, emb.injective⟩
  exact ⟨n, inferInstance, v, hv1, hv2⟩

/-- **Erratum Counterexample 1 (Failure over the literal ring $\mathbb{Z}_{q^n}$)**: for
$q = 2, k = 4, r = 2$ and every $n \ge 1$, there does not exist any $2 \times 4$ matrix
$v : \mathrm{Fin}\,2 \to \mathrm{Fin}\,4 \to \mathbb{Z}/2^n\mathbb{Z}$ whose $2 \times 2$
submatrices $(v_{i, s(j)})_{i, j}$ are all invertible for injective
$s : \mathrm{Fin}\,2 \to \mathrm{Fin}\,4$. -/
theorem not_exists_allSubmatrix_isUnit_zmod_two_pow (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ v : Fin 2 → Fin 4 → ZMod (2 ^ n),
      ∀ s : Fin 2 → Fin 4, Function.Injective s →
        IsUnit (Matrix.of fun i j : Fin 2 ↦ v i (s j)) := by
  rintro ⟨v, hv⟩
  let π : ZMod (2 ^ n) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
  let w : Fin 4 → (Fin 2 → ZMod 2) := fun j i ↦ π (v i j)
  have hdet_ne : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → w j₁ 0 * w j₂ 1 - w j₂ 0 * w j₁ 1 ≠ 0 := by
    intro j₁ j₂ hne
    let s : Fin 2 → Fin 4 := ![j₁, j₂]
    have hs : Function.Injective s := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hne (by simpa [s] using hab))
      · exact False.elim (hne (by simpa [s] using hab.symm))
      · rfl
    have hunit : IsUnit (Matrix.of fun i j : Fin 2 ↦ v i (s j)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hv s hs)
    have hπ_ne : π (Matrix.of fun i j : Fin 2 ↦ v i (s j)).det ≠ 0 := (hunit.map π).ne_zero
    rw [Matrix.det_fin_two] at hπ_ne
    simpa [s, w] using hπ_ne
  have hw_ne_zero : ∀ j : Fin 4, w j ≠ 0 := fun j h0 ↦ by
    have h00 : w j 0 = 0 := congrFun h0 0
    have h01 : w j 1 = 0 := congrFun h0 1
    have hne : j ≠ j + 1 := by fin_cases j <;> decide
    exact hdet_ne j (j + 1) hne (by rw [h00, h01]; ring)
  have hw_inj : Function.Injective w := fun j₁ j₂ hEq ↦ by
    by_contra hne
    exact hdet_ne j₁ j₂ hne (by rw [hEq]; ring)
  have hsub : (Finset.univ.image w : Finset (Fin 2 → ZMod 2)) ⊆ Finset.univ.erase 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨hw_ne_zero j, Finset.mem_univ _⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hw_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card] at hcard_le
  omega

/-- **Erratum Counterexample 2 (Inconsistency of $v_{i,j} = \delta_{i,j}$ for $j = 1, \dots, m$
when $m > r$)**: over any nontrivial commutative ring `R`, if $1 \le r < m \le k$, no $r \times k$
matrix $v$ with $v_{i,j} = \delta_{i,j}$ for $1 \le j \le m$ can have all $r \times r$ submatrices
invertible, because column $r + 1 \le m$ is identically zero. -/
theorem not_exists_allSubmatrix_isUnit_of_lt_m {R : Type*} [CommRing R] [Nontrivial R]
    {r m k : ℕ} (hr : 1 ≤ r) (hrm : r < m) (hmk : m ≤ k) :
    ¬ ∃ v : Fin r → Fin k → R,
      (∀ (i : Fin r) (j : Fin m),
        v i (Fin.castLE hmk j) = if (i : ℕ) = (j : ℕ) then 1 else 0) ∧
      (∀ s : Fin r → Fin k, Function.Injective s →
        IsUnit (Matrix.of fun i j : Fin r ↦ v i (s j))) := by
  rintro ⟨v, hv_id, hv_unit⟩
  let s : Fin r → Fin k := fun j ↦
    if j.val = 0 then ⟨r, hrm.trans_le hmk⟩ else ⟨j.val, j.isLt.trans (hrm.trans_le hmk)⟩
  have hs_inj : Function.Injective s := fun j₁ j₂ hEq ↦ by
    have hval := congrArg Fin.val hEq
    dsimp [s] at hval
    split_ifs at hval with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso; simp only at hval; have := j₂.isLt; omega
    · exfalso; simp only at hval; have := j₁.isLt; omega
    · exact Fin.ext hval
  have hM_unit := (Matrix.isUnit_iff_isUnit_det _).mp (hv_unit s hs_inj)
  let j₀ : Fin r := ⟨0, hr⟩
  have hcol_zero : ∀ i : Fin r, (Matrix.of fun i j : Fin r ↦ v i (s j)) i j₀ = 0 := fun i ↦ by
    change v i (s j₀) = 0
    have hs0 : s j₀ = Fin.castLE hmk ⟨r, hrm⟩ := rfl
    rw [hs0, hv_id i ⟨r, hrm⟩, ite_eq_right_iff]
    exact fun hi ↦ False.elim (i.isLt.ne hi)
  exact hM_unit.ne_zero (Matrix.det_eq_zero_of_column_eq_zero j₀ hcol_zero)

end SystematicMDSMatrix

/-! ### Non-local linear wiretap-II layer encoder, decoder, and bijective masking -/

section LinearLayerCode

variable {K : Type*} [Field K]

/-- Message embedding vector in $K^k$ placing `msg : Fin (k - r) → K` in the last $k - r$
coordinates and $0$ in the first $r$ coordinates. -/
def unicastLayerMsgOffset {r k : ℕ} (msg : Fin (k - r) → K) (j : Fin k) : K :=
  if hj : r ≤ j.val then msg ⟨j.val - r, by omega⟩ else 0

/-- Definitional unfolding of `unicastLayerMsgOffset`. -/
lemma unicastLayerMsgOffset_def {r k : ℕ} (msg : Fin (k - r) → K) (j : Fin k) :
    unicastLayerMsgOffset msg j = if hj : r ≤ j.val then msg ⟨j.val - r, by omega⟩ else 0 := by rfl

/-- On the first $r$ coordinates (`Fin.castLE hkr.le j`), `unicastLayerMsgOffset msg` vanishes. -/
@[simp, grind =]
lemma unicastLayerMsgOffset_castLE {r k : ℕ} (hkr : r < k) (msg : Fin (k - r) → K) (j : Fin r) :
    unicastLayerMsgOffset msg (Fin.castLE hkr.le j) = 0 := by
  rw [unicastLayerMsgOffset_def, dite_eq_right_iff]
  exact fun hj ↦ False.elim (j.isLt.not_ge hj)

/-- Non-local linear wiretap-II layer encoder mapping a message vector `msg : Fin (k - r) → K` and
a random mask vector `mask : Fin r → K` to the $k$-edge transmission vector using
`systematicMDSMatrix hkr α`. -/
def unicastLayerLinearEncode {r k : ℕ} (hkr : r < k) (α : Fin k → K)
    (msg : Fin (k - r) → K) (mask : Fin r → K) (j : Fin k) : K :=
  unicastLayerMsgOffset msg j + ∑ i : Fin r, mask i * systematicMDSMatrix hkr α i j

/-- Definitional unfolding of `unicastLayerLinearEncode`. -/
lemma unicastLayerLinearEncode_def {r k : ℕ} (hkr : r < k) (α : Fin k → K)
    (msg : Fin (k - r) → K) (mask : Fin r → K) (j : Fin k) :
    unicastLayerLinearEncode hkr α msg mask j =
      unicastLayerMsgOffset msg j + ∑ i : Fin r, mask i * systematicMDSMatrix hkr α i j := by rfl

/-- On the first $r$ edges, `unicastLayerLinearEncode` transmits the mask symbols directly:
`unicastLayerLinearEncode hkr α msg mask (Fin.castLE hkr.le j) = mask j`. -/
@[simp, grind =]
theorem unicastLayerLinearEncode_castLE {r k : ℕ} (hkr : r < k) {α : Fin k → K}
    (hα : Function.Injective α) (msg : Fin (k - r) → K) (mask : Fin r → K) (j : Fin r) :
    unicastLayerLinearEncode hkr α msg mask (Fin.castLE hkr.le j) = mask j := by
  rw [unicastLayerLinearEncode_def, unicastLayerMsgOffset_castLE hkr, zero_add]
  simp_rw [systematicMDSMatrix_castLE hkr hα]
  rw [Finset.sum_eq_single j] <;> simp +contextual

/-- Linear layer decoder recovering the $(k - r)$-symbol message vector from all $k$ received edge
symbols `y : Fin k → K`. -/
def unicastLayerLinearDecode {r k : ℕ} (hkr : r < k) (α : Fin k → K)
    (y : Fin k → K) (l : Fin (k - r)) : K :=
  y ⟨r + l.val, by omega⟩ -
    ∑ i : Fin r, y (Fin.castLE hkr.le i) * systematicMDSMatrix hkr α i ⟨r + l.val, by omega⟩

/-- Definitional unfolding of `unicastLayerLinearDecode`. -/
lemma unicastLayerLinearDecode_def {r k : ℕ} (hkr : r < k) (α : Fin k → K)
    (y : Fin k → K) (l : Fin (k - r)) :
    unicastLayerLinearDecode hkr α y l =
      y ⟨r + l.val, by omega⟩ -
        ∑ i : Fin r,
          y (Fin.castLE hkr.le i) * systematicMDSMatrix hkr α i ⟨r + l.val, by omega⟩ := by rfl

/-- **Exact Linear Decodability**: for any injective `α : Fin k → K`, any message vector
`msg : Fin (k - r) → K`, and any mask vector `mask : Fin r → K`, decoding the encoded $k$-edge
vector recovers `msg` identically. -/
@[simp, grind =]
theorem unicastLayerLinearDecode_encode {r k : ℕ} (hkr : r < k) {α : Fin k → K}
    (hα : Function.Injective α) (msg : Fin (k - r) → K) (mask : Fin r → K) :
    unicastLayerLinearDecode hkr α (unicastLayerLinearEncode hkr α msg mask) = msg := by
  ext l
  rw [unicastLayerLinearDecode_def]
  simp_rw [unicastLayerLinearEncode_castLE hkr hα]
  rw [unicastLayerLinearEncode_def, add_sub_cancel_right, unicastLayerMsgOffset_def]
  split_ifs with hj
  · congr 1; ext; dsimp; omega
  · exfalso; dsimp at hj; omega

/-- **Additivity of `unicastLayerLinearDecode`**: the linear layer decoder is additive in the
received $k$-edge vector. -/
theorem unicastLayerLinearDecode_add {r k : ℕ} (hkr : r < k) (α : Fin k → K)
    (y₁ y₂ : Fin k → K) :
    unicastLayerLinearDecode hkr α (y₁ + y₂) =
      unicastLayerLinearDecode hkr α y₁ + unicastLayerLinearDecode hkr α y₂ := by
  ext l
  simp only [unicastLayerLinearDecode_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- **Additivity of `unicastLayerLinearEncode`**: the wiretap-II linear layer encoder is additive in
`(msg, mask)`. -/
theorem unicastLayerLinearEncode_add {r k : ℕ} (hkr : r < k) (α : Fin k → K)
    (msg₁ msg₂ : Fin (k - r) → K) (mask₁ mask₂ : Fin r → K) :
    unicastLayerLinearEncode hkr α (msg₁ + msg₂) (mask₁ + mask₂) =
      unicastLayerLinearEncode hkr α msg₁ mask₁ +
        unicastLayerLinearEncode hkr α msg₂ mask₂ := by
  ext j
  simp only [unicastLayerLinearEncode_def, unicastLayerMsgOffset_def, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  split_ifs <;> ring

/-- **Wiretap-II Bijective Masking on Arbitrary $r$-Subsets**: for any injective evaluation tuple
`α : Fin k → K`, any injective wiretap selection `s : Fin r → Fin k`, and any fixed message
`msg : Fin (k - r) → K`, the map sending the mask vector `mask : Fin r → K` to Eve's observed
$r$-tuple `(fun j : Fin r ↦ unicastLayerLinearEncode hkr α msg mask (s j))` is bijective. -/
theorem unicastLayerLinearEncode_wiretap_bijective {r k : ℕ} (hkr : r < k) {α : Fin k → K}
    (hα : Function.Injective α) {s : Fin r → Fin k} (hs : Function.Injective s)
    (msg : Fin (k - r) → K) :
    Function.Bijective
      (fun (mask : Fin r → K) (j : Fin r) ↦ unicastLayerLinearEncode hkr α msg mask (s j)) := by
  let M : Matrix (Fin r) (Fin r) K :=
    (systematicMDSMatrix hkr α).submatrix (id : Fin r → Fin r) s
  have hM_unit : IsUnit M := isUnit_systematicMDSMatrix_submatrix hkr hα hs
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hMT_det : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  let invMap : (Fin r → K) → (Fin r → K) := fun z ↦
    (Mᵀ)⁻¹.mulVec (fun j ↦ z j - unicastLayerMsgOffset msg (s j))
  have hmulVec_eq : ∀ (mask : Fin r → K) (j : Fin r),
      unicastLayerLinearEncode hkr α msg mask (s j) =
        unicastLayerMsgOffset msg (s j) + (Mᵀ.mulVec mask) j := fun mask j ↦ by
    simp [unicastLayerLinearEncode_def, M, Matrix.mulVec, dotProduct, mul_comm]
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun mask ↦ ?_, fun z ↦ ?_⟩
  · dsimp [invMap]; simp_rw [hmulVec_eq, add_sub_cancel_left]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT_det, Matrix.one_mulVec]
  · ext j; dsimp only; rw [hmulVec_eq (invMap z) j]; dsimp [invMap]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMT_det, Matrix.one_mulVec,
      add_sub_cancel]

/-- **Wiretap-II Bijective Masking with Arbitrary Additive Perturbation**: adding any fixed offset
vector `δ : Fin r → K` (such as the adversarial impulse response of prior active modifications)
preserves bijectivity of the mask-to-observation map on every injective $r$-subset `s`. -/
theorem unicastLayerLinearEncode_wiretap_add_bijective {r k : ℕ} (hkr : r < k) {α : Fin k → K}
    (hα : Function.Injective α) {s : Fin r → Fin k} (hs : Function.Injective s)
    (msg : Fin (k - r) → K) (δ : Fin r → K) :
    Function.Bijective
      (fun (mask : Fin r → K) (j : Fin r) ↦
        unicastLayerLinearEncode hkr α msg mask (s j) + δ j) := by
  have h1 := unicastLayerLinearEncode_wiretap_bijective hkr hα hs msg
  have h2 : Function.Bijective (fun (z : Fin r → K) (j : Fin r) ↦ z j + δ j) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun z j ↦ z j - δ j, fun z ↦ by ext j; ring, fun z ↦ by ext j; ring⟩
  exact h2.comp h1

end LinearLayerCode

end Papers.arxiv_2311_10297

end
