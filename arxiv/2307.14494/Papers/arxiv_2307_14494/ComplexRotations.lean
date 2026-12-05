module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2307_14494.ComplexBilinear
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Complex Orthogonal Plane Eliminators

This module formalizes $2 \times 2$ complex orthogonal eliminators and their $(k, k+1)$-plane
embeddings in $\mathrm{SO}_n(\mathbb{C}) \subseteq \mathrm{O}_n(\mathbb{C})$ from Section 2.4 of
Hanwen Zhang and Vladimir Rokhlin, *Finding roots of complex analytic functions via generalized
colleague matrices* (`arXiv:2307.14494`), under standard Lean axioms.

## Main declarations

* `Matrix.planarComplexRot`, `Matrix.complexEliminator`: $2 \times 2$ complex orthogonal matrices
  eliminating the first entry of any non-isotropic vector $x \in \mathbb{C}^2$
  ($x_0^2 + x_1^2 \ne 0$ or $x = 0$).
* `Matrix.planeOrthogonal`: embedding of a $2 \times 2$ complex matrix into the $(k, k+1)$-plane of
  $\mathbb{C}^{n \times n}$, with membership in `Matrix.specialOrthogonalGroup` and
  `Matrix.orthogonalGroup`.

## Source correspondence

* Section 2.4 (`\label{lem:rot}`, `main.tex:384-398`).

## Formalization Notes

None.
-/

public section

namespace Matrix

/-! ### Planar $2 \times 2$ complex orthogonal eliminators -/

/-- Planar $2 \times 2$ complex orthogonal matrix $\begin{pmatrix} c & -s \\ s & c \end{pmatrix}$.
When $c^2 + s^2 = 1$, this matrix belongs to $\mathrm{SO}_2(\mathbb{C})$. -/
def planarComplexRot (c s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then c else -s
    else
      if j = 0 then s else c

theorem planarComplexRot_def (c s : ℂ) :
    planarComplexRot c s =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then c else -s
        else
          if j = 0 then s else c := by
  rfl

@[simp, grind =]
theorem planarComplexRot_apply_zero_zero (c s : ℂ) : planarComplexRot c s 0 0 = c := by rfl

@[simp, grind =]
theorem planarComplexRot_apply_zero_one (c s : ℂ) : planarComplexRot c s 0 1 = -s := by rfl

@[simp, grind =]
theorem planarComplexRot_apply_one_zero (c s : ℂ) : planarComplexRot c s 1 0 = s := by rfl

@[simp, grind =]
theorem planarComplexRot_apply_one_one (c s : ℂ) : planarComplexRot c s 1 1 = c := by rfl

@[simp, grind =]
theorem planarComplexRot_one_zero : planarComplexRot 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem planarComplexRot_transpose (c s : ℂ) :
    (planarComplexRot c s)ᵀ = planarComplexRot c (-s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem planarComplexRot_mul_planarComplexRot (c₁ s₁ c₂ s₂ : ℂ) :
    planarComplexRot c₁ s₁ * planarComplexRot c₂ s₂ =
      planarComplexRot (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      planarComplexRot_apply_zero_zero, planarComplexRot_apply_zero_one,
      planarComplexRot_apply_one_zero, planarComplexRot_apply_one_one] <;> ring

@[simp, grind =]
theorem det_planarComplexRot (c s : ℂ) :
    (planarComplexRot c s).det = c ^ 2 + s ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, planarComplexRot_apply_zero_zero, planarComplexRot_apply_one_one,
    planarComplexRot_apply_zero_one, planarComplexRot_apply_one_zero]
  ring

/-- Product of `planarComplexRot c s` with its transpose equals `(c ^ 2 + s ^ 2) • 1`. -/
theorem planarComplexRot_mul_transpose (c s : ℂ) :
    planarComplexRot c s * (planarComplexRot c s)ᵀ =
      (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [planarComplexRot_transpose, planarComplexRot_mul_planarComplexRot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, planarComplexRot_apply_zero_zero,
      planarComplexRot_apply_zero_one, planarComplexRot_apply_one_zero,
      planarComplexRot_apply_one_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring

/-- Product of `(planarComplexRot c s)ᵀ` with `planarComplexRot c s` equals
`(c ^ 2 + s ^ 2) • 1`. -/
theorem planarComplexRot_transpose_mul (c s : ℂ) :
    (planarComplexRot c s)ᵀ * planarComplexRot c s =
      (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [planarComplexRot_transpose, planarComplexRot_mul_planarComplexRot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, planarComplexRot_apply_zero_zero,
      planarComplexRot_apply_zero_one, planarComplexRot_apply_one_zero,
      planarComplexRot_apply_one_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring

@[simp, grind =]
theorem planarComplexRot_mem_specialOrthogonalGroup (c s : ℂ) :
    planarComplexRot c s ∈ specialOrthogonalGroup (Fin 2) ℂ ↔ c ^ 2 + s ^ 2 = 1 := by
  rw [mem_specialOrthogonalGroup_fin_two_iff]
  simp

/-- When $c^2 + s^2 = 1$, `planarComplexRot c s` belongs to `orthogonalGroup (Fin 2) ℂ`. -/
theorem planarComplexRot_mem_orthogonalGroup {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) :
    planarComplexRot c s ∈ orthogonalGroup (Fin 2) ℂ :=
  ((planarComplexRot_mem_specialOrthogonalGroup c s).mpr h).1

/-- When $c^2 + s^2 = 1$, the inverse of `planarComplexRot c s` is its transpose. -/
theorem planarComplexRot_inv {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) :
    (planarComplexRot c s)⁻¹ = (planarComplexRot c s)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [planarComplexRot_mul_transpose, h, one_smul]

/-- Branch-independent $2 \times 2$ complex orthogonal elimination: for any $x \in \mathbb{C}^2$
and any nonzero $r \in \mathbb{C}$ satisfying $r^2 = x_0^2 + x_1^2$, setting $c = x_1 / r$ and
$s = x_0 / r$ yields $Q = \mathrm{planarComplexRot}\, c\, s \in \mathrm{SO}_2(\mathbb{C})$ with
$Q x = (0, r)^T$ and $Q^T = Q^{-1}$. -/
theorem planarComplexRot_eliminates (x : Fin 2 → ℂ) {r : ℂ}
    (hr : r ^ 2 = x 0 ^ 2 + x 1 ^ 2) (hr0 : r ≠ 0) :
    let c := x 1 / r
    let s := x 0 / r
    planarComplexRot c s *ᵥ x = ![0, r] ∧
      planarComplexRot c s ∈ specialOrthogonalGroup (Fin 2) ℂ ∧
      (planarComplexRot c s)ᵀ = (planarComplexRot c s)⁻¹ := by
  intro c s
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    calc
      (x 1 / r) ^ 2 + (x 0 / r) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / r ^ 2 := by ring
      _ = r ^ 2 / r ^ 2 := by rw [← hr]
      _ = 1 := div_self (pow_ne_zero 2 hr0)
  refine ⟨?_, (planarComplexRot_mem_specialOrthogonalGroup c s).mpr hcs,
    (planarComplexRot_inv hcs).symm⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      planarComplexRot_apply_zero_zero, planarComplexRot_apply_zero_one, Matrix.cons_val_zero, c, s]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      planarComplexRot_apply_one_zero, planarComplexRot_apply_one_one, Matrix.cons_val_one, c, s]
    calc
      x 0 / r * x 0 + x 1 / r * x 1 = (x 0 ^ 2 + x 1 ^ 2) / r := by ring
      _ = r ^ 2 / r := by rw [← hr]
      _ = r := by rw [sq, mul_div_cancel_right₀ r hr0]

/-- Constructive $2 \times 2$ complex orthogonal eliminator for $x \in \mathbb{C}^2$, equal to the
identity matrix when $x_0^2 + x_1^2 = 0$ and to `planarComplexRot (x 1 / r) (x 0 / r)` with
$r = \sqrt{x_0^2 + x_1^2}$ otherwise. -/
noncomputable def complexEliminator (x : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x 0 ^ 2 + x 1 ^ 2 = 0 then
    planarComplexRot 1 0
  else
    let r := Complex.complexSqrt (x 0 ^ 2 + x 1 ^ 2)
    planarComplexRot (x 1 / r) (x 0 / r)

theorem complexEliminator_def (x : Fin 2 → ℂ) :
    complexEliminator x =
      if x 0 ^ 2 + x 1 ^ 2 = 0 then
        planarComplexRot 1 0
      else
        let r := Complex.complexSqrt (x 0 ^ 2 + x 1 ^ 2)
        planarComplexRot (x 1 / r) (x 0 / r) := by
  rfl

@[simp, grind =]
theorem complexEliminator_zero : complexEliminator 0 = 1 := by
  simp [complexEliminator]

/-- For every $x \in \mathbb{C}^2$, `complexEliminator x` belongs to
`specialOrthogonalGroup (Fin 2) ℂ`. -/
@[simp]
theorem complexEliminator_mem_specialOrthogonalGroup (x : Fin 2 → ℂ) :
    complexEliminator x ∈ specialOrthogonalGroup (Fin 2) ℂ := by
  by_cases h0 : x 0 ^ 2 + x 1 ^ 2 = 0
  · simp [complexEliminator, h0]
  · simp only [complexEliminator, h0, ↓reduceIte]
    have hr0 : Complex.complexSqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by simpa using h0
    exact (planarComplexRot_eliminates x (Complex.complexSqrt_sq _) hr0).2.1

/-- For every $x \in \mathbb{C}^2$, `complexEliminator x` belongs to
`orthogonalGroup (Fin 2) ℂ`. -/
@[simp]
theorem complexEliminator_mem_orthogonalGroup (x : Fin 2 → ℂ) :
    complexEliminator x ∈ orthogonalGroup (Fin 2) ℂ :=
  (complexEliminator_mem_specialOrthogonalGroup x).1

@[simp, grind =]
theorem complexEliminator_transpose_mul_self (x : Fin 2 → ℂ) :
    (complexEliminator x)ᵀ * complexEliminator x = 1 := by
  rw [← mem_orthogonalGroup_iff']
  exact complexEliminator_mem_orthogonalGroup x

@[simp, grind =]
theorem complexEliminator_mul_transpose_self (x : Fin 2 → ℂ) :
    complexEliminator x * (complexEliminator x)ᵀ = 1 := by
  rw [← mem_orthogonalGroup_iff]
  exact complexEliminator_mem_orthogonalGroup x

@[simp, grind =]
theorem det_complexEliminator (x : Fin 2 → ℂ) :
    (complexEliminator x).det = 1 :=
  (complexEliminator_mem_specialOrthogonalGroup x).2

/-- The inverse of `complexEliminator x` is its transpose for every $x \in \mathbb{C}^2$. -/
theorem complexEliminator_inv (x : Fin 2 → ℂ) :
    (complexEliminator x)⁻¹ = (complexEliminator x)ᵀ :=
  Matrix.inv_eq_right_inv (complexEliminator_mul_transpose_self x)

/-- Whenever $x_0^2 + x_1^2 \ne 0$ or $x = 0$, `complexEliminator x` maps $x$ to
$(0, \sqrt{x_0^2 + x_1^2})^T$. -/
theorem complexEliminator_mulVec {x : Fin 2 → ℂ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∨ x = 0) :
    complexEliminator x *ᵥ x = ![0, Complex.complexSqrt (x 0 ^ 2 + x 1 ^ 2)] := by
  rcases hx with hne | rfl
  · simp only [complexEliminator, hne, ↓reduceIte]
    have hr0 : Complex.complexSqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by simpa using hne
    exact (planarComplexRot_eliminates x (Complex.complexSqrt_sq _) hr0).1
  · ext i
    fin_cases i <;> simp

/-- Whenever $x_0^2 + x_1^2 \ne 0$ or $x = 0$, `complexEliminator x` eliminates the first coordinate
of $x$. -/
theorem complexEliminator_mulVec_zero {x : Fin 2 → ℂ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∨ x = 0) :
    (complexEliminator x *ᵥ x) 0 = 0 := by
  rw [complexEliminator_mulVec hx]
  simp

/-- Whenever $x_0^2 + x_1^2 \ne 0$ or $x = 0$, the second coordinate of `complexEliminator x *ᵥ x`
equals $\sqrt{x_0^2 + x_1^2}$. -/
theorem complexEliminator_mulVec_one {x : Fin 2 → ℂ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∨ x = 0) :
    (complexEliminator x *ᵥ x) 1 = Complex.complexSqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [complexEliminator_mulVec hx]
  simp

/-! ### Plane embeddings of $2 \times 2$ complex orthogonal transforms -/

/-- Embedding of a $2 \times 2$ matrix $Q$ into the $(k, k+1)$ coordinate plane of
$\mathbb{C}^{n \times n}$, acting as $Q$ on indices $k$ and $k + 1$ and as the identity on all
remaining coordinates. -/
def planeOrthogonal {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let k1 : Fin n := ⟨(k : ℕ) + 1, hk⟩
  Matrix.of fun i j ↦
    if i = k then
      if j = k then Q 0 0 else if j = k1 then Q 0 1 else 0
    else if i = k1 then
      if j = k then Q 1 0 else if j = k1 then Q 1 1 else 0
    else if i = j then 1 else 0

theorem planeOrthogonal_def {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    planeOrthogonal k hk Q =
      let k1 : Fin n := ⟨(k : ℕ) + 1, hk⟩
      Matrix.of fun i j ↦
        if i = k then
          if j = k then Q 0 0 else if j = k1 then Q 0 1 else 0
        else if i = k1 then
          if j = k then Q 1 0 else if j = k1 then Q 1 1 else 0
        else if i = j then 1 else 0 := by
  rfl

private lemma fin_ne_succ_idx {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n) :
    k ≠ (⟨(k : ℕ) + 1, hk⟩ : Fin n) := by
  intro h
  have hv := congr_arg Fin.val h
  dsimp at hv
  omega

@[simp, grind =]
theorem planeOrthogonal_apply_self_self {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    planeOrthogonal k hk Q k k = Q 0 0 := by
  simp [planeOrthogonal]

@[simp, grind =]
theorem planeOrthogonal_apply_self_succ {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    planeOrthogonal k hk Q k ⟨(k : ℕ) + 1, hk⟩ = Q 0 1 := by
  have hne := (fin_ne_succ_idx k hk).symm
  simp [planeOrthogonal, hne]

@[simp, grind =]
theorem planeOrthogonal_apply_succ_self {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    planeOrthogonal k hk Q ⟨(k : ℕ) + 1, hk⟩ k = Q 1 0 := by
  have hne := (fin_ne_succ_idx k hk).symm
  simp [planeOrthogonal, hne]

@[simp, grind =]
theorem planeOrthogonal_apply_succ_succ {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    planeOrthogonal k hk Q ⟨(k : ℕ) + 1, hk⟩ ⟨(k : ℕ) + 1, hk⟩ = Q 1 1 := by
  have hne := (fin_ne_succ_idx k hk).symm
  simp [planeOrthogonal, hne]

/-- Outside rows $k$ and $k + 1$, `planeOrthogonal k hk Q` agrees with the identity matrix. -/
theorem planeOrthogonal_apply_of_ne {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) {i : Fin n} (hi : i ≠ k)
    (hi1 : i ≠ ⟨(k : ℕ) + 1, hk⟩) (j : Fin n) :
    planeOrthogonal k hk Q i j = if i = j then 1 else 0 := by
  simp [planeOrthogonal, hi, hi1]

private lemma planeOrthogonal_apply_of_ne_right {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) {j : Fin n} (hj : j ≠ k)
    (hj1 : j ≠ ⟨(k : ℕ) + 1, hk⟩) :
    planeOrthogonal k hk Q i j = if i = j then 1 else 0 := by
  by_cases hi : i = k
  · rw [hi]
    simp [planeOrthogonal, hj, hj1, Ne.symm hj]
  · by_cases hi1 : i = ⟨(k : ℕ) + 1, hk⟩
    · rw [hi1]
      have hne := (fin_ne_succ_idx k hk).symm
      simp [planeOrthogonal, hne, hj, hj1, Ne.symm hj1]
    · exact planeOrthogonal_apply_of_ne k hk Q hi hi1 j

@[simp, grind =]
theorem planeOrthogonal_one {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n) :
    planeOrthogonal k hk 1 = 1 := by
  have hne := fin_ne_succ_idx k hk
  ext i j
  by_cases hi : i = k
  · rw [hi]
    by_cases hj : j = k
    · rw [hj]; simp
    · by_cases hj1 : j = ⟨(k : ℕ) + 1, hk⟩
      · rw [hj1]; simp [hne]
      · rw [planeOrthogonal_apply_of_ne_right k hk 1 k hj hj1, Matrix.one_apply]
  · by_cases hi1 : i = ⟨(k : ℕ) + 1, hk⟩
    · rw [hi1]
      by_cases hj : j = k
      · rw [hj]; simp [hne.symm]
      · by_cases hj1 : j = ⟨(k : ℕ) + 1, hk⟩
        · rw [hj1]; simp
        · rw [planeOrthogonal_apply_of_ne_right k hk 1 ⟨(k : ℕ) + 1, hk⟩ hj hj1, Matrix.one_apply]
    · rw [planeOrthogonal_apply_of_ne k hk 1 hi hi1 j, Matrix.one_apply]

@[simp, grind =]
theorem planeOrthogonal_transpose {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (planeOrthogonal k hk Q)ᵀ = planeOrthogonal k hk Qᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hi : i = k
  · rw [hi]
    by_cases hj : j = k
    · rw [hj]; simp
    · by_cases hj1 : j = ⟨(k : ℕ) + 1, hk⟩
      · rw [hj1]; simp
      · rw [planeOrthogonal_apply_of_ne k hk Q hj hj1 k,
          planeOrthogonal_apply_of_ne_right k hk Qᵀ k hj hj1]
        simp [hj, Ne.symm hj]
  · by_cases hi1 : i = ⟨(k : ℕ) + 1, hk⟩
    · rw [hi1]
      by_cases hj : j = k
      · rw [hj]; simp
      · by_cases hj1 : j = ⟨(k : ℕ) + 1, hk⟩
        · rw [hj1]; simp
        · rw [planeOrthogonal_apply_of_ne k hk Q hj hj1 ⟨(k : ℕ) + 1, hk⟩,
            planeOrthogonal_apply_of_ne_right k hk Qᵀ ⟨(k : ℕ) + 1, hk⟩ hj hj1]
          simp [hj1, Ne.symm hj1]
    · rw [planeOrthogonal_apply_of_ne_right k hk Q j hi hi1,
        planeOrthogonal_apply_of_ne k hk Qᵀ hi hi1 j]
      simp [eq_comm]

private lemma sum_fin_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℂ)
    (hf : ∀ l : Fin n, l ≠ a → l ≠ b → f l = 0) :
    ∑ l : Fin n, f l = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb_mem]
  have hzero : ∑ x ∈ (Finset.univ.erase a).erase b, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact hf x hxa hxb
  rw [hzero, add_zero]

/-- Row $k$ of `planeOrthogonal k hk Q * M` is $Q_{00} M_{k, \cdot} + Q_{01} M_{k+1, \cdot}$. -/
@[simp, grind =]
theorem planeOrthogonal_mul_apply_self {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (planeOrthogonal k hk Q * M) k j =
      Q 0 0 * M k j + Q 0 1 * M ⟨(k : ℕ) + 1, hk⟩ j := by
  have hne := fin_ne_succ_idx k hk
  rw [Matrix.mul_apply,
    sum_fin_pair hne _ fun l hlk hlk1 ↦ by
      rw [planeOrthogonal_apply_of_ne_right k hk Q k hlk hlk1]
      simp [hlk.symm]]
  simp

/-- Row $k + 1$ of `planeOrthogonal k hk Q * M` is
$Q_{10} M_{k, \cdot} + Q_{11} M_{k+1, \cdot}$. -/
@[simp, grind =]
theorem planeOrthogonal_mul_apply_succ {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (planeOrthogonal k hk Q * M) ⟨(k : ℕ) + 1, hk⟩ j =
      Q 1 0 * M k j + Q 1 1 * M ⟨(k : ℕ) + 1, hk⟩ j := by
  have hne := fin_ne_succ_idx k hk
  rw [Matrix.mul_apply,
    sum_fin_pair hne _ fun l hlk hlk1 ↦ by
      rw [planeOrthogonal_apply_of_ne_right k hk Q ⟨(k : ℕ) + 1, hk⟩ hlk hlk1]
      simp [hlk1.symm]]
  simp

/-- Rows outside $\{k, k+1\}$ are unchanged under left multiplication by
`planeOrthogonal k hk Q`. -/
theorem planeOrthogonal_mul_apply_of_ne {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    {i : Fin n} (hi : i ≠ k) (hi1 : i ≠ ⟨(k : ℕ) + 1, hk⟩) (j : Fin n) :
    (planeOrthogonal k hk Q * M) i j = M i j := by
  rw [Matrix.mul_apply]
  simp [planeOrthogonal_apply_of_ne k hk Q hi hi1]

/-- Coordinate $k$ of `planeOrthogonal k hk Q *ᵥ v` is $Q_{00} v_k + Q_{01} v_{k+1}$. -/
@[simp, grind =]
theorem planeOrthogonal_mulVec_self {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin n → ℂ) :
    (planeOrthogonal k hk Q *ᵥ v) k =
      Q 0 0 * v k + Q 0 1 * v ⟨(k : ℕ) + 1, hk⟩ := by
  have hne := fin_ne_succ_idx k hk
  rw [Matrix.mulVec, dotProduct,
    sum_fin_pair hne _ fun l hlk hlk1 ↦ by
      rw [planeOrthogonal_apply_of_ne_right k hk Q k hlk hlk1]
      simp [hlk.symm]]
  simp

/-- Coordinate $k + 1$ of `planeOrthogonal k hk Q *ᵥ v` is $Q_{10} v_k + Q_{11} v_{k+1}$. -/
@[simp, grind =]
theorem planeOrthogonal_mulVec_succ {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin n → ℂ) :
    (planeOrthogonal k hk Q *ᵥ v) ⟨(k : ℕ) + 1, hk⟩ =
      Q 1 0 * v k + Q 1 1 * v ⟨(k : ℕ) + 1, hk⟩ := by
  have hne := fin_ne_succ_idx k hk
  rw [Matrix.mulVec, dotProduct,
    sum_fin_pair hne _ fun l hlk hlk1 ↦ by
      rw [planeOrthogonal_apply_of_ne_right k hk Q ⟨(k : ℕ) + 1, hk⟩ hlk hlk1]
      simp [hlk1.symm]]
  simp

/-- Coordinates outside $\{k, k+1\}$ are unchanged under `planeOrthogonal k hk Q *ᵥ v`. -/
theorem planeOrthogonal_mulVec_of_ne {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin n → ℂ)
    {i : Fin n} (hi : i ≠ k) (hi1 : i ≠ ⟨(k : ℕ) + 1, hk⟩) :
    (planeOrthogonal k hk Q *ᵥ v) i = v i := by
  rw [Matrix.mulVec, dotProduct]
  simp [planeOrthogonal_apply_of_ne k hk Q hi hi1]

/-- Column $k$ of `M * (planeOrthogonal k hk Q)ᵀ` is
$Q_{00} M_{\cdot, k} + Q_{01} M_{\cdot, k+1}$. -/
theorem mul_planeOrthogonal_transpose_apply_self {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (M * (planeOrthogonal k hk Q)ᵀ) i k =
      Q 0 0 * M i k + Q 0 1 * M i ⟨(k : ℕ) + 1, hk⟩ := by
  have h : (M * (planeOrthogonal k hk Q)ᵀ) i k = (planeOrthogonal k hk Q * Mᵀ) k i := by
    rw [← Matrix.transpose_apply (planeOrthogonal k hk Q * Mᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h, planeOrthogonal_mul_apply_self]
  rfl

/-- Column $k + 1$ of `M * (planeOrthogonal k hk Q)ᵀ` is
$Q_{10} M_{\cdot, k} + Q_{11} M_{\cdot, k+1}$. -/
theorem mul_planeOrthogonal_transpose_apply_succ {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (M * (planeOrthogonal k hk Q)ᵀ) i ⟨(k : ℕ) + 1, hk⟩ =
      Q 1 0 * M i k + Q 1 1 * M i ⟨(k : ℕ) + 1, hk⟩ := by
  have h : (M * (planeOrthogonal k hk Q)ᵀ) i ⟨(k : ℕ) + 1, hk⟩ =
      (planeOrthogonal k hk Q * Mᵀ) ⟨(k : ℕ) + 1, hk⟩ i := by
    rw [← Matrix.transpose_apply (planeOrthogonal k hk Q * Mᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h, planeOrthogonal_mul_apply_succ]
  rfl

/-- Columns outside $\{k, k+1\}$ are unchanged under right multiplication by
`(planeOrthogonal k hk Q)ᵀ`. -/
theorem mul_planeOrthogonal_transpose_apply_of_ne {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    {j : Fin n} (hj : j ≠ k) (hj1 : j ≠ ⟨(k : ℕ) + 1, hk⟩) :
    (M * (planeOrthogonal k hk Q)ᵀ) i j = M i j := by
  have h : (M * (planeOrthogonal k hk Q)ᵀ) i j = (planeOrthogonal k hk Q * Mᵀ) j i := by
    rw [← Matrix.transpose_apply (planeOrthogonal k hk Q * Mᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h, planeOrthogonal_mul_apply_of_ne k hk Q Mᵀ hj hj1]
  rfl

@[simp, grind =]
theorem planeOrthogonal_mul_planeOrthogonal {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    planeOrthogonal k hk Q₁ * planeOrthogonal k hk Q₂ = planeOrthogonal k hk (Q₁ * Q₂) := by
  ext i j
  by_cases hi : i = k
  · rw [hi, planeOrthogonal_mul_apply_self]
    by_cases hj : j = k
    · rw [hj]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hj1 : j = ⟨(k : ℕ) + 1, hk⟩
      · rw [hj1]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [planeOrthogonal_apply_of_ne_right k hk Q₂ k hj hj1,
          planeOrthogonal_apply_of_ne_right k hk Q₂ ⟨(k : ℕ) + 1, hk⟩ hj hj1,
          planeOrthogonal_apply_of_ne_right k hk (Q₁ * Q₂) k hj hj1]
        simp [Ne.symm hj, Ne.symm hj1]
  · by_cases hi1 : i = ⟨(k : ℕ) + 1, hk⟩
    · rw [hi1, planeOrthogonal_mul_apply_succ]
      by_cases hj : j = k
      · rw [hj]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hj1 : j = ⟨(k : ℕ) + 1, hk⟩
        · rw [hj1]; simp [Matrix.mul_apply, Fin.sum_univ_two]
        · rw [planeOrthogonal_apply_of_ne_right k hk Q₂ k hj hj1,
            planeOrthogonal_apply_of_ne_right k hk Q₂ ⟨(k : ℕ) + 1, hk⟩ hj hj1,
            planeOrthogonal_apply_of_ne_right k hk (Q₁ * Q₂) ⟨(k : ℕ) + 1, hk⟩ hj hj1]
          simp [Ne.symm hj, Ne.symm hj1]
    · rw [planeOrthogonal_mul_apply_of_ne k hk Q₁ _ hi hi1,
        planeOrthogonal_apply_of_ne k hk Q₂ hi hi1,
        planeOrthogonal_apply_of_ne k hk (Q₁ * Q₂) hi hi1]

/-- The determinant of `planeOrthogonal k hk Q` equals `Q.det`. -/
@[simp, grind =]
theorem det_planeOrthogonal {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (planeOrthogonal k hk Q).det = Q.det := by
  classical
  let k1 : Fin n := ⟨(k : ℕ) + 1, hk⟩
  have hne : k ≠ k1 := fin_ne_succ_idx k hk
  let p : Fin n → Prop := fun i ↦ i = k ∨ i = k1
  rw [Matrix.twoBlockTriangular_det (planeOrthogonal k hk Q) p]
  · have hcompl : (toSquareBlockProp (planeOrthogonal k hk Q) fun i ↦ ¬p i) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hik : i ≠ k := fun h ↦ hi (Or.inl h)
      have hik1 : i ≠ k1 := fun h ↦ hi (Or.inr h)
      simp [toSquareBlockProp, planeOrthogonal_apply_of_ne k hk Q hik hik1, Matrix.one_apply,
        Subtype.ext_iff]
    rw [hcompl, Matrix.det_one, mul_one]
    let e : Fin 2 ≃ {i : Fin n // p i} :=
      { toFun := fun a ↦ if a = 0 then ⟨k, Or.inl rfl⟩ else ⟨k1, Or.inr rfl⟩
        invFun := fun i ↦ if i.1 = k then 0 else 1
        left_inv := fun a ↦ by
          fin_cases a
          · simp
          · simp [hne.symm]
        right_inv := fun ⟨i, hi⟩ ↦ by
          rcases hi with rfl | rfl
          · simp
          · simp [hne.symm] }
    have hblock :
        (toSquareBlockProp (planeOrthogonal k hk Q) p).reindex e.symm e.symm = Q := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [e, k1, toSquareBlockProp]
    conv_rhs => rw [← hblock]
    exact (Matrix.det_reindex_self e.symm _).symm
  · intro i hi j hj
    have hik : i ≠ k := fun h ↦ hi (Or.inl h)
    have hik1 : i ≠ k1 := fun h ↦ hi (Or.inr h)
    rw [planeOrthogonal_apply_of_ne k hk Q hik hik1]
    rcases hj with rfl | rfl
    · simp [hik]
    · simp [hik1]

/-- Embedding a $2 \times 2$ complex orthogonal matrix into the $(k, k+1)$-plane yields an
$n \times n$ complex orthogonal matrix. -/
theorem planeOrthogonal_mem_orthogonalGroup {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q ∈ orthogonalGroup (Fin 2) ℂ) :
    planeOrthogonal k hk Q ∈ orthogonalGroup (Fin n) ℂ := by
  rw [mem_orthogonalGroup_iff] at hQ ⊢
  rw [planeOrthogonal_transpose, planeOrthogonal_mul_planeOrthogonal, hQ, planeOrthogonal_one]

/-- Embedding a $2 \times 2$ special complex orthogonal matrix into the $(k, k+1)$-plane yields an
$n \times n$ special complex orthogonal matrix. -/
theorem planeOrthogonal_mem_specialOrthogonalGroup {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n)
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q ∈ specialOrthogonalGroup (Fin 2) ℂ) :
    planeOrthogonal k hk Q ∈ specialOrthogonalGroup (Fin n) ℂ := by
  rw [mem_specialOrthogonalGroup_iff] at hQ ⊢
  exact ⟨planeOrthogonal_mem_orthogonalGroup k hk hQ.1, by rw [det_planeOrthogonal, hQ.2]⟩

end Matrix

end
