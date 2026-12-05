module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyile Liang, Yaling Wang, Yi Wang,
   "Analytic aspects of generalized central trinomial coefficients", arXiv:2303.06922,
   https://arxiv.org/abs/2303.06922, DOI: https://doi.org/10.1016/j.jmaa.2023.127424. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RecursiveMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2303_06922.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_06922.RiordanAndMoments

/-!
# NICE Matrices, Log-Convexity of Generalized Central Trinomials, and Motzkin Remarks

Formalization of the NICE matrix calculus and its applications to generalized central trinomial
coefficients and generalized Motzkin numbers, under standard Lean axioms:

- Closure of `k`-NICE polynomial matrices under matrix multiplication, transposition, diagonal
  formation, and finite products via the `2 × 2` Cauchy–Binet formula.
- `k`-NICE property of the tridiagonal transition matrix `tridiagNice k` and the recursive matrix
  `Combinatorics.recursiveMatrix`, specializing at `k = 2` to `genTrinomialTriangle` and at `k = 1`
  to the generalized Motzkin triangle.
- Strong `b^2 - 2c` log-convexity of `genCentralTrinomial` and the monic degree-`n` polynomial
  representation of the consecutive Hankel minors `T_n T_{n+2} - T_{n+1}^2`.
- Partial-derivative identities, binomial-convolution shift formula, strong `b^2 - c`
  log-convexity, and consecutive minor factorization for `genMotzkin`.
-/

public section

namespace Papers.arxiv_2303_06922

open scoped BigOperators Matrix

/-! ### 1. Generic `k`-NICE Algebra, `2 × 2` Cauchy–Binet, and Matrix Closure -/

private noncomputable def niceSubstOver {R : Type*} [CommRing R] (b c : R) (k : ℕ) :
    MvPolynomial (Fin 2) ℕ →+* R :=
  MvPolynomial.eval₂Hom (Nat.castRingHom R) ![b ^ 2 - (k : R) * c, c]

private def IsNicePolyOver {R : Type*} [CommRing R] (b c : R) (k m : ℕ) (p : R) : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℕ, p = b ^ (m % 2) * niceSubstOver b c k f

private def IsNiceFinMatrixOver {R : Type*} [CommRing R] (b c : R) (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (i₀ i₁ : Fin m) (j₀ j₁ : Fin n), i₀ < i₁ → j₀ < j₁ →
    IsNicePolyOver b c k (i₀.val + i₁.val + j₀.val + j₁.val)
      (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀)

private def IsNiceMatrixOver {R : Type*} [CommRing R] (b c : R) (k : ℕ) (A : Matrix ℕ ℕ R) : Prop :=
  ∀ (i₀ i₁ j₀ j₁ : ℕ), i₀ < i₁ → j₀ < j₁ →
    IsNicePolyOver b c k (i₀ + i₁ + j₀ + j₁) (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀)

private def cSeq {R : Type*} [CommRing R] (c : R) (k : ℕ) : ℕ → R :=
  fun j ↦ if j = 0 then (k : R) * c else c

private def recMat {R : Type*} [CommRing R] (b c : R) (k : ℕ) : ℕ → ℕ → R :=
  Combinatorics.recursiveMatrix (fun _ ↦ b) (cSeq c k)

private lemma niceSubstOver_X_zero {R : Type*} [CommRing R] (b c : R) (k : ℕ) :
    niceSubstOver b c k (MvPolynomial.X 0) = b ^ 2 - (k : R) * c := by simp [niceSubstOver]

private lemma niceSubstOver_X_one {R : Type*} [CommRing R] (b c : R) (k : ℕ) :
    niceSubstOver b c k (MvPolynomial.X 1) = c := by simp [niceSubstOver]

private lemma niceSubstOver_bPoly_cPoly_eq (k : ℕ) :
    niceSubstOver bPoly cPoly k = niceSubst k := by
  apply MvPolynomial.ringHom_ext
  · intro n
    rw [show MvPolynomial.C n = (n : MvPolynomial (Fin 2) ℕ) by simp, map_natCast, map_natCast]
  · intro i; fin_cases i
    · simp [niceSubstOver_X_zero, niceSubst_X_zero]
    · simp [niceSubstOver_X_one, niceSubst_X_one]

private lemma isNicePolyOver_iff_defs (k m : ℕ) (p : PolyBC) :
    IsNicePolyOver bPoly cPoly k m p ↔ IsNicePoly k m p := by
  simp only [IsNicePolyOver, isNicePoly_iff, niceSubstOver_bPoly_cPoly_eq]

private lemma isNiceFinMatrixOver_iff_defs (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) PolyBC) :
    IsNiceFinMatrixOver bPoly cPoly k A ↔ IsNiceFinMatrix k A := by
  simp only [IsNiceFinMatrixOver, isNiceFinMatrix_def, isNicePolyOver_iff_defs]

private lemma isNiceMatrixOver_iff_defs (k : ℕ) (A : Matrix ℕ ℕ PolyBC) :
    IsNiceMatrixOver bPoly cPoly k A ↔ IsNiceMatrix k A := by
  simp only [IsNiceMatrixOver, isNiceMatrix_def, isNicePolyOver_iff_defs]

private lemma isNicePolyOver_mod {R : Type*} [CommRing R] {b c : R} {k m₁ m₂ : ℕ} {p : R}
    (hm : m₁ % 2 = m₂ % 2) (hp : IsNicePolyOver b c k m₁ p) : IsNicePolyOver b c k m₂ p :=
  let ⟨f, hf⟩ := hp; ⟨f, hm ▸ hf⟩

private lemma isNicePolyOver_zero {R : Type*} [CommRing R] (b c : R) (k m : ℕ) :
    IsNicePolyOver b c k m 0 := ⟨0, by simp⟩

private lemma isNicePolyOver_add {R : Type*} [CommRing R] {b c : R} {k m : ℕ} {p q : R}
    (hp : IsNicePolyOver b c k m p) (hq : IsNicePolyOver b c k m q) :
    IsNicePolyOver b c k m (p + q) := by
  rcases hp with ⟨f, rfl⟩; rcases hq with ⟨g, rfl⟩; exact ⟨f + g, by rw [map_add, mul_add]⟩

private lemma isNicePolyOver_sum {R : Type*} [CommRing R] {ι : Type*} {b c : R} {k m : ℕ}
    (s : Finset ι) (g : ι → R) (hg : ∀ i ∈ s, IsNicePolyOver b c k m (g i)) :
    IsNicePolyOver b c k m (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNicePolyOver_zero b c k m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNicePolyOver_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma isNicePolyOver_mul {R : Type*} [CommRing R] {b c : R} {k m₁ m₂ : ℕ} {p q : R}
    (hp : IsNicePolyOver b c k m₁ p) (hq : IsNicePolyOver b c k m₂ q) :
    IsNicePolyOver b c k (m₁ + m₂) (p * q) := by
  rcases hp with ⟨f, rfl⟩; rcases hq with ⟨g, rfl⟩
  have hb2 : b ^ 2 = niceSubstOver b c k (MvPolynomial.X 0 +
      (k : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 1) := by
    simp only [map_add, map_mul, map_natCast, niceSubstOver_X_zero, niceSubstOver_X_one]; ring
  by_cases h1 : m₁ % 2 = 0 <;> by_cases h2 : m₂ % 2 = 0
  · exact ⟨f * g, by simp only [h1, h2, show (m₁ + m₂) % 2 = 0 by omega, pow_zero, one_mul,
      map_mul]⟩
  · exact ⟨f * g, by rw [h1, show m₂ % 2 = 1 by omega, show (m₁ + m₂) % 2 = 1 by omega, pow_zero,
      pow_one, one_mul, map_mul]; ring⟩
  · exact ⟨f * g, by rw [show m₁ % 2 = 1 by omega, h2, show (m₁ + m₂) % 2 = 1 by omega, pow_zero,
      pow_one, one_mul, map_mul]; ring⟩
  · exact ⟨(MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 1) * (f * g), by
      rw [show m₁ % 2 = 1 by omega, show m₂ % 2 = 1 by omega, show (m₁ + m₂) % 2 = 0 by omega,
        pow_zero, pow_one, one_mul, map_mul, map_mul, ← hb2]; ring⟩

private lemma isNicePolyOver_b_sq_sub {R : Type*} [CommRing R] (b c : R) {j k : ℕ}
    (hjk : j ≤ k) : IsNicePolyOver b c k 0 (b ^ 2 - (j : R) * c) := by
  refine ⟨MvPolynomial.X 0 + ((k - j : ℕ) : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 1, ?_⟩
  simp only [Nat.zero_mod, pow_zero, one_mul, map_add, map_mul, map_natCast,
    niceSubstOver_X_zero, niceSubstOver_X_one]
  have hcast : ((k - j : ℕ) : R) + (j : R) = (k : R) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hjk]
  linear_combination -c * hcast

private lemma minor2_mul {R : Type*} [CommRing R] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin p) (Fin n) R)
    (i₀ i₁ : Fin m) (j₀ j₁ : Fin n) :
    (A * B) i₀ j₀ * (A * B) i₁ j₁ - (A * B) i₀ j₁ * (A * B) i₁ j₀ =
      ∑ x ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun x ↦ x.1 < x.2),
        (A i₀ x.1 * A i₁ x.2 - A i₀ x.2 * A i₁ x.1) *
          (B x.1 j₀ * B x.2 j₁ - B x.1 j₁ * B x.2 j₀) := by
  have hexp :
      (A * B) i₀ j₀ * (A * B) i₁ j₁ - (A * B) i₀ j₁ * (A * B) i₁ j₀ =
        ∑ x : Fin p × Fin p,
          A i₀ x.1 * A i₁ x.2 * (B x.1 j₀ * B x.2 j₁ - B x.1 j₁ * B x.2 j₀) := by
    simp only [Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.sum_sub_distrib,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  set Slt : Finset (Fin p × Fin p) := Finset.univ.filter fun x ↦ x.1 < x.2
  set Sgt : Finset (Fin p × Fin p) := Finset.univ.filter fun x ↦ x.2 < x.1
  have hsplit :
      (∑ x : Fin p × Fin p,
          A i₀ x.1 * A i₁ x.2 * (B x.1 j₀ * B x.2 j₁ - B x.1 j₁ * B x.2 j₀)) =
        (∑ x ∈ Slt, A i₀ x.1 * A i₁ x.2 * (B x.1 j₀ * B x.2 j₁ - B x.1 j₁ * B x.2 j₀)) +
        (∑ x ∈ Sgt, A i₀ x.1 * A i₁ x.2 * (B x.1 j₀ * B x.2 j₁ - B x.1 j₁ * B x.2 j₀)) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hx
    rw [le_antisymm hx.2 hx.1]; ring
  rw [hsplit]
  have hswap :
      (∑ x ∈ Sgt, A i₀ x.1 * A i₁ x.2 * (B x.1 j₀ * B x.2 j₁ - B x.1 j₁ * B x.2 j₀)) =
        ∑ x ∈ Slt, -(A i₀ x.2 * A i₁ x.1 * (B x.1 j₀ * B x.2 j₁ - B x.1 j₁ * B x.2 j₀)) :=
    Finset.sum_bij (fun x _ ↦ (x.2, x.1))
      (fun x hx ↦ by
        simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun x hx ↦ ⟨(x.2, x.1), by
        simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [Sgt, hx], rfl⟩)
      (fun _ _ ↦ by ring)
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isNiceFinMatrixOver_mul {R : Type*} [CommRing R] {b c : R} {k m p n : ℕ}
    {A : Matrix (Fin m) (Fin p) R} {B : Matrix (Fin p) (Fin n) R}
    (hA : IsNiceFinMatrixOver b c k A) (hB : IsNiceFinMatrixOver b c k B) :
    IsNiceFinMatrixOver b c k (A * B) := by
  intro i₀ i₁ j₀ j₁ hi hj; rw [minor2_mul]
  refine isNicePolyOver_sum _ _ fun x hx ↦ ?_
  have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
  exact isNicePolyOver_mod (by omega)
    (isNicePolyOver_mul (hA i₀ i₁ x.1 x.2 hi hlt) (hB x.1 x.2 j₀ j₁ hlt hj))

private lemma isNiceFinMatrixOver_transpose {R : Type*} [CommRing R] {b c : R} {k m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : IsNiceFinMatrixOver b c k A) :
    IsNiceFinMatrixOver b c k Aᵀ := by
  intro i₀ i₁ j₀ j₁ hi hj
  rw [show Aᵀ i₀ j₀ * Aᵀ i₁ j₁ - Aᵀ i₀ j₁ * Aᵀ i₁ j₀ = A j₀ i₀ * A j₁ i₁ - A j₀ i₁ * A j₁ i₀ by
    simp only [Matrix.transpose_apply]; ring]
  exact isNicePolyOver_mod (by omega) (hA j₀ j₁ i₀ i₁ hj hi)

private lemma isNiceFinMatrixOver_diagonal {R : Type*} [CommRing R] {b c : R} {k n : ℕ}
    {d : Fin n → R} (hd : ∀ i, IsNicePolyOver b c k 0 (d i)) :
    IsNiceFinMatrixOver b c k (Matrix.diagonal d) := by
  intro i₀ i₁ j₀ j₁ hi hj
  have hcross : Matrix.diagonal d i₀ j₁ * Matrix.diagonal d i₁ j₀ = 0 := by
    by_cases h1 : i₀ = j₁
    · simp [Matrix.diagonal_apply_ne _ (show i₁ ≠ j₀ from fun heq ↦ lt_asymm hi (h1 ▸ heq ▸ hj))]
    · simp [Matrix.diagonal_apply_ne _ h1]
  rw [hcross, sub_zero]
  by_cases h0 : i₀ = j₀
  · by_cases h1 : i₁ = j₁
    · subst h0; subst h1; simp only [Matrix.diagonal_apply_eq]
      exact isNicePolyOver_mod (by omega) (isNicePolyOver_mul (hd i₀) (hd i₁))
    · simp [Matrix.diagonal_apply_ne _ h1, isNicePolyOver_zero]
  · simp [Matrix.diagonal_apply_ne _ h0, isNicePolyOver_zero]

/-- Zero satisfies `IsNicePoly k m` for all `k` and `m`. -/
theorem isNicePoly_zero (k m : ℕ) : IsNicePoly k m 0 :=
  (isNicePolyOver_iff_defs k m 0).mp (isNicePolyOver_zero bPoly cPoly k m)

/-- `IsNicePoly k m` depends only on `m % 2`. -/
theorem isNicePoly_of_mod_two_eq {k m₁ m₂ : ℕ} {p : PolyBC} (hm : m₁ % 2 = m₂ % 2)
    (hp : IsNicePoly k m₁ p) : IsNicePoly k m₂ p :=
  (isNicePolyOver_iff_defs k m₂ p).mp
    (isNicePolyOver_mod hm ((isNicePolyOver_iff_defs k m₁ p).mpr hp))

/-- `IsNicePoly k m` is closed under addition. -/
theorem isNicePoly_add {k m : ℕ} {p q : PolyBC} (hp : IsNicePoly k m p) (hq : IsNicePoly k m q) :
    IsNicePoly k m (p + q) :=
  (isNicePolyOver_iff_defs k m _).mp (isNicePolyOver_add
    ((isNicePolyOver_iff_defs k m p).mpr hp) ((isNicePolyOver_iff_defs k m q).mpr hq))

/-- `IsNicePoly k m` is closed under finite sums. -/
theorem isNicePoly_sum {ι : Type*} {k m : ℕ} (s : Finset ι) (g : ι → PolyBC)
    (hg : ∀ i ∈ s, IsNicePoly k m (g i)) : IsNicePoly k m (∑ i ∈ s, g i) :=
  (isNicePolyOver_iff_defs k m _).mp
    (isNicePolyOver_sum s g fun i hi ↦ (isNicePolyOver_iff_defs k m _).mpr (hg i hi))

/-- `IsNicePoly k` is multiplicative with additive parity. -/
theorem isNicePoly_mul {k m₁ m₂ : ℕ} {p q : PolyBC} (hp : IsNicePoly k m₁ p)
    (hq : IsNicePoly k m₂ q) : IsNicePoly k (m₁ + m₂) (p * q) :=
  (isNicePolyOver_iff_defs k _ _).mp (isNicePolyOver_mul
    ((isNicePolyOver_iff_defs k m₁ p).mpr hp) ((isNicePolyOver_iff_defs k m₂ q).mpr hq))

/-- Natural numbers satisfy `IsNicePoly k 0`. -/
theorem isNicePoly_natCast (k n : ℕ) : IsNicePoly k 0 (n : PolyBC) :=
  (isNicePoly_iff k 0 _).mpr ⟨(n : MvPolynomial (Fin 2) ℕ), by simp⟩

/-- The indeterminate `b` satisfies `IsNicePoly k 1`. -/
theorem isNicePoly_bPoly (k : ℕ) : IsNicePoly k 1 bPoly :=
  (isNicePoly_iff k 1 _).mpr ⟨1, by simp⟩

/-- The indeterminate `c` satisfies `IsNicePoly k 0`. -/
theorem isNicePoly_cPoly (k : ℕ) : IsNicePoly k 0 cPoly :=
  (isNicePoly_iff k 0 _).mpr ⟨MvPolynomial.X 1, by simp [niceSubst_X_one]⟩

/-- For `j ≤ k`, `b^2 - j c` satisfies `IsNicePoly k 0`. -/
theorem isNicePoly_bPoly_sq_sub_mul_cPoly {j k : ℕ} (hjk : j ≤ k) :
    IsNicePoly k 0 (bPoly ^ 2 - (j : PolyBC) * cPoly) :=
  (isNicePolyOver_iff_defs k 0 _).mp (isNicePolyOver_b_sq_sub bPoly cPoly hjk)

/-- The product of two finite `k`-NICE matrices is `k`-NICE. -/
theorem isNiceFinMatrix_mul {k m p n : ℕ} {A : Matrix (Fin m) (Fin p) PolyBC}
    {B : Matrix (Fin p) (Fin n) PolyBC} (hA : IsNiceFinMatrix k A) (hB : IsNiceFinMatrix k B) :
    IsNiceFinMatrix k (A * B) :=
  (isNiceFinMatrixOver_iff_defs k (A * B)).mp (isNiceFinMatrixOver_mul
    ((isNiceFinMatrixOver_iff_defs k A).mpr hA) ((isNiceFinMatrixOver_iff_defs k B).mpr hB))

/-- The transpose of a finite `k`-NICE matrix is `k`-NICE. -/
theorem isNiceFinMatrix_transpose {k m n : ℕ} {A : Matrix (Fin m) (Fin n) PolyBC}
    (hA : IsNiceFinMatrix k A) : IsNiceFinMatrix k Aᵀ :=
  (isNiceFinMatrixOver_iff_defs k Aᵀ).mp
    (isNiceFinMatrixOver_transpose ((isNiceFinMatrixOver_iff_defs k A).mpr hA))

/-- A diagonal matrix whose diagonal entries satisfy `IsNicePoly k 0` is `k`-NICE. -/
theorem isNiceFinMatrix_diagonal {k n : ℕ} {d : Fin n → PolyBC}
    (hd : ∀ i, IsNicePoly k 0 (d i)) : IsNiceFinMatrix k (Matrix.diagonal d) :=
  (isNiceFinMatrixOver_iff_defs k _).mp
    (isNiceFinMatrixOver_diagonal fun i ↦ (isNicePolyOver_iff_defs k 0 _).mpr (hd i))

/-- The identity matrix is `k`-NICE. -/
theorem isNiceFinMatrix_one (k n : ℕ) : IsNiceFinMatrix k (1 : Matrix (Fin n) (Fin n) PolyBC) := by
  rw [show (1 : Matrix (Fin n) (Fin n) PolyBC) = Matrix.diagonal (fun _ ↦ (1 : PolyBC)) from
    Matrix.ext fun i j ↦ by simp [Matrix.one_apply, Matrix.diagonal_apply]]
  exact isNiceFinMatrix_diagonal fun _ ↦ by simpa using isNicePoly_natCast k 1

/-- Any finite product of square `k`-NICE matrices is `k`-NICE. -/
theorem isNiceFinMatrix_listProd {k n : ℕ} (L : List (Matrix (Fin n) (Fin n) PolyBC))
    (hL : ∀ A ∈ L, IsNiceFinMatrix k A) : IsNiceFinMatrix k L.prod := by
  induction L with
  | nil => simpa using isNiceFinMatrix_one k n
  | cons A L ih =>
    rw [List.prod_cons]
    exact isNiceFinMatrix_mul (hL A List.mem_cons_self)
      (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

/-- An infinite matrix is `k`-NICE if and only if every leading principal submatrix is `k`-NICE. -/
theorem isNiceMatrix_iff_forall_leadingPrincipal (k : ℕ) (A : Matrix ℕ ℕ PolyBC) :
    IsNiceMatrix k A ↔
      ∀ N : ℕ, IsNiceFinMatrix k (Matrix.of fun i j : Fin N ↦ A i.val j.val) := by
  rw [isNiceMatrix_def]
  constructor
  · intro hA N; rw [isNiceFinMatrix_def]
    intro i₀ i₁ j₀ j₁ hi hj; exact hA i₀.val i₁.val j₀.val j₁.val hi hj
  · intro h i₀ i₁ j₀ j₁ hi hj
    set N := max i₁ j₁ + 1
    exact (isNiceFinMatrix_def k _ ▸ h N) ⟨i₀, by omega⟩ ⟨i₁, by omega⟩
      ⟨j₀, by omega⟩ ⟨j₁, by omega⟩ hi hj

/-! ### 2. Tridiagonal and Recursive Matrices Are `k`-NICE -/

/-- The finite `N × N` tridiagonal transition matrix with subdiagonal `(k c, c, c, ...)`,
diagonal `(b, b, ...)`, and superdiagonal `(1, 1, ...)`. -/
noncomputable def tridiagNice (k N : ℕ) : Matrix (Fin N) (Fin N) PolyBC :=
  Combinatorics.recTridiagMatrix (fun _ ↦ bPoly) (cSeq cPoly k) N

/-- Definitional unfolding of `tridiagNice`. -/
theorem tridiagNice_def (k N : ℕ) :
    tridiagNice k N =
      Combinatorics.recTridiagMatrix (fun _ ↦ bPoly)
        (fun j ↦ if j = 0 then (k : PolyBC) * cPoly else cPoly) N := by
  rfl

@[simp]
theorem tridiagNice_apply (k N : ℕ) (i j : Fin N) :
    tridiagNice k N i j =
      if i.val + 1 = j.val then 1
      else if i.val = j.val then bPoly
      else if i.val = j.val + 1 then (if j.val = 0 then (k : PolyBC) * cPoly else cPoly)
      else 0 := by
  rw [tridiagNice, Combinatorics.recTridiagMatrix_apply, cSeq]

/-- The infinite tridiagonal transition matrix with subdiagonal `(k c, c, c, ...)`,
diagonal `(b, b, ...)`, and superdiagonal `(1, 1, ...)`. -/
noncomputable def tridiagNiceInf (k : ℕ) : Matrix ℕ ℕ PolyBC :=
  Matrix.of fun i j ↦
    if i + 1 = j then 1 else if i = j then bPoly
    else if i = j + 1 then cSeq cPoly k j else 0

/-- Definitional unfolding of `tridiagNiceInf`. -/
theorem tridiagNiceInf_def (k : ℕ) :
    tridiagNiceInf k =
      Matrix.of fun i j ↦
        if i + 1 = j then 1 else if i = j then bPoly
        else if i = j + 1 then (if j = 0 then (k : PolyBC) * cPoly else cPoly) else 0 := by
  rfl

@[simp]
theorem tridiagNiceInf_apply (k i j : ℕ) :
    tridiagNiceInf k i j =
      if i + 1 = j then 1 else if i = j then bPoly
      else if i = j + 1 then (if j = 0 then (k : PolyBC) * cPoly else cPoly) else 0 := by
  rw [tridiagNiceInf, Matrix.of_apply, cSeq]

private lemma isNicePolyOver_cSeq {R : Type*} [CommRing R] (b c : R) (k j : ℕ) :
    IsNicePolyOver b c k 0 (cSeq c k j) := by
  by_cases hj : j = 0
  · exact ⟨(k : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 1, by
      simp [cSeq, hj, niceSubstOver_X_one]⟩
  · exact ⟨MvPolynomial.X 1, by simp [cSeq, hj, niceSubstOver_X_one]⟩

private def tridiagShift {R : Type*} [CommRing R] (b c : R) (k δ N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val + δ then 1 else if i.val = j.val + δ then b
    else if i.val = j.val + 1 + δ then cSeq c k j.val else 0

private lemma tridiagShift_entry_nice {R : Type*} [CommRing R] (b c : R) (k δ N : ℕ)
    (i j : Fin N) : IsNicePolyOver b c k (i.val + j.val + 1 + δ) (tridiagShift b c k δ N i j) := by
  simp only [tridiagShift, Matrix.of_apply]
  split_ifs
  · exact isNicePolyOver_mod (m₁ := 0) (by omega) ⟨1, by simp⟩
  · exact isNicePolyOver_mod (m₁ := 1) (by omega) ⟨1, by simp⟩
  · exact isNicePolyOver_mod (by omega) (isNicePolyOver_cSeq b c k j.val)
  · exact isNicePolyOver_zero b c k _

private lemma tridiagShift_isNiceFinMatrix {R : Type*} [CommRing R] (b c : R) {k : ℕ}
    (hk : 1 ≤ k) (δ N : ℕ) : IsNiceFinMatrixOver b c k (tridiagShift b c k δ N) := by
  set J := tridiagShift b c k δ N
  intro i₀ i₁ j₀ j₁ hi hj
  by_cases hcase : i₀.val = j₀.val + δ ∧ i₁.val = j₀.val + 1 + δ ∧ j₁.val = j₀.val + 1
  · rcases hcase with ⟨he0, he1, he2⟩
    have h00 : J i₀ j₀ = b := by
      simp only [J, tridiagShift, Matrix.of_apply]; split_ifs <;> first | rfl | omega
    have h11 : J i₁ j₁ = b := by
      simp only [J, tridiagShift, Matrix.of_apply]; split_ifs <;> first | rfl | omega
    have h01 : J i₀ j₁ = 1 := by
      simp only [J, tridiagShift, Matrix.of_apply]; split_ifs <;> first | rfl | omega
    have h10 : J i₁ j₀ = cSeq c k j₀.val := by
      simp only [J, tridiagShift, Matrix.of_apply]; split_ifs <;> first | rfl | omega
    rw [h00, h11, h01, h10, one_mul, ← pow_two]
    apply isNicePolyOver_mod (m₁ := 0) (by omega)
    by_cases hj0 : j₀.val = 0
    · simp only [cSeq, hj0, ↓reduceIte]; exact isNicePolyOver_b_sq_sub b c le_rfl
    · simp only [cSeq, hj0, ↓reduceIte]; simpa using isNicePolyOver_b_sq_sub b c hk
  · have hcross : J i₀ j₁ * J i₁ j₀ = 0 := by
      have : i₀.val < i₁.val := hi; have : j₀.val < j₁.val := hj
      simp only [J, tridiagShift, Matrix.of_apply]
      split_ifs <;>
        first | (ring; done) | (exfalso; exact hcase ⟨by omega, by omega, by omega⟩)
    rw [hcross, sub_zero]
    exact isNicePolyOver_mod (by omega) (isNicePolyOver_mul
      (tridiagShift_entry_nice b c k δ N i₀ j₀) (tridiagShift_entry_nice b c k δ N i₁ j₁))

/-- Every finite leading block of `tridiagNice k` is `k`-NICE for `1 ≤ k`. -/
theorem tridiagNice_isNiceFinMatrix {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    IsNiceFinMatrix k (tridiagNice k N) := by
  have heq : tridiagNice k N = tridiagShift bPoly cPoly k 0 N :=
    Matrix.ext fun i j ↦ by simp [tridiagNice, tridiagShift, Combinatorics.recTridiagMatrix_apply]
  rw [heq]
  exact (isNiceFinMatrixOver_iff_defs k _).mp (tridiagShift_isNiceFinMatrix bPoly cPoly hk 0 N)

/-- The infinite tridiagonal matrix `tridiagNiceInf k` is `k`-NICE for `1 ≤ k`. -/
theorem tridiagNiceInf_isNiceMatrix {k : ℕ} (hk : 1 ≤ k) : IsNiceMatrix k (tridiagNiceInf k) := by
  rw [isNiceMatrix_iff_forall_leadingPrincipal]
  intro N
  rw [show (Matrix.of fun i j : Fin N ↦ tridiagNiceInf k i.val j.val) = tridiagNice k N from
    Matrix.ext fun i j ↦ by simp [tridiagNiceInf_apply, tridiagNice_apply]]
  exact tridiagNice_isNiceFinMatrix hk N

private lemma recMat_entry_nice {R : Type*} [CommRing R] (b c : R) (k r s : ℕ) :
    IsNicePolyOver b c k (r + s) (recMat b c k r s) := by
  induction r generalizing s with
  | zero =>
    rw [recMat, Combinatorics.recursiveMatrix_zero]
    split_ifs with hs
    · subst hs; exact ⟨1, by simp⟩
    · exact isNicePolyOver_zero b c k _
  | succ r ih =>
    cases s with
    | zero =>
      rw [recMat, Combinatorics.recursiveMatrix_succ_zero]
      exact isNicePolyOver_add
        (isNicePolyOver_mod (by omega)
          (isNicePolyOver_mul (m₁ := 1) ⟨1, by simp⟩ (ih 0)))
        (isNicePolyOver_mod (by omega) (isNicePolyOver_mul (isNicePolyOver_cSeq b c k 0) (ih 1)))
    | succ s =>
      rw [recMat, Combinatorics.recursiveMatrix_succ_succ]
      exact isNicePolyOver_add
        (isNicePolyOver_add (isNicePolyOver_mod (by omega) (ih s))
          (isNicePolyOver_mod (by omega)
            (isNicePolyOver_mul (m₁ := 1) ⟨1, by simp⟩ (ih (s + 1)))))
        (isNicePolyOver_mod (by omega)
          (isNicePolyOver_mul (isNicePolyOver_cSeq b c k (s + 1)) (ih (s + 2))))

private def liftBlock {R : Type*} [CommRing R] (b c : R) (k n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i ≠ 0 ∧ j ≠ 0 then recMat b c k (i.val - 1) (j.val - 1) else 0

private lemma sum_fin_ite_val {R : Type*} [AddCommMonoid R] {n : ℕ} (f : ℕ → R) (t : ℕ) :
    (∑ m : Fin n, if m.val = t then f m.val else 0) = if t < n then f t else 0 := by
  by_cases ht : t < n
  · rw [ite_eq_left ht, Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro m _ hne; exact ite_eq_right fun hm ↦ hne (Fin.ext hm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right ht]; exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right (by omega)

private lemma recursiveMatrixBlock_succ_eq_mul {R : Type*} [CommRing R] (b c : R) (k n : ℕ) :
    Matrix.recursiveMatrixBlock (fun _ ↦ b) (cSeq c k) (n + 2) =
      liftBlock b c k n * tridiagShift b c k 1 (n + 2) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.recursiveMatrixBlock_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_zero fun m _ ↦ by simp [liftBlock], add_zero]
    simp only [liftBlock, tridiagShift, Matrix.of_apply, and_self, ↓reduceIte, one_mul,
      Fin.val_zero, Combinatorics.recursiveMatrix_zero]
    by_cases hj : j.val = 0 <;> simp [hj]
  | succ r =>
    rw [show liftBlock b c k n r.succ 0 * tridiagShift b c k 1 (n + 2) 0 j = 0 by simp [liftBlock],
      zero_add]
    have hsplit : ∀ m : Fin (n + 1),
        liftBlock b c k n r.succ m.succ * tridiagShift b c k 1 (n + 2) m.succ j =
          (if m.val + 1 = j.val then recMat b c k r.val m.val else 0) +
          (if m.val = j.val then b * recMat b c k r.val m.val else 0) +
          (if m.val = j.val + 1 then cSeq c k j.val * recMat b c k r.val m.val else 0) := by
      intro m
      rw [show liftBlock b c k n r.succ m.succ = recMat b c k r.val m.val by simp [liftBlock]]
      simp only [tridiagShift, Matrix.of_apply, Fin.val_succ]
      split_ifs <;> first | (ring; done) | (exfalso; omega)
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hS1 : (∑ m : Fin (n + 1), if m.val + 1 = j.val then recMat b c k r.val m.val else 0) =
        if j.val = 0 then 0 else recMat b c k r.val (j.val - 1) := by
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj]; exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right (by omega)
      · rw [ite_eq_right hj, show (∑ m : Fin (n + 1),
            if m.val + 1 = j.val then recMat b c k r.val m.val else 0) =
            ∑ m : Fin (n + 1), if m.val = j.val - 1 then recMat b c k r.val m.val else 0 from
          Finset.sum_congr rfl fun m _ ↦ by
            by_cases hm : m.val + 1 = j.val
            · rw [ite_eq_left hm, ite_eq_left (by omega)]
            · rw [ite_eq_right hm, ite_eq_right (by omega)],
          sum_fin_ite_val, ite_eq_left (by omega)]
    have hS2 : (∑ m : Fin (n + 1), if m.val = j.val then b * recMat b c k r.val m.val else 0) =
        b * recMat b c k r.val j.val := by
      rw [sum_fin_ite_val (fun m ↦ b * recMat b c k r.val m)]
      split_ifs with hj
      · rfl
      · rw [recMat, Combinatorics.recursiveMatrix_eq_zero_of_lt (by omega), mul_zero]
    have hS3 : (∑ m : Fin (n + 1),
          if m.val = j.val + 1 then cSeq c k j.val * recMat b c k r.val m.val else 0) =
        cSeq c k j.val * recMat b c k r.val (j.val + 1) := by
      rw [sum_fin_ite_val (fun m ↦ cSeq c k j.val * recMat b c k r.val m)]
      split_ifs with hj
      · rfl
      · rw [recMat, Combinatorics.recursiveMatrix_eq_zero_of_lt (by omega), mul_zero]
    rw [hS1, hS2, hS3, Fin.val_succ, Combinatorics.recursiveMatrix_succ]; rfl

private lemma recursiveMatrixBlock_nice_isNiceFinMatrixOver {R : Type*} [CommRing R] (b c : R)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    IsNiceFinMatrixOver b c k (Matrix.recursiveMatrixBlock (fun _ ↦ b) (cSeq c k) N) := by
  induction N with
  | zero => intro i₀; exact Fin.elim0 i₀
  | succ N ih =>
    cases N with
    | zero => intro i₀ i₁ _ _ hi _; omega
    | succ n =>
      rw [recursiveMatrixBlock_succ_eq_mul]
      refine isNiceFinMatrixOver_mul ?_ (tridiagShift_isNiceFinMatrix b c hk 1 (n + 2))
      intro i₀ i₁ j₀ j₁ hi hj
      have hi1 : i₁ ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hi
      have hj1 : j₁ ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hj
      by_cases hi0 : i₀ = 0
      · subst hi0
        by_cases hj0 : j₀ = 0
        · subst hj0
          rw [show liftBlock b c k n 0 0 = 1 by simp [liftBlock],
            show liftBlock b c k n 0 j₁ = 0 by simp [liftBlock, hj1],
            show liftBlock b c k n i₁ j₁ = recMat b c k (i₁.val - 1) (j₁.val - 1) by
              simp [liftBlock, hi1, hj1], one_mul, zero_mul, sub_zero]
          have := Fin.pos_of_ne_zero hi1; have := Fin.pos_of_ne_zero hj1
          exact isNicePolyOver_mod (by simp only [Fin.val_zero]; omega)
            (recMat_entry_nice b c k (i₁.val - 1) (j₁.val - 1))
        · simp [liftBlock, hj0, hj1, isNicePolyOver_zero]
      · by_cases hj0 : j₀ = 0
        · subst hj0; simp [liftBlock, hi0, hi1, isNicePolyOver_zero]
        · have := Fin.pos_of_ne_zero hi0; have := Fin.pos_of_ne_zero hj0
          have : i₀.val < i₁.val := hi; have : j₀.val < j₁.val := hj
          let a₀ : Fin (n + 1) := ⟨i₀.val - 1, by omega⟩
          let a₁ : Fin (n + 1) := ⟨i₁.val - 1, by omega⟩
          let d₀ : Fin (n + 1) := ⟨j₀.val - 1, by omega⟩
          let d₁ : Fin (n + 1) := ⟨j₁.val - 1, by omega⟩
          have hsub := ih a₀ a₁ d₀ d₁ (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
          rw [show liftBlock b c k n i₀ j₀ * liftBlock b c k n i₁ j₁ -
                liftBlock b c k n i₀ j₁ * liftBlock b c k n i₁ j₀ =
              Matrix.recursiveMatrixBlock (fun _ ↦ b) (cSeq c k) (n + 1) a₀ d₀ *
                  Matrix.recursiveMatrixBlock (fun _ ↦ b) (cSeq c k) (n + 1) a₁ d₁ -
                Matrix.recursiveMatrixBlock (fun _ ↦ b) (cSeq c k) (n + 1) a₀ d₁ *
                  Matrix.recursiveMatrixBlock (fun _ ↦ b) (cSeq c k) (n + 1) a₁ d₀ by
            simp [liftBlock, recMat, Matrix.recursiveMatrixBlock_apply, hi0, hi1, hj0, hj1,
              a₀, a₁, d₀, d₁]]
          exact isNicePolyOver_mod (by simp only [a₀, a₁, d₀, d₁]; omega) hsub

/-- For `1 ≤ k`, the infinite recursive matrix for `(b, b, ...)` and `(k c, c, c, ...)` is `k`-NICE.
-/
theorem recursiveMatrix_nice_isNiceMatrix {k : ℕ} (hk : 1 ≤ k) :
    IsNiceMatrix k (Matrix.of fun r s ↦ Combinatorics.recursiveMatrix (fun _ ↦ bPoly)
      (fun j ↦ if j = 0 then (k : PolyBC) * cPoly else cPoly) r s) := by
  rw [isNiceMatrix_iff_forall_leadingPrincipal]
  intro N
  have h := (isNiceFinMatrixOver_iff_defs k _).mp
    (recursiveMatrixBlock_nice_isNiceFinMatrixOver bPoly cPoly hk N)
  convert h using 1
  exact Matrix.ext fun i j ↦ by rw [Matrix.of_apply, Matrix.recursiveMatrixBlock_apply]; rfl

/-- The generalized central trinomial triangle `T^+(b, c)` is `2`-NICE. -/
theorem genTrinomialTriangle_isNiceMatrix :
    IsNiceMatrix 2 (Matrix.of fun r s ↦ genTrinomialTriangle bPoly cPoly r s) := by
  rw [show (Matrix.of fun r s ↦ genTrinomialTriangle bPoly cPoly r s) =
      Matrix.of fun r s ↦ Combinatorics.recursiveMatrix (fun _ ↦ bPoly)
        (fun j ↦ if j = 0 then ((2 : ℕ) : PolyBC) * cPoly else cPoly) r s from
    Matrix.ext fun r s ↦ by simp [genTrinomialTriangle_eq_recursiveMatrix]]
  exact recursiveMatrix_nice_isNiceMatrix (by omega)

/-! ### 3. Hankel Matrix NICE Property, Strong Log-Convexity, and Consecutive Minors -/

private lemma catalanLikeProd_cSeq {R : Type*} [CommRing R] (c : R) (k j : ℕ) :
    Combinatorics.catalanLikeProd (cSeq c k) j = if j = 0 then 1 else (k : R) * c ^ j := by
  induction j with
  | zero => simp [Combinatorics.catalanLikeProd_zero]
  | succ j ih =>
    rw [Combinatorics.catalanLikeProd_succ, ih]
    cases j with
    | zero => simp [cSeq]
    | succ j => simp only [Nat.succ_ne_zero, ↓reduceIte, cSeq, pow_succ]; ring

private lemma hankelCatalanLike_nice_isNiceMatrixOver {R : Type*} [CommRing R] (b c : R) {k : ℕ}
    (hk : 1 ≤ k) :
    IsNiceMatrixOver b c k
      (Matrix.of fun i j ↦ Combinatorics.catalanLike (fun _ ↦ b) (cSeq c k) (i + j)) := by
  intro i₀ i₁ j₀ j₁ hi hj
  set N := max i₁ j₁ + 1
  have hL := recursiveMatrixBlock_nice_isNiceFinMatrixOver b c hk N
  have hD : IsNiceFinMatrixOver b c k
      (Matrix.diagonal fun m : Fin N ↦ Combinatorics.catalanLikeProd (cSeq c k) m.val) :=
    isNiceFinMatrixOver_diagonal fun m ↦ by
      rw [catalanLikeProd_cSeq]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨(k : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 1 ^ m.val, by
          simp [niceSubstOver_X_one]⟩
  have hH : IsNiceFinMatrixOver b c k
      (Matrix.hankelBlock (Combinatorics.catalanLike (fun _ ↦ b) (cSeq c k)) N) := by
    rw [Matrix.hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose]
    exact isNiceFinMatrixOver_mul (isNiceFinMatrixOver_mul hL hD)
      (isNiceFinMatrixOver_transpose hL)
  exact hH ⟨i₀, by omega⟩ ⟨i₁, by omega⟩ ⟨j₀, by omega⟩ ⟨j₁, by omega⟩ hi hj

/-- For `1 ≤ k`, the Hankel matrix of the Catalan-like sequence for `(b, b, ...)` and
`(k c, c, c, ...)` is `k`-NICE. -/
theorem hankelCatalanLike_nice_isNiceMatrix {k : ℕ} (hk : 1 ≤ k) :
    IsNiceMatrix k (Matrix.of fun i j ↦ Combinatorics.catalanLike (fun _ ↦ bPoly)
      (fun m ↦ if m = 0 then (k : PolyBC) * cPoly else cPoly) (i + j)) :=
  (isNiceMatrixOver_iff_defs k _).mp (hankelCatalanLike_nice_isNiceMatrixOver bPoly cPoly hk)

/-- The Hankel matrix `[T_{i+j}(b, c)]_{i,j ≥ 0}` of generalized central trinomial coefficients
is `2`-NICE. -/
theorem hankelGenTrinomial_isNiceMatrix :
    IsNiceMatrix 2 (Matrix.of fun i j ↦ genCentralTrinomial bPoly cPoly (i + j)) := by
  rw [show (Matrix.of fun i j ↦ genCentralTrinomial bPoly cPoly (i + j)) =
      Matrix.of fun i j ↦ Combinatorics.catalanLike (fun _ ↦ bPoly)
        (fun m ↦ if m = 0 then ((2 : ℕ) : PolyBC) * cPoly else cPoly) (i + j) from
    Matrix.ext fun i j ↦ by simp [genCentralTrinomial_eq_catalanLike]]
  exact hankelCatalanLike_nice_isNiceMatrix (by omega)

/-- Equivalence between the alternating-sign exponent `(1 - (-1)^n) / 2` and `n % 2`. -/
theorem parity_exp_eq_mod_two (n : ℕ) : ((1 - (-1 : ℤ) ^ n) / 2).toNat = n % 2 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (-1 : ℤ) ^ (m + m) = 1 by rw [← two_mul, pow_mul]; norm_num]; omega
  · rw [show (-1 : ℤ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]; omega

/-- Strong log-convexity of generalized central trinomial coefficients: for `1 ≤ i ≤ j`,
`T_{i-1}(b, c) T_{j+1}(b, c) - T_i(b, c) T_j(b, c) = b^((i + j) % 2) * f(b^2 - 2c, c)` for some
`f ∈ ℕ[x, y]`. -/
theorem genCentralTrinomial_logConvex_nice {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ∃ f : MvPolynomial (Fin 2) ℕ,
      genCentralTrinomial bPoly cPoly (i - 1) * genCentralTrinomial bPoly cPoly (j + 1) -
        genCentralTrinomial bPoly cPoly i * genCentralTrinomial bPoly cPoly j =
      bPoly ^ ((i + j) % 2) * niceSubst 2 f := by
  have h := (isNiceMatrix_def _ _ ▸ hankelGenTrinomial_isNiceMatrix) 0 1 (i - 1) j
    (by omega) (by omega)
  simp only [Matrix.of_apply, zero_add] at h
  rw [show 1 + j = j + 1 by omega, show 1 + (i - 1) = i by omega] at h
  rw [show genCentralTrinomial bPoly cPoly (i - 1) * genCentralTrinomial bPoly cPoly (j + 1) -
        genCentralTrinomial bPoly cPoly i * genCentralTrinomial bPoly cPoly j =
      genCentralTrinomial bPoly cPoly (i - 1) * genCentralTrinomial bPoly cPoly (j + 1) -
        genCentralTrinomial bPoly cPoly j * genCentralTrinomial bPoly cPoly i by ring]
  exact (isNicePoly_iff 2 (i + j) _).mp (isNicePoly_of_mod_two_eq (by omega) h)

private lemma catalanLike_consecutive_minor_eq {R : Type*} [CommRing R] (b c : R) (k n : ℕ) :
    let a := Combinatorics.catalanLike (fun _ ↦ b) (cSeq c k)
    a n * a (n + 2) - a (n + 1) ^ 2 =
      (k : R) * c * (recMat b c k n 0 * recMat b c k (n + 1) 1 -
        recMat b c k n 1 * recMat b c k (n + 1) 0) := by
  intro a
  set N := n + 2
  set LN := Matrix.recursiveMatrixBlock (fun _ ↦ b) (cSeq c k) N
  set DN : Matrix (Fin N) (Fin N) R :=
    Matrix.diagonal fun m : Fin N ↦ Combinatorics.catalanLikeProd (cSeq c k) m.val
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  let j₀ : Fin N := ⟨n, by omega⟩; let j₁ : Fin N := ⟨n + 1, by omega⟩
  have hi₀ : i₀.val = 0 := rfl
  have hi₁ : i₁.val = 1 := rfl
  have hmin := minor2_mul (LN * DN) LNᵀ i₀ i₁ j₀ j₁
  rw [← Matrix.hankelBlock_catalanLike_eq_mul_diagonal_mul_transpose] at hmin
  rw [show Matrix.hankelBlock a N i₀ j₀ * Matrix.hankelBlock a N i₁ j₁ -
        Matrix.hankelBlock a N i₀ j₁ * Matrix.hankelBlock a N i₁ j₀ =
      a n * a (n + 2) - a (n + 1) ^ 2 by
    simp only [Matrix.hankelBlock_apply, i₀, i₁, j₀, j₁, zero_add]
    rw [show 1 + (n + 1) = n + 2 by omega, show 1 + n = n + 1 by omega]; ring] at hmin
  rw [hmin, Finset.sum_eq_single (i₀, i₁)]
  · rw [show (LN * DN) i₀ i₀ = 1 by
        simp [LN, DN, Matrix.mul_diagonal, Matrix.recursiveMatrixBlock_apply, hi₀,
          Combinatorics.catalanLikeProd_zero],
      show (LN * DN) i₀ i₁ = 0 by
        simp [LN, DN, Matrix.mul_diagonal, Matrix.recursiveMatrixBlock_apply, hi₀, hi₁,
          Combinatorics.recursiveMatrix_zero],
      show (LN * DN) i₁ i₁ = (k : R) * c by
        simp [LN, DN, Matrix.mul_diagonal, Matrix.recursiveMatrixBlock_apply, hi₁,
          Combinatorics.recursiveMatrix_self, catalanLikeProd_cSeq,
          Fin.ne_of_val_ne (by rw [hi₁]; simp : i₁.val ≠ (0 : Fin N).val)]]
    simp only [Matrix.transpose_apply, LN, Matrix.recursiveMatrixBlock_apply, hi₀, hi₁, j₀, j₁,
      recMat]
    ring
  · intro x hx hne
    have hlt : x.1.val < x.2.val := (Finset.mem_filter.mp hx).2
    have h02 : (LN * DN) i₀ x.2 = 0 := by
      simp [LN, DN, Matrix.mul_diagonal, Matrix.recursiveMatrixBlock_apply, hi₀,
        Combinatorics.recursiveMatrix_zero, show x.2.val ≠ 0 by omega]
    by_cases hx1 : x.1.val = 0
    · have h12 : (LN * DN) i₁ x.2 = 0 := by
        have hx2_gt : 1 < x.2.val := by
          by_contra hle; exact hne (Prod.ext (Fin.ext (hx1.trans hi₀.symm))
            (Fin.ext (by omega : x.2.val = i₁.val)))
        simp only [LN, DN, Matrix.mul_diagonal, Matrix.recursiveMatrixBlock_apply, hi₁]
        rw [Combinatorics.recursiveMatrix_eq_zero_of_lt hx2_gt, zero_mul]
      rw [h02, h12]; ring
    · rw [show (LN * DN) i₀ x.1 = 0 by
        simp [LN, DN, Matrix.mul_diagonal, Matrix.recursiveMatrixBlock_apply, hi₀,
          Combinatorics.recursiveMatrix_zero, hx1], h02]; ring
  · intro h; exact absurd (by simp [i₀, i₁]) h

private noncomputable def scaleHom : PolyBC →+* Polynomial PolyBC :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom PolyBC))
    ![Polynomial.C (MvPolynomial.X 0) * Polynomial.X,
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2]

private lemma scaleHom_X_zero :
    scaleHom (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) * Polynomial.X := by
  simp [scaleHom]

private lemma scaleHom_X_one :
    scaleHom (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2 := by
  simp [scaleHom]

private lemma scaleHom_cSeq (k j : ℕ) :
    scaleHom (cSeq (MvPolynomial.X 1 : PolyBC) k j) =
      Polynomial.C (cSeq (MvPolynomial.X 1 : PolyBC) k j) * Polynomial.X ^ 2 := by
  by_cases hj : j = 0
  · simp only [cSeq, hj, ↓reduceIte, map_mul, map_natCast, scaleHom_X_one]; ring
  · simp [cSeq, hj, scaleHom_X_one]

private lemma scaleHom_recMat (k r s : ℕ) :
    scaleHom (recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k r s) =
      Polynomial.C (recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k r s) *
        Polynomial.X ^ (r - s) := by
  induction r generalizing s with
  | zero =>
    simp only [recMat, Combinatorics.recursiveMatrix_zero]
    split_ifs <;> simp
  | succ r ih =>
    by_cases hlt : r + 1 < s
    · rw [recMat, Combinatorics.recursiveMatrix_eq_zero_of_lt hlt, map_zero, map_zero, zero_mul]
    · cases s with
      | zero =>
        have hrec : recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k (r + 1) 0 =
            (MvPolynomial.X 0 : PolyBC) * recMat (MvPolynomial.X 0) (MvPolynomial.X 1) k r 0 +
              cSeq (MvPolynomial.X 1) k 0 * recMat (MvPolynomial.X 0) (MvPolynomial.X 1) k r 1 :=
          Combinatorics.recursiveMatrix_succ_zero _ _ r
        rw [hrec, map_add, map_mul, map_mul, scaleHom_X_zero, scaleHom_cSeq, ih 0, ih 1,
          map_add, map_mul, map_mul]
        cases r with
        | zero =>
          have h01 : recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k 0 1 = 0 :=
            Combinatorics.recursiveMatrix_eq_zero_of_lt (by omega)
          simp only [h01, map_zero, mul_zero, add_zero, Nat.sub_zero, pow_zero, mul_one]
          ring
        | succ r => simp only [Nat.sub_zero, Nat.add_sub_cancel]; ring
      | succ s =>
        have hrec : recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k (r + 1) (s + 1) =
            recMat (MvPolynomial.X 0) (MvPolynomial.X 1) k r s +
              (MvPolynomial.X 0 : PolyBC) *
                recMat (MvPolynomial.X 0) (MvPolynomial.X 1) k r (s + 1) +
              cSeq (MvPolynomial.X 1) k (s + 1) *
                recMat (MvPolynomial.X 0) (MvPolynomial.X 1) k r (s + 2) :=
          Combinatorics.recursiveMatrix_succ_succ _ _ r s
        rw [hrec, map_add, map_add, map_mul, map_mul, scaleHom_X_zero, scaleHom_cSeq,
          ih s, ih (s + 1), ih (s + 2), map_add, map_add, map_mul, map_mul]
        have ht1 : ∀ (a : PolyBC) (t : ℕ) (d : ℕ),
            (t = 1 ∨ t = 2) →
            Polynomial.C a * Polynomial.X ^ t *
              (Polynomial.C (recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k r (s + t)) *
                Polynomial.X ^ (r - (s + t))) =
            Polynomial.C a *
              Polynomial.C (recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k r (s + t)) *
              Polynomial.X ^ (r - s) := by
          intro a t _ _
          by_cases hrs : r < s + t
          · rw [recMat, Combinatorics.recursiveMatrix_eq_zero_of_lt hrs, map_zero]; ring
          · rw [show r - s = t + (r - (s + t)) by omega, pow_add]; ring
        have h1 := ht1 (MvPolynomial.X 0) 1 0 (Or.inl rfl)
        rw [pow_one] at h1
        rw [h1, ht1 (cSeq (MvPolynomial.X 1) k (s + 1)) 2 0 (Or.inr rfl),
          Nat.succ_sub_succ_eq_sub]; ring

private lemma scaleHom_niceSubstOver_monomial (k : ℕ) (d : Fin 2 →₀ ℕ) (v : ℕ) :
    scaleHom (niceSubstOver (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k
      (MvPolynomial.monomial d v)) =
      Polynomial.C (niceSubstOver (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k
        (MvPolynomial.monomial d v)) * Polynomial.X ^ (2 * (d 0 + d 1)) := by
  have hprod :
      d.prod (fun i m ↦ (![(MvPolynomial.X 0 : PolyBC) ^ 2 - (k : PolyBC) * MvPolynomial.X 1,
          MvPolynomial.X 1] i) ^ m) =
        ((MvPolynomial.X 0 : PolyBC) ^ 2 - (k : PolyBC) * MvPolynomial.X 1) ^ (d 0) *
          (MvPolynomial.X 1 : PolyBC) ^ (d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp
  rw [niceSubstOver, MvPolynomial.eval₂Hom_monomial, hprod]
  simp only [eq_natCast, map_mul, map_pow, map_sub, map_natCast, scaleHom_X_zero, scaleHom_X_one]
  rw [show (Polynomial.C (MvPolynomial.X 0 : PolyBC) * Polynomial.X) ^ 2 -
        (k : Polynomial PolyBC) * (Polynomial.C (MvPolynomial.X 1 : PolyBC) * Polynomial.X ^ 2) =
      Polynomial.C ((MvPolynomial.X 0 : PolyBC) ^ 2 - (k : PolyBC) * MvPolynomial.X 1) *
        Polynomial.X ^ 2 by simp only [map_sub, map_pow, map_mul, map_natCast]; ring,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * (d 0 + d 1) = 2 * d 0 + 2 * d 1 by omega,
    pow_add]
  simp only [map_mul, map_pow, map_sub, map_natCast]; ring

private lemma recMat_one_zero (k r s : ℕ) :
    recMat (1 : ℤ) (0 : ℤ) k r s = (r.choose s : ℤ) := by
  induction r generalizing s with
  | zero => simp only [recMat, Combinatorics.recursiveMatrix_zero]; cases s <;> simp
  | succ r ih =>
    cases s with
    | zero =>
      change Combinatorics.recursiveMatrix (fun _ ↦ (1 : ℤ)) (cSeq 0 k) (r + 1) 0 = _
      rw [Combinatorics.recursiveMatrix_succ_zero]
      have h0 : Combinatorics.recursiveMatrix (fun _ ↦ (1 : ℤ)) (cSeq 0 k) r 0 =
          ((r.choose 0 : ℕ) : ℤ) := ih 0
      rw [h0]; simp [cSeq]
    | succ s =>
      change Combinatorics.recursiveMatrix (fun _ ↦ (1 : ℤ)) (cSeq 0 k) (r + 1) (s + 1) = _
      rw [Combinatorics.recursiveMatrix_succ_succ]
      have h1 : Combinatorics.recursiveMatrix (fun _ ↦ (1 : ℤ)) (cSeq 0 k) r s =
          ((r.choose s : ℕ) : ℤ) := ih s
      have h2 : Combinatorics.recursiveMatrix (fun _ ↦ (1 : ℤ)) (cSeq 0 k) r (s + 1) =
          ((r.choose (s + 1) : ℕ) : ℤ) := ih (s + 1)
      rw [h1, h2]; simp [cSeq, Nat.choose_succ_succ]

private lemma coeff_finset_sum_C_mul_X_pow {R ι : Type*} [Semiring R] (s : Finset ι)
    (a : ι → R) (e : ι → ℕ) (m : ℕ) :
    (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ e i).coeff m =
      ∑ i ∈ s, if m = e i then a i else 0 := by
  change (Polynomial.lcoeff R m) (∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ e i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]

private lemma catalanLike_consecutive_minor_ring {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ f : Polynomial ℕ, f.Monic ∧ f.natDegree = n ∧
      ∀ {R : Type*} [CommRing R] (b c : R),
        let a := Combinatorics.catalanLike (fun _ ↦ b) (cSeq c k)
        a n * a (n + 2) - a (n + 1) ^ 2 =
          (k : R) * ∑ j ∈ Finset.range (n + 1),
            (f.coeff j : R) * (b ^ 2 - (k : R) * c) ^ j * c ^ (n + 1 - j) := by
  let bX : PolyBC := MvPolynomial.X 0; let cX : PolyBC := MvPolynomial.X 1
  let LX := recMat bX cX k
  let M : PolyBC := LX n 0 * LX (n + 1) 1 - LX n 1 * LX (n + 1) 0
  have hLnice : IsNicePolyOver bX cX k (n + (n + 1) + 0 + 1) M := by
    have hB := recursiveMatrixBlock_nice_isNiceFinMatrixOver bX cX hk (n + 2)
    simpa [Matrix.recursiveMatrixBlock_apply, M, LX, recMat] using
      hB ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  rcases isNicePolyOver_mod (m₂ := 0) (by omega) hLnice with ⟨F, hF⟩
  simp only [Nat.zero_mod, pow_zero, one_mul] at hF
  have hscaleM : scaleHom M = Polynomial.C M * Polynomial.X ^ (2 * n) := by
    simp only [M, LX, bX, cX, map_sub, map_mul, scaleHom_recMat]
    cases n with
    | zero =>
      have h01 : recMat (MvPolynomial.X 0 : PolyBC) (MvPolynomial.X 1) k 0 1 = 0 :=
        Combinatorics.recursiveMatrix_eq_zero_of_lt (by omega)
      simp [h01]
    | succ m =>
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      have hpow1 : (Polynomial.X : Polynomial PolyBC) ^ (m + 1) * Polynomial.X ^ (m + 1) =
          Polynomial.X ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1; omega
      have hpow2 : (Polynomial.X : Polynomial PolyBC) ^ m * Polynomial.X ^ (m + 1 + 1) =
          Polynomial.X ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1; omega
      have hstep :
          Polynomial.C (LX (m + 1) 0) * Polynomial.X ^ (m + 1) *
              (Polynomial.C (LX (m + 1 + 1) 1) * Polynomial.X ^ (m + 1)) -
            Polynomial.C (LX (m + 1) 1) * Polynomial.X ^ m *
              (Polynomial.C (LX (m + 1 + 1) 0) * Polynomial.X ^ (m + 1 + 1)) =
          Polynomial.C (LX (m + 1) 0) * Polynomial.C (LX (m + 1 + 1) 1) *
              (Polynomial.X ^ (m + 1) * Polynomial.X ^ (m + 1)) -
            Polynomial.C (LX (m + 1) 1) * Polynomial.C (LX (m + 1 + 1) 0) *
              (Polynomial.X ^ m * Polynomial.X ^ (m + 1 + 1)) := by ring
      change Polynomial.C (LX (m + 1) 0) * Polynomial.X ^ (m + 1) *
          (Polynomial.C (LX (m + 1 + 1) 1) * Polynomial.X ^ (m + 1)) -
        Polynomial.C (LX (m + 1) 1) * Polynomial.X ^ m *
          (Polynomial.C (LX (m + 1 + 1) 0) * Polynomial.X ^ (m + 1 + 1)) =
        (Polynomial.C (LX (m + 1) 0) * Polynomial.C (LX (m + 1 + 1) 1) -
          Polynomial.C (LX (m + 1) 1) * Polynomial.C (LX (m + 1 + 1) 0)) *
          Polynomial.X ^ (2 * (m + 1))
      rw [hstep, hpow1, hpow2]; ring
  have hscaleF : scaleHom (niceSubstOver bX cX k F) = ∑ d ∈ F.support,
      Polynomial.C (niceSubstOver bX cX k (MvPolynomial.monomial d (F.coeff d))) *
        Polynomial.X ^ (2 * (d 0 + d 1)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ scaleHom_niceSubstOver_monomial k d (F.coeff d)
  have hcoeff := congrArg (fun P : Polynomial PolyBC ↦ P.coeff (2 * n))
    (hscaleM.symm.trans ((congrArg scaleHom hF).trans hscaleF))
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, coeff_finset_sum_C_mul_X_pow] at hcoeff
  let mon : ℕ → (Fin 2 →₀ ℕ) := fun j ↦ Finsupp.single 0 j + Finsupp.single 1 (n - j)
  let coeffAt : ℕ → ℕ := fun j ↦ F.coeff (mon j)
  let f : Polynomial ℕ := ∑ j ∈ Finset.range (n + 1), Polynomial.C (coeffAt j) * Polynomial.X ^ j
  have hf_coeff : ∀ j, f.coeff j = if j ≤ n then coeffAt j else 0 := fun j ↦ by
    rw [show f.coeff j = ∑ r ∈ Finset.range (n + 1), if j = r then coeffAt r else 0 from
      coeff_finset_sum_C_mul_X_pow _ _ _ j]
    by_cases hj : j ≤ n
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro r _ hr; exact ite_eq_right hr.symm
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun r hr ↦ ite_eq_right (by have := Finset.mem_range.mp hr; omega)
  have hM_eq : M = ∑ j ∈ Finset.range (n + 1),
      (f.coeff j : PolyBC) * (bX ^ 2 - (k : PolyBC) * cX) ^ j * cX ^ (n - j) := by
    rw [hcoeff]
    have hfilt : (∑ d ∈ F.support, if 2 * n = 2 * (d 0 + d 1) then
          niceSubstOver bX cX k (MvPolynomial.monomial d (F.coeff d)) else 0) =
        ∑ d ∈ F.support.filter (fun d ↦ d 0 + d 1 = n),
          (F.coeff d : PolyBC) * (bX ^ 2 - (k : PolyBC) * cX) ^ (d 0) * cX ^ (d 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : d 0 + d 1 = n
      · rw [ite_eq_left (by omega), ite_eq_left hd, niceSubstOver, MvPolynomial.eval₂Hom_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [bX, cX, mul_assoc]
      · rw [ite_eq_right (by omega), ite_eq_right hd]
    rw [hfilt]
    set T : Finset (Fin 2 →₀ ℕ) := (Finset.range (n + 1)).image mon
    have hsub : F.support.filter (fun d ↦ d 0 + d 1 = n) ⊆ T := fun d hd ↦ by
      have hsum : d 0 + d 1 = n := (Finset.mem_filter.mp hd).2
      refine Finset.mem_image.mpr ⟨d 0, Finset.mem_range.mpr (by omega), ?_⟩
      ext i; fin_cases i <;> simp [mon]; omega
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hf_coeff j, ite_eq_left hjn]
        have hm0 : mon j 0 = j := by simp [mon]
        have hm1 : mon j 1 = n - j := by simp [mon]
        rw [hm0, hm1]
      · intro j₁ _ j₂ _ heq; simpa [mon] using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
    · intro d hd hnot
      have hdn : d 0 + d 1 = n := by
        rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [mon, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]; omega
      rw [MvPolynomial.notMem_support_iff.mp (fun h ↦ hnot (Finset.mem_filter.mpr ⟨h, hdn⟩))]; simp
  have hfn : f.coeff n = 1 := by
    let ev10 : PolyBC →+* ℤ := MvPolynomial.eval₂Hom (RingHom.id ℤ) ![1, 0]
    have hevM := congrArg ev10 hM_eq
    have hevL : ∀ r s, ev10 (LX r s) = (r.choose s : ℤ) := fun r s ↦ by
      change ev10 (Combinatorics.recursiveMatrix (fun _ ↦ bX) (cSeq cX k) r s) = _
      rw [Combinatorics.map_recursiveMatrix,
        show ev10 ∘ (fun _ : ℕ ↦ bX) = fun _ ↦ (1 : ℤ) by funext _; simp [ev10, bX],
        show ev10 ∘ cSeq cX k = cSeq (0 : ℤ) k by
          funext j; by_cases hj : j = 0 <;> simp [ev10, cX, cSeq, hj]]
      exact recMat_one_zero k r s
    have hlhs : ev10 M = 1 := by
      simp only [M, map_sub, map_mul, hevL, Nat.choose_zero_right, Nat.choose_one_right]
      push_cast; ring
    have hrhs : ev10 (∑ j ∈ Finset.range (n + 1),
        (f.coeff j : PolyBC) * (bX ^ 2 - (k : PolyBC) * cX) ^ j * cX ^ (n - j)) =
        (f.coeff n : ℤ) := by
      rw [map_sum, Finset.sum_eq_single n]
      · simp [ev10, bX, cX]
      · intro j hj hne
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [ev10, cX, zero_pow (show n - j ≠ 0 by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hlhs, hrhs] at hevM; exact Int.ofNat.inj hevM.symm
  have hdeg : f.natDegree = n := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [hf_coeff j, ite_eq_right (by omega)])
    (Polynomial.le_natDegree_of_ne_zero (by rw [hfn]; omega))
  refine ⟨f, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hfn], hdeg, ?_⟩
  intro R _ b c
  let ev : PolyBC →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![b, c]
  have hevL : ∀ r s, ev (LX r s) = recMat b c k r s := fun r s ↦ by
    change ev (Combinatorics.recursiveMatrix (fun _ ↦ bX) (cSeq cX k) r s) = _
    rw [Combinatorics.map_recursiveMatrix,
      show ev ∘ (fun _ : ℕ ↦ bX) = fun _ ↦ b by funext _; simp [ev, bX],
      show ev ∘ cSeq cX k = cSeq c k by
        funext j; by_cases hj : j = 0 <;> simp [ev, cX, cSeq, hj]]; rfl
  have hevM := congrArg ev hM_eq
  simp only [M, map_sub, map_mul, hevL, map_sum, map_pow, map_natCast, ev, bX, cX,
    MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hevM
  dsimp only
  rw [catalanLike_consecutive_minor_eq b c k n, hevM, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring

private lemma field_homog_eval {K : Type*} [Field K] (f : Polynomial ℕ) {n : ℕ}
    (hdeg : f.natDegree = n) (k : ℕ) (b c : K) (hc : c ≠ 0) :
    ∑ j ∈ Finset.range (n + 1), (f.coeff j : K) * (b ^ 2 - (k : K) * c) ^ j * c ^ (n + 1 - j) =
      c ^ (n + 1) * (f.map (Nat.castRingHom K)).eval ((b ^ 2 - (k : K) * c) / c) := by
  have hlt : (f.map (Nat.castRingHom K)).natDegree < n + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
  rw [Polynomial.eval_eq_sum_range' hlt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_map, show (Nat.castRingHom K) (f.coeff j) = (f.coeff j : K) from rfl,
    div_pow, show c ^ (n + 1) = c ^ (n + 1 - j) * c ^ j by rw [← pow_add]; congr 1; omega]
  have hcj : c ^ j ≠ 0 := pow_ne_zero j hc
  field_simp [hcj]

/-- Universal ring form of the consecutive Hankel minor factorization for `genCentralTrinomial`. -/
theorem genCentralTrinomial_consecutive_minor_ring (n : ℕ) :
    ∃ f : Polynomial ℕ, f.Monic ∧ f.natDegree = n ∧
      ∀ {R : Type*} [CommRing R] (b c : R),
        genCentralTrinomial b c n * genCentralTrinomial b c (n + 2) -
          genCentralTrinomial b c (n + 1) ^ 2 =
        2 * ∑ j ∈ Finset.range (n + 1),
          (f.coeff j : R) * (b ^ 2 - 2 * c) ^ j * c ^ (n + 1 - j) := by
  rcases catalanLike_consecutive_minor_ring (k := 2) (by omega) n with ⟨f, hmon, hdeg, hring⟩
  refine ⟨f, hmon, hdeg, fun {R} _ b c ↦ ?_⟩
  have h := hring b c
  have hc : cSeq c 2 = fun j ↦ if j = 0 then 2 * c else c := by funext j; simp [cSeq]
  rw [hc] at h; simpa [genCentralTrinomial_eq_catalanLike] using h

/-- Polynomial-ring form of the consecutive Hankel minor factorization for `genCentralTrinomial`. -/
theorem genCentralTrinomial_consecutive_minor_poly (n : ℕ) :
    ∃ f : Polynomial ℕ, f.Monic ∧ f.natDegree = n ∧
      genCentralTrinomial bPoly cPoly n * genCentralTrinomial bPoly cPoly (n + 2) -
        genCentralTrinomial bPoly cPoly (n + 1) ^ 2 =
      2 * ∑ k ∈ Finset.range (n + 1),
        (f.coeff k : PolyBC) * (bPoly ^ 2 - 2 * cPoly) ^ k * cPoly ^ (n + 1 - k) := by
  rcases genCentralTrinomial_consecutive_minor_ring n with ⟨f, hmon, hdeg, hring⟩
  exact ⟨f, hmon, hdeg, hring bPoly cPoly⟩

/-- Field form of the consecutive Hankel minor factorization for `genCentralTrinomial`:
`T_n(b, c) T_{n+2}(b, c) - T_{n+1}(b, c)^2 = 2 c^{n+1} f_n((b^2 - 2c) / c)` for `c ≠ 0`. -/
theorem genCentralTrinomial_consecutive_minor_field {K : Type*} [Field K] (n : ℕ) :
    ∃ f : Polynomial ℕ, f.Monic ∧ f.natDegree = n ∧
      ∀ b c : K, c ≠ 0 →
        genCentralTrinomial b c n * genCentralTrinomial b c (n + 2) -
          genCentralTrinomial b c (n + 1) ^ 2 =
        2 * c ^ (n + 1) * (f.map (Nat.castRingHom K)).eval ((b ^ 2 - 2 * c) / c) := by
  rcases genCentralTrinomial_consecutive_minor_ring n with ⟨f, hmon, hdeg, hring⟩
  refine ⟨f, hmon, hdeg, fun b c hc ↦ ?_⟩
  rw [hring b c, mul_assoc]; congr 1; simpa using field_homog_eval f hdeg 2 b c hc

/-! ### 4. Remarks on Generalized Motzkin Numbers -/

private lemma catalan_mul_succ (k : ℕ) : catalan k * (k + 1) = (2 * k).choose k := by
  rw [catalan_eq_centralBinom_div, Nat.div_mul_cancel (Nat.succ_dvd_centralBinom k),
    Nat.centralBinom_eq_two_mul_choose]

private lemma choose_succ_mul_sub (n m : ℕ) (h : m ≤ n) :
    (n + 1).choose m * (n + 1 - m) = (n + 1) * n.choose m := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (n - m)))
  have h1 : (n + 1).choose m * (m.factorial * (n + 1 - m).factorial) = (n + 1).factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (show m ≤ n + 1 by omega)
  have h2 : n.choose m * (m.factorial * (n - m).factorial) = n.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial h
  have hfac : (n + 1 - m) * (n - m).factorial = (n + 1 - m).factorial := by
    rw [show n + 1 - m = (n - m) + 1 by omega, Nat.factorial_succ]
  calc
    (n + 1).choose m * (n + 1 - m) * (m.factorial * (n - m).factorial)
      = (n + 1).choose m * (m.factorial * ((n + 1 - m) * (n - m).factorial)) := by ring
    _ = (n + 1).factorial := by rw [hfac, h1]
    _ = (n + 1) * (n.choose m * (m.factorial * (n - m).factorial)) := by
      rw [Nat.factorial_succ, h2]
    _ = (n + 1) * n.choose m * (m.factorial * (n - m).factorial) := by ring

/-- Partial derivative identity with respect to `c`: `∂(c M_n(b, c)) / ∂c = T_n(b, c)`. -/
theorem pderiv_c_mul_genMotzkin {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.X 1 *
        genMotzkin (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) n) =
      genCentralTrinomial (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) n := by
  rw [genMotzkin_def, genCentralTrinomial_eq_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm :
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) *
        ((n.choose (2 * k) : MvPolynomial (Fin 2) R) * (catalan k : MvPolynomial (Fin 2) R) *
          MvPolynomial.X 0 ^ (n - 2 * k) * MvPolynomial.X 1 ^ k) =
      MvPolynomial.C ((n.choose (2 * k) * catalan k : ℕ) : R) *
        (MvPolynomial.X 0 ^ (n - 2 * k) * MvPolynomial.X 1 ^ (k + 1)) := by
    rw [MvPolynomial.C_eq_natCast, Nat.cast_mul, pow_succ]; ring
  rw [hterm, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    mul_zero, zero_mul, zero_add, mul_one, Nat.add_sub_cancel, MvPolynomial.C_eq_natCast]
  have hcast : ((n.choose (2 * k) * catalan k : ℕ) : MvPolynomial (Fin 2) R) * ((k + 1 : ℕ) : _) =
      (trinomialEntry n k : MvPolynomial (Fin 2) R) := by
    rw [← Nat.cast_mul, trinomialEntry_def, mul_assoc, catalan_mul_succ]
  linear_combination (MvPolynomial.X 0 ^ (n - 2 * k) * MvPolynomial.X 1 ^ k) * hcast

private lemma pderiv_b_weighted_sum {R : Type*} [CommRing R] (w : ℕ → ℕ) (n : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2)
      (∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        (((n + 1).choose (2 * k) * w k : ℕ) : MvPolynomial (Fin 2) R) *
          MvPolynomial.X 0 ^ (n + 1 - 2 * k) * MvPolynomial.X 1 ^ k) =
      ((n + 1 : ℕ) : MvPolynomial (Fin 2) R) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          ((n.choose (2 * k) * w k : ℕ) : MvPolynomial (Fin 2) R) *
            MvPolynomial.X 0 ^ (n - 2 * k) * MvPolynomial.X 1 ^ k := by
  rw [map_sum, Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_mono (show n / 2 + 1 ≤ (n + 1) / 2 + 1 by omega))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hterm :
        (((n + 1).choose (2 * k) * w k : ℕ) : MvPolynomial (Fin 2) R) *
          MvPolynomial.X 0 ^ (n + 1 - 2 * k) * MvPolynomial.X 1 ^ k =
        MvPolynomial.C (((n + 1).choose (2 * k) * w k : ℕ) : R) *
          (MvPolynomial.X 0 ^ (n + 1 - 2 * k) * MvPolynomial.X 1 ^ k) := by
      rw [MvPolynomial.C_eq_natCast]; ring
    rw [hterm, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      mul_zero, add_zero, mul_one, MvPolynomial.C_eq_natCast,
      show n + 1 - 2 * k - 1 = n - 2 * k by omega]
    have hcast :
        (((n + 1).choose (2 * k) * w k : ℕ) : MvPolynomial (Fin 2) R) *
          ((n + 1 - 2 * k : ℕ) : MvPolynomial (Fin 2) R) =
        ((n + 1 : ℕ) : MvPolynomial (Fin 2) R) *
          ((n.choose (2 * k) * w k : ℕ) : MvPolynomial (Fin 2) R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      congr 1
      have := choose_succ_mul_sub n (2 * k) hk2
      calc _ = (n + 1).choose (2 * k) * (n + 1 - 2 * k) * w k := by ring
        _ = (n + 1) * n.choose (2 * k) * w k := by rw [this]
        _ = _ := by ring
    linear_combination (MvPolynomial.X 0 ^ (n - 2 * k) * MvPolynomial.X 1 ^ k) * hcast
  · intro k hk hnot
    rw [Finset.mem_range] at hk hnot
    rw [show n + 1 - 2 * k = 0 by omega, pow_zero, mul_one,
      show (((n + 1).choose (2 * k) * w k : ℕ) : MvPolynomial (Fin 2) R) * MvPolynomial.X 1 ^ k =
        MvPolynomial.C (((n + 1).choose (2 * k) * w k : ℕ) : R) * MvPolynomial.X 1 ^ k by
        rw [MvPolynomial.C_eq_natCast],
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    simp

/-- Partial derivative identity with respect to `b` for generalized central trinomial coefficients:
`∂T_{n+1}(b, c) / ∂b = (n + 1) T_n(b, c)`. -/
theorem pderiv_b_genCentralTrinomial {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2)
      (genCentralTrinomial (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1)
        (n + 1)) =
      ((n + 1 : ℕ) : MvPolynomial (Fin 2) R) *
        genCentralTrinomial (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) n := by
  simpa [genCentralTrinomial_eq_sum, trinomialEntry_def] using
    pderiv_b_weighted_sum (R := R) (fun k ↦ (2 * k).choose k) n

/-- Partial derivative identity with respect to `b` for generalized Motzkin numbers:
`∂M_{n+1}(b, c) / ∂b = (n + 1) M_n(b, c)`. -/
theorem pderiv_b_genMotzkin {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2)
      (genMotzkin (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) (n + 1)) =
      ((n + 1 : ℕ) : MvPolynomial (Fin 2) R) *
        genMotzkin (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (MvPolynomial.X 1) n := by
  simpa [genMotzkin_def] using pderiv_b_weighted_sum (R := R) catalan n

/-- Binomial convolution shift identity for generalized Motzkin numbers:
`∑_{k=0}^n C(n, k) M_k(b, c) a^{n-k} = M_n(a + b, c)`. -/
theorem sum_choose_genMotzkin {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * genMotzkin b c k * a ^ (n - k) =
      genMotzkin (a + b) c n := by
  simp_rw [genMotzkin_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma']
  have hrhs :
      (∑ j ∈ Finset.range (n / 2 + 1),
          (n.choose (2 * j) : R) * (catalan j : R) * (a + b) ^ (n - 2 * j) * c ^ j) =
        ∑ p ∈ (Finset.range (n / 2 + 1)).sigma (fun j ↦ Finset.range (n - 2 * j + 1)),
          (n.choose (2 * p.1) : R) * (catalan p.1 : R) *
            ((n - 2 * p.1).choose p.2 : R) * b ^ p.2 * a ^ (n - 2 * p.1 - p.2) * c ^ p.1 := by
    symm
    rw [Finset.sum_sigma]
    symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm a b, add_pow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - 2 * p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h1 : p₁.1 - 2 * p₁.2 = p₂.1 - 2 * p₂.2 := by
      simpa using congrArg (fun x : Σ _ : ℕ, ℕ ↦ x.2) heq
    exact Sigma.ext (by omega) (by rw [h2])
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨2 * q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
      Sigma.ext rfl (by simp)⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hch : n.choose p.1 * p.1.choose (2 * p.2) =
        n.choose (2 * p.2) * (n - 2 * p.2).choose (p.1 - 2 * p.2) :=
      Nat.choose_mul (show 2 * p.2 ≤ p.1 by omega)
    have hchR : (n.choose p.1 : R) * (p.1.choose (2 * p.2) : R) =
        (n.choose (2 * p.2) : R) * ((n - 2 * p.2).choose (p.1 - 2 * p.2) : R) := by
      have := congrArg (Nat.cast (R := R)) hch
      simpa [Nat.cast_mul] using this
    rw [show n - 2 * p.2 - (p.1 - 2 * p.2) = n - p.1 by omega]
    linear_combination (catalan p.2 : R) * b ^ (p.1 - 2 * p.2) * c ^ p.2 * a ^ (n - p.1) * hchR

private def ballot (k j : ℕ) : ℕ :=
  if j = 0 then 1 else (k + 2 * j).choose j - (k + 2 * j).choose (j - 1)

private lemma choose_le_choose_succ_of_two_mul_le {m j : ℕ} (h : 2 * j + 1 ≤ m) :
    m.choose j ≤ m.choose (j + 1) :=
  Nat.le_of_mul_le_mul_right
    (by rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega))
    (Nat.succ_pos j)

private lemma ballot_zero (j : ℕ) : ballot 0 j = catalan j := by
  cases j with
  | zero => simp [ballot]
  | succ j =>
    simp only [ballot, Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel]
    have hmul : (2 * (j + 1)).choose (j + 1) * (j + 1) = (2 * (j + 1)).choose j * (j + 2) := by
      simpa [show 2 * (j + 1) - j = j + 2 by omega] using
        Nat.choose_succ_right_eq (2 * (j + 1)) j
    have hle : (2 * (j + 1)).choose j ≤ (2 * (j + 1)).choose (j + 1) :=
      choose_le_choose_succ_of_two_mul_le (by omega)
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (j + 1))
    rw [catalan_mul_succ (j + 1)]; zify [hle] at hmul ⊢; linarith

private lemma ballot_one (m : ℕ) : ballot 1 m = ballot 0 (m + 1) := by
  cases m with
  | zero => simp [ballot]
  | succ m =>
    simp only [ballot, Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.add_sub_cancel]
    have h1 : (2 * (m + 1 + 1)).choose (m + 1 + 1) =
        (1 + 2 * (m + 1)).choose (m + 1) + (1 + 2 * (m + 1)).choose (m + 1 + 1) := by
      rw [show 2 * (m + 1 + 1) = (1 + 2 * (m + 1)) + 1 by omega, Nat.choose_succ_succ]
    have h2 : (2 * (m + 1 + 1)).choose (m + 1) =
        (1 + 2 * (m + 1)).choose m + (1 + 2 * (m + 1)).choose (m + 1) := by
      rw [show 2 * (m + 1 + 1) = (1 + 2 * (m + 1)) + 1 by omega, Nat.choose_succ_succ]
    have hsym : (1 + 2 * (m + 1)).choose (m + 1 + 1) = (1 + 2 * (m + 1)).choose (m + 1) := by
      rw [← Nat.choose_symm (show m + 1 ≤ 1 + 2 * (m + 1) by omega)]; congr 1; omega
    rw [h1, h2, hsym]; omega

private lemma ballot_succ_succ (k m : ℕ) :
    ballot (k + 1) (m + 1) = ballot k (m + 1) + ballot (k + 2) m := by
  cases m with
  | zero => simp [ballot]
  | succ m =>
    simp only [ballot, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : (k + 1 + 2 * (m + 1 + 1)).choose (m + 1 + 1) =
        (k + 2 * (m + 1 + 1)).choose (m + 1) + (k + 2 * (m + 1 + 1)).choose (m + 1 + 1) := by
      rw [show k + 1 + 2 * (m + 1 + 1) = (k + 2 * (m + 1 + 1)) + 1 by omega, Nat.choose_succ_succ]
    have h2 : (k + 1 + 2 * (m + 1 + 1)).choose (m + 1) =
        (k + 2 * (m + 1 + 1)).choose m + (k + 2 * (m + 1 + 1)).choose (m + 1) := by
      rw [show k + 1 + 2 * (m + 1 + 1) = (k + 2 * (m + 1 + 1)) + 1 by omega, Nat.choose_succ_succ]
    have hle1 : (k + 2 * (m + 1 + 1)).choose (m + 1) ≤ (k + 2 * (m + 1 + 1)).choose (m + 1 + 1) :=
      choose_le_choose_succ_of_two_mul_le (by omega)
    have hle2 : (k + 2 * (m + 1 + 1)).choose m ≤ (k + 2 * (m + 1 + 1)).choose (m + 1) :=
      choose_le_choose_succ_of_two_mul_le (by omega)
    rw [show k + 2 + 2 * (m + 1) = k + 2 * (m + 1 + 1) by omega, h1, h2]; omega

private def ballotTerm {R : Type*} [CommRing R] (b c : R) (n k j : ℕ) : R :=
  ((n.choose (k + 2 * j) * ballot k j : ℕ) : R) * b ^ (n - k - 2 * j) * c ^ j

private lemma ballotTerm_eq_zero_of_lt {R : Type*} [CommRing R] (b c : R) {n k j : ℕ}
    (h : n < k + 2 * j) : ballotTerm b c n k j = 0 := by
  simp [ballotTerm, Nat.choose_eq_zero_of_lt h]

private lemma recursiveMatrix_motzkin_eq_sum {R : Type*} [CommRing R] (b c : R) (n k : ℕ) :
    Combinatorics.recursiveMatrix (fun _ ↦ b) (fun _ ↦ c) n k =
      ∑ j ∈ Finset.range ((n - k) / 2 + 1), ballotTerm b c n k j := by
  have hpad : ∀ (N n k : ℕ), (n - k) / 2 < N →
      (∑ j ∈ Finset.range ((n - k) / 2 + 1), ballotTerm b c n k j) =
        ∑ j ∈ Finset.range N, ballotTerm b c n k j := fun N n k hN ↦
    Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦
      ballotTerm_eq_zero_of_lt b c (by rw [Finset.mem_range] at hnot; omega)
  induction n generalizing k with
  | zero => rw [Combinatorics.recursiveMatrix_zero]; cases k <;> simp [ballotTerm, ballot]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Combinatorics.recursiveMatrix_succ_zero, ih 0, ih 1]
      set M := (n + 1) / 2
      have hsub0 : (n + 1 - 0) / 2 = M := rfl
      rw [hsub0, hpad (M + 1) n 0 (by omega), hpad (M + 1) n 1 (by omega), Finset.mul_sum,
        Finset.mul_sum, Finset.sum_range_succ' (f := fun j ↦ b * ballotTerm b c n 0 j),
        Finset.sum_range_succ (f := fun j ↦ c * ballotTerm b c n 1 j),
        ballotTerm_eq_zero_of_lt b c (n := n) (k := 1) (j := M) (by omega), mul_zero, add_zero,
        Finset.sum_range_succ' (f := ballotTerm b c (n + 1) 0)]
      have hhead : b * ballotTerm b c n 0 0 = ballotTerm b c (n + 1) 0 0 := by
        simp [ballotTerm, ballot, pow_succ]; ring
      rw [show (∑ m ∈ Finset.range M, b * ballotTerm b c n 0 (m + 1)) + b * ballotTerm b c n 0 0 +
            ∑ m ∈ Finset.range M, c * ballotTerm b c n 1 m =
          (∑ m ∈ Finset.range M, (b * ballotTerm b c n 0 (m + 1) + c * ballotTerm b c n 1 m)) +
            ballotTerm b c (n + 1) 0 0 by rw [Finset.sum_add_distrib, hhead]; ring]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : 2 * (m + 1) ≤ n + 1 := by have := Finset.mem_range.mp hm; omega
      simp only [ballotTerm, zero_add, Nat.sub_zero, ballot_one]
      have hch : (n + 1).choose (2 * (m + 1)) = n.choose (1 + 2 * m) + n.choose (2 * (m + 1)) := by
        rw [show 2 * (m + 1) = (1 + 2 * m) + 1 by omega, Nat.choose_succ_succ]
      by_cases h2 : 2 * (m + 1) ≤ n
      · rw [hch, show n + 1 - 2 * (m + 1) = (n - 2 * (m + 1)) + 1 by omega,
          show n - 1 - 2 * m = (n - 2 * (m + 1)) + 1 by omega, pow_succ, pow_succ]
        push_cast; ring
      · rw [hch, Nat.choose_eq_zero_of_lt (show n < 2 * (m + 1) by omega), add_zero,
          show n + 1 - 2 * (m + 1) = n - 1 - 2 * m by omega, pow_succ]
        push_cast; ring
    | succ k =>
      rw [Combinatorics.recursiveMatrix_succ_succ, ih k, ih (k + 1), ih (k + 2)]
      set M := (n - k) / 2
      have hsub : (n + 1 - (k + 1)) / 2 = M := by simp [M]
      rw [hsub, hpad (M + 1) n k (by omega), hpad (M + 1) n (k + 1) (by omega),
        hpad (M + 1) n (k + 2) (by omega), Finset.mul_sum, Finset.mul_sum,
        Finset.sum_range_succ' (f := ballotTerm b c n k),
        Finset.sum_range_succ' (f := fun j ↦ b * ballotTerm b c n (k + 1) j),
        Finset.sum_range_succ (f := fun j ↦ c * ballotTerm b c n (k + 2) j),
        ballotTerm_eq_zero_of_lt b c (n := n) (k := k + 2) (j := M) (by omega), mul_zero, add_zero,
        Finset.sum_range_succ' (f := ballotTerm b c (n + 1) (k + 1))]
      have hhead : ballotTerm b c n k 0 + b * ballotTerm b c n (k + 1) 0 =
          ballotTerm b c (n + 1) (k + 1) 0 := by
        simp only [ballotTerm, ballot, ↓reduceIte, mul_zero, mul_one, add_zero, Nat.sub_zero,
          pow_zero, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ]
        by_cases hkn : k + 1 ≤ n
        · rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; push_cast; ring
        · rw [Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]; push_cast; ring
      rw [show (∑ m ∈ Finset.range M, ballotTerm b c n k (m + 1)) + ballotTerm b c n k 0 +
            ((∑ m ∈ Finset.range M, b * ballotTerm b c n (k + 1) (m + 1)) +
              b * ballotTerm b c n (k + 1) 0) +
            ∑ m ∈ Finset.range M, c * ballotTerm b c n (k + 2) m =
          (∑ m ∈ Finset.range M, (ballotTerm b c n k (m + 1) +
            b * ballotTerm b c n (k + 1) (m + 1) + c * ballotTerm b c n (k + 2) m)) +
            ballotTerm b c (n + 1) (k + 1) 0 by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hhead]; ring]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : k + 2 * (m + 1) ≤ n := by have := Finset.mem_range.mp hm; omega
      simp only [ballotTerm, Nat.succ_sub_succ_eq_sub,
        show k + 2 + 2 * m = k + 2 * (m + 1) by omega,
        show n - (k + 2) - 2 * m = n - k - 2 * (m + 1) by omega, ballot_succ_succ]
      have hch : (n + 1).choose (k + 1 + 2 * (m + 1)) =
          n.choose (k + 2 * (m + 1)) + n.choose (k + 1 + 2 * (m + 1)) := by
        rw [show k + 1 + 2 * (m + 1) = (k + 2 * (m + 1)) + 1 by omega, Nat.choose_succ_succ]
      by_cases h2 : k + 1 + 2 * (m + 1) ≤ n
      · rw [hch, show n - k - 2 * (m + 1) = (n - (k + 1) - 2 * (m + 1)) + 1 by omega,
          pow_succ, pow_succ]; push_cast; ring
      · rw [hch, Nat.choose_eq_zero_of_lt (show n < k + 1 + 2 * (m + 1) by omega), add_zero,
          pow_succ]; push_cast; ring

/-- The generalized Motzkin numbers are the Catalan-like numbers for `(b, b, ...)` and
`(c, c, ...)`. -/
theorem genMotzkin_eq_catalanLike {R : Type*} [CommRing R] (b c : R) (n : ℕ) :
    genMotzkin b c n = Combinatorics.catalanLike (fun _ ↦ b) (fun _ ↦ c) n := by
  rw [Combinatorics.catalanLike_def, recursiveMatrix_motzkin_eq_sum, genMotzkin_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [ballotTerm, ballot_zero]

/-- The Hankel matrix `[M_{i+j}(b, c)]_{i,j ≥ 0}` of generalized Motzkin numbers is `1`-NICE. -/
theorem hankelGenMotzkin_isNiceMatrix :
    IsNiceMatrix 1 (Matrix.of fun i j ↦ genMotzkin bPoly cPoly (i + j)) := by
  have heq : (Matrix.of fun i j ↦ genMotzkin bPoly cPoly (i + j)) =
      Matrix.of fun i j ↦ Combinatorics.catalanLike (fun _ ↦ bPoly)
        (fun m ↦ if m = 0 then ((1 : ℕ) : PolyBC) * cPoly else cPoly) (i + j) :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.of_apply, Matrix.of_apply,
        show (fun m : ℕ ↦ if m = 0 then ((1 : ℕ) : PolyBC) * cPoly else cPoly) =
          fun _ ↦ cPoly by funext m; simp,
        genMotzkin_eq_catalanLike]
  rw [heq]; exact hankelCatalanLike_nice_isNiceMatrix le_rfl

/-- Strong log-convexity of generalized Motzkin numbers: for `1 ≤ i ≤ j`,
`M_{i-1}(b, c) M_{j+1}(b, c) - M_i(b, c) M_j(b, c) = b^((i + j) % 2) * g(b^2 - c, c)` for some
`g ∈ ℕ[x, y]`. -/
theorem genMotzkin_logConvex_nice {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    ∃ g : MvPolynomial (Fin 2) ℕ,
      genMotzkin bPoly cPoly (i - 1) * genMotzkin bPoly cPoly (j + 1) -
        genMotzkin bPoly cPoly i * genMotzkin bPoly cPoly j =
      bPoly ^ ((i + j) % 2) * niceSubst 1 g := by
  have h := (isNiceMatrix_def _ _ ▸ hankelGenMotzkin_isNiceMatrix) 0 1 (i - 1) j
    (by omega) (by omega)
  simp only [Matrix.of_apply, zero_add] at h
  rw [show 1 + j = j + 1 by omega, show 1 + (i - 1) = i by omega] at h
  rw [show genMotzkin bPoly cPoly (i - 1) * genMotzkin bPoly cPoly (j + 1) -
        genMotzkin bPoly cPoly i * genMotzkin bPoly cPoly j =
      genMotzkin bPoly cPoly (i - 1) * genMotzkin bPoly cPoly (j + 1) -
        genMotzkin bPoly cPoly j * genMotzkin bPoly cPoly i by ring]
  exact (isNicePoly_iff 1 (i + j) _).mp (isNicePoly_of_mod_two_eq (by omega) h)

/-- Universal ring form of the consecutive Hankel minor factorization for `genMotzkin`. -/
theorem genMotzkin_consecutive_minor_ring (n : ℕ) :
    ∃ g : Polynomial ℕ, g.Monic ∧ g.natDegree = n ∧
      ∀ {R : Type*} [CommRing R] (b c : R),
        genMotzkin b c n * genMotzkin b c (n + 2) - genMotzkin b c (n + 1) ^ 2 =
          ∑ j ∈ Finset.range (n + 1),
            (g.coeff j : R) * (b ^ 2 - c) ^ j * c ^ (n + 1 - j) := by
  rcases catalanLike_consecutive_minor_ring (k := 1) le_rfl n with ⟨g, hmon, hdeg, hring⟩
  refine ⟨g, hmon, hdeg, fun {R} _ b c ↦ ?_⟩
  have h := hring b c
  rw [show cSeq c 1 = fun _ ↦ c by funext j; simp [cSeq]] at h
  simpa [genMotzkin_eq_catalanLike] using h

/-- Polynomial-ring form of the consecutive Hankel minor factorization for `genMotzkin`. -/
theorem genMotzkin_consecutive_minor_poly (n : ℕ) :
    ∃ g : Polynomial ℕ, g.Monic ∧ g.natDegree = n ∧
      genMotzkin bPoly cPoly n * genMotzkin bPoly cPoly (n + 2) -
        genMotzkin bPoly cPoly (n + 1) ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        (g.coeff k : PolyBC) * (bPoly ^ 2 - cPoly) ^ k * cPoly ^ (n + 1 - k) := by
  rcases genMotzkin_consecutive_minor_ring n with ⟨g, hmon, hdeg, hring⟩
  exact ⟨g, hmon, hdeg, hring bPoly cPoly⟩

/-- Field form of the consecutive Hankel minor factorization for `genMotzkin`:
`M_n(b, c) M_{n+2}(b, c) - M_{n+1}(b, c)^2 = c^{n+1} g_n((b^2 - c) / c)` for `c ≠ 0`. -/
theorem genMotzkin_consecutive_minor_field {K : Type*} [Field K] (n : ℕ) :
    ∃ g : Polynomial ℕ, g.Monic ∧ g.natDegree = n ∧
      ∀ b c : K, c ≠ 0 →
        genMotzkin b c n * genMotzkin b c (n + 2) - genMotzkin b c (n + 1) ^ 2 =
          c ^ (n + 1) * (g.map (Nat.castRingHom K)).eval ((b ^ 2 - c) / c) := by
  rcases genMotzkin_consecutive_minor_ring n with ⟨g, hmon, hdeg, hring⟩
  refine ⟨g, hmon, hdeg, fun b c hc ↦ ?_⟩
  rw [hring b c]; simpa using field_homog_eval g hdeg 1 b c hc

end Papers.arxiv_2303_06922
