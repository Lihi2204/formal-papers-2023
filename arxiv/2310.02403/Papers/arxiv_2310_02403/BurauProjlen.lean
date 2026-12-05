module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, Oded
   Yacobi, "4-Strand Burau is Unfaithful Modulo 5", arXiv:2310.02403,
   https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, and Oded
Yacobi, "4-strand Burau is unfaithful modulo 5", arXiv:2310.02403 (v1),
https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2310_02403/README.md.
-/

public import PaperLib.GroupTheory.Braid.GroupGarside
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import TauCeti.KnotTheory.Burau.Reduced.Basic

/-!
# Reduced Burau Representation, Projective Length, and $3$-Strand Faithfulness

Formalization of Sections 2 and 3 of Joel Gibson, Geordie Williamson, and Oded Yacobi, *4-strand
Burau is unfaithful modulo 5* (`arXiv:2310.02403v1`), over `TauCeti.BraidGroup`,
`LaurentPolynomial`, and `ZMod p` under standard Lean axioms.

## Main declarations

- **Reduced Burau representation**: `burauRep`, `burauMat`, `burauGenMat`, `burauMat_sigma`,
  `burauLaurentRep`, `burauLaurentMat`, `burauModRep`, `burauModMat`.
- **Half-twist image and powers**: `antiDiagMat`, `burauMat_halfTwist`,
  `burauLaurentMat_halfTwist`, `burauLaurentMat_halfTwist_two_mul`,
  `burauLaurentMat_halfTwist_two_mul_add_one`, `burauLaurentMat_halfTwist_zpow_eq_one_iff`.
- **Degree, valuation, and projective length (`projlen`)**: `laurentVal`, `matrixDeg`,
  `matrixVal`, `projlen`, `projlen_one_eq_zero`, `projlen_mul_T_zpow`,
  `projlen_burauLaurentMat_mul_halfTwist`, `projlen_halfTwist_mul_burauLaurentMat`,
  `projlen_burauLaurentMat_halfTwist_zpow_mul`.
- **Three-strand trichotomy and faithfulness**: `burauLaurentMat_three_trichotomy`,
  `projlen_burauLaurentMat_three`, `burauLaurentRep_three_injective`,
  `burauModRep_three_injective`.
- **Four-strand counterexample**: `fourStrandExamplePerm`, `fourStrandExample`,
  `burauLaurentMat_fourStrandExample`, `projlen_burauLaurentMat_fourStrandExample`,
  `rightDescents_fourStrandExamplePerm`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.02403v1`):

- **Section 2, reduced Burau representation** (`main.tex`, lines 584–600): `burauRep`,
  `burauMat`, `burauGenMat`, `burauMat_sigma`, `burauLaurentRep`, `burauModRep`.
- **Section 2, half-twist matrix** (`main.tex`, lines 605–611):
  `antiDiagMat`, `burauMat_halfTwist`, `burauLaurentMat_halfTwist`.
- **Section 2, Garside normal form and suffix concatenation** (`main.tex`, lines 614–627):
  `TauCeti.BraidGroup.IsGarsideNormalForm`,
  `TauCeti.BraidGroup.garsideNormalForm`, `TauCeti.BraidGroup.IsGarsideSuffix`,
  `TauCeti.BraidGroup.IsGarsideSuffix.garsideFactors_mul_positiveLift`.
- **Section 3, $\Delta^d$ faithfulness test** (`main.tex`, lines 634–638):
  `burauLaurentMat_halfTwist_zpow_eq_one_iff`.
- **Section 3, $\mathsf{projlen}$ and $\Delta$-invariance** (`main.tex`, lines 644–653):
  `laurentVal`, `matrixDeg`, `matrixVal`,
  `projlen`, `projlen_burauLaurentMat_mul_halfTwist`, `projlen_halfTwist_mul_burauLaurentMat`,
  `projlen_burauLaurentMat_halfTwist_zpow_mul`.
- **Section 3, Proposition 3.4** (`main.tex`, lines 654–677):
  `burauLaurentMat_three_trichotomy`, `projlen_burauLaurentMat_three`,
  `burauLaurentRep_three_injective`, `burauModRep_three_injective`.
- **Section 3, $4$-strand counterexample $\sigma = \widetilde{s_1 s_2 s_1 s_3}$** (`main.tex`,
  lines 681–691): `fourStrandExamplePerm`, `fourStrandExample`,
  `burauLaurentMat_fourStrandExample`, `projlen_burauLaurentMat_fourStrandExample`,
  `rightDescents_fourStrandExamplePerm`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial

namespace Papers.arxiv_2310_02403

section ReducedBurauRep

variable {R : Type*} [CommRing R]

/-- Invertible diagonal matrix built from a family of units `d : α → Rˣ`. -/
def diagUnit {α : Type*} [Fintype α] [DecidableEq α] (d : α → Rˣ) : GL α R where
  val := Matrix.diagonal fun a ↦ (d a : R)
  inv := Matrix.diagonal fun a ↦ ((d a)⁻¹ : Rˣ).val
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp [Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
lemma coe_diagUnit {α : Type*} [Fintype α] [DecidableEq α] (d : α → Rˣ) :
    (diagUnit d : Matrix α α R) = Matrix.diagonal fun a ↦ (d a : R) := rfl

@[simp]
lemma coe_diagUnit_inv {α : Type*} [Fintype α] [DecidableEq α] (d : α → Rˣ) :
    (((diagUnit d)⁻¹ : GL α R) : Matrix α α R) = Matrix.diagonal fun a ↦ ((d a)⁻¹ : Rˣ).val := rfl

/-- Diagonal basis-change weights `a ↦ (-v)^a` relating `TauCeti.KnotTheory.reducedBurauCol`
(at `t = v^2`) to the symmetric tridiagonal reduced Burau representation. -/
def burauDiagVec (n : ℕ) (v : Rˣ) : Fin (n - 1) → Rˣ :=
  fun a ↦ (-v) ^ (a : ℕ)

/-- Reduced Burau representation $\pi_n : B_n \to \mathrm{GL}_{n-1}(R)$ at a unit $v \in R^\times$,
obtained by conjugating `TauCeti.KnotTheory.reducedBurauCol n (v ^ 2)` by `burauDiagVec n v`. -/
def burauRep (n : ℕ) (v : Rˣ) : BraidGroup n →* GL (Fin (n - 1)) R :=
  (MulAut.conj (diagUnit (burauDiagVec n v))).toMonoidHom.comp (reducedBurauCol n (v ^ 2))

/-- Underlying `(n - 1) × (n - 1)` matrix of `burauRep n v σ`. -/
def burauMat (n : ℕ) (v : Rˣ) (σ : BraidGroup n) : Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  (burauRep n v σ : Matrix (Fin (n - 1)) (Fin (n - 1)) R)

lemma burauMat_def (n : ℕ) (v : Rˣ) (σ : BraidGroup n) :
    burauMat n v σ = (burauRep n v σ : Matrix (Fin (n - 1)) (Fin (n - 1)) R) := rfl

@[simp]
lemma burauMat_one (n : ℕ) (v : Rˣ) : burauMat n v 1 = 1 := by
  simp [burauMat]

@[simp]
lemma burauMat_mul (n : ℕ) (v : Rˣ) (σ τ : BraidGroup n) :
    burauMat n v (σ * τ) = burauMat n v σ * burauMat n v τ := by
  simp [burauMat]

/-- Explicit generator matrix for $\pi_n(\sigma_{i+1})$ (`i : Fin (n - 1)`): the identity outside
row `i`, with `(-v, -v^2, -v)` centered at `(i, i)` in row `i`. -/
def burauGenMat {n : ℕ} (v : R) (i : Fin (n - 1)) : Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  Matrix.of fun a b ↦
    if a = i then
      if b = i then -(v ^ 2)
      else if (i : ℕ) + 1 = b ∨ (b : ℕ) + 1 = i then -v
      else 0
    else if a = b then 1 else 0

@[simp]
lemma burauGenMat_apply {n : ℕ} (v : R) (i a b : Fin (n - 1)) :
    burauGenMat v i a b =
      if a = i then
        if b = i then -(v ^ 2)
        else if (i : ℕ) + 1 = b ∨ (b : ℕ) + 1 = i then -v
        else 0
      else if a = b then 1 else 0 := rfl

/-- On elementary braids `BraidGroup.sigma i`, `burauMat n v` evaluates to
`burauGenMat (v : R) i`. -/
theorem burauMat_sigma (n : ℕ) (v : Rˣ) (i : Fin (n - 1)) :
    burauMat n v (BraidGroup.sigma i) = burauGenMat (v : R) i := by
  ext a b
  rw [burauMat_def, burauRep, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Units.val_mul, Units.val_mul, coe_diagUnit, coe_diagUnit_inv, coe_reducedBurauCol_sigma,
    Matrix.mul_diagonal, Matrix.diagonal_mul, burauGenMat_apply]
  have hd (x : Fin (n - 1)) : ((burauDiagVec n v x : Rˣ) : R) = (-(v : R)) ^ (x : ℕ) := by
    simp [burauDiagVec]
  have hd_inv (x : Fin (n - 1)) :
      (((burauDiagVec n v x)⁻¹ : Rˣ) : R) = ((-(v : Rˣ))⁻¹ : Rˣ) ^ (x : ℕ) := by
    simp [burauDiagVec]
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi
      simp only [reducedBurauColMatrix_apply_self, Units.val_pow_eq_pow_val, ↓reduceIte]
      calc ((burauDiagVec n v b : Rˣ) : R) * -(v : R) ^ 2 *
              (((burauDiagVec n v b)⁻¹ : Rˣ) : R)
          = -(v : R) ^ 2 * (((burauDiagVec n v b : Rˣ) : R) *
              (((burauDiagVec n v b)⁻¹ : Rˣ) : R)) := by ring
        _ = -(v : R) ^ 2 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · by_cases hsucc : (a : ℕ) + 1 = b
      · have hne_sym : ¬ ((b : ℕ) + 1 = a) := by omega
        simp only [reducedBurauColMatrix_apply_of_succ _ hsucc, Units.val_pow_eq_pow_val, hbi,
          ↓reduceIte, hsucc, true_or]
        rw [hd a, hd_inv b, ← hsucc, pow_succ (((-v : Rˣ)⁻¹ : Rˣ) : R)]
        have hunit : (-(v : R)) ^ (a : ℕ) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) ^ (a : ℕ) = 1 := by
          rw [← mul_pow]
          have h1 : -(v : R) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) = 1 := by
            have h2 := congrArg Units.val (mul_inv_cancel (-v))
            simp only [Units.val_mul, Units.val_neg, Units.val_one] at h2
            exact h2
          rw [h1, one_pow]
        have hneg : (v : R) ^ 2 * (((-(v : Rˣ))⁻¹ : Rˣ) : R) = -(v : R) := by
          have h1 : (v : R) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) = -1 := by
            have := mul_inv_cancel (-v)
            have h2 := congrArg Units.val this
            simp only [Units.val_mul, Units.val_neg, Units.val_one, neg_mul] at h2
            exact neg_eq_iff_eq_neg.mp h2
          calc (v : R) ^ 2 * (((-(v : Rˣ))⁻¹ : Rˣ) : R)
              = (v : R) * ((v : R) * (((-(v : Rˣ))⁻¹ : Rˣ) : R)) := by ring
            _ = -(v : R) := by rw [h1]; ring
        calc (-(v : R)) ^ (a : ℕ) * (v : R) ^ 2 *
                ((((-(v : Rˣ))⁻¹ : Rˣ) : R) ^ (a : ℕ) * (((-(v : Rˣ))⁻¹ : Rˣ) : R))
            = ((-(v : R)) ^ (a : ℕ) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) ^ (a : ℕ)) *
                ((v : R) ^ 2 * (((-(v : Rˣ))⁻¹ : Rˣ) : R)) := by ring
          _ = -(v : R) := by rw [hunit, hneg, one_mul]
      · by_cases hprev : (b : ℕ) + 1 = a
        · simp only [reducedBurauColMatrix_apply_of_succ_rev _ hprev, hbi, ↓reduceIte, hsucc,
            hprev, or_true]
          rw [hd a, hd_inv b, ← hprev, pow_succ, mul_one]
          have hunit : (-(v : R)) ^ (b : ℕ) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) ^ (b : ℕ) = 1 := by
            rw [← mul_pow]
            have h1 : (-(v : R)) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) = 1 := by
              have h2 := congrArg Units.val (mul_inv_cancel (-v))
              simp only [Units.val_mul, Units.val_neg, Units.val_one] at h2
              exact h2
            rw [h1, one_pow]
          calc (-(v : R)) ^ (b : ℕ) * -(v : R) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) ^ (b : ℕ)
              = ((-(v : R)) ^ (b : ℕ) * (((-(v : Rˣ))⁻¹ : Rˣ) : R) ^ (b : ℕ)) * -(v : R) := by
                ring
            _ = -(v : R) := by rw [hunit, one_mul]
        · have hadj : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a := by
            have hne_val : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hbi (Fin.ext h).symm
            omega
          have hab : a ≠ b := Ne.symm hbi
          simp [reducedBurauColMatrix_apply, reducedBurauColRow_of_not_adjacent _ hadj, hbi, hab,
            hsucc, hprev]
  · simp only [reducedBurauColMatrix_apply_of_ne _ hai, hai, ↓reduceIte]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    · simp [hab]

end ReducedBurauRep

/-- The unit `T 1` in `LaurentPolynomial R`. -/
noncomputable def burauLaurentUnit (R : Type*) [CommRing R] : (LaurentPolynomial R)ˣ :=
  (LaurentPolynomial.isUnit_T (R := R) 1).unit

@[simp]
lemma coe_burauLaurentUnit (R : Type*) [CommRing R] :
    (burauLaurentUnit R : LaurentPolynomial R) = T 1 := rfl

/-- Reduced Burau representation $\pi_n : B_n \to \mathrm{GL}_{n-1}(R[v, v^{-1}])$ over Laurent
polynomials. -/
noncomputable def burauLaurentRep (R : Type*) [CommRing R] (n : ℕ) :
    BraidGroup n →* GL (Fin (n - 1)) (LaurentPolynomial R) :=
  burauRep n (burauLaurentUnit R)

/-- Laurent-polynomial reduced Burau matrix $\pi_n(\sigma)$ over $R[v, v^{-1}]$. -/
noncomputable def burauLaurentMat (R : Type*) [CommRing R] (n : ℕ) (σ : BraidGroup n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R) :=
  burauMat n (burauLaurentUnit R) σ

@[simp]
lemma burauLaurentMat_one (R : Type*) [CommRing R] (n : ℕ) :
    burauLaurentMat R n 1 = 1 :=
  burauMat_one n (burauLaurentUnit R)

@[simp]
lemma burauLaurentMat_mul (R : Type*) [CommRing R] (n : ℕ) (σ τ : BraidGroup n) :
    burauLaurentMat R n (σ * τ) = burauLaurentMat R n σ * burauLaurentMat R n τ :=
  burauMat_mul n (burauLaurentUnit R) σ τ

lemma burauLaurentMat_sigma (R : Type*) [CommRing R] (n : ℕ) (i : Fin (n - 1)) :
    burauLaurentMat R n (BraidGroup.sigma i) = burauGenMat (T (1 : ℤ) : LaurentPolynomial R) i :=
  burauMat_sigma n (burauLaurentUnit R) i

/-- Modulo-$p$ reduced Burau representation $\pi_n \otimes \mathbb{F}_p$. -/
noncomputable abbrev burauModRep (p : ℕ) (n : ℕ) :
    BraidGroup n →* GL (Fin (n - 1)) (LaurentPolynomial (ZMod p)) :=
  burauLaurentRep (ZMod p) n

/-- Modulo-$p$ reduced Burau matrix $(\pi_n \otimes \mathbb{F}_p)(\sigma)$. -/
noncomputable abbrev burauModMat (p : ℕ) (n : ℕ) (σ : BraidGroup n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial (ZMod p)) :=
  burauLaurentMat (ZMod p) n σ

section HalfTwistBurau

variable {R : Type*} [CommRing R]

/-- Anti-diagonal matrix `J_m(x)` with `x` on the anti-diagonal `r = Fin.rev c` and `0`
elsewhere. -/
def antiDiagMat (m : ℕ) (x : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦ if r = Fin.rev c then x else 0

@[simp]
lemma antiDiagMat_apply (m : ℕ) (x : R) (r c : Fin m) :
    antiDiagMat m x r c = if r = Fin.rev c then x else 0 := rfl

lemma antiDiagMat_mul_antiDiagMat (m : ℕ) (x y : R) :
    antiDiagMat m x * antiDiagMat m y = (x * y) • (1 : Matrix (Fin m) (Fin m) R) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.rev r)]
  · by_cases hrc : r = c
    · subst hrc
      simp
    · have hrev : Fin.rev r ≠ Fin.rev c := fun h ↦ hrc (Fin.rev_injective h)
      simp [hrc, hrev]
  · intro k _ hk
    have hrk : r ≠ Fin.rev k := fun h ↦ hk (by rw [h, Fin.rev_rev])
    simp [hrk]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma antiDiagMat_mul_apply {m p : ℕ} (x : R) (A : Matrix (Fin m) (Fin p) R) (r : Fin m)
    (c : Fin p) : (antiDiagMat m x * A) r c = x * A (Fin.rev r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev r)]
  · simp
  · intro k _ hk
    have hrk : r ≠ Fin.rev k := fun h ↦ hk (by rw [h, Fin.rev_rev])
    simp [hrk]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_antiDiagMat_apply {m p : ℕ} (A : Matrix (Fin m) (Fin p) R) (x : R) (r : Fin m)
    (c : Fin p) : (A * antiDiagMat p x) r c = A r (Fin.rev c) * x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev c)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private def descSweepMat (m l : ℕ) (v : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦
    if l = 0 then if r = c then 1 else 0
    else if (r : ℕ) + 1 ≤ l then
      if (c : ℕ) = 0 then (-1 : R) ^ ((r : ℕ) + 1) * v ^ ((r : ℕ) + 2)
      else if (c : ℕ) = (r : ℕ) + 1 then -v
      else 0
    else if r = c then 1 else 0

private lemma descSweepMat_zero {m : ℕ} (v : R) (r c : Fin m) :
    descSweepMat m 0 v r c = if r = c then 1 else 0 := by
  simp [descSweepMat]

private lemma descSweepMat_of_lt {m l : ℕ} (hl0 : l ≠ 0) (v : R) {r : Fin m}
    (hr : (r : ℕ) + 1 < l) (c : Fin m) :
    descSweepMat m l v r c =
      if (c : ℕ) = 0 then (-1 : R) ^ ((r : ℕ) + 1) * v ^ ((r : ℕ) + 2)
      else if (c : ℕ) = (r : ℕ) + 1 then -v
      else 0 := by
  have hle : (r : ℕ) + 1 ≤ l := by omega
  unfold descSweepMat
  rw [Matrix.of_apply, ite_eq_right hl0, ite_eq_left hle]

private lemma descSweepMat_of_eq {m l : ℕ} (hl0 : l ≠ 0) (v : R) {r : Fin m}
    (hr : (r : ℕ) + 1 = l) (c : Fin m) :
    descSweepMat m l v r c =
      if (c : ℕ) = 0 then (-1 : R) ^ l * v ^ (l + 1)
      else if (c : ℕ) = l then -v
      else 0 := by
  have hle : (r : ℕ) + 1 ≤ l := by omega
  unfold descSweepMat
  rw [Matrix.of_apply, ite_eq_right hl0, ite_eq_left hle,
    show (r : ℕ) + 2 = (r : ℕ) + 1 + 1 by omega, hr]

private lemma descSweepMat_of_gt {m l : ℕ} (hl0 : l ≠ 0) (v : R) {r : Fin m}
    (hr : l < (r : ℕ) + 1) (c : Fin m) :
    descSweepMat m l v r c = if r = c then 1 else 0 := by
  have hnot : ¬ ((r : ℕ) + 1 ≤ l) := by omega
  unfold descSweepMat
  rw [Matrix.of_apply, ite_eq_right hl0, ite_eq_right hnot]

private def genMatFin (m l : ℕ) (v : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a b ↦
    if (a : ℕ) = l then
      if (b : ℕ) = l then -(v ^ 2)
      else if l + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = l then -v
      else 0
    else if a = b then 1 else 0

private lemma burauMat_sigmaNat_of_lt {m k : ℕ} (v : Rˣ) (hk : k < m) :
    burauMat (m + 1) v (sigmaNat (m + 1) k) =
      (genMatFin m k (v : R)).reindex (finCongr (Nat.add_sub_cancel m 1).symm)
        (finCongr (Nat.add_sub_cancel m 1).symm) := by
  have hk' : k < m + 1 - 1 := by omega
  rw [sigmaNat_eq_sigma hk', burauMat_sigma]
  ext r c
  simp [burauGenMat, genMatFin, Fin.ext_iff]

private lemma genMatFin_mul_descSweepMat {m l : ℕ} (v : R) (hl : l < m) :
    genMatFin m l v * descSweepMat m l v = descSweepMat m (l + 1) v := by
  ext r c
  rw [Matrix.mul_apply]
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [Finset.sum_eq_single c]
    · simp only [genMatFin, Matrix.of_apply, descSweepMat_zero, ↓reduceIte, mul_one, zero_add]
      by_cases hr0 : (r : ℕ) = 0
      · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0,
          descSweepMat_of_eq (Nat.succ_ne_zero 0) v (r := ⟨0, by omega⟩) rfl]
        by_cases hc0 : (c : ℕ) = 0
        · simp [hc0]
        · by_cases hc1 : (c : ℕ) = 1
          · simp [hc1]
          · simp [hc0, hc1, show 1 ≠ (c : ℕ) by omega]
      · simp only [hr0, ↓reduceIte,
          descSweepMat_of_gt (Nat.succ_ne_zero 0) v (r := r) (by omega)]
    · intro k _ hk
      simp [descSweepMat_zero, hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hl1_ne : l + 1 ≠ 0 := Nat.succ_ne_zero l
    by_cases hr_lt : (r : ℕ) + 1 < l
    · rw [Finset.sum_eq_single r]
      · have hrl : (r : ℕ) ≠ l := by omega
        simp only [genMatFin, Matrix.of_apply, hrl, ↓reduceIte, one_mul,
          descSweepMat_of_lt hl0 v hr_lt, descSweepMat_of_lt hl1_ne v (r := r) (by omega)]
      · intro k _ hk
        have hrl : (r : ℕ) ≠ l := by omega
        simp [genMatFin, hrl, hk.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · by_cases hr_eq : (r : ℕ) + 1 = l
      · rw [Finset.sum_eq_single r]
        · have hrl : (r : ℕ) ≠ l := by omega
          simp only [genMatFin, Matrix.of_apply, hrl, ↓reduceIte, one_mul,
            descSweepMat_of_eq hl0 v hr_eq, descSweepMat_of_lt hl1_ne v (r := r) (by omega)]
          rw [show (r : ℕ) + 2 = (r : ℕ) + 1 + 1 by omega, hr_eq]
        · intro k _ hk
          have hrl : (r : ℕ) ≠ l := by omega
          simp [genMatFin, hrl, hk.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · by_cases hr_l : (r : ℕ) = l
        · have hsum : (∑ k : Fin m, genMatFin m l v r k * descSweepMat m l v k c) =
              ∑ k : Fin m,
                ((if (k : ℕ) = l - 1 then (-v) * descSweepMat m l v k c else 0) +
                (if (k : ℕ) = l then (-(v ^ 2)) * descSweepMat m l v k c else 0) +
                (if (k : ℕ) = l + 1 then (-v) * descSweepMat m l v k c else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            simp only [genMatFin, Matrix.of_apply, hr_l, ↓reduceIte]
            by_cases hkl : (k : ℕ) = l
            · rw [ite_eq_left hkl, ite_eq_right (show (k : ℕ) ≠ l - 1 by omega), ite_eq_left hkl,
                ite_eq_right (show (k : ℕ) ≠ l + 1 by omega)]
              ring
            · by_cases hkprev : (k : ℕ) = l - 1
              · rw [ite_eq_right hkl,
                  ite_eq_left (Or.inr (show (k : ℕ) + 1 = l by omega)),
                  ite_eq_left hkprev, ite_eq_right hkl,
                  ite_eq_right (show (k : ℕ) ≠ l + 1 by omega)]
                ring
              · by_cases hksucc : (k : ℕ) = l + 1
                · rw [ite_eq_right hkl,
                    ite_eq_left (Or.inl hksucc.symm),
                    ite_eq_right hkprev, ite_eq_right hkl, ite_eq_left hksucc]
                  ring
                · rw [ite_eq_right hkl,
                    ite_eq_right (show ¬ (l + 1 = (k : ℕ) ∨ (k : ℕ) + 1 = l) by omega),
                    ite_eq_right hkprev, ite_eq_right hkl, ite_eq_right hksucc]
                  ring
          rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          let k1 : Fin m := ⟨l - 1, by omega⟩
          let k2 : Fin m := ⟨l, hl⟩
          have hs1 : (∑ k : Fin m, if (k : ℕ) = l - 1 then (-v) * descSweepMat m l v k c else 0) =
              (-v) * descSweepMat m l v k1 c := by
            rw [Finset.sum_eq_single k1]
            · simp [k1]
            · intro k _ hk
              have hk' : (k : ℕ) ≠ l - 1 := fun h ↦ hk (Fin.ext h)
              simp [hk']
            · intro h
              exact absurd (Finset.mem_univ _) h
          have hs2 : (∑ k : Fin m, if (k : ℕ) = l then (-(v ^ 2)) * descSweepMat m l v k c else 0) =
              (-(v ^ 2)) * descSweepMat m l v k2 c := by
            rw [Finset.sum_eq_single k2]
            · simp [k2]
            · intro k _ hk
              have hk' : (k : ℕ) ≠ l := fun h ↦ hk (Fin.ext h)
              simp [hk']
            · intro h
              exact absurd (Finset.mem_univ _) h
          have hs3 : (∑ k : Fin m, if (k : ℕ) = l + 1 then (-v) * descSweepMat m l v k c else 0) =
              if (c : ℕ) = l + 1 then -v else 0 := by
            by_cases hlm : l + 1 < m
            · let k3 : Fin m := ⟨l + 1, hlm⟩
              rw [Finset.sum_eq_single k3]
              · simp only [k3, ↓reduceIte, descSweepMat_of_gt hl0 v (r := k3) (by simp [k3]),
                  mul_ite, mul_one, mul_zero]
                by_cases hkc : k3 = c
                · have hkc' : (c : ℕ) = l + 1 := by simpa [k3] using congrArg Fin.val hkc.symm
                  rw [ite_eq_left hkc, ite_eq_left hkc']
                · have hkc' : (c : ℕ) ≠ l + 1 := fun h ↦ hkc (Fin.ext (by simp [k3, h]))
                  rw [ite_eq_right hkc, ite_eq_right hkc']
              · intro k _ hk
                have hk' : (k : ℕ) ≠ l + 1 := fun h ↦ hk (Fin.ext h)
                simp [hk']
              · intro h
                exact absurd (Finset.mem_univ _) h
            · have hc_ne : (c : ℕ) ≠ l + 1 := by
                have := c.isLt; omega
              simp only [hc_ne, ↓reduceIte]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              have hk_ne : (k : ℕ) ≠ l + 1 := by
                have := k.isLt; omega
              simp [hk_ne]
          rw [hs1, hs2, hs3, descSweepMat_of_eq hl0 v (r := k1) (by simp [k1]; omega),
            descSweepMat_of_gt hl0 v (r := k2) (by simp [k2]),
            descSweepMat_of_eq hl1_ne v (r := r) (by omega)]
          dsimp only [k2]
          clear k1 hs1 hs2 hs3 hsum
          by_cases hc0 : (c : ℕ) = 0
          · have hk2c : (⟨l, hl⟩ : Fin m) ≠ c := fun h ↦
              hl0 ((congrArg Fin.val h).trans hc0)
            simp only [hc0, hk2c, show (0 : ℕ) ≠ l + 1 by omega, ↓reduceIte]
            rw [pow_succ (-1 : R) l, pow_succ v (l + 1)]
            ring
          · by_cases hcl : (c : ℕ) = l
            · have hk2c : (⟨l, hl⟩ : Fin m) = c := Fin.ext (by simp [hcl])
              simp only [hcl, hk2c, show (l : ℕ) ≠ 0 by omega,
                show l ≠ l + 1 by omega, ↓reduceIte]
              ring
            · by_cases hcsucc : (c : ℕ) = l + 1
              · have hk2c : (⟨l, hl⟩ : Fin m) ≠ c := fun h ↦
                  (show l ≠ l + 1 by omega) ((congrArg Fin.val h).trans hcsucc)
                simp only [hk2c, hcsucc, show l + 1 ≠ 0 by omega,
                  show l + 1 ≠ l by omega, ↓reduceIte]
                ring
              · have hk2c : (⟨l, hl⟩ : Fin m) ≠ c := fun h ↦
                  hcl ((congrArg Fin.val h).symm)
                simp only [hc0, hcl, hk2c, hcsucc, ↓reduceIte]
                ring
        · rw [Finset.sum_eq_single r]
          · simp only [genMatFin, Matrix.of_apply, hr_l, ↓reduceIte, one_mul,
              descSweepMat_of_gt hl0 v (r := r) (by omega),
              descSweepMat_of_gt hl1_ne v (r := r) (by omega)]
          · intro k _ hk
            simp [genMatFin, hr_l, hk.symm]
          · intro h
            exact absurd (Finset.mem_univ _) h

private lemma reindex_mul_reindex {m : ℕ} (e : Fin m ≃ Fin (m + 1 - 1))
    (A B : Matrix (Fin m) (Fin m) R) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k ↦ A (e.symm r) k * B k (e.symm c)

private lemma burauMat_descSweep {m l : ℕ} (v : Rˣ) (hl : l ≤ m) :
    burauMat (m + 1) v (descSweep (m + 1) 0 l) =
      (descSweepMat m l (v : R)).reindex (finCongr (Nat.add_sub_cancel m 1).symm)
        (finCongr (Nat.add_sub_cancel m 1).symm) := by
  induction l with
  | zero =>
    ext r c
    simp [descSweep_zero, descSweepMat_zero, Matrix.one_apply, Fin.ext_iff]
  | succ l ih =>
    rw [descSweep_succ, zero_add, burauMat_mul, burauMat_sigmaNat_of_lt v (by omega),
      ih (by omega), reindex_mul_reindex, genMatFin_mul_descSweepMat (v : R) (by omega)]

private def partialHalfTwistMat (m k : ℕ) (v : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦
    if (r : ℕ) + 1 < k then
      if (c : ℕ) + 1 < k then
        if (r : ℕ) + (c : ℕ) + 2 = k then (-1 : R) ^ (k + 1) * v ^ k else 0
      else if (c : ℕ) + 1 = k then (-(v : R)) ^ (k - 1 - (r : ℕ))
      else 0
    else if r = c then 1 else 0

private lemma partialHalfTwistMat_of_lt {m k : ℕ} (v : R) {r : Fin m} (hr : (r : ℕ) + 1 < k)
    (c : Fin m) :
    partialHalfTwistMat m k v r c =
      if (c : ℕ) + 1 < k then
        if (r : ℕ) + (c : ℕ) + 2 = k then (-1 : R) ^ (k + 1) * v ^ k else 0
      else if (c : ℕ) + 1 = k then (-(v : R)) ^ (k - 1 - (r : ℕ))
      else 0 := by
  simp [partialHalfTwistMat, hr]

private lemma partialHalfTwistMat_of_ge {m k : ℕ} (v : R) {r : Fin m} (hr : k ≤ (r : ℕ) + 1)
    (c : Fin m) :
    partialHalfTwistMat m k v r c = if r = c then 1 else 0 := by
  have hnot : ¬ ((r : ℕ) + 1 < k) := by omega
  simp [partialHalfTwistMat, hnot]

private lemma partialHalfTwistMat_mul_descSweepMat {m k : ℕ} (v : R) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    partialHalfTwistMat m k v * descSweepMat m k v = partialHalfTwistMat m (k + 1) v := by
  ext r c
  rw [Matrix.mul_apply]
  rcases eq_or_ne k 1 with rfl | hk_ne1
  · rw [Finset.sum_eq_single r]
    · rw [partialHalfTwistMat_of_ge v (by omega)]
      by_cases hr0 : (r : ℕ) = 0
      · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0,
          descSweepMat_of_eq (Nat.succ_ne_zero 0) v (r := ⟨0, by omega⟩) rfl,
          partialHalfTwistMat_of_lt v (by simp)]
        by_cases hc0 : (c : ℕ) = 0
        · simp [hc0]; ring
        · by_cases hc1 : (c : ℕ) = 1
          · simp [hc1]
          · simp [hc0, hc1, show (c : ℕ) + 1 ≠ 2 by omega]
      · rw [descSweepMat_of_gt (Nat.succ_ne_zero 0) v (r := r) (by omega),
          partialHalfTwistMat_of_ge v (by omega)]
        by_cases hrc : r = c <;> simp [hrc]
    · intro j _ hj
      rw [partialHalfTwistMat_of_ge v (by omega)]
      simp [hj.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hk0 : k ≠ 0 := by omega
    have hk2 : 2 ≤ k := by omega
    by_cases hr_lt : (r : ℕ) + 1 < k
    · have hrev_lt : k - 2 - (r : ℕ) < m := by omega
      let j1 : Fin m := ⟨k - 2 - (r : ℕ), hrev_lt⟩
      let j2 : Fin m := ⟨k - 1, by omega⟩
      have hj12 : j1 ≠ j2 := by
        simp only [ne_eq, Fin.ext_iff, j1, j2]
        omega
      have hsum : (∑ j : Fin m, partialHalfTwistMat m k v r j * descSweepMat m k v j c) =
          partialHalfTwistMat m k v r j1 * descSweepMat m k v j1 c +
            partialHalfTwistMat m k v r j2 * descSweepMat m k v j2 c := by
        refine Finset.sum_eq_add j1 j2 hj12 ?_ ?_ ?_
        · intro j _ h12
          rcases h12 with ⟨h1, h2⟩
          have h1' : (j : ℕ) ≠ k - 2 - (r : ℕ) := fun h ↦ h1 (Fin.ext h)
          have h2' : (j : ℕ) ≠ k - 1 := fun h ↦ h2 (Fin.ext h)
          rw [partialHalfTwistMat_of_lt v hr_lt]
          have hc1 : ¬ ((j : ℕ) + 1 < k ∧ (r : ℕ) + (j : ℕ) + 2 = k) := by
            rintro ⟨_, h⟩; omega
          have hc2 : (j : ℕ) + 1 ≠ k := by omega
          split_ifs <;> simp_all
        · intro h
          exact absurd (Finset.mem_univ _) h
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hp1 : partialHalfTwistMat m k v r j1 = (-1 : R) ^ (k + 1) * v ^ k := by
        rw [partialHalfTwistMat_of_lt v hr_lt]
        have ha : (j1 : ℕ) + 1 < k := by simp [j1]; omega
        have hb : (r : ℕ) + (j1 : ℕ) + 2 = k := by simp [j1]; omega
        simp [ha, hb]
      have hp2 : partialHalfTwistMat m k v r j2 = (-v) ^ (k - 1 - (r : ℕ)) := by
        rw [partialHalfTwistMat_of_lt v hr_lt]
        have hb : (j2 : ℕ) + 1 = k := by simp [j2]; omega
        simp [hb]
      have hd1 : descSweepMat m k v j1 c =
          if (c : ℕ) = 0 then (-1 : R) ^ (k - 2 - (r : ℕ) + 1) * v ^ (k - 2 - (r : ℕ) + 2)
          else if (c : ℕ) = k - 2 - (r : ℕ) + 1 then -v
          else 0 := by
        rw [descSweepMat_of_lt hk0 v (by simp [j1]; omega)]
      have hd2 : descSweepMat m k v j2 c =
          if (c : ℕ) = 0 then (-1 : R) ^ k * v ^ (k + 1)
          else if (c : ℕ) = k then -v
          else 0 := by
        rw [descSweepMat_of_eq hk0 v (by simp [j2]; omega)]
      rw [hsum, hp1, hp2, hd1, hd2, partialHalfTwistMat_of_lt v (by omega)]
      clear j1 j2 hj12 hsum hp1 hp2 hd1 hd2
      by_cases hc0 : (c : ℕ) = 0
      · simp only [hc0, ↓reduceIte, show (0 : ℕ) + 1 < k + 1 by omega,
          show (r : ℕ) + 0 + 2 ≠ k + 1 by omega]
        have hpow_v : v ^ k * v ^ (k - 2 - (r : ℕ) + 2) = v ^ (k + 1) * v ^ (k - 1 - (r : ℕ)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hsign : (-1 : R) ^ (k + 1) * (-1 : R) ^ (k - 2 - (r : ℕ) + 1) +
            (-1 : R) ^ (k - 1 - (r : ℕ)) * (-1 : R) ^ k = 0 := by
          rw [← pow_add, ← pow_add]
          have he1 : k + 1 + (k - 2 - (r : ℕ) + 1) = (k - 1 - (r : ℕ) + k) + 1 := by omega
          rw [he1, pow_succ]
          ring
        calc (-1 : R) ^ (k + 1) * v ^ k *
                ((-1 : R) ^ (k - 2 - (r : ℕ) + 1) * v ^ (k - 2 - (r : ℕ) + 2)) +
              (-v) ^ (k - 1 - (r : ℕ)) * ((-1 : R) ^ k * v ^ (k + 1))
            = ((-1 : R) ^ (k + 1) * (-1 : R) ^ (k - 2 - (r : ℕ) + 1) +
                (-1 : R) ^ (k - 1 - (r : ℕ)) * (-1 : R) ^ k) *
                (v ^ (k + 1) * v ^ (k - 1 - (r : ℕ))) := by
              rw [neg_pow v]
              linear_combination (-1 : R) ^ (k + 1) * (-1 : R) ^ (k - 2 - (r : ℕ) + 1) * hpow_v
          _ = 0 := by rw [hsign, zero_mul]
      · by_cases hcrev : (c : ℕ) = k - 2 - (r : ℕ) + 1
        · simp only [hcrev, ↓reduceIte]
          by_cases hr0 : (r : ℕ) = 0
          · rw [hr0] at *
            obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
            have hd0 : d ≠ 0 := by omega
            have h1 : d + 1 - 2 - 0 + 1 = d := by omega
            have h2 : d + 1 - 1 - 0 = d := by omega
            have h4 : d + 1 + 1 - 1 - 0 = d + 1 := by omega
            simp only [h1, h2, h4]
            rw [ite_eq_right hd0, ite_eq_right hd0, ite_eq_right (show d ≠ d + 1 by omega),
              ite_eq_left (show d + 1 < d + 1 + 1 by omega),
              ite_eq_left (show 0 + d + 2 = d + 1 + 1 by omega)]
            rw [pow_succ (-1 : R) (d + 1 + 1), pow_succ v (d + 1)]
            ring
          · have hck0 : k - 2 - (r : ℕ) + 1 ≠ 0 := by omega
            have hck1 : k - 2 - (r : ℕ) + 1 + 1 < k + 1 := by omega
            have hck2 : (r : ℕ) + (k - 2 - (r : ℕ) + 1) + 2 = k + 1 := by omega
            have hne_k : k - 2 - (r : ℕ) + 1 ≠ k := by omega
            simp only [hck0, hck1, hck2, hne_k, ↓reduceIte]
            rw [pow_succ (-1 : R) (k + 1), pow_succ v k]
            ring
        · by_cases hck : (c : ℕ) = k
          · rw [hck]
            have hck1 : ¬ (k + 1 < k + 1) := by omega
            have hck3 : k + 1 - 1 - (r : ℕ) = (k - 1 - (r : ℕ)) + 1 := by omega
            have hne_rev : k ≠ k - 2 - (r : ℕ) + 1 := by omega
            simp only [hk0, hne_rev, hck1, hck3, ↓reduceIte, mul_zero, zero_add]
            exact (pow_succ (-v) (k - 1 - (r : ℕ))).symm
          · simp only [hc0, hcrev, hck, ↓reduceIte, mul_zero, add_zero]
            have hnot1 : ¬ ((c : ℕ) + 1 < k + 1 ∧ (r : ℕ) + (c : ℕ) + 2 = k + 1) := by
              rintro ⟨_, h⟩; omega
            have hnot2 : (c : ℕ) + 1 ≠ k + 1 := by omega
            split_ifs <;> simp_all
    · by_cases hr_eq : (r : ℕ) + 1 = k
      · rw [Finset.sum_eq_single r]
        · rw [partialHalfTwistMat_of_ge v (by omega), descSweepMat_of_eq hk0 v hr_eq,
            partialHalfTwistMat_of_lt v (by omega)]
          simp only [↓reduceIte, one_mul]
          by_cases hc0 : (c : ℕ) = 0
          · simp only [hc0, ↓reduceIte, show (0 : ℕ) + 1 < k + 1 by omega,
              show (r : ℕ) + 0 + 2 = k + 1 by omega]
            rw [pow_succ (-1 : R) (k + 1)]
            ring
          · by_cases hck : (c : ℕ) = k
            · have hck1 : ¬ (k + 1 < k + 1) := by omega
              have hck2 : k + 1 - 1 - (r : ℕ) = 1 := by omega
              simp only [hk0, hck, hck1, hck2, ↓reduceIte]
              exact (pow_one (-v)).symm
            · simp only [hc0, hck, ↓reduceIte]
              have hnot1 : ¬ ((c : ℕ) + 1 < k + 1 ∧ (r : ℕ) + (c : ℕ) + 2 = k + 1) := by
                rintro ⟨_, h⟩; omega
              have hnot2 : (c : ℕ) + 1 ≠ k + 1 := by omega
              split_ifs <;> simp_all
        · intro j _ hj
          rw [partialHalfTwistMat_of_ge v (by omega)]
          simp [hj.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single r]
        · rw [partialHalfTwistMat_of_ge v (by omega), descSweepMat_of_gt hk0 v (r := r) (by omega),
            partialHalfTwistMat_of_ge v (by omega)]
          simp only [↓reduceIte, one_mul]
        · intro j _ hj
          rw [partialHalfTwistMat_of_ge v (by omega)]
          simp [hj.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h

private lemma burauMat_partialHalfTwist {m k : ℕ} (v : Rˣ) (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    burauMat (m + 1) v (partialHalfTwist (m + 1) k) =
      (partialHalfTwistMat m k (v : R)).reindex (finCongr (Nat.add_sub_cancel m 1).symm)
        (finCongr (Nat.add_sub_cancel m 1).symm) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · ext r c
      simp [partialHalfTwistMat_of_ge, Matrix.one_apply, Fin.ext_iff]
    · rw [partialHalfTwist_succ, burauMat_mul, ih (by omega) (by omega),
        burauMat_descSweep v (by omega), reindex_mul_reindex,
        partialHalfTwistMat_mul_descSweepMat (v : R) (by omega) (by omega)]

/-- Equation: the reduced Burau matrix of the Garside half-twist
$\Delta_n \in B_n$ is $(-1)^{n+1} v^n J_{n-1}$, where $J_{n-1}$ is the anti-diagonal reversal
matrix. -/
theorem burauMat_halfTwist (n : ℕ) (v : Rˣ) :
    burauMat n v (halfTwist n) = antiDiagMat (n - 1) ((-1 : R) ^ (n + 1) * (v : R) ^ n) := by
  rcases n with _ | m
  · ext r
    exact Fin.elim0 r
  · rw [halfTwist_def, burauMat_partialHalfTwist v (by omega) le_rfl]
    ext r c
    let e := finCongr (Nat.add_sub_cancel m 1).symm
    have hr : ((e.symm r : Fin m) : ℕ) + 1 < m + 1 := by simp [e]
    have hc : ((e.symm c : Fin m) : ℕ) + 1 < m + 1 := by simp [e]
    have hr_lt : (r : ℕ) < m := by simp
    have hc_lt : (c : ℕ) < m := by simp
    change partialHalfTwistMat m (m + 1) (v : R) (e.symm r) (e.symm c) =
      antiDiagMat (m + 1 - 1) ((-1 : R) ^ (m + 1 + 1) * (v : R) ^ (m + 1)) r c
    rw [partialHalfTwistMat_of_lt (v : R) hr, ite_eq_left hc, antiDiagMat_apply]
    simp only [Fin.ext_iff, Fin.val_rev]
    have heq : ((e.symm r : Fin m) : ℕ) + ((e.symm c : Fin m) : ℕ) + 2 = m + 1 ↔
        (r : ℕ) = m + 1 - 1 - ((c : ℕ) + 1) := by
      simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
      omega
    simp only [heq]

end HalfTwistBurau

/-- Laurent-polynomial reduced Burau matrix of $\Delta_n \in B_n$. -/
theorem burauLaurentMat_halfTwist (R : Type*) [CommRing R] (n : ℕ) :
    burauLaurentMat R n (halfTwist n) =
      antiDiagMat (n - 1) (C ((-1 : R) ^ (n + 1)) * T (n : ℤ)) := by
  rw [burauLaurentMat, burauMat_halfTwist]
  ext r c
  simp [antiDiagMat_apply]

/-- Even powers $\Delta_n^{2k}$ act by the scalar Laurent monomial $v^{2nk} I_{n-1}$. -/
theorem burauLaurentMat_halfTwist_two_mul (R : Type*) [CommRing R] (n : ℕ) (k : ℤ) :
    burauLaurentMat R n (halfTwist n ^ (2 * k)) =
      (T (2 * (n : ℤ) * k) : LaurentPolynomial R) •
        (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R)) := by
  have h2 : burauLaurentMat R n (halfTwist n ^ (2 : ℤ)) =
      (T (2 * (n : ℤ)) : LaurentPolynomial R) •
        (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R)) := by
    rw [zpow_two, burauLaurentMat_mul, burauLaurentMat_halfTwist, antiDiagMat_mul_antiDiagMat]
    congr 1
    calc (C ((-1 : R) ^ (n + 1)) * T (n : ℤ)) * (C ((-1 : R) ^ (n + 1)) * T (n : ℤ))
        = C ((((-1 : R) ^ (n + 1)) ^ 2 : R)) * (T (n : ℤ) * T (n : ℤ)) := by
          rw [sq, map_mul]; ring
      _ = T (2 * (n : ℤ)) := by
          rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow, map_one, one_mul,
            ← T_add, two_mul]
  have hnat : ∀ m : ℕ, burauLaurentMat R n ((halfTwist n ^ (2 : ℤ)) ^ m) =
      (T (2 * (n : ℤ) * (m : ℤ)) : LaurentPolynomial R) •
        (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, burauLaurentMat_mul, ih, h2, smul_mul_smul_comm, mul_one, ← T_add]
      congr 1
  rw [_root_.zpow_mul]
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat m
  | negSucc m =>
    simp only [zpow_negSucc]
    have hinv : burauLaurentRep R n (((halfTwist n ^ (2 : ℤ)) ^ (m + 1))⁻¹) *
        burauLaurentRep R n ((halfTwist n ^ (2 : ℤ)) ^ (m + 1)) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have hmat_inv := congrArg Units.val hinv
    rw [Units.val_mul, Units.val_one] at hmat_inv
    change burauLaurentMat R n (((halfTwist n ^ (2 : ℤ)) ^ (m + 1))⁻¹) *
      burauLaurentMat R n ((halfTwist n ^ (2 : ℤ)) ^ (m + 1)) = 1 at hmat_inv
    rw [hnat (m + 1)] at hmat_inv
    calc burauLaurentMat R n (((halfTwist n ^ (2 : ℤ)) ^ (m + 1))⁻¹)
        = burauLaurentMat R n (((halfTwist n ^ (2 : ℤ)) ^ (m + 1))⁻¹) *
            ((T (2 * (n : ℤ) * ((m + 1 : ℕ) : ℤ)) : LaurentPolynomial R) •
              (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R)) *
            (T (2 * (n : ℤ) * Int.negSucc m) : LaurentPolynomial R) •
              (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R))) := by
          rw [smul_mul_smul_comm, mul_one, ← T_add]
          have hexp : 2 * (n : ℤ) * ((m + 1 : ℕ) : ℤ) + 2 * (n : ℤ) * Int.negSucc m = 0 := by
            rw [Int.negSucc_eq]; push_cast; ring
          rw [hexp, T_zero, one_smul, mul_one]
      _ = (burauLaurentMat R n (((halfTwist n ^ (2 : ℤ)) ^ (m + 1))⁻¹) *
            ((T (2 * (n : ℤ) * ((m + 1 : ℕ) : ℤ)) : LaurentPolynomial R) •
              (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R)))) *
            (T (2 * (n : ℤ) * Int.negSucc m) : LaurentPolynomial R) •
              (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R)) := by
          rw [← mul_assoc]
      _ = (T (2 * (n : ℤ) * Int.negSucc m) : LaurentPolynomial R) •
            (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R)) := by
          rw [hmat_inv, one_mul]

/-- Odd powers $\Delta_n^{2k+1}$ act by $(-1)^{n+1} v^{n(2k+1)} J_{n-1}$. -/
theorem burauLaurentMat_halfTwist_two_mul_add_one (R : Type*) [CommRing R] (n : ℕ) (k : ℤ) :
    burauLaurentMat R n (halfTwist n ^ (2 * k + 1)) =
      antiDiagMat (n - 1) (C ((-1 : R) ^ (n + 1)) * T ((n : ℤ) * (2 * k + 1))) := by
  rw [_root_.zpow_add, zpow_one, burauLaurentMat_mul, burauLaurentMat_halfTwist_two_mul,
    burauLaurentMat_halfTwist]
  refine Matrix.ext fun r c ↦ ?_
  simp only [Matrix.smul_apply, Matrix.one_apply, antiDiagMat_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · by_cases hrc : r = Fin.rev c
    · subst hrc
      simp only [↓reduceIte, mul_one]
      rw [mul_assoc, ← mul_assoc (T _), T_mul, mul_assoc, ← T_add]
      congr 2
      ring
    · simp only [hrc, ↓reduceIte, mul_zero]
  · intro j _ hj
    simp only [hj.symm, ↓reduceIte, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For $n \ge 2$ over a nontrivial ring $R$, $\pi_n(\Delta_n^d) = I_{n-1}$ if and only if
$d = 0$. -/
theorem burauLaurentMat_halfTwist_zpow_eq_one_iff (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    burauLaurentMat R n (halfTwist n ^ d) = 1 ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h0_lt : 0 < n - 1 := by omega
  let r0 : Fin (n - 1) := ⟨0, h0_lt⟩
  rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul] at h
    rw [burauLaurentMat_halfTwist_two_mul] at h
    have h00 := congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R) ↦
      M r0 r0) h
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
    have hdeg := congrArg LaurentPolynomial.degree h00
    simp only [degree_T, ← map_one C, degree_C (one_ne_zero : (1 : R) ≠ 0)] at hdeg
    have hdeg' := WithBot.coe_inj.mp hdeg
    have hn0 : (n : ℤ) ≠ 0 := by omega
    have hk0 : k = 0 := by
      rcases mul_eq_zero.mp hdeg' with h2n | hk
      · exfalso; omega
      · exact hk
    omega
  · rw [burauLaurentMat_halfTwist_two_mul_add_one] at h
    have h00 := congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R) ↦
      M r0 r0) h
    simp only [antiDiagMat_apply, Matrix.one_apply, ↓reduceIte] at h00
    split_ifs at h00 with hrev
    · have hrev' := congrArg Fin.val hrev
      simp only [r0, Fin.val_rev] at hrev'
      have hn2 : n = 2 := by omega
      subst hn2
      have hdeg := congrArg LaurentPolynomial.degree h00
      have hunit : ((-1 : R) ^ 3) ≠ 0 := by
        rw [show (-1 : R) ^ 3 = -1 by ring]
        exact neg_ne_zero.mpr one_ne_zero
      rw [degree_C_mul_T _ _ hunit, ← map_one C, degree_C (one_ne_zero : (1 : R) ≠ 0)] at hdeg
      have hdeg' := WithBot.coe_inj.mp hdeg
      omega
    · exact absurd h00.symm one_ne_zero

section LaurentProjlen

variable {R : Type*} [CommRing R]

/-- Lowest exponent (`val`) occurring in the support of a Laurent polynomial, taking values in
`WithTop ℤ` (`⊤` when `f = 0`). -/
def laurentVal (f : LaurentPolynomial R) : WithTop ℤ :=
  f.coeff.support.min

lemma laurentVal_def (f : LaurentPolynomial R) : laurentVal f = f.coeff.support.min := rfl

@[simp]
lemma laurentVal_zero : laurentVal (0 : LaurentPolynomial R) = ⊤ := rfl

lemma laurentVal_eq_top_iff {f : LaurentPolynomial R} : laurentVal f = ⊤ ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, laurentVal_zero]⟩
  ext n
  simp only [AddMonoidAlgebra.coeff_zero]
  have hemp : f.coeff.support = ∅ := Finset.min_eq_top.mp h
  exact Finsupp.notMem_support_iff.mp (by rw [hemp]; exact Finset.notMem_empty n)

@[simp]
lemma laurentVal_C_mul_T (n : ℤ) (a : R) (ha : a ≠ 0) :
    laurentVal (C a * T n) = n := by
  rw [laurentVal, support_coeff_C_mul_T_of_ne_zero ha n]
  exact Finset.min_singleton

@[simp]
lemma laurentVal_T [Nontrivial R] (n : ℤ) : laurentVal (T n : LaurentPolynomial R) = n := by
  rw [← one_mul (T n), ← map_one C]
  exact laurentVal_C_mul_T n 1 one_ne_zero

lemma laurentVal_le_degree {f : LaurentPolynomial R} (hf : f ≠ 0) :
    ∃ (v d : ℤ), laurentVal f = v ∧ f.degree = d ∧ v ≤ d := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hf (laurentVal_eq_top_iff.mp (Finset.min_eq_top.mpr hemp))
  rcases hne with ⟨k, hk⟩
  have hmin : f.coeff.support.min ≤ (k : WithTop ℤ) := Finset.min_le hk
  have hmax : (k : WithBot ℤ) ≤ f.coeff.support.max := Finset.le_max hk
  cases h1 : laurentVal f with
  | top =>
    change f.coeff.support.min = ⊤ at h1
    rw [h1] at hmin
    exact absurd hmin (by simp)
  | coe v =>
    cases h2 : f.degree with
    | bot =>
      change f.coeff.support.max = ⊥ at h2
      rw [h2] at hmax
      exact absurd hmax (by simp)
    | coe d =>
      change f.coeff.support.min = (v : WithTop ℤ) at h1
      change f.coeff.support.max = (d : WithBot ℤ) at h2
      rw [h1] at hmin
      rw [h2] at hmax
      exact ⟨v, d, rfl, rfl, (WithTop.coe_le_coe.mp hmin).trans (WithBot.coe_le_coe.mp hmax)⟩

private lemma finset_max_map_addRight (s : Finset ℤ) (k : ℤ) :
    (s.map (addRightEmbedding k)).max = s.max + (k : WithBot ℤ) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_max_image s id hne
    have hs_max : s.max = (m : WithBot ℤ) := by
      apply le_antisymm
      · exact Finset.max_le fun x hx ↦ WithBot.coe_le_coe.mpr (hm_eq x hx)
      · exact Finset.le_max hm_mem
    rw [hs_max]
    apply le_antisymm
    · rw [Finset.max_le_iff]
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      dsimp only [addRightEmbedding, Function.Embedding.coeFn_mk, id_eq] at hm_eq ⊢
      exact WithBot.coe_le_coe.mpr (add_le_add_left (hm_eq x hx) k)
    · exact Finset.le_max (Finset.mem_map.mpr ⟨m, hm_mem, rfl⟩)

private lemma finset_min_map_addRight (s : Finset ℤ) (k : ℤ) :
    (s.map (addRightEmbedding k)).min = s.min + (k : WithTop ℤ) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_min_image s id hne
    have hs_min : s.min = (m : WithTop ℤ) := by
      apply le_antisymm
      · exact Finset.min_le hm_mem
      · exact Finset.le_min fun x hx ↦ WithTop.coe_le_coe.mpr (hm_eq x hx)
    rw [hs_min]
    apply le_antisymm
    · exact Finset.min_le (Finset.mem_map.mpr ⟨m, hm_mem, rfl⟩)
    · rw [Finset.le_min_iff]
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      dsimp only [addRightEmbedding, Function.Embedding.coeFn_mk, id_eq] at hm_eq ⊢
      exact WithTop.coe_le_coe.mpr (add_le_add_left (hm_eq x hx) k)

private lemma coeff_mul_T_add (f : LaurentPolynomial R) (k n : ℤ) :
    (f * T k).coeff (n + k) = f.coeff n := by
  have hT : (T k : LaurentPolynomial R) = AddMonoidAlgebra.single k 1 := rfl
  rw [hT]
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    change ((p + q) * AddMonoidAlgebra.single k 1).coeff (n + k) = (p + q).coeff n
    simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
  | C_mul_T m a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single, mul_one]
    change (Finsupp.single (m + k) a) (n + k) = (Finsupp.single m a) n
    rw [Finsupp.single_apply, Finsupp.single_apply]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hmn' : m + k ≠ n + k := by omega
      simp [hmn, hmn']

lemma degree_mul_T (f : LaurentPolynomial R) (k : ℤ) :
    (f * T k).degree = f.degree + (k : WithBot ℤ) := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hsupp : (f * T k).coeff.support = f.coeff.support.map (addRightEmbedding k) := by
      ext m
      simp only [Finsupp.mem_support_iff, Finset.mem_map, addRightEmbedding_apply]
      refine ⟨fun hm ↦ ⟨m - k, ?_, sub_add_cancel m k⟩, ?_⟩
      · rw [← coeff_mul_T_add f k (m - k), sub_add_cancel]; exact hm
      · rintro ⟨n, hn, rfl⟩; rw [coeff_mul_T_add]; exact hn
    rw [LaurentPolynomial.degree, hsupp, finset_max_map_addRight]
    rfl

lemma laurentVal_mul_T (f : LaurentPolynomial R) (k : ℤ) :
    laurentVal (f * T k) = laurentVal f + (k : WithTop ℤ) := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hsupp : (f * T k).coeff.support = f.coeff.support.map (addRightEmbedding k) := by
      ext m
      simp only [Finsupp.mem_support_iff, Finset.mem_map, addRightEmbedding_apply]
      refine ⟨fun hm ↦ ⟨m - k, ?_, sub_add_cancel m k⟩, ?_⟩
      · rw [← coeff_mul_T_add f k (m - k), sub_add_cancel]; exact hm
      · rintro ⟨n, hn, rfl⟩; rw [coeff_mul_T_add]; exact hn
    rw [laurentVal, hsupp, finset_min_map_addRight]
    rfl

lemma degree_C_unit_mul {u : Rˣ} (f : LaurentPolynomial R) :
    (C (u : R) * f).degree = f.degree := by
  have hsupp : (C (u : R) * f).coeff.support = f.coeff.support := by
    ext m
    simp only [Finsupp.mem_support_iff, ne_eq]
    have hcoeff : (C (u : R) * f).coeff m = (u : R) * f.coeff m := by
      rw [← smul_eq_C_mul]
      rfl
    rw [hcoeff]
    exact ⟨fun h hm ↦ h (by rw [hm, mul_zero]),
      fun hm h ↦ hm (u.mul_right_eq_zero.mp h)⟩
  rw [LaurentPolynomial.degree, LaurentPolynomial.degree, hsupp]

lemma laurentVal_C_unit_mul {u : Rˣ} (f : LaurentPolynomial R) :
    laurentVal (C (u : R) * f) = laurentVal f := by
  have hsupp : (C (u : R) * f).coeff.support = f.coeff.support := by
    ext m
    simp only [Finsupp.mem_support_iff, ne_eq]
    have hcoeff : (C (u : R) * f).coeff m = (u : R) * f.coeff m := by
      rw [← smul_eq_C_mul]
      rfl
    rw [hcoeff]
    exact ⟨fun h hm ↦ h (by rw [hm, mul_zero]),
      fun hm h ↦ hm (u.mul_right_eq_zero.mp h)⟩
  rw [laurentVal, laurentVal, hsupp]

/-- Maximum degree across all entries of a Laurent-polynomial matrix in `WithBot ℤ`. -/
def matrixDegWithBot {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) : WithBot ℤ :=
  Finset.univ.sup fun p : α × β ↦ (A p.1 p.2).degree

lemma matrixDegWithBot_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) :
    matrixDegWithBot A = Finset.univ.sup fun p : α × β ↦ (A p.1 p.2).degree := rfl

/-- Minimum valuation across all entries of a Laurent-polynomial matrix in `WithTop ℤ`. -/
def matrixValWithTop {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) : WithTop ℤ :=
  Finset.univ.inf fun p : α × β ↦ laurentVal (A p.1 p.2)

lemma matrixValWithTop_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) :
    matrixValWithTop A = Finset.univ.inf fun p : α × β ↦ laurentVal (A p.1 p.2) := rfl

/-- Highest exponent $\deg(A)$ occurring in a Laurent-polynomial matrix (defaulting to `0` on
`0`). -/
def matrixDeg {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) : ℤ :=
  (matrixDegWithBot A).unbotD 0

lemma matrixDeg_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) :
    matrixDeg A = (matrixDegWithBot A).unbotD 0 := rfl

/-- Lowest exponent $\mathrm{val}(A)$ occurring in a Laurent-polynomial matrix (defaulting to `0`
on `0`). -/
def matrixVal {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) : ℤ :=
  (matrixValWithTop A).untopD 0

lemma matrixVal_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) :
    matrixVal A = (matrixValWithTop A).untopD 0 := rfl

/-- Projective length $\mathsf{projlen}(A) = \deg(A) - \mathrm{val}(A)$ of a
matrix over Laurent polynomials. -/
def projlen {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) : ℕ :=
  (matrixDeg A - matrixVal A).toNat

lemma projlen_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) :
    projlen A = (matrixDeg A - matrixVal A).toNat := rfl

lemma matrixDegWithBot_eq_bot_iff {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) :
    matrixDegWithBot A = ⊥ ↔ A = 0 := by
  rw [matrixDegWithBot, Finset.sup_eq_bot_iff]
  refine ⟨fun h ↦ ?_, fun h p _ ↦ by rw [h]; simp⟩
  refine Matrix.ext fun i j ↦ ?_
  exact degree_eq_bot_iff.mp (h (i, j) (Finset.mem_univ _))

lemma matrixValWithTop_eq_top_iff {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) :
    matrixValWithTop A = ⊤ ↔ A = 0 := by
  rw [matrixValWithTop, Finset.inf_eq_top_iff]
  refine ⟨fun h ↦ ?_, fun h p _ ↦ by rw [h]; simp⟩
  refine Matrix.ext fun i j ↦ ?_
  exact laurentVal_eq_top_iff.mp (h (i, j) (Finset.mem_univ _))

@[simp]
lemma projlen_zero {α β : Type*} [Fintype α] [Fintype β] :
    projlen (0 : Matrix α β (LaurentPolynomial R)) = 0 := by
  simp [projlen, matrixDeg, matrixVal, matrixDegWithBot, matrixValWithTop]

lemma matrixVal_le_matrixDeg {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β (LaurentPolynomial R)} (hA : A ≠ 0) :
    matrixVal A ≤ matrixDeg A ∧
      matrixDegWithBot A = (matrixDeg A : WithBot ℤ) ∧
      matrixValWithTop A = (matrixVal A : WithTop ℤ) := by
  have hex : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun i j ↦ h i j)
  rcases hex with ⟨i, j, hij⟩
  rcases laurentVal_le_degree hij with ⟨v0, d0, hv0, hd0, hle0⟩
  have hdbot : matrixDegWithBot A ≠ ⊥ := fun h ↦ hA ((matrixDegWithBot_eq_bot_iff A).mp h)
  have hvtop : matrixValWithTop A ≠ ⊤ := fun h ↦ hA ((matrixValWithTop_eq_top_iff A).mp h)
  cases hd : matrixDegWithBot A with
  | bot => exact absurd hd hdbot
  | coe d =>
    cases hv : matrixValWithTop A with
    | top => exact absurd hv hvtop
    | coe v =>
      have hdeg_eq : matrixDeg A = d := by simp [matrixDeg, hd]
      have hval_eq : matrixVal A = v := by simp [matrixVal, hv]
      have hd_ge : (d0 : WithBot ℤ) ≤ (d : WithBot ℤ) := by
        rw [← hd0, ← hd, matrixDegWithBot]
        exact Finset.le_sup (f := fun p : α × β ↦ (A p.1 p.2).degree) (Finset.mem_univ (i, j))
      have hv_le : (v : WithTop ℤ) ≤ (v0 : WithTop ℤ) := by
        rw [← hv0, ← hv, matrixValWithTop]
        exact Finset.inf_le (f := fun p : α × β ↦ laurentVal (A p.1 p.2)) (Finset.mem_univ (i, j))
      rw [hdeg_eq, hval_eq]
      exact ⟨(WithTop.coe_le_coe.mp hv_le).trans (hle0.trans (WithBot.coe_le_coe.mp hd_ge)),
        rfl, rfl⟩

lemma coe_projlen {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β (LaurentPolynomial R)} (hA : A ≠ 0) :
    (projlen A : ℤ) = matrixDeg A - matrixVal A := by
  have hle := (matrixVal_le_matrixDeg hA).1
  rw [projlen, Int.toNat_of_nonneg (by omega)]

@[simp]
lemma projlen_one_eq_zero {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Nontrivial R] :
    projlen (1 : Matrix α α (LaurentPolynomial R)) = 0 := by
  have hd : matrixDegWithBot (1 : Matrix α α (LaurentPolynomial R)) = (0 : ℤ) := by
    apply le_antisymm
    · rw [matrixDegWithBot, Finset.sup_le_iff]
      intro p _
      simp only [Matrix.one_apply]
      split_ifs
      · rw [← map_one C]; exact (degree_C (one_ne_zero : (1 : R) ≠ 0)).le
      · simp
    · rcases ‹Nonempty α› with ⟨a⟩
      calc ((0 : ℤ) : WithBot ℤ) = ((1 : Matrix α α (LaurentPolynomial R)) a a).degree := by
            simp only [Matrix.one_apply, ↓reduceIte, ← map_one C]
            exact (degree_C (one_ne_zero : (1 : R) ≠ 0)).symm
        _ ≤ matrixDegWithBot 1 :=
            Finset.le_sup
              (f := fun p : α × α ↦ ((1 : Matrix α α (LaurentPolynomial R)) p.1 p.2).degree)
              (Finset.mem_univ (a, a))
  have hv : matrixValWithTop (1 : Matrix α α (LaurentPolynomial R)) = (0 : ℤ) := by
    apply le_antisymm
    · rcases ‹Nonempty α› with ⟨a⟩
      calc matrixValWithTop (1 : Matrix α α (LaurentPolynomial R))
          ≤ laurentVal ((1 : Matrix α α (LaurentPolynomial R)) a a) :=
            Finset.inf_le
              (f := fun p : α × α ↦ laurentVal ((1 : Matrix α α (LaurentPolynomial R)) p.1 p.2))
              (Finset.mem_univ (a, a))
        _ = (0 : ℤ) := by
            simp only [Matrix.one_apply, ↓reduceIte, ← T_zero, laurentVal_T]
    · rw [matrixValWithTop, Finset.le_inf_iff]
      intro p _
      simp only [Matrix.one_apply]
      split_ifs
      · rw [← T_zero, laurentVal_T]
      · simp
  simp [projlen, matrixDeg, matrixVal, hd, hv]

/-- Scaling all entries of a Laurent-polynomial matrix by `C (u : R) * T k` (`u : Rˣ`, `k : ℤ`)
shifts both `matrixDeg` and `matrixVal` by `k` and leaves `projlen` invariant. -/
theorem projlen_map_C_unit_mul_T {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (LaurentPolynomial R)) (u : Rˣ) (k : ℤ) :
    projlen (A.map fun f ↦ C (u : R) * T k * f) = projlen A := by
  by_cases hA : A = 0
  · subst hA
    have h0 : (0 : Matrix α β (LaurentPolynomial R)).map (fun f ↦ C (u : R) * T k * f) = 0 := by
      ext i j; simp
    rw [h0]
  · rcases matrixVal_le_matrixDeg hA with ⟨_, hdA, hvA⟩
    have hex : ∃ p : α × β, A p.1 p.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hA (Matrix.ext fun i j ↦ h (i, j))
    rcases hex with ⟨p_ne, _⟩
    have huniv : (Finset.univ : Finset (α × β)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨p_ne⟩
    let g : LaurentPolynomial R → LaurentPolynomial R := fun f ↦ C (u : R) * T k * f
    have hd_map : matrixDegWithBot (A.map g) =
        ((matrixDeg A + k : ℤ) : WithBot ℤ) := by
      apply le_antisymm
      · rw [matrixDegWithBot, Finset.sup_le_iff]
        intro p _
        simp only [Matrix.map_apply, g]
        have hstep : C (u : R) * T k * A p.1 p.2 = C (u : R) * (A p.1 p.2 * T k) := by
          rw [mul_assoc, T_mul]
        rw [hstep, degree_C_unit_mul, degree_mul_T]
        have hle : (A p.1 p.2).degree ≤ (matrixDeg A : WithBot ℤ) := by
          rw [← hdA, matrixDegWithBot]
          exact Finset.le_sup (f := fun q : α × β ↦ (A q.1 q.2).degree) (Finset.mem_univ p)
        exact add_le_add_left hle (k : WithBot ℤ)
      · rw [matrixDegWithBot]
        rcases Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (α × β)))
          (f := fun q : α × β ↦ (A q.1 q.2).degree) huniv with ⟨p0, _, hp0⟩
        have hp0' : (A p0.1 p0.2).degree = (matrixDeg A : WithBot ℤ) := by
          rw [← hdA, matrixDegWithBot, hp0]
        calc ((matrixDeg A + k : ℤ) : WithBot ℤ)
            = (A p0.1 p0.2).degree + (k : WithBot ℤ) := by rw [hp0']; rfl
          _ = (g (A p0.1 p0.2)).degree := by
            have hstep : g (A p0.1 p0.2) = C (u : R) * (A p0.1 p0.2 * T k) := by
              dsimp only [g]; rw [mul_assoc, T_mul]
            rw [hstep, degree_C_unit_mul, degree_mul_T]
          _ = (A.map g p0.1 p0.2).degree := rfl
          _ ≤ Finset.univ.sup (fun p : α × β ↦ (A.map g p.1 p.2).degree) :=
            Finset.le_sup (f := fun p : α × β ↦ (A.map g p.1 p.2).degree) (Finset.mem_univ p0)
    have hv_map : matrixValWithTop (A.map g) =
        ((matrixVal A + k : ℤ) : WithTop ℤ) := by
      apply le_antisymm
      · rw [matrixValWithTop]
        rcases Finset.exists_mem_eq_inf (s := (Finset.univ : Finset (α × β)))
          (f := fun q : α × β ↦ laurentVal (A q.1 q.2)) huniv with ⟨p0, _, hp0⟩
        have hp0' : laurentVal (A p0.1 p0.2) = (matrixVal A : WithTop ℤ) := by
          rw [← hvA, matrixValWithTop, hp0]
        calc Finset.univ.inf (fun p : α × β ↦ laurentVal (A.map g p.1 p.2))
            ≤ laurentVal (A.map g p0.1 p0.2) :=
              Finset.inf_le (f := fun p : α × β ↦ laurentVal (A.map g p.1 p.2))
                (Finset.mem_univ p0)
          _ = laurentVal (g (A p0.1 p0.2)) := rfl
          _ = laurentVal (A p0.1 p0.2) + (k : WithTop ℤ) := by
              have hstep : g (A p0.1 p0.2) = C (u : R) * (A p0.1 p0.2 * T k) := by
                dsimp only [g]; rw [mul_assoc, T_mul]
              rw [hstep, laurentVal_C_unit_mul, laurentVal_mul_T]
          _ = ((matrixVal A + k : ℤ) : WithTop ℤ) := by rw [hp0']; rfl
      · rw [matrixValWithTop, Finset.le_inf_iff]
        intro p _
        simp only [Matrix.map_apply, g]
        have hstep : C (u : R) * T k * A p.1 p.2 = C (u : R) * (A p.1 p.2 * T k) := by
          rw [mul_assoc, T_mul]
        rw [hstep, laurentVal_C_unit_mul, laurentVal_mul_T]
        have hge : (matrixVal A : WithTop ℤ) ≤ laurentVal (A p.1 p.2) := by
          rw [← hvA, matrixValWithTop]
          exact Finset.inf_le (f := fun q : α × β ↦ laurentVal (A q.1 q.2)) (Finset.mem_univ p)
        exact add_le_add_left hge (k : WithTop ℤ)
    have hdeg_eq : matrixDeg (A.map g) = matrixDeg A + k := by
      rw [matrixDeg, hd_map]; rfl
    have hval_eq : matrixVal (A.map g) = matrixVal A + k := by
      rw [matrixVal, hv_map]; rfl
    change projlen (A.map g) = projlen A
    simp [projlen, hdeg_eq, hval_eq]

lemma projlen_reindex_left {m p : ℕ} (e : Fin m ≃ Fin m)
    (A : Matrix (Fin m) (Fin p) (LaurentPolynomial R)) :
    projlen (Matrix.of fun r c ↦ A (e r) c) = projlen A := by
  have hsup : matrixDegWithBot (Matrix.of fun r c ↦ A (e r) c) = matrixDegWithBot A := by
    simp only [matrixDegWithBot, Matrix.of_apply]
    refine le_antisymm (Finset.sup_le fun q _ ↦ ?_) (Finset.sup_le fun q _ ↦ ?_)
    · exact Finset.le_sup (f := fun r : Fin m × Fin p ↦ (A r.1 r.2).degree)
        (Finset.mem_univ (e q.1, q.2))
    · have h := Finset.le_sup (f := fun r : Fin m × Fin p ↦ (A (e r.1) r.2).degree)
        (Finset.mem_univ (e.symm q.1, q.2))
      simpa using h
  have hinf : matrixValWithTop (Matrix.of fun r c ↦ A (e r) c) = matrixValWithTop A := by
    simp only [matrixValWithTop, Matrix.of_apply]
    refine le_antisymm (Finset.le_inf fun q _ ↦ ?_) (Finset.le_inf fun q _ ↦ ?_)
    · have h := Finset.inf_le (f := fun r : Fin m × Fin p ↦ laurentVal (A (e r.1) r.2))
        (Finset.mem_univ (e.symm q.1, q.2))
      simpa using h
    · exact Finset.inf_le (f := fun r : Fin m × Fin p ↦ laurentVal (A r.1 r.2))
        (Finset.mem_univ (e q.1, q.2))
  simp [projlen, matrixDeg, matrixVal, hsup, hinf]

lemma projlen_reindex_right {m p : ℕ} (e : Fin p ≃ Fin p)
    (A : Matrix (Fin m) (Fin p) (LaurentPolynomial R)) :
    projlen (Matrix.of fun r c ↦ A r (e c)) = projlen A := by
  have hsup : matrixDegWithBot (Matrix.of fun r c ↦ A r (e c)) = matrixDegWithBot A := by
    simp only [matrixDegWithBot, Matrix.of_apply]
    refine le_antisymm (Finset.sup_le fun q _ ↦ ?_) (Finset.sup_le fun q _ ↦ ?_)
    · exact Finset.le_sup (f := fun r : Fin m × Fin p ↦ (A r.1 r.2).degree)
        (Finset.mem_univ (q.1, e q.2))
    · have h := Finset.le_sup (f := fun r : Fin m × Fin p ↦ (A r.1 (e r.2)).degree)
        (Finset.mem_univ (q.1, e.symm q.2))
      simpa using h
  have hinf : matrixValWithTop (Matrix.of fun r c ↦ A r (e c)) = matrixValWithTop A := by
    simp only [matrixValWithTop, Matrix.of_apply]
    refine le_antisymm (Finset.le_inf fun q _ ↦ ?_) (Finset.le_inf fun q _ ↦ ?_)
    · have h := Finset.inf_le (f := fun r : Fin m × Fin p ↦ laurentVal (A r.1 (e r.2)))
        (Finset.mem_univ (q.1, e.symm q.2))
      simpa using h
    · exact Finset.inf_le (f := fun r : Fin m × Fin p ↦ laurentVal (A r.1 r.2))
        (Finset.mem_univ (q.1, e q.2))
  simp [projlen, matrixDeg, matrixVal, hsup, hinf]

end LaurentProjlen

/-- Equation: left multiplication by $\pi_n(\Delta_n)$ leaves
$\mathsf{projlen}$ invariant. -/
theorem projlen_halfTwist_mul_burauLaurentMat (R : Type*) [CommRing R] (n : ℕ)
    (σ : BraidGroup n) :
    projlen (burauLaurentMat R n (halfTwist n) * burauLaurentMat R n σ) =
      projlen (burauLaurentMat R n σ) := by
  rw [burauLaurentMat_halfTwist]
  have hmat : antiDiagMat (n - 1) (C ((-1 : R) ^ (n + 1)) * T (n : ℤ)) * burauLaurentMat R n σ =
      (Matrix.of fun r c ↦ burauLaurentMat R n σ (Fin.rev r) c).map
        fun f ↦ C (((-1 : Rˣ) ^ (n + 1) : Rˣ) : R) * T (n : ℤ) * f := by
    refine Matrix.ext fun r c ↦ ?_
    rw [antiDiagMat_mul_apply, Matrix.map_apply, Matrix.of_apply]
    simp
  rw [hmat, projlen_map_C_unit_mul_T]
  exact projlen_reindex_left Fin.revPerm (burauLaurentMat R n σ)

/-- Equation: right multiplication by $\pi_n(\Delta_n)$ leaves
$\mathsf{projlen}$ invariant. -/
theorem projlen_burauLaurentMat_mul_halfTwist (R : Type*) [CommRing R] (n : ℕ)
    (σ : BraidGroup n) :
    projlen (burauLaurentMat R n σ * burauLaurentMat R n (halfTwist n)) =
      projlen (burauLaurentMat R n σ) := by
  rw [burauLaurentMat_halfTwist]
  have hmat : burauLaurentMat R n σ * antiDiagMat (n - 1) (C ((-1 : R) ^ (n + 1)) * T (n : ℤ)) =
      (Matrix.of fun r c ↦ burauLaurentMat R n σ r (Fin.rev c)).map
        fun f ↦ C (((-1 : Rˣ) ^ (n + 1) : Rˣ) : R) * T (n : ℤ) * f := by
    refine Matrix.ext fun r c ↦ ?_
    rw [mul_antiDiagMat_apply, Matrix.map_apply, Matrix.of_apply]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact mul_comm _ _
  rw [hmat, projlen_map_C_unit_mul_T]
  exact projlen_reindex_right Fin.revPerm (burauLaurentMat R n σ)

/-- Multiplying on the left by any integer power $\Delta_n^d$ leaves $\mathsf{projlen}$
invariant. -/
theorem projlen_burauLaurentMat_halfTwist_zpow_mul (R : Type*) [CommRing R] (n : ℕ) (d : ℤ)
    (σ : BraidGroup n) :
    projlen (burauLaurentMat R n (halfTwist n ^ d * σ)) =
      projlen (burauLaurentMat R n σ) := by
  rw [burauLaurentMat_mul]
  rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, burauLaurentMat_halfTwist_two_mul]
    have hmat : ((T (2 * (n : ℤ) * k) : LaurentPolynomial R) •
        (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R))) *
        burauLaurentMat R n σ =
        (burauLaurentMat R n σ).map fun f ↦ C ((1 : Rˣ) : R) * T (2 * (n : ℤ) * k) * f := by
      refine Matrix.ext fun r c ↦ ?_
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.mul_apply,
        smul_eq_mul, Units.val_one, map_one]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, mul_one]
        rw [one_mul]
      · intro j _ hj
        simp only [hj.symm, ↓reduceIte, mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hmat]
    exact projlen_map_C_unit_mul_T (burauLaurentMat R n σ) 1 (2 * (n : ℤ) * k)
  · rw [burauLaurentMat_halfTwist_two_mul_add_one]
    have hmat : antiDiagMat (n - 1) (C ((-1 : R) ^ (n + 1)) * T ((n : ℤ) * (2 * k + 1))) *
        burauLaurentMat R n σ =
        (Matrix.of fun r c ↦ burauLaurentMat R n σ (Fin.rev r) c).map
          fun f ↦ C (((-1 : Rˣ) ^ (n + 1) : Rˣ) : R) * T ((n : ℤ) * (2 * k + 1)) * f := by
      ext r c
      rw [antiDiagMat_mul_apply, Matrix.map_apply, Matrix.of_apply]
      simp
    rw [hmat, projlen_map_C_unit_mul_T]
    exact projlen_reindex_left Fin.revPerm (burauLaurentMat R n σ)

/-- Section 3 kernel $\Delta$-cancellation (`main.tex`, lines 708–710): if
$\sigma = \Delta_n^d \tilde{w}_1 \cdots \tilde{w}_\ell$ lies in the kernel of $\pi_n$, then
$\mathsf{projlen}(\pi_n(\tilde{w}_1 \cdots \tilde{w}_\ell)) = 0$. -/
theorem projlen_positivePart_eq_zero_of_burauLaurentMat_eq_one (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) (d : ℤ) (w : List (Equiv.Perm (Fin n)))
    (hker : burauLaurentMat R n (halfTwist n ^ d * (w.map positiveLift).prod) = 1) :
    projlen (burauLaurentMat R n (w.map positiveLift).prod) = 0 := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have h0 : projlen (burauLaurentMat R n (halfTwist n ^ d * (w.map positiveLift).prod)) = 0 := by
    rw [hker, projlen_one_eq_zero]
  rwa [projlen_burauLaurentMat_halfTwist_zpow_mul] at h0

/-- Section 3 faithfulness criterion (`main.tex`, lines 631–638): any matrix invariant $p$
vanishing on $I_{n-1}$ and scaling linearly with $\ell_G(\sigma)$ ($C > 0$) forces $\pi_n$ to be
injective for $n \ge 2$. -/
theorem injective_burauLaurentRep_of_garsideLength_invariant (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} (hn : 2 ≤ n)
    (p : Matrix (Fin (n - 1)) (Fin (n - 1)) (LaurentPolynomial R) → ℕ)
    (hp_one : p 1 = 0) {C : ℕ} (hC : 0 < C)
    (hp_eq : ∀ σ : BraidGroup n, p (burauLaurentMat R n σ) = C * garsideLength σ) :
    Function.Injective (burauLaurentRep R n) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hmat : burauLaurentMat R n σ = 1 := congrArg Units.val hσ
  have hp0 : C * garsideLength σ = 0 := by
    rw [← hp_eq, hmat, hp_one]
  have hl0 : garsideLength σ = 0 := (mul_eq_zero.mp hp0).resolve_left (Nat.ne_of_gt hC)
  rcases (garsideLength_eq_zero_iff σ).mp hl0 with ⟨d, rfl⟩
  have hd0 : d = 0 := (burauLaurentMat_halfTwist_zpow_eq_one_iff R hn d).mp hmat
  subst hd0
  exact zpow_zero _

end Papers.arxiv_2310_02403

end


