module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: D. Efimov, M. Sydorov, K. Sysak,
"On maximality of some solvable and locally nilpotent subalgebras of the Lie algebra W_n(K)",
arXiv:2310.05243 (v1), https://arxiv.org/abs/2310.05243v1. Original paper copyright (c) 2023
D. Efimov, M. Sydorov, K. Sysak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.Triangular
public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2310_05243.PolynomialDerivations

/-!
# Triangular and Affine-Triangular Subalgebras of Polynomial Derivations

Definitions and structural properties of the triangular locally nilpotent Lie subalgebra
$u_n(R) = P_0 \partial_1 + \dots + P_{n-1} \partial_n$ and the affine-triangular solvable Lie
subalgebra
$s_n(R) = (P_0 + x_1 P_0)\partial_1 + \dots + (P_{n-1} + x_n P_{n-1})\partial_n$ of the Witt
Lie algebra $W_n(R) = \mathrm{Der}_R(R[x_1, \dots, x_n])$, including local nilpotency of elements
of $u_n(R)$, strict containment $u_n(R) \subsetneq s_n(R)$ for $n \ge 1$, solvability of $s_n(R)$,
and exact derived length $2n$ of $s_n(K)$ over characteristic-zero fields, following Sections 1
and 3 of Efimov, Sydorov, and Sysak (`arXiv:2310.05243v1`).

## Main declarations

- **Triangular subalgebra $u_n(R)$**:
  `Papers.arxiv_2310_05243.triangularSubalgebra`,
  `Papers.arxiv_2310_05243.mem_triangularSubalgebra_iff_isTriangular`,
  `Papers.arxiv_2310_05243.isLocallyNilpotent_of_mem_triangularSubalgebra`.
- **Affine-triangular subalgebra $s_n(R)$**:
  `Papers.arxiv_2310_05243.affineTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.mem_affineTriangularSubalgebra_iff_supported_and_degreeOf`,
  `Papers.arxiv_2310_05243.triangularSubalgebra_le_affineTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.triangularSubalgebra_lt_affineTriangularSubalgebra`.
- **Solvability and derived length $2n$**:
  `Papers.arxiv_2310_05243.derivedSeries_affineTriangularSubalgebra_two_mul_eq_bot`,
  `Papers.arxiv_2310_05243.instIsSolvableAffineTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.derivedLength_affineTriangularSubalgebra`.

## Source correspondence

- Section 1 (`arXiv:2310.05243v1`, Introduction, lines 88–92) and Section 3 (`main.tex` lines
  183–186): `Papers.arxiv_2310_05243.triangularSubalgebra`,
  `Papers.arxiv_2310_05243.isLocallyNilpotent_of_mem_triangularSubalgebra`,
  `Papers.arxiv_2310_05243.affineTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.triangularSubalgebra_lt_affineTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.instIsSolvableAffineTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.derivedLength_affineTriangularSubalgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05243

open MvPolynomial
open scoped Nat

/-! ### 1. Triangular subalgebra $u_n(R)$ -/

/-- The triangular Lie subalgebra $u_n(R) \subseteq W_n(R)$ consisting of `R`-derivations `D` on
`R[X_0, ..., X_{n-1}]` such that `D (X i) ∈ supported R {j | j < i}` for every `i : Fin n`. -/
@[expose] noncomputable def triangularSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    LieSubalgebra R (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) where
  carrier := {D | ∀ i : Fin n, D (X i) ∈ supported R {j : Fin n | j < i}}
  add_mem' {D₁ D₂} h₁ h₂ i := by
    rw [add_apply]
    exact Subalgebra.add_mem _ (h₁ i) (h₂ i)
  zero_mem' i := by
    rw [zero_apply]
    exact Subalgebra.zero_mem _
  smul_mem' r {D} hD i := by
    rw [smul_apply]
    exact Subalgebra.smul_mem _ (hD i) r
  lie_mem' {D₁ D₂} h₁ h₂ i := by
    rw [Derivation.commutator_apply]
    have hsub : ∀ {E : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)},
        (∀ m : Fin n, E (X m) ∈ supported R {j : Fin n | j < m}) →
        ∀ k ∈ ({j : Fin n | j < i} : Set (Fin n)),
          E (X k) ∈ supported R {j : Fin n | j < i} := by
      intro E hE k hk
      refine supported_mono ?_ (hE k)
      intro j hj
      rw [Set.mem_ofPred_eq] at hj hk ⊢
      exact lt_trans hj hk
    exact Subalgebra.sub_mem _
      (apply_mem_supported_of_forall_X (hsub h₁) (h₂ i))
      (apply_mem_supported_of_forall_X (hsub h₂) (h₁ i))

/-- Defining carrier of `triangularSubalgebra`. -/
theorem triangularSubalgebra_def (n : ℕ) (R : Type*) [CommRing R] :
    (triangularSubalgebra n R :
      Set (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) =
      {D | ∀ i : Fin n, D (X i) ∈ supported R {j : Fin n | j < i}} :=
  rfl

@[simp, grind =]
theorem mem_triangularSubalgebra_iff {n : ℕ} {R : Type*} [CommRing R]
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) :
    D ∈ triangularSubalgebra n R ↔
      ∀ i : Fin n, D (X i) ∈ supported R {j : Fin n | j < i} :=
  Iff.rfl

/-- Every partial derivative `pderiv i` belongs to `triangularSubalgebra n R`. -/
theorem pderiv_mem_triangularSubalgebra {n : ℕ} (R : Type*) [CommRing R] (i : Fin n) :
    (pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      triangularSubalgebra n R := fun k ↦ by
  rw [pderiv_X, Pi.single_apply]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

/-- If `f ∈ supported R {j | j < i}`, then `f • pderiv i` belongs to `triangularSubalgebra n R`. -/
theorem smul_pderiv_mem_triangularSubalgebra {n : ℕ} {R : Type*} [CommRing R] {i : Fin n}
    {f : MvPolynomial (Fin n) R} (hf : f ∈ supported R {j : Fin n | j < i}) :
    (f • pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      triangularSubalgebra n R := fun k ↦ by
  rw [smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul]
  split_ifs with hki
  · subst hki
    simpa using hf
  · simp

/-- For `i < j` in `Fin n` and any `m : ℕ`, `(X i ^ m) • pderiv j` belongs to
`triangularSubalgebra n R`. -/
theorem X_pow_smul_pderiv_mem_triangularSubalgebra {n : ℕ} (R : Type*) [CommRing R]
    {i j : Fin n} (h : i < j) (m : ℕ) :
    ((X i ^ m : MvPolynomial (Fin n) R) • pderiv j :
      Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      triangularSubalgebra n R :=
  smul_pderiv_mem_triangularSubalgebra (Subalgebra.pow_mem _ (X_mem_supported_of_mem h) m)

/-- For `i < j` in `Fin n`, the linear derivation `X i • pderiv j` belongs to
`triangularSubalgebra n R`. -/
theorem X_smul_pderiv_mem_triangularSubalgebra {n : ℕ} (R : Type*) [CommRing R]
    {i j : Fin n} (h : i < j) :
    ((X i : MvPolynomial (Fin n) R) • pderiv j :
      Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      triangularSubalgebra n R := by
  simpa using X_pow_smul_pderiv_mem_triangularSubalgebra R h 1

/-- Membership in `triangularSubalgebra n R` agrees with `Derivation.IsTriangular`. -/
theorem mem_triangularSubalgebra_iff_isTriangular {n : ℕ} {R : Type*} [CommRing R]
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) :
    D ∈ triangularSubalgebra n R ↔ D.IsTriangular := by
  simp [supported_eq_adjoin_X]

/-- Every derivation in `triangularSubalgebra n R` is locally nilpotent on
`MvPolynomial (Fin n) R`. -/
theorem isLocallyNilpotent_of_mem_triangularSubalgebra {n : ℕ} {R : Type*} [CommRing R]
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)}
    (hD : D ∈ triangularSubalgebra n R) : D.IsLocallyNilpotent :=
  ((mem_triangularSubalgebra_iff_isTriangular D).mp hD).isLocallyNilpotent

/-! ### 2. Affine-triangular subalgebra $s_n(R)$ -/

private theorem commutator_apply_X_of_eq_add_X_mul {n : ℕ} {R : Type*} [CommRing R]
    {D₁ D₂ : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} {i : Fin n}
    {a₁ b₁ a₂ b₂ : MvPolynomial (Fin n) R}
    (h₁ : D₁ (X i) = a₁ + X i * b₁) (h₂ : D₂ (X i) = a₂ + X i * b₂) :
    ⁅D₁, D₂⁆ (X i) = (D₁ a₂ + a₁ * b₂ - D₂ a₁ - a₂ * b₁) + X i * (D₁ b₂ - D₂ b₁) := by
  rw [Derivation.commutator_apply, h₂, map_add, D₁.leibniz, smul_eq_mul, smul_eq_mul, h₁,
    map_add, D₂.leibniz, smul_eq_mul, smul_eq_mul, h₂]
  ring

private theorem apply_mem_supported_lt_of_affineTriangular {n : ℕ} {R : Type*} [CommRing R]
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)}
    (hD : ∀ m : Fin n, ∃ a ∈ supported R {j : Fin n | j < m},
      ∃ b ∈ supported R {j : Fin n | j < m}, D (X m) = a + X m * b)
    {i : Fin n} {g : MvPolynomial (Fin n) R} (hg : g ∈ supported R {j : Fin n | j < i}) :
    D g ∈ supported R {j : Fin n | j < i} := by
  refine apply_mem_supported_of_forall_X (fun k hk ↦ ?_) hg
  obtain ⟨a, ha, b, hb, hEq⟩ := hD k
  have hmono : supported R {j : Fin n | j < k} ≤ supported R {j : Fin n | j < i} := by
    apply supported_mono
    intro j hj
    rw [Set.mem_ofPred_eq] at hj hk ⊢
    exact lt_trans hj hk
  rw [hEq]
  exact Subalgebra.add_mem _ (hmono ha)
    (Subalgebra.mul_mem _ (X_mem_supported_of_mem hk) (hmono hb))

/-- The affine-triangular Lie subalgebra
$s_n(R) = (P_0 + x_1 P_0)\partial_1 + \dots + (P_{n-1} + x_n P_{n-1})\partial_n \subseteq W_n(R)$
consisting of `R`-derivations `D` on `R[X_0, ..., X_{n-1}]` such that for every `i : Fin n`,
`D (X i) = a + X i * b` for some `a, b ∈ supported R {j | j < i}`. -/
@[expose] noncomputable def affineTriangularSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    LieSubalgebra R (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) where
  carrier := {D | ∀ i : Fin n, ∃ a ∈ supported R {j : Fin n | j < i},
    ∃ b ∈ supported R {j : Fin n | j < i}, D (X i) = a + X i * b}
  add_mem' {D₁ D₂} h₁ h₂ i := by
    obtain ⟨a₁, ha₁, b₁, hb₁, hEq₁⟩ := h₁ i
    obtain ⟨a₂, ha₂, b₂, hb₂, hEq₂⟩ := h₂ i
    exact ⟨a₁ + a₂, Subalgebra.add_mem _ ha₁ ha₂, b₁ + b₂, Subalgebra.add_mem _ hb₁ hb₂, by
      rw [add_apply, hEq₁, hEq₂]
      ring⟩
  zero_mem' i := ⟨0, Subalgebra.zero_mem _, 0, Subalgebra.zero_mem _, by simp⟩
  smul_mem' r {D} hD i := by
    obtain ⟨a, ha, b, hb, hEq⟩ := hD i
    exact ⟨r • a, Subalgebra.smul_mem _ ha r, r • b, Subalgebra.smul_mem _ hb r, by
      rw [smul_apply, hEq, smul_add, mul_smul_comm]⟩
  lie_mem' {D₁ D₂} h₁ h₂ i := by
    obtain ⟨a₁, ha₁, b₁, hb₁, hEq₁⟩ := h₁ i
    obtain ⟨a₂, ha₂, b₂, hb₂, hEq₂⟩ := h₂ i
    refine ⟨D₁ a₂ + a₁ * b₂ - D₂ a₁ - a₂ * b₁, ?_, D₁ b₂ - D₂ b₁, ?_,
      commutator_apply_X_of_eq_add_X_mul hEq₁ hEq₂⟩
    · exact Subalgebra.sub_mem _
        (Subalgebra.sub_mem _
          (Subalgebra.add_mem _ (apply_mem_supported_lt_of_affineTriangular h₁ ha₂)
            (Subalgebra.mul_mem _ ha₁ hb₂))
          (apply_mem_supported_lt_of_affineTriangular h₂ ha₁))
        (Subalgebra.mul_mem _ ha₂ hb₁)
    · exact Subalgebra.sub_mem _ (apply_mem_supported_lt_of_affineTriangular h₁ hb₂)
        (apply_mem_supported_lt_of_affineTriangular h₂ hb₁)

/-- Defining carrier of `affineTriangularSubalgebra`. -/
theorem affineTriangularSubalgebra_def (n : ℕ) (R : Type*) [CommRing R] :
    (affineTriangularSubalgebra n R :
      Set (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) =
      {D | ∀ i : Fin n, ∃ a ∈ supported R {j : Fin n | j < i},
        ∃ b ∈ supported R {j : Fin n | j < i}, D (X i) = a + X i * b} :=
  rfl

@[simp, grind =]
theorem mem_affineTriangularSubalgebra_iff {n : ℕ} {R : Type*} [CommRing R]
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) :
    D ∈ affineTriangularSubalgebra n R ↔
      ∀ i : Fin n, ∃ a ∈ supported R {j : Fin n | j < i},
        ∃ b ∈ supported R {j : Fin n | j < i}, D (X i) = a + X i * b :=
  Iff.rfl

/-- An `R`-derivation `D` belongs to `affineTriangularSubalgebra n R` if and only if for every
`i : Fin n`, `D (X i) ∈ supported R {j | j ≤ i}` and `(D (X i)).degreeOf i ≤ 1`. -/
theorem mem_affineTriangularSubalgebra_iff_supported_and_degreeOf {n : ℕ} {R : Type*}
    [CommRing R] (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) :
    D ∈ affineTriangularSubalgebra n R ↔
      ∀ i : Fin n, D (X i) ∈ supported R {j : Fin n | j ≤ i} ∧ (D (X i)).degreeOf i ≤ 1 := by
  rw [mem_affineTriangularSubalgebra_iff]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hEq⟩
    have hmono : supported R {j : Fin n | j < i} ≤ supported R {j : Fin n | j ≤ i} := by
      apply supported_mono
      intro j hj
      rw [Set.mem_ofPred_eq] at hj ⊢
      exact le_of_lt hj
    have ha_deg : a.degreeOf i = 0 :=
      mem_supported_iff_forall_degreeOf_eq_zero.mp ha i (lt_irrefl i)
    have hb_deg : b.degreeOf i = 0 :=
      mem_supported_iff_forall_degreeOf_eq_zero.mp hb i (lt_irrefl i)
    have hXi_deg : (X i : MvPolynomial (Fin n) R).degreeOf i ≤ 1 := by
      rw [degreeOf_le_iff]
      intro m hm
      rw [X] at hm
      have hm_eq : m = Finsupp.single i 1 :=
        Finset.mem_singleton.mp (support_monomial_subset hm)
      simp [hm_eq]
    refine ⟨?_, ?_⟩
    · rw [hEq]
      exact Subalgebra.add_mem _ (hmono ha)
        (Subalgebra.mul_mem _ (X_mem_supported_of_mem (le_refl i)) (hmono hb))
    · rw [hEq]
      refine (degreeOf_add_le i a (X i * b)).trans (max_le (by omega) ?_)
      have hmul := degreeOf_mul_le i (X i) b
      omega
  · rintro ⟨hsupp, hdeg⟩
    have hdiff : ({j : Fin n | j ≤ i} : Set (Fin n)) \ {i} = {j : Fin n | j < i} := by
      ext j
      simp [lt_iff_le_and_ne]
    refine ⟨sliceCoeff i 0 (D (X i)), ?_, sliceCoeff i 1 (D (X i)), ?_, ?_⟩
    · rw [← hdiff]
      exact sliceCoeff_mem_supported i 0 hsupp
    · rw [← hdiff]
      exact sliceCoeff_mem_supported i 1 hsupp
    · conv_lhs => rw [eq_sum_sliceCoeff_mul_X_pow i hdeg]
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one,
        mul_comm _ (X i)]

/-- The triangular Lie subalgebra `triangularSubalgebra n R` is contained in
`affineTriangularSubalgebra n R`. -/
theorem triangularSubalgebra_le_affineTriangularSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    triangularSubalgebra n R ≤ affineTriangularSubalgebra n R := fun D hD i ↦
  ⟨D (X i), (mem_triangularSubalgebra_iff D).mp hD i, 0, Subalgebra.zero_mem _, by simp⟩

/-- Every partial derivative `pderiv i` belongs to `affineTriangularSubalgebra n R`. -/
theorem pderiv_mem_affineTriangularSubalgebra {n : ℕ} (R : Type*) [CommRing R] (i : Fin n) :
    (pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      affineTriangularSubalgebra n R :=
  triangularSubalgebra_le_affineTriangularSubalgebra n R (pderiv_mem_triangularSubalgebra R i)

/-- For `i ≤ j` in `Fin n`, the linear derivation `X i • pderiv j` belongs to
`affineTriangularSubalgebra n R`. -/
theorem X_smul_pderiv_mem_affineTriangularSubalgebra {n : ℕ} (R : Type*) [CommRing R]
    {i j : Fin n} (h : i ≤ j) :
    ((X i : MvPolynomial (Fin n) R) • pderiv j :
      Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      affineTriangularSubalgebra n R := fun k ↦ by
  rw [smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul]
  split_ifs with hkj
  · subst hkj
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact ⟨X i, X_mem_supported_of_mem hlt, 0, Subalgebra.zero_mem _, by simp⟩
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, by simp⟩
  · exact ⟨0, Subalgebra.zero_mem _, 0, Subalgebra.zero_mem _, by simp⟩

/-- If `f ∈ supported R {j | j < i}`, then `f • pderiv i` belongs to
`affineTriangularSubalgebra n R`. -/
theorem smul_pderiv_mem_affineTriangularSubalgebra_of_supported {n : ℕ} {R : Type*} [CommRing R]
    {i : Fin n} {f : MvPolynomial (Fin n) R} (hf : f ∈ supported R {j : Fin n | j < i}) :
    (f • pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      affineTriangularSubalgebra n R :=
  triangularSubalgebra_le_affineTriangularSubalgebra n R (smul_pderiv_mem_triangularSubalgebra hf)

/-- If `f ∈ supported R {j | j ≤ i}` and `f.degreeOf i ≤ 1`, then `f • pderiv i` belongs to
`affineTriangularSubalgebra n R`. -/
theorem smul_pderiv_mem_affineTriangularSubalgebra_of_supported_and_degreeOf {n : ℕ} {R : Type*}
    [CommRing R] {i : Fin n} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ supported R {j : Fin n | j ≤ i}) (hdeg : f.degreeOf i ≤ 1) :
    (f • pderiv i : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      affineTriangularSubalgebra n R := by
  rw [mem_affineTriangularSubalgebra_iff_supported_and_degreeOf]
  intro k
  rw [smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul]
  split_ifs with hki
  · subst hki
    simpa using ⟨hf, hdeg⟩
  · simp [degreeOf_zero]

/-- If `a, b ∈ supported R {j | j < i}`, then `(a + X i * b) • pderiv i` belongs to
`affineTriangularSubalgebra n R`. -/
theorem add_X_mul_smul_pderiv_mem_affineTriangularSubalgebra {n : ℕ} {R : Type*} [CommRing R]
    {i : Fin n} {a b : MvPolynomial (Fin n) R}
    (ha : a ∈ supported R {j : Fin n | j < i}) (hb : b ∈ supported R {j : Fin n | j < i}) :
    ((a + X i * b) • pderiv i :
      Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
      affineTriangularSubalgebra n R := fun k ↦ by
  rw [smul_apply, pderiv_X, Pi.single_apply, smul_eq_mul]
  split_ifs with hki
  · subst hki
    exact ⟨a, ha, b, hb, by simp⟩
  · exact ⟨0, Subalgebra.zero_mem _, 0, Subalgebra.zero_mem _, by simp⟩

/-- Over any nontrivial commutative ring `R` and `1 ≤ n`, `triangularSubalgebra n R` is strictly
contained in `affineTriangularSubalgebra n R`. -/
theorem triangularSubalgebra_lt_affineTriangularSubalgebra {n : ℕ} (hn : 1 ≤ n) (R : Type*)
    [CommRing R] [Nontrivial R] :
    triangularSubalgebra n R < affineTriangularSubalgebra n R := by
  refine lt_of_le_of_ne (triangularSubalgebra_le_affineTriangularSubalgebra n R) fun heq ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  have hmem :
      ((X i₀ : MvPolynomial (Fin n) R) • pderiv i₀ :
        Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∈
        triangularSubalgebra n R := by
    rw [heq]
    exact X_smul_pderiv_mem_affineTriangularSubalgebra R (le_refl i₀)
  have hX0 := (mem_triangularSubalgebra_iff _).mp hmem i₀
  rw [smul_apply, pderiv_X_self, smul_eq_mul, mul_one, X_mem_supported] at hX0
  exact lt_irrefl i₀ hX0

/-! ### 3. Solvability and exact derived length $2n$ of $s_n$ -/

private noncomputable def affineIdealI (n : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    LieIdeal R (affineTriangularSubalgebra n R) where
  carrier := {x | ∀ i : Fin n, i.1 < m → x.1 (X i) = 0}
  add_mem' {x y} hx hy i hi := by
    change (x.1 + y.1) (X i) = 0
    rw [add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r {x} hx i hi := by
    change (r • x.1) (X i) = 0
    rw [smul_apply, hx i hi, smul_zero]
  lie_mem {z x} hx i hi := by
    change ⁅z.1, x.1⁆ (X i) = 0
    rw [Derivation.commutator_apply, hx i hi, map_zero, zero_sub, neg_eq_zero]
    have hz_supp : z.1 (X i) ∈ supported R {j : Fin n | j ≤ i} :=
      ((mem_affineTriangularSubalgebra_iff_supported_and_degreeOf z.1).mp z.2 i).1
    exact apply_eq_zero_of_forall_X (fun k hk ↦ hx k (lt_of_le_of_lt hk hi)) hz_supp

private noncomputable def affineIdealJ (n : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    LieIdeal R (affineTriangularSubalgebra n R) where
  carrier := {x | x ∈ affineIdealI n R m ∧
    ∀ hm : m < n, x.1 (X ⟨m, hm⟩) ∈ supported R {j : Fin n | j.1 < m}}
  add_mem' {x y} hx hy :=
    ⟨(affineIdealI n R m).add_mem hx.1 hy.1, fun hm ↦ by
      change (x.1 + y.1) (X ⟨m, hm⟩) ∈ _
      rw [add_apply]
      exact Subalgebra.add_mem _ (hx.2 hm) (hy.2 hm)⟩
  zero_mem' := ⟨(affineIdealI n R m).zero_mem, fun _ ↦ Subalgebra.zero_mem _⟩
  smul_mem' r {x} hx :=
    ⟨(affineIdealI n R m).smul_mem r hx.1, fun hm ↦ by
      change (r • x.1) (X ⟨m, hm⟩) ∈ _
      rw [smul_apply]
      exact Subalgebra.smul_mem _ (hx.2 hm) r⟩
  lie_mem {z x} hx := by
    refine ⟨(affineIdealI n R m).lie_mem hx.1, fun hm ↦ ?_⟩
    let i_m : Fin n := ⟨m, hm⟩
    have hset : ({j : Fin n | j < i_m} : Set (Fin n)) = {j : Fin n | j.1 < m} := rfl
    obtain ⟨a_z, ha_z, b_z, hb_z, hz_eq⟩ := z.2 i_m
    have hx_eq : x.1 (X i_m) = x.1 (X i_m) + X i_m * 0 := by simp
    change ⁅z.1, x.1⁆ (X i_m) ∈ supported R {j : Fin n | j.1 < m}
    rw [commutator_apply_X_of_eq_add_X_mul hz_eq hx_eq]
    have hx_az : x.1 a_z = 0 := apply_eq_zero_of_forall_X (fun k hk ↦ hx.1 k hk) ha_z
    have hx_bz : x.1 b_z = 0 := apply_eq_zero_of_forall_X (fun k hk ↦ hx.1 k hk) hb_z
    have hz_ax : z.1 (x.1 (X i_m)) ∈ supported R {j : Fin n | j < i_m} :=
      apply_mem_supported_lt_of_affineTriangular z.2 (hx.2 hm)
    rw [hx_az, hx_bz, map_zero, mul_zero, add_zero, sub_zero, sub_zero, mul_zero, add_zero,
      ← hset]
    exact Subalgebra.sub_mem _ hz_ax (Subalgebra.mul_mem _ (hx.2 hm) hb_z)

private theorem lie_affineIdealI_le_affineIdealJ {n : ℕ} {R : Type*} [CommRing R] (m : ℕ) :
    ⁅affineIdealI n R m, affineIdealI n R m⁆ ≤ affineIdealJ n R m := by
  rw [LieSubmodule.lie_le_iff]
  intro x hx y hy
  refine ⟨(affineIdealI n R m).lie_mem hy, fun hm ↦ ?_⟩
  let i_m : Fin n := ⟨m, hm⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, hx_eq⟩ := x.2 i_m
  obtain ⟨a₂, ha₂, b₂, hb₂, hy_eq⟩ := y.2 i_m
  change ⁅x.1, y.1⁆ (X i_m) ∈ supported R {j : Fin n | j < i_m}
  rw [commutator_apply_X_of_eq_add_X_mul hx_eq hy_eq,
    apply_eq_zero_of_forall_X (fun k hk ↦ hx k hk) ha₂,
    apply_eq_zero_of_forall_X (fun k hk ↦ hy k hk) ha₁,
    apply_eq_zero_of_forall_X (fun k hk ↦ hx k hk) hb₂,
    apply_eq_zero_of_forall_X (fun k hk ↦ hy k hk) hb₁]
  simp only [zero_add, sub_zero, mul_zero, add_zero]
  exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ ha₁ hb₂) (Subalgebra.mul_mem _ ha₂ hb₁)

private theorem lie_affineIdealJ_le_affineIdealI_succ {n : ℕ} {R : Type*} [CommRing R] (m : ℕ) :
    ⁅affineIdealJ n R m, affineIdealJ n R m⁆ ≤ affineIdealI n R (m + 1) := by
  rw [LieSubmodule.lie_le_iff]
  intro x hx y hy i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · exact (affineIdealI n R m).lie_mem hy.1 i hlt
  · have hm : m < n := heq ▸ i.2
    have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
    subst hi_eq
    have hx_eq : x.1 (X ⟨m, hm⟩) = x.1 (X ⟨m, hm⟩) + X ⟨m, hm⟩ * 0 := by simp
    have hy_eq : y.1 (X ⟨m, hm⟩) = y.1 (X ⟨m, hm⟩) + X ⟨m, hm⟩ * 0 := by simp
    change ⁅x.1, y.1⁆ (X ⟨m, hm⟩) = 0
    rw [commutator_apply_X_of_eq_add_X_mul hx_eq hy_eq,
      apply_eq_zero_of_forall_X (fun k hk ↦ hx.1 k hk) (hy.2 hm),
      apply_eq_zero_of_forall_X (fun k hk ↦ hy.1 k hk) (hx.2 hm)]
    simp

private theorem derivedSeries_affineTriangularSubalgebra_le {n : ℕ} {R : Type*} [CommRing R]
    (k : ℕ) :
    LieAlgebra.derivedSeries R (affineTriangularSubalgebra n R) (2 * k) ≤ affineIdealI n R k ∧
      LieAlgebra.derivedSeries R (affineTriangularSubalgebra n R) (2 * k + 1) ≤
        affineIdealJ n R k := by
  induction k with
  | zero =>
    have hI0 : (⊤ : LieIdeal R (affineTriangularSubalgebra n R)) ≤ affineIdealI n R 0 :=
      fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
    refine ⟨hI0, ?_⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact (LieSubmodule.mono_lie hI0 hI0).trans (lie_affineIdealI_le_affineIdealJ 0)
  | succ k ih =>
    have h2k2 :
        LieAlgebra.derivedSeries R (affineTriangularSubalgebra n R) (2 * (k + 1)) ≤
          affineIdealI n R (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, LieAlgebra.derivedSeries_def,
        LieAlgebra.derivedSeriesOfIdeal_succ]
      exact (LieSubmodule.mono_lie ih.2 ih.2).trans (lie_affineIdealJ_le_affineIdealI_succ k)
    refine ⟨h2k2, ?_⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact (LieSubmodule.mono_lie h2k2 h2k2).trans (lie_affineIdealI_le_affineIdealJ (k + 1))

private theorem affineIdealI_eq_bot_of_le {n : ℕ} {R : Type*} [CommRing R] {m : ℕ} (hm : n ≤ m) :
    affineIdealI n R m = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  exact Subtype.ext (derivation_ext fun i ↦ hx i (lt_of_lt_of_le i.2 hm))

/-- Over any commutative ring `R`, the `2n`-th term of the derived series of
`affineTriangularSubalgebra n R` vanishes. -/
theorem derivedSeries_affineTriangularSubalgebra_two_mul_eq_bot (n : ℕ) (R : Type*) [CommRing R] :
    LieAlgebra.derivedSeries R (affineTriangularSubalgebra n R) (2 * n) = ⊥ :=
  le_bot_iff.mp ((derivedSeries_affineTriangularSubalgebra_le n).1.trans
    (affineIdealI_eq_bot_of_le le_rfl).le)

/-- Over any commutative ring `R`, `affineTriangularSubalgebra n R` is a solvable Lie algebra. -/
instance instIsSolvableAffineTriangularSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    LieAlgebra.IsSolvable (affineTriangularSubalgebra n R) :=
  LieAlgebra.IsSolvable.mk (derivedSeries_affineTriangularSubalgebra_two_mul_eq_bot n R)

private theorem exists_pderiv_eq_of_mem_supported {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {S : Set (Fin n)} {m : Fin n} (hm : m ∈ S) {b : MvPolynomial (Fin n) K}
    (hb : b ∈ supported K S) :
    ∃ B ∈ supported K S, pderiv m B = b := by
  let B : MvPolynomial (Fin n) K :=
    ∑ d ∈ b.support, monomial (d + Finsupp.single m 1) (b.coeff d / ((d m + 1 : ℕ) : K))
  refine ⟨B, ?_, ?_⟩
  · rw [supported_eq_adjoin_X] at hb ⊢
    have hb_supp := (mem_adjoin_image_X_iff S b).mp hb
    refine Subalgebra.sum_mem _ fun d hd ↦ (mem_adjoin_image_X_iff S _).mpr ?_
    intro u hu j hj
    have hu_eq : u = d + Finsupp.single m 1 :=
      Finset.mem_singleton.mp (support_monomial_subset hu)
    subst hu_eq
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with hjd | hjm
    · exact hb_supp d hd j hjd
    · have hjm_eq : j = m := by
        by_contra hne
        simp [hne] at hjm
      exact hjm_eq ▸ hm
  · rw [map_sum]
    refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans b.as_sum.symm
    rw [pderiv_monomial]
    have hexp : d + Finsupp.single m (1 : ℕ) - Finsupp.single m 1 = d := by
      ext j
      by_cases hj : j = m <;> simp [hj]
    have hcast : ((d + Finsupp.single m (1 : ℕ)) m : K) = ((d m + 1 : ℕ) : K) := by
      simp
    have hne : ((d m + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d m)
    rw [hexp, hcast, div_mul_cancel₀ _ hne]

private theorem affineIdealI_succ_le_lie_affineIdealJ {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (m : ℕ) :
    affineIdealI n K (m + 1) ≤ ⁅affineIdealJ n K m, affineIdealJ n K m⁆ := by
  by_cases hm : m < n
  · intro x hx
    let i_m : Fin n := ⟨m, hm⟩
    let p_m : affineTriangularSubalgebra n K :=
      ⟨pderiv i_m, pderiv_mem_affineTriangularSubalgebra K i_m⟩
    have hp_m : p_m ∈ affineIdealJ n K m := by
      refine ⟨fun i hi ↦ ?_, fun hm' ↦ ?_⟩
      · have hne : i ≠ i_m := Fin.ne_of_lt hi
        exact pderiv_X_of_ne hne
      · have heq : (⟨m, hm'⟩ : Fin n) = i_m := rfl
        rw [heq]
        change pderiv i_m (X i_m) ∈ supported K {j : Fin n | j.1 < m}
        rw [pderiv_X_self]
        exact Subalgebra.one_mem _
    have hterm_mem : ∀ i : Fin n,
        ∃ y : affineTriangularSubalgebra n K,
          y.1 = x.1 (X i) • pderiv i ∧ y ∈ ⁅affineIdealJ n K m, affineIdealJ n K m⁆ := by
      intro i
      by_cases hi : i.1 < m + 1
      · refine ⟨0, ?_, (⁅affineIdealJ n K m, affineIdealJ n K m⁆).zero_mem⟩
        rw [hx i hi, zero_smul]
        rfl
      · have hlt : i_m < i := by
          change m < i.1
          omega
        obtain ⟨a, ha, b, hb, hxi_eq⟩ := x.2 i
        obtain ⟨A, hA, hpA⟩ := exists_pderiv_eq_of_mem_supported hlt ha
        obtain ⟨B, hB, hpB⟩ := exists_pderiv_eq_of_mem_supported hlt hb
        let F : MvPolynomial (Fin n) K := A + X i * B
        let q : affineTriangularSubalgebra n K :=
          ⟨F • pderiv i, add_X_mul_smul_pderiv_mem_affineTriangularSubalgebra hA hB⟩
        have hq : q ∈ affineIdealJ n K m := by
          refine ⟨fun k hk ↦ ?_, fun hm' ↦ ?_⟩
          · have hki : k ≠ i := by
              intro hEq
              rw [hEq] at hk
              omega
            change (F • pderiv i) (X k) = 0
            rw [smul_apply, pderiv_X_of_ne hki, smul_zero]
          · have hmi : (⟨m, hm'⟩ : Fin n) ≠ i := Fin.ne_of_lt hlt
            change (F • pderiv i) (X ⟨m, hm'⟩) ∈ supported K {j : Fin n | j.1 < m}
            rw [smul_apply, pderiv_X_of_ne hmi, smul_zero]
            exact Subalgebra.zero_mem _
        refine ⟨⁅p_m, q⁆, ?_, LieSubmodule.lie_mem_lie hp_m hq⟩
        change ⁅(pderiv i_m : Derivation K _ _), F • pderiv i⁆ = x.1 (X i) • pderiv i
        have hcomm :
            ⁅(pderiv i_m : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
              (pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆ = 0 :=
          derivation_ext fun g ↦ by
            rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
            exact pderiv_comm i_m i (X g)
        have h1 : (pderiv i_m : Derivation K (MvPolynomial (Fin n) K) _) =
            (1 : MvPolynomial (Fin n) K) • pderiv i_m := (one_smul _ _).symm
        rw [h1, lie_smul_smul_of_lie_eq_zero 1 F hcomm, pderiv_one, mul_zero, zero_smul,
          sub_zero, one_mul]
        have hpF : pderiv i_m F = x.1 (X i) := by
          rw [hxi_eq]
          simp only [F, map_add, pderiv_mul, pderiv_X_of_ne (Fin.ne_of_gt hlt), zero_mul,
            zero_add, hpA, hpB]
        rw [hpF]
    choose y hy_coe hy_mem using hterm_mem
    have hx_eq : x = ∑ i : Fin n, y i := by
      apply Subtype.ext
      change x.1 = (affineTriangularSubalgebra n K).subtype (∑ i : Fin n, y i)
      rw [map_sum]
      conv_lhs => rw [derivation_eq_sum_pderiv x.1]
      exact Finset.sum_congr rfl fun i _ ↦ (hy_coe i).symm
    rw [hx_eq]
    exact sum_mem fun i _ ↦ hy_mem i
  · have hle : n ≤ m + 1 := by omega
    rw [affineIdealI_eq_bot_of_le hle]
    exact bot_le

private theorem affineIdealJ_le_lie_affineIdealI {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (m : ℕ) :
    affineIdealJ n K m ≤ ⁅affineIdealI n K m, affineIdealI n K m⁆ := by
  by_cases hm : m < n
  · intro x hx
    let i_m : Fin n := ⟨m, hm⟩
    have ha : x.1 (X i_m) ∈ supported K {j : Fin n | j < i_m} := hx.2 hm
    let x₀ : affineTriangularSubalgebra n K :=
      ⟨x.1 (X i_m) • pderiv i_m, smul_pderiv_mem_affineTriangularSubalgebra_of_supported ha⟩
    let d₀ : affineTriangularSubalgebra n K :=
      ⟨(X i_m : MvPolynomial (Fin n) K) • pderiv i_m,
        X_smul_pderiv_mem_affineTriangularSubalgebra K (le_refl i_m)⟩
    have hx₀_I : x₀ ∈ affineIdealI n K m := fun k hk ↦ by
      change (x.1 (X i_m) • pderiv i_m) (X k) = 0
      rw [smul_apply, pderiv_X_of_ne (Fin.ne_of_lt hk), smul_zero]
    have hd₀_I : d₀ ∈ affineIdealI n K m := fun k hk ↦ by
      change ((X i_m : MvPolynomial (Fin n) K) • pderiv i_m) (X k) = 0
      rw [smul_apply, pderiv_X_of_ne (Fin.ne_of_lt hk), smul_zero]
    have hx₀_bracket : x₀ = ⁅x₀, d₀⁆ := by
      apply Subtype.ext
      change x.1 (X i_m) • pderiv i_m = ⁅x.1 (X i_m) • pderiv i_m, X i_m • pderiv i_m⁆
      rw [lie_smul_smul_of_lie_eq_zero _ _ (lie_self (pderiv i_m)), pderiv_X_self,
        mul_one]
      have hp_a : pderiv i_m (x.1 (X i_m)) = 0 :=
        pderiv_eq_zero_of_notMem_vars fun hv ↦ lt_irrefl i_m (mem_supported.mp ha hv)
      rw [hp_a, mul_zero, zero_smul, sub_zero]
    have hdiff : x - x₀ ∈ affineIdealI n K (m + 1) := by
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · exact (affineIdealI n K m).sub_mem hx.1 hx₀_I k hlt
      · have hk_eq : k = i_m := Fin.ext heq
        subst hk_eq
        change (x.1 - x₀.1) (X i_m) = 0
        rw [sub_apply]
        change x.1 (X i_m) - (x.1 (X i_m) • pderiv i_m) (X i_m) = 0
        rw [smul_apply, pderiv_X_self, smul_eq_mul, mul_one, sub_self]
    have hJ_le_I : affineIdealJ n K m ≤ affineIdealI n K m := fun _ hy ↦ hy.1
    have hdiff_mem : x - x₀ ∈ ⁅affineIdealI n K m, affineIdealI n K m⁆ :=
      ((affineIdealI_succ_le_lie_affineIdealJ m).trans
        (LieSubmodule.mono_lie hJ_le_I hJ_le_I)) hdiff
    have hx₀_mem : x₀ ∈ ⁅affineIdealI n K m, affineIdealI n K m⁆ := by
      rw [hx₀_bracket]
      exact LieSubmodule.lie_mem_lie hx₀_I hd₀_I
    simpa only [sub_add_cancel] using add_mem hdiff_mem hx₀_mem
  · have hle : n ≤ m := by omega
    have hJ_le_I : affineIdealJ n K m ≤ affineIdealI n K m := fun _ hy ↦ hy.1
    have hJ_bot : affineIdealJ n K m = ⊥ :=
      le_bot_iff.mp (hJ_le_I.trans (affineIdealI_eq_bot_of_le hle).le)
    rw [hJ_bot]
    exact bot_le

private theorem derivedSeries_affineTriangularSubalgebra_eq {n : ℕ} {K : Type*} [Field K]
    [CharZero K] (k : ℕ) :
    LieAlgebra.derivedSeries K (affineTriangularSubalgebra n K) (2 * k) = affineIdealI n K k ∧
      LieAlgebra.derivedSeries K (affineTriangularSubalgebra n K) (2 * k + 1) =
        affineIdealJ n K k := by
  induction k with
  | zero =>
    have hI0 : LieAlgebra.derivedSeries K (affineTriangularSubalgebra n K) 0 =
        affineIdealI n K 0 :=
      le_antisymm (derivedSeries_affineTriangularSubalgebra_le 0).1 le_top
    refine ⟨hI0, le_antisymm (derivedSeries_affineTriangularSubalgebra_le 0).2 ?_⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, show (⊤ : LieIdeal K _) = affineIdealI n K 0 from hI0]
    exact affineIdealJ_le_lie_affineIdealI 0
  | succ k ih =>
    have h2k2 :
        LieAlgebra.derivedSeries K (affineTriangularSubalgebra n K) (2 * (k + 1)) =
          affineIdealI n K (k + 1) := by
      refine le_antisymm (derivedSeries_affineTriangularSubalgebra_le (k + 1)).1 ?_
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, LieAlgebra.derivedSeries_def,
        LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def, ih.2]
      exact affineIdealI_succ_le_lie_affineIdealJ k
    refine ⟨h2k2, le_antisymm (derivedSeries_affineTriangularSubalgebra_le (k + 1)).2 ?_⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def, h2k2]
    exact affineIdealJ_le_lie_affineIdealI (k + 1)

/-- Over any characteristic-zero field `K`, the solvable Lie subalgebra
`affineTriangularSubalgebra n K` has exact derived length `2 * n`. -/
theorem derivedLength_affineTriangularSubalgebra (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.derivedLength K (affineTriangularSubalgebra n K) = 2 * n := by
  rcases n with _ | m
  · rw [Nat.mul_zero]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le
      (derivedSeries_affineTriangularSubalgebra_two_mul_eq_bot 0 K))
  · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    refine (LieAlgebra.derivedSeries_of_derivedLength_succ K
      (affineTriangularSubalgebra (m + 1) K) ⊤ (2 * m + 1)).mpr ⟨?_, ?_⟩
    · rw [LieAlgebra.abelian_iff_derived_succ_eq_bot,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      exact derivedSeries_affineTriangularSubalgebra_two_mul_eq_bot (m + 1) K
    · change LieAlgebra.derivedSeries K (affineTriangularSubalgebra (m + 1) K) (2 * m + 1) ≠ ⊥
      rw [(derivedSeries_affineTriangularSubalgebra_eq m).2]
      intro hbot
      let i_m : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let p : affineTriangularSubalgebra (m + 1) K :=
        ⟨pderiv i_m, pderiv_mem_affineTriangularSubalgebra K i_m⟩
      have hp_mem : p ∈ affineIdealJ (m + 1) K m := by
        refine ⟨fun k hk ↦ pderiv_X_of_ne (Fin.ne_of_lt hk), fun hm' ↦ ?_⟩
        have heq : (⟨m, hm'⟩ : Fin (m + 1)) = i_m := rfl
        rw [heq]
        change pderiv i_m (X i_m) ∈ supported K {j : Fin (m + 1) | j.1 < m}
        rw [pderiv_X_self]
        exact Subalgebra.one_mem _
      rw [hbot, LieSubmodule.mem_bot] at hp_mem
      have h1 : p.1 (X i_m) = 0 := by rw [hp_mem]; rfl
      change pderiv i_m (X i_m) = 0 at h1
      rw [pderiv_X_self] at h1
      exact one_ne_zero h1

end Papers.arxiv_2310_05243
