module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari, "Classification,
   $\alpha^k$-Derivations and Centroids of $4$-dimensional Complex Hom-associative Dialgebras",
   arXiv:2305.04041, https://arxiv.org/abs/2305.04041. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Dialgebra.HomDialgebra
public import PaperLib.Algebra.Dialgebra.StructureVariety
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Low-Dimensional Classification of Hom-Associative Dialgebras (`arXiv:2305.04041v1`, Section 3)

Formalizes Section 3 (`\section{Classification in low dimensions}`, lines 459–1520) of
`main.tex` by Ahmed Zahari under standard Lean axioms only:
the structure-constant affine variety $\mathcal{H}d_n(K) \subseteq \mathbb{A}^{2n^3+n^2}$,
its $\mathrm{GL}_n(K)$-orbit correspondence with isomorphism classes, base-change conjugation
and $2$-dimensional complex Jordan normal form reduction of the twisting map $\alpha$, the
Case-1 printed typo in equation (486), concrete $2$-, $3$-, and $4$-dimensional Hom-associative
dialgebra builders with standing-hypothesis non-vacuity witnesses, and Case-2 disproofs of
Theorems 3.1, 3.2, and 3.3.

## Source correspondence

- `main.tex` (Section 3, lines 459–1520):
  - Structure-constant variety & $\mathrm{GL}_n$-orbits (lines 459–488, 668–694, 959–997):
    `card_lawSpace_vars`, `isClosed_homDialgebraVariety`, `isClosed_multHomDialgebraVariety`,
    `glOrbitEquivIsoClass`, `glOrbitEquivMultIsoClass`, `homDialgebraLocus_iff_five_poly_eqs`,
    `exists_equiv_of_conj_homMap`, `exists_equiv_jordan_fin2_complex`.
  - Printed equation (486) discrepancy (Case 1, line 486): `SatisfiesLiteralEq486`,
    `SatisfiesRepairedEq486`, `repairedEq486_of_mem_homDialgebraLocus`,
    `not_satisfiesLiteralEq486_hd2_1`.
  - Standing-hypothesis non-vacuity witnesses: `exists_nontrivial_homDialgebra_fin2_complex`,
    `exists_nontrivial_mult_homDialgebra_fin3_complex`,
    `exists_nontrivial_mult_homDialgebra_fin4_real`.
  - Disproof of Theorem 3.1 (`\label{Theo1}`, lines 503–630): `theo1Alpha`,
    `annihilatedBy2DListed_theo1Alpha`, `eigenTwoWitness2D_isEmpty_equiv_theo1`,
    `refute_theo1_completeness`, `refute_theo1_hd2_2_invalid`, `refute_theo1_hd2_6_invalid`.
  - Disproof of Theorem 3.2 (`\label{td2}`, lines 695–954): `td2Alpha`,
    `annihilatedBy3D4DListed_td2Alpha`, `eigenTwoWitness3D_isEmpty_equiv_td2`,
    `refute_td2_completeness`, `refute_td2_hd3_1_not_multiplicative`,
    `refute_td2_hd3_4_not_multiplicative`.
  - Disproof of Theorem 3.3 (`\label{td3}`, lines 998–1520): `td3Alpha`,
    `not_injective_td3Alpha`, `annihilatedBy3D4DListed_td3Alpha`,
    `idWitness4DReal_isEmpty_equiv_td3`, `eigenTwoWitness4DReal_isEmpty_equiv_td3`,
    `refute_td3_completeness`, `refute_td3_hd4_7_not_multiplicative`.
-/

public section

namespace Papers.arxiv_2305_04041

open Matrix

/-! ### 1. Structure-Constant Variety, $\mathrm{GL}_n$-Orbits, and Conjugation Invariants -/

/-- The ambient structure-constant affine space has dimension `2 * n ^ 3 + n ^ 2`. -/
theorem card_lawSpace_vars (n : ℕ) :
    Fintype.card (HomDialgebra.LawVar n) = 2 * n ^ 3 + n ^ 2 :=
  HomDialgebra.card_lawVar n

/-- The locus of Hom-associative dialgebra laws is Zariski-closed in structure-constant space. -/
theorem isClosed_homDialgebraVariety (K : Type*) [Field K] (n : ℕ) :
    @IsClosed _ (HomDialgebra.zariskiTopology K n) (HomDialgebra.homDialgebraLocus K n) :=
  HomDialgebra.isClosed_zariskiTopology_homDialgebraLocus n

/-- The locus of multiplicative Hom-associative dialgebra laws is Zariski-closed. -/
theorem isClosed_multHomDialgebraVariety (K : Type*) [Field K] (n : ℕ) :
    @IsClosed _ (HomDialgebra.zariskiTopology K n) (HomDialgebra.multHomDialgebraLocus K n) :=
  HomDialgebra.isClosed_zariskiTopology_multHomDialgebraLocus n

/-- Orbits of `GL_n(K)` on the Hom-dialgebra locus correspond bijectively to isomorphism classes. -/
noncomputable def glOrbitEquivIsoClass (K : Type*) [Field K] (n : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) K)
      (HomDialgebra.homDialgebraLocus K n) ≃
    Quotient (HomDialgebra.isoSetoid K n) :=
  HomDialgebra.orbitQuotientEquivIsoQuotient K n

theorem glOrbitEquivIsoClass_def (K : Type*) [Field K] (n : ℕ) :
    glOrbitEquivIsoClass K n = HomDialgebra.orbitQuotientEquivIsoQuotient K n := by rfl

@[simp]
theorem glOrbitEquivIsoClass_mk (K : Type*) [Field K] (n : ℕ)
    (c : HomDialgebra.homDialgebraLocus K n) :
    glOrbitEquivIsoClass K n (Quotient.mk'' c) = Quotient.mk (HomDialgebra.isoSetoid K n) c :=
  HomDialgebra.orbitQuotientEquivIsoQuotient_mk c

/-- Orbits of `GL_n(K)` on the multiplicative locus correspond to isomorphism classes. -/
noncomputable def glOrbitEquivMultIsoClass (K : Type*) [Field K] (n : ℕ) :
    MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) K)
      (HomDialgebra.multHomDialgebraLocus K n) ≃
    Quotient (HomDialgebra.multIsoSetoid K n) :=
  HomDialgebra.multOrbitQuotientEquivIsoQuotient K n

theorem glOrbitEquivMultIsoClass_def (K : Type*) [Field K] (n : ℕ) :
    glOrbitEquivMultIsoClass K n = HomDialgebra.multOrbitQuotientEquivIsoQuotient K n := by rfl

/-- Membership in the Hom-dialgebra variety is characterized by five cubic polynomial equations. -/
theorem homDialgebraLocus_iff_five_poly_eqs {R : Type*} [CommRing R] {n : ℕ}
    (γ δ : Fin n → Fin n → Fin n → R) (a : Matrix (Fin n) (Fin n) R) :
    (γ, δ, a) ∈ HomDialgebra.homDialgebraLocus R n ↔
      ∀ i j k r : Fin n,
        (∑ p, ∑ q, γ i j p * a q k * γ p q r = ∑ p, ∑ q, a p i * γ j k q * γ p q r) ∧
        (∑ p, ∑ q, γ i j p * a q k * γ p q r = ∑ p, ∑ q, a p i * δ j k q * γ p q r) ∧
        (∑ p, ∑ q, δ i j p * a q k * γ p q r = ∑ p, ∑ q, a p i * γ j k q * δ p q r) ∧
        (∑ p, ∑ q, γ i j p * a q k * δ p q r = ∑ p, ∑ q, a p i * δ j k q * δ p q r) ∧
        (∑ p, ∑ q, δ i j p * a q k * δ p q r = ∑ p, ∑ q, a p i * δ j k q * δ p q r) :=
  HomDialgebra.mem_homDialgebraLocus_iff_poly γ δ a

/-- Transporting a Hom-dialgebra by `g ∈ GL_n(R)` yields an isomorphic Hom-dialgebra with
conjugate structure map matrix and identical multiplicativity. -/
theorem exists_equiv_of_conj_homMap {R : Type*} [CommRing R] {n : ℕ}
    (H : HomDialgebra R (Fin n → R)) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ∃ H' : HomDialgebra R (Fin n → R),
      Nonempty (HomDialgebraEquiv H H') ∧
      (H'.IsMultiplicative ↔ H.IsMultiplicative) ∧
      H'.homMap = Matrix.toLin' (g.1 * LinearMap.toMatrix' H.homMap * (g⁻¹).1) := by
  refine ⟨H.transport (HomDialgebra.glLinearEquiv g), ⟨H.transportEquiv _⟩,
    H.isMultiplicative_transport_iff _, ?_⟩
  refine LinearMap.ext fun x ↦ ?_
  rw [HomDialgebra.toLin'_conj_gl, HomDialgebra.transport_homMap_apply]
  simp [Matrix.toLin'_toMatrix']

/-- Every complex number admits a complex square root. -/
private theorem exists_complex_sq (w : ℂ) : ∃ z : ℂ, z * z = w := by
  set r : ℝ := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  have hsq : w.re ^ 2 ≤ r ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg w.im]
  have hr_ge : |w.re| ≤ r := by
    have h1 : |w.re| ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using hsq
    exact (sq_le_sq₀ (abs_nonneg w.re) (Real.sqrt_nonneg _)).mp h1
  have hr_ge_re : w.re ≤ r := (le_abs_self w.re).trans hr_ge
  have hr_ge_neg : -w.re ≤ r := (neg_le_abs w.re).trans hr_ge
  have hu0 : 0 ≤ (r + w.re) / 2 := by linarith
  have hv0 : 0 ≤ (r - w.re) / 2 := by linarith
  set u : ℝ := Real.sqrt ((r + w.re) / 2)
  set v : ℝ := Real.sqrt ((r - w.re) / 2)
  have hprod : 2 * (u * v) = |w.im| := by
    have huv : (u * v) ^ 2 = (w.im / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0]
      have hr2 : r ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hpos : 0 ≤ u * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : u * v = |w.im / 2| := by
      have := congrArg Real.sqrt huv
      rwa [Real.sqrt_sq hpos, Real.sqrt_sq_eq_abs] at this
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  by_cases him : 0 ≤ w.im
  · refine ⟨⟨u, v⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re]
      have hu2 : u * u = (r + w.re) / 2 := Real.mul_self_sqrt hu0
      have hv2 : v * v = (r - w.re) / 2 := Real.mul_self_sqrt hv0
      linarith
    · simp only [Complex.mul_im]
      rw [abs_of_nonneg him] at hprod
      linarith
  · refine ⟨⟨u, -v⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re]
      have hu2 : u * u = (r + w.re) / 2 := Real.mul_self_sqrt hu0
      have hv2 : v * v = (r - w.re) / 2 := Real.mul_self_sqrt hv0
      linarith
    · simp only [Complex.mul_im]
      rw [abs_of_neg (lt_of_not_ge him)] at hprod
      linarith

/-- Every `2 × 2` complex matrix is conjugate in `GL_2(ℂ)` to a diagonal matrix or a
single Jordan block. -/
private theorem exists_conj_jordan_matrix_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      (∃ a b : ℂ, g.1 * M * (g⁻¹).1 = !![a, 0; 0, b]) ∨
      (∃ a : ℂ, g.1 * M * (g⁻¹).1 = !![a, 1; 0, a]) := by
  have mkGL : ∀ P Q : Matrix (Fin 2) (Fin 2) ℂ, P * Q = 1 → Q * P = 1 →
      ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℂ, g.1 = P ∧ (g⁻¹).1 = Q := fun P Q h1 h2 ↦
    ⟨⟨P, Q, h1, h2⟩, rfl, rfl⟩
  -- Helper: reduce any upper-triangular 2×2 matrix to diagonal or Jordan block.
  have upperReduce : ∀ a b u : ℂ,
      ∃ h : Matrix.GeneralLinearGroup (Fin 2) ℂ,
        (∃ a' b' : ℂ, h.1 * !![a, u; 0, b] * (h⁻¹).1 = !![a', 0; 0, b']) ∨
        (∃ a' : ℂ, h.1 * !![a, u; 0, b] * (h⁻¹).1 = !![a', 1; 0, a']) := by
    intro a b u
    by_cases hab : a = b
    · subst hab
      by_cases hu : u = 0
      · subst hu
        exact ⟨1, Or.inl ⟨a, a, by simp⟩⟩
      · obtain ⟨h, hh1, hh2⟩ := mkGL !![1, 0; 0, u] !![1, 0; 0, u⁻¹]
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [hu])
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [hu])
        refine ⟨h, Or.inr ⟨a, ?_⟩⟩
        rw [hh1, hh2]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
        field_simp [hu]
    · have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
      set t : ℂ := u / (a - b)
      obtain ⟨h, hh1, hh2⟩ := mkGL !![1, t; 0, 1] !![1, -t; 0, 1]
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      refine ⟨h, Or.inl ⟨a, b, ?_⟩⟩
      rw [hh1, hh2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, t]
      field_simp [hne]
      ring
  set p := M 0 0
  set q := M 0 1
  set r := M 1 0
  set s := M 1 1
  have hM : M = !![p, q; r, s] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hM]
  by_cases hr : r = 0
  · rw [hr]
    exact upperReduce p s q
  · -- Find an eigenvalue λ of !![p, q; r, s] via the quadratic formula.
    obtain ⟨d, hd⟩ := exists_complex_sq ((p - s) ^ 2 + 4 * q * r)
    set lam : ℂ := (p + s + d) / 2
    have hchar : (p - lam) * (s - lam) = q * r := by
      have hd2 : d ^ 2 = (p - s) ^ 2 + 4 * q * r := by simpa [sq] using hd
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      dsimp only [lam]
      field_simp [h2]
      linear_combination hd2
    set v : ℂ := (lam - s) / r
    -- Change of basis matrix P with first column (v, 1) and second column (1, 0).
    obtain ⟨k, hk1, hk2⟩ := mkGL !![0, 1; 1, -v] !![v, 1; 1, 0]
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    have htri : k.1 * !![p, q; r, s] * (k⁻¹).1 = !![lam, r; 0, p + s - lam] := by
      rw [hk1, hk2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, v]
      · field_simp [hr]; ring
      · field_simp [hr]
        linear_combination -hchar
      · field_simp [hr]; ring
    obtain ⟨h, hh⟩ := upperReduce lam (p + s - lam) r
    refine ⟨h * k, ?_⟩
    have hmul : (h * k).1 * !![p, q; r, s] * ((h * k)⁻¹).1 =
        h.1 * (k.1 * !![p, q; r, s] * (k⁻¹).1) * (h⁻¹).1 := by
      simp [Matrix.mul_assoc]
    rw [hmul, htri]
    exact hh

/-- Every 2-dimensional complex Hom-associative dialgebra is isomorphic (preserving
multiplicativity) to one whose twisting map is in diagonal or Jordan block normal form. -/
theorem exists_equiv_jordan_fin2_complex (H : HomDialgebra ℂ (Fin 2 → ℂ)) :
    ∃ H' : HomDialgebra ℂ (Fin 2 → ℂ),
      Nonempty (HomDialgebraEquiv H H') ∧
      (H'.IsMultiplicative ↔ H.IsMultiplicative) ∧
      ((∃ a b : ℂ, H'.homMap = Matrix.toLin' !![a, 0; 0, b]) ∨
       (∃ a : ℂ, H'.homMap = Matrix.toLin' !![a, 1; 0, a])) := by
  obtain ⟨g, hg⟩ := exists_conj_jordan_matrix_two (LinearMap.toMatrix' H.homMap)
  obtain ⟨H', he, hmult, hmap⟩ := exists_equiv_of_conj_homMap H g
  refine ⟨H', he, hmult, ?_⟩
  rcases hg with ⟨a, b, hab⟩ | ⟨a, ha⟩
  · left; exact ⟨a, b, hmap.trans (congrArg Matrix.toLin' hab)⟩
  · right; exact ⟨a, hmap.trans (congrArg Matrix.toLin' ha)⟩

/-- Conjugation-invariant polynomial identity satisfied by all listed 2D twisting maps. -/
def AnnihilatedBy2DListed {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (α : Module.End R A) : Prop :=
  ∀ x : A, ((((α - 1) ^ 2) * (α ^ 2) * (α + 1) : Module.End R A)) x = 0

theorem annihilatedBy2DListed_def {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (α : Module.End R A) :
    AnnihilatedBy2DListed α =
      ∀ x : A, ((((α - 1) ^ 2) * (α ^ 2) * (α + 1) : Module.End R A)) x = 0 := by rfl

@[simp]
theorem annihilatedBy2DListed_iff {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {α : Module.End R A} :
    AnnihilatedBy2DListed α ↔
      ∀ x : A, ((((α - 1) ^ 2) * (α ^ 2) * (α + 1) : Module.End R A)) x = 0 := by rfl

/-- Conjugation-invariant polynomial identity satisfied by all listed 3D and 4D twisting maps. -/
def AnnihilatedBy3D4DListed {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (α : Module.End R A) : Prop :=
  ∀ x : A, (((α ^ 2) * (α - 1) : Module.End R A)) x = 0

theorem annihilatedBy3D4DListed_def {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (α : Module.End R A) :
    AnnihilatedBy3D4DListed α =
      ∀ x : A, (((α ^ 2) * (α - 1) : Module.End R A)) x = 0 := by rfl

@[simp]
theorem annihilatedBy3D4DListed_iff {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {α : Module.End R A} :
    AnnihilatedBy3D4DListed α ↔
      ∀ x : A, (((α ^ 2) * (α - 1) : Module.End R A)) x = 0 := by rfl

/-- Intertwining a linear map preserves polynomial combinations `(α - id)^2 α^2 (α + id)`. -/
private theorem map_poly2D_of_equiv {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} (e : HomDialgebraEquiv H₁ H₂) (x : A) :
    e ((((((H₁.homMap : Module.End R A) - 1) ^ 2) *
        ((H₁.homMap : Module.End R A) ^ 2) *
        ((H₁.homMap : Module.End R A) + 1) : Module.End R A)) x) =
      ((((((H₂.homMap : Module.End R B) - 1) ^ 2) *
        ((H₂.homMap : Module.End R B) ^ 2) *
        ((H₂.homMap : Module.End R B) + 1) : Module.End R B)) (e x)) := by
  let α₁ : Module.End R A := H₁.homMap
  let α₂ : Module.End R B := H₂.homMap
  have hα : ∀ y : A, e (α₁ y) = α₂ (e y) := fun y ↦ e.map_homMap y
  have hsub : ∀ y : A, e ((α₁ - 1) y) = (α₂ - 1) (e y) := by
    intro y
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hα]
  have hadd : ∀ y : A, e ((α₁ + 1) y) = (α₂ + 1) (e y) := by
    intro y
    simp only [LinearMap.add_apply, one_apply_eq_self, map_add, hα]
  change e (((((α₁ - 1) ^ 2) * (α₁ ^ 2) * (α₁ + 1) : Module.End R A)) x) =
    ((((α₂ - 1) ^ 2) * (α₂ ^ 2) * (α₂ + 1) : Module.End R B)) (e x)
  simp only [mul_apply_eq_comp, sq, hsub, hα, hadd]

/-- Intertwining a linear map preserves `α^2 (α - id)`. -/
private theorem map_poly3D4D_of_equiv {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} (e : HomDialgebraEquiv H₁ H₂) (x : A) :
    e (((((H₁.homMap : Module.End R A) ^ 2) *
        ((H₁.homMap : Module.End R A) - 1) : Module.End R A)) x) =
      (((((H₂.homMap : Module.End R B) ^ 2) *
        ((H₂.homMap : Module.End R B) - 1) : Module.End R B)) (e x)) := by
  let α₁ : Module.End R A := H₁.homMap
  let α₂ : Module.End R B := H₂.homMap
  have hα : ∀ y : A, e (α₁ y) = α₂ (e y) := fun y ↦ e.map_homMap y
  have hsub : ∀ y : A, e ((α₁ - 1) y) = (α₂ - 1) (e y) := by
    intro y
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hα]
  change e ((((α₁ ^ 2) * (α₁ - 1) : Module.End R A)) x) =
    (((α₂ ^ 2) * (α₂ - 1) : Module.End R B)) (e x)
  simp only [mul_apply_eq_comp, sq, hα, hsub]

/-- `AnnihilatedBy2DListed` is an isomorphism invariant of Hom-associative dialgebras. -/
theorem equiv_annihilatedBy2DListed_iff {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} (e : HomDialgebraEquiv H₁ H₂) :
    AnnihilatedBy2DListed H₁.homMap ↔ AnnihilatedBy2DListed H₂.homMap := by
  constructor
  · intro h y
    have hx := h (e.symm y)
    have hmap := map_poly2D_of_equiv e (e.symm y)
    rw [hx, map_zero, e.apply_symm_apply] at hmap
    exact hmap.symm
  · intro h x
    exact e.injective ((map_poly2D_of_equiv e x).trans (by rw [h (e x), map_zero]))

/-- `AnnihilatedBy3D4DListed` is an isomorphism invariant of Hom-associative dialgebras. -/
theorem equiv_annihilatedBy3D4DListed_iff {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} (e : HomDialgebraEquiv H₁ H₂) :
    AnnihilatedBy3D4DListed H₁.homMap ↔ AnnihilatedBy3D4DListed H₂.homMap := by
  constructor
  · intro h y
    have hx := h (e.symm y)
    have hmap := map_poly3D4D_of_equiv e (e.symm y)
    rw [hx, map_zero, e.apply_symm_apply] at hmap
    exact hmap.symm
  · intro h x
    exact e.injective ((map_poly3D4D_of_equiv e x).trans (by rw [h (e x), map_zero]))

/-- Injectivity of the twisting map is an isomorphism invariant of Hom-associative dialgebras. -/
theorem equiv_homMap_injective_iff {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} (e : HomDialgebraEquiv H₁ H₂) :
    Function.Injective H₁.homMap ↔ Function.Injective H₂.homMap := by
  constructor
  · intro hinj y₁ y₂ hy
    have h1 : e (H₁.homMap (e.symm y₁)) = e (H₁.homMap (e.symm y₂)) := by
      simpa [e.map_homMap, e.apply_symm_apply] using hy
    exact e.symm.injective (hinj (e.injective h1))
  · intro hinj x₁ x₂ hx
    have h1 : H₂.homMap (e x₁) = H₂.homMap (e x₂) := by
      rw [← e.map_homMap, ← e.map_homMap, hx]
    exact e.injective (hinj h1)

/-- The literal fourth printed structure-constant equation, which has `γ j k q` on the right-hand
side instead of `δ j k q`. -/
def SatisfiesLiteralEq486 {R : Type*} [CommRing R] {n : ℕ}
    (c : HomDialgebra.LawSpace R n) : Prop :=
  ∀ i j k r : Fin n,
    ∑ p, ∑ q, c.1 i j p * c.2.2 q k * c.2.1 p q r =
      ∑ p, ∑ q, c.2.2 p i * c.1 j k q * c.2.1 p q r

theorem satisfiesLiteralEq486_def {R : Type*} [CommRing R] {n : ℕ}
    (c : HomDialgebra.LawSpace R n) :
    SatisfiesLiteralEq486 c =
      ∀ i j k r : Fin n,
        ∑ p, ∑ q, c.1 i j p * c.2.2 q k * c.2.1 p q r =
          ∑ p, ∑ q, c.2.2 p i * c.1 j k q * c.2.1 p q r := by rfl

@[simp]
theorem satisfiesLiteralEq486_iff {R : Type*} [CommRing R] {n : ℕ}
    {c : HomDialgebra.LawSpace R n} :
    SatisfiesLiteralEq486 c ↔
      ∀ i j k r : Fin n,
        ∑ p, ∑ q, c.1 i j p * c.2.2 q k * c.2.1 p q r =
          ∑ p, ∑ q, c.2.2 p i * c.1 j k q * c.2.1 p q r := by rfl

/-- The repaired fourth structure-constant equation matching `(x ⊣ y) ⊢ α(z) = α(x) ⊢ (y ⊢ z)`. -/
def SatisfiesRepairedEq486 {R : Type*} [CommRing R] {n : ℕ}
    (c : HomDialgebra.LawSpace R n) : Prop :=
  ∀ i j k r : Fin n,
    ∑ p, ∑ q, c.1 i j p * c.2.2 q k * c.2.1 p q r =
      ∑ p, ∑ q, c.2.2 p i * c.2.1 j k q * c.2.1 p q r

theorem satisfiesRepairedEq486_def {R : Type*} [CommRing R] {n : ℕ}
    (c : HomDialgebra.LawSpace R n) :
    SatisfiesRepairedEq486 c =
      ∀ i j k r : Fin n,
        ∑ p, ∑ q, c.1 i j p * c.2.2 q k * c.2.1 p q r =
          ∑ p, ∑ q, c.2.2 p i * c.2.1 j k q * c.2.1 p q r := by rfl

@[simp]
theorem satisfiesRepairedEq486_iff {R : Type*} [CommRing R] {n : ℕ}
    {c : HomDialgebra.LawSpace R n} :
    SatisfiesRepairedEq486 c ↔
      ∀ i j k r : Fin n,
        ∑ p, ∑ q, c.1 i j p * c.2.2 q k * c.2.1 p q r =
          ∑ p, ∑ q, c.2.2 p i * c.2.1 j k q * c.2.1 p q r := by rfl

/-- Every point of the Hom-dialgebra variety satisfies the repaired fourth polynomial equation. -/
theorem repairedEq486_of_mem_homDialgebraLocus {R : Type*} [CommRing R] {n : ℕ}
    {c : HomDialgebra.LawSpace R n} (hc : c ∈ HomDialgebra.homDialgebraLocus R n) :
    SatisfiesRepairedEq486 c := by
  rcases c with ⟨γ, δ, a⟩
  intro i j k r
  exact ((HomDialgebra.mem_homDialgebraLocus_iff_poly γ δ a).mp hc i j k r).2.2.2.1

/-! ### 2. Concrete 2D, 3D, and 4D Hom-Dialgebras and Non-Vacuity Witnesses -/

/-- Helper constructor for bilinear maps on `Fin n → R` from explicit coordinate formulas. -/
private def mkBilin {R : Type*} [CommRing R] {n : ℕ}
    (f : (Fin n → R) → (Fin n → R) → (Fin n → R))
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul₁ : ∀ (r : R) x y, f (r • x) y = r • f x y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₂ : ∀ (r : R) x y, f x (r • y) = r • f x y) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R f hadd₁ hsmul₁ hadd₂ hsmul₂

/-- Helper constructor for linear endomorphisms on `Fin n → R`. -/
private def mkLin {R : Type*} [CommRing R] {n : ℕ}
    (f : (Fin n → R) → (Fin n → R))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R) x, f (r • x) = r • f x) :
    (Fin n → R) →ₗ[R] (Fin n → R) :=
  { toFun := f, map_add' := hadd, map_smul' := hsmul }

/-- The first 2D complex Hom-associative dialgebra (`e₁ ⊣ e₁ = e₁`, `e₁ ⊣ e₂ = e₁`,
`e₂ ⊣ e₁ = e₂`, `e₂ ⊣ e₂ = e₂`, `e₁ ⊢ e₁ = e₁`, `e₁ ⊢ e₂ = e₂`, `e₂ ⊢ e₁ = e₁`,
`e₂ ⊢ e₂ = e₂`, `α = id`). -/
def hd2_1 : HomDialgebra ℂ (Fin 2 → ℂ) where
  leftMul := mkBilin (fun x y i ↦ (y 0 + y 1) * x i)
    (fun x₁ x₂ y ↦ by ext i; simp [mul_add])
    (fun r x y ↦ by ext i; simp; ring)
    (fun x y₁ y₂ ↦ by ext i; simp; ring)
    (fun r x y ↦ by ext i; simp; ring)
  rightMul := mkBilin (fun x y i ↦ (x 0 + x 1) * y i)
    (fun x₁ x₂ y ↦ by ext i; simp; ring)
    (fun r x y ↦ by ext i; simp; ring)
    (fun x y₁ y₂ ↦ by ext i; simp [mul_add])
    (fun r x y ↦ by ext i; simp; ring)
  homMap := LinearMap.id
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin] <;> ring
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin] <;> ring
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin] <;> ring
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin] <;> ring
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin] <;> ring

@[simp]
theorem hd2_1_leftMul_apply (x y : Fin 2 → ℂ) (i : Fin 2) :
    hd2_1.leftMul x y i = (y 0 + y 1) * x i := by rfl

@[simp]
theorem hd2_1_rightMul_apply (x y : Fin 2 → ℂ) (i : Fin 2) :
    hd2_1.rightMul x y i = (x 0 + x 1) * y i := by rfl

@[simp]
theorem hd2_1_homMap : hd2_1.homMap = LinearMap.id := by rfl

theorem isMultiplicative_hd2_1 : hd2_1.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem hd2_1_leftMul_ne_zero : hd2_1.leftMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ↦
    B (Pi.single 0 1) (Pi.single 0 1) 0) h
  simp at h0

theorem hd2_1_rightMul_ne_zero : hd2_1.rightMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ↦
    B (Pi.single 0 1) (Pi.single 0 1) 0) h
  simp at h0

theorem hd2_1_leftMul_ne_rightMul : hd2_1.leftMul ≠ hd2_1.rightMul := by
  intro h
  have h0 := congrArg (fun B : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ↦
    B (Pi.single 0 1) (Pi.single 1 1) 0) h
  simp at h0

/-- Concrete counterexample showing the literal fourth printed equation differs from the fourth
Hom-dialgebra axiom: the valid multiplicative algebra `hd2_1` violates it. -/
theorem not_satisfiesLiteralEq486_hd2_1 :
    hd2_1.toLawSpace ∈ HomDialgebra.multHomDialgebraLocus ℂ 2 ∧
    SatisfiesRepairedEq486 hd2_1.toLawSpace ∧
    ¬ SatisfiesLiteralEq486 hd2_1.toLawSpace := by
  have hmem : hd2_1.toLawSpace ∈ HomDialgebra.multHomDialgebraLocus ℂ 2 :=
    (HomDialgebra.toLawSpace_mem_multHomDialgebraLocus_iff hd2_1).mpr isMultiplicative_hd2_1
  refine ⟨hmem, repairedEq486_of_mem_homDialgebraLocus
    (HomDialgebra.multHomDialgebraLocus_subset_homDialgebraLocus 2 hmem), ?_⟩
  intro hlit
  have h := hlit 0 0 1 1
  simp only [Fin.sum_univ_two, HomDialgebra.toLawSpace_fst, HomDialgebra.toLawSpace_snd_fst,
    HomDialgebra.toLawSpace_snd_snd, HomDialgebra.bilinearEquivStructConsts_apply,
    hd2_1_leftMul_apply, hd2_1_rightMul_apply, hd2_1_homMap, LinearMap.toMatrix'_id,
    Matrix.one_apply, Pi.single_apply] at h
  norm_num at h

/-- The fourth 2D complex Hom-associative dialgebra (`e₁ ⊣ e₂ = e₁`, `e₂ ⊣ e₂ = e₁ + e₂`,
`⊢ = ⊣`, `α(e₁) = e₁`, `α(e₂) = e₁ + e₂`), having a non-diagonalizable Jordan block. -/
def hd2_4 : HomDialgebra ℂ (Fin 2 → ℂ) where
  leftMul := mkBilin (fun x y ↦ ![((x 0 + x 1) * y 1), x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  rightMul := mkBilin (fun x y ↦ ![((x 0 + x 1) * y 1), x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  homMap := mkLin (fun x ↦ ![x 0 + x 1, x 1])
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x ↦ by ext i; fin_cases i <;> simp; ring)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin] <;> ring
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin] <;> ring
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin] <;> ring
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin] <;> ring
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin] <;> ring

@[simp]
theorem hd2_4_leftMul_apply (x y : Fin 2 → ℂ) :
    hd2_4.leftMul x y = ![((x 0 + x 1) * y 1), x 1 * y 1] := by rfl

@[simp]
theorem hd2_4_rightMul_apply (x y : Fin 2 → ℂ) :
    hd2_4.rightMul x y = ![((x 0 + x 1) * y 1), x 1 * y 1] := by rfl

@[simp]
theorem hd2_4_homMap_apply (x : Fin 2 → ℂ) :
    hd2_4.homMap x = ![x 0 + x 1, x 1] := by rfl

theorem isMultiplicative_hd2_4 : hd2_4.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  constructor <;> intro x y <;> ext i <;> fin_cases i <;> simp <;> ring

/-- Raw left product of the second listed 2D table (`e₁ ⊣ e₂ = e₂`, `e₂ ⊣ e₁ = e₁`). -/
def hd2_2Left : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  mkBilin (fun x y ↦ ![x 1 * y 0, x 0 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- Raw right product of the second listed 2D table (`e₁ ⊢ e₁ = e₁`, `e₂ ⊢ e₁ = e₁`). -/
def hd2_2Right : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  mkBilin (fun x y ↦ ![(x 0 + x 1) * y 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)

/-- Twisting map of the second listed 2D table (`α(e₂) = e₁`, `α(e₁) = 0`). -/
def hd2_2Alpha : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  mkLin (fun x ↦ ![x 1, 0])
    (fun x y ↦ by ext i; fin_cases i <;> simp)
    (fun r x ↦ by ext i; fin_cases i <;> simp)

@[simp]
theorem hd2_2Left_apply (x y : Fin 2 → ℂ) :
    hd2_2Left x y = ![x 1 * y 0, x 0 * y 1] := by rfl

@[simp]
theorem hd2_2Right_apply (x y : Fin 2 → ℂ) :
    hd2_2Right x y = ![(x 0 + x 1) * y 0, 0] := by rfl

@[simp]
theorem hd2_2Alpha_apply (x : Fin 2 → ℂ) :
    hd2_2Alpha x = ![x 1, 0] := by rfl

/-- Raw left product of the sixth listed 2D table (`e₁ ⊣ e₂ = e₁`, `e₂ ⊣ e₂ = e₂`). -/
def hd2_6Left : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  mkBilin (fun x y ↦ ![x 0 * y 1, x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- Raw right product of the sixth listed 2D table (`e₂ ⊢ e₁ = e₁`, `e₂ ⊢ e₂ = e₁`). -/
def hd2_6Right : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  mkBilin (fun x y ↦ ![x 1 * (y 0 + y 1), 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)

/-- Twisting map of the sixth listed 2D table (`α = id`). -/
def hd2_6Alpha : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.id

@[simp]
theorem hd2_6Left_apply (x y : Fin 2 → ℂ) :
    hd2_6Left x y = ![x 0 * y 1, x 1 * y 1] := by rfl

@[simp]
theorem hd2_6Right_apply (x y : Fin 2 → ℂ) :
    hd2_6Right x y = ![x 1 * (y 0 + y 1), 0] := by rfl

@[simp]
theorem hd2_6Alpha_def : hd2_6Alpha = LinearMap.id := by rfl

/-- Concrete 2D complex multiplicative Hom-associative dialgebra with eigenvalue `2`
(`e₁ ⊣ e₁ = e₁ ⊢ e₁ = e₁`, `α(e₁) = e₁`, `α(e₂) = 2 e₂`). -/
def eigenTwoWitness2D : HomDialgebra ℂ (Fin 2 → ℂ) where
  leftMul := mkBilin (fun x y ↦ ![x 0 * y 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  rightMul := mkBilin (fun x y ↦ ![x 0 * y 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  homMap := mkLin (fun x ↦ ![x 0, 2 * x 1])
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x ↦ by ext i; fin_cases i <;> simp; ring)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring

@[simp]
theorem eigenTwoWitness2D_leftMul_apply (x y : Fin 2 → ℂ) :
    eigenTwoWitness2D.leftMul x y = ![x 0 * y 0, 0] := by rfl

@[simp]
theorem eigenTwoWitness2D_rightMul_apply (x y : Fin 2 → ℂ) :
    eigenTwoWitness2D.rightMul x y = ![x 0 * y 0, 0] := by rfl

@[simp]
theorem eigenTwoWitness2D_homMap_apply (x : Fin 2 → ℂ) :
    eigenTwoWitness2D.homMap x = ![x 0, 2 * x 1] := by rfl

theorem isMultiplicative_eigenTwoWitness2D : eigenTwoWitness2D.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  constructor <;> intro x y <;> ext i <;> fin_cases i <;> simp

theorem eigenTwoWitness2D_leftMul_ne_zero : eigenTwoWitness2D.leftMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ↦
    B ![1, 0] ![1, 0] 0) h
  simp at h0

theorem eigenTwoWitness2D_rightMul_ne_zero : eigenTwoWitness2D.rightMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ↦
    B ![1, 0] ![1, 0] 0) h
  simp at h0

theorem eigenTwoWitness2D_homMap_bijective : Function.Bijective eigenTwoWitness2D.homMap := by
  constructor
  · intro x y h
    ext i; fin_cases i
    · simpa using congrFun h 0
    · have h1 : 2 * x 1 = 2 * y 1 := by simpa using congrFun h 1
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1
  · intro y
    refine ⟨![y 0, y 1 / 2], ?_⟩
    ext i; fin_cases i <;> simp; ring

/-- The first listed 3D complex Hom-associative dialgebra (`e₂ ⊣ e₂ = e₂ ⊣ e₃ = e₃ ⊣ e₂ = e₁`,
`e₃ ⊣ e₃ = e₂`, `e₂ ⊢ e₂ = e₂ ⊢ e₃ = e₃ ⊢ e₃ = e₁`, `α(e₂) = e₁`), which is non-multiplicative. -/
def hd3_1 : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := mkBilin (fun x y ↦ ![x 1 * y 1 + x 1 * y 2 + x 2 * y 1, x 2 * y 2, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  rightMul := mkBilin (fun x y ↦ ![x 1 * y 1 + x 1 * y 2 + x 2 * y 2, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  homMap := mkLin (fun x ↦ ![x 1, 0, 0])
    (fun x y ↦ by ext i; fin_cases i <;> simp)
    (fun r x ↦ by ext i; fin_cases i <;> simp)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]

@[simp]
theorem hd3_1_leftMul_apply (x y : Fin 3 → ℂ) :
    hd3_1.leftMul x y = ![x 1 * y 1 + x 1 * y 2 + x 2 * y 1, x 2 * y 2, 0] := by rfl

@[simp]
theorem hd3_1_rightMul_apply (x y : Fin 3 → ℂ) :
    hd3_1.rightMul x y = ![x 1 * y 1 + x 1 * y 2 + x 2 * y 2, 0, 0] := by rfl

@[simp]
theorem hd3_1_homMap_apply (x : Fin 3 → ℂ) :
    hd3_1.homMap x = ![x 1, 0, 0] := by rfl

/-- The fourth listed 3D complex Hom-associative dialgebra (`e₂ ⊣ e₂ = e₂ ⊣ e₃ = e₃ ⊣ e₂ =
e₃ ⊣ e₃ = e₁`, `e₂ ⊢ e₂ = e₂ ⊢ e₃ = e₃ ⊢ e₃ = e₁`, `α(e₁) = e₁`), which is non-multiplicative. -/
def hd3_4 : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := mkBilin (fun x y ↦ ![x 1 * y 1 + x 1 * y 2 + x 2 * y 1 + x 2 * y 2, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  rightMul := mkBilin (fun x y ↦ ![x 1 * y 1 + x 1 * y 2 + x 2 * y 2, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  homMap := mkLin (fun x ↦ ![x 0, 0, 0])
    (fun x y ↦ by ext i; fin_cases i <;> simp)
    (fun r x ↦ by ext i; fin_cases i <;> simp)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]

@[simp]
theorem hd3_4_leftMul_apply (x y : Fin 3 → ℂ) :
    hd3_4.leftMul x y = ![x 1 * y 1 + x 1 * y 2 + x 2 * y 1 + x 2 * y 2, 0, 0] := by rfl

@[simp]
theorem hd3_4_rightMul_apply (x y : Fin 3 → ℂ) :
    hd3_4.rightMul x y = ![x 1 * y 1 + x 1 * y 2 + x 2 * y 2, 0, 0] := by rfl

@[simp]
theorem hd3_4_homMap_apply (x : Fin 3 → ℂ) :
    hd3_4.homMap x = ![x 0, 0, 0] := by rfl

/-- The fifth listed 3D complex multiplicative Hom-associative dialgebra (`e₁ ⊣ e₁ = e₁`,
`e₂ ⊣ e₂ = e₂`, `e₃ ⊣ e₂ = e₂`, `e₁ ⊢ e₁ = e₁`, `e₂ ⊢ e₂ = e₂`, `α(e₁) = e₁`). -/
def hd3_5 : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := mkBilin (fun x y ↦ ![x 0 * y 0, (x 1 + x 2) * y 1, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  rightMul := mkBilin (fun x y ↦ ![x 0 * y 0, x 1 * y 1, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  homMap := mkLin (fun x ↦ ![x 0, 0, 0])
    (fun x y ↦ by ext i; fin_cases i <;> simp)
    (fun r x ↦ by ext i; fin_cases i <;> simp)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring

@[simp]
theorem hd3_5_leftMul_apply (x y : Fin 3 → ℂ) :
    hd3_5.leftMul x y = ![x 0 * y 0, (x 1 + x 2) * y 1, 0] := by rfl

@[simp]
theorem hd3_5_rightMul_apply (x y : Fin 3 → ℂ) :
    hd3_5.rightMul x y = ![x 0 * y 0, x 1 * y 1, 0] := by rfl

@[simp]
theorem hd3_5_homMap_apply (x : Fin 3 → ℂ) :
    hd3_5.homMap x = ![x 0, 0, 0] := by rfl

theorem isMultiplicative_hd3_5 : hd3_5.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  constructor <;> intro x y <;> ext i <;> fin_cases i <;> simp

/-- Concrete 3D complex multiplicative Hom-associative dialgebra with eigenvalue `2`
(`e₁ ⊣ e₁ = e₁ ⊢ e₁ = e₁`, `α(e₁) = e₁`, `α(e₂) = 2 e₂`, `α(e₃) = e₃`). -/
def eigenTwoWitness3D : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := mkBilin (fun x y ↦ ![x 0 * y 0, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  rightMul := mkBilin (fun x y ↦ ![x 0 * y 0, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  homMap := mkLin (fun x ↦ ![x 0, 2 * x 1, x 2])
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x ↦ by ext i; fin_cases i <;> simp; ring)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring

@[simp]
theorem eigenTwoWitness3D_leftMul_apply (x y : Fin 3 → ℂ) :
    eigenTwoWitness3D.leftMul x y = ![x 0 * y 0, 0, 0] := by rfl

@[simp]
theorem eigenTwoWitness3D_rightMul_apply (x y : Fin 3 → ℂ) :
    eigenTwoWitness3D.rightMul x y = ![x 0 * y 0, 0, 0] := by rfl

@[simp]
theorem eigenTwoWitness3D_homMap_apply (x : Fin 3 → ℂ) :
    eigenTwoWitness3D.homMap x = ![x 0, 2 * x 1, x 2] := by rfl

theorem isMultiplicative_eigenTwoWitness3D : eigenTwoWitness3D.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  constructor <;> intro x y <;> ext i <;> fin_cases i <;> simp

theorem eigenTwoWitness3D_leftMul_ne_zero : eigenTwoWitness3D.leftMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦
    B ![1, 0, 0] ![1, 0, 0] 0) h
  simp at h0

theorem eigenTwoWitness3D_rightMul_ne_zero : eigenTwoWitness3D.rightMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦
    B ![1, 0, 0] ![1, 0, 0] 0) h
  simp at h0

theorem eigenTwoWitness3D_homMap_bijective : Function.Bijective eigenTwoWitness3D.homMap := by
  constructor
  · intro x y h
    ext i; fin_cases i
    · simpa using congrFun h 0
    · have h1 : 2 * x 1 = 2 * y 1 := by simpa using congrFun h 1
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1
    · simpa using congrFun h 2
  · intro y
    refine ⟨![y 0, y 1 / 2, y 2], ?_⟩
    ext i; fin_cases i <;> simp; ring

/-- Componentwise real 4D associative algebra viewed as a unital multiplicative
Hom-associative dialgebra with `α = id`. -/
def idWitness4DReal : HomDialgebra ℝ (Fin 4 → ℝ) where
  leftMul := mkBilin (fun x y i ↦ x i * y i)
    (fun x₁ x₂ y ↦ by ext i; simp [add_mul])
    (fun r x y ↦ by ext i; simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext i; simp [mul_add])
    (fun r x y ↦ by ext i; simp; ring)
  rightMul := mkBilin (fun x y i ↦ x i * y i)
    (fun x₁ x₂ y ↦ by ext i; simp [add_mul])
    (fun r x y ↦ by ext i; simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext i; simp [mul_add])
    (fun r x y ↦ by ext i; simp; ring)
  homMap := LinearMap.id
  left_left_homAssoc' x y z := by ext i; simp [mkBilin, mul_assoc]
  left_right_homAssoc' x y z := by ext i; simp [mkBilin, mul_assoc]
  right_left_homAssoc' x y z := by ext i; simp [mkBilin, mul_assoc]
  left_right_right_homAssoc' x y z := by ext i; simp [mkBilin, mul_assoc]
  right_right_homAssoc' x y z := by ext i; simp [mkBilin, mul_assoc]

@[simp]
theorem idWitness4DReal_leftMul_apply (x y : Fin 4 → ℝ) (i : Fin 4) :
    idWitness4DReal.leftMul x y i = x i * y i := by rfl

@[simp]
theorem idWitness4DReal_rightMul_apply (x y : Fin 4 → ℝ) (i : Fin 4) :
    idWitness4DReal.rightMul x y i = x i * y i := by rfl

@[simp]
theorem idWitness4DReal_homMap : idWitness4DReal.homMap = LinearMap.id := by rfl

theorem isMultiplicative_idWitness4DReal : idWitness4DReal.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem isStrictBarUnit_idWitness4DReal : idWitness4DReal.IsStrictBarUnit (fun _ ↦ 1) := by
  rw [HomDialgebra.isStrictBarUnit_iff]
  intro x
  exact ⟨by ext i; simp, by ext i; simp, rfl⟩

theorem idWitness4DReal_leftMul_ne_zero : idWitness4DReal.leftMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) ↦
    B (fun _ ↦ 1) (fun _ ↦ 1) 0) h
  simp at h0

theorem idWitness4DReal_rightMul_ne_zero : idWitness4DReal.rightMul ≠ 0 := by
  intro h
  have h0 := congrArg (fun B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) ↦
    B (fun _ ↦ 1) (fun _ ↦ 1) 0) h
  simp at h0

theorem idWitness4DReal_homMap_bijective : Function.Bijective idWitness4DReal.homMap :=
  Function.bijective_id

/-- Concrete 4D real multiplicative Hom-associative dialgebra with eigenvalue `2`
(`e₁ ⊣ e₁ = e₁ ⊢ e₁ = e₁`, `α(e₁) = e₁`, `α(e₂) = 2 e₂`, `α(e₃) = e₃`, `α(e₄) = e₄`). -/
def eigenTwoWitness4DReal : HomDialgebra ℝ (Fin 4 → ℝ) where
  leftMul := mkBilin (fun x y ↦ ![x 0 * y 0, 0, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  rightMul := mkBilin (fun x y ↦ ![x 0 * y 0, 0, 0, 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp; ring)
  homMap := mkLin (fun x ↦ ![x 0, 2 * x 1, x 2, x 3])
    (fun x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r x ↦ by ext i; fin_cases i <;> simp; ring)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]; ring

@[simp]
theorem eigenTwoWitness4DReal_leftMul_apply (x y : Fin 4 → ℝ) :
    eigenTwoWitness4DReal.leftMul x y = ![x 0 * y 0, 0, 0, 0] := by rfl

@[simp]
theorem eigenTwoWitness4DReal_rightMul_apply (x y : Fin 4 → ℝ) :
    eigenTwoWitness4DReal.rightMul x y = ![x 0 * y 0, 0, 0, 0] := by rfl

@[simp]
theorem eigenTwoWitness4DReal_homMap_apply (x : Fin 4 → ℝ) :
    eigenTwoWitness4DReal.homMap x = ![x 0, 2 * x 1, x 2, x 3] := by rfl

theorem isMultiplicative_eigenTwoWitness4DReal : eigenTwoWitness4DReal.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  constructor <;> intro x y <;> ext i <;> fin_cases i <;> simp

/-- The seventh listed 4D real Hom-associative dialgebra, which satisfies the Hom-dialgebra
axioms yet fails multiplicativity (`α(e₃ ⊢ e₂) = e₂ ≠ 0 = α(e₃) ⊢ α(e₂)`). -/
def hd4_7Real : HomDialgebra ℝ (Fin 4 → ℝ) where
  leftMul := mkBilin
    (fun x y ↦ ![0, x 3 * y 3, 0,
      x 1 * y 2 + x 2 * y 1 + x 2 * y 3 + x 3 * y 2 + x 3 * y 3])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  rightMul := mkBilin
    (fun x y ↦ ![0, x 2 * y 1 + x 2 * y 3 + x 3 * y 2 + x 3 * y 3, 0,
      x 2 * y 3 + x 3 * y 2 + x 3 * y 3])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
  homMap := mkLin (fun x ↦ ![x 0, x 1, 0, 0])
    (fun x y ↦ by ext i; fin_cases i <;> simp)
    (fun r x ↦ by ext i; fin_cases i <;> simp)
  left_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  left_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  right_left_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  left_right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]
  right_right_homAssoc' x y z := by ext i; fin_cases i <;> simp [mkBilin, mkLin]

@[simp]
theorem hd4_7Real_rightMul_apply (x y : Fin 4 → ℝ) :
    hd4_7Real.rightMul x y = ![0, x 2 * y 1 + x 2 * y 3 + x 3 * y 2 + x 3 * y 3, 0,
      x 2 * y 3 + x 3 * y 2 + x 3 * y 3] := by rfl

@[simp]
theorem hd4_7Real_homMap_apply (x : Fin 4 → ℝ) :
    hd4_7Real.homMap x = ![x 0, x 1, 0, 0] := by rfl

/-- Standing-hypothesis non-vacuity for 2-dimensional complex Hom-associative dialgebras. -/
theorem exists_nontrivial_homDialgebra_fin2_complex :
    ∃ H : HomDialgebra ℂ (Fin 2 → ℂ),
      H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧
      H.leftMul ≠ H.rightMul ∧ Function.Bijective H.homMap :=
  ⟨hd2_1, isMultiplicative_hd2_1, hd2_1_leftMul_ne_zero, hd2_1_rightMul_ne_zero,
    hd2_1_leftMul_ne_rightMul, Function.bijective_id⟩

/-- Standing-hypothesis non-vacuity for 3-dimensional complex multiplicative Hom-dialgebras
(covering both distinct products `hd3_5` and bijective twisting map `eigenTwoWitness3D`). -/
theorem exists_nontrivial_mult_homDialgebra_fin3_complex :
    (∃ H : HomDialgebra ℂ (Fin 3 → ℂ),
      H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧ H.leftMul ≠ H.rightMul) ∧
    (∃ H : HomDialgebra ℂ (Fin 3 → ℂ),
      H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧ Function.Bijective H.homMap) := by
  refine ⟨⟨hd3_5, isMultiplicative_hd3_5, ?_, ?_, ?_⟩,
    ⟨eigenTwoWitness3D, isMultiplicative_eigenTwoWitness3D,
      eigenTwoWitness3D_leftMul_ne_zero, eigenTwoWitness3D_rightMul_ne_zero,
      eigenTwoWitness3D_homMap_bijective⟩⟩
  · intro h
    have h0 := congrArg (fun B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦
      B ![1, 0, 0] ![1, 0, 0] 0) h
    simp at h0
  · intro h
    have h0 := congrArg (fun B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦
      B ![1, 0, 0] ![1, 0, 0] 0) h
    simp at h0
  · intro h
    have h0 := congrArg (fun B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦
      B ![0, 0, 1] ![0, 1, 0] 1) h
    simp at h0

/-- Standing-hypothesis non-vacuity for 4-dimensional real multiplicative Hom-dialgebras. -/
theorem exists_nontrivial_mult_homDialgebra_fin4_real :
    ∃ H : HomDialgebra ℝ (Fin 4 → ℝ),
      H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧ Function.Bijective H.homMap :=
  ⟨idWitness4DReal, isMultiplicative_idWitness4DReal, idWitness4DReal_leftMul_ne_zero,
    idWitness4DReal_rightMul_ne_zero, idWitness4DReal_homMap_bijective⟩

/-! ### 3. Case-2 Disproofs of the 2D, 3D, and 4D Classification Theorems -/

/-- Exact twisting maps of the nine listed 2D complex Hom-associative dialgebra families
(0-indexed: index `0` corresponds to the first family and index `8` to the ninth). -/
def theo1Alpha (idx : Fin 9) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  match idx with
  | ⟨0, _⟩ => LinearMap.id
  | ⟨1, _⟩ => Matrix.toLin' !![0, 1; 0, 0]
  | ⟨2, _⟩ => Matrix.toLin' !![-1, 1; 0, 1]
  | ⟨3, _⟩ => Matrix.toLin' !![1, 1; 0, 1]
  | ⟨4, _⟩ => Matrix.toLin' !![0, 1; 0, 0]
  | ⟨5, _⟩ => LinearMap.id
  | ⟨6, _⟩ => LinearMap.id
  | ⟨7, _⟩ => Matrix.toLin' !![0, 1; 0, 0]
  | ⟨8, _⟩ => Matrix.toLin' !![1, 1; 0, 1]

theorem theo1Alpha_def : theo1Alpha = fun idx : Fin 9 ↦
    match idx with
    | ⟨0, _⟩ => LinearMap.id
    | ⟨1, _⟩ => Matrix.toLin' !![0, 1; 0, 0]
    | ⟨2, _⟩ => Matrix.toLin' !![-1, 1; 0, 1]
    | ⟨3, _⟩ => Matrix.toLin' !![1, 1; 0, 1]
    | ⟨4, _⟩ => Matrix.toLin' !![0, 1; 0, 0]
    | ⟨5, _⟩ => LinearMap.id
    | ⟨6, _⟩ => LinearMap.id
    | ⟨7, _⟩ => Matrix.toLin' !![0, 1; 0, 0]
    | ⟨8, _⟩ => Matrix.toLin' !![1, 1; 0, 1] := by rfl

/-- Every one of the nine listed 2D twisting maps satisfies `(α - id)^2 α^2 (α + id) = 0`. -/
theorem annihilatedBy2DListed_theo1Alpha (idx : Fin 9) :
    AnnihilatedBy2DListed (theo1Alpha idx) := by
  intro x
  fin_cases idx <;>
    (ext i; fin_cases i <;>
      simp [theo1Alpha, sq, mul_apply_eq_comp, one_apply_eq_self,
        Matrix.toLin'_apply, vecHead, vecTail])

/-- The 2D witness with eigenvalue `2` fails the annihilating polynomial of the nine listed
twisting maps. -/
theorem not_annihilatedBy2DListed_eigenTwoWitness2D :
    ¬ AnnihilatedBy2DListed eigenTwoWitness2D.homMap := by
  intro h
  have h1 := congrFun (h ![0, 1]) 1
  simp [sq, mul_apply_eq_comp, one_apply_eq_self] at h1
  norm_num at h1

/-- `eigenTwoWitness2D` is not isomorphic to any 2D complex Hom-associative dialgebra whose
twisting map belongs to the nine listed 2D families. -/
theorem eigenTwoWitness2D_isEmpty_equiv_theo1 (idx : Fin 9)
    (H' : HomDialgebra ℂ (Fin 2 → ℂ)) (hα : H'.homMap = theo1Alpha idx) :
    IsEmpty (HomDialgebraEquiv eigenTwoWitness2D H') := by
  refine ⟨fun e ↦ not_annihilatedBy2DListed_eigenTwoWitness2D ?_⟩
  rw [equiv_annihilatedBy2DListed_iff e, hα]
  exact annihilatedBy2DListed_theo1Alpha idx

/-- Disproof of completeness for the 2-dimensional complex classification under all standing
and local hypotheses (even restricted to multiplicative, nonzero-product, invertible-`α`
algebras). -/
theorem refute_theo1_completeness :
    ¬ ∀ H : HomDialgebra ℂ (Fin 2 → ℂ),
      H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 → Function.Bijective H.homMap →
      ∃ (idx : Fin 9) (H' : HomDialgebra ℂ (Fin 2 → ℂ)),
        H'.homMap = theo1Alpha idx ∧ Nonempty (HomDialgebraEquiv H H') := by
  intro hall
  obtain ⟨idx, H', hα, ⟨e⟩⟩ := hall eigenTwoWitness2D isMultiplicative_eigenTwoWitness2D
    eigenTwoWitness2D_leftMul_ne_zero eigenTwoWitness2D_rightMul_ne_zero
    eigenTwoWitness2D_homMap_bijective
  exact (eigenTwoWitness2D_isEmpty_equiv_theo1 idx H' hα).false e

/-- The second listed 2D table fails the Hom-associative dialgebra axioms over `ℂ`. -/
theorem refute_theo1_hd2_2_invalid :
    ¬ IsHomDialgebra hd2_2Left hd2_2Right hd2_2Alpha := by
  intro h
  have h1 := (isHomDialgebra_iff.mp h).1 ![0, 1] ![1, 0] ![0, 1]
  have hc := congrFun h1 1
  simp at hc

/-- The sixth listed 2D table fails the Hom-associative dialgebra axioms over `ℂ`. -/
theorem refute_theo1_hd2_6_invalid :
    ¬ IsHomDialgebra hd2_6Left hd2_6Right hd2_6Alpha := by
  intro h
  have h2 := (isHomDialgebra_iff.mp h).2.1 ![1, 0] ![0, 1] ![0, 1]
  have hc := congrFun h2 0
  simp at hc

/-- Exact twisting maps of the fourteen listed 3D complex Hom-associative dialgebra families. -/
def td2Alpha (idx : Fin 14) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  match idx with
  | ⟨0, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨2, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨3, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  | ⟨4, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  | ⟨5, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨6, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  | ⟨7, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  | ⟨8, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  | ⟨9, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨10, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨11, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨12, _⟩ => LinearMap.id
  | ⟨13, _⟩ => Matrix.toLin' !![0, 0, 0; 0, 1, 0; 0, 0, 0]

theorem td2Alpha_def : td2Alpha = fun idx : Fin 14 ↦
    match idx with
    | ⟨0, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | ⟨1, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | ⟨2, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | ⟨3, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    | ⟨4, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    | ⟨5, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | ⟨6, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    | ⟨7, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    | ⟨8, _⟩ => Matrix.toLin' !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    | ⟨9, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | ⟨10, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | ⟨11, _⟩ => Matrix.toLin' !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | ⟨12, _⟩ => LinearMap.id
    | ⟨13, _⟩ => Matrix.toLin' !![0, 0, 0; 0, 1, 0; 0, 0, 0] := by rfl

/-- Every one of the fourteen listed 3D twisting maps satisfies `α^2 (α - id) = 0`. -/
theorem annihilatedBy3D4DListed_td2Alpha (idx : Fin 14) :
    AnnihilatedBy3D4DListed (td2Alpha idx) := by
  intro x
  fin_cases idx <;>
    (ext i; fin_cases i <;>
      simp [td2Alpha, sq, mul_apply_eq_comp, one_apply_eq_self,
        Matrix.toLin'_apply, vecHead, vecTail])

/-- The 3D witness with eigenvalue `2` fails the annihilating polynomial of the fourteen listed
3D twisting maps. -/
theorem not_annihilatedBy3D4DListed_eigenTwoWitness3D :
    ¬ AnnihilatedBy3D4DListed eigenTwoWitness3D.homMap := by
  intro h
  have h1 := congrFun (h ![0, 1, 0]) 1
  simp [sq, mul_apply_eq_comp, one_apply_eq_self] at h1
  norm_num at h1

/-- `eigenTwoWitness3D` is not isomorphic to any 3D complex Hom-associative dialgebra whose
twisting map belongs to the fourteen listed 3D families. -/
theorem eigenTwoWitness3D_isEmpty_equiv_td2 (idx : Fin 14)
    (H' : HomDialgebra ℂ (Fin 3 → ℂ)) (hα : H'.homMap = td2Alpha idx) :
    IsEmpty (HomDialgebraEquiv eigenTwoWitness3D H') := by
  refine ⟨fun e ↦ not_annihilatedBy3D4DListed_eigenTwoWitness3D ?_⟩
  rw [equiv_annihilatedBy3D4DListed_iff e, hα]
  exact annihilatedBy3D4DListed_td2Alpha idx

/-- Disproof of completeness for the 3-dimensional complex multiplicative classification under
all standing and local hypotheses. -/
theorem refute_td2_completeness :
    ¬ ∀ H : HomDialgebra ℂ (Fin 3 → ℂ),
      H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 → Function.Bijective H.homMap →
      ∃ (idx : Fin 14) (H' : HomDialgebra ℂ (Fin 3 → ℂ)),
        H'.homMap = td2Alpha idx ∧ Nonempty (HomDialgebraEquiv H H') := by
  intro hall
  obtain ⟨idx, H', hα, ⟨e⟩⟩ := hall eigenTwoWitness3D isMultiplicative_eigenTwoWitness3D
    eigenTwoWitness3D_leftMul_ne_zero eigenTwoWitness3D_rightMul_ne_zero
    eigenTwoWitness3D_homMap_bijective
  exact (eigenTwoWitness3D_isEmpty_equiv_td2 idx H' hα).false e

/-- The first listed 3D table fails multiplicativity (`α(e₃ ⊣ e₃) = e₁ ≠ 0 = α(e₃) ⊣ α(e₃)`). -/
theorem refute_td2_hd3_1_not_multiplicative : ¬ hd3_1.IsMultiplicative := by
  intro h
  have hL := (HomDialgebra.isMultiplicative_iff.mp h).1 ![0, 0, 1] ![0, 0, 1]
  have hc := congrFun hL 0
  simp at hc

/-- The fourth listed 3D table fails multiplicativity (`α(e₂ ⊣ e₂) = e₁ ≠ 0 = α(e₂) ⊣ α(e₂)`). -/
theorem refute_td2_hd3_4_not_multiplicative : ¬ hd3_4.IsMultiplicative := by
  intro h
  have hL := (HomDialgebra.isMultiplicative_iff.mp h).1 ![0, 1, 0] ![0, 1, 0]
  have hc := congrFun hL 0
  simp at hc

/-- Exact twisting maps of the twenty listed 4D real Hom-associative dialgebra families. -/
def td3Alpha (idx : Fin 20) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  match idx.val with
  | 0 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 2 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  | 4 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  | 5 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  | 6 => Matrix.toLin' !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 7 => Matrix.toLin' !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 8 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 9 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 10 => Matrix.toLin' !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | 11 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 12 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | 13 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | 14 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 15 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 16 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 17 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 18 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | _ => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem td3Alpha_def : td3Alpha = fun idx : Fin 20 ↦
    match idx.val with
    | 0 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    | 1 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    | 2 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    | 3 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    | 4 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    | 5 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    | 6 => Matrix.toLin' !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    | 7 => Matrix.toLin' !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    | 8 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
    | 9 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
    | 10 => Matrix.toLin' !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    | 11 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
    | 12 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
    | 13 => Matrix.toLin' !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
    | 14 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
    | 15 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
    | 16 => Matrix.toLin' !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
    | 17 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    | 18 => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    | _ => Matrix.toLin' !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by rfl

/-- None of the twenty listed 4D twisting maps is injective (each annihilates a standard basis
vector). -/
theorem not_injective_td3Alpha (idx : Fin 20) :
    ¬ Function.Injective (td3Alpha idx) := by
  have hkill : ∀ (v : Fin 4 → ℝ), v ≠ 0 → td3Alpha idx v = 0 →
      ¬ Function.Injective (td3Alpha idx) := fun v hv0 hv hinj ↦
    hv0 (hinj (hv.trans (map_zero _).symm))
  fin_cases idx
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![0, 0, 1, 0] (by intro h; have := congrFun h 2; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![0, 0, 1, 0] (by intro h; have := congrFun h 2; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![0, 1, 0, 0] (by intro h; have := congrFun h 1; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![0, 1, 0, 0] (by intro h; have := congrFun h 1; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![0, 1, 0, 0] (by intro h; have := congrFun h 1; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![0, 1, 0, 0] (by intro h; have := congrFun h 1; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])
  · exact hkill ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
      (by ext i; fin_cases i <;> simp [td3Alpha, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four])

/-- Every one of the twenty listed 4D twisting maps satisfies `α^2 (α - id) = 0`. -/
theorem annihilatedBy3D4DListed_td3Alpha (idx : Fin 20) :
    AnnihilatedBy3D4DListed (td3Alpha idx) := by
  have hOf : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M * M = 0 ∨ M * M = M →
      AnnihilatedBy3D4DListed (Matrix.toLin' M) := by
    intro M hM x
    have hpoly : M * M * (M - 1) = 0 := by
      rcases hM with h0 | h1
      · rw [h0, zero_mul]
      · rw [h1, mul_sub, mul_one, h1, sub_self]
    have hlin : ((((Matrix.toLin' M : Module.End ℝ (Fin 4 → ℝ)) ^ 2) *
        (Matrix.toLin' M - 1) : Module.End ℝ (Fin 4 → ℝ))) =
        Matrix.toLin' (M * M * (M - 1)) := by
      simp only [sq, map_sub, Matrix.toLin'_mul, Matrix.toLin'_one]
      rfl
    rw [hlin, hpoly, map_zero, LinearMap.zero_apply]
  have hm0 : AnnihilatedBy3D4DListed
      (Matrix.toLin' !![(0 : ℝ), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]) :=
    hOf _ (Or.inl (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]))
  have hm3 : AnnihilatedBy3D4DListed
      (Matrix.toLin' !![(0 : ℝ), 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]) :=
    hOf _ (Or.inl (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]))
  have hm6 : AnnihilatedBy3D4DListed
      (Matrix.toLin' !![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]) :=
    hOf _ (Or.inr (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]))
  have hm8 : AnnihilatedBy3D4DListed
      (Matrix.toLin' !![(0 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]) :=
    hOf _ (Or.inr (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]))
  have hm9 : AnnihilatedBy3D4DListed
      (Matrix.toLin' !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]) :=
    hOf _ (Or.inr (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]))
  have hm10 : AnnihilatedBy3D4DListed
      (Matrix.toLin' !![(0 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]) :=
    hOf _ (Or.inr (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]))
  have hm12 : AnnihilatedBy3D4DListed
      (Matrix.toLin' !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) :=
    hOf _ (Or.inr (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]))
  fin_cases idx
  · exact hm0
  · exact hm0
  · exact hm0
  · exact hm3
  · exact hm3
  · exact hm3
  · exact hm6
  · exact hm6
  · exact hm8
  · exact hm9
  · exact hm10
  · exact hm9
  · exact hm12
  · exact hm12
  · exact hm8
  · exact hm8
  · exact hm8
  · exact hm0
  · exact hm0
  · exact hm0

/-- `idWitness4DReal` is not isomorphic to any 4D real Hom-associative dialgebra whose
twisting map belongs to the twenty listed 4D families. -/
theorem idWitness4DReal_isEmpty_equiv_td3 (idx : Fin 20)
    (H' : HomDialgebra ℝ (Fin 4 → ℝ)) (hα : H'.homMap = td3Alpha idx) :
    IsEmpty (HomDialgebraEquiv idWitness4DReal H') := by
  refine ⟨fun e ↦ not_injective_td3Alpha idx ?_⟩
  rw [← hα, ← equiv_homMap_injective_iff e]
  exact Function.injective_id

/-- `eigenTwoWitness4DReal` is not isomorphic to any 4D real Hom-associative dialgebra whose
twisting map belongs to the twenty listed 4D families. -/
theorem eigenTwoWitness4DReal_isEmpty_equiv_td3 (idx : Fin 20)
    (H' : HomDialgebra ℝ (Fin 4 → ℝ)) (hα : H'.homMap = td3Alpha idx) :
    IsEmpty (HomDialgebraEquiv eigenTwoWitness4DReal H') := by
  refine ⟨fun e ↦ ?_⟩
  have hpoly : AnnihilatedBy3D4DListed eigenTwoWitness4DReal.homMap := by
    rw [equiv_annihilatedBy3D4DListed_iff e, hα]
    exact annihilatedBy3D4DListed_td3Alpha idx
  have h1 := congrFun (hpoly ![0, 1, 0, 0]) 1
  simp [sq, mul_apply_eq_comp, one_apply_eq_self] at h1
  norm_num at h1

/-- Disproof of completeness for the 4-dimensional real multiplicative classification under
all standing and local hypotheses. -/
theorem refute_td3_completeness :
    ¬ ∀ H : HomDialgebra ℝ (Fin 4 → ℝ),
      H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 → Function.Bijective H.homMap →
      ∃ (idx : Fin 20) (H' : HomDialgebra ℝ (Fin 4 → ℝ)),
        H'.homMap = td3Alpha idx ∧ Nonempty (HomDialgebraEquiv H H') := by
  intro hall
  obtain ⟨idx, H', hα, ⟨e⟩⟩ := hall idWitness4DReal isMultiplicative_idWitness4DReal
    idWitness4DReal_leftMul_ne_zero idWitness4DReal_rightMul_ne_zero
    idWitness4DReal_homMap_bijective
  exact (idWitness4DReal_isEmpty_equiv_td3 idx H' hα).false e

/-- The seventh listed 4D real table fails multiplicativity
(`α(e₃ ⊢ e₂) = e₂ ≠ 0 = α(e₃) ⊢ α(e₂)`). -/
theorem refute_td3_hd4_7_not_multiplicative : ¬ hd4_7Real.IsMultiplicative := by
  intro h
  have hR := (HomDialgebra.isMultiplicative_iff.mp h).2 ![0, 0, 1, 0] ![0, 1, 0, 0]
  have hc := congrFun hR 1
  simp at hc

end Papers.arxiv_2305_04041
