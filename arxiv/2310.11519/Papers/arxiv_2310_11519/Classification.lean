module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhodjon Arzikulov, Utkirbek Khakimov,
   "On some counterparts of Rickart $*$-algebras", arXiv:2310.11519v1,
   https://arxiv.org/abs/2310.11519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_11519/README.md.
-/

public import PaperLib.Algebra.DivisionRing.FrobeniusReal
public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2310_11519.Defs
public import Papers.arxiv_2310_11519.NilpotentTheory

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Classification of Finite-Dimensional Almost Inner Rickart Algebras

Structure and classification theorems for finite-dimensional almost inner Rickart associative
algebras over `ℝ` and `ℂ` satisfying Condition (B), together with the matrix-algebra obstructions,
nilpotency exponent bound in `M_3(ℂ)`, and the relationship with symmetrized Jordan almost inner
RJ-algebras, for `arXiv:2310.11519v1` ("On some counterparts of Rickart $*$-algebras", by
F. N. Arzikulov and U. I. Khakimov), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_11519.matrix_not_isAlmostInnerRickart`: for `n ≥ 2` and any nontrivial
  ring `D`, `M_n(D)` is not an almost inner Rickart algebra.
- `Papers.arxiv_2310_11519.isAlmostInnerRickart_pi_factor`: any factor of a direct product of
  non-unital algebras that is almost inner Rickart is itself almost inner Rickart.
- `Papers.arxiv_2310_11519.semisimple_almostInnerRickart_classification_real`,
  `Papers.arxiv_2310_11519.semisimple_almostInnerRickart_classification_complex`:
  Wedderburn–Artin and Frobenius classification of finite-dimensional semisimple almost inner
  Rickart algebras over `ℝ` and `ℂ` as finite direct products of copies of `ℝ`, `ℂ`, or `ℍ[ℝ]`
  (respectively `ℂ`).
- `Papers.arxiv_2310_11519.theorem_2_7_real`,
  `Papers.arxiv_2310_11519.theorem_2_7_complex`: Wedderburn–Malcev decomposition of a
  finite-dimensional almost inner Rickart algebra over `ℝ` or `ℂ` satisfying Condition (B) into
  pairwise orthogonal idempotent division-algebra blocks and its nilpotent radical (whose cubes
  all vanish).
- `Papers.arxiv_2310_11519.matrix_pow_card_eq_zero_of_isNilpotent`,
  `Papers.arxiv_2310_11519.proposition_333`: nilpotent matrices over a field vanish at the
  matrix size power; in particular every nilpotent element of `M_3(ℂ)` cubes to zero.
- `Papers.arxiv_2310_11519.remark_1027_jordan`,
  `Papers.arxiv_2310_11519.remark_1027_innerRJ_real`,
  `Papers.arxiv_2310_11519.remark_1027_innerRJ_complex`,
  `Papers.arxiv_2310_11519.remark_1027_counterexample`: every unital associative almost inner
  Rickart algebra over a field of characteristic not `2` gives an almost inner RJ-algebra on its
  symmetrized Jordan algebra (and every finite-dimensional semisimple real or complex one is an
  inner RJ-algebra), whereas `M_3(ℂ)` shows that cube-vanishing of nilpotent elements is not
  sufficient for the almost inner Rickart property.

## Source correspondence

- `main.tex` (L553–602): `matrix_not_isAlmostInnerRickart`,
  `isAlmostInnerRickart_pi_factor`, `semisimple_almostInnerRickart_classification_real`,
  `semisimple_almostInnerRickart_classification_complex`, `theorem_2_7_real`,
  `theorem_2_7_complex`.
- `main.tex` (L1019–1025):
  `matrix_pow_card_eq_zero_of_isNilpotent`, `proposition_333`.
- `main.tex` (L1027–1033): `remark_1027_jordan`,
  `remark_1027_innerRJ_real`, `remark_1027_innerRJ_complex`, `remark_1027_counterexample`.
-/

public section

namespace Papers.arxiv_2310_11519

universe u

open PaperLib
open scoped Quaternion

/-! ### 1. Matrix Obstruction and Product Projection -/

private theorem sqSet_top_union_bot {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] :
    sqSet ((⊤ : NonUnitalSubalgebra F A) : Set A) ∪
      sqSet ((⊥ : NonUnitalSubalgebra F A) : Set A) = sqSet (Set.univ : Set A) := by
  ext y
  simp only [Set.mem_union, mem_sqSet_iff]
  constructor
  · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact ⟨a, trivial, rfl⟩
  · rintro ⟨a, _, rfl⟩
    exact Or.inl ⟨a, trivial, rfl⟩

/-- For `n ≥ 2` and any nontrivial ring `D`, the matrix algebra `M_n(D)` is not an almost inner
Rickart algebra. -/
theorem matrix_not_isAlmostInnerRickart {F D : Type*} [CommSemiring F] [Nontrivial D] [Ring D]
    [Algebra F D] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F (Matrix (Fin n) (Fin n) D)) ⊥ := by
  intro hA
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have h10 : i₁ ≠ i₀ := h01.symm
  let x : Matrix (Fin n) (Fin n) D := Matrix.single i₀ i₁ (1 : D)
  let p₀ : Matrix (Fin n) (Fin n) D := Matrix.single i₀ i₀ (1 : D)
  let p₁ : Matrix (Fin n) (Fin n) D := Matrix.single i₁ i₁ (1 : D)
  let u₁₀ : Matrix (Fin n) (Fin n) D := Matrix.single i₁ i₀ (1 : D)
  let w : Matrix (Fin n) (Fin n) D := p₀ + u₁₀
  obtain ⟨e, he_id, heq⟩ := isAlmostInnerRickart_iff.mp hA x
  rw [sqSet_top_union_bot] at heq
  have hp₀_sq : p₀ * p₀ = p₀ := by
    dsimp [p₀]
    rw [Matrix.single_mul_single_same, mul_one]
  have hp₁_sq : p₁ * p₁ = p₁ := by
    dsimp [p₁]
    rw [Matrix.single_mul_single_same, mul_one]
  have hxp₀x : x * p₀ * x = 0 := by
    dsimp [x, p₀]
    rw [Matrix.single_mul_single_of_ne (1 : D) i₀ i₁ i₀ h10 (1 : D), zero_mul]
  have hxp₁x : x * p₁ * x = 0 := by
    dsimp [x, p₁]
    rw [Matrix.single_mul_single_same, mul_one,
      Matrix.single_mul_single_of_ne (1 : D) i₀ i₁ i₀ h10 (1 : D)]
  have hp₀_peirce : p₀ ∈ peirceCorner e := by
    have hmem : p₀ ∈ peirceCorner e ∩ sqSet (Set.univ : Set (Matrix (Fin n) (Fin n) D)) := by
      rw [← heq]
      exact ⟨mem_innerQuadAnn_singleton_iff.mpr hxp₀x, mem_sqSet_iff.mpr ⟨p₀, trivial, hp₀_sq⟩⟩
    exact hmem.1
  have hp₁_peirce : p₁ ∈ peirceCorner e := by
    have hmem : p₁ ∈ peirceCorner e ∩ sqSet (Set.univ : Set (Matrix (Fin n) (Fin n) D)) := by
      rw [← heq]
      exact ⟨mem_innerQuadAnn_singleton_iff.mpr hxp₁x, mem_sqSet_iff.mpr ⟨p₁, trivial, hp₁_sq⟩⟩
    exact hmem.1
  obtain ⟨hep₀, hp₀e⟩ := (mem_peirceCorner_iff_mul_eq he_id).mp hp₀_peirce
  obtain ⟨hep₁, _⟩ := (mem_peirceCorner_iff_mul_eq he_id).mp hp₁_peirce
  have hu₁₀_mul : p₁ * u₁₀ * p₀ = u₁₀ := by
    dsimp [p₁, u₁₀, p₀]
    rw [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, mul_one]
  have heu₁₀ : e * u₁₀ = u₁₀ := by
    rw [← hu₁₀_mul, ← mul_assoc e (p₁ * u₁₀) p₀, ← mul_assoc e p₁ u₁₀, hep₁]
  have hu₁₀e : u₁₀ * e = u₁₀ := by
    rw [← hu₁₀_mul, mul_assoc (p₁ * u₁₀) p₀ e, hp₀e]
  have hw_peirce : w ∈ peirceCorner e := by
    rw [mem_peirceCorner_iff_mul_eq he_id]
    dsimp [w]
    rw [mul_add, add_mul, hep₀, heu₁₀, hp₀e, hu₁₀e]
    exact ⟨rfl, rfl⟩
  have hw_sq : w * w = w := by
    dsimp [w, p₀, u₁₀]
    simp only [add_mul, mul_add]
    rw [Matrix.single_mul_single_same, mul_one,
      Matrix.single_mul_single_of_ne (1 : D) i₀ i₀ i₁ h01 (1 : D),
      Matrix.single_mul_single_same, mul_one,
      Matrix.single_mul_single_of_ne (1 : D) i₁ i₀ i₁ h01 (1 : D)]
    simp
  have hw_ann : w ∈ innerQuadAnn ({x} : Set (Matrix (Fin n) (Fin n) D)) := by
    have hmem : w ∈ innerQuadAnn ({x} : Set (Matrix (Fin n) (Fin n) D)) ∩
        sqSet (Set.univ : Set (Matrix (Fin n) (Fin n) D)) := by
      rw [heq]
      exact ⟨hw_peirce, mem_sqSet_iff.mpr ⟨w, trivial, hw_sq⟩⟩
    exact hmem.1
  have hxwx0 : x * w * x = 0 := mem_innerQuadAnn_singleton_iff.mp hw_ann
  have hxwx_calc : x * w * x = x := by
    dsimp [w]
    rw [mul_add, add_mul, hxp₀x, zero_add]
    dsimp [x, u₁₀]
    rw [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, mul_one]
  rw [hxwx_calc] at hxwx0
  have h10_eq : (x i₀ i₁ : D) = 0 := by rw [hxwx0]; rfl
  have hx_entry : x i₀ i₁ = (1 : D) := Matrix.single_apply_same i₀ i₁ (1 : D)
  rw [hx_entry] at h10_eq
  exact one_ne_zero h10_eq

/-- Every factor of a direct product of non-unital algebras that is almost inner Rickart is
itself almost inner Rickart. -/
theorem isAlmostInnerRickart_pi_factor {F ι : Type*} [CommRing F] {B : ι → Type*}
    [∀ i, NonUnitalRing (B i)] [∀ i, Module F (B i)] [∀ i, SMulCommClass F (B i) (B i)]
    [∀ i, IsScalarTower F (B i) (B i)]
    (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F (∀ i, B i)) ⊥) (i : ι) :
    IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F (B i)) ⊥ := by
  classical
  rw [isAlmostInnerRickart_iff]
  intro xᵢ
  let x : ∀ j, B j := Function.update 0 i xᵢ
  obtain ⟨e, he_id, heq⟩ := isAlmostInnerRickart_iff.mp hA x
  rw [sqSet_top_union_bot] at heq
  have hei_id : IsIdempotentElem (e i) := by
    rw [isIdempotentElem_iff]
    exact congrFun he_id.eq i
  refine ⟨e i, hei_id, ?_⟩
  rw [sqSet_top_union_bot]
  ext yᵢ
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff,
    mem_sqSet_iff]
  constructor
  · rintro ⟨hann, bᵢ, _, rfl⟩
    let b : ∀ j, B j := Function.update 0 i bᵢ
    have hbb : (b * b) i = bᵢ * bᵢ := by
      change b i * b i = bᵢ * bᵢ
      simp [b]
    have hxbbx : x * (b * b) * x = 0 := by
      ext j
      change x j * (b j * b j) * x j = 0
      by_cases hji : j = i
      · subst hji
        simpa [x, b] using hann
      · simp [x, b, hji]
    have hmem : b * b ∈ peirceCorner e ∩ sqSet (Set.univ : Set (∀ j, B j)) := by
      rw [← heq]
      exact ⟨mem_innerQuadAnn_singleton_iff.mpr hxbbx, mem_sqSet_iff.mpr ⟨b, trivial, rfl⟩⟩
    obtain ⟨a, ha⟩ := mem_peirceCorner_iff.mp hmem.1
    refine ⟨⟨a i, ?_⟩, ⟨bᵢ, trivial, rfl⟩⟩
    have hai := congrFun ha i
    simpa [hbb] using hai
  · rintro ⟨⟨aᵢ, rfl⟩, bᵢ, _, hbi⟩
    refine ⟨?_, ⟨bᵢ, trivial, hbi⟩⟩
    let a : ∀ j, B j := Function.update 0 i aᵢ
    let b : ∀ j, B j := Function.update 0 i bᵢ
    have heae : e * a * e = b * b := by
      ext j
      change e j * a j * e j = b j * b j
      by_cases hji : j = i
      · subst hji
        simpa [a, b] using hbi.symm
      · simp [a, b, hji]
    have hmem : e * a * e ∈ innerQuadAnn ({x} : Set (∀ j, B j)) ∩
        sqSet (Set.univ : Set (∀ j, B j)) := by
      rw [heq]
      exact ⟨mem_peirceCorner_iff.mpr ⟨a, rfl⟩, mem_sqSet_iff.mpr ⟨b, trivial, heae.symm⟩⟩
    have hx0 := mem_innerQuadAnn_singleton_iff.mp hmem.1
    have hxi := congrFun hx0 i
    simpa [x, a] using hxi

/-- Transport of `IsAlmostInnerRickart ⊤ ⊥` along a ring equivalence between non-unital algebras.
-/
private theorem isAlmostInnerRickart_of_ringEquiv {F A B : Type*} [CommSemiring F]
    [NonUnitalRing A] [NonUnitalRing B] [Module F A] [Module F B]
    [IsScalarTower F A A] [SMulCommClass F A A] [IsScalarTower F B B] [SMulCommClass F B B]
    (f : A ≃+* B) (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F A) ⊥) :
    IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F B) ⊥ := by
  rw [isAlmostInnerRickart_iff]
  intro y
  obtain ⟨e, he_id, heq⟩ := isAlmostInnerRickart_iff.mp hA (f.symm y)
  rw [sqSet_top_union_bot] at heq
  have hfe_id : IsIdempotentElem (f e) := by
    rw [isIdempotentElem_iff, ← map_mul, he_id.eq]
  refine ⟨f e, hfe_id, ?_⟩
  rw [sqSet_top_union_bot]
  ext z
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff,
    mem_sqSet_iff]
  constructor
  · rintro ⟨hyzy, b, _, rfl⟩
    have hsymm_ann : f.symm y * (f.symm b * f.symm b) * f.symm y = 0 := by
      rw [← map_mul, ← map_mul, ← map_mul, hyzy, map_zero]
    have hmem : f.symm b * f.symm b ∈ peirceCorner e ∩ sqSet (Set.univ : Set A) := by
      rw [← heq]
      exact ⟨mem_innerQuadAnn_singleton_iff.mpr hsymm_ann,
        mem_sqSet_iff.mpr ⟨f.symm b, trivial, rfl⟩⟩
    obtain ⟨a, ha⟩ := mem_peirceCorner_iff.mp hmem.1
    refine ⟨⟨f a, ?_⟩, ⟨b, trivial, rfl⟩⟩
    have hfa := congrArg f ha
    simpa [map_mul] using hfa
  · rintro ⟨⟨a, rfl⟩, b, _, hb⟩
    refine ⟨?_, ⟨b, trivial, hb⟩⟩
    have heae_sq : e * f.symm a * e = f.symm b * f.symm b := by
      apply f.injective
      simpa [map_mul] using hb.symm
    have hmem : e * f.symm a * e ∈
        innerQuadAnn ({f.symm y} : Set A) ∩ sqSet (Set.univ : Set A) := by
      rw [heq]
      exact ⟨mem_peirceCorner_iff.mpr ⟨f.symm a, rfl⟩,
        mem_sqSet_iff.mpr ⟨f.symm b, trivial, heae_sq.symm⟩⟩
    have h0 := mem_innerQuadAnn_singleton_iff.mp hmem.1
    have hf0 := congrArg f h0
    simpa [map_mul] using hf0

/-! ### 2. Equivalence of `1 × 1` Matrices and Semisimple Classification -/

private def matrixFinOneAlgEquiv (K D : Type*) [CommSemiring K] [Ring D] [Algebra K D] :
    Matrix (Fin 1) (Fin 1) D ≃ₐ[K] D where
  toFun M := M 0 0
  invFun d := Matrix.of (fun _ _ ↦ d)
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' M N := by
    simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one]

/-- Every finite-dimensional semisimple associative algebra over `ℝ` that is an almost inner
Rickart algebra is isomorphic as an `ℝ`-algebra to a finite direct product of division algebras,
each isomorphic to `ℝ`, `ℂ`, or `ℍ[ℝ]`. -/
theorem semisimple_almostInnerRickart_classification_real {S : Type u} [Ring S] [Algebra ℝ S]
    [FiniteDimensional ℝ S] [IsSemisimpleRing S]
    (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℝ S) ⊥) :
    ∃ (m : ℕ) (D : Fin m → Type u) (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra ℝ (D i)),
      Nonempty (S ≃ₐ[ℝ] ∀ i : Fin m, D i) ∧
        ∀ i : Fin m,
          Nonempty (D i ≃ₐ[ℝ] ℝ) ∨ Nonempty (D i ≃ₐ[ℝ] ℂ) ∨ Nonempty (D i ≃ₐ[ℝ] ℍ[ℝ]) := by
  let P := IsSemisimpleRing.finiteWedderburnAlgebraPresentation ℝ S
  have hpi : IsAlmostInnerRickart
      (⊤ : NonUnitalSubalgebra ℝ
        (∀ i : Fin P.blockCount, Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)))
      ⊥ :=
    isAlmostInnerRickart_of_ringEquiv P.equiv.toRingEquiv hA
  have hdeg : ∀ i : Fin P.blockCount, P.degree i = 1 := by
    intro i
    have hfactor := isAlmostInnerRickart_pi_factor hpi i
    have hlt2 : P.degree i < 2 := by
      by_contra hge2
      push Not at hge2
      exact matrix_not_isAlmostInnerRickart hge2 hfactor
    have hpos : 0 < P.degree i := Nat.pos_of_ne_zero (NeZero.ne (P.degree i))
    omega
  let blockEquiv : ∀ i : Fin P.blockCount,
      Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i) ≃ₐ[ℝ] P.divisionRing i :=
    fun i ↦
      (Matrix.reindexAlgEquiv ℝ (P.divisionRing i) (finCongr (hdeg i))).trans
        (matrixFinOneAlgEquiv ℝ (P.divisionRing i))
  refine ⟨P.blockCount, P.divisionRing, inferInstance, inferInstance,
    ⟨P.equiv.trans (AlgEquiv.piCongrRight blockEquiv)⟩, ?_⟩
  intro i
  exact DivisionRing.exists_algEquiv_real_complex_or_quaternion (P.divisionRing i)

/-- Every finite-dimensional semisimple associative algebra over `ℂ` that is an almost inner
Rickart algebra is isomorphic as a `ℂ`-algebra to `Fin m → ℂ` for some `m : ℕ`. -/
theorem semisimple_almostInnerRickart_classification_complex {S : Type*} [Ring S] [Algebra ℂ S]
    [FiniteDimensional ℂ S] [IsSemisimpleRing S]
    (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℂ S) ⊥) :
    ∃ m : ℕ, Nonempty (S ≃ₐ[ℂ] (Fin m → ℂ)) := by
  let P := IsSemisimpleRing.finiteWedderburnAlgebraPresentation ℂ S
  have hpi : IsAlmostInnerRickart
      (⊤ : NonUnitalSubalgebra ℂ
        (∀ i : Fin P.blockCount, Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)))
      ⊥ :=
    isAlmostInnerRickart_of_ringEquiv P.equiv.toRingEquiv hA
  have hdeg : ∀ i : Fin P.blockCount, P.degree i = 1 := by
    intro i
    have hfactor := isAlmostInnerRickart_pi_factor hpi i
    have hlt2 : P.degree i < 2 := by
      by_contra hge2
      push Not at hge2
      exact matrix_not_isAlmostInnerRickart hge2 hfactor
    have hpos : 0 < P.degree i := Nat.pos_of_ne_zero (NeZero.ne (P.degree i))
    omega
  have hdiv : ∀ i : Fin P.blockCount, Nonempty (P.divisionRing i ≃ₐ[ℂ] ℂ) :=
    fun i ↦ DivisionRing.exists_algEquiv_complex (P.divisionRing i)
  let divEquiv : ∀ i : Fin P.blockCount, P.divisionRing i ≃ₐ[ℂ] ℂ :=
    fun i ↦ Classical.choice (hdiv i)
  let blockEquiv : ∀ i : Fin P.blockCount,
      Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i) ≃ₐ[ℂ] ℂ :=
    fun i ↦
      ((Matrix.reindexAlgEquiv ℂ (P.divisionRing i) (finCongr (hdeg i))).trans
        (matrixFinOneAlgEquiv ℂ (P.divisionRing i))).trans (divEquiv i)
  exact ⟨P.blockCount, ⟨P.equiv.trans (AlgEquiv.piCongrRight blockEquiv)⟩⟩

/-! ### 3. Structure of Finite-Dimensional Almost Inner Rickart Algebras over `ℝ` and `ℂ` -/

private theorem finiteDimensional_subalg {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] [FiniteDimensional F A]
    (S : NonUnitalSubalgebra F A) (u : ↥S)
    (hul : ∀ x : ↥S, u * x = x) (hur : ∀ x : ↥S, x * u = x) :
    @FiniteDimensional F ↥S _ (nonUnitalRingToRing u hul hur).toAddCommGroup
      (@Algebra.toModule F ↥S _ (nonUnitalRingToRing u hul hur).toSemiring
        (nonUnitalAlgToAlgebra u hul hur)) := by
  let _ : Ring ↥S := nonUnitalRingToRing u hul hur
  let _ : Algebra F ↥S := nonUnitalAlgToAlgebra u hul hur
  let f : S.toSubmodule ≃ₗ[F] ↥S :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact f.finiteDimensional

/-- Classification of finite-dimensional almost inner Rickart algebras over `ℝ` satisfying
Condition (B): the semisimple Levi subalgebra `S` decomposes via `m` pairwise orthogonal
nonzero idempotents `e i ∈ S` into division-algebra Peirce blocks isomorphic to `ℝ`, `ℂ`, or
`ℍ[ℝ]`, `N` is the unique maximal nilpotent two-sided subalgebra of `A`, and every element of `N`
cubes to zero. -/
theorem theorem_2_7_real {A : Type u} [NonUnitalRing A] [Module ℝ A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [FiniteDimensional ℝ A]
    {S N : NonUnitalSubalgebra ℝ A}
    (hS : IsSemisimpleNonUnitalRing S) (hN2 : IsTwoSided N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N) :
    (∀ a ∈ N, a * a * a = 0) ∧
    (∀ I : NonUnitalSubalgebra ℝ A, IsTwoSided I → IsNilpotentSubalg I → I ≤ N) ∧
    ∃ (m : ℕ) (D : Fin m → Type u) (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra ℝ (D i))
      (e : Fin m → A),
      (∀ i, e i ∈ S ∧ e i ≠ 0 ∧ IsIdempotentElem (e i)) ∧
      Pairwise (fun i j ↦ e i * e j = 0) ∧
      (∀ s ∈ S, (∑ i, e i) * s = s ∧ s * (∑ i, e i) = s) ∧
      (∀ s ∈ S, s = ∑ i, e i * s * e i) ∧
      (∃ (u : ↥S) (hul : ∀ x : ↥S, u * x = x) (hur : ∀ x : ↥S, x * u = x),
        let _ : Ring ↥S := nonUnitalRingToRing u hul hur
        let _ : Algebra ℝ ↥S := nonUnitalAlgToAlgebra u hul hur
        ∃ φ : ↥S ≃ₐ[ℝ] ∀ i : Fin m, D i,
          ∀ i : Fin m, ∃ hi : e i ∈ S, φ ⟨e i, hi⟩ = Pi.single i 1) ∧
      (∀ i : Fin m,
        Nonempty (D i ≃ₐ[ℝ] ℝ) ∨ Nonempty (D i ≃ₐ[ℝ] ℂ) ∨ Nonempty (D i ≃ₐ[ℝ] ℍ[ℝ])) := by
  have hcube : ∀ a ∈ N, a * a * a = 0 := cube_eq_zero_of_isNilpotentSubalg hA hB hNnil
  have hmax : ∀ I : NonUnitalSubalgebra ℝ A, IsTwoSided I → IsNilpotentSubalg I → I ≤ N :=
    fun _ hI2 hInil ↦ le_of_isNilpotentSubalg_of_isCompl hS hN2 hSN hI2 hInil
  have hSA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℝ ↥S) ⊥ := (lemma_2_71 hA hB).1
  obtain ⟨u, hul, hur, hSss⟩ := isSemisimpleNonUnitalRing_iff.mp hS
  let instRingS : Ring ↥S := nonUnitalRingToRing u hul hur
  let instAlgS : Algebra ℝ ↥S := nonUnitalAlgToAlgebra u hul hur
  have instFD : FiniteDimensional ℝ ↥S := finiteDimensional_subalg S u hul hur
  obtain ⟨m, D, hDiv, hAlgD, ⟨φ⟩, hFrob⟩ :=
    @semisimple_almostInnerRickart_classification_real ↥S instRingS instAlgS instFD hSss hSA
  let _ := hDiv
  let _ := hAlgD
  let eS : Fin m → ↥S := fun i ↦ φ.symm (Pi.single i 1)
  let e : Fin m → A := fun i ↦ (eS i : A)
  refine ⟨hcube, hmax, m, D, hDiv, hAlgD, e, ?_, ?_, ?_, ?_, ?_, hFrob⟩
  · intro i
    refine ⟨(eS i).prop, ?_, ?_⟩
    · intro h0
      have heSi : eS i = 0 := Subtype.ext h0
      have h1 : (Pi.single i (1 : D i) : ∀ j, D j) i = 0 := by
        have hmap := congrArg φ heSi
        rw [AlgEquiv.apply_symm_apply, map_zero] at hmap
        exact congrFun hmap i
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    · rw [isIdempotentElem_iff]
      have hmul : eS i * eS i = eS i := by
        apply φ.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, ← Pi.single_mul, one_mul]
      exact congrArg Subtype.val hmul
  · intro i j hij
    have hmul : eS i * eS j = 0 := by
      apply φ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_zero]
      ext k
      change (Pi.single i (1 : D i) : ∀ l, D l) k * (Pi.single j (1 : D j) : ∀ l, D l) k = 0
      by_cases hki : k = i
      · subst hki
        rw [Pi.single_eq_of_ne hij, mul_zero]
      · rw [Pi.single_eq_of_ne hki, zero_mul]
    exact congrArg Subtype.val hmul
  · intro s hs
    let sS : ↥S := ⟨s, hs⟩
    have hsum_one : (∑ i : Fin m, (Pi.single i (1 : D i) : ∀ j, D j)) = 1 := by
      ext j
      simp [Finset.sum_apply]
    have hterm : ∀ i : Fin m, φ (eS i) = Pi.single i 1 :=
      fun i ↦ AlgEquiv.apply_symm_apply φ (Pi.single i 1)
    have hmul_l : (∑ i : Fin m, eS i) * sS = sS := by
      apply φ.injective
      rw [map_mul, map_sum]
      simp_rw [hterm, hsum_one, one_mul]
    have hmul_r : sS * (∑ i : Fin m, eS i) = sS := by
      apply φ.injective
      rw [map_mul, map_sum]
      simp_rw [hterm, hsum_one, mul_one]
    have hcoe_sum : ((∑ i : Fin m, eS i : ↥S) : A) = ∑ i : Fin m, e i :=
      map_sum S.toSubmodule.subtype eS Finset.univ
    have hl := congrArg Subtype.val hmul_l
    have hr := congrArg Subtype.val hmul_r
    change ((∑ i : Fin m, eS i : ↥S) : A) * s = s at hl
    change s * ((∑ i : Fin m, eS i : ↥S) : A) = s at hr
    rw [hcoe_sum] at hl hr
    exact ⟨hl, hr⟩
  · intro s hs
    let sS : ↥S := ⟨s, hs⟩
    have hs_decomp : sS = ∑ i : Fin m, eS i * sS * eS i := by
      apply φ.injective
      rw [map_sum]
      ext j
      rw [Finset.sum_apply]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          (φ (eS i * sS * eS i)) j = if i = j then (φ sS) j else 0 := by
        intro i _
        rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
        change (Pi.single i (1 : D i) : ∀ l, D l) j * (φ sS) j *
          (Pi.single i (1 : D i) : ∀ l, D l) j = _
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      rw [Finset.sum_congr rfl hterm]
      simp
    have hcoe := congrArg Subtype.val hs_decomp
    have hcoe_sum : ((∑ i : Fin m, eS i * sS * eS i : ↥S) : A) = ∑ i : Fin m, e i * s * e i :=
      map_sum S.toSubmodule.subtype (fun i ↦ eS i * sS * eS i) Finset.univ
    rwa [hcoe_sum] at hcoe
  · refine ⟨u, hul, hur, φ, fun i ↦ ⟨(eS i).prop, ?_⟩⟩
    exact AlgEquiv.apply_symm_apply φ (Pi.single i 1)

/-- Classification of finite-dimensional almost inner Rickart algebras over `ℂ` satisfying
Condition (B): the semisimple Levi subalgebra `S` is spanned by `m` pairwise orthogonal nonzero
idempotents `e i ∈ S` (giving `S ≃ₐ[ℂ] (Fin m → ℂ)` and `A = (ℂ e₁ ⊕ ⋯ ⊕ ℂ eₘ) ⊕ N`), `N` is
the unique maximal nilpotent two-sided subalgebra of `A`, and every element of `N` cubes to zero.
-/
theorem theorem_2_7_complex {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {S N : NonUnitalSubalgebra ℂ A}
    (hS : IsSemisimpleNonUnitalRing S) (hN2 : IsTwoSided N) (hNnil : IsNilpotentSubalg N)
    (hSN : IsCompl S.toSubmodule N.toSubmodule)
    (hA : IsAlmostInnerRickart S N) (hB : SatisfiesConditionB S N) :
    (∀ a ∈ N, a * a * a = 0) ∧
    (∀ I : NonUnitalSubalgebra ℂ A, IsTwoSided I → IsNilpotentSubalg I → I ≤ N) ∧
    ∃ (m : ℕ) (e : Fin m → A),
      (∀ i, e i ∈ S ∧ e i ≠ 0 ∧ IsIdempotentElem (e i)) ∧
      Pairwise (fun i j ↦ e i * e j = 0) ∧
      LinearIndependent ℂ e ∧
      Submodule.span ℂ (Set.range e) = S.toSubmodule ∧
      (∀ s ∈ S, (∑ i, e i) * s = s ∧ s * (∑ i, e i) = s) ∧
      (∃ (u : ↥S) (hul : ∀ x : ↥S, u * x = x) (hur : ∀ x : ↥S, x * u = x),
        let _ : Ring ↥S := nonUnitalRingToRing u hul hur
        let _ : Algebra ℂ ↥S := nonUnitalAlgToAlgebra u hul hur
        ∃ φ : ↥S ≃ₐ[ℂ] (Fin m → ℂ),
          ∀ i : Fin m, ∃ hi : e i ∈ S, φ ⟨e i, hi⟩ = Pi.single i 1) := by
  have hcube : ∀ a ∈ N, a * a * a = 0 := cube_eq_zero_of_isNilpotentSubalg hA hB hNnil
  have hmax : ∀ I : NonUnitalSubalgebra ℂ A, IsTwoSided I → IsNilpotentSubalg I → I ≤ N :=
    fun _ hI2 hInil ↦ le_of_isNilpotentSubalg_of_isCompl hS hN2 hSN hI2 hInil
  have hSA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℂ ↥S) ⊥ := (lemma_2_71 hA hB).1
  obtain ⟨u, hul, hur, hSss⟩ := isSemisimpleNonUnitalRing_iff.mp hS
  let instRingS : Ring ↥S := nonUnitalRingToRing u hul hur
  let instAlgS : Algebra ℂ ↥S := nonUnitalAlgToAlgebra u hul hur
  have instFD : FiniteDimensional ℂ ↥S := finiteDimensional_subalg S u hul hur
  obtain ⟨m, ⟨φ⟩⟩ :=
    @semisimple_almostInnerRickart_classification_complex ↥S instRingS instAlgS instFD hSss hSA
  let eS : Fin m → ↥S := fun i ↦ φ.symm (Pi.single i 1)
  let e : Fin m → A := fun i ↦ (eS i : A)
  refine ⟨hcube, hmax, m, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(eS i).prop, ?_, ?_⟩
    · intro h0
      have heSi : eS i = 0 := Subtype.ext h0
      have h1 : (Pi.single i (1 : ℂ) : Fin m → ℂ) i = 0 := by
        have hmap := congrArg φ heSi
        rw [AlgEquiv.apply_symm_apply, map_zero] at hmap
        exact congrFun hmap i
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    · rw [isIdempotentElem_iff]
      have hmul : eS i * eS i = eS i := by
        apply φ.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, ← Pi.single_mul, one_mul]
      exact congrArg Subtype.val hmul
  · intro i j hij
    have hmul : eS i * eS j = 0 := by
      apply φ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_zero]
      ext k
      change (Pi.single i (1 : ℂ) : Fin m → ℂ) k * (Pi.single j (1 : ℂ) : Fin m → ℂ) k = 0
      by_cases hki : k = i
      · subst hki
        rw [Pi.single_eq_of_ne hij, mul_zero]
      · rw [Pi.single_eq_of_ne hki, zero_mul]
    exact congrArg Subtype.val hmul
  · rw [linearIndependent_iff']
    intro t c hc i hit
    have hcS : ∑ j ∈ t, c j • eS j = 0 := by
      apply Subtype.ext
      have hcoe : ((∑ j ∈ t, c j • eS j : ↥S) : A) = ∑ j ∈ t, c j • e j :=
        map_sum S.toSubmodule.subtype (fun j ↦ c j • eS j) t
      rw [hcoe]
      exact hc
    have hmap := congrArg φ hcS
    rw [map_sum, map_zero] at hmap
    have heval := congrFun hmap i
    simp only [Finset.sum_apply, Pi.zero_apply] at heval
    have hterm : ∀ j ∈ t, (φ (c j • eS j)) i = if j = i then c j else 0 := by
      intro j _
      rw [map_smul, AlgEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
    rw [Finset.sum_congr rfl hterm] at heval
    simpa [hit] using heval
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (eS i).prop
    · intro s hs
      let sS : ↥S := ⟨s, hs⟩
      have hs_eq : sS = ∑ i : Fin m, (φ sS i) • eS i := by
        apply φ.injective
        rw [map_sum]
        ext j
        rw [Finset.sum_apply]
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            (φ ((φ sS i) • eS i)) j = if i = j then φ sS j else 0 := by
          intro i _
          rw [map_smul, AlgEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij
            simp
          · simp [hij]
        rw [Finset.sum_congr rfl hterm]
        simp
      have hcoe : s = ∑ i : Fin m, (φ sS i) • e i := by
        have h := congrArg Subtype.val hs_eq
        have hsum : ((∑ i : Fin m, (φ sS i) • eS i : ↥S) : A) = ∑ i : Fin m, (φ sS i) • e i :=
          map_sum S.toSubmodule.subtype (fun i ↦ (φ sS i) • eS i) Finset.univ
        rwa [hsum] at h
      rw [hcoe]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro s hs
    let sS : ↥S := ⟨s, hs⟩
    have hsum_one : (∑ i : Fin m, (Pi.single i (1 : ℂ) : Fin m → ℂ)) = 1 := by
      ext j
      simp [Finset.sum_apply]
    have hterm : ∀ i : Fin m, φ (eS i) = Pi.single i 1 :=
      fun i ↦ AlgEquiv.apply_symm_apply φ (Pi.single i 1)
    have hmul_l : (∑ i : Fin m, eS i) * sS = sS := by
      apply φ.injective
      rw [map_mul, map_sum]
      simp_rw [hterm, hsum_one, one_mul]
    have hmul_r : sS * (∑ i : Fin m, eS i) = sS := by
      apply φ.injective
      rw [map_mul, map_sum]
      simp_rw [hterm, hsum_one, mul_one]
    have hcoe_sum : ((∑ i : Fin m, eS i : ↥S) : A) = ∑ i : Fin m, e i :=
      map_sum S.toSubmodule.subtype eS Finset.univ
    have hl := congrArg Subtype.val hmul_l
    have hr := congrArg Subtype.val hmul_r
    change ((∑ i : Fin m, eS i : ↥S) : A) * s = s at hl
    change s * ((∑ i : Fin m, eS i : ↥S) : A) = s at hr
    rw [hcoe_sum] at hl hr
    exact ⟨hl, hr⟩
  · refine ⟨u, hul, hur, φ, fun i ↦ ⟨(eS i).prop, ?_⟩⟩
    exact AlgEquiv.apply_symm_apply φ (Pi.single i 1)

/-! ### 4. Nilpotent Matrices and Symmetrized Jordan Counterparts -/

/-- Every nilpotent `n × n` matrix over a field vanishes when raised to the `|n|`-th power. -/
theorem matrix_pow_card_eq_zero_of_isNilpotent {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] (a : Matrix n n K) (ha : IsNilpotent a) :
    a ^ Fintype.card n = 0 := by
  have hchar : a.charpoly - Polynomial.X ^ Fintype.card n = 0 :=
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ha).eq_zero
  have heq : a.charpoly = Polynomial.X ^ Fintype.card n := sub_eq_zero.mp hchar
  have heval := Matrix.aeval_self_charpoly a
  rwa [heq, map_pow, Polynomial.aeval_X] at heval

/-- The matrix algebra `M_3(ℂ)` contains no nilpotent matrix `a` with `a^3 ≠ 0`. -/
theorem proposition_333 : ∀ a : Matrix (Fin 3) (Fin 3) ℂ, IsNilpotent a → a ^ 3 = 0 := by
  intro a ha
  simpa using matrix_pow_card_eq_zero_of_isNilpotent a ha

/-- Action of `CommJordan.quadOp` on `NormSymAlg F A` for any non-unital associative `F`-algebra
`A` with `Invertible (2 : F)`: `U_a(b) = a * b * a`. -/
theorem quadOp_normSymAlg (F : Type*) {A : Type*} [CommRing F] [Invertible (2 : F)]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (a b : A) :
    CommJordan.quadOp F (NormSymAlg.toNormSym F a) (NormSymAlg.toNormSym F b) =
      NormSymAlg.toNormSym F (a * b * a) := by
  apply NormSymAlg.ext
  rw [CommJordan.quadOp_apply, NormSymAlg.ofNormSym_sub, NormSymAlg.ofNormSym_smul,
    NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_mul,
    NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
    NormSymAlg.ofNormSym_toNormSym]
  have h2smul : (2 : F) • (⅟(2 : F) • (a * (⅟(2 : F) • (a * b + b * a)) +
      (⅟(2 : F) • (a * b + b * a)) * a)) =
      a * (⅟(2 : F) • (a * b + b * a)) + (⅟(2 : F) • (a * b + b * a)) * a := by
    rw [smul_invOf_smul]
  rw [h2smul]
  have hhalf_assoc : ∀ u v : A,
      (⅟(2 : F) • (u + v)) + (⅟(2 : F) • (u + v)) = u + v := fun u v ↦ by
    rw [← two_smul F, smul_invOf_smul]
  have hcomb : a * (⅟(2 : F) • (a * b + b * a)) + (⅟(2 : F) • (a * b + b * a)) * a -
      ⅟(2 : F) • (⅟(2 : F) • (a * a + a * a) * b + b * ⅟(2 : F) • (a * a + a * a)) =
      ⅟(2 : F) • (a * (a * b + b * a) + (a * b + b * a) * a - (a * a * b + b * (a * a))) := by
    rw [← two_smul F (a * a), invOf_smul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add,
      ← smul_sub]
  rw [hcomb]
  have hinner : a * (a * b + b * a) + (a * b + b * a) * a - (a * a * b + b * (a * a)) =
      (2 : F) • (a * b * a) := by
    have h2' : (2 : F) • (a * b * a) = a * b * a + a * b * a := two_smul F (a * b * a)
    rw [h2']
    simp only [mul_add, add_mul, mul_assoc]
    abel
  rw [hinner, invOf_smul_smul]

/-- Every non-unital associative almost inner Rickart algebra over a commutative ring with `2`
invertible is an almost inner RJ-algebra with respect to `NormSymAlg F A`. -/
theorem remark_1027_jordan_nonUnital {F S : Type*} [CommRing F] [Invertible (2 : F)]
    [NonUnitalRing S] [Module F S] [IsScalarTower F S S] [SMulCommClass F S S]
    (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F S) ⊥) :
    IsAlmostInnerRJJordan (⊤ : Submodule F (NormSymAlg F S)) ⊥ := by
  rw [isAlmostInnerRJJordan_iff]
  intro a
  obtain ⟨e, he_id, heq⟩ := isAlmostInnerRickart_iff.mp hA (NormSymAlg.ofNormSym a)
  rw [sqSet_top_union_bot] at heq
  have hnorm_id : IsIdempotentElem (NormSymAlg.toNormSym F e) := by
    rw [isIdempotentElem_iff]
    apply NormSymAlg.ext
    rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym, he_id.eq]
  refine ⟨NormSymAlg.toNormSym F e, trivial, hnorm_id, ?_⟩
  have hsq_norm : ∀ x : NormSymAlg F S,
      x ∈ sqSet ((⊤ : Submodule F (NormSymAlg F S)) : Set (NormSymAlg F S)) ∪
          sqSet ((⊥ : Submodule F (NormSymAlg F S)) : Set (NormSymAlg F S)) ↔
        NormSymAlg.ofNormSym x ∈ sqSet (Set.univ : Set S) := by
    intro x
    simp only [Set.mem_union, mem_sqSet_iff]
    constructor
    · rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;>
        exact ⟨NormSymAlg.ofNormSym y, trivial, (NormSymAlg.ofNormSym_mul_self y).symm⟩
    · rintro ⟨b, _, hb⟩
      refine Or.inl ⟨NormSymAlg.toNormSym F b, trivial, ?_⟩
      apply NormSymAlg.ext
      rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym, hb]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, hsq_norm]
  constructor
  · rintro ⟨hquad, hxsq⟩
    refine ⟨?_, hxsq⟩
    have hunsym0 :
        NormSymAlg.ofNormSym a * NormSymAlg.ofNormSym x * NormSymAlg.ofNormSym a = 0 := by
      have hq := quadOp_normSymAlg F (NormSymAlg.ofNormSym a) (NormSymAlg.ofNormSym x)
      simp only [NormSymAlg.toNormSym_ofNormSym, hquad] at hq
      exact congrArg NormSymAlg.ofNormSym hq.symm
    have hmem : NormSymAlg.ofNormSym x ∈ peirceCorner e ∩ sqSet (Set.univ : Set S) := by
      rw [← heq]
      exact ⟨mem_innerQuadAnn_singleton_iff.mpr hunsym0, hxsq⟩
    obtain ⟨b, hb⟩ := mem_peirceCorner_iff.mp hmem.1
    refine ⟨NormSymAlg.toNormSym F b, ?_⟩
    rw [quadOp_normSymAlg, hb, NormSymAlg.toNormSym_ofNormSym]
  · rintro ⟨⟨y, rfl⟩, hxsq⟩
    refine ⟨?_, hxsq⟩
    have hpeirce : NormSymAlg.ofNormSym
        (CommJordan.quadOp F (NormSymAlg.toNormSym F e) y) ∈ peirceCorner e := by
      have hq := quadOp_normSymAlg F e (NormSymAlg.ofNormSym y)
      rw [NormSymAlg.toNormSym_ofNormSym] at hq
      rw [hq, NormSymAlg.ofNormSym_toNormSym]
      exact mem_peirceCorner_iff.mpr ⟨NormSymAlg.ofNormSym y, rfl⟩
    have hmem : NormSymAlg.ofNormSym (CommJordan.quadOp F (NormSymAlg.toNormSym F e) y) ∈
        innerQuadAnn ({NormSymAlg.ofNormSym a} : Set S) ∩ sqSet (Set.univ : Set S) := by
      rw [heq]
      exact ⟨hpeirce, hxsq⟩
    have h0 := mem_innerQuadAnn_singleton_iff.mp hmem.1
    have hq := quadOp_normSymAlg F (NormSymAlg.ofNormSym a)
      (NormSymAlg.ofNormSym (CommJordan.quadOp F (NormSymAlg.toNormSym F e) y))
    simp only [NormSymAlg.toNormSym_ofNormSym, h0] at hq
    exact hq

/-- Every unital associative almost inner Rickart algebra over a field of characteristic not `2`
is an almost inner RJ-algebra with respect to the symmetrized Jordan multiplication on `Sˢʸᵐ`. -/
theorem remark_1027_jordan {F S : Type*} [Field F] [Ring S] [Algebra F S] [Invertible (2 : F)]
    (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra F S) ⊥) :
    let _ : Invertible (2 : S) :=
      ⟨algebraMap F S (⅟(2 : F)),
        by rw [← map_ofNat (algebraMap F S) 2, ← map_mul, invOf_mul_self, map_one],
        by rw [← map_ofNat (algebraMap F S) 2, ← map_mul, mul_invOf_self, map_one]⟩
    IsAlmostInnerRJJordan (⊤ : Submodule F Sˢʸᵐ) ⊥ := by
  let _ : Invertible (2 : S) :=
    ⟨algebraMap F S (⅟(2 : F)),
      by rw [← map_ofNat (algebraMap F S) 2, ← map_mul, invOf_mul_self, map_one],
      by rw [← map_ofNat (algebraMap F S) 2, ← map_mul, mul_invOf_self, map_one]⟩
  rw [isAlmostInnerRJJordan_iff]
  intro a
  obtain ⟨e, he_id, heq⟩ := isAlmostInnerRickart_iff.mp hA (SymAlg.unsym a)
  rw [sqSet_top_union_bot] at heq
  have hsym_id : IsIdempotentElem (SymAlg.sym e) := by
    rw [isIdempotentElem_iff, ← SymAlg.sym_mul_self, he_id.eq]
  refine ⟨SymAlg.sym e, trivial, hsym_id, ?_⟩
  have hsq_sym : ∀ x : Sˢʸᵐ,
      x ∈ sqSet ((⊤ : Submodule F Sˢʸᵐ) : Set Sˢʸᵐ) ∪
          sqSet ((⊥ : Submodule F Sˢʸᵐ) : Set Sˢʸᵐ) ↔
        SymAlg.unsym x ∈ sqSet (Set.univ : Set S) := by
    intro x
    simp only [Set.mem_union, mem_sqSet_iff]
    constructor
    · rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;>
        exact ⟨SymAlg.unsym y, trivial, (SymAlg.unsym_mul_self y).symm⟩
    · rintro ⟨b, _, hb⟩
      refine Or.inl ⟨SymAlg.sym b, trivial, ?_⟩
      rw [← SymAlg.sym_mul_self, hb]
      exact SymAlg.sym_unsym x
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, hsq_sym]
  constructor
  · rintro ⟨hquad, hxsq⟩
    refine ⟨?_, hxsq⟩
    have hunsym0 : SymAlg.unsym a * SymAlg.unsym x * SymAlg.unsym a = 0 := by
      rw [← CommJordan.unsym_quadOp F a x, hquad, SymAlg.unsym_zero]
    have hmem : SymAlg.unsym x ∈ peirceCorner e ∩ sqSet (Set.univ : Set S) := by
      rw [← heq]
      exact ⟨mem_innerQuadAnn_singleton_iff.mpr hunsym0, hxsq⟩
    obtain ⟨b, hb⟩ := mem_peirceCorner_iff.mp hmem.1
    refine ⟨SymAlg.sym b, ?_⟩
    rw [CommJordan.quadOp_sym F e b, hb]
    exact SymAlg.sym_unsym x
  · rintro ⟨⟨y, rfl⟩, hxsq⟩
    refine ⟨?_, hxsq⟩
    have hpeirce : SymAlg.unsym (CommJordan.quadOp F (SymAlg.sym e) y) ∈ peirceCorner e := by
      rw [CommJordan.unsym_quadOp F (SymAlg.sym e) y, SymAlg.unsym_sym]
      exact mem_peirceCorner_iff.mpr ⟨SymAlg.unsym y, rfl⟩
    have hmem : SymAlg.unsym (CommJordan.quadOp F (SymAlg.sym e) y) ∈
        innerQuadAnn ({SymAlg.unsym a} : Set S) ∩ sqSet (Set.univ : Set S) := by
      rw [heq]
      exact ⟨hpeirce, hxsq⟩
    have h0 := mem_innerQuadAnn_singleton_iff.mp hmem.1
    apply SymAlg.unsym_injective
    rw [CommJordan.unsym_quadOp F a _, SymAlg.unsym_zero]
    exact h0

private theorem pi_divisionRing_innerRJ {F : Type*} [Field F] [Invertible (2 : F)]
    {m : ℕ} {D : Fin m → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] :
    let _ : Invertible (2 : ∀ i, D i) :=
      ⟨algebraMap F (∀ i, D i) (⅟(2 : F)),
        by rw [← map_ofNat (algebraMap F (∀ i, D i)) 2, ← map_mul, invOf_mul_self, map_one],
        by rw [← map_ofNat (algebraMap F (∀ i, D i)) 2, ← map_mul, mul_invOf_self, map_one]⟩
    ∀ a : (∀ i, D i), ∃ e : (∀ i, D i), IsIdempotentElem e ∧
      {x : (∀ i, D i)ˢʸᵐ | CommJordan.quadOp F (SymAlg.sym a) x = 0} =
        Set.range (CommJordan.quadOp F (SymAlg.sym e)) := by
  classical
  intro _ a
  let e : ∀ i, D i := fun i ↦ if a i = 0 then 1 else 0
  have he_id : IsIdempotentElem e := by
    rw [isIdempotentElem_iff]
    ext i
    change e i * e i = e i
    dsimp [e]
    split_ifs <;> simp
  refine ⟨e, he_id, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  have hzero : CommJordan.quadOp F (SymAlg.sym a) x = 0 ↔
      ∀ i, e i * (SymAlg.unsym x) i * e i = (SymAlg.unsym x) i := by
    rw [← SymAlg.unsym_injective.eq_iff, CommJordan.unsym_quadOp, SymAlg.unsym_sym,
      SymAlg.unsym_zero, funext_iff]
    refine forall_congr' fun i ↦ ?_
    change a i * (SymAlg.unsym x) i * a i = 0 ↔ e i * (SymAlg.unsym x) i * e i = (SymAlg.unsym x) i
    by_cases hai : a i = 0
    · simp [e, hai]
    · simp only [e, hai, ↓reduceIte, zero_mul, mul_zero]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h1 | h2
        · exact ((mul_eq_zero.mp h1).resolve_left hai).symm
        · exact False.elim (hai h2)
      · intro h; rw [← h, mul_zero, zero_mul]
  rw [hzero]
  constructor
  · intro hx
    refine ⟨x, SymAlg.unsym_injective ?_⟩
    rw [CommJordan.unsym_quadOp, SymAlg.unsym_sym]
    ext i; exact hx i
  · rintro ⟨y, rfl⟩ i
    have hy := congrFun (CommJordan.unsym_quadOp F (SymAlg.sym e) y) i
    rw [SymAlg.unsym_sym] at hy
    change e i * (SymAlg.unsym (CommJordan.quadOp F (SymAlg.sym e) y)) i * e i = _
    rw [hy]
    dsimp [e]; split_ifs <;> simp

private theorem innerRJ_of_algEquiv {F S T : Type*} [Field F] [Invertible (2 : F)]
    [Ring S] [Algebra F S] [Ring T] [Algebra F T] (φ : S ≃ₐ[F] T)
    (hT :
      let _ : Invertible (2 : T) :=
        ⟨algebraMap F T (⅟(2 : F)),
          by rw [← map_ofNat (algebraMap F T) 2, ← map_mul, invOf_mul_self, map_one],
          by rw [← map_ofNat (algebraMap F T) 2, ← map_mul, mul_invOf_self, map_one]⟩
      ∀ b : T, ∃ e : T, IsIdempotentElem e ∧
        {y : Tˢʸᵐ | CommJordan.quadOp F (SymAlg.sym b) y = 0} =
          Set.range (CommJordan.quadOp F (SymAlg.sym e))) :
    let _ : Invertible (2 : S) :=
      ⟨algebraMap F S (⅟(2 : F)),
        by rw [← map_ofNat (algebraMap F S) 2, ← map_mul, invOf_mul_self, map_one],
        by rw [← map_ofNat (algebraMap F S) 2, ← map_mul, mul_invOf_self, map_one]⟩
    ∀ a : S, ∃ e : S, IsIdempotentElem e ∧
      {x : Sˢʸᵐ | CommJordan.quadOp F (SymAlg.sym a) x = 0} =
        Set.range (CommJordan.quadOp F (SymAlg.sym e)) := by
  let _ : Invertible (2 : T) :=
    ⟨algebraMap F T (⅟(2 : F)),
      by rw [← map_ofNat (algebraMap F T) 2, ← map_mul, invOf_mul_self, map_one],
      by rw [← map_ofNat (algebraMap F T) 2, ← map_mul, mul_invOf_self, map_one]⟩
  intro _ a
  obtain ⟨eT, heT_id, heq⟩ := hT (φ a)
  refine ⟨φ.symm eT, ?_, ?_⟩
  · rw [isIdempotentElem_iff, ← map_mul, heT_id.eq]
  · ext x
    have hx := Set.ext_iff.mp heq (SymAlg.sym (φ (SymAlg.unsym x)))
    simp only [Set.mem_ofPred_eq, Set.mem_range] at hx ⊢
    have hlhs : CommJordan.quadOp F (SymAlg.sym a) x = 0 ↔
        CommJordan.quadOp F (SymAlg.sym (φ a)) (SymAlg.sym (φ (SymAlg.unsym x))) = 0 := by
      rw [← SymAlg.unsym_injective.eq_iff, ← SymAlg.unsym_injective.eq_iff,
        CommJordan.unsym_quadOp, CommJordan.unsym_quadOp, SymAlg.unsym_sym, SymAlg.unsym_sym,
        SymAlg.unsym_sym, SymAlg.unsym_zero, SymAlg.unsym_zero, ← map_mul, ← map_mul]
      exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ φ.injective (by rwa [map_zero])⟩
    have hrhs : (∃ y : Sˢʸᵐ, CommJordan.quadOp F (SymAlg.sym (φ.symm eT)) y = x) ↔
        ∃ z : Tˢʸᵐ, CommJordan.quadOp F (SymAlg.sym eT) z = SymAlg.sym (φ (SymAlg.unsym x)) := by
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨SymAlg.sym (φ (SymAlg.unsym y)), SymAlg.unsym_injective ?_⟩
        rw [CommJordan.unsym_quadOp, CommJordan.unsym_quadOp, SymAlg.unsym_sym, SymAlg.unsym_sym,
          SymAlg.unsym_sym, map_mul, map_mul, SymAlg.unsym_sym, AlgEquiv.apply_symm_apply]
      · rintro ⟨z, hz⟩
        refine ⟨SymAlg.sym (φ.symm (SymAlg.unsym z)), SymAlg.unsym_injective ?_⟩
        have hz' := congrArg SymAlg.unsym hz
        rw [CommJordan.unsym_quadOp, SymAlg.unsym_sym, SymAlg.unsym_sym] at hz'
        rw [CommJordan.unsym_quadOp, SymAlg.unsym_sym, SymAlg.unsym_sym, ← map_mul, ← map_mul,
          hz', AlgEquiv.symm_apply_apply]
    exact hlhs.trans (hx.trans hrhs.symm)

/-- Every finite-dimensional semisimple associative almost inner Rickart algebra over `ℝ` is an
inner RJ-algebra with respect to the symmetrized Jordan multiplication on `Sˢʸᵐ`. -/
theorem remark_1027_innerRJ_real {S : Type u} [Ring S] [Algebra ℝ S] [FiniteDimensional ℝ S]
    [IsSemisimpleRing S] (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℝ S) ⊥) :
    let _ : Invertible (2 : S) :=
      ⟨algebraMap ℝ S (⅟(2 : ℝ)),
        by rw [← map_ofNat (algebraMap ℝ S) 2, ← map_mul, invOf_mul_self, map_one],
        by rw [← map_ofNat (algebraMap ℝ S) 2, ← map_mul, mul_invOf_self, map_one]⟩
    ∀ a : S, ∃ e : S, IsIdempotentElem e ∧
      {x : Sˢʸᵐ | CommJordan.quadOp ℝ (SymAlg.sym a) x = 0} =
        Set.range (CommJordan.quadOp ℝ (SymAlg.sym e)) := by
  obtain ⟨_, D, _, _, ⟨φ⟩, _⟩ := semisimple_almostInnerRickart_classification_real hA
  exact innerRJ_of_algEquiv φ pi_divisionRing_innerRJ

/-- Every finite-dimensional semisimple associative almost inner Rickart algebra over `ℂ` is an
inner RJ-algebra with respect to the symmetrized Jordan multiplication on `Sˢʸᵐ`. -/
theorem remark_1027_innerRJ_complex {S : Type*} [Ring S] [Algebra ℂ S] [FiniteDimensional ℂ S]
    [IsSemisimpleRing S] (hA : IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℂ S) ⊥) :
    let _ : Invertible (2 : S) :=
      ⟨algebraMap ℂ S (⅟(2 : ℂ)),
        by rw [← map_ofNat (algebraMap ℂ S) 2, ← map_mul, invOf_mul_self, map_one],
        by rw [← map_ofNat (algebraMap ℂ S) 2, ← map_mul, mul_invOf_self, map_one]⟩
    ∀ a : S, ∃ e : S, IsIdempotentElem e ∧
      {x : Sˢʸᵐ | CommJordan.quadOp ℂ (SymAlg.sym a) x = 0} =
        Set.range (CommJordan.quadOp ℂ (SymAlg.sym e)) := by
  obtain ⟨_, ⟨φ⟩⟩ := semisimple_almostInnerRickart_classification_complex hA
  exact innerRJ_of_algEquiv φ pi_divisionRing_innerRJ

/-- `M_3(ℂ)` witnesses that the cube-vanishing condition on nilpotent elements is not sufficient
for a finite-dimensional associative algebra to be an almost inner Rickart algebra. -/
theorem remark_1027_counterexample :
    (∀ a : Matrix (Fin 3) (Fin 3) ℂ, IsNilpotent a → a ^ 3 = 0) ∧
      ¬ IsAlmostInnerRickart (⊤ : NonUnitalSubalgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ)) ⊥ :=
  ⟨proposition_333, matrix_not_isAlmostInnerRickart (by decide : 2 ≤ 3)⟩

end Papers.arxiv_2310_11519
