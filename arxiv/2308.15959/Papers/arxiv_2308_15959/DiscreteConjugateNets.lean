module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v1),
   https://arxiv.org/abs/2308.15959v1, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.LatticePotential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multidimensional Discrete Conjugate Nets and Discrete Darboux Equations

This module formalizes the geometric and algebraic theory of multidimensional discrete conjugate
nets (lattices of planar quadrilaterals) under standard Lean axioms:

* Planar-quadrilateral definition of a discrete conjugate net (`IsDiscreteConjugateNet`) in an
  arbitrary affine space and equivalence with the discrete Laplace system
  (`IsDiscreteLaplaceSystem`) under non-collinearity of elementary lattice stars.
* Cubic compatibility of the discrete Laplace system, existence of nonvanishing discrete Lamé
  coefficients via the multiplicative discrete Poincaré lemma, and the second-order discrete
  Laplace equation for the Lamé coefficients.
* Scaled discrete tangent vectors (`discreteScaledTangent`), discrete rotation coefficients
  (`discreteRotationCoeff`), linear and adjoint shift equations, forward and converse derivations
  of the discrete Darboux (multidimensional quadrilateral lattice) equations, and a global
  three-dimensional non-vacuity witness in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.arxiv_2308_15959.IsDiscreteConjugateNet`,
  `Papers.arxiv_2308_15959.isDiscreteConjugateNet_def`,
  `Papers.arxiv_2308_15959.isDiscreteConjugateNet_iff`
* `Papers.arxiv_2308_15959.IsDiscreteLaplaceSystem`,
  `Papers.arxiv_2308_15959.isDiscreteLaplaceSystem_def`,
  `Papers.arxiv_2308_15959.isDiscreteLaplaceSystem_iff`,
  `Papers.arxiv_2308_15959.IsDiscreteLaplaceSystem.isDiscreteConjugateNet`,
  `Papers.arxiv_2308_15959.discreteLaplaceSystem_unique`,
  `Papers.arxiv_2308_15959.exists_discreteLaplaceSystem_of_isDiscreteConjugateNet`
* `Papers.arxiv_2308_15959.discreteLaplaceSystem_compatibility`,
  `Papers.arxiv_2308_15959.exists_discreteLameCoeff_of_closed`,
  `Papers.arxiv_2308_15959.exists_discreteLameCoeff_of_isDiscreteLaplaceSystem`,
  `Papers.arxiv_2308_15959.discreteLameCoeff_laplace_eq`
* `Papers.arxiv_2308_15959.discreteScaledTangent`,
  `Papers.arxiv_2308_15959.discreteRotationCoeff`,
  `Papers.arxiv_2308_15959.discreteScaledTangent_edge`,
  `Papers.arxiv_2308_15959.discreteScaledTangent_shift_sub`,
  `Papers.arxiv_2308_15959.discreteLameCoeff_shift_sub`,
  `Papers.arxiv_2308_15959.discreteDarboux_eq`,
  `Papers.arxiv_2308_15959.discreteDarboux_converse`
* `Papers.arxiv_2308_15959.dcnWitnessPsiFin3`,
  `Papers.arxiv_2308_15959.dcnWitnessRFin3`,
  `Papers.arxiv_2308_15959.dcnWitnessAFin3`,
  `Papers.arxiv_2308_15959.dcnWitnessHFin3`,
  `Papers.arxiv_2308_15959.dcnWitnessFin3_valid`

## Source correspondence

* `OCNMP_Special_1_Doliwa.tex` (`arXiv:2308.15959v1`):
  - Section 3.4, Definition 3.4: `IsDiscreteConjugateNet`, `isDiscreteConjugateNet_def`,
    `isDiscreteConjugateNet_iff`.
  - Section 3.4, `\label{eq:Laplace-dis}`: `IsDiscreteLaplaceSystem`,
    `IsDiscreteLaplaceSystem.isDiscreteConjugateNet`, `discreteLaplaceSystem_unique`,
    `exists_discreteLaplaceSystem_of_isDiscreteConjugateNet`.
  - Section 3.4, `\label{def:A-H}` and Eq. (3.37) (unlabelled):
    `discreteLaplaceSystem_compatibility`, `exists_discreteLameCoeff_of_closed`,
    `exists_discreteLameCoeff_of_isDiscreteLaplaceSystem`, `discreteLameCoeff_laplace_eq`.
  - Section 3.4,
    `\label{eq:MQL-Q}`: `discreteScaledTangent`, `discreteRotationCoeff`,
    `discreteScaledTangent_edge`, `discreteScaledTangent_shift_sub`,
    `discreteLameCoeff_shift_sub`, `discreteDarboux_eq`, `discreteDarboux_converse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_15959

open LatticePotential
open scoped Affine EuclideanSpace

section Helpers

private lemma eq_of_linearIndependent_two {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {v₀ v₁ : V} (hli : LinearIndependent K ![v₀, v₁]) {a₀ a₁ b₀ b₁ : K}
    (h : a₀ • v₀ + a₁ • v₁ = b₀ • v₀ + b₁ • v₁) : a₀ = b₀ ∧ a₁ = b₁ := by
  have hzero : (a₀ - b₀) • v₀ + (a₁ - b₁) • v₁ = 0 := by
    rw [sub_smul, sub_smul]
    calc
      (a₀ • v₀ - b₀ • v₀) + (a₁ • v₁ - b₁ • v₁)
        = (a₀ • v₀ + a₁ • v₁) - (b₀ • v₀ + b₁ • v₁) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hlin := Fintype.linearIndependent_iff.mp hli ![a₀ - b₀, a₁ - b₁]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlin
  exact ⟨sub_eq_zero.mp (hlin hzero 0), sub_eq_zero.mp (hlin hzero 1)⟩

private lemma eq_of_linearIndependent_three {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {v₀ v₁ v₂ : V} (hli : LinearIndependent K ![v₀, v₁, v₂]) {a₀ a₁ a₂ b₀ b₁ b₂ : K}
    (h : a₀ • v₀ + a₁ • v₁ + a₂ • v₂ = b₀ • v₀ + b₁ • v₁ + b₂ • v₂) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have hzero : (a₀ - b₀) • v₀ + (a₁ - b₁) • v₁ + (a₂ - b₂) • v₂ = 0 := by
    rw [sub_smul, sub_smul, sub_smul]
    calc
      (a₀ • v₀ - b₀ • v₀) + (a₁ • v₁ - b₁ • v₁) + (a₂ • v₂ - b₂ • v₂)
        = (a₀ • v₀ + a₁ • v₁ + a₂ • v₂) - (b₀ • v₀ + b₁ • v₁ + b₂ • v₂) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have hlin := Fintype.linearIndependent_iff.mp hli ![a₀ - b₀, a₁ - b₁, a₂ - b₂]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hlin
  exact ⟨sub_eq_zero.mp (hlin hzero 0), sub_eq_zero.mp (hlin hzero 1),
    sub_eq_zero.mp (hlin hzero 2)⟩

private lemma range_vec3_eq_set {α : Type*} (x y z : α) :
    Set.range ![x, y, z] = ({x, y, z} : Set α) := by
  ext w
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma insertNth_latticeShift {m : ℕ} (a : Fin (m + 1)) (z : ℤ) (y : Fin m → ℤ)
    (q : Fin m) :
    a.insertNth z (latticeShift y q) = latticeShift (a.insertNth z y) (a.succAbove q) := by
  ext j
  refine a.succAboveCases ?_ (fun r ↦ ?_) j
  · rw [Fin.insertNth_apply_same, latticeShift_of_ne _ (a.succAbove_ne q).symm,
      Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    rcases eq_or_ne r q with rfl | hrq
    · rw [latticeShift_self, latticeShift_self, Fin.insertNth_apply_succAbove]
    · have hne : a.succAbove r ≠ a.succAbove q := fun h ↦ hrq (Fin.succAbove_right_injective h)
      rw [latticeShift_of_ne _ hrq, latticeShift_of_ne _ hne, Fin.insertNth_apply_succAbove]

private lemma removeNth_latticeShift_succAbove {m : ℕ} (a : Fin (m + 1)) (n : Fin (m + 1) → ℤ)
    (q : Fin m) :
    a.removeNth (latticeShift n (a.succAbove q)) = latticeShift (a.removeNth n) q := by
  ext r
  rw [Fin.removeNth_apply]
  rcases eq_or_ne r q with rfl | hrq
  · rw [latticeShift_self, latticeShift_self, Fin.removeNth_apply]
  · have hne : a.succAbove r ≠ a.succAbove q := fun h ↦ hrq (Fin.succAbove_right_injective h)
    rw [latticeShift_of_ne _ hne, latticeShift_of_ne _ hrq, Fin.removeNth_apply]

end Helpers

section ConjugateNetAndLaplace

/-- A multidimensional discrete conjugate net in an affine space `P` over `K` is a lattice map
`r : (Fin N → ℤ) → P` such that for every lattice site `n` and every pair of distinct coordinate
directions `a ≠ b`, the four vertices of the elementary `(a, b)`-quadrilateral are coplanar. -/
def IsDiscreteConjugateNet {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] {N : ℕ} (r : (Fin N → ℤ) → P) : Prop :=
  ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
    Coplanar K
      ({r n, r (latticeShift n a), r (latticeShift n b),
        r (latticeShift (latticeShift n a) b)} : Set P)

/-- Definitional characterization of `IsDiscreteConjugateNet`. -/
theorem isDiscreteConjugateNet_def {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] {N : ℕ} (r : (Fin N → ℤ) → P) :
    IsDiscreteConjugateNet (K := K) r ↔
      ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
        Coplanar K
          ({r n, r (latticeShift n a), r (latticeShift n b),
            r (latticeShift (latticeShift n a) b)} : Set P) := Iff.rfl

/-- Pointwise characterization of `IsDiscreteConjugateNet`. -/
@[simp, grind =]
theorem isDiscreteConjugateNet_iff {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] {N : ℕ} (r : (Fin N → ℤ) → P) :
    IsDiscreteConjugateNet (K := K) r ↔
      ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
        Coplanar K
          ({r n, r (latticeShift n a), r (latticeShift n b),
            r (latticeShift (latticeShift n a) b)} : Set P) := Iff.rfl

/-- A lattice map `r : (Fin N → ℤ) → V` satisfies the discrete Laplace system with coefficients
`A : Fin N → Fin N → (Fin N → ℤ) → K` if every elementary diagonal difference `r^{a,b} - r` is
expressed as `A_{ab} (r^a - r) + A_{ba} (r^b - r)` for `a ≠ b`. -/
def IsDiscreteLaplaceSystem {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (r : (Fin N → ℤ) → V) (A : Fin N → Fin N → (Fin N → ℤ) → K) : Prop :=
  ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
    r (latticeShift (latticeShift n a) b) - r n =
      A a b n • (r (latticeShift n a) - r n) + A b a n • (r (latticeShift n b) - r n)

/-- Definitional characterization of `IsDiscreteLaplaceSystem`. -/
theorem isDiscreteLaplaceSystem_def {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (r : (Fin N → ℤ) → V) (A : Fin N → Fin N → (Fin N → ℤ) → K) :
    IsDiscreteLaplaceSystem r A ↔
      ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
        r (latticeShift (latticeShift n a) b) - r n =
          A a b n • (r (latticeShift n a) - r n) + A b a n • (r (latticeShift n b) - r n) :=
  Iff.rfl

/-- Pointwise characterization of `IsDiscreteLaplaceSystem`. -/
@[simp, grind =]
theorem isDiscreteLaplaceSystem_iff {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (r : (Fin N → ℤ) → V) (A : Fin N → Fin N → (Fin N → ℤ) → K) :
    IsDiscreteLaplaceSystem r A ↔
      ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
        r (latticeShift (latticeShift n a) b) - r n =
          A a b n • (r (latticeShift n a) - r n) + A b a n • (r (latticeShift n b) - r n) :=
  Iff.rfl

/-- Every solution of a discrete Laplace system over a field `K` is a discrete conjugate net. -/
theorem IsDiscreteLaplaceSystem.isDiscreteConjugateNet {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {N : ℕ} {r : (Fin N → ℤ) → V} {A : Fin N → Fin N → (Fin N → ℤ) → K}
    (hL : IsDiscreteLaplaceSystem r A) :
    IsDiscreteConjugateNet (K := K) r := by
  intro a b n hab
  let p₀ := r n
  let p₁ := r (latticeShift n a)
  let p₂ := r (latticeShift n b)
  let p₃ := r (latticeShift (latticeShift n a) b)
  have hp₃ : p₃ ∈ affineSpan K ({p₀, p₁, p₂} : Set V) := by
    have hp₀ : p₀ ∈ affineSpan K ({p₀, p₁, p₂} : Set V) := mem_affineSpan K (by simp)
    have hp₁ : p₁ ∈ affineSpan K ({p₀, p₁, p₂} : Set V) := mem_affineSpan K (by simp)
    have hp₂ : p₂ ∈ affineSpan K ({p₀, p₁, p₂} : Set V) := mem_affineSpan K (by simp)
    have hv : p₃ -ᵥ p₀ ∈ (affineSpan K ({p₀, p₁, p₂} : Set V)).direction := by
      change p₃ - p₀ ∈ (affineSpan K ({p₀, p₁, p₂} : Set V)).direction
      rw [hL a b n hab]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hp₁ hp₀))
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hp₂ hp₀))
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp₀
  have hset : ({p₀, p₁, p₂, p₃} : Set V) = insert p₃ ({p₀, p₁, p₂} : Set V) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  change Coplanar K ({p₀, p₁, p₂, p₃} : Set V)
  rw [hset, coplanar_insert_iff_of_mem_affineSpan hp₃]
  exact (collinear_pair K p₁ p₂).coplanar_insert p₀

/-- Uniqueness of the off-diagonal discrete Laplace coefficients `A a b n` (`a ≠ b`) when
elementary lattice edge vectors in distinct directions are linearly independent. -/
theorem discreteLaplaceSystem_unique {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    {r : (Fin N → ℤ) → V} {A₁ A₂ : Fin N → Fin N → (Fin N → ℤ) → K}
    (hL₁ : IsDiscreteLaplaceSystem r A₁) (hL₂ : IsDiscreteLaplaceSystem r A₂)
    (hli : ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
      LinearIndependent K ![r (latticeShift n a) - r n, r (latticeShift n b) - r n])
    {a b : Fin N} (n : Fin N → ℤ) (hab : a ≠ b) :
    A₁ a b n = A₂ a b n := by
  have heq :
      A₁ a b n • (r (latticeShift n a) - r n) + A₁ b a n • (r (latticeShift n b) - r n) =
        A₂ a b n • (r (latticeShift n a) - r n) + A₂ b a n • (r (latticeShift n b) - r n) := by
    rw [← hL₁ a b n hab, ← hL₂ a b n hab]
  exact (eq_of_linearIndependent_two (hli a b n hab) heq).1

/-- Every discrete conjugate net over a field `K` whose elementary lattice triples
`{r n, r(n + e_a), r(n + e_b)}` (`a ≠ b`) are non-collinear satisfies a discrete Laplace
system. -/
theorem exists_discreteLaplaceSystem_of_isDiscreteConjugateNet {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {N : ℕ} {r : (Fin N → ℤ) → V}
    (hnet : IsDiscreteConjugateNet (K := K) r)
    (hncol : ∀ a b : Fin N, ∀ n : Fin N → ℤ, a ≠ b →
      ¬ Collinear K ({r n, r (latticeShift n a), r (latticeShift n b)} : Set V)) :
    ∃ A : Fin N → Fin N → (Fin N → ℤ) → K, IsDiscreteLaplaceSystem r A := by
  classical
  have hex : ∀ (a b : Fin N) (n : Fin N → ℤ), a ≠ b →
      ∃ c₁ c₂ : K,
        r (latticeShift (latticeShift n a) b) - r n =
          c₁ • (r (latticeShift n a) - r n) + c₂ • (r (latticeShift n b) - r n) := by
    intro a b n hab
    let p₀ := r n
    let p₁ := r (latticeShift n a)
    let p₂ := r (latticeShift n b)
    let p₃ := r (latticeShift (latticeShift n a) b)
    have hcop : Coplanar K ({p₀, p₁, p₂, p₃} : Set V) := hnet a b n hab
    have hfd4 : FiniteDimensional K (vectorSpan K ({p₀, p₁, p₂, p₃} : Set V)) :=
      finiteDimensional_vectorSpan_of_finite K (Set.toFinite _)
    have hind : AffineIndependent K ![p₀, p₁, p₂] :=
      affineIndependent_iff_not_collinear_set.mpr (hncol a b n hab)
    have hfr3 : Module.finrank K (vectorSpan K ({p₀, p₁, p₂} : Set V)) = 2 := by
      rw [← range_vec3_eq_set p₀ p₁ p₂, hind.finrank_vectorSpan (Fintype.card_fin 3)]
    have hle : vectorSpan K ({p₀, p₁, p₂} : Set V) ≤ vectorSpan K ({p₀, p₁, p₂, p₃} : Set V) :=
      vectorSpan_mono K (by rintro x (rfl | rfl | rfl) <;> simp)
    have hfr4 : Module.finrank K (vectorSpan K ({p₀, p₁, p₂, p₃} : Set V)) ≤ 2 :=
      coplanar_iff_finrank_le_two.mp hcop
    have heq_span :
        vectorSpan K ({p₀, p₁, p₂} : Set V) = vectorSpan K ({p₀, p₁, p₂, p₃} : Set V) :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : p₃ -ᵥ p₀ ∈ vectorSpan K ({p₀, p₁, p₂} : Set V) := by
      rw [heq_span]; exact vsub_mem_vectorSpan K (by simp) (by simp)
    rw [vectorSpan_eq_span_vsub_set_right K (by simp : p₀ ∈ ({p₀, p₁, p₂} : Set V))] at hmem
    have himg : ((· -ᵥ p₀) '' ({p₀, p₁, p₂} : Set V)) = {0, p₁ - p₀, p₂ - p₀} := by
      ext v
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, vsub_eq_sub]
      exact ⟨by rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp,
        by rintro (rfl | rfl | rfl)
           · exact ⟨p₀, Or.inl rfl, sub_self p₀⟩
           · exact ⟨p₁, Or.inr (Or.inl rfl), rfl⟩
           · exact ⟨p₂, Or.inr (Or.inr rfl), rfl⟩⟩
    rw [himg, Submodule.span_insert_zero, Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨c₁, c₂, hc⟩
    exact ⟨c₁, c₂, hc.symm⟩
  let A : Fin N → Fin N → (Fin N → ℤ) → K := fun a b n ↦
    if h : a < b then (hex a b n h.ne).choose
    else if h' : b < a then (hex b a n h'.ne).choose_spec.choose
    else 0
  refine ⟨A, fun a b n hab ↦ ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hnot : ¬ b < a := lt_asymm hlt
    have ha : A a b n = (hex a b n hlt.ne).choose := by simp [A, hlt]
    have hb : A b a n = (hex a b n hlt.ne).choose_spec.choose := by simp [A, hlt, hnot]
    rw [ha, hb]
    exact (hex a b n hlt.ne).choose_spec.choose_spec
  · exact absurd rfl hab
  · have hnot : ¬ a < b := lt_asymm hgt
    have ha : A a b n = (hex b a n hgt.ne).choose_spec.choose := by simp [A, hgt, hnot]
    have hb : A b a n = (hex b a n hgt.ne).choose := by simp [A, hgt]
    rw [ha, hb, latticeShift_comm n a b, add_comm]
    exact (hex b a n hgt.ne).choose_spec.choose_spec

end ConjugateNetAndLaplace

section CompatibilityAndLame

/-- Cubic compatibility of the discrete Laplace system: if the three edge vectors along distinct
directions `a, b, c` at site `n` are linearly independent, then the coefficients `A` satisfy both
the multiplicative closedness identity and the second-order shift relation around the elementary
`(a, b, c)`-cube. -/
theorem discreteLaplaceSystem_compatibility {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {N : ℕ} {r : (Fin N → ℤ) → V} {A : Fin N → Fin N → (Fin N → ℤ) → K}
    (hL : IsDiscreteLaplaceSystem r A) {a b c : Fin N} {n : Fin N → ℤ}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hli : LinearIndependent K
      ![r (latticeShift n a) - r n, r (latticeShift n b) - r n, r (latticeShift n c) - r n]) :
    A a b (latticeShift n c) * A a c n = A a c (latticeShift n b) * A a b n ∧
      A c a (latticeShift n b) * A c b n =
        1 + A a b (latticeShift n c) * (A c a n - 1) +
          A b a (latticeShift n c) * (A c b n - 1) := by
  let va := r (latticeShift n a) - r n
  let vb := r (latticeShift n b) - r n
  let vc := r (latticeShift n c) - r n
  have h_ac_c :
      r (latticeShift (latticeShift n c) a) - r (latticeShift n c) =
        A a c n • va + (A c a n - 1) • vc := by
    rw [latticeShift_comm n c a]
    calc
      r (latticeShift (latticeShift n a) c) - r (latticeShift n c)
        = (r (latticeShift (latticeShift n a) c) - r n) - vc := by dsimp [vc]; abel
      _ = (A a c n • va + A c a n • vc) - vc := by rw [hL a c n hac]
      _ = A a c n • va + (A c a n - 1) • vc := by module
  have h_bc_c :
      r (latticeShift (latticeShift n c) b) - r (latticeShift n c) =
        A b c n • vb + (A c b n - 1) • vc := by
    rw [latticeShift_comm n c b]
    calc
      r (latticeShift (latticeShift n b) c) - r (latticeShift n c)
        = (r (latticeShift (latticeShift n b) c) - r n) - vc := by dsimp [vc]; abel
      _ = (A b c n • vb + A c b n • vc) - vc := by rw [hL b c n hbc]
      _ = A b c n • vb + (A c b n - 1) • vc := by module
  have h_ab_b :
      r (latticeShift (latticeShift n b) a) - r (latticeShift n b) =
        A a b n • va + (A b a n - 1) • vb := by
    rw [latticeShift_comm n b a]
    calc
      r (latticeShift (latticeShift n a) b) - r (latticeShift n b)
        = (r (latticeShift (latticeShift n a) b) - r n) - vb := by dsimp [vb]; abel
      _ = (A a b n • va + A b a n • vb) - vb := by rw [hL a b n hab]
      _ = A a b n • va + (A b a n - 1) • vb := by module
  have h_cb_b :
      r (latticeShift (latticeShift n b) c) - r (latticeShift n b) =
        A c b n • vc + (A b c n - 1) • vb := by
    calc
      r (latticeShift (latticeShift n b) c) - r (latticeShift n b)
        = (r (latticeShift (latticeShift n b) c) - r n) - vb := by dsimp [vb]; abel
      _ = (A b c n • vb + A c b n • vc) - vb := by rw [hL b c n hbc]
      _ = A c b n • vc + (A b c n - 1) • vb := by module
  have hcube₁ :
      r (latticeShift (latticeShift (latticeShift n a) b) c) - r n =
        (A a b (latticeShift n c) * A a c n) • va +
          (A b a (latticeShift n c) * A b c n) • vb +
          (1 + A a b (latticeShift n c) * (A c a n - 1) +
            A b a (latticeShift n c) * (A c b n - 1)) • vc := by
    have hcomm : latticeShift (latticeShift (latticeShift n a) b) c =
        latticeShift (latticeShift (latticeShift n c) a) b := by
      rw [latticeShift_comm n c a, latticeShift_comm (latticeShift n a) c b]
    rw [hcomm]
    calc
      r (latticeShift (latticeShift (latticeShift n c) a) b) - r n
        = (r (latticeShift (latticeShift (latticeShift n c) a) b) - r (latticeShift n c)) +
            vc := by dsimp [vc]; abel
      _ = (A a b (latticeShift n c) •
              (r (latticeShift (latticeShift n c) a) - r (latticeShift n c)) +
            A b a (latticeShift n c) •
              (r (latticeShift (latticeShift n c) b) - r (latticeShift n c))) + vc := by
          rw [hL a b (latticeShift n c) hab]
      _ = (A a b (latticeShift n c) • (A a c n • va + (A c a n - 1) • vc) +
            A b a (latticeShift n c) • (A b c n • vb + (A c b n - 1) • vc)) + vc := by
          rw [h_ac_c, h_bc_c]
      _ = (A a b (latticeShift n c) * A a c n) • va +
            (A b a (latticeShift n c) * A b c n) • vb +
            (1 + A a b (latticeShift n c) * (A c a n - 1) +
              A b a (latticeShift n c) * (A c b n - 1)) • vc := by module
  have hcube₂ :
      r (latticeShift (latticeShift (latticeShift n a) b) c) - r n =
        (A a c (latticeShift n b) * A a b n) • va +
          (1 + A a c (latticeShift n b) * (A b a n - 1) +
            A c a (latticeShift n b) * (A b c n - 1)) • vb +
          (A c a (latticeShift n b) * A c b n) • vc := by
    rw [latticeShift_comm n a b]
    calc
      r (latticeShift (latticeShift (latticeShift n b) a) c) - r n
        = (r (latticeShift (latticeShift (latticeShift n b) a) c) - r (latticeShift n b)) +
            vb := by dsimp [vb]; abel
      _ = (A a c (latticeShift n b) •
              (r (latticeShift (latticeShift n b) a) - r (latticeShift n b)) +
            A c a (latticeShift n b) •
              (r (latticeShift (latticeShift n b) c) - r (latticeShift n b))) + vb := by
          rw [hL a c (latticeShift n b) hac]
      _ = (A a c (latticeShift n b) • (A a b n • va + (A b a n - 1) • vb) +
            A c a (latticeShift n b) • (A c b n • vc + (A b c n - 1) • vb)) + vb := by
          rw [h_ab_b, h_cb_b]
      _ = (A a c (latticeShift n b) * A a b n) • va +
            (1 + A a c (latticeShift n b) * (A b a n - 1) +
              A c a (latticeShift n b) * (A b c n - 1)) • vb +
            (A c a (latticeShift n b) * A c b n) • vc := by module
  obtain ⟨ha_eq, _, hc_eq⟩ := eq_of_linearIndependent_three hli (hcube₁.symm.trans hcube₂)
  exact ⟨ha_eq, hc_eq.symm⟩

/-- Existence of nonvanishing discrete Lamé coefficients `H_a(n)` parametrizing off-diagonal
discrete Laplace coefficients as `A a b n = H a (latticeShift n b) / H a n` (`a ≠ b`) from
multiplicative closedness. -/
theorem exists_discreteLameCoeff_of_closed {K : Type*} [Field K] {N : ℕ}
    (A : Fin N → Fin N → (Fin N → ℤ) → K)
    (hne : ∀ a b n, a ≠ b → A a b n ≠ 0)
    (hclosed : ∀ a b c n, a ≠ b → b ≠ c → a ≠ c →
      A a b (latticeShift n c) * A a c n = A a c (latticeShift n b) * A a b n) :
    ∃ H : Fin N → (Fin N → ℤ) → K,
      (∀ a n, H a n ≠ 0) ∧
        ∀ a b n, a ≠ b → A a b n = H a (latticeShift n b) / H a n := by
  classical
  cases N with
  | zero =>
    exact ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | succ m =>
    have hslice : ∀ (a : Fin (m + 1)) (z : ℤ),
        ∃ φ : (Fin m → ℤ) → K,
          (∀ y, φ y ≠ 0) ∧
            ∀ q y, φ (latticeShift y q) / φ y = A a (a.succAbove q) (a.insertNth z y) := by
      intro a z
      let v : Fin m → (Fin m → ℤ) → K :=
        fun q y ↦ A a (a.succAbove q) (a.insertNth z y)
      have hv_ne : ∀ q y, v q y ≠ 0 :=
        fun q y ↦ hne a (a.succAbove q) (a.insertNth z y) (a.succAbove_ne q).symm
      have hv_closed : ∀ q₁ q₂ y,
          v q₁ (latticeShift y q₂) / v q₁ y = v q₂ (latticeShift y q₁) / v q₂ y := by
        intro q₁ q₂ y
        rcases eq_or_ne q₁ q₂ with rfl | hq
        · rfl
        · have hb₁ : a ≠ a.succAbove q₁ := (a.succAbove_ne q₁).symm
          have hb₂ : a ≠ a.succAbove q₂ := (a.succAbove_ne q₂).symm
          have hb₁₂ : a.succAbove q₁ ≠ a.succAbove q₂ :=
            fun h ↦ hq (Fin.succAbove_right_injective h)
          dsimp [v]
          rw [insertNth_latticeShift, insertNth_latticeShift,
            div_eq_div_iff (hv_ne q₁ y) (hv_ne q₂ y)]
          exact hclosed a (a.succAbove q₁) (a.succAbove q₂) (a.insertNth z y) hb₁ hb₁₂ hb₂
      obtain ⟨φ, hφ_ne, _, hφ⟩ := exists_nonzero_lattice_potential_of_closed v hv_ne hv_closed
      exact ⟨φ, hφ_ne, hφ⟩
    choose φ hφ_ne hφ using hslice
    refine ⟨fun a n ↦ φ a (n a) (a.removeNth n), fun a n ↦ hφ_ne a (n a) (a.removeNth n), ?_⟩
    intro a b n hab
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hab.symm
    have hna : latticeShift n (a.succAbove q) a = n a :=
      latticeShift_of_ne n (a.succAbove_ne q).symm
    dsimp only
    rw [hna, removeNth_latticeShift_succAbove, hφ a (n a) q (a.removeNth n),
      Fin.insertNth_self_removeNth]

/-- Existence of nonvanishing discrete Lamé coefficients directly from a discrete Laplace system
with nonvanishing off-diagonal coefficients and linearly independent elementary $3$-stars. -/
theorem exists_discreteLameCoeff_of_isDiscreteLaplaceSystem {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {N : ℕ} {r : (Fin N → ℤ) → V}
    {A : Fin N → Fin N → (Fin N → ℤ) → K}
    (hL : IsDiscreteLaplaceSystem r A)
    (hne : ∀ a b n, a ≠ b → A a b n ≠ 0)
    (hli : ∀ a b c n, a ≠ b → b ≠ c → a ≠ c →
      LinearIndependent K
        ![r (latticeShift n a) - r n, r (latticeShift n b) - r n, r (latticeShift n c) - r n]) :
    ∃ H : Fin N → (Fin N → ℤ) → K,
      (∀ a n, H a n ≠ 0) ∧
        ∀ a b n, a ≠ b → A a b n = H a (latticeShift n b) / H a n :=
  exists_discreteLameCoeff_of_closed A hne fun a b c n hab hbc hac ↦
    (discreteLaplaceSystem_compatibility hL hab hbc hac (hli a b c n hab hbc hac)).1

/-- Second-order discrete Laplace equation satisfied by the discrete Lamé coefficients `H_c` for
distinct directions `a, b, c`. -/
theorem discreteLameCoeff_laplace_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {r : (Fin N → ℤ) → V} {A : Fin N → Fin N → (Fin N → ℤ) → K}
    {H : Fin N → (Fin N → ℤ) → K}
    (hL : IsDiscreteLaplaceSystem r A)
    (hH_ne : ∀ i m, H i m ≠ 0)
    (hAH : ∀ i j m, i ≠ j → A i j m = H i (latticeShift m j) / H i m)
    {a b c : Fin N} {n : Fin N → ℤ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hli : LinearIndependent K
      ![r (latticeShift n a) - r n, r (latticeShift n b) - r n, r (latticeShift n c) - r n]) :
    H c (latticeShift (latticeShift n a) b) - H c n =
      (H a (latticeShift (latticeShift n b) c) / H a (latticeShift n c)) *
        (H c (latticeShift n a) - H c n) +
      (H b (latticeShift (latticeShift n a) c) / H b (latticeShift n c)) *
        (H c (latticeShift n b) - H c n) := by
  have hrel := (discreteLaplaceSystem_compatibility hL hab hbc hac hli).2
  rw [hAH c a (latticeShift n b) hac.symm, hAH c b n hbc.symm,
    hAH a b (latticeShift n c) hab, hAH c a n hac.symm,
    hAH b a (latticeShift n c) hab.symm] at hrel
  rw [latticeShift_comm n b a, latticeShift_comm n c b, latticeShift_comm n c a] at hrel
  have hc0 : H c n ≠ 0 := hH_ne c n
  have hcb : H c (latticeShift n b) ≠ 0 := hH_ne c (latticeShift n b)
  have hac_ne : H a (latticeShift n c) ≠ 0 := hH_ne a (latticeShift n c)
  have hbc_ne : H b (latticeShift n c) ≠ 0 := hH_ne b (latticeShift n c)
  have hmul : H c (latticeShift (latticeShift n a) b) / H c n =
      1 + (H a (latticeShift (latticeShift n b) c) / H a (latticeShift n c)) *
        (H c (latticeShift n a) / H c n - 1) +
        (H b (latticeShift (latticeShift n a) c) / H b (latticeShift n c)) *
        (H c (latticeShift n b) / H c n - 1) := by
    rw [← hrel]; field_simp
  field_simp at hmul ⊢
  linear_combination hmul

end CompatibilityAndLame

section ScaledTangentsAndDarboux

/-- Scaled discrete tangent vector `X_a^n = (H_a^n)⁻¹ • (r^{n + e_a} - r^n)` along lattice
direction `a`. -/
def discreteScaledTangent {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {N : ℕ}
    (H : Fin N → (Fin N → ℤ) → K) (r : (Fin N → ℤ) → V) (a : Fin N) (n : Fin N → ℤ) : V :=
  (H a n)⁻¹ • (r (latticeShift n a) - r n)

/-- Definitional expansion of `discreteScaledTangent`. -/
theorem discreteScaledTangent_def {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {N : ℕ} (H : Fin N → (Fin N → ℤ) → K) (r : (Fin N → ℤ) → V) (a : Fin N) (n : Fin N → ℤ) :
    discreteScaledTangent H r a n = (H a n)⁻¹ • (r (latticeShift n a) - r n) := by rfl

/-- Pointwise evaluation of `discreteScaledTangent`. -/
@[simp, grind =]
theorem discreteScaledTangent_apply {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {N : ℕ} (H : Fin N → (Fin N → ℤ) → K) (r : (Fin N → ℤ) → V) (a : Fin N) (n : Fin N → ℤ) :
    discreteScaledTangent H r a n = (H a n)⁻¹ • (r (latticeShift n a) - r n) := by rfl

/-- Discrete rotation coefficient `Q_{ab}^n = (H_b^{n + e_a} - H_b^n) / H_a^{n + e_b}`. -/
def discreteRotationCoeff {K : Type*} [DivisionRing K] {N : ℕ}
    (H : Fin N → (Fin N → ℤ) → K) (a b : Fin N) (n : Fin N → ℤ) : K :=
  (H b (latticeShift n a) - H b n) / H a (latticeShift n b)

/-- Definitional expansion of `discreteRotationCoeff`. -/
theorem discreteRotationCoeff_def {K : Type*} [DivisionRing K] {N : ℕ}
    (H : Fin N → (Fin N → ℤ) → K) (a b : Fin N) (n : Fin N → ℤ) :
    discreteRotationCoeff H a b n =
      (H b (latticeShift n a) - H b n) / H a (latticeShift n b) := by rfl

/-- Pointwise evaluation of `discreteRotationCoeff`. -/
@[simp, grind =]
theorem discreteRotationCoeff_apply {K : Type*} [DivisionRing K] {N : ℕ}
    (H : Fin N → (Fin N → ℤ) → K) (a b : Fin N) (n : Fin N → ℤ) :
    discreteRotationCoeff H a b n =
      (H b (latticeShift n a) - H b n) / H a (latticeShift n b) := by rfl

/-- Edge-vector reconstruction `r^{n + e_a} - r^n = H_a^n • X_a^n` for nonvanishing `H_a^n`. -/
theorem discreteScaledTangent_edge {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {N : ℕ} {H : Fin N → (Fin N → ℤ) → K} (r : (Fin N → ℤ) → V) {a : Fin N} {n : Fin N → ℤ}
    (hH : H a n ≠ 0) :
    r (latticeShift n a) - r n = H a n • discreteScaledTangent H r a n := by
  rw [discreteScaledTangent_apply, smul_smul, mul_inv_cancel₀ hH, one_smul]

/-- Adjoint linear difference equation `H_b^{n + e_a} - H_b^n = H_a^{n + e_b} * Q_{ab}^n` for
nonvanishing `H_a^{n + e_b}`. -/
theorem discreteLameCoeff_shift_sub {K : Type*} [Field K] {N : ℕ}
    {H : Fin N → (Fin N → ℤ) → K} {a b : Fin N} {n : Fin N → ℤ}
    (hH : H a (latticeShift n b) ≠ 0) :
    H b (latticeShift n a) - H b n = H a (latticeShift n b) * discreteRotationCoeff H a b n := by
  rw [discreteRotationCoeff_apply, mul_div_cancel₀ _ hH]

/-- First-order linear shift system `X_a^{n + e_b} - X_a^n = Q_{ab}^n • X_b^n` (`a ≠ b`) for the
scaled discrete tangent vectors of a discrete Laplace system. -/
theorem discreteScaledTangent_shift_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {r : (Fin N → ℤ) → V} {A : Fin N → Fin N → (Fin N → ℤ) → K}
    {H : Fin N → (Fin N → ℤ) → K}
    (hL : IsDiscreteLaplaceSystem r A) (hH_ne : ∀ i m, H i m ≠ 0)
    (hAH : ∀ i j m, i ≠ j → A i j m = H i (latticeShift m j) / H i m)
    {a b : Fin N} {n : Fin N → ℤ} (hab : a ≠ b) :
    discreteScaledTangent H r a (latticeShift n b) - discreteScaledTangent H r a n =
      discreteRotationCoeff H a b n • discreteScaledTangent H r b n := by
  have ha0 : H a n ≠ 0 := hH_ne a n
  have hab_ne : H a (latticeShift n b) ≠ 0 := hH_ne a (latticeShift n b)
  have hb0 : H b n ≠ 0 := hH_ne b n
  have hlap := hL a b n hab
  rw [hAH a b n hab, hAH b a n hab.symm] at hlap
  have hedge_shift :
      r (latticeShift (latticeShift n b) a) - r (latticeShift n b) =
        (H a (latticeShift n b) / H a n) • (r (latticeShift n a) - r n) +
          ((H b (latticeShift n a) - H b n) / H b n) • (r (latticeShift n b) - r n) := by
    rw [latticeShift_comm n b a]
    calc
      r (latticeShift (latticeShift n a) b) - r (latticeShift n b)
        = (r (latticeShift (latticeShift n a) b) - r n) - (r (latticeShift n b) - r n) := by abel
      _ = ((H a (latticeShift n b) / H a n) • (r (latticeShift n a) - r n) +
            (H b (latticeShift n a) / H b n) • (r (latticeShift n b) - r n)) -
            (r (latticeShift n b) - r n) := by rw [hlap]
      _ = (H a (latticeShift n b) / H a n) • (r (latticeShift n a) - r n) +
            ((H b (latticeShift n a) / H b n - 1)) • (r (latticeShift n b) - r n) := by module
      _ = (H a (latticeShift n b) / H a n) • (r (latticeShift n a) - r n) +
            ((H b (latticeShift n a) - H b n) / H b n) • (r (latticeShift n b) - r n) := by
          rw [sub_div, div_self hb0]
  rw [discreteScaledTangent_apply, discreteScaledTangent_apply, discreteScaledTangent_apply,
    discreteRotationCoeff_apply, hedge_shift, smul_add, smul_smul, smul_smul, smul_smul]
  have hc₁ : (H a (latticeShift n b))⁻¹ * (H a (latticeShift n b) / H a n) = (H a n)⁻¹ := by
    field_simp
  have hc₂ : (H a (latticeShift n b))⁻¹ * ((H b (latticeShift n a) - H b n) / H b n) =
      ((H b (latticeShift n a) - H b n) / H a (latticeShift n b)) * (H b n)⁻¹ := by
    field_simp
  rw [hc₁, hc₂, add_sub_cancel_left]

/-- Discrete Darboux (multidimensional quadrilateral lattice) equation
`Q_{ab}^{n + e_c} - Q_{ab}^n = Q_{ac}^{n + e_b} * Q_{cb}^n` (`a, b, c` distinct) derived from
the discrete Laplace system. -/
theorem discreteDarboux_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {N : ℕ}
    {r : (Fin N → ℤ) → V} {A : Fin N → Fin N → (Fin N → ℤ) → K}
    {H : Fin N → (Fin N → ℤ) → K}
    (hL : IsDiscreteLaplaceSystem r A) (hH_ne : ∀ i m, H i m ≠ 0)
    (hAH : ∀ i j m, i ≠ j → A i j m = H i (latticeShift m j) / H i m)
    {a b c : Fin N} {n : Fin N → ℤ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hli : LinearIndependent K
      ![r (latticeShift n a) - r n, r (latticeShift n c) - r n, r (latticeShift n b) - r n]) :
    discreteRotationCoeff H a b (latticeShift n c) - discreteRotationCoeff H a b n =
      discreteRotationCoeff H a c (latticeShift n b) * discreteRotationCoeff H c b n := by
  have hlapH := discreteLameCoeff_laplace_eq hL hH_ne hAH hac hbc.symm hab hli
  have ha_bc : H a (latticeShift (latticeShift n b) c) ≠ 0 :=
    hH_ne a (latticeShift (latticeShift n b) c)
  have ha_b : H a (latticeShift n b) ≠ 0 := hH_ne a (latticeShift n b)
  have hc_b : H c (latticeShift n b) ≠ 0 := hH_ne c (latticeShift n b)
  simp only [discreteRotationCoeff_apply]
  rw [latticeShift_comm n c a, latticeShift_comm n c b, latticeShift_comm n b a]
  rw [latticeShift_comm n c b] at hlapH
  field_simp at hlapH ⊢
  linear_combination hlapH

/-- Converse of the discrete Darboux reduction: any system `(r, X, H, Q)` over a field `K`
satisfying the edge scaling `r^{n + e_a} - r^n = H_a^n • X_a^n`, the linear tangent system
`X_a^{n + e_b} - X_a^n = Q_{ab}^n • X_b^n`, the adjoint Lamé equation
`H_b^{n + e_a} - H_b^n = H_a^{n + e_b} * Q_{ab}^n`, and the discrete Darboux equations
`Q_{ab}^{n + e_c} - Q_{ab}^n = Q_{ac}^{n + e_b} * Q_{cb}^n` with nonvanishing `H` defines a
discrete Laplace system (hence a discrete conjugate net) whose Lamé coefficients satisfy the
second-order discrete Laplace equation. -/
theorem discreteDarboux_converse {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {N : ℕ}
    {r : (Fin N → ℤ) → V} {X : Fin N → (Fin N → ℤ) → V}
    {H : Fin N → (Fin N → ℤ) → K} {Q : Fin N → Fin N → (Fin N → ℤ) → K}
    (hH_ne : ∀ a n, H a n ≠ 0)
    (hrX : ∀ a n, r (latticeShift n a) - r n = H a n • X a n)
    (hlinX : ∀ a b n, a ≠ b → X a (latticeShift n b) - X a n = Q a b n • X b n)
    (hlinH : ∀ a b n, a ≠ b → H b (latticeShift n a) - H b n = H a (latticeShift n b) * Q a b n)
    (hDarboux : ∀ a b c n, a ≠ b → b ≠ c → a ≠ c →
      Q a b (latticeShift n c) - Q a b n = Q a c (latticeShift n b) * Q c b n) :
    IsDiscreteLaplaceSystem r (fun a b n ↦ H a (latticeShift n b) / H a n) ∧
      IsDiscreteConjugateNet (K := K) r ∧
      ∀ a b c n, a ≠ b → b ≠ c → a ≠ c →
        H c (latticeShift (latticeShift n a) b) - H c n =
          (H a (latticeShift (latticeShift n b) c) / H a (latticeShift n c)) *
            (H c (latticeShift n a) - H c n) +
          (H b (latticeShift (latticeShift n a) c) / H b (latticeShift n c)) *
            (H c (latticeShift n b) - H c n) := by
  have hLap : IsDiscreteLaplaceSystem r (fun a b n ↦ H a (latticeShift n b) / H a n) := by
    intro a b n hab
    have hXa : X a (latticeShift n b) = Q a b n • X b n + X a n :=
      sub_eq_iff_eq_add.mp (hlinX a b n hab)
    have hHb : H a (latticeShift n b) * Q a b n = H b (latticeShift n a) - H b n :=
      (hlinH a b n hab).symm
    have hcomm : latticeShift (latticeShift n a) b = latticeShift (latticeShift n b) a :=
      latticeShift_comm n a b
    have hstep :
        r (latticeShift (latticeShift n a) b) - r n =
          H a (latticeShift n b) • X a n + H b (latticeShift n a) • X b n := by
      calc
        r (latticeShift (latticeShift n a) b) - r n
          = (r (latticeShift (latticeShift n b) a) - r (latticeShift n b)) +
              (r (latticeShift n b) - r n) := by rw [← hcomm]; abel
        _ = H a (latticeShift n b) • X a (latticeShift n b) + H b n • X b n := by
            rw [hrX a (latticeShift n b), hrX b n]
        _ = H a (latticeShift n b) • (Q a b n • X b n + X a n) + H b n • X b n := by rw [hXa]
        _ = H a (latticeShift n b) • X a n +
              (H a (latticeShift n b) * Q a b n + H b n) • X b n := by module
        _ = H a (latticeShift n b) • X a n + H b (latticeShift n a) • X b n := by
            rw [hHb, sub_add_cancel]
    have ha0 : H a n ≠ 0 := hH_ne a n
    have hb0 : H b n ≠ 0 := hH_ne b n
    rw [hstep, hrX a n, hrX b n, smul_smul, smul_smul, div_mul_cancel₀ _ ha0,
      div_mul_cancel₀ _ hb0]
  refine ⟨hLap, hLap.isDiscreteConjugateNet, fun a b c n hab hbc hac ↦ ?_⟩
  have hQ_eq : ∀ i j m, i ≠ j →
      Q i j m = (H j (latticeShift m i) - H j m) / H i (latticeShift m j) := by
    intro i j m hij
    exact eq_div_of_mul_eq (hH_ne i (latticeShift m j)) (by rw [mul_comm, hlinH i j m hij])
  have hD := hDarboux a c b n hac hbc.symm hab
  rw [hQ_eq a c (latticeShift n b) hac, hQ_eq a c n hac,
    hQ_eq a b (latticeShift n c) hab, hQ_eq b c n hbc] at hD
  rw [latticeShift_comm n b a, latticeShift_comm n c b, latticeShift_comm n c a] at hD
  have ha_bc : H a (latticeShift (latticeShift n b) c) ≠ 0 :=
    hH_ne a (latticeShift (latticeShift n b) c)
  have ha_c : H a (latticeShift n c) ≠ 0 := hH_ne a (latticeShift n c)
  have hb_c : H b (latticeShift n c) ≠ 0 := hH_ne b (latticeShift n c)
  field_simp at hD ⊢
  linear_combination hD

end ScaledTangentsAndDarboux

section Witness3D

/-- Strictly positive separable denominator `1 + 2^(n 0) + 3^(n 1) + 5^(n 2)` for the
three-dimensional discrete conjugate net witness on `Fin 3 → ℤ`. -/
noncomputable def dcnWitnessPsiFin3 (n : Fin 3 → ℤ) : ℝ :=
  1 + (2 : ℝ) ^ n 0 + (3 : ℝ) ^ n 1 + (5 : ℝ) ^ n 2

/-- Three-dimensional discrete conjugate net witness
`r(n) = (dcnWitnessPsiFin3 n)⁻¹ • !₂[2^(n 0), 3^(n 1), 5^(n 2)]` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def dcnWitnessRFin3 (n : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (dcnWitnessPsiFin3 n)⁻¹ • !₂[(2 : ℝ) ^ n 0, (3 : ℝ) ^ n 1, (5 : ℝ) ^ n 2]

/-- Discrete Laplace coefficient witness `A a b n = ψ(n + e_a) / ψ(n + e_a + e_b)` on
`Fin 3 → ℤ`. -/
noncomputable def dcnWitnessAFin3 (a b : Fin 3) (n : Fin 3 → ℤ) : ℝ :=
  dcnWitnessPsiFin3 (latticeShift n a) /
    dcnWitnessPsiFin3 (latticeShift (latticeShift n a) b)

/-- Nonvanishing discrete Lamé coefficient witness `H a n = (ψ(n + e_a))⁻¹` on `Fin 3 → ℤ`. -/
noncomputable def dcnWitnessHFin3 (a : Fin 3) (n : Fin 3 → ℤ) : ℝ :=
  (dcnWitnessPsiFin3 (latticeShift n a))⁻¹

private noncomputable def baseCoord (k : Fin 3) (z : ℤ) : ℝ :=
  match k with
  | 0 => (2 : ℝ) ^ z
  | 1 => (3 : ℝ) ^ z
  | 2 => (5 : ℝ) ^ z

private lemma dcnWitnessRFin3_coord (n : Fin 3 → ℤ) (k : Fin 3) :
    dcnWitnessRFin3 n k = (dcnWitnessPsiFin3 n)⁻¹ * baseCoord k (n k) := by
  fin_cases k <;> rfl

private lemma dcnWitnessPsiFin3_eq_sum (n : Fin 3 → ℤ) :
    dcnWitnessPsiFin3 n = 1 + baseCoord 0 (n 0) + baseCoord 1 (n 1) + baseCoord 2 (n 2) := rfl

private lemma dcnWitnessPsiFin3_pos (n : Fin 3 → ℤ) : 0 < dcnWitnessPsiFin3 n := by
  dsimp [dcnWitnessPsiFin3]; positivity

private lemma dcnWitnessPsiFin3_ne_zero (n : Fin 3 → ℤ) : dcnWitnessPsiFin3 n ≠ 0 :=
  (dcnWitnessPsiFin3_pos n).ne'

private lemma baseCoord_shift_sub_pos (a : Fin 3) (z : ℤ) :
    0 < baseCoord a (z + 1) - baseCoord a z := by
  fin_cases a
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ z := by positivity
    have hpow : (2 : ℝ) ^ (z + 1) = (2 : ℝ) ^ z * 2 := zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) z
    dsimp [baseCoord]; linarith
  · have hpos : (0 : ℝ) < (3 : ℝ) ^ z := by positivity
    have hpow : (3 : ℝ) ^ (z + 1) = (3 : ℝ) ^ z * 3 := zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0) z
    dsimp [baseCoord]; linarith
  · have hpos : (0 : ℝ) < (5 : ℝ) ^ z := by positivity
    have hpow : (5 : ℝ) ^ (z + 1) = (5 : ℝ) ^ z * 5 := zpow_add_one₀ (by norm_num : (5 : ℝ) ≠ 0) z
    dsimp [baseCoord]; linarith

private lemma dcnWitnessPsiFin3_shift_sub (a : Fin 3) (n : Fin 3 → ℤ) :
    dcnWitnessPsiFin3 (latticeShift n a) - dcnWitnessPsiFin3 n =
      baseCoord a (n a + 1) - baseCoord a (n a) := by
  fin_cases a
  · change dcnWitnessPsiFin3 (latticeShift n 0) - dcnWitnessPsiFin3 n =
      baseCoord 0 (n 0 + 1) - baseCoord 0 (n 0)
    rw [dcnWitnessPsiFin3_eq_sum, dcnWitnessPsiFin3_eq_sum, latticeShift_self,
      latticeShift_of_ne n (by decide : (1 : Fin 3) ≠ 0),
      latticeShift_of_ne n (by decide : (2 : Fin 3) ≠ 0)]; ring
  · change dcnWitnessPsiFin3 (latticeShift n 1) - dcnWitnessPsiFin3 n =
      baseCoord 1 (n 1 + 1) - baseCoord 1 (n 1)
    rw [dcnWitnessPsiFin3_eq_sum, dcnWitnessPsiFin3_eq_sum, latticeShift_self,
      latticeShift_of_ne n (by decide : (0 : Fin 3) ≠ 1),
      latticeShift_of_ne n (by decide : (2 : Fin 3) ≠ 1)]; ring
  · change dcnWitnessPsiFin3 (latticeShift n 2) - dcnWitnessPsiFin3 n =
      baseCoord 2 (n 2 + 1) - baseCoord 2 (n 2)
    rw [dcnWitnessPsiFin3_eq_sum, dcnWitnessPsiFin3_eq_sum, latticeShift_self,
      latticeShift_of_ne n (by decide : (0 : Fin 3) ≠ 2),
      latticeShift_of_ne n (by decide : (1 : Fin 3) ≠ 2)]; ring

private lemma dcnWitnessPsiFin3_shift_gt (a : Fin 3) (n : Fin 3 → ℤ) :
    dcnWitnessPsiFin3 n < dcnWitnessPsiFin3 (latticeShift n a) := by
  linarith [dcnWitnessPsiFin3_shift_sub a n, baseCoord_shift_sub_pos a (n a)]

private lemma dcnWitnessPsiFin3_add_sub (a b : Fin 3) (n : Fin 3 → ℤ) (hab : a ≠ b) :
    dcnWitnessPsiFin3 (latticeShift (latticeShift n a) b) =
      dcnWitnessPsiFin3 (latticeShift n a) + dcnWitnessPsiFin3 (latticeShift n b) -
        dcnWitnessPsiFin3 n := by
  have h1 := dcnWitnessPsiFin3_shift_sub b (latticeShift n a)
  have h2 := dcnWitnessPsiFin3_shift_sub b n
  rw [latticeShift_of_ne n hab.symm] at h1
  linarith

private lemma baseCoord_add_sub (a b : Fin 3) (n : Fin 3 → ℤ) (hab : a ≠ b) (k : Fin 3) :
    baseCoord k (latticeShift (latticeShift n a) b k) =
      baseCoord k (latticeShift n a k) + baseCoord k (latticeShift n b k) -
        baseCoord k (n k) := by
  rcases eq_or_ne k b with rfl | hkb
  · rw [latticeShift_self, latticeShift_self, latticeShift_of_ne n hab.symm]; ring
  · rw [latticeShift_of_ne _ hkb, latticeShift_of_ne _ hkb]; ring

private lemma dcnWitness_edge_coord (a k : Fin 3) (n : Fin 3 → ℤ) :
    (dcnWitnessRFin3 (latticeShift n a) - dcnWitnessRFin3 n) k =
      ((dcnWitnessPsiFin3 (latticeShift n a) - dcnWitnessPsiFin3 n) /
        (dcnWitnessPsiFin3 n * dcnWitnessPsiFin3 (latticeShift n a))) *
        ((if k = a then dcnWitnessPsiFin3 n else 0) - baseCoord k (n k)) := by
  rw [PiLp.sub_apply, dcnWitnessRFin3_coord, dcnWitnessRFin3_coord]
  have hψ := dcnWitnessPsiFin3_ne_zero n
  have hψa := dcnWitnessPsiFin3_ne_zero (latticeShift n a)
  have hdiff := dcnWitnessPsiFin3_shift_sub a n
  rcases eq_or_ne k a with rfl | hka
  · rw [latticeShift_self]; simp only [↓reduceIte]
    have hvk : baseCoord k (n k + 1) = baseCoord k (n k) +
        (dcnWitnessPsiFin3 (latticeShift n k) - dcnWitnessPsiFin3 n) := by linarith
    rw [hvk]; field_simp; ring
  · rw [latticeShift_of_ne n hka]; simp only [hka, ↓reduceIte]
    field_simp; ring

private lemma dcnWitness_linearIndependent (n : Fin 3 → ℤ) :
    LinearIndependent ℝ
      ![dcnWitnessRFin3 (latticeShift n 0) - dcnWitnessRFin3 n,
        dcnWitnessRFin3 (latticeShift n 1) - dcnWitnessRFin3 n,
        dcnWitnessRFin3 (latticeShift n 2) - dcnWitnessRFin3 n] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  set ψ := dcnWitnessPsiFin3 n
  have hψ : 0 < ψ := dcnWitnessPsiFin3_pos n
  let s : Fin 3 → ℝ := fun a ↦
    (dcnWitnessPsiFin3 (latticeShift n a) - ψ) / (ψ * dcnWitnessPsiFin3 (latticeShift n a))
  have hs_pos : ∀ a, 0 < s a := fun a ↦ div_pos
    (sub_pos.mpr (dcnWitnessPsiFin3_shift_gt a n))
    (mul_pos hψ (dcnWitnessPsiFin3_pos (latticeShift n a)))
  set c₀ : ℝ := g 0 * s 0
  set c₁ : ℝ := g 1 * s 1
  set c₂ : ℝ := g 2 * s 2
  have hrow : ∀ k : Fin 3,
      c₀ * ((if k = 0 then ψ else 0) - baseCoord k (n k)) +
        c₁ * ((if k = 1 then ψ else 0) - baseCoord k (n k)) +
        c₂ * ((if k = 2 then ψ else 0) - baseCoord k (n k)) = 0 := by
    intro k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk
    rw [dcnWitness_edge_coord 0 k n, dcnWitness_edge_coord 1 k n,
      dcnWitness_edge_coord 2 k n] at hk
    dsimp only [c₀, c₁, c₂, s, ψ]
    linarith
  have heq0 : ψ * c₀ - (c₀ + c₁ + c₂) * baseCoord 0 (n 0) = 0 := by
    have h := hrow 0; simp only [Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide] at h; linarith
  have heq1 : ψ * c₁ - (c₀ + c₁ + c₂) * baseCoord 1 (n 1) = 0 := by
    have h := hrow 1; simp only [Fin.isValue, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] at h; linarith
  have heq2 : ψ * c₂ - (c₀ + c₁ + c₂) * baseCoord 2 (n 2) = 0 := by
    have h := hrow 2; simp only [Fin.isValue, ↓reduceIte,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at h; linarith
  have hsum_zero : c₀ + c₁ + c₂ = 0 := by
    have hψ_sum : ψ = 1 + baseCoord 0 (n 0) + baseCoord 1 (n 1) + baseCoord 2 (n 2) := rfl
    have hadd : ψ * (c₀ + c₁ + c₂) -
        (c₀ + c₁ + c₂) * (baseCoord 0 (n 0) + baseCoord 1 (n 1) + baseCoord 2 (n 2)) = 0 := by
      linarith
    linarith [show ψ * (c₀ + c₁ + c₂) -
      (c₀ + c₁ + c₂) * (baseCoord 0 (n 0) + baseCoord 1 (n 1) + baseCoord 2 (n 2)) =
      c₀ + c₁ + c₂ by rw [hψ_sum]; ring]
  have hc0 : c₀ = 0 := by
    rw [hsum_zero, zero_mul, sub_zero] at heq0
    exact (mul_eq_zero.mp heq0).resolve_left hψ.ne'
  have hc1 : c₁ = 0 := by
    rw [hsum_zero, zero_mul, sub_zero] at heq1
    exact (mul_eq_zero.mp heq1).resolve_left hψ.ne'
  have hc2 : c₂ = 0 := by
    rw [hsum_zero, zero_mul, sub_zero] at heq2
    exact (mul_eq_zero.mp heq2).resolve_left hψ.ne'
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right (hs_pos 0).ne'
  · exact (mul_eq_zero.mp hc1).resolve_right (hs_pos 1).ne'
  · exact (mul_eq_zero.mp hc2).resolve_right (hs_pos 2).ne'

/-- Global three-dimensional non-vacuity witness: `dcnWitnessRFin3` is a discrete conjugate net
satisfying `IsDiscreteLaplaceSystem` with non-constant Lamé coefficients `dcnWitnessHFin3`,
everywhere-nonzero off-diagonal rotation coefficients, linearly independent edge $3$-stars at
every lattice site, and the discrete Darboux system. -/
theorem dcnWitnessFin3_valid :
    IsDiscreteLaplaceSystem dcnWitnessRFin3 dcnWitnessAFin3 ∧
      IsDiscreteConjugateNet (K := ℝ) dcnWitnessRFin3 ∧
      (∀ a n, dcnWitnessHFin3 a n ≠ 0) ∧
      (∀ a b n, a ≠ b →
        dcnWitnessAFin3 a b n = dcnWitnessHFin3 a (latticeShift n b) / dcnWitnessHFin3 a n) ∧
      (∀ a b n, a ≠ b → discreteRotationCoeff dcnWitnessHFin3 a b n ≠ 0) ∧
      (∀ a : Fin 3, dcnWitnessHFin3 a (latticeShift 0 a) ≠ dcnWitnessHFin3 a 0) ∧
      (∀ n, LinearIndependent ℝ
        ![dcnWitnessRFin3 (latticeShift n 0) - dcnWitnessRFin3 n,
          dcnWitnessRFin3 (latticeShift n 1) - dcnWitnessRFin3 n,
          dcnWitnessRFin3 (latticeShift n 2) - dcnWitnessRFin3 n]) ∧
      (∀ a b c : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → b ≠ c → a ≠ c →
        discreteRotationCoeff dcnWitnessHFin3 a b (latticeShift n c) -
          discreteRotationCoeff dcnWitnessHFin3 a b n =
          discreteRotationCoeff dcnWitnessHFin3 a c (latticeShift n b) *
            discreteRotationCoeff dcnWitnessHFin3 c b n) := by
  have hLap : IsDiscreteLaplaceSystem dcnWitnessRFin3 dcnWitnessAFin3 := by
    intro a b n hab
    ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      dcnWitnessRFin3_coord, dcnWitnessAFin3]
    have hψ_ab := dcnWitnessPsiFin3_add_sub a b n hab
    have hv_ab := baseCoord_add_sub a b n hab k
    have hne0 := dcnWitnessPsiFin3_ne_zero n
    have hnea := dcnWitnessPsiFin3_ne_zero (latticeShift n a)
    have hneb := dcnWitnessPsiFin3_ne_zero (latticeShift n b)
    have hneab := dcnWitnessPsiFin3_ne_zero (latticeShift (latticeShift n a) b)
    rw [latticeShift_comm n b a]
    field_simp
    rw [hv_ab, hψ_ab]
    ring
  have hH_ne : ∀ a n, dcnWitnessHFin3 a n ≠ 0 :=
    fun a n ↦ inv_ne_zero (dcnWitnessPsiFin3_ne_zero (latticeShift n a))
  have hAH : ∀ a b n, a ≠ b →
      dcnWitnessAFin3 a b n = dcnWitnessHFin3 a (latticeShift n b) / dcnWitnessHFin3 a n := by
    intro a b n _
    dsimp [dcnWitnessAFin3, dcnWitnessHFin3]
    rw [latticeShift_comm n b a]
    have h1 := dcnWitnessPsiFin3_ne_zero (latticeShift n a)
    have h2 := dcnWitnessPsiFin3_ne_zero (latticeShift (latticeShift n a) b)
    field_simp
  have hQ_ne : ∀ a b n, a ≠ b → discreteRotationCoeff dcnWitnessHFin3 a b n ≠ 0 := by
    intro a b n _
    rw [discreteRotationCoeff_apply]
    refine div_ne_zero ?_ (hH_ne a (latticeShift n b))
    dsimp [dcnWitnessHFin3]
    intro heq
    have hlt := dcnWitnessPsiFin3_shift_gt a (latticeShift n b)
    rw [latticeShift_comm n b a] at hlt
    exact hlt.ne (inv_injective (sub_eq_zero.mp heq)).symm
  have hH_nonconst : ∀ a : Fin 3, dcnWitnessHFin3 a (latticeShift 0 a) ≠ dcnWitnessHFin3 a 0 := by
    intro a heq
    exact (dcnWitnessPsiFin3_shift_gt a (latticeShift 0 a)).ne (inv_injective heq).symm
  have hli_perm : ∀ a b c : Fin 3, ∀ n : Fin 3 → ℤ, a ≠ b → b ≠ c → a ≠ c →
      LinearIndependent ℝ
        ![dcnWitnessRFin3 (latticeShift n a) - dcnWitnessRFin3 n,
          dcnWitnessRFin3 (latticeShift n c) - dcnWitnessRFin3 n,
          dcnWitnessRFin3 (latticeShift n b) - dcnWitnessRFin3 n] := by
    intro a b c n hab hbc hac
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ dcnWitnessRFin3 (latticeShift n i) - dcnWitnessRFin3 n
    have hbase : LinearIndependent ℝ v := by
      have hv_eq : v = ![v 0, v 1, v 2] := by ext i k; fin_cases i <;> rfl
      rw [hv_eq]; exact dcnWitness_linearIndependent n
    have hinj : Function.Injective ![a, c, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp at hij
      · rfl
      · exact absurd hij hac
      · exact absurd hij hab
      · exact absurd hij hac.symm
      · rfl
      · exact absurd hij hbc.symm
      · exact absurd hij hab.symm
      · exact absurd hij hbc
      · rfl
    have hcomp : (v ∘ ![a, c, b]) = ![v a, v c, v b] := by ext i k; fin_cases i <;> rfl
    simpa only [hcomp] using hbase.comp ![a, c, b] hinj
  refine ⟨hLap, hLap.isDiscreteConjugateNet, hH_ne, hAH, hQ_ne, hH_nonconst,
    dcnWitness_linearIndependent, fun a b c n hab hbc hac ↦
      discreteDarboux_eq hLap hH_ne hAH hab hbc hac (hli_perm a b c n hab hbc hac)⟩

end Witness3D

end Papers.arxiv_2308_15959
