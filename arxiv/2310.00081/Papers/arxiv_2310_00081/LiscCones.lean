module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Jordan.EuclideanSpectral.Eigenvalue
public import PaperLib.Optimization.Conic.ProperCone

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Positivity

/-!
# Symmetric Cones, LISC Cones, Spectraplexes, and Spectraplex Projections

This module formalizes the geometric, spectral, and projection properties of symmetric cones,
Linear Images of Symmetric Cones (LISC cones), and spectraplexes in finite-dimensional Euclidean
Jordan algebras in Lean with standard Lean axioms:

1. **Symmetric cones of Euclidean Jordan algebras**: the cone of squares `symmetricCone X` as a
   self-dual, salient, regular `ProperCone ℝ X`, with spectral nonnegativity characterization,
   Jordan-frame conic-hull union representation, and Peirce-square positivity `0 ≤ ⟪c, y * y⟫_ℝ`.
2. **LISC cones and kernel triviality on the cone**: `IsLiscRep G P` and `IsLiscCone P` (including
   universe-polymorphic transport to `Type`), Jordan-frame conic-hull representation of `P`, and
   strict non-vanishing `G x ≠ 0` for all nonzero `x ∈ symmetricCone X`.
3. **Spectraplexes, ray generation, and compactness**: `spectraplex X`, `spectraplexProd X Y`,
   positivity `0 < ⟪1, x⟫_ℝ` on nonzero symmetric-cone elements, ray-slice identity
   `{z | ∃ x ∈ spectraplex X, ∃ α > 0, α • x = z} = (symmetricCone X : Set X) \ {0}`, and
   compactness of `spectraplex X` and `spectraplexProd X Y`.
4. **Scalarizable Euclidean Jordan algebras, spectral sets, and spectraplex projection**:
   `IsScalarizable κ X`, the scaled simplex `scaledSimplex r κ`, the canonical ordered eigenvalue
   map `orderedEigvals`, spectral set preimage `spectraplex X =
   orderedEigvals ⁻¹' scaledSimplex (CommJordan.jordanRank X) κ`, `IsSpectralSet`, reduction of
   orthogonal projection onto `spectraplex X` to orthogonal projection onto `scaledSimplex r κ`,
   and a concrete witness on `CommJordan.DiagJordan 2`.

## Main declarations

- `Papers.arxiv_2310_00081.symmetricCone`,
  `Papers.arxiv_2310_00081.coe_symmetricCone`,
  `Papers.arxiv_2310_00081.mem_symmetricCone_iff_exists_sq`,
  `Papers.arxiv_2310_00081.sum_smul_idem_mem_symmetricCone_iff`,
  `Papers.arxiv_2310_00081.coe_symmetricCone_eq_iUnion_jordanFrame`,
  `Papers.arxiv_2310_00081.innerDual_symmetricCone`,
  `Papers.arxiv_2310_00081.isSelfDual_symmetricCone`,
  `Papers.arxiv_2310_00081.isSalient_symmetricCone`,
  `Papers.arxiv_2310_00081.isRegular_symmetricCone`
- `Papers.arxiv_2310_00081.IsLiscRep`,
  `Papers.arxiv_2310_00081.IsLiscCone`,
  `Papers.arxiv_2310_00081.coe_eq_iUnion_jordanFrame_of_isLiscRep`,
  `Papers.arxiv_2310_00081.map_ne_zero_of_isLiscRep`,
  `Papers.arxiv_2310_00081.nontrivial_of_isLiscRep_of_ne_bot`
- `Papers.arxiv_2310_00081.spectraplex`,
  `Papers.arxiv_2310_00081.spectraplexProd`,
  `Papers.arxiv_2310_00081.inner_one_pos_of_mem_symmetricCone_ne_zero`,
  `Papers.arxiv_2310_00081.pos_smul_spectraplex_eq_symmetricCone_diff_zero`,
  `Papers.arxiv_2310_00081.isCompact_spectraplex`,
  `Papers.arxiv_2310_00081.isCompact_spectraplexProd`
- `Papers.arxiv_2310_00081.IsScalarizable`,
  `Papers.arxiv_2310_00081.scaledSimplex`,
  `Papers.arxiv_2310_00081.orderedEigvals`,
  `Papers.arxiv_2310_00081.IsSpectralSet`,
  `Papers.arxiv_2310_00081.spectraplex_eq_preimage_scaledSimplex`,
  `Papers.arxiv_2310_00081.isSpectralSet_spectraplex`,
  `Papers.arxiv_2310_00081.isMinOn_spectraplex_of_isMinOn_scaledSimplex`

## Source correspondence

Formalizes Section 3 of Welington de Oliveira, Valentina Sessa, and David
Sossa, *"Computing critical angles between two convex cones"*, `arXiv:2310.00081v1`:
- Subsection 3.1, Definition 3: `symmetricCone`, `coe_symmetricCone`,
  `mem_symmetricCone_iff_exists_sq`, `sum_smul_idem_mem_symmetricCone_iff`,
  `innerDual_symmetricCone`, `isSelfDual_symmetricCone`, `isSalient_symmetricCone`,
  `isRegular_symmetricCone`.
- Subsection 3.1, Definition 4: `IsLiscRep`, `IsLiscCone`,
  `IsLiscRep.isLiscCone`.
- Subsection 3.1, Lemma 1: `inner_one_pos_of_mem_symmetricCone_ne_zero`,
  `pos_smul_spectraplex_eq_symmetricCone_diff_zero`, `inv_inner_one_smul_mem_spectraplex`.
- Subsection 3.1, equations `\eqref{polgen}` and Jordan-frame conic union:
  `coe_symmetricCone_eq_iUnion_jordanFrame`, `coe_eq_iUnion_jordanFrame_of_isLiscRep`.
- Subsection 3.1, Lemma 2: `map_ne_zero_of_isLiscRep`,
  `map_ne_zero_of_mem_spectraplex`.
- Subsection 3.2, Proposition 1:
  `isCompact_spectraplex`, `isCompact_spectraplexProd`.
- Subsection 3.2, scalarizable EJAs, spectral sets, and Proposition 2: `IsScalarizable`,
  `scaledSimplex`, `orderedEigvals`, `IsSpectralSet`,
  `spectraplex_eq_preimage_scaledSimplex`, `isSpectralSet_spectraplex`,
  `isMinOn_spectraplex_of_isMinOn_scaledSimplex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2310_00081

/-! ### 1. Symmetric Cone of a Euclidean Jordan Algebra -/

section SymmetricCone

variable {X : Type*} [CommJordan.EuclideanJordanAlgebra X]

/-- In any Euclidean Jordan algebra, the inner product of an idempotent `c` with a square `y * y`
equals `‖P₁(c) y‖² + (1 / 2) ‖P_{1/2}(c) y‖²` and is therefore nonnegative. -/
theorem inner_idempotent_mul_self_nonneg {c : X} (hc : IsIdempotentElem c) (y : X) :
    0 ≤ ⟪c, y * y⟫_ℝ := by
  set y₁ := CommJordan.peirceProjOne ℝ c y
  set y₂ := CommJordan.peirceProjHalf ℝ c y
  set y₀ := CommJordan.peirceProjZero ℝ c y
  have hyd : y = y₁ + y₂ + y₀ :=
    CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ c y
  have hy1 : y₁ ∈ CommJordan.peirceOne ℝ c := CommJordan.peirceProjOne_mem_peirceOne ℝ hc y
  have hy2 : y₂ ∈ CommJordan.peirceHalf ℝ c := CommJordan.peirceProjHalf_mem_peirceHalf ℝ hc y
  have hy0 : y₀ ∈ CommJordan.peirceZero ℝ c := CommJordan.peirceProjZero_mem_peirceZero ℝ hc y
  have hcy : c * y = y₁ + (1 / 2 : ℝ) • y₂ := by
    conv_lhs => rw [hyd]
    rw [mul_add, mul_add, (CommJordan.mem_peirceOne_iff ℝ).mp hy1,
      (CommJordan.mem_peirceHalf_iff ℝ).mp hy2, (CommJordan.mem_peirceZero_iff ℝ).mp hy0,
      invOf_eq_inv, one_div, add_zero]
  have o12 : ⟪y₁, y₂⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (CommJordan.isOrtho_peirceOne_peirceHalf c)) y₁ hy1 y₂ hy2
  have o21 : ⟪y₂, y₁⟫_ℝ = 0 := by rw [real_inner_comm, o12]
  have o10 : ⟪y₁, y₀⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (CommJordan.isOrtho_peirceOne_peirceZero c)) y₁ hy1 y₀ hy0
  have o20 : ⟪y₂, y₀⟫_ℝ = 0 :=
    real_inner_comm y₀ y₂ ▸
      (Submodule.isOrtho_iff_inner_eq.mp (CommJordan.isOrtho_peirceZero_peirceHalf c)) y₀ hy0 y₂ hy2
  have heq : ⟪c, y * y⟫_ℝ = ‖y₁‖ ^ 2 + (1 / 2 : ℝ) * ‖y₂‖ ^ 2 := by
    calc ⟪c, y * y⟫_ℝ = ⟪c * y, y⟫_ℝ :=
          (CommJordan.EuclideanJordanAlgebra.inner_mul_left c y y).symm
      _ = ⟪y₁ + (1 / 2 : ℝ) • y₂, y₁ + y₂ + y₀⟫_ℝ := by rw [hcy, ← hyd]
      _ = ⟪y₁, y₁⟫_ℝ + (1 / 2 : ℝ) * ⟪y₂, y₂⟫_ℝ := by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, o12, o21, o10, o20]
          ring
      _ = ‖y₁‖ ^ 2 + (1 / 2 : ℝ) * ‖y₂‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [heq]; positivity

private lemma sum_smul_idem_mem_squares_iff {r : ℕ} (F : CommJordan.JordanFrame X r)
    {lam : Fin r → ℝ} :
    (∃ y : X, y * y = ∑ i, lam i • F.idem i) ↔ ∀ i, 0 ≤ lam i := by
  constructor
  · rintro ⟨y, hy⟩ i
    have hpair : ⟪F.idem i, ∑ j, lam j • F.idem j⟫_ℝ = lam i * ‖F.idem i‖ ^ 2 := by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      · intro j _ hji; rw [real_inner_smul_right, F.inner_idem_eq_zero_of_ne hji.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hnn : 0 ≤ ⟪F.idem i, y * y⟫_ℝ :=
      inner_idempotent_mul_self_nonneg (F.idem_isIdempotent i) y
    rw [hy, hpair] at hnn
    exact nonneg_of_mul_nonneg_left hnn
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (F.idem_ne_zero i)))
  · intro hlam
    refine ⟨∑ i, Real.sqrt (lam i) • F.idem i, ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq, Real.mul_self_sqrt (hlam i)]
    · intro j _ hji; rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

variable [FiniteDimensional ℝ X]

private lemma setOf_exists_sq_eq_innerDual :
    {z : X | ∃ y : X, y * y = z} =
      (ProperCone.innerDual {z : X | ∃ y : X, y * y = z} : Set X) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, ProperCone.mem_innerDual]
  constructor
  · rintro ⟨w, rfl⟩ z ⟨y, rfl⟩
    obtain ⟨F, lam, hx⟩ := CommJordan.exists_jordanFrame_spectral_decomp_rank (w * w)
    have hlam : ∀ i, 0 ≤ lam i := (sum_smul_idem_mem_squares_iff F).mp ⟨w, hx⟩
    change 0 ≤ ⟪y * y, w * w⟫_ℝ
    rw [hx, real_inner_comm, sum_inner]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [real_inner_smul_left]
    exact mul_nonneg (hlam i) (inner_idempotent_mul_self_nonneg (F.idem_isIdempotent i) y)
  · intro hx
    obtain ⟨F, lam, hxeq⟩ := CommJordan.exists_jordanFrame_spectral_decomp_rank x
    rw [hxeq]
    refine (sum_smul_idem_mem_squares_iff F).mpr fun i ↦ ?_
    have hnn : 0 ≤ ⟪F.idem i, x⟫_ℝ := hx ⟨F.idem i, (F.idem_isIdempotent i).eq⟩
    rw [hxeq, inner_sum, Finset.sum_eq_single i] at hnn
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hnn
      exact nonneg_of_mul_nonneg_left hnn
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (F.idem_ne_zero i)))
    · intro j _ hji; rw [real_inner_smul_right, F.inner_idem_eq_zero_of_ne hji.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

variable (X) in
/-- The **symmetric cone** `K_X = {y * y | y : X}` of squares in a finite-dimensional Euclidean
Jordan algebra `X`, bundled as a `ProperCone ℝ X`. -/
noncomputable def symmetricCone : ProperCone ℝ X where
  carrier := {z : X | ∃ y : X, y * y = z}
  add_mem' {a b} ha hb := by
    rw [setOf_exists_sq_eq_innerDual] at ha hb ⊢
    exact (ProperCone.innerDual {z : X | ∃ y : X, y * y = z}).add_mem ha hb
  zero_mem' := ⟨0, zero_mul 0⟩
  smul_mem' c {a} ha := by
    rcases ha with ⟨y, rfl⟩
    refine ⟨Real.sqrt c.1 • y, ?_⟩
    rw [smul_mul_smul_comm, Real.mul_self_sqrt c.2]
    rfl
  isClosed' := by
    rw [setOf_exists_sq_eq_innerDual]
    exact (ProperCone.innerDual {z : X | ∃ y : X, y * y = z}).isClosed

/-- Underlying set of `symmetricCone X` as the set of squares `{z : X | ∃ y : X, y * y = z}`. -/
theorem coe_symmetricCone : (symmetricCone X : Set X) = {z : X | ∃ y : X, y * y = z} := rfl

/-- Definitional carrier equality for `symmetricCone`. -/
theorem symmetricCone_def : (symmetricCone X : Set X) = {z : X | ∃ y : X, y * y = z} := rfl

/-- Membership in `symmetricCone X` holds if and only if `x` is a Jordan square `y * y`. -/
@[simp, grind =]
theorem mem_symmetricCone_iff_exists_sq {x : X} :
    x ∈ symmetricCone X ↔ ∃ y : X, y * y = x := .rfl

/-- Every square `y * y` belongs to `symmetricCone X`. -/
theorem mul_self_mem_symmetricCone (y : X) : y * y ∈ symmetricCone X := ⟨y, rfl⟩

/-- The multiplicative identity `1 : X` belongs to `symmetricCone X`. -/
theorem one_mem_symmetricCone : (1 : X) ∈ symmetricCone X := ⟨1, one_mul 1⟩

/-- Every idempotent element `c : X` belongs to `symmetricCone X`. -/
theorem idem_mem_symmetricCone {c : X} (hc : IsIdempotentElem c) : c ∈ symmetricCone X :=
  ⟨c, hc.eq⟩

/-- A spectral linear combination `∑ i, lam i • F.idem i` along a Jordan frame `F` belongs to
`symmetricCone X` if and only if every eigenvalue `lam i` is nonnegative. -/
theorem sum_smul_idem_mem_symmetricCone_iff {r : ℕ} (F : CommJordan.JordanFrame X r)
    {lam : Fin r → ℝ} :
    ∑ i, lam i • F.idem i ∈ symmetricCone X ↔ ∀ i, 0 ≤ lam i :=
  sum_smul_idem_mem_squares_iff F

/-- Jordan-frame conic-hull representation of `symmetricCone X` as the union over all ordered
Jordan frames `F` of conic combinations of `F.idem`. -/
theorem coe_symmetricCone_eq_iUnion_jordanFrame :
    (symmetricCone X : Set X) =
      ⋃ F : CommJordan.JordanFrame X (CommJordan.jordanRank X),
        {z : X | ∃ α : Fin (CommJordan.jordanRank X) → ℝ,
          (∀ i, 0 ≤ α i) ∧ ∑ i, α i • F.idem i = z} := by
  ext z
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hz
    obtain ⟨F, α, rfl⟩ := CommJordan.exists_jordanFrame_spectral_decomp_rank z
    exact ⟨F, α, (sum_smul_idem_mem_symmetricCone_iff F).mp hz, rfl⟩
  · rintro ⟨F, α, hα, rfl⟩
    exact (sum_smul_idem_mem_symmetricCone_iff F).mpr hα

/-- The symmetric cone `symmetricCone X` equals its own inner dual cone. -/
@[simp]
theorem innerDual_symmetricCone :
    ProperCone.innerDual (symmetricCone X : Set X) = symmetricCone X := by
  ext x
  change x ∈ (ProperCone.innerDual {z : X | ∃ y : X, y * y = z} : Set X) ↔
    x ∈ ({z : X | ∃ y : X, y * y = z} : Set X)
  rw [← setOf_exists_sq_eq_innerDual]

/-- The symmetric cone `symmetricCone X` is self-dual (`ProperCone.IsSelfDual`). -/
theorem isSelfDual_symmetricCone : (symmetricCone X).IsSelfDual := innerDual_symmetricCone

/-- The symmetric cone `symmetricCone X` is salient (pointed: `K_X ∩ -K_X = {0}`). -/
theorem isSalient_symmetricCone : (symmetricCone X).IsSalient := isSelfDual_symmetricCone.isSalient

/-- The symmetric cone `symmetricCone X` is regular (both salient and solid). -/
theorem isRegular_symmetricCone : (symmetricCone X).IsRegular := isSelfDual_symmetricCone.isRegular

/-- In a nontrivial finite-dimensional Euclidean Jordan algebra, `symmetricCone X ≠ ⊥`. -/
theorem symmetricCone_ne_bot [Nontrivial X] : symmetricCone X ≠ ⊥ := fun hbot ↦
  one_ne_zero (ClosedSubmodule.mem_bot.mp (hbot ▸ one_mem_symmetricCone : (1 : X) ∈ ⊥))

/-- In a nontrivial finite-dimensional Euclidean Jordan algebra, `symmetricCone X ≠ ⊤`. -/
theorem symmetricCone_ne_top [Nontrivial X] : symmetricCone X ≠ ⊤ := fun htop ↦
  ProperCone.not_isSalient_top (htop ▸ isSalient_symmetricCone)

end SymmetricCone

/-! ### 2. Linear Images of Symmetric Cones (LISC Cones) -/

section LiscCones

/-- `IsLiscRep G P` states that the proper cone `P` in `V` is represented as the linear image
`G '' (symmetricCone X)` of the symmetric cone of a finite-dimensional Euclidean Jordan algebra `X`
under `G : X →ₗ[ℝ] V`, such that `G` maps every primitive idempotent to a nonzero vector and `P` is
salient (pointed). -/
def IsLiscRep {X V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (P : ProperCone ℝ V) : Prop :=
  G '' (symmetricCone X : Set X) = (P : Set V) ∧
    (∀ c : X, CommJordan.IsPrimitiveIdempotent c → G c ≠ 0) ∧ P.IsSalient

/-- Definitional equality for `IsLiscRep`. -/
theorem isLiscRep_def {X V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (P : ProperCone ℝ V) :
    IsLiscRep G P = (G '' (symmetricCone X : Set X) = (P : Set V) ∧
      (∀ c : X, CommJordan.IsPrimitiveIdempotent c → G c ≠ 0) ∧ P.IsSalient) := rfl

/-- Characterization of `IsLiscRep G P`. -/
@[simp, grind =]
theorem isLiscRep_iff {X V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {P : ProperCone ℝ V} :
    IsLiscRep G P ↔ G '' (symmetricCone X : Set X) = (P : Set V) ∧
      (∀ c : X, CommJordan.IsPrimitiveIdempotent c → G c ≠ 0) ∧ P.IsSalient := .rfl

namespace IsLiscRep

variable {X V : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : X →ₗ[ℝ] V} {P : ProperCone ℝ V}

/-- Image equality `G '' (symmetricCone X : Set X) = (P : Set V)` from `IsLiscRep G P`. -/
theorem image_eq (h : IsLiscRep G P) : G '' (symmetricCone X : Set X) = (P : Set V) := h.1

/-- `G` maps every element of `symmetricCone X` into `P`. -/
theorem map_mem (h : IsLiscRep G P) {x : X} (hx : x ∈ symmetricCone X) : G x ∈ P := by
  rw [← SetLike.mem_coe, ← h.image_eq]; exact ⟨x, hx, rfl⟩

/-- Every element `u ∈ P` has a preimage `x ∈ symmetricCone X` with `G x = u`. -/
theorem exists_mem_symmetricCone (h : IsLiscRep G P) {u : V} (hu : u ∈ P) :
    ∃ x ∈ symmetricCone X, G x = u := by
  have hmem : u ∈ G '' (symmetricCone X : Set X) := by rw [h.image_eq]; exact hu
  exact hmem

/-- `G c ≠ 0` for every primitive idempotent `c : X`. -/
theorem map_primitive_ne_zero (h : IsLiscRep G P) {c : X}
    (hc : CommJordan.IsPrimitiveIdempotent c) : G c ≠ 0 := h.2.1 c hc

/-- `P` is salient (`P.IsSalient`). -/
theorem isSalient (h : IsLiscRep G P) : P.IsSalient := h.2.2

end IsLiscRep

/-- A proper cone `P` in a finite-dimensional real inner product space `V` is a **LISC cone**
(Linear Image of a Symmetric Cone) if there exist a `Type`-level finite-dimensional Euclidean
Jordan algebra `X` and a linear map `G : X →ₗ[ℝ] V` satisfying `IsLiscRep G P`. -/
def IsLiscCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : ProperCone ℝ V) : Prop :=
  ∃ (X : Type) (_ : CommJordan.EuclideanJordanAlgebra X) (_ : FiniteDimensional ℝ X)
    (G : X →ₗ[ℝ] V), IsLiscRep G P

/-- Definitional equality for `IsLiscCone`. -/
theorem isLiscCone_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : ProperCone ℝ V) :
    IsLiscCone P = ∃ (X : Type) (_ : CommJordan.EuclideanJordanAlgebra X)
      (_ : FiniteDimensional ℝ X) (G : X →ₗ[ℝ] V), IsLiscRep G P := rfl

/-- Characterization of `IsLiscCone P`. -/
theorem isLiscCone_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : ProperCone ℝ V} :
    IsLiscCone P ↔ ∃ (X : Type) (_ : CommJordan.EuclideanJordanAlgebra X)
      (_ : FiniteDimensional ℝ X) (G : X →ₗ[ℝ] V), IsLiscRep G P := .rfl

/-- Private `Type 0` wrapper transporting a universe-polymorphic finite-dimensional Euclidean
Jordan algebra `X : Type*` onto `EuclideanSpace ℝ (Fin (Module.finrank ℝ X))`. -/
@[ext]
private structure SmallEJA (X : Type*) [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] : Type where
  vec : EuclideanSpace ℝ (Fin (Module.finrank ℝ X))

private noncomputable def smallEJAEquiv (X : Type*) [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] : X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) :=
  (stdOrthonormalBasis ℝ X).repr

private noncomputable instance instSmallEJAEuclideanJordanAlgebra (X : Type*)
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X] :
    CommJordan.EuclideanJordanAlgebra (SmallEJA X) := by
  let e := smallEJAEquiv X
  let toX : SmallEJA X → X := fun a ↦ e.symm a.vec
  let ofX : X → SmallEJA X := fun x ↦ ⟨e x⟩
  have hleft : ∀ a : SmallEJA X, ofX (toX a) = a := fun a ↦ SmallEJA.ext (e.apply_symm_apply a.vec)
  have hright : ∀ x : X, toX (ofX x) = x := e.symm_apply_apply
  exact
    { zero := ⟨0⟩, one := ofX 1, add := fun a b ↦ ⟨a.vec + b.vec⟩
      neg := fun a ↦ ⟨-a.vec⟩, sub := fun a b ↦ ⟨a.vec - b.vec⟩
      mul := fun a b ↦ ofX (toX a * toX b), nsmul := fun n a ↦ ⟨n • a.vec⟩
      zsmul := fun n a ↦ ⟨n • a.vec⟩, natCast := fun n ↦ ofX n, intCast := fun n ↦ ofX n
      smul := fun r a ↦ ⟨r • a.vec⟩, dist := fun a b ↦ dist a.vec b.vec
      norm := fun a ↦ ‖a.vec‖, inner := fun a b ↦ ⟪a.vec, b.vec⟫_ℝ
      add_assoc := fun a b c ↦ SmallEJA.ext (add_assoc a.vec b.vec c.vec)
      zero_add := fun a ↦ SmallEJA.ext (zero_add a.vec)
      add_zero := fun a ↦ SmallEJA.ext (add_zero a.vec)
      nsmul_zero := fun a ↦ SmallEJA.ext (zero_nsmul a.vec)
      nsmul_succ := fun n a ↦ SmallEJA.ext (succ_nsmul a.vec n)
      zsmul_zero' := fun a ↦ SmallEJA.ext (zero_zsmul a.vec)
      zsmul_succ' := fun n a ↦ SmallEJA.ext (SubNegMonoid.zsmul_succ' n a.vec)
      zsmul_neg' := fun n a ↦ SmallEJA.ext (SubNegMonoid.zsmul_neg' n a.vec)
      neg_add_cancel := fun a ↦ SmallEJA.ext (neg_add_cancel a.vec)
      sub_eq_add_neg := fun a b ↦ SmallEJA.ext (sub_eq_add_neg a.vec b.vec)
      add_comm := fun a b ↦ SmallEJA.ext (add_comm a.vec b.vec)
      left_distrib := fun a b c ↦ SmallEJA.ext (by
        change e (toX a * e.symm (b.vec + c.vec)) = e (toX a * toX b) + e (toX a * toX c)
        simp [toX, map_add, mul_add])
      right_distrib := fun a b c ↦ SmallEJA.ext (by
        change e (e.symm (a.vec + b.vec) * toX c) = e (toX a * toX c) + e (toX b * toX c)
        simp [toX, map_add, add_mul])
      zero_mul := fun a ↦ SmallEJA.ext (by change e (e.symm 0 * toX a) = 0; simp)
      mul_zero := fun a ↦ SmallEJA.ext (by change e (toX a * e.symm 0) = 0; simp)
      one_mul := fun a ↦ by change ofX (toX (ofX 1) * toX a) = a; rw [hright, one_mul, hleft]
      mul_one := fun a ↦ by change ofX (toX a * toX (ofX 1)) = a; rw [hright, mul_one, hleft]
      mul_comm := fun a b ↦ by change ofX (toX a * toX b) = ofX (toX b * toX a); rw [mul_comm]
      natCast_zero := SmallEJA.ext (by change e ((0 : ℕ) : X) = 0; simp)
      natCast_succ := fun n ↦ SmallEJA.ext (by
        change e (((n + 1 : ℕ) : X)) = e (n : X) + e 1; simp [map_add])
      intCast_ofNat := fun n ↦ SmallEJA.ext (by change e ((n : ℤ) : X) = e (n : X); simp)
      intCast_negSucc := fun n ↦ SmallEJA.ext (by
        change e ((Int.negSucc n : ℤ) : X) = -e (((n + 1 : ℕ) : X)); simp)
      dist_self := fun a ↦ dist_self a.vec
      dist_comm := fun a b ↦ dist_comm a.vec b.vec
      dist_triangle := fun a b c ↦ dist_triangle a.vec b.vec c.vec
      eq_of_dist_eq_zero := fun h ↦ SmallEJA.ext (eq_of_dist_eq_zero h)
      dist_eq := fun a b ↦ NormedAddCommGroup.dist_eq a.vec b.vec
      one_smul := fun a ↦ SmallEJA.ext (one_smul ℝ a.vec)
      mul_smul := fun r s a ↦ SmallEJA.ext (mul_smul r s a.vec)
      smul_zero := fun r ↦ SmallEJA.ext (smul_zero r)
      smul_add := fun r a b ↦ SmallEJA.ext (smul_add r a.vec b.vec)
      add_smul := fun r s a ↦ SmallEJA.ext (add_smul r s a.vec)
      zero_smul := fun a ↦ SmallEJA.ext (zero_smul ℝ a.vec)
      norm_smul_le := fun r a ↦ norm_smul_le r a.vec
      norm_sq_eq_re_inner := fun a ↦ InnerProductSpace.norm_sq_eq_re_inner a.vec
      conj_inner_symm := fun a b ↦ InnerProductSpace.conj_inner_symm a.vec b.vec
      add_left := fun a b c ↦ InnerProductSpace.add_left a.vec b.vec c.vec
      smul_left := fun a b r ↦ InnerProductSpace.smul_left a.vec b.vec r
      smul_comm := fun r a b ↦ SmallEJA.ext (by
        change r • e (toX a * toX b) = e (toX a * e.symm (r • b.vec))
        simp [toX, map_smul, mul_smul_comm])
      smul_assoc := fun r a b ↦ SmallEJA.ext (by
        change e (e.symm (r • a.vec) * toX b) = r • e (toX a * toX b)
        simp [toX, map_smul, smul_mul_assoc])
      lmul_comm_rmul_rmul := fun a b ↦ SmallEJA.ext (by
        change e (toX (ofX (toX a * toX b)) * toX (ofX (toX a * toX a))) =
          e (toX a * toX (ofX (toX b * toX (ofX (toX a * toX a)))))
        simp only [hright, IsCommJordan.lmul_comm_rmul_rmul])
      inner_mul_left := fun a b c ↦ by
        change ⟪e (toX a * toX b), c.vec⟫_ℝ = ⟪a.vec, e (toX b * toX c)⟫_ℝ
        calc ⟪e (toX a * toX b), c.vec⟫_ℝ
            = ⟪e (toX a * toX b), e (toX c)⟫_ℝ := by rw [e.apply_symm_apply]
          _ = ⟪toX a * toX b, toX c⟫_ℝ := e.inner_map_map _ _
          _ = ⟪toX a, toX b * toX c⟫_ℝ :=
              CommJordan.EuclideanJordanAlgebra.inner_mul_left _ _ _
          _ = ⟪e (toX a), e (toX b * toX c)⟫_ℝ := (e.inner_map_map _ _).symm
          _ = ⟪a.vec, e (toX b * toX c)⟫_ℝ := by rw [e.apply_symm_apply] }

private noncomputable instance instSmallEJAFiniteDimensional (X : Type*)
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X] :
    FiniteDimensional ℝ (SmallEJA X) :=
  (LinearEquiv.mk
    { toFun := SmallEJA.vec, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    SmallEJA.mk (fun a ↦ by cases a; rfl) (fun _ ↦ rfl)).symm.finiteDimensional

/-- Any universe-polymorphic `IsLiscRep G P` implies `IsLiscCone P` by transporting `X` along an
orthonormal basis isometry onto a `Type 0` Euclidean Jordan algebra. -/
theorem IsLiscRep.isLiscCone {X V : Type*} [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {P : ProperCone ℝ V} (h : IsLiscRep G P) : IsLiscCone P := by
  let e := smallEJAEquiv X
  let toXₗ : SmallEJA X →ₗ[ℝ] X :=
    { toFun := fun a ↦ e.symm a.vec
      map_add' := fun a b ↦ e.symm.map_add a.vec b.vec
      map_smul' := fun r a ↦ e.symm.map_smul r a.vec }
  have htoX_bij : Function.Bijective toXₗ :=
    ⟨fun a b hab ↦ SmallEJA.ext (e.symm.injective hab), fun x ↦ ⟨⟨e x⟩, e.symm_apply_apply x⟩⟩
  have htoX_mul : ∀ a b : SmallEJA X, toXₗ (a * b) = toXₗ a * toXₗ b := fun a b ↦
    e.symm_apply_apply (toXₗ a * toXₗ b)
  have htoX_idem : ∀ a : SmallEJA X, IsIdempotentElem a ↔ IsIdempotentElem (toXₗ a) := fun a ↦
    ⟨fun ha ↦ by rw [IsIdempotentElem, ← htoX_mul, ha.eq],
     fun ha ↦ htoX_bij.1 (by rw [htoX_mul]; exact ha.eq)⟩
  refine ⟨SmallEJA X, inferInstance, inferInstance, G.comp toXₗ, ?_, ?_, h.isSalient⟩
  · rw [LinearMap.coe_comp, Set.image_comp, ← h.image_eq]
    congr 1; ext x
    simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_iff_exists_sq]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨toXₗ b, (htoX_mul b b).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨b, hb⟩ := htoX_bij.2 y
      exact ⟨b * b, ⟨b, rfl⟩, by rw [htoX_mul, hb]⟩
  · intro c hc
    refine h.map_primitive_ne_zero ⟨(htoX_idem c).mp hc.1,
      fun h0 ↦ hc.2.1 (htoX_bij.1 (h0.trans (map_zero toXₗ).symm)), fun u v hu hv huv hadd ↦ ?_⟩
    obtain ⟨a, rfl⟩ := htoX_bij.2 u
    obtain ⟨b, rfl⟩ := htoX_bij.2 v
    rcases hc.2.2 a b ((htoX_idem a).mpr hu) ((htoX_idem b).mpr hv)
        (htoX_bij.1 (by rw [htoX_mul, huv, map_zero]))
        (htoX_bij.1 (by rw [map_add, hadd])) with rfl | rfl
    · left; exact map_zero toXₗ
    · right; exact map_zero toXₗ

/-- Conic-hull Jordan-frame representation of a LISC cone `P = G '' (symmetricCone X)` as the union
over all ordered Jordan frames `F` of conic combinations of `G (F.idem i)`. -/
theorem coe_eq_iUnion_jordanFrame_of_isLiscRep {X V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {P : ProperCone ℝ V} (h : IsLiscRep G P) :
    (P : Set V) =
      ⋃ F : CommJordan.JordanFrame X (CommJordan.jordanRank X),
        {u : V | ∃ α : Fin (CommJordan.jordanRank X) → ℝ,
          (∀ i, 0 ≤ α i) ∧ ∑ i, α i • G (F.idem i) = u} := by
  rw [← h.image_eq, coe_symmetricCone_eq_iUnion_jordanFrame, Set.image_iUnion]
  refine Set.iUnion_congr fun F ↦ ?_
  ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul G _ _).symm⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨∑ i, α i • F.idem i, ⟨α, hα, rfl⟩,
      by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul G _ _⟩

/-- If `P = G '' (symmetricCone X)` is a LISC cone, then `G x ≠ 0` for every nonzero element
`x ∈ symmetricCone X`. -/
theorem map_ne_zero_of_isLiscRep {X V : Type*} [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {P : ProperCone ℝ V} (h : IsLiscRep G P) {x : X}
    (hx : x ∈ symmetricCone X) (hne : x ≠ 0) : G x ≠ 0 := by
  intro hGx
  obtain ⟨F, lam, rfl⟩ := CommJordan.exists_jordanFrame_spectral_decomp_rank x
  have hlam : ∀ i, 0 ≤ lam i := (sum_smul_idem_mem_symmetricCone_iff F).mp hx
  have hex : ∃ i₀, 0 < lam i₀ := by
    by_contra hall; push Not at hall; apply hne
    exact Finset.sum_eq_zero fun i _ ↦ by rw [le_antisymm (hall i) (hlam i), zero_smul]
  obtain ⟨i₀, hi₀⟩ := hex
  have hsumG : ∑ i, lam i • G (F.idem i) = 0 := by simpa only [map_sum, map_smul] using hGx
  have hpos_mem : G (F.idem i₀) ∈ P :=
    h.map_mem (idem_mem_symmetricCone (F.idem_isIdempotent i₀))
  let β : Fin (CommJordan.jordanRank X) → ℝ := fun i ↦ if i = i₀ then 0 else lam i / lam i₀
  have hβ_nn : ∀ i, 0 ≤ β i := fun i ↦ by
    dsimp [β]; split_ifs <;> [exact le_rfl; exact div_nonneg (hlam i) hi₀.le]
  have hneg_eq : -G (F.idem i₀) = G (∑ i, β i • F.idem i) := by
    rw [map_sum]
    have hsplit : lam i₀ • G (F.idem i₀) + ∑ i with i ≠ i₀, lam i • G (F.idem i) = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ lam i • G (F.idem i))
        (Finset.mem_univ i₀)
      have herase : Finset.univ.erase i₀ = Finset.univ.filter (· ≠ i₀) := by
        ext j; simp [Finset.mem_erase]
      rwa [herase, hsumG] at hadd
    have hsum_β : ∑ i, G (β i • F.idem i) =
        (lam i₀)⁻¹ • ∑ i with i ≠ i₀, lam i • G (F.idem i) := by
      rw [Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]; dsimp [β]; split_ifs <;> [simp; rw [div_eq_inv_mul, mul_smul]]
    rw [hsum_β, eq_neg_of_add_eq_zero_right hsplit, smul_neg, smul_smul,
      inv_mul_cancel₀ hi₀.ne', one_smul]
  have hneg_mem : -G (F.idem i₀) ∈ P :=
    hneg_eq ▸ h.map_mem ((sum_smul_idem_mem_symmetricCone_iff F).mpr hβ_nn)
  exact h.map_primitive_ne_zero (F.isPrimitive i₀) (h.isSalient hpos_mem hneg_mem)

/-- If `IsLiscRep G P` and `P ≠ ⊥`, then the domain Euclidean Jordan algebra `X` is nontrivial. -/
theorem nontrivial_of_isLiscRep_of_ne_bot {X V : Type*} [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {P : ProperCone ℝ V} (h : IsLiscRep G P) (hne : P ≠ ⊥) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  apply hne; ext u; rw [ClosedSubmodule.mem_bot]
  exact ⟨fun hu ↦ let ⟨x, _, hx⟩ := h.exists_mem_symmetricCone hu;
      by rw [← hx, Subsingleton.elim x 0, map_zero],
    fun hu ↦ hu ▸ P.zero_mem⟩

end LiscCones

/-! ### 3. Spectraplexes, Ray Generation, and Compactness -/

section Spectraplex

variable {X Y : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]

variable (X) in
/-- The **spectraplex** `Δ_X = {x ∈ symmetricCone X | ⟪1, x⟫_ℝ = 1}` of a finite-dimensional
Euclidean Jordan algebra `X`. -/
def spectraplex : Set X :=
  {x ∈ symmetricCone X | ⟪(1 : X), x⟫_ℝ = 1}

/-- Definitional equality for `spectraplex`. -/
theorem spectraplex_def :
    spectraplex X = {x ∈ symmetricCone X | ⟪(1 : X), x⟫_ℝ = 1} := rfl

/-- Membership in `spectraplex X` means `x ∈ symmetricCone X` and `⟪1, x⟫_ℝ = 1`. -/
@[simp, grind =]
theorem mem_spectraplex_iff {x : X} :
    x ∈ spectraplex X ↔ x ∈ symmetricCone X ∧ ⟪(1 : X), x⟫_ℝ = 1 := .rfl

variable (X Y) in
/-- The product spectraplex `Δ_{X, Y} = spectraplex X ×ˢ spectraplex Y` in `X × Y`. -/
def spectraplexProd : Set (X × Y) :=
  spectraplex X ×ˢ spectraplex Y

/-- Definitional equality for `spectraplexProd`. -/
theorem spectraplexProd_def :
    spectraplexProd X Y = spectraplex X ×ˢ spectraplex Y := rfl

/-- Membership in `spectraplexProd X Y` means `z.1 ∈ spectraplex X` and `z.2 ∈ spectraplex Y`. -/
@[simp, grind =]
theorem mem_spectraplexProd_iff {z : X × Y} :
    z ∈ spectraplexProd X Y ↔ z.1 ∈ spectraplex X ∧ z.2 ∈ spectraplex Y := .rfl

/-- `spectraplex X` is contained in `symmetricCone X`. -/
theorem spectraplex_subset_symmetricCone : spectraplex X ⊆ (symmetricCone X : Set X) :=
  fun _ hx ↦ hx.1

/-- Every element of `spectraplex X` is nonzero. -/
theorem ne_zero_of_mem_spectraplex {x : X} (hx : x ∈ spectraplex X) : x ≠ 0 := by
  rintro rfl; have h1 := hx.2; rw [inner_zero_right] at h1; exact zero_ne_one h1

/-- `spectraplex X` is convex. -/
theorem convex_spectraplex : Convex ℝ (spectraplex X) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(symmetricCone X).add_mem ((symmetricCone X).smul_mem hx.1 ha)
    ((symmetricCone X).smul_mem hy.1 hb), ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2, hy.2, mul_one, mul_one,
    hab]

/-- `spectraplexProd X Y` is convex. -/
theorem convex_spectraplexProd : Convex ℝ (spectraplexProd X Y) :=
  convex_spectraplex.prod convex_spectraplex

/-- `spectraplex X` is closed. -/
theorem isClosed_spectraplex : IsClosed (spectraplex X) :=
  (symmetricCone X).isClosed.inter <|
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- `spectraplexProd X Y` is closed. -/
theorem isClosed_spectraplexProd : IsClosed (spectraplexProd X Y) :=
  isClosed_spectraplex.prod isClosed_spectraplex

/-- For every nonzero element `x ∈ symmetricCone X`, the inner product `⟪1, x⟫_ℝ` with the unit
element is strictly positive. -/
theorem inner_one_pos_of_mem_symmetricCone_ne_zero {x : X} (hx : x ∈ symmetricCone X)
    (hne : x ≠ 0) : 0 < ⟪(1 : X), x⟫_ℝ := by
  obtain ⟨y, rfl⟩ := mem_symmetricCone_iff_exists_sq.mp hx
  have hy0 : y ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul])
  rw [← CommJordan.EuclideanJordanAlgebra.inner_mul_left, one_mul, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy0)

/-- Normalizing any nonzero `x ∈ symmetricCone X` by `(⟪1, x⟫_ℝ)⁻¹` yields an element of
`spectraplex X`. -/
theorem inv_inner_one_smul_mem_spectraplex {x : X} (hx : x ∈ symmetricCone X) (hne : x ≠ 0) :
    (⟪(1 : X), x⟫_ℝ)⁻¹ • x ∈ spectraplex X := by
  have hpos : 0 < ⟪(1 : X), x⟫_ℝ := inner_one_pos_of_mem_symmetricCone_ne_zero hx hne
  exact ⟨(symmetricCone X).smul_mem hx (inv_nonneg.mpr hpos.le),
    by rw [real_inner_smul_right, inv_mul_cancel₀ hpos.ne']⟩

/-- Every nonzero element of `symmetricCone X` is a positive scalar multiple of an element of
`spectraplex X`, and conversely: `{α • x | x ∈ spectraplex X, α > 0} = K_X \ {0}`. -/
theorem pos_smul_spectraplex_eq_symmetricCone_diff_zero :
    {z : X | ∃ x ∈ spectraplex X, ∃ α > (0 : ℝ), α • x = z} =
      (symmetricCone X : Set X) \ {0} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, α, hα, rfl⟩
    exact ⟨(symmetricCone X).smul_mem hx.1 hα.le,
      smul_ne_zero hα.ne' (ne_zero_of_mem_spectraplex hx)⟩
  · rintro ⟨hz, hne⟩
    have hpos : 0 < ⟪(1 : X), z⟫_ℝ := inner_one_pos_of_mem_symmetricCone_ne_zero hz hne
    exact ⟨(⟪(1 : X), z⟫_ℝ)⁻¹ • z, inv_inner_one_smul_mem_spectraplex hz hne, ⟪(1 : X), z⟫_ℝ,
      hpos, smul_inv_smul₀ hpos.ne' z⟩

/-- In a nontrivial finite-dimensional Euclidean Jordan algebra, `spectraplex X` is nonempty. -/
theorem spectraplex_nonempty [Nontrivial X] : (spectraplex X).Nonempty :=
  ⟨(⟪(1 : X), (1 : X)⟫_ℝ)⁻¹ • (1 : X),
    inv_inner_one_smul_mem_spectraplex one_mem_symmetricCone one_ne_zero⟩

/-- When both `X` and `Y` are nontrivial finite-dimensional Euclidean Jordan algebras,
`spectraplexProd X Y` is nonempty. -/
theorem spectraplexProd_nonempty [Nontrivial X] [Nontrivial Y] :
    (spectraplexProd X Y).Nonempty :=
  spectraplex_nonempty.prod spectraplex_nonempty

/-- Under a LISC representation `IsLiscRep G P`, `G x ≠ 0` for every `x ∈ spectraplex X`. -/
theorem map_ne_zero_of_mem_spectraplex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : X →ₗ[ℝ] V} {P : ProperCone ℝ V}
    (h : IsLiscRep G P) {x : X} (hx : x ∈ spectraplex X) : G x ≠ 0 :=
  map_ne_zero_of_isLiscRep h hx.1 (ne_zero_of_mem_spectraplex hx)

/-- The spectraplex `spectraplex X` of any finite-dimensional Euclidean Jordan algebra `X` is
compact. -/
theorem isCompact_spectraplex : IsCompact (spectraplex X) := by
  have hpos : ∀ y ∈ ProperCone.innerDual (symmetricCone X : Set X), y ≠ 0 → 0 < ⟪(1 : X), y⟫_ℝ := by
    rw [innerDual_symmetricCone]
    exact fun y hy hy0 ↦ inner_one_pos_of_mem_symmetricCone_ne_zero hy hy0
  obtain ⟨δ, hδ, hbound⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos
  rw [innerDual_symmetricCone] at hbound
  refine Metric.isCompact_of_isClosed_isBounded isClosed_spectraplex ?_
  refine (Metric.isBounded_closedBall (x := (0 : X)) (r := 1 / δ)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hδ]
  have hb := hbound x hx.1
  rwa [hx.2] at hb

/-- The product spectraplex `spectraplexProd X Y` is compact. -/
theorem isCompact_spectraplexProd : IsCompact (spectraplexProd X Y) :=
  isCompact_spectraplex.prod isCompact_spectraplex

end Spectraplex

/-! ### 4. Scalarizable EJAs, Spectral Sets, and Projection onto Spectraplexes -/

section ScalarizableAndSimplex

/-- A finite-dimensional Euclidean Jordan algebra `X` is **scalarizable** with scaling factor
`κ : ℝ` if `0 < κ` and `⟪x, y⟫_ℝ = κ * CommJordan.jordanTrace X (x * y)` for all `x, y : X`. -/
def IsScalarizable (κ : ℝ) (X : Type*) [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] : Prop :=
  0 < κ ∧ ∀ x y : X, ⟪x, y⟫_ℝ = κ * CommJordan.jordanTrace X (x * y)

/-- Definitional equality for `IsScalarizable`. -/
theorem isScalarizable_def (κ : ℝ) (X : Type*) [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] :
    IsScalarizable κ X = (0 < κ ∧ ∀ x y : X, ⟪x, y⟫_ℝ = κ * CommJordan.jordanTrace X (x * y)) :=
  rfl

/-- Characterization of `IsScalarizable κ X`. -/
@[simp, grind =]
theorem isScalarizable_iff {κ : ℝ} {X : Type*} [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] :
    IsScalarizable κ X ↔ 0 < κ ∧ ∀ x y : X, ⟪x, y⟫_ℝ = κ * CommJordan.jordanTrace X (x * y) :=
  .rfl

namespace IsScalarizable

variable {κ : ℝ} {X : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]

/-- Positivity `0 < κ` of the scaling factor. -/
theorem pos (hκ : IsScalarizable κ X) : 0 < κ := hκ.1

/-- Scaled trace inner-product formula `⟪x, y⟫_ℝ = κ * CommJordan.jordanTrace X (x * y)`. -/
theorem inner_eq (hκ : IsScalarizable κ X) (x y : X) :
    ⟪x, y⟫_ℝ = κ * CommJordan.jordanTrace X (x * y) := hκ.2 x y

/-- In a `κ`-scalarizable Euclidean Jordan algebra, every primitive idempotent has squared norm
equal to `κ`. -/
theorem norm_idem_sq (hκ : IsScalarizable κ X) {c : X}
    (hc : CommJordan.IsPrimitiveIdempotent c) : ‖c‖ ^ 2 = κ := by
  rw [← real_inner_self_eq_norm_sq, hκ.inner_eq, hc.isIdempotentElem.eq,
    CommJordan.jordanTrace_of_isPrimitiveIdempotent hc, mul_one]

end IsScalarizable

/-- Every finite-dimensional Euclidean Jordan algebra carrying the canonical trace inner product
is scalarizable with scaling factor `κ = 1`. -/
theorem isScalarizable_one_of_isCanonicalTraceInner (X : Type*)
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.IsCanonicalTraceInner X] : IsScalarizable 1 X :=
  ⟨zero_lt_one, fun x y ↦ by
    rw [one_mul, CommJordan.IsCanonicalTraceInner.inner_eq_jordanTrace_mul]⟩

/-- The **scaled simplex** `Δ_r^κ = {λ ∈ EuclideanSpace ℝ (Fin r) | (∀ i, 0 ≤ λ i) ∧ ∑ i, λ i =
1 / κ}` in `EuclideanSpace ℝ (Fin r)`. -/
def scaledSimplex (r : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 / κ}

/-- Definitional equality for `scaledSimplex`. -/
theorem scaledSimplex_def (r : ℕ) (κ : ℝ) :
    scaledSimplex r κ = {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 / κ} := rfl

/-- Membership characterization for `scaledSimplex r κ`. -/
@[simp, grind =]
theorem mem_scaledSimplex_iff {r : ℕ} {κ : ℝ} {lam : EuclideanSpace ℝ (Fin r)} :
    lam ∈ scaledSimplex r κ ↔ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 / κ := .rfl

/-- At `κ = 1`, `scaledSimplex r 1` is the standard unit simplex in `EuclideanSpace ℝ (Fin r)`. -/
theorem scaledSimplex_one_eq (r : ℕ) :
    scaledSimplex r 1 = {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1} := by
  ext lam; simp [scaledSimplex]

/-- `scaledSimplex r κ` is convex. -/
theorem convex_scaledSimplex (r : ℕ) (κ : ℝ) : Convex ℝ (scaledSimplex r κ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2]
  linear_combination (1 / κ) * hab

/-- `scaledSimplex r κ` is compact for every `r : ℕ` and `κ : ℝ`. -/
theorem isCompact_scaledSimplex (r : ℕ) (κ : ℝ) : IsCompact (scaledSimplex r κ) := by
  have hclosed : IsClosed (scaledSimplex r κ) := by
    have h1 : IsClosed {lam : EuclideanSpace ℝ (Fin r) | ∀ i, 0 ≤ lam i} := by
      rw [show {lam : EuclideanSpace ℝ (Fin r) | ∀ i, 0 ≤ lam i} =
        ⋂ i, {lam : EuclideanSpace ℝ (Fin r) | 0 ≤ lam i} by ext x; simp]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)
    have h2 : IsClosed {lam : EuclideanSpace ℝ (Fin r) | ∑ i, lam i = 1 / κ} := by
      have heq : (fun lam : EuclideanSpace ℝ (Fin r) ↦ ∑ i, lam i) =
          fun lam ↦ ⟪WithLp.toLp 2 (fun _ : Fin r ↦ (1 : ℝ)), lam⟫_ℝ := by
        ext lam; simp [PiLp.inner_apply]
      rw [show {lam : EuclideanSpace ℝ (Fin r) | ∑ i, lam i = 1 / κ} =
        {lam | (fun v : EuclideanSpace ℝ (Fin r) ↦ ∑ i, v i) lam = 1 / κ} from rfl, heq]
      exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact h1.inter h2
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin r)))
    (r := |1 / κ|)).subset fun lam hlam ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin r, lam i ≤ 1 / κ := fun i ↦
    hlam.2 ▸ Finset.single_le_sum (fun j _ ↦ hlam.1 j) (Finset.mem_univ i)
  have hsq : ‖lam‖ ^ 2 ≤ |1 / κ| ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin r, (lam i) ^ 2
        = ∑ i : Fin r, lam i * lam i := Finset.sum_congr rfl fun i _ ↦ sq (lam i)
      _ ≤ ∑ i : Fin r, lam i * (1 / κ) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (hlam.1 i)
      _ = (∑ i : Fin r, lam i) * (1 / κ) := (Finset.sum_mul _ _ _).symm
      _ = (1 / κ) ^ 2 := by rw [hlam.2, sq]
  nlinarith [norm_nonneg lam, abs_nonneg (1 / κ)]

end ScalarizableAndSimplex

/-- Private copy of a finite-dimensional Euclidean Jordan algebra `X` endowed with the canonical
Jordan trace inner product `⟪x, y⟫ = CommJordan.jordanTrace X (x * y)`. -/
@[ext]
private structure CanonicalEJA (X : Type*) [CommJordan.EuclideanJordanAlgebra X]
    [FiniteDimensional ℝ X] where
  val : X

section CanonicalEJAInstances

variable {X : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]

private instance instCanonicalEJAAddCommGroup : AddCommGroup (CanonicalEJA X) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := CanonicalEJA.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := CanonicalEJA.ext (zero_add a.val)
  add_zero a := CanonicalEJA.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := CanonicalEJA.ext (zero_nsmul a.val)
  nsmul_succ n a := CanonicalEJA.ext (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := CanonicalEJA.ext (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := CanonicalEJA.ext (zero_zsmul a.val)
  zsmul_succ' n a := CanonicalEJA.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := CanonicalEJA.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := CanonicalEJA.ext (neg_add_cancel a.val)
  add_comm a b := CanonicalEJA.ext (add_comm a.val b.val)

private instance instCanonicalEJAModule : Module ℝ (CanonicalEJA X) where
  smul r a := ⟨r • a.val⟩
  one_smul a := CanonicalEJA.ext (one_smul ℝ a.val)
  mul_smul r s a := CanonicalEJA.ext (mul_smul r s a.val)
  smul_zero r := CanonicalEJA.ext (smul_zero r)
  smul_add r a b := CanonicalEJA.ext (smul_add r a.val b.val)
  add_smul r s a := CanonicalEJA.ext (add_smul r s a.val)
  zero_smul a := CanonicalEJA.ext (zero_smul ℝ a.val)

private noncomputable instance instCanonicalEJAInnerCore :
    InnerProductSpace.Core ℝ (CanonicalEJA X) where
  inner a b := CommJordan.jordanTrace X (a.val * b.val)
  conj_inner_symm a b := by simp only [RCLike.conj_to_real, mul_comm]
  re_inner_nonneg a :=
    (CommJordan.isEuclideanTraceForm_jordanTrace (J := X)).mul_self_nonneg a.val
  add_left a b c := by
    change CommJordan.jordanTrace X ((a.val + b.val) * c.val) = _
    rw [add_mul, map_add]
  smul_left a b r := by
    change CommJordan.jordanTrace X ((r • a.val) * b.val) = _
    rw [smul_mul_assoc, map_smul, RCLike.conj_to_real, smul_eq_mul]
  definite a ha := CanonicalEJA.ext <|
    (CommJordan.isEuclideanTraceForm_jordanTrace (J := X)).eq_zero_of_mul_self_eq_zero ha

private noncomputable instance instCanonicalEJANormedAddCommGroup :
    NormedAddCommGroup (CanonicalEJA X) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

private noncomputable instance instCanonicalEJAInnerProductSpace :
    InnerProductSpace ℝ (CanonicalEJA X) :=
  InnerProductSpace.ofCore (instCanonicalEJAInnerCore (X := X)).toCore

private instance instCanonicalEJAOne : One (CanonicalEJA X) := ⟨⟨1⟩⟩
private instance instCanonicalEJAMul : Mul (CanonicalEJA X) := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
private instance instCanonicalEJANatCast : NatCast (CanonicalEJA X) := ⟨fun n ↦ ⟨n⟩⟩
private instance instCanonicalEJAIntCast : IntCast (CanonicalEJA X) := ⟨fun n ↦ ⟨n⟩⟩

@[simp] private theorem canonicalEJA_zero_val : (0 : CanonicalEJA X).val = 0 := rfl
@[simp] private theorem canonicalEJA_one_val : (1 : CanonicalEJA X).val = 1 := rfl
@[simp] private theorem canonicalEJA_add_val (a b : CanonicalEJA X) :
    (a + b).val = a.val + b.val := rfl
@[simp] private theorem canonicalEJA_neg_val (a : CanonicalEJA X) : (-a).val = -a.val := rfl
@[simp] private theorem canonicalEJA_mul_val (a b : CanonicalEJA X) :
    (a * b).val = a.val * b.val := rfl
@[simp] private theorem canonicalEJA_smul_val (r : ℝ) (a : CanonicalEJA X) :
    (r • a).val = r • a.val := rfl

private noncomputable instance instCanonicalEJAEuclideanJordanAlgebra :
    CommJordan.EuclideanJordanAlgebra (CanonicalEJA X) where
  left_distrib a b c := CanonicalEJA.ext (mul_add a.val b.val c.val)
  right_distrib a b c := CanonicalEJA.ext (add_mul a.val b.val c.val)
  zero_mul a := CanonicalEJA.ext (zero_mul a.val)
  mul_zero a := CanonicalEJA.ext (mul_zero a.val)
  one_mul a := CanonicalEJA.ext (one_mul a.val)
  mul_one a := CanonicalEJA.ext (mul_one a.val)
  mul_comm a b := CanonicalEJA.ext (mul_comm a.val b.val)
  natCast_zero := CanonicalEJA.ext Nat.cast_zero
  natCast_succ n := CanonicalEJA.ext (Nat.cast_succ n)
  intCast_ofNat n := CanonicalEJA.ext (Int.cast_natCast n)
  intCast_negSucc n := CanonicalEJA.ext (Int.cast_negSucc n)
  smul_zero := smul_zero
  smul_add := smul_add
  add_smul := add_smul
  zero_smul := _root_.zero_smul ℝ
  norm_smul_le := norm_smul_le
  norm_sq_eq_re_inner := InnerProductSpace.norm_sq_eq_re_inner
  conj_inner_symm := InnerProductSpace.conj_inner_symm
  add_left := InnerProductSpace.add_left
  smul_left := InnerProductSpace.smul_left
  smul_comm r a b := CanonicalEJA.ext (mul_smul_comm r a.val b.val).symm
  smul_assoc r a b := CanonicalEJA.ext (smul_mul_assoc r a.val b.val)
  lmul_comm_rmul_rmul a b := CanonicalEJA.ext (IsCommJordan.lmul_comm_rmul_rmul a.val b.val)
  inner_mul_left a b c :=
    CommJordan.isAssocTraceForm_iff.mp
      (CommJordan.isEuclideanTraceForm_jordanTrace (J := X)).isAssocTraceForm a.val b.val c.val

private theorem canonicalEJA_inner_eq (a b : CanonicalEJA X) :
    ⟪a, b⟫_ℝ = CommJordan.jordanTrace X (a.val * b.val) := rfl

private def canonicalEJALinearEquiv : CanonicalEJA X ≃ₗ[ℝ] X where
  toFun := CanonicalEJA.val
  invFun := CanonicalEJA.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance instCanonicalEJAFiniteDimensional : FiniteDimensional ℝ (CanonicalEJA X) :=
  (canonicalEJALinearEquiv (X := X)).symm.finiteDimensional

private theorem canonicalEJA_sum_val {ι : Type*} (s : Finset ι) (f : ι → CanonicalEJA X) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (canonicalEJALinearEquiv (X := X)) f s

private lemma canonicalEJA_isPrimitiveIdempotent_iff {c : X} :
    CommJordan.IsPrimitiveIdempotent (⟨c⟩ : CanonicalEJA X) ↔
      CommJordan.IsPrimitiveIdempotent c := by
  constructor
  · intro hc
    refine ⟨by simpa [IsIdempotentElem] using congrArg CanonicalEJA.val hc.1.eq,
      fun h0 ↦ hc.2.1 (CanonicalEJA.ext h0), fun a b ha hb hab hadd ↦ ?_⟩
    rcases hc.2.2 ⟨a⟩ ⟨b⟩ (CanonicalEJA.ext ha.eq) (CanonicalEJA.ext hb.eq)
        (CanonicalEJA.ext hab) (CanonicalEJA.ext hadd) with h0 | h0
    · left; exact congrArg CanonicalEJA.val h0
    · right; exact congrArg CanonicalEJA.val h0
  · intro hc
    refine ⟨CanonicalEJA.ext hc.1.eq, fun h0 ↦ hc.2.1 (congrArg CanonicalEJA.val h0),
      fun a b ha hb hab hadd ↦ ?_⟩
    rcases hc.2.2 a.val b.val (congrArg CanonicalEJA.val ha.eq)
        (congrArg CanonicalEJA.val hb.eq) (congrArg CanonicalEJA.val hab)
        (congrArg CanonicalEJA.val hadd) with h0 | h0
    · left; exact CanonicalEJA.ext h0
    · right; exact CanonicalEJA.ext h0

private def toCanonicalFrame {r : ℕ} (F : CommJordan.JordanFrame X r) :
    CommJordan.JordanFrame (CanonicalEJA X) r where
  idem i := ⟨F.idem i⟩
  isPrimitive i := canonicalEJA_isPrimitiveIdempotent_iff.mpr (F.isPrimitive i)
  orthogonal _ _ hij := CanonicalEJA.ext (F.orthogonal hij)
  sum_eq_one := CanonicalEJA.ext <| (canonicalEJA_sum_val Finset.univ _).trans F.sum_eq_one

private theorem jordanRank_canonicalEJA :
    CommJordan.jordanRank (CanonicalEJA X) = CommJordan.jordanRank X := by
  obtain ⟨F⟩ := CommJordan.exists_jordanFrame_rank (J := X)
  exact (CommJordan.jordanFrame_card_eq_rank (toCanonicalFrame F)).symm

private instance instCanonicalEJAIsCanonicalTraceInner :
    CommJordan.IsCanonicalTraceInner (CanonicalEJA X) := by
  rw [CommJordan.isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  have hsq : ‖c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, canonicalEJA_inner_eq,
      (canonicalEJA_isPrimitiveIdempotent_iff.mp hc).isIdempotentElem.eq,
      CommJordan.jordanTrace_of_isPrimitiveIdempotent
        (canonicalEJA_isPrimitiveIdempotent_iff.mp hc)]
  nlinarith [norm_nonneg c]

private lemma decSort_comp_finCast {m n : ℕ} (h : m = n) (v : Fin n → ℝ) (i : Fin n) :
    TauCeti.decSort (fun j : Fin m ↦ v (Fin.cast h j)) (Fin.cast h.symm i) =
      TauCeti.decSort v i := by
  subst h; rfl

end CanonicalEJAInstances

section OrderedEigvals

variable {X : Type*} [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]

/-- The **ordered eigenvalue map** `λ : X → EuclideanSpace ℝ (Fin (CommJordan.jordanRank X))` of a
finite-dimensional Euclidean Jordan algebra `X`, returning the spectral eigenvalues of `x` arranged
in nonincreasing order (`λ₁(x) ≥ ⋯ ≥ λ_r(x)`). -/
noncomputable def orderedEigvals (x : X) :
    EuclideanSpace ℝ (Fin (CommJordan.jordanRank X)) :=
  WithLp.toLp 2
    (TauCeti.decSort (CommJordan.exists_jordanFrame_spectral_decomp_rank x).choose_spec.choose)

/-- Definitional unfolding of `orderedEigvals` on `X`. -/
theorem orderedEigvals_def (x : X) :
    orderedEigvals x =
      WithLp.toLp 2 (TauCeti.decSort
        (CommJordan.exists_jordanFrame_spectral_decomp_rank x).choose_spec.choose) := rfl

/-- The components of `orderedEigvals x` are arranged in nonincreasing order (`Antitone`). -/
theorem orderedEigvals_antitone (x : X) : Antitone (orderedEigvals x).ofLp :=
  TauCeti.decSort_antitone _

/-- Every `b : X` admits an ordered spectral decomposition `b = ∑ i, (orderedEigvals b i) •
F.idem i` along a Jordan frame `F : CommJordan.JordanFrame X (CommJordan.jordanRank X)`. -/
theorem exists_jordanFrame_orderedEigvals (b : X) :
    ∃ F : CommJordan.JordanFrame X (CommJordan.jordanRank X),
      b = ∑ i, (orderedEigvals b i) • F.idem i := by
  let F₀ := (CommJordan.exists_jordanFrame_spectral_decomp_rank b).choose
  let α₀ := (CommJordan.exists_jordanFrame_spectral_decomp_rank b).choose_spec.choose
  have hb₀ : b = ∑ i, α₀ i • F₀.idem i :=
    (CommJordan.exists_jordanFrame_spectral_decomp_rank b).choose_spec.choose_spec
  let σ : Equiv.Perm (Fin (CommJordan.jordanRank X)) := Tuple.sortDesc α₀
  refine ⟨F₀.reindex σ, hb₀.trans ?_⟩
  rw [← Equiv.sum_comp σ fun i ↦ α₀ i • F₀.idem i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change α₀ (σ i) • F₀.idem (σ i) = TauCeti.decSort α₀ i • F₀.idem (σ i)
  rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

private lemma orderedEigvals_eq_canonicalEigvals (x : X) :
    orderedEigvals x =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (jordanRank_canonicalEJA (X := X)))
        (CommJordan.eigvals (⟨x⟩ : CanonicalEJA X)) := by
  let F₀ := (CommJordan.exists_jordanFrame_spectral_decomp_rank x).choose
  let α₀ := (CommJordan.exists_jordanFrame_spectral_decomp_rank x).choose_spec.choose
  have hx₀ : x = ∑ i, α₀ i • F₀.idem i :=
    (CommJordan.exists_jordanFrame_spectral_decomp_rank x).choose_spec.choose_spec
  let hrank := jordanRank_canonicalEJA (X := X)
  let e : Fin (CommJordan.jordanRank (CanonicalEJA X)) ≃ Fin (CommJordan.jordanRank X) :=
    finCongr hrank
  let Fc : CommJordan.JordanFrame (CanonicalEJA X) (CommJordan.jordanRank (CanonicalEJA X)) :=
    { idem := fun j ↦ ⟨F₀.idem (e j)⟩
      isPrimitive := fun j ↦ canonicalEJA_isPrimitiveIdempotent_iff.mpr (F₀.isPrimitive (e j))
      orthogonal := fun i j hij ↦ CanonicalEJA.ext (F₀.orthogonal (e.injective.ne hij))
      sum_eq_one := CanonicalEJA.ext <| by
        rw [canonicalEJA_sum_val]; exact (Equiv.sum_comp e F₀.idem).trans F₀.sum_eq_one }
  let u : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (CanonicalEJA X))) :=
    WithLp.toLp 2 (fun j ↦ α₀ (Fin.cast hrank j))
  have hxeq : (⟨x⟩ : CanonicalEJA X) = CommJordan.Diag u Fc := CanonicalEJA.ext <| by
    rw [hx₀, CommJordan.Diag_def, canonicalEJA_sum_val]
    exact (Equiv.sum_comp e fun i ↦ α₀ i • F₀.idem i).symm
  ext i
  rw [hxeq, CommJordan.eigvals_Diag]
  exact (decSort_comp_finCast hrank α₀ i).symm

/-- Reconstructing `∑ i, (ξ i) • F.idem i` along any Jordan frame `F` from a nonincreasing vector
`ξ` has `orderedEigvals` equal to `ξ`. -/
theorem orderedEigvals_sum_idem (F : CommJordan.JordanFrame X (CommJordan.jordanRank X))
    {ξ : EuclideanSpace ℝ (Fin (CommJordan.jordanRank X))} (hanti : Antitone ξ.ofLp) :
    orderedEigvals (∑ i, (ξ i) • F.idem i) = ξ := by
  rw [orderedEigvals_eq_canonicalEigvals]
  let hrank := jordanRank_canonicalEJA (X := X)
  let e : Fin (CommJordan.jordanRank (CanonicalEJA X)) ≃ Fin (CommJordan.jordanRank X) :=
    finCongr hrank
  let Fc : CommJordan.JordanFrame (CanonicalEJA X) (CommJordan.jordanRank (CanonicalEJA X)) :=
    { idem := fun j ↦ ⟨F.idem (e j)⟩
      isPrimitive := fun j ↦ canonicalEJA_isPrimitiveIdempotent_iff.mpr (F.isPrimitive (e j))
      orthogonal := fun i j hij ↦ CanonicalEJA.ext (F.orthogonal (e.injective.ne hij))
      sum_eq_one := CanonicalEJA.ext <| by
        rw [canonicalEJA_sum_val]; exact (Equiv.sum_comp e F.idem).trans F.sum_eq_one }
  let u : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (CanonicalEJA X))) :=
    WithLp.toLp 2 (fun j ↦ ξ (Fin.cast hrank j))
  have hsum_eq : (⟨∑ i, (ξ i) • F.idem i⟩ : CanonicalEJA X) = CommJordan.Diag u Fc :=
    CanonicalEJA.ext <| by
      rw [CommJordan.Diag_def, canonicalEJA_sum_val]
      exact (Equiv.sum_comp e fun i ↦ (ξ i) • F.idem i).symm
  ext i
  rw [hsum_eq, CommJordan.eigvals_Diag]
  exact (decSort_comp_finCast hrank ξ.ofLp i).trans
    (congrFun (TauCeti.decSort_eq_self_of_antitone hanti) i)

/-- The sum of the ordered eigenvalues of `x : X` equals `CommJordan.jordanTrace X x`. -/
@[simp]
theorem sum_orderedEigvals (x : X) :
    ∑ i, orderedEigvals x i = CommJordan.jordanTrace X x := by
  obtain ⟨F, hx⟩ := exists_jordanFrame_orderedEigvals x
  conv_rhs => rw [hx, CommJordan.jordanTrace_sum_jordanFrame]

/-- An element `x : X` belongs to `symmetricCone X` if and only if all of its ordered eigenvalues
are nonnegative. -/
theorem mem_symmetricCone_iff_orderedEigvals_nonneg {x : X} :
    x ∈ symmetricCone X ↔ ∀ i, 0 ≤ orderedEigvals x i := by
  obtain ⟨F, hx⟩ := exists_jordanFrame_orderedEigvals x
  conv_lhs => rw [hx]
  exact sum_smul_idem_mem_symmetricCone_iff F

/-- On `X` with `[CommJordan.IsCanonicalTraceInner X]`, `orderedEigvals` agrees with
`CommJordan.eigvals`. -/
theorem orderedEigvals_eq_eigvals [CommJordan.IsCanonicalTraceInner X] (x : X) :
    orderedEigvals x = CommJordan.eigvals x := by
  obtain ⟨F, hF⟩ := CommJordan.frames_nonempty x
  have hx : x = ∑ i, (CommJordan.eigvals x i) • F.idem i := by
    rw [CommJordan.eigvals_eq_diag_of_mem_frames hF]; exact hF.1
  conv_lhs => rw [hx]
  exact orderedEigvals_sum_idem F (CommJordan.eigvals_antitone x)

/-- In a `κ`-scalarizable Euclidean Jordan algebra `X`, `‖x‖ ^ 2 = κ * ‖orderedEigvals x‖ ^ 2`. -/
theorem norm_sq_eq_mul_norm_orderedEigvals_sq {κ : ℝ} (hκ : IsScalarizable κ X) (x : X) :
    ‖x‖ ^ 2 = κ * ‖orderedEigvals x‖ ^ 2 := by
  rw [orderedEigvals_eq_canonicalEigvals, LinearIsometryEquiv.norm_map, CommJordan.norm_eigvals,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, canonicalEJA_inner_eq, hκ.inner_eq]

/-- Scaled Fan--Theobald--von Neumann inequality on a `κ`-scalarizable Euclidean Jordan algebra `X`:
`⟪x, y⟫_ℝ ≤ κ * ⟪orderedEigvals x, orderedEigvals y⟫_ℝ` for all `x, y : X`. -/
theorem inner_le_mul_inner_orderedEigvals {κ : ℝ} (hκ : IsScalarizable κ X) (x y : X) :
    ⟪x, y⟫_ℝ ≤ κ * ⟪orderedEigvals x, orderedEigvals y⟫_ℝ := by
  rw [orderedEigvals_eq_canonicalEigvals x, orderedEigvals_eq_canonicalEigvals y,
    LinearIsometryEquiv.inner_map_map, hκ.inner_eq, ← canonicalEJA_inner_eq ⟨x⟩ ⟨y⟩]
  exact mul_le_mul_of_nonneg_left
    (CommJordan.inner_le_inner_eigvals (⟨x⟩ : CanonicalEJA X) (⟨y⟩ : CanonicalEJA X)) hκ.pos.le

/-- In a `κ`-scalarizable Euclidean Jordan algebra `X`, the spectraplex `spectraplex X` is the
preimage of `scaledSimplex (CommJordan.jordanRank X) κ` under `orderedEigvals`. -/
theorem spectraplex_eq_preimage_scaledSimplex {κ : ℝ} (hκ : IsScalarizable κ X) :
    spectraplex X = orderedEigvals ⁻¹' scaledSimplex (CommJordan.jordanRank X) κ := by
  ext x
  rw [mem_spectraplex_iff, Set.mem_preimage, mem_scaledSimplex_iff,
    mem_symmetricCone_iff_orderedEigvals_nonneg, hκ.inner_eq, one_mul, ← sum_orderedEigvals]
  refine and_congr_right fun _ ↦ ?_
  have hκ0 : κ ≠ 0 := hκ.pos.ne'
  exact ⟨fun h ↦ by field_simp [hκ0]; linarith, fun h ↦ by rw [h]; field_simp [hκ0]⟩

/-- A subset `Ω : Set X` of a finite-dimensional Euclidean Jordan algebra `X` is a **spectral set**
if `Ω = orderedEigvals ⁻¹' Q` for some permutation-invariant set `Q` in
`EuclideanSpace ℝ (Fin (CommJordan.jordanRank X))`. -/
def IsSpectralSet (Ω : Set X) : Prop :=
  ∃ Q : Set (EuclideanSpace ℝ (Fin (CommJordan.jordanRank X))),
    (∀ σ : Equiv.Perm (Fin (CommJordan.jordanRank X)), ∀ v ∈ Q,
      WithLp.toLp 2 (v.ofLp ∘ σ) ∈ Q) ∧
    Ω = orderedEigvals ⁻¹' Q

/-- Definitional equality for `IsSpectralSet`. -/
theorem isSpectralSet_def (Ω : Set X) :
    IsSpectralSet Ω = ∃ Q : Set (EuclideanSpace ℝ (Fin (CommJordan.jordanRank X))),
      (∀ σ : Equiv.Perm (Fin (CommJordan.jordanRank X)), ∀ v ∈ Q,
        WithLp.toLp 2 (v.ofLp ∘ σ) ∈ Q) ∧
      Ω = orderedEigvals ⁻¹' Q := rfl

/-- Characterization of `IsSpectralSet Ω`. -/
@[simp, grind =]
theorem isSpectralSet_iff {Ω : Set X} :
    IsSpectralSet Ω ↔ ∃ Q : Set (EuclideanSpace ℝ (Fin (CommJordan.jordanRank X))),
      (∀ σ : Equiv.Perm (Fin (CommJordan.jordanRank X)), ∀ v ∈ Q,
        WithLp.toLp 2 (v.ofLp ∘ σ) ∈ Q) ∧
      Ω = orderedEigvals ⁻¹' Q := .rfl

/-- In any `κ`-scalarizable Euclidean Jordan algebra `X`, `spectraplex X` is a spectral set with
associated permutation-invariant set `scaledSimplex (CommJordan.jordanRank X) κ`. -/
theorem isSpectralSet_spectraplex {κ : ℝ} (hκ : IsScalarizable κ X) :
    IsSpectralSet (spectraplex X) := by
  refine ⟨scaledSimplex (CommJordan.jordanRank X) κ, fun σ v hv ↦ ?_,
    spectraplex_eq_preimage_scaledSimplex hκ⟩
  rw [mem_scaledSimplex_iff] at hv ⊢
  exact ⟨fun i ↦ hv.1 (σ i), (Equiv.sum_comp σ v.ofLp).trans hv.2⟩

/-- Reduction of orthogonal projection onto the spectraplex `spectraplex X` of a `κ`-scalarizable
Euclidean Jordan algebra `X` to orthogonal projection onto the scaled simplex
`scaledSimplex (CommJordan.jordanRank X) κ`: if `b = ∑ i, (orderedEigvals b i) • F.idem i` and
`ξBar` minimizes `(1 / 2) * ‖ξ - orderedEigvals b‖ ^ 2` over `scaledSimplex r κ`, then
`xBar = ∑ i, (ξBar i) • F.idem i` belongs to `spectraplex X` and minimizes
`(1 / 2) * ‖x - b‖ ^ 2` over `spectraplex X`. -/
theorem isMinOn_spectraplex_of_isMinOn_scaledSimplex {κ : ℝ} (hκ : IsScalarizable κ X)
    {b : X} {F : CommJordan.JordanFrame X (CommJordan.jordanRank X)}
    (hb : b = ∑ i, (orderedEigvals b i) • F.idem i)
    {ξBar : EuclideanSpace ℝ (Fin (CommJordan.jordanRank X))}
    (hξ_mem : ξBar ∈ scaledSimplex (CommJordan.jordanRank X) κ)
    (hξ_min : IsMinOn (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - orderedEigvals b‖ ^ 2)
      (scaledSimplex (CommJordan.jordanRank X) κ) ξBar) :
    (∑ i, (ξBar i) • F.idem i) ∈ spectraplex X ∧
      IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - b‖ ^ 2) (spectraplex X)
        (∑ i, (ξBar i) • F.idem i) := by
  set xBar : X := ∑ i, (ξBar i) • F.idem i
  have hxBar_mem : xBar ∈ spectraplex X := by
    refine ⟨(sum_smul_idem_mem_symmetricCone_iff F).mpr hξ_mem.1, ?_⟩
    rw [hκ.inner_eq, one_mul, CommJordan.jordanTrace_sum_jordanFrame, hξ_mem.2]
    exact mul_one_div_cancel hκ.pos.ne'
  have hxBar_norm : ‖xBar - b‖ ^ 2 = κ * ‖ξBar - orderedEigvals b‖ ^ 2 := by
    have hdiff : xBar - b = ∑ i, (ξBar i - orderedEigvals b i) • F.idem i := by
      conv_lhs => rw [hb]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    rw [← real_inner_self_eq_norm_sq, hdiff, sum_inner]
    have hsum : (∑ i, ⟪(ξBar i - orderedEigvals b i) • F.idem i,
        ∑ j, (ξBar j - orderedEigvals b j) • F.idem j⟫_ℝ) =
        ∑ i, (ξBar i - orderedEigvals b i) ^ 2 * κ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hκ.norm_idem_sq (F.isPrimitive i), ← mul_assoc, ← sq]
      · intro j _ hji
        rw [real_inner_smul_left, real_inner_smul_right, F.inner_idem_eq_zero_of_ne hji.symm,
          mul_zero, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, ← Finset.sum_mul, mul_comm, EuclideanSpace.real_norm_sq_eq]
    congr 1
  refine ⟨hxBar_mem, ?_⟩
  intro x hx
  change (1 / 2 : ℝ) * ‖xBar - b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - b‖ ^ 2
  have hlx_mem : orderedEigvals x ∈ scaledSimplex (CommJordan.jordanRank X) κ := by
    rwa [spectraplex_eq_preimage_scaledSimplex hκ] at hx
  have hmin_step : (1 / 2 : ℝ) * ‖ξBar - orderedEigvals b‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖orderedEigvals x - orderedEigvals b‖ ^ 2 := hξ_min hlx_mem
  have hftvn : ‖orderedEigvals x - orderedEigvals b‖ ^ 2 * κ ≤ ‖x - b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sq_eq_mul_norm_orderedEigvals_sq hκ x,
      norm_sq_eq_mul_norm_orderedEigvals_sq hκ b]
    linarith [inner_le_mul_inner_orderedEigvals hκ x b]
  rw [hxBar_norm]
  nlinarith [hκ.pos]

end OrderedEigvals

/-! ### 5. Concrete Sanity Witness on `CommJordan.DiagJordan 2` -/

section ConcreteWitness

/-- Concrete verification on the rank-`2` Euclidean Jordan algebra `CommJordan.DiagJordan 2`:
`DiagJordan 2` is `1`-scalarizable, the identity map represents `ProperCone.nonnegOrthant (Fin 2)`
as a LISC cone via `toLpLinearIsometryEquiv 2`, and projecting `b = (2, 0)` onto
`spectraplex (DiagJordan 2)` yields `(1, 0)`. -/
theorem diagJordanTwo_lisc_and_spectraplex_proj_witness :
    IsScalarizable 1 (CommJordan.DiagJordan 2) ∧
    IsLiscRep (CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap
      (ProperCone.nonnegOrthant (Fin 2)) ∧
    (let b : CommJordan.DiagJordan 2 := ⟨!₂[(2 : ℝ), 0]⟩
     let xBar : CommJordan.DiagJordan 2 := ⟨!₂[(1 : ℝ), 0]⟩
     xBar ∈ spectraplex (CommJordan.DiagJordan 2) ∧
       IsMinOn (fun x ↦ (1 / 2 : ℝ) * ‖x - b‖ ^ 2)
         (spectraplex (CommJordan.DiagJordan 2)) xBar) := by
  have hκ : IsScalarizable 1 (CommJordan.DiagJordan 2) :=
    isScalarizable_one_of_isCanonicalTraceInner (CommJordan.DiagJordan 2)
  have hlisc : IsLiscRep (CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).toLinearMap
      (ProperCone.nonnegOrthant (Fin 2)) := by
    refine ⟨?_, ?_, (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient⟩
    · ext v
      simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_iff_exists_sq,
        ProperCone.mem_nonnegOrthant_iff]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩ i
        exact mul_self_nonneg (y.toLp.ofLp i)
      · intro hv
        refine ⟨⟨v⟩, ⟨⟨WithLp.toLp 2 fun i ↦ Real.sqrt (v.ofLp i)⟩, ?_⟩, rfl⟩
        ext i; exact Real.mul_self_sqrt (hv i)
    · intro c hc h0
      exact hc.ne_zero ((CommJordan.DiagJordan.toLpLinearIsometryEquiv 2).injective h0)
  refine ⟨hκ, hlisc, ?_⟩
  let b : CommJordan.DiagJordan 2 := ⟨!₂[(2 : ℝ), 0]⟩
  let e : Fin (CommJordan.jordanRank (CommJordan.DiagJordan 2)) ≃ Fin 2 :=
    finCongr (CommJordan.DiagJordan.jordanRank_diagJordan 2)
  let F : CommJordan.JordanFrame (CommJordan.DiagJordan 2)
      (CommJordan.jordanRank (CommJordan.DiagJordan 2)) :=
    { idem := fun i ↦ CommJordan.DiagJordan.basisIdem (e i)
      isPrimitive := fun i ↦ CommJordan.DiagJordan.isPrimitiveIdempotent_basisIdem (e i)
      orthogonal := fun i j hij ↦
        (CommJordan.DiagJordan.stdFrame 2).orthogonal (e.injective.ne hij)
      sum_eq_one := (Equiv.sum_comp e CommJordan.DiagJordan.basisIdem).trans
        (CommJordan.DiagJordan.stdFrame 2).sum_eq_one }
  let ξb : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (CommJordan.DiagJordan 2))) :=
    WithLp.toLp 2 (fun i ↦ (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) (e i))
  have h20_anti : Antitone (![(2 : ℝ), 0] : Fin 2 → ℝ) := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> simp_all
  have hξb_anti : Antitone ξb.ofLp := fun i j hij ↦ h20_anti (by simpa [e] using hij)
  have hreconstruct : ∀ w : EuclideanSpace ℝ (Fin 2),
      (∑ i, (w (e i)) • F.idem i) = (⟨w⟩ : CommJordan.DiagJordan 2) := fun w ↦ by
    have h1 : (∑ i, (w (e i)) • F.idem i) =
        ∑ k : Fin 2, w k • CommJordan.DiagJordan.basisIdem k :=
      Equiv.sum_comp e fun k ↦ w k • CommJordan.DiagJordan.basisIdem k
    rw [h1, Fin.sum_univ_two]
    ext k
    fin_cases k <;> simp [CommJordan.DiagJordan.basisIdem_apply]
  have hb_sum : b = ∑ i, (ξb i) • F.idem i := (hreconstruct !₂[(2 : ℝ), 0]).symm
  have heig_b : orderedEigvals b = ξb := by
    rw [hb_sum]; exact orderedEigvals_sum_idem F hξb_anti
  let ξBar : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (CommJordan.DiagJordan 2))) :=
    WithLp.toLp 2 (fun i ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) (e i))
  have h10_nn : ∀ p : Fin 2, 0 ≤ (![(1 : ℝ), 0] : Fin 2 → ℝ) p := fun p ↦ by
    fin_cases p <;> simp
  have hξBar_mem : ξBar ∈ scaledSimplex (CommJordan.jordanRank (CommJordan.DiagJordan 2)) 1 := by
    rw [mem_scaledSimplex_iff]
    refine ⟨fun i ↦ h10_nn (e i), ?_⟩
    have hs : (∑ i, ξBar i) = ∑ k : Fin 2, (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) k :=
      Equiv.sum_comp e fun k ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) k
    rw [hs, Fin.sum_univ_two]; norm_num
  have hξBar_min : IsMinOn (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - orderedEigvals b‖ ^ 2)
      (scaledSimplex (CommJordan.jordanRank (CommJordan.DiagJordan 2)) 1) ξBar := by
    intro ξ hξ
    change (1 / 2 : ℝ) * ‖ξBar - orderedEigvals b‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖ξ - orderedEigvals b‖ ^ 2
    rw [mem_scaledSimplex_iff] at hξ
    have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (CommJordan.DiagJordan 2))),
        ‖w - orderedEigvals b‖ ^ 2 = (w (e.symm 0) - 2) ^ 2 + (w (e.symm 1)) ^ 2 := fun w ↦ by
      rw [heig_b, EuclideanSpace.real_norm_sq_eq]
      rw [← Equiv.sum_comp e.symm (fun i ↦ ((w - ξb) i) ^ 2), Fin.sum_univ_two]
      simp [ξb]
    have hsum1 : ξ (e.symm 0) + ξ (e.symm 1) = 1 := by
      have hs := Equiv.sum_comp e.symm ξ
      rw [← hs, Fin.sum_univ_two] at hξ; linarith [hξ.2]
    rw [hnorm_eq ξBar, hnorm_eq ξ]
    have hbar0 : ξBar (e.symm 0) = 1 := by simp [ξBar]
    have hbar1 : ξBar (e.symm 1) = 0 := by simp [ξBar]
    rw [hbar0, hbar1]
    nlinarith [sq_nonneg (ξ (e.symm 1)), hξ.1 (e.symm 0), hξ.1 (e.symm 1)]
  have hproj := isMinOn_spectraplex_of_isMinOn_scaledSimplex hκ
    (hb := by rw [heig_b]; exact hb_sum) hξBar_mem hξBar_min
  rwa [hreconstruct !₂[(1 : ℝ), 0]] at hproj

end ConcreteWitness

end Papers.arxiv_2310_00081
