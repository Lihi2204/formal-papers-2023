module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11857.Queerification
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Supertraces on Graded Tensor Products of Superalgebras

Formalization of Section 5.1 (`\label{GF}`, "Two general facts") of Dimitry Leites and Irina
Shchepochkina, *"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11857.isLieTrace_assoc_iff`,
  `Papers.arxiv_2302_11857.isSupertrace_ofGradedAlgebra_iff`:
  characterizations of Lie traces on `A^L` and supertraces on associative `ZMod 2`-graded
  `R`-algebras `(A, 𝒜)` by `T (x * y) = koszulSign i j • T (y * x)` on homogeneous elements.
- `Papers.arxiv_2302_11857.tensorTotalGrading`,
  `Papers.arxiv_2302_11857.instDecompositionTensorTotalGrading`,
  `Papers.arxiv_2302_11857.instGradedAlgebraTensorTotalGrading`:
  total `ZMod 2`-parity grading on the ordinary tensor product `A ⊗[R] B`.
- `Papers.arxiv_2302_11857.SuperTensor`,
  `Papers.arxiv_2302_11857.superTensorGrading`,
  `Papers.arxiv_2302_11857.instDecompositionSuperTensorGrading`,
  `Papers.arxiv_2302_11857.instGradedAlgebraSuperTensorGrading`:
  the Koszul-signed super tensor product `A \widehat{\otimes}_R B` of two associative
  `ZMod 2`-graded `R`-algebras `(A, 𝒜)` and `(B, ℬ)`, equipped with `Ring`, `Algebra R`, and
  `GradedAlgebra (superTensorGrading 𝒜 ℬ)`.
- `Papers.arxiv_2302_11857.derivedSubmodule_superTensor_eq_top_of_left`,
  `Papers.arxiv_2302_11857.no_nonzero_supertrace_superTensor_of_left`,
  `Papers.arxiv_2302_11857.no_nonzero_supertrace_superTensor_of_field`,
  `Papers.arxiv_2302_11857.derivedSeries_one_tensorProduct_eq_top_of_left`,
  `Papers.arxiv_2302_11857.no_nonzero_lieTrace_tensorProduct_of_field`:
  General Fact 1 (`\label{GF}` item 1) in both the Koszul-signed superalgebra setting and the
  ungraded associative algebra setting.
- `Papers.arxiv_2302_11857.supertraceTensor`,
  `Papers.arxiv_2302_11857.isSupertrace_supertraceTensor`,
  `Papers.arxiv_2302_11857.isEvenSupertrace_supertraceTensor`,
  `Papers.arxiv_2302_11857.isEvenSupertrace_supertraceTensor_of_odd_odd`,
  `Papers.arxiv_2302_11857.isOddSupertrace_supertraceTensor_of_even_odd`,
  `Papers.arxiv_2302_11857.isOddSupertrace_supertraceTensor_of_odd_even`,
  `Papers.arxiv_2302_11857.untwistedTraceTensor`,
  `Papers.arxiv_2302_11857.isLieTrace_untwistedTraceTensor`,
  `Papers.arxiv_2302_11857.isEvenSupertrace_untwistedTensor`:
  General Fact 2 (`\label{GF}` item 2) for arbitrary supertraces and parity-homogeneous
  supertraces on `SuperTensor 𝒜 ℬ`, Lie traces on `A ⊗[R] B`, and even supertraces on
  `(A ⊗[R] B, tensorTotalGrading 𝒜 ℬ)`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Subsection 5.1 (`\label{GF}`, lines 325–334).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

@[expose] public section

open scoped TensorProduct
open Superalgebra LieSuperalgebra

/-! ### Characterizations of traces and supertraces on associative (super)algebras -/

section GradedAlgebraSupertrace

attribute [local instance] assocLieRing assocLieAlgebra LieSuperalgebra.ofGradedAlgebra

/-- On the commutator Lie algebra `A^L` of an associative `R`-algebra `A`, an `R`-linear
functional `T : A →ₗ[R] R` is a Lie trace if and only if `T (x * y) = T (y * x)` for all
`x, y : A`. -/
theorem isLieTrace_assoc_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : A →ₗ[R] R} :
    IsLieTrace R A T ↔ ∀ x y : A, T (x * y) = T (y * x) := by
  rw [isLieTrace_iff]
  refine ⟨fun h x y ↦ sub_eq_zero.mp ?_, fun h x y ↦ ?_⟩
  · rw [← map_sub, ← Ring.lie_def]
    exact h x y
  · rw [Ring.lie_def, map_sub, h x y, sub_self]

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- On an associative `ZMod 2`-graded `R`-algebra `(A, 𝒜)` equipped with
`LieSuperalgebra.ofGradedAlgebra 𝒜`, `T : A →ₗ[R] R` is a supertrace if and only if
`T (x * y) = koszulSign i j • T (y * x)` for all homogeneous `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
theorem isSupertrace_ofGradedAlgebra_iff {T : A →ₗ[R] R} :
    IsSupertrace 𝒜 T ↔
      ∀ (i j : ZMod 2), ∀ x ∈ 𝒜 i, ∀ y ∈ 𝒜 j, T (x * y) = koszulSign i j • T (y * x) := by
  refine ⟨fun h i j x hx y hy ↦ ?_, fun h x y ↦ ?_⟩
  · have h0 := h x y
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx hy, supercommutator_def,
      map_sub, sub_eq_zero] at h0
    rcases Int.units_eq_one_or (koszulSign i j) with hk | hk <;> simpa [hk] using h0
  · have hhom : ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j →
        T ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket a b) = 0 := fun i j a b ha hb ↦ by
      rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb, supercommutator_def,
        map_sub, sub_eq_zero]
      have hij := h i j a ha b hb
      rcases Int.units_eq_one_or (koszulSign i j) with hk | hk <;> simpa [hk] using hij
    rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
    simp only [map_add, LinearMap.add_apply]
    rw [hhom 0 0 _ _ (proj_mem 𝒜 0 x) (proj_mem 𝒜 0 y),
      hhom 0 1 _ _ (proj_mem 𝒜 0 x) (proj_mem 𝒜 1 y),
      hhom 1 0 _ _ (proj_mem 𝒜 1 x) (proj_mem 𝒜 0 y),
      hhom 1 1 _ _ (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 y)]
    simp

end GradedAlgebraSupertrace

/-! ### Total parity grading on `A ⊗[R] B` -/

section TensorTotalGrading

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)

/-- Total parity grading on `A ⊗[R] B` assigning degree `k : ZMod 2` to the span of pure tensors
`a ⊗ₜ[R] b` with `a ∈ 𝒜 i`, `b ∈ ℬ j`, and `i + j = k`. -/
def tensorTotalGrading (k : ZMod 2) : Submodule R (A ⊗[R] B) :=
  ⨆ (i : ZMod 2) (j : ZMod 2) (_ : i + j = k),
    LinearMap.range (TensorProduct.map (𝒜 i).subtype (ℬ j).subtype)

/-- Definitional unfolding of `tensorTotalGrading 𝒜 ℬ k`. -/
theorem tensorTotalGrading_def (k : ZMod 2) :
    tensorTotalGrading 𝒜 ℬ k =
      ⨆ (i : ZMod 2) (j : ZMod 2) (_ : i + j = k),
        LinearMap.range (TensorProduct.map (𝒜 i).subtype (ℬ j).subtype) := rfl

/-- Pure tensor membership in `tensorTotalGrading 𝒜 ℬ k`. -/
theorem tmul_mem_tensorTotalGrading {i j k : ZMod 2} {a : A} {b : B}
    (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) (h : i + j = k) :
    a ⊗ₜ[R] b ∈ tensorTotalGrading 𝒜 ℬ k := by
  have hmem : a ⊗ₜ[R] b ∈ LinearMap.range (TensorProduct.map (𝒜 i).subtype (ℬ j).subtype) :=
    ⟨⟨a, ha⟩ ⊗ₜ[R] ⟨b, hb⟩, rfl⟩
  exact Submodule.mem_iSup_of_mem i
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem h hmem))

/-- Submodule containment out of `tensorTotalGrading 𝒜 ℬ k` reduces to homogeneous pure
tensors. -/
theorem tensorTotalGrading_le_iff {k : ZMod 2} {S : Submodule R (A ⊗[R] B)} :
    tensorTotalGrading 𝒜 ℬ k ≤ S ↔
      ∀ (i j : ZMod 2), i + j = k → ∀ a ∈ 𝒜 i, ∀ b ∈ ℬ j, a ⊗ₜ[R] b ∈ S := by
  refine ⟨fun h i j hij a ha b hb ↦ h (tmul_mem_tensorTotalGrading 𝒜 ℬ ha hb hij), fun h ↦ ?_⟩
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hij ↦ ?_
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h i j hij x.1 x.2 y.1 y.2
  | add u v hu hv => rw [map_add]; exact add_mem hu hv

private lemma tensorEvenMap_add_tensorOddMap [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] (x : A ⊗[R] B) :
    (TensorProduct.map (proj 𝒜 0) (proj ℬ 0) + TensorProduct.map (proj 𝒜 1) (proj ℬ 1)) x +
      (TensorProduct.map (proj 𝒜 0) (proj ℬ 1) + TensorProduct.map (proj 𝒜 1) (proj ℬ 0)) x =
      x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.add_apply, TensorProduct.map_tmul]
    calc
      (proj 𝒜 0 a ⊗ₜ[R] proj ℬ 0 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ 1 b) +
          (proj 𝒜 0 a ⊗ₜ[R] proj ℬ 1 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ 0 b)
        = (proj 𝒜 0 a + proj 𝒜 1 a) ⊗ₜ[R] (proj ℬ 0 b + proj ℬ 1 b) := by
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      _ = a ⊗ₜ[R] b := by rw [proj_zero_add_proj_one, proj_zero_add_proj_one]
  | add u v hu hv =>
    rw [map_add, map_add, add_add_add_comm, hu, hv]

private lemma tensorEvenMap_of_mem_zero [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    {z : A ⊗[R] B} (hz : z ∈ tensorTotalGrading 𝒜 ℬ 0) :
    (TensorProduct.map (proj 𝒜 0) (proj ℬ 0) + TensorProduct.map (proj 𝒜 1) (proj ℬ 1)) z = z ∧
      (TensorProduct.map (proj 𝒜 0) (proj ℬ 1) +
        TensorProduct.map (proj 𝒜 1) (proj ℬ 0)) z = 0 := by
  let f0 := TensorProduct.map (proj 𝒜 0) (proj ℬ 0) + TensorProduct.map (proj 𝒜 1) (proj ℬ 1)
  let f1 := TensorProduct.map (proj 𝒜 0) (proj ℬ 1) + TensorProduct.map (proj 𝒜 1) (proj ℬ 0)
  have hle_even : tensorTotalGrading 𝒜 ℬ 0 ≤ LinearMap.ker (f0 - LinearMap.id) := by
    rw [tensorTotalGrading_le_iff]
    intro i j hij a ha b hb
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    change proj 𝒜 0 a ⊗ₜ[R] proj ℬ 0 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ 1 b = a ⊗ₜ[R] b
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [proj_of_mem_same 𝒜 ha, proj_of_mem_same ℬ hb,
        proj_of_mem_ne (j := 1) 𝒜 ha (by decide), TensorProduct.zero_tmul, add_zero]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rw [proj_of_mem_same 𝒜 ha, proj_of_mem_same ℬ hb,
        proj_of_mem_ne (j := 0) 𝒜 ha (by decide), TensorProduct.zero_tmul, zero_add]
  have hle_odd : tensorTotalGrading 𝒜 ℬ 0 ≤ LinearMap.ker f1 := by
    rw [tensorTotalGrading_le_iff]
    intro i j hij a ha b hb
    rw [LinearMap.mem_ker]
    change proj 𝒜 0 a ⊗ₜ[R] proj ℬ 1 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ 0 b = 0
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [proj_of_mem_ne (j := 1) ℬ hb (by decide), proj_of_mem_ne (j := 1) 𝒜 ha (by decide),
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rw [proj_of_mem_ne (j := 0) 𝒜 ha (by decide), proj_of_mem_ne (j := 0) ℬ hb (by decide),
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  exact ⟨sub_eq_zero.mp (hle_even hz), hle_odd hz⟩

private lemma tensorOddMap_of_mem_one [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    {z : A ⊗[R] B} (hz : z ∈ tensorTotalGrading 𝒜 ℬ 1) :
    (TensorProduct.map (proj 𝒜 0) (proj ℬ 0) + TensorProduct.map (proj 𝒜 1) (proj ℬ 1)) z = 0 ∧
      (TensorProduct.map (proj 𝒜 0) (proj ℬ 1) +
        TensorProduct.map (proj 𝒜 1) (proj ℬ 0)) z = z := by
  let f0 := TensorProduct.map (proj 𝒜 0) (proj ℬ 0) + TensorProduct.map (proj 𝒜 1) (proj ℬ 1)
  let f1 := TensorProduct.map (proj 𝒜 0) (proj ℬ 1) + TensorProduct.map (proj 𝒜 1) (proj ℬ 0)
  have hle_even : tensorTotalGrading 𝒜 ℬ 1 ≤ LinearMap.ker f0 := by
    rw [tensorTotalGrading_le_iff]
    intro i j hij a ha b hb
    rw [LinearMap.mem_ker]
    change proj 𝒜 0 a ⊗ₜ[R] proj ℬ 0 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ 1 b = 0
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact absurd hij (by decide)
    · rw [proj_of_mem_ne (j := 0) ℬ hb (by decide), proj_of_mem_ne (j := 1) 𝒜 ha (by decide),
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
    · rw [proj_of_mem_ne (j := 0) 𝒜 ha (by decide), proj_of_mem_ne (j := 1) ℬ hb (by decide),
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    · exact absurd hij (by decide)
  have hle_odd : tensorTotalGrading 𝒜 ℬ 1 ≤ LinearMap.ker (f1 - LinearMap.id) := by
    rw [tensorTotalGrading_le_iff]
    intro i j hij a ha b hb
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    change proj 𝒜 0 a ⊗ₜ[R] proj ℬ 1 b + proj 𝒜 1 a ⊗ₜ[R] proj ℬ 0 b = a ⊗ₜ[R] b
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact absurd hij (by decide)
    · rw [proj_of_mem_same 𝒜 ha, proj_of_mem_same ℬ hb,
        proj_of_mem_ne (j := 1) 𝒜 ha (by decide), TensorProduct.zero_tmul, add_zero]
    · rw [proj_of_mem_same 𝒜 ha, proj_of_mem_same ℬ hb,
        proj_of_mem_ne (j := 0) 𝒜 ha (by decide), TensorProduct.zero_tmul, zero_add]
    · exact absurd hij (by decide)
  exact ⟨hle_even hz, sub_eq_zero.mp (hle_odd hz)⟩

/-- Computable internal `ZMod 2`-decomposition on `A ⊗[R] B` along `tensorTotalGrading 𝒜 ℬ`. -/
instance instDecompositionTensorTotalGrading [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] : DirectSum.Decomposition (tensorTotalGrading 𝒜 ℬ) :=
  let f0 : A ⊗[R] B →ₗ[R] A ⊗[R] B :=
    TensorProduct.map (proj 𝒜 0) (proj ℬ 0) + TensorProduct.map (proj 𝒜 1) (proj ℬ 1)
  let f1 : A ⊗[R] B →ₗ[R] A ⊗[R] B :=
    TensorProduct.map (proj 𝒜 0) (proj ℬ 1) + TensorProduct.map (proj 𝒜 1) (proj ℬ 0)
  let p0 : A ⊗[R] B →ₗ[R] ↥(tensorTotalGrading 𝒜 ℬ 0) :=
    f0.codRestrict (tensorTotalGrading 𝒜 ℬ 0) fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        exact add_mem
          (tmul_mem_tensorTotalGrading 𝒜 ℬ (proj_mem 𝒜 0 a) (proj_mem ℬ 0 b) (by decide))
          (tmul_mem_tensorTotalGrading 𝒜 ℬ (proj_mem 𝒜 1 a) (proj_mem ℬ 1 b) (by decide))
      | add _ _ hu hv => rw [map_add]; exact add_mem hu hv
  let p1 : A ⊗[R] B →ₗ[R] ↥(tensorTotalGrading 𝒜 ℬ 1) :=
    f1.codRestrict (tensorTotalGrading 𝒜 ℬ 1) fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        exact add_mem
          (tmul_mem_tensorTotalGrading 𝒜 ℬ (proj_mem 𝒜 0 a) (proj_mem ℬ 1 b) (by decide))
          (tmul_mem_tensorTotalGrading 𝒜 ℬ (proj_mem 𝒜 1 a) (proj_mem ℬ 0 b) (by decide))
      | add _ _ hu hv => rw [map_add]; exact add_mem hu hv
  DirectSum.Decomposition.ofLinearMap (tensorTotalGrading 𝒜 ℬ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(tensorTotalGrading 𝒜 ℬ i)) 0).comp p0 +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(tensorTotalGrading 𝒜 ℬ i)) 1).comp p1)
    (LinearMap.ext fun x ↦ by
      simp only [p0, p1, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      exact tensorEvenMap_add_tensorOddMap 𝒜 ℬ x)
    (DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one k with rfl | rfl
      · rcases tensorEvenMap_of_mem_zero 𝒜 ℬ y.2 with ⟨he, ho⟩
        have h0 : p0 (y : A ⊗[R] B) = y := Subtype.ext he
        have h1 : p1 (y : A ⊗[R] B) = 0 := Subtype.ext ho
        rw [h0, h1, map_zero, add_zero]
      · rcases tensorOddMap_of_mem_one 𝒜 ℬ y.2 with ⟨he, ho⟩
        have h0 : p0 (y : A ⊗[R] B) = 0 := Subtype.ext he
        have h1 : p1 (y : A ⊗[R] B) = y := Subtype.ext ho
        rw [h0, h1, map_zero, zero_add])

end TensorTotalGrading

section TensorTotalGradedAlgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
variable (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]

/-- On the ordinary tensor product `A ⊗[R] B`, `tensorTotalGrading 𝒜 ℬ` makes `A ⊗[R] B` a
`ZMod 2`-graded `R`-algebra. -/
instance instGradedAlgebraTensorTotalGrading : GradedAlgebra (tensorTotalGrading 𝒜 ℬ) :=
  { instDecompositionTensorTotalGrading 𝒜 ℬ with
    one_mem := tmul_mem_tensorTotalGrading 𝒜 ℬ
      (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded ℬ) (add_zero 0)
    mul_mem := fun {p q x y} hx hy ↦ by
      let S₁ : Submodule R (A ⊗[R] B) :=
        { carrier := {u | u * y ∈ tensorTotalGrading 𝒜 ℬ (p + q)}
          zero_mem' := by simp
          add_mem' := fun {u₁ u₂} ha hb ↦ by
            change (u₁ + u₂) * y ∈ tensorTotalGrading 𝒜 ℬ (p + q)
            rw [add_mul]; exact add_mem ha hb
          smul_mem' := fun r {u} ha ↦ by
            change (r • u) * y ∈ tensorTotalGrading 𝒜 ℬ (p + q)
            rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha }
      have hle₁ : tensorTotalGrading 𝒜 ℬ p ≤ S₁ := by
        rw [tensorTotalGrading_le_iff]
        intro i₁ i₂ hi a₁ ha₁ b₁ hb₁
        change (a₁ ⊗ₜ[R] b₁) * y ∈ tensorTotalGrading 𝒜 ℬ (p + q)
        let S₂ : Submodule R (A ⊗[R] B) :=
          { carrier := {v | (a₁ ⊗ₜ[R] b₁) * v ∈ tensorTotalGrading 𝒜 ℬ (p + q)}
            zero_mem' := by simp
            add_mem' := fun {v₁ v₂} ha hb ↦ by
              change (a₁ ⊗ₜ[R] b₁) * (v₁ + v₂) ∈ tensorTotalGrading 𝒜 ℬ (p + q)
              rw [mul_add]; exact add_mem ha hb
            smul_mem' := fun r {v} ha ↦ by
              change (a₁ ⊗ₜ[R] b₁) * (r • v) ∈ tensorTotalGrading 𝒜 ℬ (p + q)
              rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha }
        have hle₂ : tensorTotalGrading 𝒜 ℬ q ≤ S₂ := by
          rw [tensorTotalGrading_le_iff]
          intro j₁ j₂ hj a₂ ha₂ b₂ hb₂
          change (a₁ ⊗ₜ[R] b₁) * (a₂ ⊗ₜ[R] b₂) ∈ tensorTotalGrading 𝒜 ℬ (p + q)
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          refine tmul_mem_tensorTotalGrading 𝒜 ℬ (SetLike.mul_mem_graded ha₁ ha₂)
            (SetLike.mul_mem_graded hb₁ hb₂) ?_
          calc
            (i₁ + j₁) + (i₂ + j₂) = (i₁ + i₂) + (j₁ + j₂) := by abel
            _ = p + q := by rw [hi, hj]
        exact hle₂ hy
      exact hle₁ hx }

end TensorTotalGradedAlgebra

/-! ### Koszul-signed super tensor product `SuperTensor 𝒜 ℬ` -/

section SuperTensorDef

/-- Wrapper around `A ⊗[R] B` carrying the Koszul-signed superalgebra multiplication
`(a₁ ⊗ b₁) * (a₂ ⊗ b₂) = (-1)^{p(b₁) p(a₂)} (a₁ a₂) ⊗ (b₁ b₂)` without colliding with
Mathlib's untwisted `Algebra.TensorProduct`. -/
@[ext]
structure SuperTensor {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B) where
  /-- The underlying tensor in `A ⊗[R] B`. -/
  toTensor : A ⊗[R] B

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)

namespace SuperTensor

/-- Construct an element of `SuperTensor 𝒜 ℬ` from `x : A ⊗[R] B`. -/
def ofTensor (x : A ⊗[R] B) : SuperTensor 𝒜 ℬ := ⟨x⟩

/-- Pure tensor `a ⊗ b` in `SuperTensor 𝒜 ℬ`. -/
def tmul (a : A) (b : B) : SuperTensor 𝒜 ℬ := ⟨a ⊗ₜ[R] b⟩

@[simp] theorem toTensor_ofTensor (x : A ⊗[R] B) : (ofTensor 𝒜 ℬ x).toTensor = x := rfl
@[simp] theorem ofTensor_toTensor (x : SuperTensor 𝒜 ℬ) : ofTensor 𝒜 ℬ x.toTensor = x := rfl
@[simp] theorem toTensor_tmul (a : A) (b : B) : (tmul 𝒜 ℬ a b).toTensor = a ⊗ₜ[R] b := rfl

instance instAddCommGroup : AddCommGroup (SuperTensor 𝒜 ℬ) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  add_assoc _ _ _ := SuperTensor.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := SuperTensor.ext (zero_add _)
  add_zero _ := SuperTensor.ext (add_zero _)
  nsmul n x := ⟨n • x.toTensor⟩
  nsmul_zero _ := SuperTensor.ext (zero_nsmul _)
  nsmul_succ _ _ := SuperTensor.ext (succ_nsmul _ _)
  neg x := ⟨-x.toTensor⟩
  zsmul n x := ⟨n • x.toTensor⟩
  zsmul_zero' _ := SuperTensor.ext (zero_zsmul _)
  zsmul_succ' n x := SuperTensor.ext (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := SuperTensor.ext (SubNegMonoid.zsmul_neg' n x.toTensor)
  neg_add_cancel _ := SuperTensor.ext (neg_add_cancel _)
  add_comm _ _ := SuperTensor.ext (add_comm _ _)

instance instModule : Module R (SuperTensor 𝒜 ℬ) where
  smul r x := ⟨r • x.toTensor⟩
  one_smul _ := SuperTensor.ext (one_smul _ _)
  mul_smul _ _ _ := SuperTensor.ext (mul_smul _ _ _)
  smul_zero _ := SuperTensor.ext (smul_zero _)
  smul_add _ _ _ := SuperTensor.ext (smul_add _ _ _)
  add_smul _ _ _ := SuperTensor.ext (add_smul _ _ _)
  zero_smul _ := SuperTensor.ext (zero_smul _ _)

@[simp] theorem toTensor_zero : (0 : SuperTensor 𝒜 ℬ).toTensor = 0 := rfl
@[simp] theorem toTensor_add (x y : SuperTensor 𝒜 ℬ) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl
@[simp] theorem toTensor_neg (x : SuperTensor 𝒜 ℬ) : (-x).toTensor = -x.toTensor := rfl
@[simp] theorem toTensor_sub (x y : SuperTensor 𝒜 ℬ) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl
@[simp] theorem toTensor_smul (r : R) (x : SuperTensor 𝒜 ℬ) :
    (r • x).toTensor = r • x.toTensor := rfl
@[simp] theorem toTensor_zsmul (n : ℤ) (x : SuperTensor 𝒜 ℬ) :
    (n • x).toTensor = n • x.toTensor := rfl
@[simp] theorem toTensor_units_smul (u : ℤˣ) (x : SuperTensor 𝒜 ℬ) :
    (u • x).toTensor = u • x.toTensor := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

@[simp] theorem ofTensor_zero : ofTensor 𝒜 ℬ (0 : A ⊗[R] B) = 0 := rfl
@[simp] theorem ofTensor_add (x y : A ⊗[R] B) :
    ofTensor 𝒜 ℬ (x + y) = ofTensor 𝒜 ℬ x + ofTensor 𝒜 ℬ y := rfl
@[simp] theorem ofTensor_smul (r : R) (x : A ⊗[R] B) :
    ofTensor 𝒜 ℬ (r • x) = r • ofTensor 𝒜 ℬ x := rfl

@[simp] theorem tmul_zero_left (b : B) : tmul 𝒜 ℬ (0 : A) b = 0 :=
  SuperTensor.ext (TensorProduct.zero_tmul _ _)
@[simp] theorem tmul_zero_right (a : A) : tmul 𝒜 ℬ a (0 : B) = 0 :=
  SuperTensor.ext (TensorProduct.tmul_zero _ _)
@[simp] theorem tmul_add_left (a₁ a₂ : A) (b : B) :
    tmul 𝒜 ℬ (a₁ + a₂) b = tmul 𝒜 ℬ a₁ b + tmul 𝒜 ℬ a₂ b :=
  SuperTensor.ext (TensorProduct.add_tmul _ _ _)
@[simp] theorem tmul_add_right (a : A) (b₁ b₂ : B) :
    tmul 𝒜 ℬ a (b₁ + b₂) = tmul 𝒜 ℬ a b₁ + tmul 𝒜 ℬ a b₂ :=
  SuperTensor.ext (TensorProduct.tmul_add _ _ _)
@[simp] theorem tmul_smul_left (r : R) (a : A) (b : B) :
    tmul 𝒜 ℬ (r • a) b = r • tmul 𝒜 ℬ a b :=
  SuperTensor.ext (TensorProduct.smul_tmul' _ _ _)
@[simp] theorem tmul_smul_right (r : R) (a : A) (b : B) :
    tmul 𝒜 ℬ a (r • b) = r • tmul 𝒜 ℬ a b :=
  SuperTensor.ext (TensorProduct.tmul_smul _ _ _)

/-- Canonical `R`-linear isomorphism `SuperTensor 𝒜 ℬ ≃ₗ[R] A ⊗[R] B`. -/
def linearEquiv : SuperTensor 𝒜 ℬ ≃ₗ[R] A ⊗[R] B where
  toFun := toTensor
  invFun := ofTensor 𝒜 ℬ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Induction principle on `SuperTensor 𝒜 ℬ` reducing to pure tensors `tmul 𝒜 ℬ a b`. -/
theorem inductionOn {motive : SuperTensor 𝒜 ℬ → Prop} (x : SuperTensor 𝒜 ℬ)
    (tmul : ∀ (a : A) (b : B), motive (tmul 𝒜 ℬ a b))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact tmul a b
  | add t₁ t₂ h₁ h₂ => exact add ⟨t₁⟩ ⟨t₂⟩ h₁ h₂

end SuperTensor

/-- Total parity grading on `SuperTensor 𝒜 ℬ` pulled back from `tensorTotalGrading 𝒜 ℬ`. -/
def superTensorGrading (k : ZMod 2) : Submodule R (SuperTensor 𝒜 ℬ) :=
  Superalgebra.comapGrading (tensorTotalGrading 𝒜 ℬ) (SuperTensor.linearEquiv 𝒜 ℬ) k

@[simp] theorem mem_superTensorGrading_iff {k : ZMod 2} {x : SuperTensor 𝒜 ℬ} :
    x ∈ superTensorGrading 𝒜 ℬ k ↔ x.toTensor ∈ tensorTotalGrading 𝒜 ℬ k := Iff.rfl

theorem tmul_mem_superTensorGrading {i j k : ZMod 2} {a : A} {b : B}
    (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) (h : i + j = k) :
    SuperTensor.tmul 𝒜 ℬ a b ∈ superTensorGrading 𝒜 ℬ k :=
  tmul_mem_tensorTotalGrading 𝒜 ℬ ha hb h

/-- Computable internal `ZMod 2`-decomposition on `SuperTensor 𝒜 ℬ` along
`superTensorGrading 𝒜 ℬ`. -/
instance instDecompositionSuperTensorGrading [DirectSum.Decomposition 𝒜]
    [DirectSum.Decomposition ℬ] : DirectSum.Decomposition (superTensorGrading 𝒜 ℬ) :=
  Superalgebra.instDecompositionComapGrading (tensorTotalGrading 𝒜 ℬ)
    (SuperTensor.linearEquiv 𝒜 ℬ)

end SuperTensorDef

section SuperTensorOne

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)

instance instOneSuperTensor : One (SuperTensor 𝒜 ℬ) where
  one := SuperTensor.tmul 𝒜 ℬ 1 1

theorem SuperTensor.one_def : (1 : SuperTensor 𝒜 ℬ) = SuperTensor.tmul 𝒜 ℬ 1 1 := rfl

@[simp] theorem SuperTensor.toTensor_one : (1 : SuperTensor 𝒜 ℬ).toTensor = 1 := rfl

end SuperTensorOne

section SuperTensorRing

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
variable (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]

/-- Koszul-signed bilinear multiplication map on `SuperTensor 𝒜 ℬ`:
`(a₁ ⊗ b₁) * (a₂ ⊗ b₂) = (a₁ ⊗ b₁₀)(a₂ ⊗ b₂) + (a₁ ⊗ b₁₁)(parityInvolution 𝒜 a₂ ⊗ b₂)`. -/
def superTensorMulBilinear :
    SuperTensor 𝒜 ℬ →ₗ[R] SuperTensor 𝒜 ℬ →ₗ[R] SuperTensor 𝒜 ℬ :=
  let m := LinearMap.mul R (A ⊗[R] B)
  let p0 := TensorProduct.map (LinearMap.id : A →ₗ[R] A) (proj ℬ 0)
  let p1 := TensorProduct.map (LinearMap.id : A →ₗ[R] A) (proj ℬ 1)
  let tw := TensorProduct.map (parityInvolution 𝒜) (LinearMap.id : B →ₗ[R] B)
  let raw : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
    m.comp p0 + ((m.comp p1).flip.comp tw).flip
  LinearMap.mk₂ R
    (fun x y ↦ SuperTensor.ofTensor 𝒜 ℬ (raw x.toTensor y.toTensor))
    (fun _ _ _ ↦ SuperTensor.ext (by simp))
    (fun _ _ _ ↦ SuperTensor.ext (by simp))
    (fun _ _ _ ↦ SuperTensor.ext (by simp))
    (fun _ _ _ ↦ SuperTensor.ext (by simp))

private lemma superTensorMulBilinear_tmul_of_mem {i₂ j₁ : ZMod 2} {a₁ a₂ : A} {b₁ b₂ : B}
    (hb₁ : b₁ ∈ ℬ i₂) (ha₂ : a₂ ∈ 𝒜 j₁) :
    superTensorMulBilinear 𝒜 ℬ (SuperTensor.tmul 𝒜 ℬ a₁ b₁) (SuperTensor.tmul 𝒜 ℬ a₂ b₂) =
      koszulSign i₂ j₁ • SuperTensor.tmul 𝒜 ℬ (a₁ * a₂) (b₁ * b₂) := by
  apply SuperTensor.ext
  change (a₁ ⊗ₜ[R] proj ℬ 0 b₁) * (a₂ ⊗ₜ[R] b₂) +
      (a₁ ⊗ₜ[R] proj ℬ 1 b₁) * (parityInvolution 𝒜 a₂ ⊗ₜ[R] b₂) =
    koszulSign i₂ j₁ • ((a₁ * a₂) ⊗ₜ[R] (b₁ * b₂))
  rcases eq_zero_or_eq_one i₂ with rfl | rfl <;> rcases eq_zero_or_eq_one j₁ with rfl | rfl
  · rw [proj_of_mem_same ℬ hb₁, proj_of_mem_ne (j := 1) ℬ hb₁ (by decide),
      TensorProduct.tmul_zero, zero_mul, add_zero, Algebra.TensorProduct.tmul_mul_tmul,
      koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_same ℬ hb₁, proj_of_mem_ne (j := 1) ℬ hb₁ (by decide),
      TensorProduct.tmul_zero, zero_mul, add_zero, Algebra.TensorProduct.tmul_mul_tmul,
      koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne (j := 0) ℬ hb₁ (by decide), proj_of_mem_same ℬ hb₁,
      TensorProduct.tmul_zero, zero_mul, zero_add, parityInvolution_of_mem_zero 𝒜 ha₂,
      Algebra.TensorProduct.tmul_mul_tmul, koszulSign_zero_right, one_smul]
  · rw [proj_of_mem_ne (j := 0) ℬ hb₁ (by decide), proj_of_mem_same ℬ hb₁,
      TensorProduct.tmul_zero, zero_mul, zero_add, parityInvolution_of_mem_one 𝒜 ha₂,
      Algebra.TensorProduct.tmul_mul_tmul, koszulSign_one_one, Units.neg_smul, one_smul,
      mul_neg, TensorProduct.neg_tmul]

instance instMulSuperTensor : Mul (SuperTensor 𝒜 ℬ) where
  mul x y := superTensorMulBilinear 𝒜 ℬ x y

/-- Multiplication formula on homogeneous pure tensors in `SuperTensor 𝒜 ℬ`. -/
theorem SuperTensor.tmul_mul_tmul_of_mem {i₂ j₁ : ZMod 2} {a₁ a₂ : A} {b₁ b₂ : B}
    (hb₁ : b₁ ∈ ℬ i₂) (ha₂ : a₂ ∈ 𝒜 j₁) :
    SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.tmul 𝒜 ℬ a₂ b₂ =
      koszulSign i₂ j₁ • SuperTensor.tmul 𝒜 ℬ (a₁ * a₂) (b₁ * b₂) :=
  superTensorMulBilinear_tmul_of_mem 𝒜 ℬ hb₁ ha₂

/-- Koszul-signed associative ring structure on `SuperTensor 𝒜 ℬ`. -/
instance instRingSuperTensor : Ring (SuperTensor 𝒜 ℬ) :=
  let hleft (x y z : SuperTensor 𝒜 ℬ) : x * (y + z) = x * y + x * z :=
    map_add (superTensorMulBilinear 𝒜 ℬ x) y z
  let hright (x y z : SuperTensor 𝒜 ℬ) : (x + y) * z = x * z + y * z :=
    LinearMap.congr_fun (map_add (superTensorMulBilinear 𝒜 ℬ) x y) z
  { SuperTensor.instAddCommGroup 𝒜 ℬ, instOneSuperTensor 𝒜 ℬ, instMulSuperTensor 𝒜 ℬ with
    left_distrib := hleft
    right_distrib := hright
    zero_mul := fun x ↦ LinearMap.congr_fun (map_zero (superTensorMulBilinear 𝒜 ℬ)) x
    mul_zero := fun x ↦ map_zero (superTensorMulBilinear 𝒜 ℬ x)
    one_mul := fun x ↦ by
      induction x using SuperTensor.inductionOn with
      | tmul a b =>
        rw [SuperTensor.one_def, ← proj_zero_add_proj_one 𝒜 a, SuperTensor.tmul_add_left, hleft]
        congr 1 <;>
        · rw [SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ (SetLike.one_mem_graded ℬ) (proj_mem 𝒜 _ a),
            koszulSign_zero_left, one_smul, one_mul, one_mul]
      | add x y hx hy => rw [hleft, hx, hy]
    mul_one := fun x ↦ by
      induction x using SuperTensor.inductionOn with
      | tmul a b =>
        rw [SuperTensor.one_def, ← proj_zero_add_proj_one ℬ b, SuperTensor.tmul_add_right, hright]
        congr 1 <;>
        · rw [SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ (proj_mem ℬ _ b) (SetLike.one_mem_graded 𝒜),
            koszulSign_zero_right, one_smul, mul_one, mul_one]
      | add x y hx hy => rw [hright, hx, hy]
    mul_assoc := fun x y z ↦ by
      change superTensorMulBilinear 𝒜 ℬ (superTensorMulBilinear 𝒜 ℬ x y) z =
        superTensorMulBilinear 𝒜 ℬ x (superTensorMulBilinear 𝒜 ℬ y z)
      have hhom : ∀ (i₁ i₂ j₁ j₂ k₁ k₂ : ZMod 2) (a₁ a₂ a₃ : A) (b₁ b₂ b₃ : B),
          a₁ ∈ 𝒜 i₁ → b₁ ∈ ℬ i₂ → a₂ ∈ 𝒜 j₁ → b₂ ∈ ℬ j₂ → a₃ ∈ 𝒜 k₁ → b₃ ∈ ℬ k₂ →
          superTensorMulBilinear 𝒜 ℬ
              (superTensorMulBilinear 𝒜 ℬ
                (SuperTensor.tmul 𝒜 ℬ a₁ b₁) (SuperTensor.tmul 𝒜 ℬ a₂ b₂))
              (SuperTensor.tmul 𝒜 ℬ a₃ b₃) =
            superTensorMulBilinear 𝒜 ℬ (SuperTensor.tmul 𝒜 ℬ a₁ b₁)
              (superTensorMulBilinear 𝒜 ℬ (SuperTensor.tmul 𝒜 ℬ a₂ b₂)
                (SuperTensor.tmul 𝒜 ℬ a₃ b₃)) := by
        intro i₁ i₂ j₁ j₂ k₁ k₂ a₁ a₂ a₃ b₁ b₂ b₃ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
        rw [superTensorMulBilinear_tmul_of_mem 𝒜 ℬ hb₁ ha₂,
          superTensorMulBilinear_tmul_of_mem 𝒜 ℬ hb₂ ha₃,
          Units.smul_def, Units.smul_def,
          map_zsmul, LinearMap.smul_apply, map_zsmul,
          superTensorMulBilinear_tmul_of_mem 𝒜 ℬ (SetLike.mul_mem_graded hb₁ hb₂) ha₃,
          superTensorMulBilinear_tmul_of_mem 𝒜 ℬ hb₁ (SetLike.mul_mem_graded ha₂ ha₃),
          Units.smul_def, Units.smul_def,
          smul_smul, smul_smul, mul_assoc, mul_assoc, ← Units.val_mul, ← Units.val_mul,
          koszulSign_add_left, koszulSign_add_right]
        congr 2
        rw [mul_comm (koszulSign j₂ k₁), ← mul_assoc, mul_right_comm (koszulSign i₂ j₁)]
      induction x using SuperTensor.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
      | tmul a₁ b₁ =>
        induction y using SuperTensor.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
        | tmul a₂ b₂ =>
          induction z using SuperTensor.inductionOn with
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
          | tmul a₃ b₃ =>
            rw [← proj_zero_add_proj_one 𝒜 a₁, ← proj_zero_add_proj_one ℬ b₁,
              ← proj_zero_add_proj_one 𝒜 a₂, ← proj_zero_add_proj_one ℬ b₂,
              ← proj_zero_add_proj_one 𝒜 a₃, ← proj_zero_add_proj_one ℬ b₃]
            simp only [SuperTensor.tmul_add_left, SuperTensor.tmul_add_right, map_add,
              LinearMap.add_apply]
            repeat first
              | refine congrArg₂ (· + ·) ?_ ?_
              | exact hhom _ _ _ _ _ _ _ _ _ _ _ _
                  (proj_mem 𝒜 _ _) (proj_mem ℬ _ _) (proj_mem 𝒜 _ _) (proj_mem ℬ _ _)
                  (proj_mem 𝒜 _ _) (proj_mem ℬ _ _) }

/-- `R`-algebra structure on `SuperTensor 𝒜 ℬ` sending `r : R` to `algebraMap R A r ⊗ 1`. -/
instance instAlgebraSuperTensor : Algebra R (SuperTensor 𝒜 ℬ) :=
  let φ : R →+* SuperTensor 𝒜 ℬ :=
    { toFun := fun r ↦ SuperTensor.tmul 𝒜 ℬ (algebraMap R A r) 1
      map_one' := by rw [map_one]; rfl
      map_mul' := fun r s ↦ by
        have hs : algebraMap R A s ∈ 𝒜 0 := by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ s (SetLike.one_mem_graded 𝒜)
        rw [SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ (SetLike.one_mem_graded ℬ) hs,
          koszulSign_zero_left, one_smul, map_mul, mul_one]
      map_zero' := by rw [map_zero, SuperTensor.tmul_zero_left]
      map_add' := fun r s ↦ by rw [map_add, SuperTensor.tmul_add_left] }
  { SuperTensor.instModule 𝒜 ℬ with
    algebraMap := φ
    commutes' := fun r x ↦ by
      have hr : algebraMap R A r ∈ 𝒜 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (SetLike.one_mem_graded 𝒜)
      induction x using SuperTensor.inductionOn with
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
      | tmul a b =>
        have hcell : ∀ (j₁ i₂ : ZMod 2) (a' : A) (b' : B), a' ∈ 𝒜 j₁ → b' ∈ ℬ i₂ →
            φ r * SuperTensor.tmul 𝒜 ℬ a' b' = SuperTensor.tmul 𝒜 ℬ a' b' * φ r :=
          fun j₁ i₂ a' b' ha' hb' ↦ by
            change SuperTensor.tmul 𝒜 ℬ (algebraMap R A r) 1 * SuperTensor.tmul 𝒜 ℬ a' b' =
              SuperTensor.tmul 𝒜 ℬ a' b' * SuperTensor.tmul 𝒜 ℬ (algebraMap R A r) 1
            rw [SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ (SetLike.one_mem_graded ℬ) ha',
              SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ hb' hr,
              koszulSign_zero_left, koszulSign_zero_right, one_smul, one_smul,
              Algebra.commutes, one_mul, mul_one]
        rw [← proj_zero_add_proj_one 𝒜 a, ← proj_zero_add_proj_one ℬ b,
          SuperTensor.tmul_add_left, SuperTensor.tmul_add_right, SuperTensor.tmul_add_right,
          mul_add, mul_add, mul_add, add_mul, add_mul, add_mul,
          hcell 0 0 _ _ (proj_mem 𝒜 0 a) (proj_mem ℬ 0 b),
          hcell 0 1 _ _ (proj_mem 𝒜 0 a) (proj_mem ℬ 1 b),
          hcell 1 0 _ _ (proj_mem 𝒜 1 a) (proj_mem ℬ 0 b),
          hcell 1 1 _ _ (proj_mem 𝒜 1 a) (proj_mem ℬ 1 b)]
    smul_def' := fun r x ↦ by
      induction x using SuperTensor.inductionOn with
      | add x y hx hy => rw [smul_add, mul_add, hx, hy]
      | tmul a b =>
        have hcell : ∀ (j₁ : ZMod 2) (a' : A), a' ∈ 𝒜 j₁ →
            r • SuperTensor.tmul 𝒜 ℬ a' b = φ r * SuperTensor.tmul 𝒜 ℬ a' b := fun j₁ a' ha' ↦ by
          change r • SuperTensor.tmul 𝒜 ℬ a' b =
            SuperTensor.tmul 𝒜 ℬ (algebraMap R A r) 1 * SuperTensor.tmul 𝒜 ℬ a' b
          rw [SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ (SetLike.one_mem_graded ℬ) ha',
            koszulSign_zero_left, one_smul, ← Algebra.smul_def, one_mul,
            SuperTensor.tmul_smul_left]
        rw [← proj_zero_add_proj_one 𝒜 a, SuperTensor.tmul_add_left, smul_add, mul_add,
          hcell 0 _ (proj_mem 𝒜 0 a), hcell 1 _ (proj_mem 𝒜 1 a)] }

/-- `SuperTensor 𝒜 ℬ` is a `ZMod 2`-graded `R`-algebra along `superTensorGrading 𝒜 ℬ`. -/
instance instGradedAlgebraSuperTensorGrading : GradedAlgebra (superTensorGrading 𝒜 ℬ) :=
  { instDecompositionSuperTensorGrading 𝒜 ℬ with
    one_mem := tmul_mem_superTensorGrading 𝒜 ℬ
      (SetLike.one_mem_graded 𝒜) (SetLike.one_mem_graded ℬ) (add_zero 0)
    mul_mem := fun {p q x y} hx hy ↦ by
      let S₁ : Submodule R (A ⊗[R] B) :=
        { carrier := {u | SuperTensor.ofTensor 𝒜 ℬ u * y ∈ superTensorGrading 𝒜 ℬ (p + q)}
          zero_mem' := by
            change SuperTensor.ofTensor 𝒜 ℬ 0 * y ∈ superTensorGrading 𝒜 ℬ (p + q)
            rw [SuperTensor.ofTensor_zero, zero_mul]
            exact zero_mem _
          add_mem' := fun {u₁ u₂} ha hb ↦ by
            change SuperTensor.ofTensor 𝒜 ℬ (u₁ + u₂) * y ∈ superTensorGrading 𝒜 ℬ (p + q)
            rw [SuperTensor.ofTensor_add, add_mul]
            exact add_mem ha hb
          smul_mem' := fun r {u} ha ↦ by
            change SuperTensor.ofTensor 𝒜 ℬ (r • u) * y ∈ superTensorGrading 𝒜 ℬ (p + q)
            rw [SuperTensor.ofTensor_smul, smul_mul_assoc]
            exact Submodule.smul_mem _ r ha }
      have hle₁ : tensorTotalGrading 𝒜 ℬ p ≤ S₁ := by
        rw [tensorTotalGrading_le_iff]
        intro i₁ i₂ hi a₁ ha₁ b₁ hb₁
        change SuperTensor.tmul 𝒜 ℬ a₁ b₁ * y ∈ superTensorGrading 𝒜 ℬ (p + q)
        let S₂ : Submodule R (A ⊗[R] B) :=
          { carrier := {v | SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ v ∈
                superTensorGrading 𝒜 ℬ (p + q)}
            zero_mem' := by
              change SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ 0 ∈
                superTensorGrading 𝒜 ℬ (p + q)
              rw [SuperTensor.ofTensor_zero, mul_zero]
              exact zero_mem _
            add_mem' := fun {v₁ v₂} ha hb ↦ by
              change SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ (v₁ + v₂) ∈
                superTensorGrading 𝒜 ℬ (p + q)
              rw [SuperTensor.ofTensor_add, mul_add]
              exact add_mem ha hb
            smul_mem' := fun r {v} ha ↦ by
              change SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ (r • v) ∈
                superTensorGrading 𝒜 ℬ (p + q)
              rw [SuperTensor.ofTensor_smul, mul_smul_comm]
              exact Submodule.smul_mem _ r ha }
        have hle₂ : tensorTotalGrading 𝒜 ℬ q ≤ S₂ := by
          rw [tensorTotalGrading_le_iff]
          intro j₁ j₂ hj a₂ ha₂ b₂ hb₂
          change SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.tmul 𝒜 ℬ a₂ b₂ ∈
            superTensorGrading 𝒜 ℬ (p + q)
          rw [SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ hb₁ ha₂]
          have hmem : SuperTensor.tmul 𝒜 ℬ (a₁ * a₂) (b₁ * b₂) ∈
              superTensorGrading 𝒜 ℬ (p + q) := by
            refine tmul_mem_superTensorGrading 𝒜 ℬ (SetLike.mul_mem_graded ha₁ ha₂)
              (SetLike.mul_mem_graded hb₁ hb₂) ?_
            calc
              (i₁ + j₁) + (i₂ + j₂) = (i₁ + i₂) + (j₁ + j₂) := by abel
              _ = p + q := by rw [hi, hj]
          rcases Int.units_eq_one_or (koszulSign i₂ j₁) with hk | hk
          · rwa [hk, one_smul]
          · rw [hk, Units.neg_smul, one_smul]
            exact neg_mem hmem
        exact hle₂ hy
      exact hle₁ hx }

end SuperTensorRing

/-! ### Section 5.1: Two General Facts -/

section UngradedGeneralFacts

attribute [local instance] assocLieRing assocLieAlgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- In the commutator Lie algebra `(A ⊗[R] B)^L`, `⁅a₁ ⊗ₜ 1, a₂ ⊗ₜ b⁆ = ⁅a₁, a₂⁆ ⊗ₜ b`. -/
theorem tensorProduct_lie_tmul_one_left (a₁ a₂ : A) (b : B) :
    ⁅(a₁ ⊗ₜ[R] (1 : B)), (a₂ ⊗ₜ[R] b)⁆ = ⁅a₁, a₂⁆ ⊗ₜ[R] b := by
  rw [Ring.lie_def, Ring.lie_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.sub_tmul]

/-- **General Fact 1 (`\label{GF}` item 1, ungraded Lie algebra derived-ideal form)**: if
`[A^L, A^L] = A`, then `[(A ⊗[R] B)^L, (A ⊗[R] B)^L] = A ⊗[R] B`. -/
theorem derivedSeries_one_tensorProduct_eq_top_of_left
    (htop : LieAlgebra.derivedSeries R A 1 = ⊤) :
    LieAlgebra.derivedSeries R (A ⊗[R] B) 1 = ⊤ := by
  rw [← LieSubmodule.toSubmodule_eq_top, Submodule.eq_top_iff']
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul a b =>
    have ha : a ∈ (LieAlgebra.derivedSeries R A 1 : Submodule R A) := by
      rw [htop]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at ha
    change a ⊗ₜ[R] b ∈ (LieAlgebra.derivedSeries R (A ⊗[R] B) 1 : Submodule R (A ⊗[R] B))
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨a₁, a₂, rfl⟩
      rw [← tensorProduct_lie_tmul_one_left a₁ a₂ b]
      exact Submodule.subset_span ⟨a₁ ⊗ₜ[R] 1, a₂ ⊗ₜ[R] b, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [TensorProduct.add_tmul]; exact add_mem hx hy
    · intro r x _ hx
      have hsmul : (r • x) ⊗ₜ[R] b = r • (x ⊗ₜ[R] b) := TensorProduct.smul_tmul' r x b
      rw [hsmul]
      exact Submodule.smul_mem _ r hx

end UngradedGeneralFacts

section UngradedFieldGeneralFacts

attribute [local instance] assocLieRing assocLieAlgebra

/-- **General Fact 1 (`\label{GF}` item 1, ungraded field form)**: over a field `K`, if the
associative algebra `A` admits no nonzero Lie trace, then `A ⊗[K] B` admits no nonzero Lie trace
for any unital `K`-algebra `B`. -/
theorem no_nonzero_lieTrace_tensorProduct_of_field {K A B : Type*} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (hno : ∀ T₁ : A →ₗ[K] K, IsLieTrace K A T₁ → T₁ = 0) :
    ∀ T : (A ⊗[K] B) →ₗ[K] K, IsLieTrace K (A ⊗[K] B) T → T = 0 := by
  have htop : LieAlgebra.derivedSeries K A 1 = ⊤ := by
    rw [← LieSubmodule.toSubmodule_eq_top]
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : A, v ∉ (LieAlgebra.derivedSeries K A 1 : Submodule K A) := by
      by_contra hall; push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨f, hfv, hf_ker⟩ := Submodule.exists_le_ker_of_notMem hv
    have hf0 := hno f ((isLieTrace_iff_derivedSeries_le K A f).mpr hf_ker)
    rw [hf0, LinearMap.zero_apply] at hfv
    exact hfv rfl
  intro T hT
  have hle := (isLieTrace_iff_derivedSeries_le K (A ⊗[K] B) T).mp hT
  rw [derivedSeries_one_tensorProduct_eq_top_of_left htop] at hle
  exact LinearMap.ker_eq_top.mp (top_le_iff.mp hle)

end UngradedFieldGeneralFacts

section SuperGeneralFacts

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
variable (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]

/-- Key superbracket identity `[a₁ ⊗ 1, a₂ ⊗ b]_s = [a₁, a₂]_s ⊗ b` in `SuperTensor 𝒜 ℬ`
(`main.tex`, Section 5.1 item 1). -/
theorem superTensor_bracket_tmul_one_left (a₁ a₂ : A) (b : B) :
    (LieSuperalgebra.ofGradedAlgebra (superTensorGrading 𝒜 ℬ)).bracket
        (SuperTensor.tmul 𝒜 ℬ a₁ 1) (SuperTensor.tmul 𝒜 ℬ a₂ b) =
      SuperTensor.tmul 𝒜 ℬ ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket a₁ a₂) b := by
  have hhom : ∀ (i₁ j₁ j₂ : ZMod 2) (x₁ x₂ : A) (y : B),
      x₁ ∈ 𝒜 i₁ → x₂ ∈ 𝒜 j₁ → y ∈ ℬ j₂ →
      (LieSuperalgebra.ofGradedAlgebra (superTensorGrading 𝒜 ℬ)).bracket
          (SuperTensor.tmul 𝒜 ℬ x₁ 1) (SuperTensor.tmul 𝒜 ℬ x₂ y) =
        SuperTensor.tmul 𝒜 ℬ ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket x₁ x₂) y := by
    intro i₁ j₁ j₂ x₁ x₂ y hx₁ hx₂ hy
    have h1 : SuperTensor.tmul 𝒜 ℬ x₁ 1 ∈ superTensorGrading 𝒜 ℬ i₁ :=
      tmul_mem_superTensorGrading 𝒜 ℬ hx₁ (SetLike.one_mem_graded ℬ) (add_zero i₁)
    have h2 : SuperTensor.tmul 𝒜 ℬ x₂ y ∈ superTensorGrading 𝒜 ℬ (j₁ + j₂) :=
      tmul_mem_superTensorGrading 𝒜 ℬ hx₂ hy rfl
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ h1 h2,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ hx₁ hx₂,
      supercommutator_def, supercommutator_def,
      SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ (SetLike.one_mem_graded ℬ) hx₂,
      SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ hy hx₁,
      koszulSign_zero_left, one_smul, one_mul, mul_one,
      smul_smul, koszulSign_add_right, koszulSign_comm j₂ i₁,
      mul_assoc (koszulSign i₁ j₁), koszulSign_mul_self, mul_one]
    apply SuperTensor.ext
    rcases Int.units_eq_one_or (koszulSign i₁ j₁) with hk | hk <;>
      simp [hk, TensorProduct.sub_tmul]
  rw [← proj_zero_add_proj_one 𝒜 a₁, ← proj_zero_add_proj_one 𝒜 a₂,
    ← proj_zero_add_proj_one ℬ b]
  simp only [SuperTensor.tmul_add_left, SuperTensor.tmul_add_right, map_add, LinearMap.add_apply]
  repeat first
    | refine congrArg₂ (· + ·) ?_ ?_
    | exact hhom _ _ _ _ _ _ (proj_mem 𝒜 _ _) (proj_mem 𝒜 _ _) (proj_mem ℬ _ _)

/-- **General Fact 1 (`\label{GF}` item 1, derived submodule form)**: if `derivedSubmodule 𝒜 = ⊤`,
then `derivedSubmodule (superTensorGrading 𝒜 ℬ) = ⊤`. -/
theorem derivedSubmodule_superTensor_eq_top_of_left
    (htop : LieSuperalgebra.derivedSubmodule 𝒜 = ⊤) :
    LieSuperalgebra.derivedSubmodule (superTensorGrading 𝒜 ℬ) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  induction z using SuperTensor.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul a b =>
    have ha : a ∈ LieSuperalgebra.derivedSubmodule 𝒜 := htop ▸ trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨a₁, a₂, rfl⟩
      rw [← superTensor_bracket_tmul_one_left 𝒜 ℬ a₁ a₂ b]
      exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
    · simp
    · intro x y _ _ hx hy; rw [SuperTensor.tmul_add_left]; exact add_mem hx hy
    · intro r x _ hx; rw [SuperTensor.tmul_smul_left]; exact Submodule.smul_mem _ r hx

/-- **General Fact 1 (`\label{GF}` item 1, supertrace vanishing over rings)**: if
`derivedSubmodule 𝒜 = ⊤`, then every supertrace on `SuperTensor 𝒜 ℬ` is zero. -/
theorem no_nonzero_supertrace_superTensor_of_left
    (htop : LieSuperalgebra.derivedSubmodule 𝒜 = ⊤)
    (T : SuperTensor 𝒜 ℬ →ₗ[R] R) (hT : IsSupertrace (superTensorGrading 𝒜 ℬ) T) :
    T = 0 := by
  have hle := (isSupertrace_iff_derivedSubmodule_le (superTensorGrading 𝒜 ℬ) T).mp hT
  rw [derivedSubmodule_superTensor_eq_top_of_left 𝒜 ℬ htop, top_le_iff] at hle
  exact LinearMap.ker_eq_top.mp hle

/-- Tensor product functional `(T₁ ⊗ T₂)(a₁ ⊗ a₂) = T₁ a₁ * T₂ a₂` on `SuperTensor 𝒜 ℬ`. -/
def supertraceTensor (T₁ : A →ₗ[R] R) (T₂ : B →ₗ[R] R) : SuperTensor 𝒜 ℬ →ₗ[R] R :=
  (TensorProduct.lift (LinearMap.mk₂ R
    (fun a₁ a₂ ↦ T₁ a₁ * T₂ a₂)
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm]))).comp
    (SuperTensor.linearEquiv 𝒜 ℬ).toLinearMap

@[simp] theorem supertraceTensor_tmul (T₁ : A →ₗ[R] R) (T₂ : B →ₗ[R] R) (a₁ : A) (a₂ : B) :
    supertraceTensor 𝒜 ℬ T₁ T₂ (SuperTensor.tmul 𝒜 ℬ a₁ a₂) = T₁ a₁ * T₂ a₂ := rfl

@[simp] theorem supertraceTensor_one (T₁ : A →ₗ[R] R) (T₂ : B →ₗ[R] R) :
    supertraceTensor 𝒜 ℬ T₁ T₂ 1 = T₁ 1 * T₂ 1 := rfl

/-- **General Fact 2 (`\label{GF}` item 2, arbitrary supertraces)**: the tensor product
`supertraceTensor T₁ T₂` of ANY two supertraces `T₁, T₂` (even, odd, or inhomogeneous) is a
supertrace on `SuperTensor 𝒜 ℬ`. -/
theorem isSupertrace_supertraceTensor {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    (h₁ : IsSupertrace 𝒜 T₁) (h₂ : IsSupertrace ℬ T₂) :
    IsSupertrace (superTensorGrading 𝒜 ℬ) (supertraceTensor 𝒜 ℬ T₁ T₂) := by
  rw [isSupertrace_ofGradedAlgebra_iff (superTensorGrading 𝒜 ℬ)]
  have hhom : ∀ (i₁ i₂ j₁ j₂ : ZMod 2) (a₁ a₂ : A) (b₁ b₂ : B),
      a₁ ∈ 𝒜 i₁ → b₁ ∈ ℬ i₂ → a₂ ∈ 𝒜 j₁ → b₂ ∈ ℬ j₂ →
      supertraceTensor 𝒜 ℬ T₁ T₂ (SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.tmul 𝒜 ℬ a₂ b₂) =
        koszulSign (i₁ + i₂) (j₁ + j₂) •
          supertraceTensor 𝒜 ℬ T₁ T₂
            (SuperTensor.tmul 𝒜 ℬ a₂ b₂ * SuperTensor.tmul 𝒜 ℬ a₁ b₁) := by
    intro i₁ i₂ j₁ j₂ a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂
    rw [SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ hb₁ ha₂,
      SuperTensor.tmul_mul_tmul_of_mem 𝒜 ℬ hb₂ ha₁]
    simp only [Units.smul_def, map_zsmul, supertraceTensor_tmul]
    rw [(isSupertrace_ofGradedAlgebra_iff 𝒜).mp h₁ i₁ j₁ a₁ ha₁ a₂ ha₂,
      (isSupertrace_ofGradedAlgebra_iff ℬ).mp h₂ i₂ j₂ b₁ hb₁ b₂ hb₂]
    simp only [Units.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rcases eq_zero_or_eq_one i₁ with rfl | rfl <;>
      rcases eq_zero_or_eq_one i₂ with rfl | rfl <;>
      rcases eq_zero_or_eq_one j₁ with rfl | rfl <;>
      rcases eq_zero_or_eq_one j₂ with rfl | rfl <;> decide
  intro p q x hx y hy
  let S₁ : Submodule R (A ⊗[R] B) :=
    { carrier := {u | supertraceTensor 𝒜 ℬ T₁ T₂ (SuperTensor.ofTensor 𝒜 ℬ u * y) =
          koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂ (y * SuperTensor.ofTensor 𝒜 ℬ u)}
      zero_mem' := by
        change supertraceTensor 𝒜 ℬ T₁ T₂ (SuperTensor.ofTensor 𝒜 ℬ 0 * y) =
          koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂ (y * SuperTensor.ofTensor 𝒜 ℬ 0)
        simp
      add_mem' := fun {u₁ u₂} ha hb ↦ by
        change supertraceTensor 𝒜 ℬ T₁ T₂ (SuperTensor.ofTensor 𝒜 ℬ (u₁ + u₂) * y) =
          koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂ (y * SuperTensor.ofTensor 𝒜 ℬ (u₁ + u₂))
        simp only [SuperTensor.ofTensor_add, add_mul, mul_add, map_add, smul_add]
        rw [ha, hb]
      smul_mem' := fun r {u} ha ↦ by
        change supertraceTensor 𝒜 ℬ T₁ T₂ (SuperTensor.ofTensor 𝒜 ℬ (r • u) * y) =
          koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂ (y * SuperTensor.ofTensor 𝒜 ℬ (r • u))
        simp only [SuperTensor.ofTensor_smul, smul_mul_assoc, mul_smul_comm, map_smul,
          smul_comm (koszulSign p q) r]
        rw [ha] }
  have hle₁ : tensorTotalGrading 𝒜 ℬ p ≤ S₁ := by
    rw [tensorTotalGrading_le_iff]
    intro i₁ i₂ hi a₁ ha₁ b₁ hb₁
    change supertraceTensor 𝒜 ℬ T₁ T₂ (SuperTensor.tmul 𝒜 ℬ a₁ b₁ * y) =
      koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂ (y * SuperTensor.tmul 𝒜 ℬ a₁ b₁)
    let S₂ : Submodule R (A ⊗[R] B) :=
      { carrier := {v | supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ v) =
            koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.ofTensor 𝒜 ℬ v * SuperTensor.tmul 𝒜 ℬ a₁ b₁)}
        zero_mem' := by
          change supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ 0) =
            koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.ofTensor 𝒜 ℬ 0 * SuperTensor.tmul 𝒜 ℬ a₁ b₁)
          simp
        add_mem' := fun {v₁ v₂} ha hb ↦ by
          change supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ (v₁ + v₂)) =
            koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.ofTensor 𝒜 ℬ (v₁ + v₂) * SuperTensor.tmul 𝒜 ℬ a₁ b₁)
          simp only [SuperTensor.ofTensor_add, mul_add, add_mul, map_add, smul_add]
          rw [ha, hb]
        smul_mem' := fun r {v} ha ↦ by
          change supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.tmul 𝒜 ℬ a₁ b₁ * SuperTensor.ofTensor 𝒜 ℬ (r • v)) =
            koszulSign p q • supertraceTensor 𝒜 ℬ T₁ T₂
              (SuperTensor.ofTensor 𝒜 ℬ (r • v) * SuperTensor.tmul 𝒜 ℬ a₁ b₁)
          simp only [SuperTensor.ofTensor_smul, mul_smul_comm, smul_mul_assoc, map_smul,
            smul_comm (koszulSign p q) r]
          rw [ha] }
    have hle₂ : tensorTotalGrading 𝒜 ℬ q ≤ S₂ := by
      rw [tensorTotalGrading_le_iff]
      intro j₁ j₂ hj a₂ ha₂ b₂ hb₂
      subst hi hj
      exact hhom i₁ i₂ j₁ j₂ a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂
    exact hle₂ hy
  exact hle₁ hx

private lemma supertraceTensor_eq_zero_of_mem {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    {k : ZMod 2}
    (hk : ∀ (i j : ZMod 2), i + j = k → ∀ a ∈ 𝒜 i, ∀ b ∈ ℬ j, T₁ a * T₂ b = 0)
    {x : SuperTensor 𝒜 ℬ} (hx : x ∈ superTensorGrading 𝒜 ℬ k) :
    supertraceTensor 𝒜 ℬ T₁ T₂ x = 0 := by
  let K := LinearMap.ker
    ((supertraceTensor 𝒜 ℬ T₁ T₂).comp (SuperTensor.linearEquiv 𝒜 ℬ).symm.toLinearMap)
  have hle : tensorTotalGrading 𝒜 ℬ k ≤ K := by
    rw [tensorTotalGrading_le_iff]
    intro i j hij a ha b hb
    exact hk i j hij a ha b hb
  exact hle hx

/-- **General Fact 2 (`\label{GF}` item 2, even ⊗ even = even)**: the tensor product
`supertraceTensor T₁ T₂` of two even supertraces is an even supertrace on `SuperTensor 𝒜 ℬ`. -/
theorem isEvenSupertrace_supertraceTensor {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    (h₁ : IsEvenSupertrace 𝒜 T₁) (h₂ : IsEvenSupertrace ℬ T₂) :
    IsEvenSupertrace (superTensorGrading 𝒜 ℬ) (supertraceTensor 𝒜 ℬ T₁ T₂) :=
  ⟨isSupertrace_supertraceTensor 𝒜 ℬ h₁.1 h₂.1, fun _ hx ↦
    supertraceTensor_eq_zero_of_mem 𝒜 ℬ (fun i j hij a ha b hb ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · exact absurd hij (by decide)
      · rw [h₂.2 b hb, mul_zero]
      · rw [h₁.2 a ha, zero_mul]
      · exact absurd hij (by decide)) hx⟩

/-- **General Fact 2 (`\label{GF}` item 2, odd ⊗ odd = even)**: the tensor product
`supertraceTensor T₁ T₂` of two odd supertraces is an even supertrace on `SuperTensor 𝒜 ℬ`. -/
theorem isEvenSupertrace_supertraceTensor_of_odd_odd {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    (h₁ : IsOddSupertrace 𝒜 T₁) (h₂ : IsOddSupertrace ℬ T₂) :
    IsEvenSupertrace (superTensorGrading 𝒜 ℬ) (supertraceTensor 𝒜 ℬ T₁ T₂) :=
  ⟨isSupertrace_supertraceTensor 𝒜 ℬ h₁.1 h₂.1, fun _ hx ↦
    supertraceTensor_eq_zero_of_mem 𝒜 ℬ (fun i j hij a ha b hb ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · exact absurd hij (by decide)
      · rw [h₁.2 a ha, zero_mul]
      · rw [h₂.2 b hb, mul_zero]
      · exact absurd hij (by decide)) hx⟩

/-- **General Fact 2 (`\label{GF}` item 2, even ⊗ odd = odd)**: the tensor product
`supertraceTensor T₁ T₂` of an even supertrace and an odd supertrace is an odd supertrace on
`SuperTensor 𝒜 ℬ`. -/
theorem isOddSupertrace_supertraceTensor_of_even_odd {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    (h₁ : IsEvenSupertrace 𝒜 T₁) (h₂ : IsOddSupertrace ℬ T₂) :
    IsOddSupertrace (superTensorGrading 𝒜 ℬ) (supertraceTensor 𝒜 ℬ T₁ T₂) :=
  ⟨isSupertrace_supertraceTensor 𝒜 ℬ h₁.1 h₂.1, fun _ hx ↦
    supertraceTensor_eq_zero_of_mem 𝒜 ℬ (fun i j hij a ha b hb ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [h₂.2 b hb, mul_zero]
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · rw [h₁.2 a ha, zero_mul]) hx⟩

/-- **General Fact 2 (`\label{GF}` item 2, odd ⊗ even = odd)**: the tensor product
`supertraceTensor T₁ T₂` of an odd supertrace and an even supertrace is an odd supertrace on
`SuperTensor 𝒜 ℬ`. -/
theorem isOddSupertrace_supertraceTensor_of_odd_even {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    (h₁ : IsOddSupertrace 𝒜 T₁) (h₂ : IsEvenSupertrace ℬ T₂) :
    IsOddSupertrace (superTensorGrading 𝒜 ℬ) (supertraceTensor 𝒜 ℬ T₁ T₂) :=
  ⟨isSupertrace_supertraceTensor 𝒜 ℬ h₁.1 h₂.1, fun _ hx ↦
    supertraceTensor_eq_zero_of_mem 𝒜 ℬ (fun i j hij a ha b hb ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [h₁.2 a ha, zero_mul]
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · rw [h₂.2 b hb, mul_zero]) hx⟩

end SuperGeneralFacts

section SuperFieldGeneralFacts

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

/-- **General Fact 1 (`\label{GF}` item 1, field form)**: over a field `K`, if `(A, 𝒜)` admits no
nonzero supertrace, then `SuperTensor 𝒜 ℬ` admits no nonzero supertrace for any unital
`ZMod 2`-graded algebra `(B, ℬ)`. -/
theorem no_nonzero_supertrace_superTensor_of_field {K A B : Type*} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (𝒜 : ZMod 2 → Submodule K A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule K B) [GradedAlgebra ℬ]
    (hno : ∀ T₁ : A →ₗ[K] K, IsSupertrace 𝒜 T₁ → T₁ = 0)
    (T : SuperTensor 𝒜 ℬ →ₗ[K] K) (hT : IsSupertrace (superTensorGrading 𝒜 ℬ) T) :
    T = 0 := by
  have htop : LieSuperalgebra.derivedSubmodule 𝒜 = ⊤ := by
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : A, v ∉ LieSuperalgebra.derivedSubmodule 𝒜 := by
      by_contra hall; push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨f, hfv, hf_ker⟩ := Submodule.exists_le_ker_of_notMem hv
    have hf0 := hno f ((isSupertrace_iff_derivedSubmodule_le 𝒜 f).mpr hf_ker)
    rw [hf0, LinearMap.zero_apply] at hfv
    exact hfv rfl
  exact no_nonzero_supertrace_superTensor_of_left 𝒜 ℬ htop T hT

end SuperFieldGeneralFacts

section UntwistedTraceTensor

attribute [local instance] assocLieRing assocLieAlgebra LieSuperalgebra.ofGradedAlgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Tensor product functional `(T₁ ⊗ T₂)(a₁ ⊗ a₂) = T₁ a₁ * T₂ a₂` on the ordinary tensor product
`A ⊗[R] B`. -/
def untwistedTraceTensor (T₁ : A →ₗ[R] R) (T₂ : B →ₗ[R] R) : A ⊗[R] B →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a₁ a₂ ↦ T₁ a₁ * T₂ a₂)
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm])

@[simp] theorem untwistedTraceTensor_tmul (T₁ : A →ₗ[R] R) (T₂ : B →ₗ[R] R) (a₁ : A) (a₂ : B) :
    untwistedTraceTensor T₁ T₂ (a₁ ⊗ₜ[R] a₂) = T₁ a₁ * T₂ a₂ := rfl

@[simp] theorem untwistedTraceTensor_one (T₁ : A →ₗ[R] R) (T₂ : B →ₗ[R] R) :
    untwistedTraceTensor T₁ T₂ 1 = T₁ 1 * T₂ 1 := rfl

/-- **General Fact 2 (`\label{GF}` item 2, ungraded Lie trace)**: the tensor product
`untwistedTraceTensor T₁ T₂` of two Lie traces on associative algebras `A` and `B` is a Lie trace
on `A ⊗[R] B`. -/
theorem isLieTrace_untwistedTraceTensor {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    (h₁ : IsLieTrace R A T₁) (h₂ : IsLieTrace R B T₂) :
    IsLieTrace R (A ⊗[R] B) (untwistedTraceTensor T₁ T₂) := by
  rw [isLieTrace_assoc_iff] at h₁ h₂ ⊢
  intro x y
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp only [add_mul, mul_add, map_add, hu, hv]
  | tmul a₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => simp only [mul_add, add_mul, map_add, hu, hv]
    | tmul a₂ b₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, untwistedTraceTensor_tmul]
      rw [h₁ a₁ a₂, h₂ b₁ b₂]

/-- On the ordinary tensor product `A ⊗[R] B` equipped with `tensorTotalGrading 𝒜 ℬ`, the tensor
product `untwistedTraceTensor T₁ T₂` of two **even** supertraces is an even supertrace. -/
theorem isEvenSupertrace_untwistedTensor (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] {T₁ : A →ₗ[R] R} {T₂ : B →ₗ[R] R}
    (h₁ : IsEvenSupertrace 𝒜 T₁) (h₂ : IsEvenSupertrace ℬ T₂) :
    IsEvenSupertrace (tensorTotalGrading 𝒜 ℬ) (untwistedTraceTensor T₁ T₂) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [isSupertrace_ofGradedAlgebra_iff (tensorTotalGrading 𝒜 ℬ)]
    have hhom : ∀ (i₁ i₂ j₁ j₂ : ZMod 2) (a₁ a₂ : A) (b₁ b₂ : B),
        a₁ ∈ 𝒜 i₁ → b₁ ∈ ℬ i₂ → a₂ ∈ 𝒜 j₁ → b₂ ∈ ℬ j₂ →
        untwistedTraceTensor T₁ T₂ ((a₁ ⊗ₜ[R] b₁) * (a₂ ⊗ₜ[R] b₂)) =
          koszulSign (i₁ + i₂) (j₁ + j₂) •
            untwistedTraceTensor T₁ T₂ ((a₂ ⊗ₜ[R] b₂) * (a₁ ⊗ₜ[R] b₁)) := by
      intro i₁ i₂ j₁ j₂ a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂
      simp only [Algebra.TensorProduct.tmul_mul_tmul, untwistedTraceTensor_tmul]
      by_cases h1 : i₁ = j₁
      · subst h1
        by_cases h2 : i₂ = j₂
        · subst h2
          rw [(isSupertrace_ofGradedAlgebra_iff 𝒜).mp h₁.1 i₁ i₁ a₁ ha₁ a₂ ha₂,
            (isSupertrace_ofGradedAlgebra_iff ℬ).mp h₂.1 i₂ i₂ b₁ hb₁ b₂ hb₂,
            smul_mul_assoc, mul_smul_comm, smul_smul]
          congr 1
          rcases eq_zero_or_eq_one i₁ with rfl | rfl <;>
            rcases eq_zero_or_eq_one i₂ with rfl | rfl <;> decide
        · have hj2 : i₂ + j₂ = 1 := by
            rcases eq_zero_or_eq_one i₂ with rfl | rfl <;>
              rcases eq_zero_or_eq_one j₂ with rfl | rfl <;> simp_all
          have hj2' : j₂ + i₂ = 1 := by rwa [add_comm]
          rw [h₂.2 (b₁ * b₂) (hj2 ▸ SetLike.mul_mem_graded hb₁ hb₂),
            h₂.2 (b₂ * b₁) (hj2' ▸ SetLike.mul_mem_graded hb₂ hb₁), mul_zero, mul_zero, smul_zero]
      · have hj1 : i₁ + j₁ = 1 := by
          rcases eq_zero_or_eq_one i₁ with rfl | rfl <;>
            rcases eq_zero_or_eq_one j₁ with rfl | rfl <;> simp_all
        have hj1' : j₁ + i₁ = 1 := by rwa [add_comm]
        rw [h₁.2 (a₁ * a₂) (hj1 ▸ SetLike.mul_mem_graded ha₁ ha₂),
          h₁.2 (a₂ * a₁) (hj1' ▸ SetLike.mul_mem_graded ha₂ ha₁), zero_mul, zero_mul, smul_zero]
    intro p q x hx y hy
    let S₁ : Submodule R (A ⊗[R] B) :=
      { carrier := {u | untwistedTraceTensor T₁ T₂ (u * y) =
            koszulSign p q • untwistedTraceTensor T₁ T₂ (y * u)}
        zero_mem' := by simp
        add_mem' := fun {u₁ u₂} ha hb ↦ by
          change untwistedTraceTensor T₁ T₂ ((u₁ + u₂) * y) =
            koszulSign p q • untwistedTraceTensor T₁ T₂ (y * (u₁ + u₂))
          simp only [add_mul, mul_add, map_add, smul_add]
          rw [ha, hb]
        smul_mem' := fun r {u} ha ↦ by
          change untwistedTraceTensor T₁ T₂ ((r • u) * y) =
            koszulSign p q • untwistedTraceTensor T₁ T₂ (y * (r • u))
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_comm (koszulSign p q) r]
          rw [ha] }
    have hle₁ : tensorTotalGrading 𝒜 ℬ p ≤ S₁ := by
      rw [tensorTotalGrading_le_iff]
      intro i₁ i₂ hi a₁ ha₁ b₁ hb₁
      change untwistedTraceTensor T₁ T₂ ((a₁ ⊗ₜ[R] b₁) * y) =
        koszulSign p q • untwistedTraceTensor T₁ T₂ (y * (a₁ ⊗ₜ[R] b₁))
      let S₂ : Submodule R (A ⊗[R] B) :=
        { carrier := {v | untwistedTraceTensor T₁ T₂ ((a₁ ⊗ₜ[R] b₁) * v) =
              koszulSign p q • untwistedTraceTensor T₁ T₂ (v * (a₁ ⊗ₜ[R] b₁))}
          zero_mem' := by simp
          add_mem' := fun {v₁ v₂} ha hb ↦ by
            change untwistedTraceTensor T₁ T₂ ((a₁ ⊗ₜ[R] b₁) * (v₁ + v₂)) =
              koszulSign p q • untwistedTraceTensor T₁ T₂ ((v₁ + v₂) * (a₁ ⊗ₜ[R] b₁))
            simp only [mul_add, add_mul, map_add, smul_add]
            rw [ha, hb]
          smul_mem' := fun r {v} ha ↦ by
            change untwistedTraceTensor T₁ T₂ ((a₁ ⊗ₜ[R] b₁) * (r • v)) =
              koszulSign p q • untwistedTraceTensor T₁ T₂ ((r • v) * (a₁ ⊗ₜ[R] b₁))
            simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_comm (koszulSign p q) r]
            rw [ha] }
      have hle₂ : tensorTotalGrading 𝒜 ℬ q ≤ S₂ := by
        rw [tensorTotalGrading_le_iff]
        intro j₁ j₂ hj a₂ ha₂ b₂ hb₂
        subst hi hj
        exact hhom i₁ i₂ j₁ j₂ a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂
      exact hle₂ hy
    exact hle₁ hx
  · have hle : tensorTotalGrading 𝒜 ℬ 1 ≤ LinearMap.ker (untwistedTraceTensor T₁ T₂) := by
      rw [tensorTotalGrading_le_iff]
      intro i j hij a ha b hb
      rw [LinearMap.mem_ker, untwistedTraceTensor_tmul]
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · exact absurd hij (by decide)
      · rw [h₂.2 b hb, mul_zero]
      · rw [h₁.2 a ha, zero_mul]
      · exact absurd hij (by decide)
    exact hle hx

end UntwistedTraceTensor

end

end Papers.arxiv_2302_11857
