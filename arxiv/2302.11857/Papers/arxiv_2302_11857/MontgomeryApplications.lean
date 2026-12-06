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

public import Papers.arxiv_2302_11857.MontgomerySimplicity
public import Papers.arxiv_2302_11857.WeylSupertraceUniqueness
public import Papers.arxiv_2302_11857.Applications
public import Mathlib.RingTheory.SimpleRing.Matrix

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Domain Applications and Sharpness of Montgomery's Simplicity Theorem

Formalization of the canonical domain instantiations and sharpness witness for Montgomery's
Simplicity Theorem (Theorem 3.1.1 `\label{ThM}` with condition `\label{Cond}`, Section 3.1 of
Dimitry Leites and Irina Shchepochkina, *"Supertraces on queerified algebras"*,
`arXiv:2302.11857v1`), under standard Lean axioms:

1. **Weyl superalgebra $W_\sigma(K)$ and $W_n(K)$** (`[Field K] [CharZero K]`):
   `isGradedSimpleAlgebra_weylSuperGrading`, `weylSuperGrading_montgomery_cond`,
   `isSimpleLieSuperalgebra_sl_weylAlgebra`, `derived_inf_centerSubmodule_weylFin_eq_bot`,
   and `isSimpleLieSuperalgebra_derived_weylFin` (`(W_n^S)^{(1)}` itself is simple for `1 ≤ n`).
2. **Purely even matrix algebras $\mathrm{Mat}_n(K)$** (`2 ≤ n`, `(2 : K) ≠ 0`):
   `isGradedSimpleAlgebra_purelyEven_matrix` and `isSimpleLieSuperalgebra_sl_matrix`
   (simplicity of `psl_n(K)`, including prime characteristic `p ∣ n` with `p ≠ 2`).
3. **Sharpness counterexample $\mathrm{Mat}(1 \mid 1, K)$**:
   `isGradedSimpleAlgebra_matrixOneOne`, `exists_not_commute_matrixOneOne`,
   `not_montgomery_cond_matrixOneOne`, `isAbelianLieSuperalgebra_sl_matrixOneOne`,
   `not_isSimpleLieSuperalgebra_sl_matrixOneOne`, and
   `matrixOneOne_not_montgomery_cond_and_sl_abelian`: `Mat(1 | 1, K)` satisfies graded
   simplicity, `(2 : A) ≠ 0`, and noncommutativity, violates condition `\label{Cond}`, and has an
   abelian (non-simple) quotient `SL(Mat(1 | 1, K))`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 3.1 (`\label{3.1}`, Theorem 3.1.1 `\label{ThM}`, lines 258–268; `\label{Cond}`,
  line 265).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open scoped DirectSum
open Superalgebra LieSuperalgebra WeylAlgebra

section WeylApplication

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

private lemma two_ne_zero_weyl (K σ : Type*) [Field K] [CharZero K] :
    (2 : WeylAlgebra K σ) ≠ 0 := by
  rw [← map_ofNat (algebraMap K (WeylAlgebra K σ)) 2]
  intro h
  exact two_ne_zero (WeylAlgebra.algebraMap_injective K σ (h.trans (map_zero _).symm))

/-- Over any characteristic-`0` field `K`, `(WeylAlgebra K σ, weylSuperGrading K σ)` is a
`ZMod 2`-graded simple associative algebra. -/
theorem isGradedSimpleAlgebra_weylSuperGrading (K σ : Type*) [Field K] [CharZero K] :
    IsGradedSimpleAlgebra (weylSuperGrading K σ) :=
  isGradedSimpleAlgebra_of_isSimpleRing (weylSuperGrading K σ)

/-- Over any characteristic-`0` field `K`, `weylSuperGrading K σ` satisfies Montgomery's condition
`\label{Cond}`: if `u ∈ (W_σ)_1` has `u ^ 2 ∈ Z`, then `u = 0 ∈ Z`. -/
theorem weylSuperGrading_montgomery_cond (K σ : Type*) [Field K] [CharZero K] :
    ∀ u ∈ weylSuperGrading K σ 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule (weylSuperGrading K σ) →
        u ∈ LieSuperalgebra.centerSubmodule (weylSuperGrading K σ) := by
  have hsimple := isGradedSimpleAlgebra_weylSuperGrading K σ
  have h2 := two_ne_zero_weyl K σ
  intro u hu hsq
  have hzc : u ^ 2 ∈ Subring.center (WeylAlgebra K σ) :=
    ((mem_centerSubmodule_iff_mem_center_and_zero (weylSuperGrading K σ) hsimple h2).mp hsq).1
  have hza : u ^ 2 ∈ Subalgebra.center K (WeylAlgebra K σ) :=
    Subalgebra.mem_center_iff.mpr fun y ↦ Subring.mem_center_iff.mp hzc y
  rw [WeylAlgebra.center_eq_bot K σ, Algebra.mem_bot] at hza
  rcases hza with ⟨r, hr⟩
  have hdeg2 : 2 * u.totalDegree = 0 := by
    rw [← WeylAlgebra.totalDegree_pow, ← hr, WeylAlgebra.totalDegree_algebraMap]
  have hdeg : u.totalDegree = 0 := by omega
  have hu0 : u ∈ WeylAlgebra.pbwDegreeLE K σ 0 := WeylAlgebra.mem_pbwDegreeLE.mpr (le_of_eq hdeg)
  rcases WeylAlgebra.mem_pbwDegreeLE_zero_iff.mp hu0 with ⟨c, hc⟩
  have hueven : u ∈ weylSuperGrading K σ 0 := by
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c SetLike.GradedOne.one_mem
  have huz : u = 0 :=
    (Submodule.mem_bot K).mp (Superalgebra.inf_eq_bot (weylSuperGrading K σ) ▸ ⟨hueven, hu⟩)
  rw [huz]
  exact Submodule.zero_mem _

/-- Whenever `σ` is nonempty and `K` is a field, `WeylAlgebra K σ` is
noncommutative (`D_i * X_i ≠ X_i * D_i`). -/
theorem exists_not_commute_weylAlgebra (K σ : Type*) [Field K] [Nonempty σ] :
    ∃ x y : WeylAlgebra K σ, x * y ≠ y * x := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  refine ⟨WeylAlgebra.D K i, WeylAlgebra.X K i, fun h ↦ one_ne_zero (α := WeylAlgebra K σ) ?_⟩
  have hd : WeylAlgebra.X K i * WeylAlgebra.D K i + 1 =
      WeylAlgebra.X K i * WeylAlgebra.D K i + 0 := by
    rw [← WeylAlgebra.D_mul_X_self i, add_zero, h]
  exact add_left_cancel hd

/-- For any characteristic-`0` field `K` and nonempty index type `σ`, the quotient Lie
superalgebra `SL(W_σ)` is simple by Montgomery's Theorem 3.1.1. -/
theorem isSimpleLieSuperalgebra_sl_weylAlgebra (K σ : Type*) [Field K] [CharZero K] [Nonempty σ] :
    let _ := slDecomposition (weylSuperGrading K σ)
    let _ := slLieSuperalgebra (weylSuperGrading K σ)
    IsSimpleLieSuperalgebra (slGrading (weylSuperGrading K σ)) :=
  isSimpleLieSuperalgebra_sl (weylSuperGrading K σ)
    (isGradedSimpleAlgebra_weylSuperGrading K σ) (two_ne_zero_weyl K σ)
    (weylSuperGrading_montgomery_cond K σ) (exists_not_commute_weylAlgebra K σ)

/-- Over any characteristic-`0` field `K`, `[W_n, W_n]_s ∩ Z = ⊥` for every `n : ℕ`. -/
theorem derived_inf_centerSubmodule_weylFin_eq_bot (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LieSuperalgebra.derivedSubmodule (weylSuperGrading K (Fin n)) ⊓
      LieSuperalgebra.centerSubmodule (weylSuperGrading K (Fin n)) = ⊥ := by
  have hsimple := isGradedSimpleAlgebra_weylSuperGrading K (Fin n)
  have h2 := two_ne_zero_weyl K (Fin n)
  refine eq_bot_iff.mpr fun z ⟨hz_der, hz_Z⟩ ↦ ?_
  have hzc : z ∈ Subring.center (WeylAlgebra K (Fin n)) :=
    ((mem_centerSubmodule_iff_mem_center_and_zero (weylSuperGrading K (Fin n)) hsimple h2).mp
      hz_Z).1
  have hza : z ∈ Subalgebra.center K (WeylAlgebra K (Fin n)) :=
    Subalgebra.mem_center_iff.mpr fun y ↦ Subring.mem_center_iff.mp hzc y
  rw [WeylAlgebra.center_eq_bot K (Fin n), Algebra.mem_bot] at hza
  rcases hza with ⟨c, rfl⟩
  have htr0 : lebedevSupertraceFin K n (algebraMap K (WeylAlgebra K (Fin n)) c) = 0 :=
    (isSupertrace_iff_derivedSubmodule_le (weylSuperGrading K (Fin n))
      (lebedevSupertraceFin K n)).mp (lebedevSupertraceFin_isEvenSupertrace K n).1 hz_der
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, lebedevSupertraceFin_one] at htr0
  have hpow : (((2 : K)⁻¹) ^ n) ≠ 0 := pow_ne_zero n (inv_ne_zero two_ne_zero)
  have hc : c = 0 := (mul_eq_zero.mp htr0).resolve_right hpow
  rw [Submodule.mem_bot, Algebra.algebraMap_eq_smul_one, hc, zero_smul]

/-- For `1 ≤ n` over a characteristic-`0` field `K`, the derived Lie superalgebra
`(W_n^S)^{(1)} = [W_n, W_n]_s` itself is a simple Lie superalgebra. -/
theorem isSimpleLieSuperalgebra_derived_weylFin (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    let _ := derivedDecomposition (weylSuperGrading K (Fin n))
    let _ := derivedLieSuperalgebra (weylSuperGrading K (Fin n))
    IsSimpleLieSuperalgebra
      (subGrading (weylSuperGrading K (Fin n))
        (LieSuperalgebra.derivedSubmodule (weylSuperGrading K (Fin n)))) :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  isSimpleLieSuperalgebra_derived_of_inf_eq_bot (weylSuperGrading K (Fin n))
    (isGradedSimpleAlgebra_weylSuperGrading K (Fin n)) (two_ne_zero_weyl K (Fin n))
    (weylSuperGrading_montgomery_cond K (Fin n))
    (exists_not_commute_weylAlgebra K (Fin n))
    (derived_inf_centerSubmodule_weylFin_eq_bot K n)

end WeylApplication

section MatrixApplication

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

/-- Over any field `K` and `1 ≤ n`, the purely even algebra `Matrix (Fin n) (Fin n) K` is
`ZMod 2`-graded simple. -/
theorem isGradedSimpleAlgebra_purelyEven_matrix (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    IsGradedSimpleAlgebra (purelyEvenGrading K (Matrix (Fin n) (Fin n) K)) :=
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega))
  isGradedSimpleAlgebra_of_isSimpleRing (purelyEvenGrading K (Matrix (Fin n) (Fin n) K))

/-- Any purely even associative algebra trivially satisfies `\label{Cond}` since `𝒜 1 = ⊥`. -/
theorem purelyEven_montgomery_cond {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    ∀ u ∈ purelyEvenGrading R A 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule (purelyEvenGrading R A) →
        u ∈ LieSuperalgebra.centerSubmodule (purelyEvenGrading R A) := by
  intro u hu _
  rw [(mem_purelyEvenGrading_one_iff R A).mp hu]
  exact Submodule.zero_mem _

/-- For `2 ≤ n` over any field `K`, `Matrix (Fin n) (Fin n) K` is noncommutative. -/
theorem exists_not_commute_matrix (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : Matrix (Fin n) (Fin n) K, x * y ≠ y * x := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  refine ⟨Matrix.single i0 i0 1, Matrix.single i0 i1 1, fun h ↦ one_ne_zero (α := K) ?_⟩
  have heq := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i0 i1) h
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne, one_mul,
    Matrix.single_apply_same, Matrix.zero_apply] at heq
  exact heq

/-- For `2 ≤ n` over any field `K` of characteristic `≠ 2`, `psl_n(K) = SL(Mat_n(K))` is a simple
Lie algebra (here realized as a simple Lie superalgebra concentrated in degree `0`), including in
prime characteristic `p ∣ n` (`p ≠ 2`). -/
theorem isSimpleLieSuperalgebra_sl_matrix (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) :
    let 𝒜 := purelyEvenGrading K (Matrix (Fin n) (Fin n) K)
    let _ := slDecomposition 𝒜
    let _ := slLieSuperalgebra 𝒜
    IsSimpleLieSuperalgebra (slGrading 𝒜) := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hm2 : (2 : Matrix (Fin n) (Fin n) K) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i0 i0) h
    rw [Matrix.ofNat_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
      Matrix.zero_apply] at h0
    exact h2 h0
  exact isSimpleLieSuperalgebra_sl (purelyEvenGrading K (Matrix (Fin n) (Fin n) K))
    (isGradedSimpleAlgebra_purelyEven_matrix K (by omega)) hm2
    purelyEven_montgomery_cond (exists_not_commute_matrix K hn)

end MatrixApplication

section MatrixOneOneCounterexample

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

private lemma one_mem_centerSubmodule {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    (1 : A) ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
  rw [LieSuperalgebra.mem_centerSubmodule_iff]
  intro y
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have hhom : ∀ {i : ZMod 2} {z : A}, z ∈ 𝒜 i →
      LieSuperalgebra.bracket 𝒜 (1 : A) z = 0 := fun {i z} hz ↦ by
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 h1 hz, supercommutator_zero_left,
      one_mul, mul_one, sub_self]
  rw [← proj_zero_add_proj_one 𝒜 y, map_add, hhom (proj_mem 𝒜 0 y), hhom (proj_mem 𝒜 1 y),
    add_zero]

/-- Over any field `K`, `Mat(1 | 1, K) = (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K,
matrixSuperGrading K 1 1)` is `ZMod 2`-graded simple. -/
theorem isGradedSimpleAlgebra_matrixOneOne (K : Type*) [Field K] :
    IsGradedSimpleAlgebra (matrixSuperGrading K 1 1) :=
  isGradedSimpleAlgebra_of_isSimpleRing (matrixSuperGrading K 1 1)

/-- Over any field `K`, `Mat(1 | 1, K)` is noncommutative. -/
theorem exists_not_commute_matrixOneOne (K : Type*) [Field K] :
    ∃ x y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K, x * y ≠ y * x := by
  refine ⟨Matrix.single (Sum.inl 0) (Sum.inl 0) 1,
    Matrix.single (Sum.inl 0) (Sum.inr 0) 1, fun h ↦ one_ne_zero (α := K) ?_⟩
  have heq := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K ↦
    M (Sum.inl 0) (Sum.inr 0)) h
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (by simp), one_mul,
    Matrix.single_apply_same, Matrix.zero_apply] at heq
  exact heq

/-- `Mat(1 | 1, K)` fails Montgomery's condition `\label{Cond}`: the odd involution
`u = E_{01} + E_{10} ∈ Mat(1 | 1, K)_1` satisfies `u ^ 2 = 1 ∈ Z` while `u ∉ Z`. -/
theorem not_montgomery_cond_matrixOneOne (K : Type*) [Field K] :
    ¬ ∀ u ∈ matrixSuperGrading K 1 1 1,
      u ^ 2 ∈ LieSuperalgebra.centerSubmodule (matrixSuperGrading K 1 1) →
        u ∈ LieSuperalgebra.centerSubmodule (matrixSuperGrading K 1 1) := by
  intro hcond
  let u : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
    Matrix.single (Sum.inl 0) (Sum.inr 0) 1 + Matrix.single (Sum.inr 0) (Sum.inl 0) 1
  have hu1 : u ∈ matrixSuperGrading K 1 1 1 := by
    rintro (a | a) (b | b) hab
    · simp [u, Fin.eq_zero a, Fin.eq_zero b]
    · simp at hab
    · simp at hab
    · simp [u, Fin.eq_zero a, Fin.eq_zero b]
  have hu2 : u ^ 2 = 1 := by
    ext (a | a) (b | b) <;>
      simp [Fin.eq_zero a, Fin.eq_zero b, u, pow_two, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
  have hu_Z : u ∈ LieSuperalgebra.centerSubmodule (matrixSuperGrading K 1 1) :=
    hcond u hu1 (hu2 ▸ one_mem_centerSubmodule (matrixSuperGrading K 1 1))
  let e00 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
    Matrix.single (Sum.inl 0) (Sum.inl 0) 1
  have he00 : e00 ∈ matrixSuperGrading K 1 1 0 := by
    rintro (a | a) (b | b) hab
    · simp at hab
    · simp [e00]
    · simp [e00]
    · simp at hab
  have hbr0 : LieSuperalgebra.bracket (matrixSuperGrading K 1 1) u e00 = 0 :=
    (LieSuperalgebra.mem_centerSubmodule_iff (matrixSuperGrading K 1 1)).mp hu_Z e00
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (matrixSuperGrading K 1 1) hu1 he00,
    supercommutator_zero_right] at hbr0
  have hent := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K ↦
    M (Sum.inr 0) (Sum.inl 0)) hbr0
  simp [u, e00, Matrix.mul_apply, Fintype.sum_sum_type] at hent

private lemma mem_derived_and_zero_matrixOneOne_eq_smul_one (K : Type*) [Field K]
    {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K}
    (hM0 : M ∈ matrixSuperGrading K 1 1 0)
    (hMder : M ∈ LieSuperalgebra.derivedSubmodule (matrixSuperGrading K 1 1)) :
    M = M (Sum.inl 0) (Sum.inl 0) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) := by
  have htr : blockSupertrace K 1 1 M = 0 :=
    (isSupertrace_iff_derivedSubmodule_le (matrixSuperGrading K 1 1) (blockSupertrace K 1 1)).mp
      (isEvenSupertrace_blockSupertrace K 1 1).1 hMder
  rw [blockSupertrace_apply] at htr
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_eq_zero] at htr
  ext (a | a) (b | b)
  · simp [Fin.eq_zero a, Fin.eq_zero b]
  · exact (hM0 (Sum.inl a) (Sum.inr b) (by simp)).trans (by simp)
  · exact (hM0 (Sum.inr a) (Sum.inl b) (by simp)).trans (by simp)
  · simp [Fin.eq_zero a, Fin.eq_zero b, htr]

private lemma bracket_mem_centerSubmodule_matrixOneOne (K : Type*) [Field K]
    {x y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K}
    (hx : x ∈ LieSuperalgebra.derivedSubmodule (matrixSuperGrading K 1 1))
    (hy : y ∈ LieSuperalgebra.derivedSubmodule (matrixSuperGrading K 1 1)) :
    LieSuperalgebra.bracket (matrixSuperGrading K 1 1) x y ∈
      LieSuperalgebra.centerSubmodule (matrixSuperGrading K 1 1) := by
  let 𝒜 := matrixSuperGrading K 1 1
  have h0x : proj 𝒜 0 x ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
    rw [mem_derived_and_zero_matrixOneOne_eq_smul_one K (proj_mem 𝒜 0 x)
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜 0 x hx)]
    exact Submodule.smul_mem _ _ (one_mem_centerSubmodule 𝒜)
  have h0y : proj 𝒜 0 y ∈ LieSuperalgebra.centerSubmodule 𝒜 := by
    rw [mem_derived_and_zero_matrixOneOne_eq_smul_one K (proj_mem 𝒜 0 y)
      (LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜 0 y hy)]
    exact Submodule.smul_mem _ _ (one_mem_centerSubmodule 𝒜)
  have hbr_x0 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 0 x) y = 0 :=
    (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp h0x y
  have hbr_y0 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 x) (proj 𝒜 0 y) = 0 := by
    rw [LieSuperalgebra.bracket_skew_of_mem_zero_right (ℒ := 𝒜) _ (proj_mem 𝒜 0 y),
      (LieSuperalgebra.mem_centerSubmodule_iff 𝒜).mp h0y _, neg_zero]
  have hbr_eq : LieSuperalgebra.bracket 𝒜 x y =
      LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 x) (proj 𝒜 1 y) := by
    conv_lhs => rw [← proj_zero_add_proj_one 𝒜 x]
    rw [map_add, LinearMap.add_apply, hbr_x0, zero_add]
    conv_lhs => rw [← proj_zero_add_proj_one 𝒜 y]
    rw [map_add, hbr_y0, zero_add]
  have h11_mem0 : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 x) (proj 𝒜 1 y) ∈ 𝒜 0 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
      LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 y)
  have h11_der : LieSuperalgebra.bracket 𝒜 (proj 𝒜 1 x) (proj 𝒜 1 y) ∈
      LieSuperalgebra.derivedSubmodule 𝒜 :=
    LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 _ _
  rw [hbr_eq, mem_derived_and_zero_matrixOneOne_eq_smul_one K h11_mem0 h11_der]
  exact Submodule.smul_mem _ _ (one_mem_centerSubmodule 𝒜)

/-- For any field `K`, `SL(Mat(1 | 1, K))` is an abelian Lie superalgebra. -/
theorem isAbelianLieSuperalgebra_sl_matrixOneOne (K : Type*) [Field K] :
    let _ := slDecomposition (matrixSuperGrading K 1 1)
    let _ := slLieSuperalgebra (matrixSuperGrading K 1 1)
    IsAbelianLieSuperalgebra (slGrading (matrixSuperGrading K 1 1)) := by
  dsimp only
  intro q₁ q₂
  obtain ⟨x, rfl⟩ := (slIdeal (matrixSuperGrading K 1 1)).mkQ_surjective q₁
  obtain ⟨y, rfl⟩ := (slIdeal (matrixSuperGrading K 1 1)).mkQ_surjective q₂
  rw [slLieSuperalgebra_bracket_mkQ (matrixSuperGrading K 1 1) x y,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact bracket_mem_centerSubmodule_matrixOneOne K x.2 y.2

/-- Consequently, `SL(Mat(1 | 1, K))` is never a simple Lie superalgebra. -/
theorem not_isSimpleLieSuperalgebra_sl_matrixOneOne (K : Type*) [Field K] :
    let _ := slDecomposition (matrixSuperGrading K 1 1)
    let _ := slLieSuperalgebra (matrixSuperGrading K 1 1)
    ¬ IsSimpleLieSuperalgebra (slGrading (matrixSuperGrading K 1 1)) :=
  fun h ↦ h.1 (isAbelianLieSuperalgebra_sl_matrixOneOne K)

/-- **Sharpness of Montgomery's Theorem 3.1.1**: over any field
`K` with `(2 : K) ≠ 0`, `Mat(1 | 1, K)` satisfies graded simplicity, `(2 : A) ≠ 0`, and
noncommutativity, yet fails condition `\label{Cond}`, and its quotient `SL(Mat(1 | 1, K))` is
abelian and hence not simple. -/
theorem matrixOneOne_not_montgomery_cond_and_sl_abelian (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    let 𝒜 := matrixSuperGrading K 1 1
    let _ := slDecomposition 𝒜
    let _ := slLieSuperalgebra 𝒜
    IsGradedSimpleAlgebra 𝒜 ∧
      ((2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) ≠ 0) ∧
      (∃ x y : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K, x * y ≠ y * x) ∧
      (¬ ∀ u ∈ 𝒜 1,
        u ^ 2 ∈ LieSuperalgebra.centerSubmodule 𝒜 → u ∈ LieSuperalgebra.centerSubmodule 𝒜) ∧
      IsAbelianLieSuperalgebra (slGrading 𝒜) ∧
      ¬ IsSimpleLieSuperalgebra (slGrading 𝒜) := by
  have hm2 : (2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K ↦
      M (Sum.inl 0) (Sum.inl 0)) h
    rw [Matrix.ofNat_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
      Matrix.zero_apply] at h0
    exact h2 h0
  exact ⟨isGradedSimpleAlgebra_matrixOneOne K, hm2, exists_not_commute_matrixOneOne K,
    not_montgomery_cond_matrixOneOne K, isAbelianLieSuperalgebra_sl_matrixOneOne K,
    not_isSimpleLieSuperalgebra_sl_matrixOneOne K⟩

end MatrixOneOneCounterexample

end

end Papers.arxiv_2302_11857
