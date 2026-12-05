module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.HomAlgebra.Averaging
public import PaperLib.Algebra.NonAssociative.HomAlgebra.Graded
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Papers.arxiv_2304_00662.DeformedW22

import Mathlib.Tactic

/-!
# Graded Multiplicativity of $\mathcal{V}^q$ and $\mathcal{W}^q$ and Averaging Constructions

$\mathbb{Z}$-graded multiplicativity criteria, complete multiplicativity classifications for
$(\mathcal{V}^q, [\cdot, \cdot], \alpha_k)$ and $(\mathcal{W}^q, [\cdot, \cdot], \beta_k)$, and
constructions of averaging and idempotent operators on Hom-algebras (`arXiv:2304.00662v1`,
`main.tex`, lines 190–985).

- Graded multiplicativity & class separations: `graded_bracket_and_twist_inclusions`,
  `graded_isMultiplicative_dichotomy`, `graded_isMultiplicative_tfae_of_deg_ne_zero`,
  `rankOne_isMultiplicative_tfae_of_deg_ne_zero`, `rankOne_isMultiplicative_tfae_of_deg_zero`.
- $\mathcal{V}^q$ and $\mathcal{W}^q$ multiplicativity (with errata repairs & witnesses):
  `isMultiplicative_witt_deg_iff`, `isMultiplicative_witt_deg_neg_one_two`,
  `isMultiplicative_w22_deg_iff`, `exists_w22TwistDeg_two_multiplicative_counterexample`.
- Averaging & idempotent operators (with multivariable polynomial erratum repair & witness):
  `mvPolyEndAlgHom`, `isAveragingOp_mvPolyEndAlgHom_monomial`,
  `isAveragingOp_mvPolyEndAlgHom_of_constantCoeff_eq_zero`,
  `exists_commuting_averagingOp_mvPolynomial_not_averagingOp`,
  `instMulActionUnitsAveragingOp`, `idempotentOp_id_sub_projection`,
  `isAveragingOp_of_idempotent_homEnd`.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2304_00662
namespace QDeformedWitt

/-! ### Graded multiplicativity criteria and Hom-algebra class separations -/

section GradedMultiplicativity

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- Graded target-piece chains for $[\alpha(A_m), \alpha(A_n)]$ and $\alpha([A_m, A_n])$. -/
theorem graded_bracket_and_twist_inclusions (ℳ : ℤ → Submodule K A)
    {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {k : ℤ}
    [hB : HomBracket.IsGradedBracket ℳ B] [hα : HomBracket.IsHomogeneousOp ℳ α k] (m n : ℤ) :
    Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n) ⊆ Set.image2 (B · ·) (ℳ (m + k)) (ℳ (n + k)) ∧
      Set.image2 (B · ·) (ℳ (m + k)) (ℳ (n + k)) ⊆ (ℳ (m + n + 2 * k) : Set A) ∧
      α '' Set.image2 (B · ·) (ℳ m) (ℳ n) ⊆ α '' ℳ (m + n) ∧
      α '' ℳ (m + n) ⊆ (ℳ (m + n + k) : Set A) :=
  ⟨by rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨α x, hα.map_mem hx, α y, hα.map_mem hy, rfl⟩,
   by rintro _ ⟨u, hu, v, hv, rfl⟩
      exact (by omega : (m + k) + (n + k) = m + n + 2 * k) ▸ hB.bracket_mem hu hv,
   Set.image_mono (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact hB.bracket_mem hx hy),
   by rintro _ ⟨x, hx, rfl⟩; exact hα.map_mem hx⟩

/-- Target-piece intersection dichotomy and kernel-pair inclusion into `HomBracket.multPairs`. -/
theorem graded_target_inter_subset_and_eq (ℳ : ℤ → Submodule K A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {k : ℤ}
    [HomBracket.IsGradedBracket ℳ B] [HomBracket.IsHomogeneousOp ℳ α k] (m n : ℤ) :
    (Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n) ∩ α '' Set.image2 (B · ·) (ℳ m) (ℳ n)) ⊆
      ((ℳ (m + n + 2 * k) ⊓ ℳ (m + n + k) : Submodule K A) : Set A) ∧
      ℳ (m + n + 2 * k) ⊓ ℳ (m + n + k) = (if k = 0 then ℳ (m + n) else ⊥) ∧
      HomBracket.bracketKer B ∩ ((LinearMap.ker α : Set A) ×ˢ Set.univ ∪
        Set.univ ×ˢ (LinearMap.ker α : Set A)) ⊆ HomBracket.multPairs B α := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := graded_bracket_and_twist_inclusions (B := B) (α := α) (k := k) ℳ m n
  exact ⟨Set.inter_subset_inter (h₁.trans h₂) (h₃.trans h₄), HomBracket.graded_inf_ite ℳ m n k,
    HomBracket.bracketKer_inter_ker_twist_subset_multPairs B α⟩

/-- Homogeneous elementwise characterization of multiplicativity. -/
theorem graded_isMultiplicative_iff (ℳ : ℤ → Submodule K A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} :
    HomBracket.IsMultiplicative B α ↔
      ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B (α x) (α y) = α (B x y) :=
  HomBracket.isMultiplicative_iff_graded ℳ

/-- Homogeneous elementwise characterization of non-multiplicativity. -/
theorem graded_not_isMultiplicative_iff (ℳ : ℤ → Submodule K A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} :
    ¬ HomBracket.IsMultiplicative B α ↔
      ∃ m n : ℤ, ∃ x ∈ ℳ m, ∃ y ∈ ℳ n, B (α x) (α y) ≠ α (B x y) :=
  HomBracket.not_isMultiplicative_iff_graded ℳ

/-- Strict-inclusion and set-difference criteria for non-multiplicativity on $A_m \times A_n$. -/
theorem graded_not_isMultiplicative_iff_ssubset_and_diff (ℳ : ℤ → Submodule K A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} :
    (¬ HomBracket.IsMultiplicative B α ↔ ∃ m n : ℤ,
        {p ∈ (ℳ m : Set A) ×ˢ (ℳ n : Set A) | B (α p.1) (α p.2) = α (B p.1 p.2)} ⊂
          (ℳ m : Set A) ×ˢ (ℳ n : Set A)) ∧
      (¬ HomBracket.IsMultiplicative B α ↔ ∃ m n : ℤ, (((ℳ m : Set A) ×ˢ (ℳ n : Set A)) \
        {p ∈ (ℳ m : Set A) ×ˢ (ℳ n : Set A) | B (α p.1) (α p.2) = α (B p.1 p.2)}).Nonempty) := by
  have heq (m n : ℤ) : {p ∈ (ℳ m : Set A) ×ˢ (ℳ n : Set A) | B (α p.1) (α p.2) = α (B p.1 p.2)} =
      HomBracket.multPairs B α ∩ ((ℳ m : Set A) ×ˢ (ℳ n : Set A)) := Set.ext fun _ ↦ and_comm
  simp only [heq]
  exact ⟨HomBracket.not_isMultiplicative_iff_ssubset_graded ℳ,
    HomBracket.not_isMultiplicative_iff_diff_nonempty_graded ℳ⟩

private lemma prod_eq_singleton_zero_iff {S T : Set A} (hS : (0 : A) ∈ S) (hT : (0 : A) ∈ T) :
    S ×ˢ T = {(0, 0)} ↔ S = {0} ∧ T = {0} := by
  refine ⟨fun h ↦ ⟨Set.Subset.antisymm (fun u hu ↦ ?_) (Set.singleton_subset_iff.mpr hS),
    Set.Subset.antisymm (fun v hv ↦ ?_) (Set.singleton_subset_iff.mpr hT)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, Set.singleton_prod_singleton]⟩
  · have hp : (u, (0 : A)) ∈ ({(0, 0)} : Set (A × A)) := h ▸ ⟨hu, hT⟩
    exact (Prod.mk.inj (Set.mem_singleton_iff.mp hp)).1
  · have hp : ((0 : A), v) ∈ ({(0, 0)} : Set (A × A)) := h ▸ ⟨hS, hv⟩
    exact (Prod.mk.inj (Set.mem_singleton_iff.mp hp)).2

private lemma prod_image_eq_zero_iff (ℳ : ℤ → Submodule K A)
    (B : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) (m n : ℤ) :
    (Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n)) ×ˢ (α '' Set.image2 (B · ·) (ℳ m) (ℳ n)) =
        {(0, 0)} ↔ Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n) = {0} ∧
          α '' Set.image2 (B · ·) (ℳ m) (ℳ n) = {0} :=
  prod_eq_singleton_zero_iff
    ⟨α 0, ⟨0, (ℳ m).zero_mem, rfl⟩, α 0, ⟨0, (ℳ n).zero_mem, rfl⟩, by simp⟩
    ⟨B 0 0, ⟨0, (ℳ m).zero_mem, 0, (ℳ n).zero_mem, rfl⟩, by simp⟩

/-- Dichotomy for multiplicative $\mathbb{Z}$-graded Hom-algebras with degree-$k$ twist. -/
theorem graded_isMultiplicative_dichotomy (ℳ : ℤ → Submodule K A) [DirectSum.Decomposition ℳ]
    {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {k : ℤ}
    [HomBracket.IsGradedBracket ℳ B] [hα : HomBracket.IsHomogeneousOp ℳ α k]
    (hmult : HomBracket.IsMultiplicative B α) :
    (k = 0 ∧ HomBracket.IsEvenOp ℳ α) ∨ (k ≠ 0 ∧
      (∀ m n : ℤ, (Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n)) ×ˢ
        (α '' Set.image2 (B · ·) (ℳ m) (ℳ n)) = {(0, 0)}) ∧
      ∀ x y : A, B (α x) (α y) = 0 ∧ α (B x y) = 0) := by
  rcases HomBracket.isMultiplicative_graded_dichotomy ℳ (k := k) hmult with rfl | ⟨hk, hann⟩
  · exact Or.inl ⟨rfl, hα⟩
  · have himg := (HomBracket.isMultiplicative_iff_image2_eq_zero_of_deg_ne_zero ℳ hk).mp hmult
    exact Or.inr ⟨hk, fun m n ↦ (prod_image_eq_zero_iff ℳ B α m n).mpr (himg m n), hann⟩

/-- Non-multiplicativity criterion at $k \neq 0$ via product of image sets. -/
theorem graded_not_isMultiplicative_iff_prod_ne_zero_of_deg_ne_zero (ℳ : ℤ → Submodule K A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {k : ℤ}
    [HomBracket.IsGradedBracket ℳ B] [HomBracket.IsHomogeneousOp ℳ α k] (hk : k ≠ 0) :
    ¬ HomBracket.IsMultiplicative B α ↔ ∃ m n : ℤ,
      (Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n)) ×ˢ
        (α '' Set.image2 (B · ·) (ℳ m) (ℳ n)) ≠ {(0, 0)} := by
  rw [HomBracket.isMultiplicative_iff_image2_eq_zero_of_deg_ne_zero ℳ hk]
  simp only [← prod_image_eq_zero_iff ℳ B α]; push Not; rfl

/-- Five-way `List.TFAE` characterizing multiplicativity at nonzero twist degree $k \neq 0$. -/
theorem graded_isMultiplicative_tfae_of_deg_ne_zero (ℳ : ℤ → Submodule K A)
    [DirectSum.Decomposition ℳ] {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {k : ℤ}
    [HomBracket.IsGradedBracket ℳ B] [HomBracket.IsHomogeneousOp ℳ α k] (hk : k ≠ 0) :
    List.TFAE [HomBracket.IsMultiplicative B α,
      ∀ m n : ℤ, (Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n)) ×ˢ
        (α '' Set.image2 (B · ·) (ℳ m) (ℳ n)) = {(0, 0)},
      ∀ m n : ℤ, Set.image2 (B · ·) (α '' ℳ m) (α '' ℳ n) = {0} ∧
        α '' Set.image2 (B · ·) (ℳ m) (ℳ n) = {0},
      Set.image2 (B · ·) Set.univ Set.univ ⊆ (LinearMap.ker α : Set A) ∧
        (LinearMap.range α : Set A) ×ˢ (LinearMap.range α : Set A) ⊆ HomBracket.bracketKer B,
      ∀ m n : ℤ, ∀ x ∈ ℳ m, ∀ y ∈ ℳ n, B (α x) (α y) = 0 ∧ α (B x y) = 0] := by
  refine List.tfae_of_forall (b := HomBracket.IsMultiplicative B α) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · rw [HomBracket.isMultiplicative_iff_image2_eq_zero_of_deg_ne_zero ℳ hk]
    exact forall₂_congr fun m n ↦ prod_image_eq_zero_iff ℳ B α m n
  · exact (HomBracket.isMultiplicative_iff_image2_eq_zero_of_deg_ne_zero ℳ hk).symm
  · rw [HomBracket.isMultiplicative_iff_range_ker_of_deg_ne_zero ℳ hk]
    exact ⟨fun ⟨hker, hann⟩ ↦ ⟨fun x y ↦ hker ⟨x, trivial, y, trivial, rfl⟩, fun x y ↦
      HomBracket.mem_bracketKer.mp (@hann (α x, α y) ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)⟩,
      fun ⟨hker, hann⟩ ↦ ⟨by rintro _ ⟨x, _, y, _, rfl⟩; exact hker x y,
        by rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩; exact hann x y⟩⟩
  · exact (HomBracket.isMultiplicative_iff_of_deg_ne_zero ℳ hk).symm

/-- Rank-one homogeneous $\mathbb{Z}$-basis multiplicativity equivalences for $k \neq 0$. -/
theorem rankOne_isMultiplicative_tfae_of_deg_ne_zero [NoZeroDivisors K] (b : Module.Basis ℤ K A)
    {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {a : ℤ → K} {c : ℤ → ℤ → K} {k : ℤ}
    (hk : k ≠ 0) (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    List.TFAE [HomBracket.IsMultiplicative B α,
      ∀ m n : ℤ, a m * a n * c (m + k) (n + k) = 0 ∧ c m n * a (m + n) = 0,
      ∀ m n : ℤ, (c m n ≠ 0 → a (m + n) = 0) ∧ (c (m + k) (n + k) ≠ 0 → a m = 0 ∨ a n = 0)] := by
  refine List.tfae_of_forall (b := HomBracket.IsMultiplicative B α) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (HomBracket.isMultiplicative_of_basis_iff_of_ne_zero b hk hα hB).symm
  · exact (HomBracket.isMultiplicative_of_basis_iff_of_ne_zero_noZeroDivisors b hk hα hB).symm

/-- Rank-one homogeneous $\mathbb{Z}$-basis multiplicativity equivalences for $k = 0$. -/
theorem rankOne_isMultiplicative_tfae_of_deg_zero [NoZeroDivisors K] (b : Module.Basis ℤ K A)
    {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {a : ℤ → K} {c : ℤ → ℤ → K} {k : ℤ}
    (hk : k = 0) (hα : ∀ m : ℤ, α (b m) = a m • b (m + k))
    (hB : ∀ m n : ℤ, B (b m) (b n) = c m n • b (m + n)) :
    List.TFAE [HomBracket.IsMultiplicative B α, ∀ m n : ℤ, a m * a n * c m n = c m n * a (m + n),
      ∀ m n : ℤ, c m n * (a m * a n - a (m + n)) = 0,
      ∀ m n : ℤ, c m n ≠ 0 → a m * a n = a (m + n)] := by
  refine List.tfae_of_forall (b := HomBracket.IsMultiplicative B α) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (HomBracket.isMultiplicative_of_basis_iff_of_zero b hk hα hB).symm
  · exact (HomBracket.isMultiplicative_of_basis_iff_sub_eq_zero_of_zero b hk hα hB).symm
  · exact (HomBracket.isMultiplicative_of_basis_iff_of_zero_noZeroDivisors b hk hα hB).symm

/-- Hom-Lie algebras coincide with skew-symmetric Hom-Leibniz algebras. -/
theorem isHomLie_iff_skew_and_homLeibniz {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} :
    HomBracket.IsHomLie B α ↔ HomBracket.IsSkewSymmetric B ∧ HomBracket.IsHomLeibniz B α :=
  HomBracket.isHomLie_iff_isSkewSymmetric_and_isHomLeibniz

/-- Strict inclusion of Hom-Lie algebras inside skew-symmetric Hom-algebras on `WittSpace F`. -/
theorem exists_witt_skewSymmetric_not_homLie (F : Type*) [Field F] :
    ∃ α : Module.End F (WittSpace F), HomBracket.IsSkewSymmetric (wittBracket F 1) ∧
      ¬ HomBracket.IsHomLie (wittBracket F 1) α := by
  let α : Module.End F (WittSpace F) :=
    (wittBasis F).constr F fun n : ℤ ↦ if n = -1 then wittL 2 else 0
  refine ⟨α, isSkewSymmetric_wittBracket F 1, fun hLie ↦ ?_⟩
  have ha (n : ℤ) : α (wittL n) = if n = -1 then wittL 2 else 0 := by
    simpa [α] using (wittBasis F).constr_basis F (fun m : ℤ ↦ if m = -1 then wittL 2 else 0) n
  have hj := hLie.hom_jacobi (wittL (-1)) (wittL 1) (wittL 0)
  rw [ha (-1), ha 1, ha 0] at hj
  have h2 : (1 : ℤ) ≠ -1 := by decide
  have h3 : (0 : ℤ) ≠ -1 := by decide
  simp only [h2, h3, ↓reduceIte, map_zero, LinearMap.zero_apply, add_zero, wittBracket_L,
    qBrace_one, Int.cast_one, Int.cast_zero, sub_zero, one_smul, Int.cast_ofNat] at hj
  have hj3 : (2 : F) - 1 = 0 := by
    simpa [← wittBasis_apply] using congrArg ((wittBasis F).coord 3) hj
  norm_num at hj3

/-- Strict inclusion of Hom-Lie algebras inside Hom-Leibniz algebras on `R × R`. -/
theorem exists_homLeibniz_not_skewSymmetric (R : Type*) [CommRing R] [Nontrivial R] :
    HomBracket.IsHomLeibniz (HomBracket.hemiBracket R) (HomBracket.hemiTwist R 1 1) ∧
      HomBracket.IsMultiplicative (HomBracket.hemiBracket R) (HomBracket.hemiTwist R 1 1) ∧
      ¬ HomBracket.IsSkewSymmetric (HomBracket.hemiBracket R) ∧
      ¬ HomBracket.IsHomLie (HomBracket.hemiBracket R) (HomBracket.hemiTwist R 1 1) := by
  obtain ⟨hL, hM, hNL⟩ := HomBracket.not_isHomLie_hemiBracket R 1
  exact ⟨hL, hM, HomBracket.not_isSkewSymmetric_hemiBracket R, hNL⟩

end GradedMultiplicativity

/-! ### Multiplicativity classifications for $\mathcal{V}^q$ and $\mathcal{W}^q$ -/

section WittAndW22Multiplicativity

private lemma odd_sum_and_factor_of_odd_sub {m n k : ℤ} (hmn : Odd (m - n)) (hk : Even k) :
    Odd (m + n - k) ∧ (Odd (m - k) ∨ Odd (n - k)) := by
  rcases hmn with ⟨a, ha⟩; rcases hk with ⟨b, hb⟩
  refine ⟨⟨a + n - b, by omega⟩, ?_⟩
  rcases Int.even_or_odd (m - k) with ⟨c, hc⟩ | hmk
  · exact Or.inr ⟨c - a - 1, by omega⟩
  · exact Or.inl hmk

private lemma zpow_add_neg_zero {K : Type*} [Field K] {q : K} (hq2 : q ^ 2 = -1)
    {r : ℤ} (hr : Odd r) : q ^ r + q ^ (-r) = 0 := by
  have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq2
  have h2r : q ^ (2 * r) = -1 := by rw [zpow_mul, zpow_ofNat, hq2, hr.neg_one_zpow]
  rw [← show q ^ (-r) * (q ^ (2 * r) + 1) = q ^ r + q ^ (-r) by
    rw [mul_add, mul_one, ← zpow_add₀ hq0, (by omega : -r + 2 * r = r)],
    h2r, neg_add_cancel, mul_zero]

private lemma w22_mult_defect_scalar {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (m n : ℤ) :
    (q ^ m + q ^ (-m)) * (q ^ n + q ^ (-n)) * qBracket q (m - n) -
        qBracket q (m - n) * (q ^ (m + n) + q ^ (-(m + n))) = qBracket q (2 * (m - n)) := by
  rw [qBracket_two_mul hq (m - n), (by omega : -(m - n) = n - m), zpow_neg (q : K) (m + n),
    zpow_add₀ hq m n, mul_inv, zpow_sub₀ hq m n, zpow_sub₀ hq n m, zpow_neg, zpow_neg]; ring

/-- Explicit multiplicativity defects on $(L_m, L_n)$ and $(L_m, W_n)$ in $\mathcal{W}^q$. -/
theorem w22_mult_defect {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (m n : ℤ) :
    w22Bracket K q (w22Twist K q (w22L m)) (w22Twist K q (w22L n)) -
        w22Twist K q (w22Bracket K q (w22L m) (w22L n)) =
          qBracket q (2 * (m - n)) • w22L (m + n) ∧
      w22Bracket K q (w22Twist K q (w22L m)) (w22Twist K q (w22W n)) -
        w22Twist K q (w22Bracket K q (w22L m) (w22W n)) =
          qBracket q (2 * (m - n)) • w22W (m + n) := by
  refine ⟨?_, ?_⟩
  · rw [w22Twist_L, w22Twist_L, LinearMap.map_smul₂, map_smul, w22Bracket_L_L, map_smul,
      w22Twist_L, smul_smul, smul_smul, smul_smul, ← sub_smul, w22_mult_defect_scalar hq]
  · rw [w22Twist_L, w22Twist_W, LinearMap.map_smul₂, map_smul, w22Bracket_L_W, map_smul,
      w22Twist_W, smul_smul, smul_smul, smul_smul, ← sub_smul, w22_mult_defect_scalar hq]

variable {K : Type*} [Field K] [CharZero K]

private lemma neg_one_ne_one_charZero : (-1 : K) ≠ 1 := fun h ↦
  two_ne_zero (by linear_combination -h : (2 : K) = 0)

private lemma ne_pm_one_of_sq_eq_neg_one {q : K} (hq2 : q ^ 2 = -1) : q ≠ 1 ∧ q ≠ -1 :=
  ⟨fun h ↦ neg_one_ne_one_charZero ((h ▸ hq2).symm.trans (one_pow 2)),
   fun h ↦ neg_one_ne_one_charZero ((h ▸ hq2).symm.trans neg_one_sq)⟩

/-- $(\mathcal{V}^q, [\cdot, \cdot], \alpha_k)$ is multiplicative iff $q = -1$ and $k$ is even. -/
theorem isMultiplicative_witt_deg_iff {q : K} (hq : q ≠ 0) (k : ℤ) :
    HomBracket.IsMultiplicative (wittBracket K q) (wittTwistDeg K q k) ↔ q = -1 ∧ Even k := by
  have hα (m : ℤ) : wittTwistDeg K q k (wittBasis K m) =
      (1 + q ^ (m - k)) • wittBasis K (m + k) := by simp
  have hB (m n : ℤ) : wittBracket K q (wittBasis K m) (wittBasis K n) =
      (qBrace q m - qBrace q n) • wittBasis K (m + n) := by simp
  constructor
  · intro hmult; by_cases hk : k = 0
    · subst hk
      have h0 := (HomBracket.isMultiplicative_of_basis_iff_sub_eq_zero_of_zero
        (wittBasis K) rfl hα hB).mp hmult 1 0
      simp only [qBrace_one_index, qBrace_zero, sub_zero, zpow_one, zpow_zero, add_zero,
        one_mul] at h0
      exact ⟨by linear_combination h0, Even.zero⟩
    · have hne :=
        (HomBracket.isMultiplicative_of_basis_iff_of_ne_zero (wittBasis K) hk hα hB).mp hmult
      have h1 := (hne (k + 1) k).1
      rw [(by omega : k + 1 - k = 1), sub_self, zpow_one, zpow_zero,
        (by omega : k + 1 + k = 2 * k + 1), (by omega : k + k = 2 * k),
        qBrace_add_one hq (2 * k), add_sub_cancel_left] at h1
      have h2ne : (1 + 1 : K) ≠ 0 := by norm_num
      have hqm1 : q = -1 := by linear_combination ((mul_eq_zero.mp
        ((mul_eq_zero.mp h1).resolve_right (zpow_ne_zero (2 * k) hq))).resolve_right h2ne)
      refine ⟨hqm1, ?_⟩
      have h2 := (hne 1 0).2
      rw [hqm1, qBrace_one_index, qBrace_zero, sub_zero, one_mul, add_zero] at h2
      by_contra hnotEven; rcases Int.not_even_iff_odd.mp hnotEven with ⟨s, rfl⟩
      rw [Even.neg_one_zpow ⟨-s, by omega⟩] at h2; exact h2ne h2
  · rintro ⟨rfl, hkEven⟩
    rw [HomBracket.isMultiplicative_iff_basis (wittBasis K)]; intro m n
    simp only [wittBasis_apply, wittTwistDeg_L, wittBracket_L, map_smul, LinearMap.smul_apply,
      smul_smul]
    rcases Int.even_or_odd (m - n) with hmnEven | hmnOdd
    · have hbr0 : qBrace (-1 : K) (m - n) = 0 :=
        (qBrace_eq_zero_iff neg_one_ne_one_charZero (m - n)).mpr hmnEven.neg_one_zpow
      simp [qBrace_sub_qBrace hq m n, qBrace_sub_qBrace hq (m + k) (n + k),
        show m + k - (n + k) = m - n by omega, hbr0]
    · obtain ⟨hsum, hfac⟩ := odd_sum_and_factor_of_odd_sub hmnOdd hkEven
      have hlhs : (1 + (-1 : K) ^ (m - k)) * (1 + (-1 : K) ^ (n - k)) = 0 := by
        rcases hfac with ho | ho <;> simp [ho.neg_one_zpow]
      have hlhs' : (1 + (-1 : K) ^ (n - k)) *
          ((1 + (-1 : K) ^ (m - k)) * (qBrace (-1) (m + k) - qBrace (-1) (n + k))) = 0 := by
        linear_combination (qBrace (-1 : K) (m + k) - qBrace (-1 : K) (n + k)) * hlhs
      simp [hlhs', hsum.neg_one_zpow]

/-- $(\mathcal{V}^q, [\cdot, \cdot], \alpha)$ is multiplicative iff $q = -1$. -/
theorem isMultiplicative_witt_iff {q : K} (hq : q ≠ 0) :
    HomBracket.IsMultiplicative (wittBracket K q) (wittTwist K q) ↔ q = -1 := by
  rw [wittTwist_def, isMultiplicative_witt_deg_iff hq 0]; simp [Even.zero]

/-- For odd degree $k$, $(\mathcal{V}^q, [\cdot, \cdot], \alpha_k)$ is never multiplicative. -/
theorem not_isMultiplicative_witt_deg_of_odd {q : K} (hq : q ≠ 0) {k : ℤ} (hk : Odd k) :
    ¬ HomBracket.IsMultiplicative (wittBracket K q) (wittTwistDeg K q k) := by
  rw [isMultiplicative_witt_deg_iff hq k]; exact fun ⟨_, hev⟩ ↦ Int.not_even_iff_odd.mpr hk hev

/-- Witness over $\mathbb{Q}$ at $q = -1$ and nonzero even degree $k = 2$. -/
theorem isMultiplicative_witt_deg_neg_one_two :
    HomBracket.IsMultiplicative (wittBracket ℚ (-1)) (wittTwistDeg ℚ (-1) 2) ∧ (2 : ℤ) ≠ 0 :=
  ⟨(isMultiplicative_witt_deg_iff (K := ℚ) (by norm_num) 2).mpr ⟨rfl, ⟨1, rfl⟩⟩, by decide⟩

/-- $(\mathcal{W}^q, [\cdot, \cdot], \beta_k)$ is multiplicative iff $q^2 = -1$ and `Even k`. -/
theorem isMultiplicative_w22_deg_iff {q : K} (hq : q ≠ 0) (k : ℤ) :
    HomBracket.IsMultiplicative (w22Bracket K q) (w22TwistDeg K q k) ↔ q ^ 2 = -1 ∧ Even k := by
  constructor
  · intro hmult; by_cases hk : k = 0
    · subst hk
      have h10 : w22Bracket K q (w22Twist K q (w22L 1)) (w22Twist K q (w22L 0)) -
          w22Twist K q (w22Bracket K q (w22L 1) (w22L 0)) = 0 :=
        sub_eq_zero.mpr (hmult.map_bracket (w22L 1) (w22L 0)).symm
      rw [(w22_mult_defect hq 1 0).1, sub_zero, mul_one, qBracket_two_index hq, add_zero,
        w22_smul_L_eq_zero_iff] at h10
      field_simp [hq] at h10; exact ⟨by linear_combination h10, Even.zero⟩
    · have hvan := (HomBracket.isMultiplicative_iff_of_deg_ne_zero (w22Piece K) hk).mp hmult
      have h1 := (hvan (k + 1) k (w22L (k + 1)) (w22L_mem_w22Piece K (k + 1))
        (w22L k) (w22L_mem_w22Piece K k)).1
      rw [w22TwistDeg_L, w22TwistDeg_L, LinearMap.map_smul₂, map_smul, w22Bracket_L_L,
        smul_smul, smul_smul, w22_smul_L_eq_zero_iff, (by omega : k + 1 - k = 1),
        (by omega : k - (k + 1) = -1), sub_self, (by omega : k + 1 + k - (k + k) = 1),
        zpow_one, zpow_neg_one, zpow_zero, qBracket_one_index hq, mul_one] at h1
      have h2ne : (1 + 1 : K) ≠ 0 := by norm_num
      have hmul := (mul_eq_zero.mp h1).resolve_right h2ne; field_simp [hq] at hmul
      have hq2 : q ^ 2 = -1 := by linear_combination hmul
      refine ⟨hq2, ?_⟩
      have h2 := (hvan 1 0 (w22L 1) (w22L_mem_w22Piece K 1) (w22L 0) (w22L_mem_w22Piece K 0)).2
      rw [w22Bracket_L_L, sub_zero, qBracket_one_index hq, one_smul, add_zero, w22TwistDeg_L,
        w22_smul_L_eq_zero_iff] at h2
      by_contra hnotEven; rcases Int.not_even_iff_odd.mp hnotEven with ⟨s, rfl⟩
      have hmul2 := congrArg (q ^ (2 * s) * ·) h2
      rw [mul_add, mul_zero, ← zpow_add₀ hq, ← zpow_add₀ hq,
        (by omega : 2 * s + (1 - (2 * s + 1)) = 0),
        (by omega : 2 * s + (2 * s + 1 - 1) = 2 * (2 * s)), zpow_zero, zpow_mul, zpow_ofNat, hq2,
        Even.neg_one_zpow ⟨s, by omega⟩] at hmul2
      exact h2ne hmul2
  · rintro ⟨hq2, hkEven⟩
    obtain ⟨hq1, hqm1⟩ := ne_pm_one_of_sq_eq_neg_one hq2
    have hsc (m n : ℤ) : (q ^ (n - k) + q ^ (k - n)) * ((q ^ (m - k) + q ^ (k - m)) *
        qBracket q (m - n)) = 0 ∧
        qBracket q (m - n) * (q ^ (m + n - k) + q ^ (k - (m + n))) = 0 := by
      rcases Int.even_or_odd (m - n) with ⟨s, hs⟩ | hmnOdd
      · have hbr0 : qBracket q (m - n) = 0 := by
          rw [qBracket_eq_zero_iff hq hq1 hqm1, (by omega : 2 * (m - n) = 2 * (2 * s)),
            zpow_mul, zpow_ofNat, hq2, Even.neg_one_zpow ⟨s, by omega⟩]
        rw [hbr0, mul_zero, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩
      · obtain ⟨hsum, hfac⟩ := odd_sum_and_factor_of_odd_sub hmnOdd hkEven
        have hrhs : q ^ (m + n - k) + q ^ (k - (m + n)) = 0 :=
          (by omega : k - (m + n) = -(m + n - k)) ▸ zpow_add_neg_zero hq2 hsum
        have hlhs : (q ^ (m - k) + q ^ (k - m)) * (q ^ (n - k) + q ^ (k - n)) = 0 := by
          rcases hfac with ho | ho
          · rw [(by omega : k - m = -(m - k)), zpow_add_neg_zero hq2 ho, zero_mul]
          · rw [(by omega : k - n = -(n - k)), zpow_add_neg_zero hq2 ho, mul_zero]
        exact ⟨by linear_combination qBracket q (m - n) * hlhs, by rw [hrhs, mul_zero]⟩
    rw [HomBracket.isMultiplicative_iff_basis (w22Basis K)]
    rintro (m | m) (n | n)
    · simp [-mul_eq_zero, smul_smul, (hsc m n).1, (hsc m n).2]
    · simp [-mul_eq_zero, smul_smul, (hsc m n).1, (hsc m n).2]
    · simp [-mul_eq_zero, smul_smul, (hsc m n).1, (hsc m n).2]
    · simp

/-- $(\mathcal{W}^q, [\cdot, \cdot], \alpha)$ is multiplicative iff $q^2 = -1$. -/
theorem isMultiplicative_w22_iff {q : K} (hq : q ≠ 0) :
    HomBracket.IsMultiplicative (w22Bracket K q) (w22Twist K q) ↔ q ^ 2 = -1 := by
  rw [w22Twist_def, isMultiplicative_w22_deg_iff hq 0]; simp [Even.zero]

/-- If $i^2 = -1$, $(\mathcal{W}^q, [\cdot, \cdot], \alpha)$ is multiplicative iff $q = \pm i$. -/
theorem isMultiplicative_w22_iff_eq_or_eq_neg {q i : K} (hq : q ≠ 0) (hi : i ^ 2 = -1) :
    HomBracket.IsMultiplicative (w22Bracket K q) (w22Twist K q) ↔ q = i ∨ q = -i := by
  rw [isMultiplicative_w22_iff hq, ← hi, sq_eq_sq_iff_eq_or_eq_neg]

/-- For odd degree $k$, $(\mathcal{W}^q, [\cdot, \cdot], \beta_k)$ is never multiplicative. -/
theorem not_isMultiplicative_w22_deg_of_odd {q : K} (hq : q ≠ 0) {k : ℤ} (hk : Odd k) :
    ¬ HomBracket.IsMultiplicative (w22Bracket K q) (w22TwistDeg K q k) := by
  rw [isMultiplicative_w22_deg_iff hq k]; exact fun ⟨_, hev⟩ ↦ Int.not_even_iff_odd.mpr hk hev

/-- Over fields where $-1$ is not a square, $(\mathcal{W}^q, [\cdot, \cdot], \beta_k)$ is never
multiplicative. -/
theorem not_isMultiplicative_w22_deg_of_forall_sq_ne_neg_one {q : K} (hq : q ≠ 0)
    (hno : ∀ x : K, x ^ 2 ≠ -1) (k : ℤ) :
    ¬ HomBracket.IsMultiplicative (w22Bracket K q) (w22TwistDeg K q k) := by
  rw [isMultiplicative_w22_deg_iff hq k]; exact fun ⟨hq2, _⟩ ↦ hno q hq2

/-- Witness over $\mathbb{Q}(i) = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-1)\,0$ at $k = 2$. -/
theorem exists_w22TwistDeg_two_multiplicative_counterexample :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (q : L), q ≠ 0 ∧ q ^ 2 = -1 ∧
      HomBracket.IsMultiplicative (w22Bracket L q) (w22TwistDeg L q 2) ∧ (2 : ℤ) ≠ 0 := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
  let fL : Field (QuadraticAlgebra ℚ (-1) 0) := inferInstance
  let czL : CharZero (QuadraticAlgebra ℚ (-1) 0) :=
    ⟨fun m n h ↦ Nat.cast_injective (R := ℚ) (by simpa using congrArg QuadraticAlgebra.re h)⟩
  let q : QuadraticAlgebra ℚ (-1) 0 := QuadraticAlgebra.omega
  have hq0 : q ≠ 0 := fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ) = 0)
  have hq2 : q ^ 2 = -1 := by rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]; ext <;> rfl
  have hmult :=
    (@isMultiplicative_w22_deg_iff (QuadraticAlgebra ℚ (-1) 0) fL czL q hq0 2).mpr ⟨hq2, ⟨1, rfl⟩⟩
  exact ⟨QuadraticAlgebra ℚ (-1) 0, fL, czL, q, hq0, hq2, hmult, by decide⟩

end WittAndW22Multiplicativity

/-! ### Averaging operators, multivariable polynomial evaluation, and idempotent projections -/

section AveragingConstructions

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- On a Hom-Lie algebra, $P$ is averaging iff $\alpha \circ P = P \circ \alpha$ and
$B(Px, Py) = P(B(Px, y))$. -/
theorem isAveragingOp_homLie_iff {B : A →ₗ[K] A →ₗ[K] A} {α P : Module.End K A}
    [HomBracket.IsHomLie B α] :
    HomBracket.IsAveragingOp B α P ↔
      α.comp P = P.comp α ∧ ∀ x y : A, B (P x) (P y) = P (B (P x) y) :=
  HomBracket.isAveragingOp_iff_of_isSkewSymmetric

/-- Image Hom-subalgebra and kernel absorption properties of an averaging operator $P$. -/
theorem averagingOp_range_subalgebra_and_ker_absorption {B : A →ₗ[K] A →ₗ[K] A}
    {α P : Module.End K A} (hP : HomBracket.IsAveragingOp B α P) :
    HomBracket.IsHomSubalgebra B α (LinearMap.range P) ∧
      Set.image2 (B · ·) (LinearMap.range P : Set A) (LinearMap.ker P : Set A) ⊆
        (LinearMap.ker P : Set A) ∧
      Set.image2 (B · ·) (LinearMap.ker P : Set A) (LinearMap.range P : Set A) ⊆
        (LinearMap.ker P : Set A) :=
  ⟨hP.isHomSubalgebra_range,
   by rintro _ ⟨_, hu, _, hz, rfl⟩; exact hP.bracket_range_ker_mem_ker hu hz,
   by rintro _ ⟨_, hz, _, hu, rfl⟩; exact hP.bracket_ker_range_mem_ker hz hu⟩

/-- When $P(A) = A$, $\ker P$ is a two-sided Hom-ideal of $(A, B, \alpha)$. -/
theorem averagingOp_ker_twoSidedHomIdeal_of_range_eq_top {B : A →ₗ[K] A →ₗ[K] A}
    {α P : Module.End K A} (hP : HomBracket.IsAveragingOp B α P)
    (hrange : LinearMap.range P = ⊤) : HomBracket.IsTwoSidedHomIdeal B α (LinearMap.ker P) :=
  hP.isTwoSidedHomIdeal_ker_of_surjective (LinearMap.range_eq_top.mp hrange)

/-- Inheritance of skew-symmetry, Hom-Leibniz, and Hom-Lie structures by `LinearMap.range P`. -/
theorem averagingOp_range_inheritance {B : A →ₗ[K] A →ₗ[K] A} {α P : Module.End K A}
    [HomBracket.IsAveragingOp B α P] :
    (HomBracket.IsSkewSymmetric B →
        HomBracket.IsSkewSymmetric (HomBracket.restrictBracket B α (LinearMap.range P))) ∧
      (HomBracket.IsHomLeibniz B α →
        HomBracket.IsHomLeibniz (HomBracket.restrictBracket B α (LinearMap.range P))
          (HomBracket.restrictTwist B α (LinearMap.range P))) ∧
      (HomBracket.IsHomLie B α →
        HomBracket.IsHomLie (HomBracket.restrictBracket B α (LinearMap.range P))
          (HomBracket.restrictTwist B α (LinearMap.range P))) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- Induced bracket $\{x, y\}_P = B(Px, y)$: preserves `IsHomLeibniz`, characterizes `IsHomLie`,
and preserves `IsHomLie` when $P(A) = A$. -/
theorem averagingBracket_homLeibniz_and_homLie {B : A →ₗ[K] A →ₗ[K] A} {α P : Module.End K A}
    [hP : HomBracket.IsAveragingOp B α P] :
    (HomBracket.IsHomLeibniz B α → HomBracket.IsHomLeibniz (HomBracket.averagingBracket B P) α) ∧
      (HomBracket.IsHomLeibniz B α → (HomBracket.IsHomLie (HomBracket.averagingBracket B P) α ↔
        ∀ x y : A, B (P x) y = -B (P y) x)) ∧
      (HomBracket.IsHomLie B α → LinearMap.range P = ⊤ →
        HomBracket.IsHomLie (HomBracket.averagingBracket B P) α) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ hP.isHomLie_averagingBracket_iff,
   fun _ htop ↦ hP.isHomLie_averagingBracket_of_surjective (LinearMap.range_eq_top.mp htop)⟩

/-- Off-diagonal cross-term criterion for finite linear combinations of averaging operators. -/
theorem isAveragingOp_fin_sum_iff {n : ℕ} {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    [HomBracket.IsHomLie B α] (c : Fin n → K) (P : Fin n → Module.End K A)
    (hP : ∀ j : Fin n, HomBracket.IsAveragingOp B α (P j)) :
    HomBracket.IsAveragingOp B α (∑ j : Fin n, c j • P j) ↔ ∀ x y : A,
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (c p.1 * c p.2) • P p.1 (B (P p.2 x) y) =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (c p.1 * c p.2) • B (P p.1 x) (P p.2 y) :=
  HomBracket.isAveragingOp_sum_iff_of_isSkewSymmetric Finset.univ c P fun j _ ↦ hP j

/-- Finite product $P_1 \circ \dots \circ P_n$ of pairwise commuting averaging operators. -/
theorem isAveragingOp_fin_prod {n : ℕ} {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (P : Fin n → Module.End K A) (hP : ∀ j : Fin n, HomBracket.IsAveragingOp B α (P j))
    (hcomm : ∀ j k : Fin n, (P j).comp (P k) = (P k).comp (P j)) :
    HomBracket.IsAveragingOp B α (List.ofFn P).prod :=
  HomBracket.IsAveragingOp.listProd (List.ofFn P)
    (fun _ hQ ↦ by rcases List.mem_ofFn.mp hQ with ⟨j, rfl⟩; exact hP j)
    (fun _ hQ₁ _ hQ₂ ↦ by
      rcases List.mem_ofFn.mp hQ₁ with ⟨j, rfl⟩; rcases List.mem_ofFn.mp hQ₂ with ⟨k, rfl⟩
      exact hcomm j k)

/-- Canonical `K`-algebra homomorphism evaluating `MvPolynomial ι K` at pairwise commuting
operators `P : ι → Module.End K A` via `Algebra.adjoin K (Set.range P)`. -/
noncomputable def mvPolyEndAlgHom {ι : Type*} (P : ι → Module.End K A)
    (hcomm : ∀ i j : ι, (P i).comp (P j) = (P j).comp (P i)) :
    MvPolynomial ι K →ₐ[K] Module.End K A :=
  let S : Subalgebra K (Module.End K A) := Algebra.adjoin K (Set.range P)
  let hPair : (Set.range P).Pairwise Commute := by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j
  let _ : IsMulCommutative S := Algebra.isMulCommutative_adjoin K hPair
  let instCS : CommSemiring S :=
    { (inferInstance : Semiring S) with
      mul_comm := fun x y ↦ Subtype.ext (setLike_mul_comm x.2 y.2) }
  S.val.comp (@MvPolynomial.aeval K S ι _ instCS _ fun i ↦ ⟨P i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

@[simp, grind =]
theorem mvPolyEndAlgHom_X {ι : Type*} (P : ι → Module.End K A)
    (hcomm : ∀ i j : ι, (P i).comp (P j) = (P j).comp (P i)) (i : ι) :
    mvPolyEndAlgHom P hcomm (MvPolynomial.X i) = P i := by
  dsimp [mvPolyEndAlgHom]; simp only [MvPolynomial.aeval_X]

/-- Scalar-constant evaluation `mvPolyEndAlgHom P hcomm (MvPolynomial.C c)`. -/
theorem mvPolyEndAlgHom_C {ι : Type*} (P : ι → Module.End K A)
    (hcomm : ∀ i j : ι, (P i).comp (P j) = (P j).comp (P i)) (c : K) :
    mvPolyEndAlgHom P hcomm (MvPolynomial.C c) = algebraMap K (Module.End K A) c :=
  (mvPolyEndAlgHom P hcomm).commutes c

/-- Explicit ordered-product evaluation of `MvPolynomial.monomial e c` on `Fin n`. -/
@[simp, grind =]
theorem mvPolyEndAlgHom_monomial_fin {n : ℕ} (P : Fin n → Module.End K A)
    (hcomm : ∀ i j : Fin n, (P i).comp (P j) = (P j).comp (P i)) (e : Fin n →₀ ℕ) (c : K) :
    mvPolyEndAlgHom P hcomm (MvPolynomial.monomial e c) =
      c • (List.ofFn fun i : Fin n ↦ (P i) ^ (e i)).prod := by
  have hm : MvPolynomial.monomial e c = c •
      (List.ofFn fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (e i)).prod := by
    rw [List.prod_ofFn, ← Finsupp.prod_pow, MvPolynomial.smul_eq_C_mul,
      ← MvPolynomial.monomial_eq]
  rw [hm, map_smul, map_list_prod, List.map_ofFn]; simp [Function.comp_def]

private lemma exists_list_prod_monomial {ι : Type*} (P : ι → Module.End K A)
    (hcomm : ∀ i j : ι, (P i).comp (P j) = (P j).comp (P i)) (d : ι →₀ ℕ) :
    ∃ l : List ι, mvPolyEndAlgHom P hcomm (MvPolynomial.monomial d 1) = (l.map P).prod ∧
      (d ≠ 0 → l ≠ []) := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨[], map_one (mvPolyEndAlgHom P hcomm), fun hd ↦ absurd rfl hd⟩
  | single_add i k d' _ hk ih =>
    rcases ih with ⟨l', hl', _⟩
    refine ⟨List.replicate k i ++ l', ?_, fun _ ↦ ?_⟩
    · rw [show (MvPolynomial.monomial (Finsupp.single i k + d') 1 : MvPolynomial ι K) =
          MvPolynomial.X i ^ k * MvPolynomial.monomial d' 1 by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
        map_mul, map_pow, mvPolyEndAlgHom_X, hl', List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp

/-- Every single multivariable monomial `MvPolynomial.monomial e c` in commuting averaging
operators evaluates to an averaging operator without cross-compatibility. -/
theorem isAveragingOp_mvPolyEndAlgHom_monomial {ι : Type*} {B : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} (P : ι → Module.End K A)
    (hP : ∀ i : ι, HomBracket.IsAveragingOp B α (P i))
    (hcomm : ∀ i j : ι, (P i).comp (P j) = (P j).comp (P i)) (e : ι →₀ ℕ) (c : K) :
    HomBracket.IsAveragingOp B α (mvPolyEndAlgHom P hcomm (MvPolynomial.monomial e c)) := by
  obtain ⟨l, hl, _⟩ := exists_list_prod_monomial P hcomm e
  rw [show MvPolynomial.monomial e c = c • MvPolynomial.monomial e (1 : K) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hl]
  refine (HomBracket.IsAveragingOp.listProd (l.map P) ?_ ?_).smul c
  · rintro _ hQ; rcases List.mem_map.mp hQ with ⟨i, _, rfl⟩; exact hP i
  · rintro _ hQ₁ _ hQ₂
    rcases List.mem_map.mp hQ₁ with ⟨i, _, rfl⟩; rcases List.mem_map.mp hQ₂ with ⟨j, _, rfl⟩
    exact hcomm i j

/-- Repaired multivariable polynomial averaging theorem under pairwise commutativity and pairwise
cross-compatibility `P i (B (P j x) y) = B (P i x) (P j y)`. -/
theorem isAveragingOp_mvPolyEndAlgHom_of_constantCoeff_eq_zero {ι : Type*}
    {B : A →ₗ[K] A →ₗ[K] A} [HomBracket.IsSkewSymmetric B] {α : Module.End K A}
    (P : ι → Module.End K A) (hP : ∀ i : ι, HomBracket.IsAveragingOp B α (P i))
    (hcomm : ∀ i j : ι, (P i).comp (P j) = (P j).comp (P i))
    (hcross : ∀ i j : ι, ∀ x y : A, P i (B (P j x) y) = B (P i x) (P j y))
    (F : MvPolynomial ι K) (hF : MvPolynomial.constantCoeff F = 0) :
    HomBracket.IsAveragingOp B α (mvPolyEndAlgHom P hcomm F) := by
  classical
  have hRight (tl : List ι) : ∀ a : ι,
      (∀ i : ι, (P i).comp ((a :: tl).map P).prod = ((a :: tl).map P).prod.comp (P i)) ∧
        ∀ i : ι, ∀ x y : A,
          P i (B (((a :: tl).map P).prod x) y) = B (P i x) (((a :: tl).map P).prod y) := by
    induction tl with
    | nil => intro a; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]; exact ⟨fun i ↦ hcomm i a, fun i ↦ hcross i a⟩
    | cons b tl' ih =>
      intro a; have ihb := ih b; set V := ((b :: tl').map P).prod
      have hcPV (i : ι) : Commute (P i) V := ihb.1 i
      simp only [List.map_cons, List.prod_cons]
      refine ⟨fun i ↦ Commute.mul_right (hcomm i a) (hcPV i), fun i x y ↦ ?_⟩
      have hcV (z : A) : V (P i z) = P i (V z) := (LinearMap.congr_fun (ihb.1 i) z).symm
      have hcia (z : A) : P i (P a z) = P a (P i z) := LinearMap.congr_fun (hcomm i a) z
      change P i (B (P a (V x)) y) = B (P i x) (P a (V y))
      symm; rw [← hcross i a x (V y), ← ihb.2 a x y, hcia, ihb.2 i x y,
        HomBracket.IsSkewSymmetric.skew_apply (B := B), map_neg, ihb.2 a y (P i x),
        ← HomBracket.IsSkewSymmetric.skew_apply (B := B), hcV x, ← hcross i a (V x) y]
  have hLComm (l₁ l₂ : List ι) :
      (l₁.map P).prod.comp (l₂.map P).prod = (l₂.map P).prod.comp (l₁.map P).prod :=
    Commute.list_prod_left _ _ fun _ hQ₁ ↦ Commute.list_prod_right _ _ fun _ hQ₂ ↦ by
      rcases List.mem_map.mp hQ₁ with ⟨i, _, rfl⟩; rcases List.mem_map.mp hQ₂ with ⟨j, _, rfl⟩
      exact hcomm i j
  have hBoth (tl₁ : List ι) : ∀ (a₁ a₂ : ι) (tl₂ : List ι) (x y : A),
      ((a₁ :: tl₁).map P).prod (B (((a₂ :: tl₂).map P).prod x) y) =
        B (((a₁ :: tl₁).map P).prod x) (((a₂ :: tl₂).map P).prod y) := by
    induction tl₁ with
    | nil => intro a₁ a₂ tl₂ x y; simp only [List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]; exact (hRight tl₂ a₂).2 a₁ x y
    | cons b₁ tl₁' ih =>
      intro a₁ a₂ tl₂ x y; have ihb := ih b₁; have h₁ := hRight tl₁' b₁; have h₂ := hRight tl₂ a₂
      have hUP (i : ι) (u v : A) : ((b₁ :: tl₁').map P).prod (B (P i u) v) =
          B (((b₁ :: tl₁').map P).prod u) (P i v) := by simpa using ihb i [] u v
      set U := ((b₁ :: tl₁').map P).prod; set V := ((a₂ :: tl₂).map P).prod
      have hcUV (z : A) : V (U z) = U (V z) :=
        (LinearMap.congr_fun (hLComm (b₁ :: tl₁') (a₂ :: tl₂)) z).symm
      have hcUP (z : A) : U (P a₁ z) = P a₁ (U z) := (LinearMap.congr_fun (h₁.1 a₁) z).symm
      have hcVP (z : A) : P a₁ (V z) = V (P a₁ z) := LinearMap.congr_fun (h₂.1 a₁) z
      change P a₁ (U (B (V x) y)) = B (P a₁ (U x)) (V y)
      rw [ihb a₂ tl₂ x y, HomBracket.IsSkewSymmetric.skew_apply (B := B), map_neg,
        h₂.2 a₁ y (U x), ← HomBracket.IsSkewSymmetric.skew_apply (B := B), hcUV x,
        ← hUP a₁ (V x) y, hcVP x, ihb a₂ tl₂ (P a₁ x) y, hcUP x]
  have hsum : mvPolyEndAlgHom P hcomm F =
      ∑ d ∈ F.support, F.coeff d • mvPolyEndAlgHom P hcomm (MvPolynomial.monomial d 1) := by
    nth_rw 1 [MvPolynomial.as_sum F]; rw [map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show MvPolynomial.monomial d (F.coeff d) = F.coeff d • MvPolynomial.monomial d 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
  rw [hsum, HomBracket.isAveragingOp_sum_iff_of_isSkewSymmetric F.support (fun d ↦ F.coeff d)
    (fun d ↦ mvPolyEndAlgHom P hcomm (MvPolynomial.monomial d 1))
    (fun d _ ↦ by simpa using isAveragingOp_mvPolyEndAlgHom_monomial P hP hcomm d 1)]
  intro x y; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_offDiag.mp hp with ⟨hp₁, hp₂, _⟩
  obtain ⟨l₁, hl₁, hne₁⟩ := exists_list_prod_monomial P hcomm p.1
  obtain ⟨l₂, hl₂, hne₂⟩ := exists_list_prod_monomial P hcomm p.2
  obtain ⟨a₁, tl₁, rfl⟩ := List.ne_nil_iff_exists_cons.mp
    (hne₁ fun h0 ↦ MvPolynomial.mem_support_iff.mp hp₁ (h0 ▸ hF))
  obtain ⟨a₂, tl₂, rfl⟩ := List.ne_nil_iff_exists_cons.mp
    (hne₂ fun h0 ↦ MvPolynomial.mem_support_iff.mp hp₂ (h0 ▸ hF))
  rw [hl₁, hl₂, hBoth tl₁ a₁ a₂ tl₂ x y]

/-- Counterexample over $\mathbb{Q}$ on `ℚ × ℚ` (`F = X 0 + X 1`) without cross-compatibility. -/
theorem exists_commuting_averagingOp_mvPolynomial_not_averagingOp :
    ∃ (P : Fin 2 → Module.End ℚ (ℚ × ℚ))
      (hcomm : ∀ i j : Fin 2, (P i).comp (P j) = (P j).comp (P i)) (F : MvPolynomial (Fin 2) ℚ),
      HomBracket.IsHomLie (HomBracket.affineBracket ℚ) (LinearMap.id : Module.End ℚ (ℚ × ℚ)) ∧
        (∀ i : Fin 2, HomBracket.IsAveragingOp (HomBracket.affineBracket ℚ) LinearMap.id (P i)) ∧
        MvPolynomial.constantCoeff F = 0 ∧
        ¬ HomBracket.IsAveragingOp (HomBracket.affineBracket ℚ) LinearMap.id
          (mvPolyEndAlgHom P hcomm F) := by
  let P : Fin 2 → Module.End ℚ (ℚ × ℚ) := fun i ↦
    if i = 0 then HomBracket.fstProjOp ℚ else LinearMap.id
  have hcomm : ∀ i j : Fin 2, (P i).comp (P j) = (P j).comp (P i) := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨P, hcomm, MvPolynomial.X 0 + MvPolynomial.X 1, HomBracket.isHomLie_affineBracket_id ℚ,
    fun i ↦ ?_, by simp, ?_⟩
  · fin_cases i
    · exact HomBracket.isAveragingOp_affineBracket_fstProjOp ℚ
    · exact HomBracket.isAveragingOp_id (HomBracket.affineBracket ℚ) LinearMap.id
  · rw [map_add, mvPolyEndAlgHom_X, mvPolyEndAlgHom_X]
    exact HomBracket.not_isAveragingOp_affineBracket_fstProjOp_add_id ℚ

/-- The inverse `e.symm.toLinearMap` of an invertible averaging operator is averaging. -/
theorem isAveragingOp_inv {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} {e : A ≃ₗ[K] A}
    (he : HomBracket.IsAveragingOp B α e.toLinearMap) :
    HomBracket.IsAveragingOp B α e.symm.toLinearMap := he.symm

/-- Inversion equivalence for `HomBracket.IsAveragingOp` on `e : A ≃ₗ[K] A`. -/
theorem isAveragingOp_inv_iff {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A} (e : A ≃ₗ[K] A) :
    HomBracket.IsAveragingOp B α e.toLinearMap ↔
      HomBracket.IsAveragingOp B α e.symm.toLinearMap :=
  HomBracket.isAveragingOp_symm_iff e

/-- Binary closure laws on a Hom-Lie algebra for scalar multiples, sums, compositions, and
zero-constant-term univariate polynomials. -/
theorem averagingOp_homLie_closure {B : A →ₗ[K] A →ₗ[K] A} {α P Q : Module.End K A}
    [HomBracket.IsHomLie B α] (hP : HomBracket.IsAveragingOp B α P)
    (hQ : HomBracket.IsAveragingOp B α Q) :
    (∀ c : K, HomBracket.IsAveragingOp B α (c • P)) ∧
      (HomBracket.IsAveragingOp B α (P + Q) ↔
        ∀ x y : A, P (B (Q x) y) + Q (B (P x) y) = B (Q x) (P y) + B (P x) (Q y)) ∧
      (P.comp Q = Q.comp P → HomBracket.IsAveragingOp B α (P.comp Q)) ∧
      ∀ F : Polynomial K, F.coeff 0 = 0 →
        HomBracket.IsAveragingOp B α (Polynomial.aeval P F) := by
  refine ⟨fun c ↦ hP.smul c, ?_, fun hcomm ↦ hP.comp hQ hcomm,
    fun F hF ↦ hP.aeval_of_coeff_zero F hF⟩
  rw [HomBracket.isAveragingOp_add_iff_of_isSkewSymmetric hP hQ]
  exact forall₂_congr fun x y ↦ by rw [add_comm (B (P x) (Q y))]

/-- Scalar multiplication of `Kˣ` on the subtype of averaging operators of `(A, B, α)`. -/
instance instSMulUnitsAveragingOp (B : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) :
    SMul Kˣ {P : Module.End K A // HomBracket.IsAveragingOp B α P} where
  smul u P := ⟨(u : K) • P.1, P.2.smul (u : K)⟩

@[simp, grind =]
theorem coe_units_smul_averagingOp {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (u : Kˣ) (P : {P : Module.End K A // HomBracket.IsAveragingOp B α P}) :
    ((u • P : {P : Module.End K A // HomBracket.IsAveragingOp B α P}) : Module.End K A) =
      (u : K) • P.1 := rfl

/-- Action of the group of units `Kˣ` on the subtype of averaging operators of `(A, B, α)`. -/
instance instMulActionUnitsAveragingOp (B : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) :
    MulAction Kˣ {P : Module.End K A // HomBracket.IsAveragingOp B α P} where
  one_smul P := Subtype.ext (one_smul K P.1)
  mul_smul u v P := Subtype.ext (by rw [coe_units_smul_averagingOp, coe_units_smul_averagingOp,
    coe_units_smul_averagingOp, Units.val_mul, mul_smul])

/-- Bijection with `IsCompl` and complementary projection `LinearMap.id - P` onto `ker P`. -/
theorem idempotentOp_id_sub_projection {α P : Module.End K A}
    (hP : HomBracket.IsIdempotentOp α P) :
    (HomBracket.idempotentOpEquivIsCompl α ⟨P, hP⟩).1 = (LinearMap.range P, LinearMap.ker P) ∧
      HomBracket.IsIdempotentOp α (LinearMap.id - P) ∧
      LinearMap.range (LinearMap.id - P) = LinearMap.ker P ∧
      LinearMap.ker (LinearMap.id - P) = LinearMap.range P ∧
      LinearMap.id - P =
        (LinearMap.ker P).projection (LinearMap.range P) hP.isCompl_range_ker.symm := by
  refine ⟨HomBracket.idempotentOpEquivIsCompl_apply α ⟨P, hP⟩,
    hP.sub_id, hP.range_id_sub, hP.ker_id_sub, ?_⟩
  ext x; conv_rhs => rw [show x = (x - P x) + P x from (sub_add_cancel x (P x)).symm]
  rw [map_add,
    Submodule.projection_apply_of_mem_left hP.isCompl_range_ker.symm (hP.sub_mem_ker x),
    Submodule.projection_apply_of_mem_right hP.isCompl_range_ker.symm
      (LinearMap.mem_range_self P x), add_zero, LinearMap.sub_apply, LinearMap.id_apply]

/-- Idempotent averaging criterion on a Hom-Lie algebra in terms of `range P` and `ker P`. -/
theorem isAveragingOp_idempotent_homLie_iff {B : A →ₗ[K] A →ₗ[K] A} {α P : Module.End K A}
    [HomBracket.IsHomLie B α] (hP : HomBracket.IsIdempotentOp α P) :
    HomBracket.IsAveragingOp B α P ↔
      (∀ x ∈ LinearMap.range P, ∀ y ∈ LinearMap.range P, B x y ∈ LinearMap.range P) ∧
        ∀ x ∈ LinearMap.range P, ∀ y ∈ LinearMap.ker P, B x y ∈ LinearMap.ker P :=
  hP.isAveragingOp_iff_of_isSkewSymmetric

/-- Direct-sum decomposition form of the idempotent averaging criterion on a Hom-Lie algebra. -/
theorem isAveragingOp_projection_homLie_iff {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    [HomBracket.IsHomLie B α] {A₀ A₁ : Submodule K A} (hCompl : IsCompl A₀ A₁)
    (h₀ : ∀ x ∈ A₀, α x ∈ A₀) (h₁ : ∀ x ∈ A₁, α x ∈ A₁) :
    HomBracket.IsAveragingOp B α (A₀.projection A₁ hCompl) ↔
      (∀ x ∈ A₀, ∀ y ∈ A₀, B x y ∈ A₀) ∧ ∀ x ∈ A₀, ∀ y ∈ A₁, B x y ∈ A₁ := by
  rw [(HomBracket.isIdempotentOp_projection hCompl h₀ h₁).isAveragingOp_iff_of_isSkewSymmetric,
    Submodule.range_projection hCompl, Submodule.ker_projection hCompl]

/-- Every idempotent Hom-algebra endomorphism has a Hom-ideal kernel and is averaging. -/
theorem isAveragingOp_of_idempotent_homEnd {B : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (f : HomBracket.Hom B α B α) (hidem : f.toLinearMap ^ 2 = f.toLinearMap) :
    HomBracket.IsTwoSidedHomIdeal B α (LinearMap.ker f.toLinearMap) ∧
      HomBracket.IsAveragingOp B α f.toLinearMap := by
  refine ⟨⟨fun x y hy ↦ ?_, fun x hx y ↦ ?_, fun x hx ↦ ?_⟩,
    f.isAveragingOp_of_idem (by rwa [sq, Module.End.mul_eq_comp] at hidem)⟩
  · rw [LinearMap.mem_ker] at hy ⊢; change f (B x y) = 0
    rw [f.map_bracket, show f y = 0 from hy, map_zero]
  · rw [LinearMap.mem_ker] at hx ⊢; change f (B x y) = 0
    rw [f.map_bracket, show f x = 0 from hx, map_zero, LinearMap.zero_apply]
  · rw [LinearMap.mem_ker] at hx ⊢; change f (α x) = 0
    rw [f.comm_twist, show f x = 0 from hx, map_zero]

/-- Over a field $F$, for $c \neq 0$, $c \cdot P$ is an averaging operator iff $P$ is. -/
theorem isAveragingOp_smul_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] V} {α P : Module.End F V} {c : F} (hc : c ≠ 0) :
    HomBracket.IsAveragingOp B α (c • P) ↔ HomBracket.IsAveragingOp B α P :=
  HomBracket.isAveragingOp_smul_iff_of_isUnit hc.isUnit

end AveragingConstructions

end QDeformedWitt
end Papers.arxiv_2304_00662
