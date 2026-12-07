module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhodjon Arzikulov, Utkirbek Khakimov,
   "On some counterparts of Rickart $*$-algebras", arXiv:2310.11519v4,
   https://arxiv.org/abs/2310.11519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2310_11519.Defs
public import Papers.arxiv_2310_11519.LowDimSemisimple
public import Papers.arxiv_2310_11519.LowDimTables
public import Papers.arxiv_2310_11519.NilpotentTheory

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped NonUnitalAlgEquiv

/-!
# Decomposable vs. Indecomposable Four-Dimensional Almost Inner Rickart Algebras

Formalization of the decomposition Remark from `arXiv:2310.11519v4` ("On some counterparts of
Rickart $*$-algebras", by F. N. Arzikulov and U. I. Khakimov, `main.tex` L463–491), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`RemarkA1 F` (`𝒜₁`)**: the four-dimensional associative algebra on `LinearMap.BilinAlg` with
   basis `{e₁, e₂, n₁, n₂}` and nonzero products `e₁^2 = e₁`, `e₂^2 = e₂`, `e₁ n₁ = n₁`,
   `n₂ e₂ = n₂`, which is an almost inner Rickart algebra decomposing as the direct sum
   `ℬ₁ ⊕ ℬ₂` of two two-sided ideals (`remarkA1B1 F`, `remarkA1B2 F`). Both `ℬ₁` and `ℬ₂`
   satisfy the repaired Theorem 1.4 hypotheses (`IsCompl`, `IsSimpleOneDimAlg`, `IsTwoSided`,
   `IsCommSubalg`, `IsNilpotentSubalg`, `SatisfiesExistentialConditionB`, and `IsPeirce14Basis`),
   while having `N^2 = 0` and failing universal `SatisfiesConditionB` (and correcting `main.tex`
   L475's typo `e₂ n₂ = n₂` in `ℬ₂` to `n₂ e₂ = n₂`, matching `𝒜₁` in L470 and `𝒜₁ = ℬ₁ ⊕ ℬ₂`).
2. **`TableAs419 F` (`𝒜₂ = As₄¹⁹`)**: the four-dimensional indecomposable associative algebra from
   `LowDimTables.lean` with nonzero products `e₁^2 = e₁`, `e₂^2 = e₂`, `n₁ e₁ = n₁`, `e₂ n₁ = n₁`,
   `n₂ e₁ = n₂`. Its nilradical `𝒩 = F n₁ ⊕ F n₂` is almost inner Rickart by Theorem 1.3,
   `𝒜₂` is indecomposable and almost inner Rickart (with `¬ SatisfiesConditionB`), and its
   subalgebras `𝒞₁ = F e₁ ⊕ F n₁ ⊕ F n₂` and `𝒞₂ = F e₂ ⊕ F n₁` satisfy the repaired Theorem 1.4
   hypotheses (`N^2 = 0`, existential Condition (B), `IsPeirce14Basis`) while also failing universal
   `SatisfiesConditionB`.

## Source correspondence

- `main.tex` (`arXiv:2310.11519v4`, L463–491): Decomposition Remark
  (`𝒜₁`, `ℬ₁`, `ℬ₂`, `𝒜₂`, `𝒞₁`, `𝒞₂`).
- See `README.md#formalization-notes` (§4) for the `ℬ₂` multiplication typo (`main.tex` L475
  vs. L470), `N^2 = 0`, and universal Condition (B) failure on `𝒜₁, ℬ₁, ℬ₂, 𝒜₂, 𝒞₁, 𝒞₂`.
-/

public section

namespace Papers.arxiv_2310_11519

/-! ### 1. Subalgebra, Splitting, and Condition (B) Helpers -/

private def mkSubalg₂ {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    (p q : R →ₗ[F] F)
    (hmul : ∀ x y, p x = 0 ∧ q x = 0 → p y = 0 ∧ q y = 0 → p (x * y) = 0 ∧ q (x * y) = 0) :
    NonUnitalSubalgebra F R :=
  { carrier := {x | p x = 0 ∧ q x = 0}, mul_mem' := fun hx hy ↦ hmul _ _ hx hy,
    zero_mem' := ⟨p.map_zero, q.map_zero⟩,
    add_mem' := fun hx hy ↦ by
      simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
      exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩,
    smul_mem' := fun _ _ hx ↦ by
      simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at hx ⊢
      exact ⟨by simp [hx.1], by simp [hx.2]⟩ }

private def mkSubalg₁ {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    (p : R →ₗ[F] F) (hmul : ∀ x y, p x = 0 → p y = 0 → p (x * y) = 0) : NonUnitalSubalgebra F R :=
  { carrier := {x | p x = 0}, mul_mem' := fun hx hy ↦ hmul _ _ hx hy, zero_mem' := p.map_zero,
    add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; simp [hx, hy],
    smul_mem' := fun _ _ hx ↦ by
      simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at hx ⊢; simp [hx] }

@[simp] private theorem mem_mkSubalg₂_iff {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    {p q : R →ₗ[F] F} {hmul} {x : R} : x ∈ mkSubalg₂ p q hmul ↔ p x = 0 ∧ q x = 0 := by
  rw [← NonUnitalSubalgebra.mem_carrier]; rfl

@[simp] private theorem mem_mkSubalg₁_iff {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    {p : R →ₗ[F] F} {hmul} {x : R} : x ∈ mkSubalg₁ p hmul ↔ p x = 0 := by
  rw [← NonUnitalSubalgebra.mem_carrier]; rfl

private def lin {F R : Type*} [CommRing F] [AddCommMonoid R] [Module F R] (f : R → F)
    (h1 : ∀ x y, f (x + y) = f x + f y) (h2 : ∀ r x, f (r • x) = r * f x) : R →ₗ[F] F :=
  ⟨⟨f, h1⟩, h2⟩

@[simp] private theorem lin_apply {F R : Type*} [CommRing F] [AddCommMonoid R] [Module F R]
    (f : R → F) (h1 : ∀ x y, f (x + y) = f x + f y) (h2 : ∀ r x, f (r • x) = r * f x) (x : R) :
    lin f h1 h2 x = f x := rfl

private theorem isCompl_of_split {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    {P Q : NonUnitalSubalgebra F R}
    (hdisj : ∀ x, x ∈ P → x ∈ Q → x = 0) (hcodisj : ∀ x, ∃ p ∈ P, ∃ q ∈ Q, x = p + q) :
    IsCompl P.toSubmodule Q.toSubmodule := by
  rw [isCompl_iff, disjoint_iff, Submodule.eq_bot_iff, codisjoint_iff, Submodule.eq_top_iff']
  exact ⟨fun x hx ↦ hdisj x (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hx).2,
    fun x ↦ by obtain ⟨p, hp, q, hq, rfl⟩ := hcodisj x; exact Submodule.add_mem_sup hp hq⟩

private theorem field_sq_eq_zero_of_mul_mul_eq_zero {F : Type*} [Field F] {x a : F}
    (hx : x ≠ 0) (h : x * (a * a) * x = 0) : a = 0 :=
  ((mul_eq_zero.mp h).resolve_right hx |> mul_eq_zero.mp).resolve_left hx |> mul_self_eq_zero.mp

private theorem diag_mul_self_eq {F : Type*} [Field F] {x a d : F}
    (hd0 : x = 0 → d = 1) (h : x * (a * a) * x = 0) : d * (a * a) * d = a * a := by
  by_cases hx : x = 0
  · rw [hd0 hx, one_mul, mul_one]
  · rw [field_sq_eq_zero_of_mul_mul_eq_zero hx h]; ring

private theorem eb_twoProj_aux {F R : Type*} [Field F] [NonUnitalRing R] [Module F R]
    {S N : NonUnitalSubalgebra F R}
    (diag : F → F → R) (p₁ p₂ : R → F) (hmem : ∀ d₁ d₂, diag d₁ d₂ ∈ S)
    (hidem : ∀ d₁ d₂, d₁ * d₁ = d₁ → d₂ * d₂ = d₂ → IsIdempotentElem (diag d₁ d₂))
    (hN : ∀ a ∈ N, a * a = 0)
    (hS : ∀ x a d₁ d₂, a ∈ S → (p₁ x = 0 → d₁ = 1) → (p₁ x ≠ 0 → d₁ = 0) →
      (p₂ x = 0 → d₂ = 1) → (p₂ x ≠ 0 → d₂ = 0) →
      x * (a * a) * x = 0 → diag d₁ d₂ * (a * a) * diag d₁ d₂ = a * a)
    (hpeirce : ∀ x d₁ d₂ b, p₁ x * d₁ = 0 → p₂ x * d₂ = 0 →
      x * (diag d₁ d₂ * b * diag d₁ d₂) * x = 0) :
    SatisfiesExistentialConditionB S N := by
  classical
  rw [satisfiesExistentialConditionB_iff]; intro x
  let d₁ : F := if p₁ x = 0 then 1 else 0
  let d₂ : F := if p₂ x = 0 then 1 else 0
  have hd₁0 : p₁ x = 0 → d₁ = 1 := fun h ↦ by simp [d₁, h]
  have hd₁ne : p₁ x ≠ 0 → d₁ = 0 := fun h ↦ by simp [d₁, h]
  have hd₂0 : p₂ x = 0 → d₂ = 1 := fun h ↦ by simp [d₂, h]
  have hd₂ne : p₂ x ≠ 0 → d₂ = 0 := fun h ↦ by simp [d₂, h]
  refine ⟨diag d₁ d₂, hmem d₁ d₂, hidem d₁ d₂ (by dsimp [d₁]; split_ifs <;> simp)
    (by dsimp [d₂]; split_ifs <;> simp), ?_⟩
  ext y; simp only [Set.mem_inter_iff, Set.mem_union, mem_sqSet_iff, SetLike.mem_coe,
    mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff]
  refine ⟨fun ⟨hxy, h⟩ ↦ h.elim
      (fun ⟨a, ha, hy⟩ ↦ ⟨⟨a * a, hy ▸ hS x a d₁ d₂ ha hd₁0 hd₁ne hd₂0 hd₂ne (hy ▸ hxy)⟩,
        Or.inl ⟨a, ha, hy⟩⟩)
      (fun ⟨a, ha, hy⟩ ↦ ⟨⟨0, by simp [hy.symm, hN a ha]⟩, Or.inr ⟨a, ha, hy⟩⟩),
    fun ⟨⟨b, hy⟩, h⟩ ↦ by
      subst hy; exact ⟨hpeirce x d₁ d₂ b (by dsimp [d₁]; split_ifs with k <;> simp [k])
        (by dsimp [d₂]; split_ifs with k <;> simp [k]), h⟩⟩

private theorem remark_split_nil_aux {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    (S N : NonUnitalSubalgebra F R)
    (hdisj : ∀ x, x ∈ S → x ∈ N → x = 0) (hcodisj : ∀ x, ∃ s ∈ S, ∃ n ∈ N, x = s + n)
    (hN2 : ∀ a x, x ∈ N → a * x ∈ N ∧ x * a ∈ N) (hNsq : ∀ x y, x ∈ N → y ∈ N → x * y = 0) :
    IsCompl S.toSubmodule N.toSubmodule ∧ IsTwoSided N ∧ IsCommSubalg N ∧ IsNilpotentSubalg N :=
  ⟨isCompl_of_split hdisj hcodisj, isTwoSided_iff.mpr hN2,
    isCommSubalg_iff.mpr fun x hx y hy ↦ by rw [hNsq x y hx hy, hNsq y x hy hx],
    isNilpotentSubalg_iff.mpr ⟨1, fun f hf ↦ by
      rw [prodPow_succ, prodPow_zero]; exact hNsq _ _ (hf 0) (hf 1)⟩⟩

private theorem isAlmostInnerRickart_of_singleIdem {F R : Type*} [Field F] [NonUnitalRing R]
    [Module F R] {S N : NonUnitalSubalgebra F R} (e₁ : R) (he₁S : e₁ ∈ S)
    (he₁id : IsIdempotentElem e₁) (proj : R → F) (hN : ∀ a ∈ N, a * a = 0)
    (hS_zero : ∀ a ∈ S, proj a = 0 → a * a = 0)
    (hx0 : ∀ x : R, proj x = 0 → ∀ a ∈ S, x * (a * a) * x = 0 ∧ e₁ * (a * a) * e₁ = a * a)
    (hxne : ∀ x : R, proj x ≠ 0 → ∀ a ∈ S, x * (a * a) * x = 0 → proj a = 0) :
    SatisfiesExistentialConditionB S N := by
  rw [satisfiesExistentialConditionB_iff]; intro x
  by_cases hx : proj x = 0
  · refine ⟨e₁, he₁S, he₁id, ?_⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_union, mem_sqSet_iff, SetLike.mem_coe,
      mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff]
    refine ⟨fun ⟨_, hmem⟩ ↦ hmem.elim
        (fun ⟨a, ha, hy⟩ ↦ ⟨⟨a * a, hy ▸ (hx0 x hx a ha).2⟩, Or.inl ⟨a, ha, hy⟩⟩)
        (fun ⟨a, ha, hy⟩ ↦ ⟨⟨0, by simp [hy.symm, hN a ha]⟩, Or.inr ⟨a, ha, hy⟩⟩),
      fun ⟨⟨b, hy⟩, hmem⟩ ↦ ?_⟩
    subst hy
    rcases hmem with ⟨a, ha, hba⟩ | ⟨a, ha, hba⟩
    · exact ⟨hba ▸ (hx0 x hx a ha).1, Or.inl ⟨a, ha, hba⟩⟩
    · exact ⟨by rw [← hba, hN a ha]; simp, Or.inr ⟨a, ha, hba⟩⟩
  · refine ⟨0, zero_mem S, by rw [isIdempotentElem_iff, zero_mul], ?_⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_union, mem_sqSet_iff, SetLike.mem_coe,
      mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff, zero_mul]
    exact ⟨fun ⟨hxy, hmem⟩ ↦ hmem.elim
        (fun ⟨a, ha, hy⟩ ↦ ⟨⟨0, by rw [← hy, hS_zero a ha (hxne x hx a ha (hy ▸ hxy))]⟩,
          Or.inl ⟨a, ha, hy⟩⟩)
        (fun ⟨a, ha, hy⟩ ↦ ⟨⟨0, by rw [← hy, hN a ha]⟩, Or.inr ⟨a, ha, hy⟩⟩),
      fun ⟨⟨_, hy⟩, hmem⟩ ↦ by subst hy; exact ⟨by simp, hmem⟩⟩

private theorem peirce14_of_mul_eq_zero {F R ι : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    {N : NonUnitalSubalgebra F R} {e : R} {b : ι → R}
    (hN2 : IsTwoSided N) (hmul0 : ∀ x ∈ N, ∀ y ∈ N, x * y = 0) (hb : ∀ i, b i ∈ N) :
    IsPeirce14Basis N e b := by
  rw [isPeirce14Basis_iff]
  refine ⟨fun i j _ ↦ by rw [hmul0 _ (hb i) _ (hb j), zero_mul],
    fun i j ↦ by rw [hmul0 _ (hb i) _ (hb j), mul_zero, zero_mul]; exact ⟨rfl, rfl⟩,
    fun i j ↦ by
      rw [hmul0 _ (hN2.mul_mem_right (hb i) e) _ (hb j),
        hmul0 _ (hN2.mul_mem_right (hb j) e) _ (hb i), add_zero],
    fun i ↦ ⟨hN2.mul_mem_left e (hb i), hN2.mul_mem_right (hb i) e⟩⟩

private theorem isSimpleOneDimAlg_of_equiv {F R : Type*} [Field F] [NonUnitalRing R] [Module F R]
    (S : NonUnitalSubalgebra F R) (eS : S ≃ₗ[F] F) (e₁ : S) (hne : e₁ * e₁ ≠ 0) :
    IsSimpleOneDimAlg F S :=
  isSimpleOneDimAlg_iff.mpr ⟨by rw [eS.finrank_eq, Module.finrank_self], e₁, e₁, hne⟩

private theorem twoSided_compl_orth {F R : Type*} [CommRing F] [NonUnitalRing R] [Module F R]
    {P Q : NonUnitalSubalgebra F R} (hPQ : IsCompl P.toSubmodule Q.toSubmodule)
    (hP2 : IsTwoSided P) (hQ2 : IsTwoSided Q) {a b : R} (ha : a ∈ P) (hb : b ∈ Q) :
    a * b = 0 ∧ b * a = 0 := by
  have hab : a * b ∈ P.toSubmodule ⊓ Q.toSubmodule :=
    ⟨hP2.mul_mem_right ha b, hQ2.mul_mem_left a hb⟩
  have hba : b * a ∈ P.toSubmodule ⊓ Q.toSubmodule :=
    ⟨hP2.mul_mem_left b ha, hQ2.mul_mem_right hb a⟩
  rw [hPQ.disjoint.eq_bot, Submodule.mem_bot] at hab hba; exact ⟨hab, hba⟩

private theorem not_condB_single_idem {F R : Type*} [Field F] [NonUnitalRing R] [Module F R]
    (S N : NonUnitalSubalgebra F R) (x e : R) (he_id : IsIdempotentElem e) (he_notS : e ∉ S)
    (hx_sq : ∀ y : R, y ∈ sqSet (S : Set R) ∪ sqSet (N : Set R) → (x * y * x = 0 ↔ y = 0))
    (he_sq : ∀ y : R, y ∈ sqSet (S : Set R) ∪ sqSet (N : Set R) →
      ((e * y = y ∧ y * e = y) ↔ y = 0)) :
    ¬ SatisfiesConditionB S N := by
  rw [satisfiesConditionB_iff]
  intro hB
  apply he_notS
  refine hB x e he_id ?_
  ext y
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff_mul_eq he_id]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨(he_sq y hy).mpr ((hx_sq y hy).mp hx), hy⟩,
    fun ⟨hp, hy⟩ ↦ ⟨(hx_sq y hy).mpr ((he_sq y hy).mp hp), hy⟩⟩

/-! ### 2. Decomposable Four-Dimensional Algebra `𝒜₁ = ℬ₁ ⊕ ℬ₂` -/

section RemarkA1Section

/-- Bilinear multiplication map for the 4D decomposable associative algebra `𝒜₁`
(`e₁² = e₁`, `e₂² = e₂`, `e₁ n₁ = n₁`, `n₂ e₂ = n₂`). -/
@[nolint defsWithUnderscore]
def mulRemarkA1 (F : Type*) [CommRing F] :
    (F × F × F × F) →ₗ[F] (F × F × F × F) →ₗ[F] (F × F × F × F) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.1, x.2.1 * y.2.1, x.1 * y.2.2.1, x.2.2.2 * y.2.1)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulRemarkA1 F`. -/
@[simp, grind =] theorem mulRemarkA1_apply {F : Type*} [CommRing F] (x y : F × F × F × F) :
    mulRemarkA1 F x y = (x.1 * y.1, x.2.1 * y.2.1, x.1 * y.2.2.1, x.2.2.2 * y.2.1) := by rfl

/-- Associativity of `mulRemarkA1 F`. -/
theorem mulRemarkA1_isAssociative (F : Type*) [CommRing F] :
    LinearMap.IsAssociative (mulRemarkA1 F) := by
  intro _ _ _; ext <;> simp only [mulRemarkA1_apply] <;> ring

/-- **Remark (`𝒜₁`)**: Four-dimensional decomposable associative algebra over `F` with basis
`{e₁, e₂, n₁, n₂}` and nonzero products `e₁^2 = e₁`, `e₂^2 = e₂`, `e₁ n₁ = n₁`, `n₂ e₂ = n₂`,
realized via `LinearMap.BilinAlg`. -/
@[nolint defsWithUnderscore]
abbrev RemarkA1 (F : Type*) [CommRing F] := LinearMap.BilinAlg (mulRemarkA1 F)

/-- Associative ring structure on `RemarkA1 F`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingRemarkA1 {F : Type*} [CommRing F] : NonUnitalRing (RemarkA1 F) :=
  LinearMap.BilinAlg.nonUnitalRing (mulRemarkA1_isAssociative F)

/-- Dimension formula `Module.finrank F (RemarkA1 F) = 4` over a field `F`. -/
theorem finrank_remarkA1 (F : Type*) [Field F] : Module.finrank F (RemarkA1 F) = 4 := by
  rw [(LinearMap.ofBilinAlg (mulRemarkA1 F)).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self]

/-- Defining basis multiplication table for `𝒜₁`:
`e₁² = e₁`, `e₂² = e₂`, `e₁ n₁ = n₁`, `n₂ e₂ = n₂`, and `n₁ e₁ = 0`, `e₂ n₂ = 0`. -/
theorem remarkA1_basis_mul (F : Type*) [CommRing F] :
    ((⟨(1, 0, 0, 0)⟩ : RemarkA1 F) * ⟨(1, 0, 0, 0)⟩ = ⟨(1, 0, 0, 0)⟩ ∧
      (⟨(0, 1, 0, 0)⟩ : RemarkA1 F) * ⟨(0, 1, 0, 0)⟩ = ⟨(0, 1, 0, 0)⟩ ∧
      (⟨(1, 0, 0, 0)⟩ : RemarkA1 F) * ⟨(0, 0, 1, 0)⟩ = ⟨(0, 0, 1, 0)⟩ ∧
      (⟨(0, 0, 0, 1)⟩ : RemarkA1 F) * ⟨(0, 1, 0, 0)⟩ = ⟨(0, 0, 0, 1)⟩ ∧
      (⟨(0, 0, 1, 0)⟩ : RemarkA1 F) * ⟨(1, 0, 0, 0)⟩ = 0 ∧
      (⟨(0, 1, 0, 0)⟩ : RemarkA1 F) * ⟨(0, 0, 0, 1)⟩ = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- The semisimple subalgebra `F e₁ ⊕ F e₂` of `RemarkA1 F`. -/
@[nolint defsWithUnderscore]
def remarkA1Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (RemarkA1 F) :=
  mkSubalg₂
    (lin (fun x : RemarkA1 F ↦ x.val.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (lin (fun x : RemarkA1 F ↦ x.val.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx hy ↦ by
      simp only [lin_apply, LinearMap.BilinAlg.mul_val, mulRemarkA1_apply] at hx hy ⊢
      exact ⟨by simp [hy.1], by simp [hx.2]⟩)

/-- The commutative nilpotent ideal `F n₁ ⊕ F n₂` of `RemarkA1 F`. -/
@[nolint defsWithUnderscore]
def remarkA1Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (RemarkA1 F) :=
  mkSubalg₂
    (lin (fun x : RemarkA1 F ↦ x.val.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (lin (fun x : RemarkA1 F ↦ x.val.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx _ ↦ by
      simp only [lin_apply, LinearMap.BilinAlg.mul_val, mulRemarkA1_apply] at hx ⊢
      exact ⟨by simp [hx.1], by simp [hx.2]⟩)

/-- Membership characterization for `remarkA1Semisimple`. -/
@[simp, grind =] theorem mem_remarkA1Semisimple_iff {F : Type*} [CommRing F] {x : RemarkA1 F} :
    x ∈ remarkA1Semisimple F ↔ x.val.2.2.1 = 0 ∧ x.val.2.2.2 = 0 := Iff.rfl

/-- Membership characterization for `remarkA1Nil`. -/
@[simp, grind =] theorem mem_remarkA1Nil_iff {F : Type*} [CommRing F] {x : RemarkA1 F} :
    x ∈ remarkA1Nil F ↔ x.val.1 = 0 ∧ x.val.2.1 = 0 := Iff.rfl

/-- The two-dimensional subalgebra `ℬ₁ = F e₁ ⊕ F n₁` of `RemarkA1 F`. -/
@[nolint defsWithUnderscore]
def remarkA1B1 (F : Type*) [CommRing F] : NonUnitalSubalgebra F (RemarkA1 F) :=
  mkSubalg₂
    (lin (fun x : RemarkA1 F ↦ x.val.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (lin (fun x : RemarkA1 F ↦ x.val.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx _ ↦ by
      simp only [lin_apply, LinearMap.BilinAlg.mul_val, mulRemarkA1_apply] at hx ⊢
      exact ⟨by simp [hx.1], by simp [hx.2]⟩)

/-- Membership characterization for `remarkA1B1`. -/
@[simp, grind =] theorem mem_remarkA1B1_iff {F : Type*} [CommRing F] {x : RemarkA1 F} :
    x ∈ remarkA1B1 F ↔ x.val.2.1 = 0 ∧ x.val.2.2.2 = 0 := Iff.rfl

/-- The two-dimensional subalgebra `ℬ₂ = F e₂ ⊕ F n₂` of `RemarkA1 F` (inheriting `n₂ e₂ = n₂`
from `𝒜₁` in `main.tex` L470; see `README.md#formalization-notes` §4 for the L475 typo
`e₂ n₂ = n₂`). -/
@[nolint defsWithUnderscore]
def remarkA1B2 (F : Type*) [CommRing F] : NonUnitalSubalgebra F (RemarkA1 F) :=
  mkSubalg₂
    (lin (fun x : RemarkA1 F ↦ x.val.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (lin (fun x : RemarkA1 F ↦ x.val.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx _ ↦ by
      simp only [lin_apply, LinearMap.BilinAlg.mul_val, mulRemarkA1_apply] at hx ⊢
      exact ⟨by simp [hx.1], by simp [hx.1]⟩)

/-- Membership characterization for `remarkA1B2`. -/
@[simp, grind =] theorem mem_remarkA1B2_iff {F : Type*} [CommRing F] {x : RemarkA1 F} :
    x ∈ remarkA1B2 F ↔ x.val.1 = 0 ∧ x.val.2.2.1 = 0 := Iff.rfl

/-- The one-dimensional simple subalgebra `F e₁` of `remarkA1B1 F`. -/
@[nolint defsWithUnderscore]
def remarkA1B1Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA1B1 F) :=
  mkSubalg₁ (lin (fun x : remarkA1B1 F ↦ x.1.val.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ y _ hy ↦ by
      simp only [lin_apply] at hy ⊢; change (_ * y.1 : RemarkA1 F).val.2.2.1 = 0; simp [hy])

/-- Membership characterization for `remarkA1B1Semisimple`. -/
@[simp, grind =] theorem mem_remarkA1B1Semisimple_iff {F : Type*} [CommRing F]
    {x : remarkA1B1 F} : x ∈ remarkA1B1Semisimple F ↔ x.1.val.2.2.1 = 0 := Iff.rfl

/-- The one-dimensional commutative nilpotent ideal `F n₁` of `remarkA1B1 F`. -/
@[nolint defsWithUnderscore]
def remarkA1B1Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA1B1 F) :=
  mkSubalg₁ (lin (fun x : remarkA1B1 F ↦ x.1.val.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun x _ hx _ ↦ by
      simp only [lin_apply] at hx ⊢; change (x.1 * _ : RemarkA1 F).val.1 = 0; simp [hx])

/-- Membership characterization for `remarkA1B1Nil`. -/
@[simp, grind =] theorem mem_remarkA1B1Nil_iff {F : Type*} [CommRing F]
    {x : remarkA1B1 F} : x ∈ remarkA1B1Nil F ↔ x.1.val.1 = 0 := Iff.rfl

/-- The one-dimensional simple subalgebra `F e₂` of `remarkA1B2 F`. -/
@[nolint defsWithUnderscore]
def remarkA1B2Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA1B2 F) :=
  mkSubalg₁ (lin (fun x : remarkA1B2 F ↦ x.1.val.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun x _ hx _ ↦ by
      simp only [lin_apply] at hx ⊢; change (x.1 * _ : RemarkA1 F).val.2.2.2 = 0; simp [hx])

/-- Membership characterization for `remarkA1B2Semisimple`. -/
@[simp, grind =] theorem mem_remarkA1B2Semisimple_iff {F : Type*} [CommRing F]
    {x : remarkA1B2 F} : x ∈ remarkA1B2Semisimple F ↔ x.1.val.2.2.2 = 0 := Iff.rfl

/-- The one-dimensional commutative nilpotent ideal `F n₂` of `remarkA1B2 F`. -/
@[nolint defsWithUnderscore]
def remarkA1B2Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA1B2 F) :=
  mkSubalg₁ (lin (fun x : remarkA1B2 F ↦ x.1.val.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun x _ hx _ ↦ by
      simp only [lin_apply] at hx ⊢; change (x.1 * _ : RemarkA1 F).val.2.1 = 0; simp [hx])

/-- Membership characterization for `remarkA1B2Nil`. -/
@[simp, grind =] theorem mem_remarkA1B2Nil_iff {F : Type*} [CommRing F]
    {x : remarkA1B2 F} : x ∈ remarkA1B2Nil F ↔ x.1.val.2.1 = 0 := Iff.rfl

/-- Direct-product equivalence `RemarkA1 F ≃ₙₐ[F] ↥(remarkA1B1 F) × ↥(remarkA1B2 F)` realizing the
decomposition `𝒜₁ = ℬ₁ ⊕ ℬ₂`. -/
@[nolint defsWithUnderscore]
def remarkA1ProdEquiv (F : Type*) [CommRing F] :
    RemarkA1 F ≃ₙₐ[F] ↥(remarkA1B1 F) × ↥(remarkA1B2 F) :=
  { toFun := fun x ↦ (⟨⟨(x.val.1, 0, x.val.2.2.1, 0)⟩, ⟨rfl, rfl⟩⟩,
      ⟨⟨(0, x.val.2.1, 0, x.val.2.2.2)⟩, ⟨rfl, rfl⟩⟩),
    invFun := fun p ↦ p.1.1 + p.2.1,
    left_inv := fun _ ↦ by ext <;> simp,
    right_inv := fun p ↦ by
      have h1 := mem_remarkA1B1_iff.mp p.1.2; have h2 := mem_remarkA1B2_iff.mp p.2.2
      ext <;> simp [h1.1, h1.2, h2.1, h2.2],
    map_mul' := fun _ _ ↦ by ext <;> simp,
    map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Properties of **Remark (`𝒜₁`, `ℬ₁`, `ℬ₂`)**: `RemarkA1 F` decomposes as `S ⊕ N` and as the
direct sum `ℬ₁ ⊕ ℬ₂` of two two-sided ideals; `𝒜₁`, `ℬ₁`, and `ℬ₂` all satisfy Condition (A) and
existential Condition (B), `ℬ₁` and `ℬ₂` satisfy all repaired Theorem 1.4 hypotheses
(`IsCompl`, `IsSimpleOneDimAlg`, `IsTwoSided`, `IsCommSubalg`, `IsNilpotentSubalg`, `N² = 0`, and
`IsPeirce14Basis`), while `𝒜₁`, `ℬ₁`, and `ℬ₂` all fail universal `SatisfiesConditionB`. -/
theorem remarkA1_properties (F : Type*) [Field F] :
    (IsCompl (remarkA1Semisimple F).toSubmodule (remarkA1Nil F).toSubmodule ∧
      IsTwoSided (remarkA1Nil F) ∧ IsCommSubalg (remarkA1Nil F) ∧
      IsNilpotentSubalg (remarkA1Nil F) ∧
      IsAlmostInnerRickart (remarkA1Semisimple F) (remarkA1Nil F) ∧
      SatisfiesExistentialConditionB (remarkA1Semisimple F) (remarkA1Nil F) ∧
      ¬ SatisfiesConditionB (remarkA1Semisimple F) (remarkA1Nil F)) ∧
    (IsCompl (remarkA1B1 F).toSubmodule (remarkA1B2 F).toSubmodule ∧
      IsTwoSided (remarkA1B1 F) ∧ IsTwoSided (remarkA1B2 F) ∧
      (∀ a ∈ remarkA1B1 F, ∀ b ∈ remarkA1B2 F, a * b = 0 ∧ b * a = 0)) ∧
    (IsCompl (remarkA1B1Semisimple F).toSubmodule (remarkA1B1Nil F).toSubmodule ∧
      IsSimpleOneDimAlg F (remarkA1B1Semisimple F) ∧
      IsTwoSided (remarkA1B1Nil F) ∧ IsCommSubalg (remarkA1B1Nil F) ∧
      IsNilpotentSubalg (remarkA1B1Nil F) ∧
      (∀ x ∈ remarkA1B1Nil F, ∀ y ∈ remarkA1B1Nil F, x * y = 0) ∧
      IsPeirce14Basis (remarkA1B1Nil F)
        (⟨⟨(1, 0, 0, 0)⟩, mem_remarkA1B1_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA1B1 F)
        (fun _ : Fin 1 ↦
          (⟨⟨(0, 0, 1, 0)⟩, mem_remarkA1B1_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA1B1 F)) ∧
      IsAlmostInnerRickart (remarkA1B1Semisimple F) (remarkA1B1Nil F) ∧
      SatisfiesExistentialConditionB (remarkA1B1Semisimple F) (remarkA1B1Nil F) ∧
      ¬ SatisfiesConditionB (remarkA1B1Semisimple F) (remarkA1B1Nil F)) ∧
    (IsCompl (remarkA1B2Semisimple F).toSubmodule (remarkA1B2Nil F).toSubmodule ∧
      IsSimpleOneDimAlg F (remarkA1B2Semisimple F) ∧
      IsTwoSided (remarkA1B2Nil F) ∧ IsCommSubalg (remarkA1B2Nil F) ∧
      IsNilpotentSubalg (remarkA1B2Nil F) ∧
      (∀ x ∈ remarkA1B2Nil F, ∀ y ∈ remarkA1B2Nil F, x * y = 0) ∧
      IsPeirce14Basis (remarkA1B2Nil F)
        (⟨⟨(0, 1, 0, 0)⟩, mem_remarkA1B2_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA1B2 F)
        (fun _ : Fin 1 ↦
          (⟨⟨(0, 0, 0, 1)⟩, mem_remarkA1B2_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA1B2 F)) ∧
      IsAlmostInnerRickart (remarkA1B2Semisimple F) (remarkA1B2Nil F) ∧
      SatisfiesExistentialConditionB (remarkA1B2Semisimple F) (remarkA1B2Nil F) ∧
      ¬ SatisfiesConditionB (remarkA1B2Semisimple F) (remarkA1B2Nil F)) := by
  have hEB : SatisfiesExistentialConditionB (remarkA1Semisimple F) (remarkA1Nil F) :=
    eb_twoProj_aux (fun c₁ c₂ ↦ (⟨(c₁, c₂, 0, 0)⟩ : RemarkA1 F))
      (fun x ↦ x.val.1) (fun x ↦ x.val.2.1)
      (fun _ _ ↦ mem_remarkA1Semisimple_iff.mpr ⟨rfl, rfl⟩)
      (fun _ _ h₁ h₂ ↦ by rw [isIdempotentElem_iff]; ext <;> simp [h₁, h₂])
      (fun _ ha ↦ by rw [mem_remarkA1Nil_iff] at ha; ext <;> simp [ha.1, ha.2])
      (fun x a d₁ d₂ ha hd₁0 _ hd₂0 _ hxy ↦ by
        rw [mem_remarkA1Semisimple_iff] at ha
        ext
        · exact diag_mul_self_eq hd₁0 (by
            simpa only [LinearMap.BilinAlg.mul_val, mulRemarkA1_apply,
              LinearMap.BilinAlg.zero_val, Prod.fst_zero]
            using congrArg (fun z : RemarkA1 F ↦ z.val.1) hxy)
        · exact diag_mul_self_eq hd₂0 (by
            simpa only [LinearMap.BilinAlg.mul_val, mulRemarkA1_apply,
              LinearMap.BilinAlg.zero_val, Prod.snd_zero, Prod.fst_zero]
            using congrArg (fun z : RemarkA1 F ↦ z.val.2.1) hxy)
        · simp [ha.1]
        · simp [ha.2])
      (fun x d₁ d₂ b h1 h2 ↦ by
        ext <;> simp only [LinearMap.BilinAlg.mul_val, mulRemarkA1_apply,
          LinearMap.BilinAlg.zero_val, Prod.fst_zero, Prod.snd_zero]
        · calc x.val.1 * (d₁ * b.val.1 * d₁) * x.val.1 =
              (x.val.1 * d₁) * (b.val.1 * d₁ * x.val.1) := by ring
            _ = 0 := by rw [h1, zero_mul]
        · calc x.val.2.1 * (d₂ * b.val.2.1 * d₂) * x.val.2.1 =
              (x.val.2.1 * d₂) * (b.val.2.1 * d₂ * x.val.2.1) := by ring
            _ = 0 := by rw [h2, zero_mul]
        · calc x.val.1 * (d₁ * b.val.1 * d₁) * x.val.2.2.1 =
              (x.val.1 * d₁) * (b.val.1 * d₁ * x.val.2.2.1) := by ring
            _ = 0 := by rw [h1, zero_mul]
        · calc x.val.2.2.2 * (d₂ * b.val.2.1 * d₂) * x.val.2.1 =
              x.val.2.2.2 * d₂ * b.val.2.1 * (x.val.2.1 * d₂) := by ring
            _ = 0 := by rw [h2, mul_zero])
  obtain ⟨hc, h2, hcomm, hnil⟩ := remark_split_nil_aux (remarkA1Semisimple F) (remarkA1Nil F)
    (fun _ hS hN ↦ by
      rw [mem_remarkA1Semisimple_iff] at hS; rw [mem_remarkA1Nil_iff] at hN
      ext <;> simp [hS.1, hS.2, hN.1, hN.2])
    (fun x ↦ ⟨⟨(x.val.1, x.val.2.1, 0, 0)⟩, ⟨rfl, rfl⟩,
      ⟨(0, 0, x.val.2.2.1, x.val.2.2.2)⟩, ⟨rfl, rfl⟩, by ext <;> simp⟩)
    (fun _ _ hx ↦ by
      rw [mem_remarkA1Nil_iff] at hx ⊢
      exact ⟨⟨by simp [hx.1], by simp [hx.2]⟩, ⟨by simp [hx.1], by simp [hx.2]⟩⟩)
    (fun _ _ hx hy ↦ by
      rw [mem_remarkA1Nil_iff] at hx hy; ext <;> simp [hx.1, hy.2])
  have hnotB_A1 : ¬ SatisfiesConditionB (remarkA1Semisimple F) (remarkA1Nil F) := by
    rw [satisfiesConditionB_iff]; intro hB
    have hid : IsIdempotentElem (⟨(1, 0, 1, 0)⟩ : RemarkA1 F) := by
      rw [isIdempotentElem_iff]; ext <;> simp
    have heq :
        innerQuadAnn ({(⟨(1, 1, 0, 0)⟩ : RemarkA1 F)} : Set (RemarkA1 F)) ∩
          (sqSet (remarkA1Semisimple F : Set (RemarkA1 F)) ∪
            sqSet (remarkA1Nil F : Set (RemarkA1 F))) =
        peirceCorner (⟨(1, 0, 1, 0)⟩ : RemarkA1 F) ∩
          (sqSet (remarkA1Semisimple F : Set (RemarkA1 F)) ∪
            sqSet (remarkA1Nil F : Set (RemarkA1 F))) := by
      ext y
      simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff_mul_eq hid,
        Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_remarkA1Semisimple_iff,
        mem_remarkA1Nil_iff]
      constructor
      · rintro ⟨hx, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
        · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
            simpa using congrArg (fun z : RemarkA1 F ↦ z.val.1) hx)
          have ha2 : a.val.2.1 = 0 := mul_self_eq_zero.mp (by
            simpa using congrArg (fun z : RemarkA1 F ↦ z.val.2.1) hx)
          have ha0 : a = 0 := by ext <;> simp [ha.1, ha.2, ha1, ha2]
          subst ha0; exact ⟨⟨by simp, by simp⟩, Or.inl ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
        · have ha0 : a * a = 0 := by ext <;> simp [ha.1, ha.2]
          rw [ha0]; exact ⟨⟨by simp, by simp⟩, Or.inr ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
      · rintro ⟨⟨hyl, hyr⟩, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
        · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
            simpa [ha.1] using congrArg (fun z : RemarkA1 F ↦ z.val.2.2.1) hyr)
          have ha2 : a.val.2.1 = 0 := mul_self_eq_zero.mp (by
            simpa using congrArg (fun z : RemarkA1 F ↦ z.val.2.1) hyl)
          have ha0 : a = 0 := by ext <;> simp [ha.1, ha.2, ha1, ha2]
          subst ha0; exact ⟨by simp, Or.inl ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
        · have ha0 : a * a = 0 := by ext <;> simp [ha.1, ha.2]
          rw [ha0]; exact ⟨by simp, Or.inr ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
    exact one_ne_zero (mem_remarkA1Semisimple_iff.mp
      (hB ⟨(1, 1, 0, 0)⟩ ⟨(1, 0, 1, 0)⟩ hid heq)).1
  have hB1_compl_props :=
    remark_split_nil_aux (remarkA1B1Semisimple F) (remarkA1B1Nil F)
      (fun x hS hN ↦ Subtype.ext (by
        have hx := mem_remarkA1B1_iff.mp x.2
        have hs := mem_remarkA1B1Semisimple_iff.mp hS; have hn := mem_remarkA1B1Nil_iff.mp hN
        ext <;> simp [hx.1, hx.2, hs, hn]))
      (fun x ↦ ⟨⟨⟨(x.1.val.1, 0, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl,
        ⟨⟨(0, 0, x.1.val.2.2.1, 0)⟩, ⟨rfl, rfl⟩⟩, rfl, Subtype.ext (by
          have hx := mem_remarkA1B1_iff.mp x.2; ext <;> simp [hx.1, hx.2])⟩)
      (fun a x hx ↦ by
        have hx1 : x.1.val.1 = 0 := mem_remarkA1B1Nil_iff.mp hx
        have ha := mem_remarkA1B1_iff.mp a.2
        exact ⟨mem_remarkA1B1Nil_iff.mpr (by change (a.1 * x.1).val.1 = 0; simp [hx1]),
          mem_remarkA1B1Nil_iff.mpr (by change (x.1 * a.1).val.1 = 0; simp [hx1])⟩)
      (fun x y hx _ ↦ Subtype.ext (by
        have hx1 : x.1.val.1 = 0 := mem_remarkA1B1Nil_iff.mp hx
        have hxb := mem_remarkA1B1_iff.mp x.2; have hyb := mem_remarkA1B1_iff.mp y.2
        ext <;> simp [hx1, hxb.1, hxb.2, hyb.1]))
  have hB1_eS : remarkA1B1Semisimple F ≃ₗ[F] F :=
    { toFun := fun z ↦ z.1.1.val.1,
      invFun := fun c ↦ ⟨⟨⟨(c, 0, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl⟩,
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (by
        have hb := mem_remarkA1B1_iff.mp z.1.2; have hs := mem_remarkA1B1Semisimple_iff.mp z.2
        ext <;> simp [hb.1, hb.2, hs])),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hB1_simple : IsSimpleOneDimAlg F (remarkA1B1Semisimple F) :=
    isSimpleOneDimAlg_of_equiv (remarkA1B1Semisimple F) hB1_eS
      ⟨⟨⟨(1, 0, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl⟩
      (fun h ↦ by
        have h1 := congrArg (fun z : remarkA1B1Semisimple F ↦ z.1.1.val.1) h
        change (⟨(1, 0, 0, 0)⟩ * ⟨(1, 0, 0, 0)⟩ : RemarkA1 F).val.1 = 0 at h1
        simp at h1)
  have hB1_mul0 : ∀ x ∈ remarkA1B1Nil F, ∀ y ∈ remarkA1B1Nil F, x * y = 0 := fun x hx y _ ↦
    Subtype.ext (by
      have hx1 := mem_remarkA1B1Nil_iff.mp hx
      have hxb := mem_remarkA1B1_iff.mp x.2; have hyb := mem_remarkA1B1_iff.mp y.2
      ext <;> simp [hx1, hxb.1, hxb.2, hyb.1])
  have hB1_peirce := peirce14_of_mul_eq_zero (e := (⟨⟨(1, 0, 0, 0)⟩, ⟨rfl, rfl⟩⟩ : remarkA1B1 F))
    (b := fun _ : Fin 1 ↦ (⟨⟨(0, 0, 1, 0)⟩, ⟨rfl, rfl⟩⟩ : remarkA1B1 F))
    hB1_compl_props.2.1 hB1_mul0 (fun _ ↦ mem_remarkA1B1Nil_iff.mpr rfl)
  have hB1_EB : SatisfiesExistentialConditionB (remarkA1B1Semisimple F) (remarkA1B1Nil F) :=
    isAlmostInnerRickart_of_singleIdem (R := remarkA1B1 F)
      ⟨⟨(1, 0, 0, 0)⟩, ⟨rfl, rfl⟩⟩ rfl
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp) (fun z ↦ z.1.val.1)
      (fun a ha ↦ Subtype.ext (by
        have hb := mem_remarkA1B1_iff.mp a.2; have ha1 := mem_remarkA1B1Nil_iff.mp ha
        ext <;> simp [ha1, hb.1, hb.2]))
      (fun a ha ha0 ↦ Subtype.ext (by
        have hb := mem_remarkA1B1_iff.mp a.2; have hn := mem_remarkA1B1Semisimple_iff.mp ha
        ext <;> simp [ha0, hn, hb.1, hb.2]))
      (fun x hx a ha ↦ ⟨Subtype.ext (by
          have hb := mem_remarkA1B1_iff.mp x.2; ext <;> simp [hx, hb.1, hb.2]),
        Subtype.ext (by
          have hb := mem_remarkA1B1_iff.mp a.2; have hn := mem_remarkA1B1Semisimple_iff.mp ha
          ext <;> simp [hn, hb.1, hb.2])⟩)
      (fun x hx a _ hxy ↦ field_sq_eq_zero_of_mul_mul_eq_zero hx (by
        have h := congrArg (fun z : remarkA1B1 F ↦ z.1.val.1) hxy
        change x.1.val.1 * (a.1.val.1 * a.1.val.1) * x.1.val.1 = 0 at h; exact h))
  have hB1_notB : ¬ SatisfiesConditionB (remarkA1B1Semisimple F) (remarkA1B1Nil F) :=
    not_condB_single_idem (remarkA1B1Semisimple F) (remarkA1B1Nil F)
      ⟨⟨(1, 0, 0, 0)⟩, ⟨rfl, rfl⟩⟩ ⟨⟨(1, 0, 1, 0)⟩, ⟨rfl, rfl⟩⟩
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp)
      (fun h ↦ one_ne_zero (mem_remarkA1B1Semisimple_iff.mp h))
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA1B1_iff.mp a.2; have hs := mem_remarkA1B1Semisimple_iff.mp ha
          exact ⟨fun h ↦ by
            have h1 : a.1.val.1 * a.1.val.1 = 0 := by
              simpa using congrArg (fun z : remarkA1B1 F ↦ z.1.val.1) h
            have ha1 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha1, hs, hb.1, hb.2]),
            fun h ↦ by rw [h, mul_zero, zero_mul]⟩
        · have ha1 := mem_remarkA1B1Nil_iff.mp ha; have hb := mem_remarkA1B1_iff.mp a.2
          have ha2 : a * a = 0 := Subtype.ext (by ext <;> simp [ha1, hb.1, hb.2])
          exact ⟨fun _ ↦ ha2, fun _ ↦ by rw [ha2, mul_zero, zero_mul]⟩)
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA1B1_iff.mp a.2; have hs := mem_remarkA1B1Semisimple_iff.mp ha
          exact ⟨fun ⟨_, hr⟩ ↦ by
            have h1 : a.1.val.1 * a.1.val.1 = 0 := by
              simpa [hs] using congrArg (fun z : remarkA1B1 F ↦ z.1.val.2.2.1) hr
            have ha1 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha1, hs, hb.1, hb.2]),
            fun h ↦ by rw [h, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩
        · have ha1 := mem_remarkA1B1Nil_iff.mp ha; have hb := mem_remarkA1B1_iff.mp a.2
          have ha2 : a * a = 0 := Subtype.ext (by ext <;> simp [ha1, hb.1, hb.2])
          exact ⟨fun _ ↦ ha2, fun _ ↦ by rw [ha2, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩)
  have hB2_compl_props :=
    remark_split_nil_aux (remarkA1B2Semisimple F) (remarkA1B2Nil F)
      (fun x hS hN ↦ Subtype.ext (by
        have hx := mem_remarkA1B2_iff.mp x.2
        have hs := mem_remarkA1B2Semisimple_iff.mp hS; have hn := mem_remarkA1B2Nil_iff.mp hN
        ext <;> simp [hx.1, hx.2, hs, hn]))
      (fun x ↦ ⟨⟨⟨(0, x.1.val.2.1, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl,
        ⟨⟨(0, 0, 0, x.1.val.2.2.2)⟩, ⟨rfl, rfl⟩⟩, rfl, Subtype.ext (by
          have hx := mem_remarkA1B2_iff.mp x.2; ext <;> simp [hx.1, hx.2])⟩)
      (fun a x hx ↦ by
        have hx2 := mem_remarkA1B2Nil_iff.mp hx; have ha := mem_remarkA1B2_iff.mp a.2
        exact ⟨mem_remarkA1B2Nil_iff.mpr (by change (a.1 * x.1).val.2.1 = 0; simp [hx2]),
          mem_remarkA1B2Nil_iff.mpr (by change (x.1 * a.1).val.2.1 = 0; simp [hx2])⟩)
      (fun x y hx hy ↦ Subtype.ext (by
        have hx2 := mem_remarkA1B2Nil_iff.mp hx; have hy2 := mem_remarkA1B2Nil_iff.mp hy
        have hxb := mem_remarkA1B2_iff.mp x.2; have hyb := mem_remarkA1B2_iff.mp y.2
        ext <;> simp [hx2, hy2, hxb.1, hyb.1]))
  have hB2_eS : remarkA1B2Semisimple F ≃ₗ[F] F :=
    { toFun := fun z ↦ z.1.1.val.2.1,
      invFun := fun c ↦ ⟨⟨⟨(0, c, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl⟩,
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (by
        have hb := mem_remarkA1B2_iff.mp z.1.2; have hs := mem_remarkA1B2Semisimple_iff.mp z.2
        ext <;> simp [hb.1, hb.2, hs])),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hB2_simple : IsSimpleOneDimAlg F (remarkA1B2Semisimple F) :=
    isSimpleOneDimAlg_of_equiv (remarkA1B2Semisimple F) hB2_eS
      ⟨⟨⟨(0, 1, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl⟩
      (fun h ↦ by
        have h1 := congrArg (fun z : remarkA1B2Semisimple F ↦ z.1.1.val.2.1) h
        change (⟨(0, 1, 0, 0)⟩ * ⟨(0, 1, 0, 0)⟩ : RemarkA1 F).val.2.1 = 0 at h1
        simp at h1)
  have hB2_mul0 : ∀ x ∈ remarkA1B2Nil F, ∀ y ∈ remarkA1B2Nil F, x * y = 0 := fun x hx y hy ↦
    Subtype.ext (by
      have hx2 := mem_remarkA1B2Nil_iff.mp hx; have hy2 := mem_remarkA1B2Nil_iff.mp hy
      have hxb := mem_remarkA1B2_iff.mp x.2; have hyb := mem_remarkA1B2_iff.mp y.2
      ext <;> simp [hx2, hy2, hxb.1, hyb.1])
  have hB2_peirce := peirce14_of_mul_eq_zero (e := (⟨⟨(0, 1, 0, 0)⟩, ⟨rfl, rfl⟩⟩ : remarkA1B2 F))
    (b := fun _ : Fin 1 ↦ (⟨⟨(0, 0, 0, 1)⟩, ⟨rfl, rfl⟩⟩ : remarkA1B2 F))
    hB2_compl_props.2.1 hB2_mul0 (fun _ ↦ mem_remarkA1B2Nil_iff.mpr rfl)
  have hB2_EB : SatisfiesExistentialConditionB (remarkA1B2Semisimple F) (remarkA1B2Nil F) :=
    isAlmostInnerRickart_of_singleIdem (R := remarkA1B2 F)
      ⟨⟨(0, 1, 0, 0)⟩, ⟨rfl, rfl⟩⟩ rfl
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp) (fun z ↦ z.1.val.2.1)
      (fun a ha ↦ Subtype.ext (by
        have hb := mem_remarkA1B2_iff.mp a.2; have ha2 := mem_remarkA1B2Nil_iff.mp ha
        ext <;> simp [ha2, hb.1, hb.2]))
      (fun a ha ha0 ↦ Subtype.ext (by
        have hb := mem_remarkA1B2_iff.mp a.2; have hn := mem_remarkA1B2Semisimple_iff.mp ha
        ext <;> simp [ha0, hn, hb.1, hb.2]))
      (fun x hx a ha ↦ ⟨Subtype.ext (by
          have hb := mem_remarkA1B2_iff.mp x.2; ext <;> simp [hx, hb.1, hb.2]),
        Subtype.ext (by
          have hb := mem_remarkA1B2_iff.mp a.2; have hn := mem_remarkA1B2Semisimple_iff.mp ha
          ext <;> simp [hn, hb.1, hb.2])⟩)
      (fun x hx a _ hxy ↦ field_sq_eq_zero_of_mul_mul_eq_zero hx (by
        have h := congrArg (fun z : remarkA1B2 F ↦ z.1.val.2.1) hxy
        change x.1.val.2.1 * (a.1.val.2.1 * a.1.val.2.1) * x.1.val.2.1 = 0 at h; exact h))
  have hB2_notB : ¬ SatisfiesConditionB (remarkA1B2Semisimple F) (remarkA1B2Nil F) :=
    not_condB_single_idem (remarkA1B2Semisimple F) (remarkA1B2Nil F)
      ⟨⟨(0, 1, 0, 0)⟩, ⟨rfl, rfl⟩⟩ ⟨⟨(0, 1, 0, 1)⟩, ⟨rfl, rfl⟩⟩
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp)
      (fun h ↦ one_ne_zero (mem_remarkA1B2Semisimple_iff.mp h))
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA1B2_iff.mp a.2; have hs := mem_remarkA1B2Semisimple_iff.mp ha
          exact ⟨fun h ↦ by
            have h1 : a.1.val.2.1 * a.1.val.2.1 = 0 := by
              simpa using congrArg (fun z : remarkA1B2 F ↦ z.1.val.2.1) h
            have ha2 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha2, hs, hb.1, hb.2]),
            fun h ↦ by rw [h, mul_zero, zero_mul]⟩
        · have ha2 := mem_remarkA1B2Nil_iff.mp ha; have hb := mem_remarkA1B2_iff.mp a.2
          have ha2' : a * a = 0 := Subtype.ext (by ext <;> simp [ha2, hb.1, hb.2])
          exact ⟨fun _ ↦ ha2', fun _ ↦ by rw [ha2', mul_zero, zero_mul]⟩)
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA1B2_iff.mp a.2; have hs := mem_remarkA1B2Semisimple_iff.mp ha
          exact ⟨fun ⟨hl, _⟩ ↦ by
            have h1 : a.1.val.2.1 * a.1.val.2.1 = 0 := by
              simpa [hs] using congrArg (fun z : remarkA1B2 F ↦ z.1.val.2.2.2) hl
            have ha2 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha2, hs, hb.1, hb.2]),
            fun h ↦ by rw [h, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩
        · have ha2 := mem_remarkA1B2Nil_iff.mp ha; have hb := mem_remarkA1B2_iff.mp a.2
          have ha2' : a * a = 0 := Subtype.ext (by ext <;> simp [ha2, hb.1, hb.2])
          exact ⟨fun _ ↦ ha2', fun _ ↦ by rw [ha2', mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩)
  refine ⟨⟨hc, h2, hcomm, hnil, hEB.isAlmostInnerRickart, hEB, hnotB_A1⟩,
    ⟨isCompl_of_split (P := remarkA1B1 F) (Q := remarkA1B2 F)
      (fun _ ha hb ↦ by
        rw [mem_remarkA1B1_iff] at ha; rw [mem_remarkA1B2_iff] at hb
        ext <;> simp [ha.1, ha.2, hb.1, hb.2])
      (fun x ↦ ⟨⟨(x.val.1, 0, x.val.2.2.1, 0)⟩, ⟨rfl, rfl⟩,
        ⟨(0, x.val.2.1, 0, x.val.2.2.2)⟩, ⟨rfl, rfl⟩, by ext <;> simp⟩),
    isTwoSided_iff.mpr fun _ _ hx ↦ by
      rw [mem_remarkA1B1_iff] at hx ⊢
      exact ⟨⟨by simp [hx.1], by simp [hx.1]⟩, ⟨by simp [hx.1], by simp [hx.2]⟩⟩,
    isTwoSided_iff.mpr fun _ _ hx ↦ by
      rw [mem_remarkA1B2_iff] at hx ⊢
      exact ⟨⟨by simp [hx.1], by simp [hx.2]⟩, ⟨by simp [hx.1], by simp [hx.1]⟩⟩,
    fun _ ha _ hb ↦ by
      rw [mem_remarkA1B1_iff] at ha; rw [mem_remarkA1B2_iff] at hb
      exact ⟨by ext <;> simp [ha.1, ha.2, hb.1, hb.2], by ext <;> simp [ha.1, hb.1]⟩⟩,
    ⟨hB1_compl_props.1, hB1_simple, hB1_compl_props.2.1, hB1_compl_props.2.2.1,
      hB1_compl_props.2.2.2, hB1_mul0, hB1_peirce, hB1_EB.isAlmostInnerRickart, hB1_EB, hB1_notB⟩,
    ⟨hB2_compl_props.1, hB2_simple, hB2_compl_props.2.1, hB2_compl_props.2.2.1,
      hB2_compl_props.2.2.2, hB2_mul0, hB2_peirce, hB2_EB.isAlmostInnerRickart, hB2_EB, hB2_notB⟩⟩

end RemarkA1Section

/-! ### 3. Indecomposable Four-Dimensional Algebra `𝒜₂ = As₄¹⁹` with Subalgebras `𝒞₁`, `𝒞₂` -/

section RemarkA2Section

/-- Dimension formula `Module.finrank F (TableAs419 F) = 4` over a field `F`. -/
theorem finrank_tableAs419 (F : Type*) [Field F] : Module.finrank F (TableAs419 F) = 4 := by
  rw [(LinearMap.ofBilinAlg (mulAs419 F)).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self]

/-- Defining basis multiplication table for `𝒜₂ = As₄¹⁹`:
`e₁² = e₁`, `e₂² = e₂`, `n₁ e₁ = n₁`, `e₂ n₁ = n₁`, and `n₂ e₁ = n₂`. -/
theorem tableAs419_basis_mul (F : Type*) [CommRing F] :
    ((⟨(1, 0, 0, 0)⟩ : TableAs419 F) * ⟨(1, 0, 0, 0)⟩ = ⟨(1, 0, 0, 0)⟩ ∧
      (⟨(0, 1, 0, 0)⟩ : TableAs419 F) * ⟨(0, 1, 0, 0)⟩ = ⟨(0, 1, 0, 0)⟩ ∧
      (⟨(0, 0, 1, 0)⟩ : TableAs419 F) * ⟨(1, 0, 0, 0)⟩ = ⟨(0, 0, 1, 0)⟩ ∧
      (⟨(0, 1, 0, 0)⟩ : TableAs419 F) * ⟨(0, 0, 1, 0)⟩ = ⟨(0, 0, 1, 0)⟩ ∧
      (⟨(0, 0, 0, 1)⟩ : TableAs419 F) * ⟨(1, 0, 0, 0)⟩ = ⟨(0, 0, 0, 1)⟩ ∧
      (⟨(1, 0, 0, 0)⟩ : TableAs419 F) * ⟨(0, 0, 1, 0)⟩ = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- `TableAs419 F` (`As₄¹⁹`) fails universal Condition (B), witnessed at `x = e₁ + e₂` and
idempotent `e = e₁ + n₁ ∉ tableAs419Semisimple F`. -/
theorem not_satisfiesConditionB_tableAs419 (F : Type*) [Field F] :
    ¬ SatisfiesConditionB (tableAs419Semisimple F) (tableAs419Nil F) := by
  rw [satisfiesConditionB_iff]
  intro hB
  have hid : IsIdempotentElem (⟨(1, 0, 1, 0)⟩ : TableAs419 F) := by
    rw [isIdempotentElem_iff]; ext <;> simp
  have heq :
      innerQuadAnn ({(⟨(1, 1, 0, 0)⟩ : TableAs419 F)} : Set (TableAs419 F)) ∩
        (sqSet (tableAs419Semisimple F : Set (TableAs419 F)) ∪
          sqSet (tableAs419Nil F : Set (TableAs419 F))) =
      peirceCorner (⟨(1, 0, 1, 0)⟩ : TableAs419 F) ∩
        (sqSet (tableAs419Semisimple F : Set (TableAs419 F)) ∪
          sqSet (tableAs419Nil F : Set (TableAs419 F))) := by
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff_mul_eq hid,
      Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_tableAs419Semisimple_iff,
      mem_tableAs419Nil_iff]
    constructor
    · rintro ⟨hx, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa using congrArg (fun z : TableAs419 F ↦ z.val.1) hx)
        have ha2 : a.val.2.1 = 0 := mul_self_eq_zero.mp (by
          simpa using congrArg (fun z : TableAs419 F ↦ z.val.2.1) hx)
        have ha0 : a = 0 := by ext <;> simp [ha.1, ha.2, ha1, ha2]
        subst ha0; exact ⟨⟨by simp, by simp⟩, Or.inl ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha.1, ha.2]
        rw [ha0]; exact ⟨⟨by simp, by simp⟩, Or.inr ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
    · rintro ⟨⟨hyl, hyr⟩, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · have ha1 : a.val.1 = 0 := mul_self_eq_zero.mp (by
          simpa [ha.1] using congrArg (fun z : TableAs419 F ↦ z.val.2.2.1) hyl)
        have ha2 : a.val.2.1 = 0 := mul_self_eq_zero.mp (by
          simpa [ha.2] using congrArg (fun z : TableAs419 F ↦ z.val.2.1) hyr)
        have ha0 : a = 0 := by ext <;> simp [ha.1, ha.2, ha1, ha2]
        subst ha0; exact ⟨by simp, Or.inl ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
      · have ha0 : a * a = 0 := by ext <;> simp [ha.1, ha.2]
        rw [ha0]; exact ⟨by simp, Or.inr ⟨0, ⟨rfl, rfl⟩, by simp⟩⟩
  have hmem := hB ⟨(1, 1, 0, 0)⟩ ⟨(1, 0, 1, 0)⟩ hid heq
  rw [mem_tableAs419Semisimple_iff] at hmem
  exact one_ne_zero hmem.1

/-- The three-dimensional subalgebra `𝒞₁ = F e₁ ⊕ F n₁ ⊕ F n₂` of `TableAs419 F`. -/
@[nolint defsWithUnderscore]
def remarkA2C1 (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableAs419 F) :=
  mkSubalg₁ (lin (fun x : TableAs419 F ↦ x.val.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx _ ↦ by
      simp only [lin_apply, LinearMap.BilinAlg.mul_val, mulAs419_apply] at hx ⊢; simp [hx])

/-- Membership characterization for `remarkA2C1`. -/
@[simp, grind =] theorem mem_remarkA2C1_iff {F : Type*} [CommRing F] {x : TableAs419 F} :
    x ∈ remarkA2C1 F ↔ x.val.2.1 = 0 := Iff.rfl

/-- The two-dimensional subalgebra `𝒞₂ = F e₂ ⊕ F n₁` of `TableAs419 F`. -/
@[nolint defsWithUnderscore]
def remarkA2C2 (F : Type*) [CommRing F] : NonUnitalSubalgebra F (TableAs419 F) :=
  mkSubalg₂
    (lin (fun x : TableAs419 F ↦ x.val.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (lin (fun x : TableAs419 F ↦ x.val.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx _ ↦ by
      simp only [lin_apply, LinearMap.BilinAlg.mul_val, mulAs419_apply] at hx ⊢
      exact ⟨by simp [hx.1], by simp [hx.2]⟩)

/-- Membership characterization for `remarkA2C2`. -/
@[simp, grind =] theorem mem_remarkA2C2_iff {F : Type*} [CommRing F] {x : TableAs419 F} :
    x ∈ remarkA2C2 F ↔ x.val.1 = 0 ∧ x.val.2.2.2 = 0 := Iff.rfl

/-- The one-dimensional simple subalgebra `F e₁` of `remarkA2C1 F`. -/
@[nolint defsWithUnderscore]
def remarkA2C1Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA2C1 F) :=
  mkSubalg₂
    (lin (fun x : remarkA2C1 F ↦ x.1.val.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (lin (fun x : remarkA2C1 F ↦ x.1.val.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun x _ hx _ ↦ by
      have hx2 : x.1.val.2.1 = 0 := mem_remarkA2C1_iff.mp x.2
      simp only [lin_apply] at hx ⊢
      change (x.1 * _ : TableAs419 F).val.2.2.1 = 0 ∧ (x.1 * _ : TableAs419 F).val.2.2.2 = 0
      exact ⟨by simp [hx.1, hx2], by simp [hx.2]⟩)

/-- Membership characterization for `remarkA2C1Semisimple`. -/
@[simp, grind =] theorem mem_remarkA2C1Semisimple_iff {F : Type*} [CommRing F]
    {x : remarkA2C1 F} : x ∈ remarkA2C1Semisimple F ↔ x.1.val.2.2.1 = 0 ∧ x.1.val.2.2.2 = 0 :=
  Iff.rfl

/-- The two-dimensional commutative nilpotent ideal `F n₁ ⊕ F n₂` of `remarkA2C1 F`. -/
@[nolint defsWithUnderscore]
def remarkA2C1Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA2C1 F) :=
  mkSubalg₁ (lin (fun x : remarkA2C1 F ↦ x.1.val.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx _ ↦ by
      simp only [lin_apply] at hx ⊢
      change (_ * _ : TableAs419 F).val.1 = 0
      simp [hx])

/-- Membership characterization for `remarkA2C1Nil`. -/
@[simp, grind =] theorem mem_remarkA2C1Nil_iff {F : Type*} [CommRing F]
    {x : remarkA2C1 F} : x ∈ remarkA2C1Nil F ↔ x.1.val.1 = 0 := Iff.rfl

/-- The one-dimensional simple subalgebra `F e₂` of `remarkA2C2 F`. -/
@[nolint defsWithUnderscore]
def remarkA2C2Semisimple (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA2C2 F) :=
  mkSubalg₁ (lin (fun x : remarkA2C2 F ↦ x.1.val.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx hy ↦ by
      simp only [lin_apply] at hx hy ⊢
      change (_ * _ : TableAs419 F).val.2.2.1 = 0
      simp [hx, hy])

/-- Membership characterization for `remarkA2C2Semisimple`. -/
@[simp, grind =] theorem mem_remarkA2C2Semisimple_iff {F : Type*} [CommRing F]
    {x : remarkA2C2 F} : x ∈ remarkA2C2Semisimple F ↔ x.1.val.2.2.1 = 0 := Iff.rfl

/-- The one-dimensional commutative nilpotent ideal `F n₁` of `remarkA2C2 F`. -/
@[nolint defsWithUnderscore]
def remarkA2C2Nil (F : Type*) [CommRing F] : NonUnitalSubalgebra F (remarkA2C2 F) :=
  mkSubalg₁ (lin (fun x : remarkA2C2 F ↦ x.1.val.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (fun _ _ hx _ ↦ by
      simp only [lin_apply] at hx ⊢
      change (_ * _ : TableAs419 F).val.2.1 = 0
      simp [hx])

/-- Membership characterization for `remarkA2C2Nil`. -/
@[simp, grind =] theorem mem_remarkA2C2Nil_iff {F : Type*} [CommRing F]
    {x : remarkA2C2 F} : x ∈ remarkA2C2Nil F ↔ x.1.val.2.1 = 0 := Iff.rfl

private theorem tableAs419_indecomposable_aux {F : Type*} [Field F]
    {I J : NonUnitalSubalgebra F (TableAs419 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcompl : IsCompl I.toSubmodule J.toSubmodule) (hI2 : IsTwoSided I) (hJ2 : IsTwoSided J) :
    False := by
  obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Submodule.mem_sup.mp
    (show (⟨(1, 0, 0, 0)⟩ : TableAs419 F) ∈ I.toSubmodule ⊔ J.toSubmodule by
      rw [hcompl.codisjoint.eq_top]; exact Submodule.mem_top)
  have hcases : (u₁.val.1 = 1 ∧ v₁.val.1 = 0) ∨ (u₁.val.1 = 0 ∧ v₁.val.1 = 1) := by
    have hadd1 : u₁.val.1 + v₁.val.1 = 1 := congrArg (fun z : TableAs419 F ↦ z.val.1) huv₁
    have hmul0 : u₁.val.1 * v₁.val.1 = 0 := by
      have h := congrArg (fun z : TableAs419 F ↦ z.val.1)
        (twoSided_compl_orth hcompl hI2 hJ2 hu₁ hv₁).1
      simpa only [LinearMap.BilinAlg.mul_val, mulAs419_apply, LinearMap.BilinAlg.zero_val,
        Prod.fst_zero] using h
    rcases mul_eq_zero.mp hmul0 with hu0 | hv0
    · exact Or.inr ⟨hu0, by linear_combination hadd1 - hu0⟩
    · exact Or.inl ⟨by linear_combination hadd1 - hv0, hv0⟩
  suffices hmain : ∀ {P Q : NonUnitalSubalgebra F (TableAs419 F)}, Q ≠ ⊥ →
      IsCompl P.toSubmodule Q.toSubmodule → IsTwoSided P → IsTwoSided Q →
      ∀ u ∈ P, u.val.1 = 1 → False by
    rcases hcases with ⟨hu1, _⟩ | ⟨_, hv1⟩
    · exact hmain hJ hcompl hI2 hJ2 u₁ hu₁ hu1
    · exact hmain hI hcompl.symm hJ2 hI2 v₁ hv₁ hv1
  intro P Q hQ hPQ hP2 hQ2 u hu hue1
  have hn1_mem : (⟨(0, 0, 1, 0)⟩ : TableAs419 F) ∈ P := by
    have hmul : (⟨(0, 0, 1, 0)⟩ : TableAs419 F) * u = ⟨(0, 0, 1, 0)⟩ := by ext <;> simp [hue1]
    rw [← hmul]; exact hP2.mul_mem_left _ hu
  obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Submodule.mem_sup.mp
    (show (⟨(0, 1, 0, 0)⟩ : TableAs419 F) ∈ P.toSubmodule ⊔ Q.toSubmodule by
      rw [hPQ.codisjoint.eq_top]; exact Submodule.mem_top)
  have hv2e2 : v₂.val.2.1 = 0 := by
    simpa using congrArg (fun z : TableAs419 F ↦ z.val.2.2.1)
      (twoSided_compl_orth hPQ hP2 hQ2 hn1_mem hv₂).2
  have hu2e2 : u₂.val.2.1 = 1 := by
    have h : u₂.val.2.1 + v₂.val.2.1 = 1 := congrArg (fun z : TableAs419 F ↦ z.val.2.1) huv₂
    linear_combination h - hv2e2
  apply hQ; rw [eq_bot_iff]; intro w hw; rw [NonUnitalAlgebra.mem_bot]
  have hwu : w * u = 0 := (twoSided_compl_orth hPQ hP2 hQ2 hu hw).2
  have hu2w : u₂ * w = 0 := (twoSided_compl_orth hPQ hP2 hQ2 hu₂ hw).1
  ext
  · simpa [hue1] using congrArg (fun z : TableAs419 F ↦ z.val.1) hwu
  · simpa [hu2e2] using congrArg (fun z : TableAs419 F ↦ z.val.2.1) hu2w
  · have hwe2 : w.val.2.1 = 0 := by
      simpa [hu2e2] using congrArg (fun z : TableAs419 F ↦ z.val.2.1) hu2w
    simpa [hue1, hwe2] using congrArg (fun z : TableAs419 F ↦ z.val.2.2.1) hwu
  · simpa [hue1] using congrArg (fun z : TableAs419 F ↦ z.val.2.2.2) hwu

/-- Properties of **Remark (`𝒜₂ = As₄¹⁹`, `𝒩`, `𝒞₁`, `𝒞₂`)**: `TableAs419 F` decomposes as
`S ⊕ N` with `N` commutative two-sided nilpotent (`N² = 0`), is indecomposable and almost inner
Rickart (satisfying existential Condition (B) while failing universal Condition (B)), its nilradical
`𝒩` is almost inner Rickart (Theorem 1.3), and its subalgebras `𝒞₁` and `𝒞₂` satisfy all repaired
Theorem 1.4 hypotheses (`IsCompl`, `IsSimpleOneDimAlg`, `IsTwoSided`, `IsCommSubalg`,
`IsNilpotentSubalg`, `N² = 0`, existential Condition (B), `IsPeirce14Basis`) while also failing
universal `SatisfiesConditionB`. -/
theorem tableAs419_decomp_properties (F : Type*) [Field F] :
    (IsCompl (tableAs419Semisimple F).toSubmodule (tableAs419Nil F).toSubmodule ∧
      IsTwoSided (tableAs419Nil F) ∧ IsCommSubalg (tableAs419Nil F) ∧
      IsNilpotentSubalg (tableAs419Nil F) ∧
      IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F (tableAs419Nil F)) ⊤ ∧
      IsAlmostInnerRickart (tableAs419Semisimple F) (tableAs419Nil F) ∧
      SatisfiesExistentialConditionB (tableAs419Semisimple F) (tableAs419Nil F) ∧
      ¬ SatisfiesConditionB (tableAs419Semisimple F) (tableAs419Nil F) ∧
      (¬ ∃ I J : NonUnitalSubalgebra F (TableAs419 F),
        I ≠ ⊥ ∧ J ≠ ⊥ ∧ IsCompl I.toSubmodule J.toSubmodule ∧ IsTwoSided I ∧ IsTwoSided J)) ∧
    (IsCompl (remarkA2C1Semisimple F).toSubmodule (remarkA2C1Nil F).toSubmodule ∧
      IsSimpleOneDimAlg F (remarkA2C1Semisimple F) ∧
      IsTwoSided (remarkA2C1Nil F) ∧ IsCommSubalg (remarkA2C1Nil F) ∧
      IsNilpotentSubalg (remarkA2C1Nil F) ∧
      (∀ x ∈ remarkA2C1Nil F, ∀ y ∈ remarkA2C1Nil F, x * y = 0) ∧
      IsPeirce14Basis (remarkA2C1Nil F)
        (⟨⟨(1, 0, 0, 0)⟩, mem_remarkA2C1_iff.mpr rfl⟩ : remarkA2C1 F)
        ![(⟨⟨(0, 0, 1, 0)⟩, mem_remarkA2C1_iff.mpr rfl⟩ : remarkA2C1 F),
          (⟨⟨(0, 0, 0, 1)⟩, mem_remarkA2C1_iff.mpr rfl⟩ : remarkA2C1 F)] ∧
      IsAlmostInnerRickart (remarkA2C1Semisimple F) (remarkA2C1Nil F) ∧
      SatisfiesExistentialConditionB (remarkA2C1Semisimple F) (remarkA2C1Nil F) ∧
      ¬ SatisfiesConditionB (remarkA2C1Semisimple F) (remarkA2C1Nil F)) ∧
    (IsCompl (remarkA2C2Semisimple F).toSubmodule (remarkA2C2Nil F).toSubmodule ∧
      IsSimpleOneDimAlg F (remarkA2C2Semisimple F) ∧
      IsTwoSided (remarkA2C2Nil F) ∧ IsCommSubalg (remarkA2C2Nil F) ∧
      IsNilpotentSubalg (remarkA2C2Nil F) ∧
      (∀ x ∈ remarkA2C2Nil F, ∀ y ∈ remarkA2C2Nil F, x * y = 0) ∧
      IsPeirce14Basis (remarkA2C2Nil F)
        (⟨⟨(0, 1, 0, 0)⟩, mem_remarkA2C2_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA2C2 F)
        (fun _ : Fin 1 ↦
          (⟨⟨(0, 0, 1, 0)⟩, mem_remarkA2C2_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA2C2 F)) ∧
      IsAlmostInnerRickart (remarkA2C2Semisimple F) (remarkA2C2Nil F) ∧
      SatisfiesExistentialConditionB (remarkA2C2Semisimple F) (remarkA2C2Nil F) ∧
      ¬ SatisfiesConditionB (remarkA2C2Semisimple F) (remarkA2C2Nil F)) := by
  have hEB : SatisfiesExistentialConditionB (tableAs419Semisimple F) (tableAs419Nil F) :=
    eb_twoProj_aux (fun c₁ c₂ ↦ (⟨(c₁, c₂, 0, 0)⟩ : TableAs419 F))
      (fun x ↦ x.val.1) (fun x ↦ x.val.2.1)
      (fun _ _ ↦ mem_tableAs419Semisimple_iff.mpr ⟨rfl, rfl⟩)
      (fun _ _ h₁ h₂ ↦ by rw [isIdempotentElem_iff]; ext <;> simp [h₁, h₂])
      (fun _ ha ↦ by rw [mem_tableAs419Nil_iff] at ha; ext <;> simp [ha.1, ha.2])
      (fun x a d₁ d₂ ha hd₁0 _ hd₂0 _ hxy ↦ by
        rw [mem_tableAs419Semisimple_iff] at ha
        have h1 := diag_mul_self_eq hd₁0 (by
          simpa only [LinearMap.BilinAlg.mul_val, mulAs419_apply,
            LinearMap.BilinAlg.zero_val, Prod.fst_zero]
          using congrArg (fun z : TableAs419 F ↦ z.val.1) hxy)
        have h2 := diag_mul_self_eq hd₂0 (by
          simpa only [LinearMap.BilinAlg.mul_val, mulAs419_apply,
            LinearMap.BilinAlg.zero_val, Prod.snd_zero, Prod.fst_zero]
          using congrArg (fun z : TableAs419 F ↦ z.val.2.1) hxy)
        ext
        · simpa only [LinearMap.BilinAlg.mul_val, mulAs419_apply] using h1
        · simpa only [LinearMap.BilinAlg.mul_val, mulAs419_apply] using h2
        · change (⟨(d₁, d₂, 0, 0)⟩ * (a * a) * ⟨(d₁, d₂, 0, 0)⟩ :
              TableAs419 F).val.2.2.1 = (a * a).val.2.2.1
          simp [ha.1]
        · change (⟨(d₁, d₂, 0, 0)⟩ * (a * a) * ⟨(d₁, d₂, 0, 0)⟩ :
              TableAs419 F).val.2.2.2 = (a * a).val.2.2.2
          simp [ha.2])
      (fun x d₁ d₂ b h1 h2 ↦ by
        ext <;> simp only [LinearMap.BilinAlg.mul_val, mulAs419_apply,
          LinearMap.BilinAlg.zero_val, Prod.fst_zero, Prod.snd_zero]
        · calc x.val.1 * (d₁ * b.val.1 * d₁) * x.val.1 =
              (x.val.1 * d₁) * (b.val.1 * d₁ * x.val.1) := by ring
            _ = 0 := by rw [h1, zero_mul]
        · calc x.val.2.1 * (d₂ * b.val.2.1 * d₂) * x.val.2.1 =
              (x.val.2.1 * d₂) * (b.val.2.1 * d₂ * x.val.2.1) := by ring
            _ = 0 := by rw [h2, zero_mul]
        · calc (x.val.2.2.1 * (d₁ * b.val.1 * d₁) +
                x.val.2.1 * ((0 * b.val.1 + d₂ * b.val.2.2.1) * d₁ + d₂ * b.val.2.1 * 0)) *
                x.val.1 + x.val.2.1 * (d₂ * b.val.2.1 * d₂) * x.val.2.2.1 =
              (x.val.2.2.1 * d₁ * b.val.1 + x.val.2.1 * d₂ * b.val.2.2.1) * (x.val.1 * d₁) +
                (x.val.2.1 * d₂) * (b.val.2.1 * d₂ * x.val.2.2.1) := by ring
            _ = 0 := by rw [h1, h2]; ring
        · calc x.val.2.2.2 * (d₁ * b.val.1 * d₁) * x.val.1 =
              x.val.2.2.2 * d₁ * b.val.1 * (x.val.1 * d₁) := by ring
            _ = 0 := by rw [h1, mul_zero])
  obtain ⟨hc, h2, hcomm, hnil⟩ := remark_split_nil_aux (tableAs419Semisimple F) (tableAs419Nil F)
    (fun _ hS hN ↦ by
      rw [mem_tableAs419Semisimple_iff] at hS; rw [mem_tableAs419Nil_iff] at hN
      ext <;> simp [hS.1, hS.2, hN.1, hN.2])
    (fun x ↦ ⟨⟨(x.val.1, x.val.2.1, 0, 0)⟩, mem_tableAs419Semisimple_iff.mpr ⟨rfl, rfl⟩,
      ⟨(0, 0, x.val.2.2.1, x.val.2.2.2)⟩, mem_tableAs419Nil_iff.mpr ⟨rfl, rfl⟩, by ext <;> simp⟩)
    (fun _ _ hx ↦ by
      rw [mem_tableAs419Nil_iff] at hx
      exact ⟨mem_tableAs419Nil_iff.mpr ⟨by simp [hx.1], by simp [hx.2]⟩,
        mem_tableAs419Nil_iff.mpr ⟨by simp [hx.1], by simp [hx.2]⟩⟩)
    (fun _ _ hx hy ↦ by
      rw [mem_tableAs419Nil_iff] at hx hy; ext <;> simp [hx.1, hx.2, hy.1, hy.2])
  have hNil_alg : IsNilpotentAlg (tableAs419Nil F) := by
    rw [isNilpotentAlg_iff]
    refine ⟨1, fun f ↦ Subtype.ext (by
      rw [prodPow_succ, prodPow_zero]
      have h0 := mem_tableAs419Nil_iff.mp (f 0).2
      have h1 := mem_tableAs419Nil_iff.mp (f 1).2
      ext <;> simp [h0.1, h0.2, h1.1, h1.2])⟩
  have hNil_AIR : IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F (tableAs419Nil F)) ⊤ :=
    (theorem_1_3 hNil_alg).mpr fun a ↦ Subtype.ext (by
      have ha := mem_tableAs419Nil_iff.mp a.2; ext <;> simp [ha.1, ha.2])
  have hC1_compl_props :=
    remark_split_nil_aux (remarkA2C1Semisimple F) (remarkA2C1Nil F)
      (fun x hS hN ↦ Subtype.ext (by
        have hx2 := mem_remarkA2C1_iff.mp x.2
        have hs := mem_remarkA2C1Semisimple_iff.mp hS; have hn := mem_remarkA2C1Nil_iff.mp hN
        ext <;> simp [hx2, hs.1, hs.2, hn]))
      (fun x ↦ ⟨⟨⟨(x.1.val.1, 0, 0, 0)⟩, rfl⟩, ⟨rfl, rfl⟩,
        ⟨⟨(0, 0, x.1.val.2.2.1, x.1.val.2.2.2)⟩, rfl⟩, rfl, Subtype.ext (by
          have hx2 := mem_remarkA2C1_iff.mp x.2; ext <;> simp [hx2])⟩)
      (fun _ x hx ↦ by
        have hx1 := mem_remarkA2C1Nil_iff.mp hx
        exact ⟨mem_remarkA2C1Nil_iff.mpr (by change (_ * _ : TableAs419 F).val.1 = 0; simp [hx1]),
          mem_remarkA2C1Nil_iff.mpr (by change (_ * _ : TableAs419 F).val.1 = 0; simp [hx1])⟩)
      (fun x y hx hy ↦ Subtype.ext (by
        have hx1 := mem_remarkA2C1Nil_iff.mp hx; have hy1 := mem_remarkA2C1Nil_iff.mp hy
        have hx2 := mem_remarkA2C1_iff.mp x.2; have hy2 := mem_remarkA2C1_iff.mp y.2
        ext <;> simp [hx1, hy1, hx2, hy2]))
  have hC1_eS : remarkA2C1Semisimple F ≃ₗ[F] F :=
    { toFun := fun z ↦ z.1.1.val.1,
      invFun := fun c ↦ ⟨⟨⟨(c, 0, 0, 0)⟩, rfl⟩, ⟨rfl, rfl⟩⟩,
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (by
        have hb := mem_remarkA2C1_iff.mp z.1.2; have hs := mem_remarkA2C1Semisimple_iff.mp z.2
        ext <;> simp [hb, hs.1, hs.2])),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hC1_simple : IsSimpleOneDimAlg F (remarkA2C1Semisimple F) :=
    isSimpleOneDimAlg_of_equiv (remarkA2C1Semisimple F) hC1_eS
      ⟨⟨⟨(1, 0, 0, 0)⟩, rfl⟩, ⟨rfl, rfl⟩⟩
      (fun h ↦ by
        have h1 := congrArg (fun z : remarkA2C1Semisimple F ↦ z.1.1.val.1) h
        change (⟨(1, 0, 0, 0)⟩ * ⟨(1, 0, 0, 0)⟩ : TableAs419 F).val.1 = 0 at h1
        simp at h1)
  have hC1_mul0 : ∀ x ∈ remarkA2C1Nil F, ∀ y ∈ remarkA2C1Nil F, x * y = 0 := fun x hx y hy ↦
    Subtype.ext (by
      have hx1 := mem_remarkA2C1Nil_iff.mp hx; have hy1 := mem_remarkA2C1Nil_iff.mp hy
      have hx2 := mem_remarkA2C1_iff.mp x.2; have hy2 := mem_remarkA2C1_iff.mp y.2
      ext <;> simp [hx1, hy1, hx2, hy2])
  have hC1_peirce := peirce14_of_mul_eq_zero
    (e := (⟨⟨(1, 0, 0, 0)⟩, mem_remarkA2C1_iff.mpr rfl⟩ : remarkA2C1 F))
    (b := ![(⟨⟨(0, 0, 1, 0)⟩, mem_remarkA2C1_iff.mpr rfl⟩ : remarkA2C1 F),
      (⟨⟨(0, 0, 0, 1)⟩, mem_remarkA2C1_iff.mpr rfl⟩ : remarkA2C1 F)])
    hC1_compl_props.2.1 hC1_mul0 (fun i ↦ by fin_cases i <;> exact mem_remarkA2C1Nil_iff.mpr rfl)
  have hC1_EB : SatisfiesExistentialConditionB (remarkA2C1Semisimple F) (remarkA2C1Nil F) :=
    isAlmostInnerRickart_of_singleIdem (R := remarkA2C1 F)
      ⟨⟨(1, 0, 0, 0)⟩, rfl⟩ ⟨rfl, rfl⟩
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp) (fun z ↦ z.1.val.1)
      (fun a ha ↦ Subtype.ext (by
        have ha2 := mem_remarkA2C1_iff.mp a.2; have ha1 := mem_remarkA2C1Nil_iff.mp ha
        ext <;> simp [ha1, ha2]))
      (fun a ha ha0 ↦ Subtype.ext (by
        have ha2 := mem_remarkA2C1_iff.mp a.2; have hn := mem_remarkA2C1Semisimple_iff.mp ha
        ext <;> simp [ha0, hn.1, hn.2, ha2]))
      (fun x hx a ha ↦ ⟨Subtype.ext (by
          have hx2 := mem_remarkA2C1_iff.mp x.2; ext <;> simp [hx, hx2]),
        Subtype.ext (by
          have ha2 := mem_remarkA2C1_iff.mp a.2; have hn := mem_remarkA2C1Semisimple_iff.mp ha
          ext <;> simp [hn.1, hn.2, ha2])⟩)
      (fun x hx a _ hxy ↦ field_sq_eq_zero_of_mul_mul_eq_zero hx (by
        simpa only [NonUnitalSubalgebra.coe_mul, LinearMap.BilinAlg.mul_val, mulAs419_apply,
          ZeroMemClass.coe_zero, LinearMap.BilinAlg.zero_val, Prod.fst_zero]
          using congrArg (fun z : remarkA2C1 F ↦ z.1.val.1) hxy))
  have hC1_notB : ¬ SatisfiesConditionB (remarkA2C1Semisimple F) (remarkA2C1Nil F) :=
    not_condB_single_idem (remarkA2C1Semisimple F) (remarkA2C1Nil F)
      ⟨⟨(1, 0, 0, 0)⟩, rfl⟩ ⟨⟨(1, 0, 1, 0)⟩, rfl⟩
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp)
      (fun h ↦ one_ne_zero (mem_remarkA2C1Semisimple_iff.mp h).1)
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA2C1_iff.mp a.2; have hs := mem_remarkA2C1Semisimple_iff.mp ha
          exact ⟨fun h ↦ by
            have h1 : a.1.val.1 * a.1.val.1 = 0 := by
              simpa using congrArg (fun z : remarkA2C1 F ↦ z.1.val.1) h
            have ha1 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha1, hs.1, hs.2, hb]),
            fun h ↦ by rw [h, mul_zero, zero_mul]⟩
        · have ha1 := mem_remarkA2C1Nil_iff.mp ha; have hb := mem_remarkA2C1_iff.mp a.2
          have ha2 : a * a = 0 := Subtype.ext (by ext <;> simp [ha1, hb])
          exact ⟨fun _ ↦ ha2, fun _ ↦ by rw [ha2, mul_zero, zero_mul]⟩)
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA2C1_iff.mp a.2; have hs := mem_remarkA2C1Semisimple_iff.mp ha
          exact ⟨fun ⟨hl, _⟩ ↦ by
            have h1 : a.1.val.1 * a.1.val.1 = 0 := by
              simpa [hs.1, hb] using congrArg (fun z : remarkA2C1 F ↦ z.1.val.2.2.1) hl
            have ha1 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha1, hs.1, hs.2, hb]),
            fun h ↦ by rw [h, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩
        · have ha1 := mem_remarkA2C1Nil_iff.mp ha; have hb := mem_remarkA2C1_iff.mp a.2
          have ha2 : a * a = 0 := Subtype.ext (by ext <;> simp [ha1, hb])
          exact ⟨fun _ ↦ ha2, fun _ ↦ by rw [ha2, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩)
  have hC2_compl_props :=
    remark_split_nil_aux (remarkA2C2Semisimple F) (remarkA2C2Nil F)
      (fun x hS hN ↦ Subtype.ext (by
        have hx := mem_remarkA2C2_iff.mp x.2
        have hs := mem_remarkA2C2Semisimple_iff.mp hS; have hn := mem_remarkA2C2Nil_iff.mp hN
        ext <;> simp [hx.1, hx.2, hs, hn]))
      (fun x ↦ ⟨⟨⟨(0, x.1.val.2.1, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl,
        ⟨⟨(0, 0, x.1.val.2.2.1, 0)⟩, ⟨rfl, rfl⟩⟩, rfl, Subtype.ext (by
          have hx := mem_remarkA2C2_iff.mp x.2; ext <;> simp [hx.1, hx.2])⟩)
      (fun _ x hx ↦ by
        have hx2 := mem_remarkA2C2Nil_iff.mp hx
        exact ⟨mem_remarkA2C2Nil_iff.mpr (by change (_ * _ : TableAs419 F).val.2.1 = 0; simp [hx2]),
          mem_remarkA2C2Nil_iff.mpr (by change (_ * _ : TableAs419 F).val.2.1 = 0; simp [hx2])⟩)
      (fun x y hx hy ↦ Subtype.ext (by
        have hx2 := mem_remarkA2C2Nil_iff.mp hx; have hy2 := mem_remarkA2C2Nil_iff.mp hy
        have hxb := mem_remarkA2C2_iff.mp x.2; have hyb := mem_remarkA2C2_iff.mp y.2
        ext <;> simp [hx2, hy2, hxb.1, hxb.2, hyb.1]))
  have hC2_eS : remarkA2C2Semisimple F ≃ₗ[F] F :=
    { toFun := fun z ↦ z.1.1.val.2.1,
      invFun := fun c ↦ ⟨⟨⟨(0, c, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl⟩,
      left_inv := fun z ↦ Subtype.ext (Subtype.ext (by
        have hb := mem_remarkA2C2_iff.mp z.1.2; have hs := mem_remarkA2C2Semisimple_iff.mp z.2
        ext <;> simp [hb.1, hb.2, hs])),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hC2_simple : IsSimpleOneDimAlg F (remarkA2C2Semisimple F) :=
    isSimpleOneDimAlg_of_equiv (remarkA2C2Semisimple F) hC2_eS
      ⟨⟨⟨(0, 1, 0, 0)⟩, ⟨rfl, rfl⟩⟩, rfl⟩
      (fun h ↦ by
        have h1 := congrArg (fun z : remarkA2C2Semisimple F ↦ z.1.1.val.2.1) h
        change (⟨(0, 1, 0, 0)⟩ * ⟨(0, 1, 0, 0)⟩ : TableAs419 F).val.2.1 = 0 at h1
        simp at h1)
  have hC2_mul0 : ∀ x ∈ remarkA2C2Nil F, ∀ y ∈ remarkA2C2Nil F, x * y = 0 := fun x hx y hy ↦
    Subtype.ext (by
      have hx2 := mem_remarkA2C2Nil_iff.mp hx; have hy2 := mem_remarkA2C2Nil_iff.mp hy
      have hxb := mem_remarkA2C2_iff.mp x.2; have hyb := mem_remarkA2C2_iff.mp y.2
      ext <;> simp [hx2, hy2, hxb.1, hxb.2, hyb.1])
  have hC2_peirce := peirce14_of_mul_eq_zero
    (e := (⟨⟨(0, 1, 0, 0)⟩, mem_remarkA2C2_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA2C2 F))
    (b := fun _ : Fin 1 ↦
      (⟨⟨(0, 0, 1, 0)⟩, mem_remarkA2C2_iff.mpr ⟨rfl, rfl⟩⟩ : remarkA2C2 F))
    hC2_compl_props.2.1 hC2_mul0 (fun _ ↦ mem_remarkA2C2Nil_iff.mpr rfl)
  have hC2_EB : SatisfiesExistentialConditionB (remarkA2C2Semisimple F) (remarkA2C2Nil F) :=
    isAlmostInnerRickart_of_singleIdem (R := remarkA2C2 F)
      ⟨⟨(0, 1, 0, 0)⟩, ⟨rfl, rfl⟩⟩ rfl
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp) (fun z ↦ z.1.val.2.1)
      (fun a ha ↦ Subtype.ext (by
        have hc := mem_remarkA2C2_iff.mp a.2; have ha2 := mem_remarkA2C2Nil_iff.mp ha
        ext <;> simp [ha2, hc.1, hc.2]))
      (fun a ha ha0 ↦ Subtype.ext (by
        have hc := mem_remarkA2C2_iff.mp a.2; have hn := mem_remarkA2C2Semisimple_iff.mp ha
        ext <;> simp [ha0, hn, hc.1, hc.2]))
      (fun x hx a ha ↦ ⟨Subtype.ext (by
          have hc := mem_remarkA2C2_iff.mp x.2; ext <;> simp [hx, hc.1, hc.2]),
        Subtype.ext (by
          have hc := mem_remarkA2C2_iff.mp a.2; have hn := mem_remarkA2C2Semisimple_iff.mp ha
          ext <;> simp [hn, hc.1, hc.2])⟩)
      (fun x hx a _ hxy ↦ field_sq_eq_zero_of_mul_mul_eq_zero hx (by
        simpa only [NonUnitalSubalgebra.coe_mul, LinearMap.BilinAlg.mul_val, mulAs419_apply,
          ZeroMemClass.coe_zero, LinearMap.BilinAlg.zero_val, Prod.snd_zero, Prod.fst_zero]
          using congrArg (fun z : remarkA2C2 F ↦ z.1.val.2.1) hxy))
  have hC2_notB : ¬ SatisfiesConditionB (remarkA2C2Semisimple F) (remarkA2C2Nil F) :=
    not_condB_single_idem (remarkA2C2Semisimple F) (remarkA2C2Nil F)
      ⟨⟨(0, 1, 0, 0)⟩, ⟨rfl, rfl⟩⟩ ⟨⟨(0, 1, 1, 0)⟩, ⟨rfl, rfl⟩⟩
      (by rw [isIdempotentElem_iff]; apply Subtype.ext; ext <;> simp)
      (fun h ↦ one_ne_zero (mem_remarkA2C2Semisimple_iff.mp h))
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA2C2_iff.mp a.2; have hs := mem_remarkA2C2Semisimple_iff.mp ha
          exact ⟨fun h ↦ by
            have h1 : a.1.val.2.1 * a.1.val.2.1 = 0 := by
              simpa using congrArg (fun z : remarkA2C2 F ↦ z.1.val.2.1) h
            have ha2 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha2, hs, hb.1, hb.2]),
            fun h ↦ by rw [h, mul_zero, zero_mul]⟩
        · have ha2 := mem_remarkA2C2Nil_iff.mp ha; have hb := mem_remarkA2C2_iff.mp a.2
          have ha2' : a * a = 0 := Subtype.ext (by ext <;> simp [ha2, hb.1, hb.2])
          exact ⟨fun _ ↦ ha2', fun _ ↦ by rw [ha2', mul_zero, zero_mul]⟩)
      (fun y hy ↦ by
        rcases hy with hy | hy <;> obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
        · have hb := mem_remarkA2C2_iff.mp a.2; have hs := mem_remarkA2C2Semisimple_iff.mp ha
          exact ⟨fun ⟨_, hr⟩ ↦ by
            have h1 : a.1.val.2.1 * a.1.val.2.1 = 0 := by
              simpa [hs] using congrArg (fun z : remarkA2C2 F ↦ z.1.val.2.2.1) hr
            have ha2 := mul_self_eq_zero.mp h1
            exact Subtype.ext (by ext <;> simp [ha2, hs, hb.1, hb.2]),
            fun h ↦ by rw [h, mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩
        · have ha2 := mem_remarkA2C2Nil_iff.mp ha; have hb := mem_remarkA2C2_iff.mp a.2
          have ha2' : a * a = 0 := Subtype.ext (by ext <;> simp [ha2, hb.1, hb.2])
          exact ⟨fun _ ↦ ha2', fun _ ↦ by rw [ha2', mul_zero, zero_mul]; exact ⟨rfl, rfl⟩⟩)
  exact ⟨⟨hc, h2, hcomm, hnil, hNil_AIR, hEB.isAlmostInnerRickart, hEB,
      not_satisfiesConditionB_tableAs419 F,
      fun ⟨I, J, hI, hJ, hcompl, hI2, hJ2⟩ ↦ tableAs419_indecomposable_aux hI hJ hcompl hI2 hJ2⟩,
    ⟨hC1_compl_props.1, hC1_simple, hC1_compl_props.2.1, hC1_compl_props.2.2.1,
      hC1_compl_props.2.2.2, hC1_mul0, hC1_peirce, hC1_EB.isAlmostInnerRickart, hC1_EB, hC1_notB⟩,
    ⟨hC2_compl_props.1, hC2_simple, hC2_compl_props.2.1, hC2_compl_props.2.2.1,
      hC2_compl_props.2.2.2, hC2_mul0, hC2_peirce, hC2_EB.isAlmostInnerRickart, hC2_EB, hC2_notB⟩⟩

end RemarkA2Section

end Papers.arxiv_2310_11519
