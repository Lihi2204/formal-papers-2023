module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Data.Finsupp.Fintype

/-!
# Exponent-Set Order Closures and Finiteness (`arXiv:2304.07701`, Section 2 & Appendix A)

This module formalizes maximal exponent sets, greatest elements, Minkowski-sum lower-closure
identities, and the finiteness criterion for complements of upper closures (`Lemma 2.3`) from
Section 2 and Appendix A of Yang Xu, Haibin Kan, and Guangyue Han, *A Gröbner Basis Approach to
Combinatorial Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.maximalExponents`,
  `Papers.arxiv_2304_07701.finset_exists_le_maximalExponents`,
  `Papers.arxiv_2304_07701.exists_le_maximalExponents_of_finite`: maximal exponents of `A`.
* `Papers.arxiv_2304_07701.IsGreatestExponent`: greatest exponent predicate and uniqueness.
* `Papers.arxiv_2304_07701.coe_lowerClosure_add`,
  `Papers.arxiv_2304_07701.maximalExponents_eq_of_subset_of_subset`,
  `Papers.arxiv_2304_07701.lowerClosure_eq_of_subset_of_subset`,
  `Papers.arxiv_2304_07701.maximalExponents_add_singleton`,
  `Papers.arxiv_2304_07701.maximalExponents_add_of_isGreatestExponent`: lower-closure and
  maximal-exponent identities.
* `Papers.arxiv_2304_07701.finite_compl_upperClosure_iff_of_finite`,
  `Papers.arxiv_2304_07701.finite_compl_upperClosure_iff`: finiteness criterion (`Lemma 2.3`).

## Source correspondence

Corresponds to equations `(2.6)–(2.10)` (lines 136–140), Lemma 2.3 (lines 251–253), and
Appendix A (lines 1073–1075) of `main.tex` (`arXiv:2304.07701`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07701

open Set
open scoped Pointwise

/-! ### Maximal exponents, greatest elements, and lower closures -/

section MaximalAndGreatest

variable {σ : Type*}

/-- The set of maximal elements of an exponent set `A : Set (σ →₀ ℕ)`. -/
def maximalExponents (A : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ) :=
  {β | Maximal (· ∈ A) β}

/-- Definitional unfolding of `maximalExponents`. -/
theorem maximalExponents_def (A : Set (σ →₀ ℕ)) :
    maximalExponents A = {β | Maximal (· ∈ A) β} := by
  rw [maximalExponents]

/-- Membership characterization for `maximalExponents`. -/
@[simp, grind =]
theorem mem_maximalExponents_iff {A : Set (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    β ∈ maximalExponents A ↔ β ∈ A ∧ ∀ ⦃α : σ →₀ ℕ⦄, α ∈ A → β ≤ α → α = β := by
  rw [maximalExponents_def, mem_ofPred_eq, maximal_mem_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h α hα hβα ↦ (h hα hβα).symm, fun h α hα hβα ↦ (h hα hβα).symm⟩

/-- Every maximal exponent of `A` lies in `A`. -/
theorem maximalExponents_subset (A : Set (σ →₀ ℕ)) : maximalExponents A ⊆ A :=
  fun _ h ↦ h.prop

/-- Every element of a finite exponent set `A : Finset (σ →₀ ℕ)` lies below a maximal element. -/
theorem finset_exists_le_maximalExponents (A : Finset (σ →₀ ℕ)) {γ : σ →₀ ℕ} (hγ : γ ∈ A) :
    ∃ β ∈ maximalExponents (A : Set (σ →₀ ℕ)), γ ≤ β := by
  obtain ⟨β, hγβ, hmax⟩ := Finset.exists_le_maximal A hγ
  exact ⟨β, hmax, hγβ⟩

/-- Every element of a finite exponent set `A : Set (σ →₀ ℕ)` lies below a maximal element. -/
theorem exists_le_maximalExponents_of_finite {A : Set (σ →₀ ℕ)} (hA : A.Finite) {γ : σ →₀ ℕ}
    (hγ : γ ∈ A) : ∃ β ∈ maximalExponents A, γ ≤ β := by
  obtain ⟨β, hγβ, hmax⟩ := hA.exists_le_maximal hγ
  exact ⟨β, hmax, hγβ⟩

/-- `θ` is the greatest element of an exponent set `A : Set (σ →₀ ℕ)`. -/
def IsGreatestExponent (A : Set (σ →₀ ℕ)) (θ : σ →₀ ℕ) : Prop :=
  θ ∈ A ∧ ∀ γ ∈ A, γ ≤ θ

/-- Definitional unfolding of `IsGreatestExponent`. -/
theorem isGreatestExponent_def (A : Set (σ →₀ ℕ)) (θ : σ →₀ ℕ) :
    IsGreatestExponent A θ = (θ ∈ A ∧ ∀ γ ∈ A, γ ≤ θ) := by
  rw [IsGreatestExponent]

/-- Characterization of `IsGreatestExponent`. -/
@[simp]
theorem isGreatestExponent_iff {A : Set (σ →₀ ℕ)} {θ : σ →₀ ℕ} :
    IsGreatestExponent A θ ↔ θ ∈ A ∧ ∀ γ ∈ A, γ ≤ θ :=
  Iff.rfl

/-- Bridge between `IsGreatestExponent` and Mathlib's `IsGreatest`. -/
theorem isGreatestExponent_iff_isGreatest {A : Set (σ →₀ ℕ)} {θ : σ →₀ ℕ} :
    IsGreatestExponent A θ ↔ IsGreatest A θ :=
  Iff.rfl

/-- The greatest exponent of a set `A`, if it exists, is unique. -/
theorem IsGreatestExponent.unique {A : Set (σ →₀ ℕ)} {θ₁ θ₂ : σ →₀ ℕ}
    (h₁ : IsGreatestExponent A θ₁) (h₂ : IsGreatestExponent A θ₂) : θ₁ = θ₂ :=
  le_antisymm (h₂.2 θ₁ h₁.1) (h₁.2 θ₂ h₂.1)

/-- If `θ` is the greatest element of `A`, then `θ` is maximal in `A`. -/
theorem IsGreatestExponent.mem_maximalExponents {A : Set (σ →₀ ℕ)} {θ : σ →₀ ℕ}
    (h : IsGreatestExponent A θ) : θ ∈ maximalExponents A :=
  mem_maximalExponents_iff.mpr ⟨h.1, fun _ hγ hθγ ↦ le_antisymm (h.2 _ hγ) hθγ⟩

/-- If `θ` is the greatest element of `A`, then `maximalExponents A = {θ}`. -/
theorem IsGreatestExponent.maximalExponents_eq_singleton {A : Set (σ →₀ ℕ)} {θ : σ →₀ ℕ}
    (h : IsGreatestExponent A θ) : maximalExponents A = {θ} := by
  ext β
  simp only [mem_maximalExponents_iff, mem_singleton_iff]
  exact ⟨fun ⟨hβ, hmax⟩ ↦ (hmax h.1 (h.2 β hβ)).symm,
    fun h' ↦ h' ▸ ⟨h.1, fun _ hγ hθγ ↦ le_antisymm (h.2 _ hγ) hθγ⟩⟩

/-- For a finite exponent set `A`, `θ` is the greatest element of `A` if and only if
`maximalExponents A = {θ}`. -/
theorem isGreatestExponent_iff_maximalExponents_eq_singleton {A : Set (σ →₀ ℕ)} (hA : A.Finite)
    {θ : σ →₀ ℕ} : IsGreatestExponent A θ ↔ maximalExponents A = {θ} := by
  refine ⟨IsGreatestExponent.maximalExponents_eq_singleton, fun hmax ↦ ?_⟩
  have hθ : θ ∈ maximalExponents A := by rw [hmax]; exact rfl
  refine ⟨(mem_maximalExponents_iff.mp hθ).1, fun γ hγ ↦ ?_⟩
  obtain ⟨β, hβ, hγβ⟩ := exists_le_maximalExponents_of_finite hA hγ
  rw [hmax, mem_singleton_iff] at hβ
  exact hβ ▸ hγβ

end MaximalAndGreatest

section ClosureHelpers

variable {σ : Type*}

/-- Lower closure distributes over pointwise addition of exponent sets. -/
theorem coe_lowerClosure_add (C D : Set (σ →₀ ℕ)) :
    (lowerClosure (C + D) : Set (σ →₀ ℕ)) =
      (lowerClosure C : Set (σ →₀ ℕ)) + (lowerClosure D : Set (σ →₀ ℕ)) := by
  ext α
  simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, hα⟩
    refine ⟨α ⊓ c, ⟨c, hc, inf_le_right⟩, α - (α ⊓ c), ⟨d, hd, fun i ↦ ?_⟩, ?_⟩
    · have hci := hα i
      change α i ≤ c i + d i at hci
      change α i - min (α i) (c i) ≤ d i
      omega
    · ext i
      change min (α i) (c i) + (α i - min (α i) (c i)) = α i
      omega
  · rintro ⟨x, ⟨c, hc, hxc⟩, y, ⟨d, hd, hyd⟩, rfl⟩
    exact ⟨c + d, ⟨c, hc, d, hd, rfl⟩, add_le_add hxc hyd⟩

/-- If `A ⊆ B` with `B` finite and `maximalExponents B ⊆ A`, then `A` and `B` have the same
maximal exponents. -/
theorem maximalExponents_eq_of_subset_of_subset {A B : Set (σ →₀ ℕ)} (hAB : A ⊆ B) (hB : B.Finite)
    (hmax : maximalExponents B ⊆ A) : maximalExponents A = maximalExponents B := by
  ext β
  simp only [mem_maximalExponents_iff]
  refine ⟨fun ⟨hβA, hβmax⟩ ↦ ⟨hAB hβA, fun γ hγB hβγ ↦ ?_⟩,
    fun ⟨hβB, hβmax⟩ ↦ ⟨hmax (mem_maximalExponents_iff.mpr ⟨hβB, hβmax⟩),
      fun γ hγA hβγ ↦ hβmax (hAB hγA) hβγ⟩⟩
  obtain ⟨δ, hδmax, hγδ⟩ := exists_le_maximalExponents_of_finite hB hγB
  have hδα : δ = β := hβmax (hmax hδmax) (hβγ.trans hγδ)
  exact le_antisymm (hγδ.trans hδα.le) hβγ

/-- If `A ⊆ B` with `B` finite and `maximalExponents B ⊆ A`, then `lowerClosure A = lowerClosure B`.
-/
theorem lowerClosure_eq_of_subset_of_subset {A B : Set (σ →₀ ℕ)} (hAB : A ⊆ B) (hB : B.Finite)
    (hmax : maximalExponents B ⊆ A) : lowerClosure A = lowerClosure B := by
  ext α
  simp only [SetLike.mem_coe, mem_lowerClosure]
  refine ⟨fun ⟨a, ha, hαa⟩ ↦ ⟨a, hAB ha, hαa⟩, fun ⟨b, hb, hαb⟩ ↦ ?_⟩
  obtain ⟨m, hm, hbm⟩ := exists_le_maximalExponents_of_finite hB hb
  exact ⟨m, hmax hm, hαb.trans hbm⟩

/-- Maximal exponents commute with pointwise translation by a single exponent `θ`. -/
theorem maximalExponents_add_singleton (A : Set (σ →₀ ℕ)) (θ : σ →₀ ℕ) :
    maximalExponents (A + {θ}) = maximalExponents A + {θ} := by
  ext β
  simp only [mem_maximalExponents_iff, Set.mem_add, mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, ha, y, rfl, rfl⟩, hmax⟩
    refine ⟨a, ⟨ha, fun c hc hac ↦ ?_⟩, y, rfl, rfl⟩
    have hca : c + y = a + y := hmax ⟨c, hc, y, rfl, rfl⟩ (add_le_add_left hac y)
    exact add_right_cancel hca
  · rintro ⟨a, ⟨ha, hmax⟩, y, rfl, rfl⟩
    refine ⟨⟨a, ha, y, rfl, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, z, rfl, rfl⟩ hle
    have hac : a ≤ c := fun i ↦ Nat.add_le_add_iff_right.mp (hle i)
    rw [hmax hc hac]

/-- If `B` has greatest element `θ`, then `maximalExponents (A + B) =
maximalExponents A + {θ}`. -/
theorem maximalExponents_add_of_isGreatestExponent (A : Set (σ →₀ ℕ)) {B : Set (σ →₀ ℕ)}
    {θ : σ →₀ ℕ} (hθ : IsGreatestExponent B θ) :
    maximalExponents (A + B) = maximalExponents A + {θ} := by
  ext β
  simp only [mem_maximalExponents_iff, Set.mem_add, mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hmax⟩
    have hle : a + b ≤ a + θ := add_le_add_right (hθ.2 b hb) a
    have heq : a + θ = a + b := hmax ⟨a, ha, θ, hθ.1, rfl⟩ hle
    have hbθ : b = θ := add_left_cancel heq.symm
    subst hbθ
    refine ⟨a, ⟨ha, fun c hc hac ↦ ?_⟩, b, rfl, rfl⟩
    have hca : c + b = a + b := hmax ⟨c, hc, b, hθ.1, rfl⟩ (add_le_add_left hac b)
    exact add_right_cancel hca
  · rintro ⟨a, ⟨ha, hmax⟩, y, rfl, rfl⟩
    refine ⟨⟨a, ha, y, hθ.1, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, b, hb, rfl⟩ hle
    have hle' : a + y ≤ c + y := hle.trans (add_le_add_right (hθ.2 b hb) c)
    have hac : a ≤ c := fun i ↦ Nat.add_le_add_iff_right.mp (hle' i)
    obtain rfl := hmax hc hac
    have hbθ : b ≤ y := hθ.2 b hb
    have hθb : y ≤ b := fun i ↦ Nat.add_le_add_iff_left.mp (hle i)
    rw [le_antisymm hbθ hθb]

end ClosureHelpers

/-! ### Lemma 2.3: Finiteness criterion for complements of upper sets -/

section Lemma23

private lemma mem_compl_upperClosure_iff {σ : Type*} {C : Set (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ (upperClosure C : Set (σ →₀ ℕ))ᶜ ↔ ∀ β ∈ C, ¬ β ≤ α := by
  simp [SetLike.mem_coe, mem_upperClosure]

/-- For a finite index type `σ`, `(upperClosure C : Set (σ →₀ ℕ))ᶜ` is finite if and only if
for every coordinate `k : σ` there is `β ∈ C` supported on `{k}`. -/
theorem finite_compl_upperClosure_iff_of_finite {σ : Type*} [Finite σ] (C : Set (σ →₀ ℕ)) :
    ((upperClosure C : Set (σ →₀ ℕ))ᶜ).Finite ↔ ∀ k : σ, ∃ β ∈ C, ∀ l ≠ k, β l = 0 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  constructor
  · intro hfin k
    by_contra! hk
    have hmem : ∀ m : ℕ, Finsupp.single k m ∈ (upperClosure C : Set (σ →₀ ℕ))ᶜ := by
      intro m
      rw [mem_compl_upperClosure_iff]
      intro β hβ hle
      obtain ⟨l, hlk, hbl⟩ := hk β hβ
      have hle_l : β l ≤ (Finsupp.single k m) l := hle l
      rw [Finsupp.single_eq_of_ne hlk] at hle_l
      exact hbl (Nat.le_zero.mp hle_l)
    have hinj : Function.Injective (fun m : ℕ ↦ Finsupp.single k m) :=
      Finsupp.single_injective k
    have hinf : (Set.range (fun m : ℕ ↦ Finsupp.single k m)).Infinite :=
      Set.infinite_range_of_injective hinj
    exact hinf (hfin.subset (Set.range_subset_iff.mpr hmem))
  · intro hcoord
    choose f hfC hfsupp using hcoord
    let _ : Fintype σ := Fintype.ofFinite σ
    let Sbox : Finset (σ →₀ ℕ) :=
      (Fintype.piFinset fun k : σ ↦ Finset.range (f k k + 1)).image
        Finsupp.equivFunOnFinite.symm
    refine Sbox.finite_toSet.subset fun α hα ↦ ?_
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(α : σ → ℕ), Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr ?_,
      Finsupp.equivFunOnFinite_symm_coe α⟩
    rw [Nat.lt_succ_iff]
    by_contra! hgt
    rw [mem_compl_upperClosure_iff] at hα
    refine hα (f k) (hfC k) fun l ↦ ?_
    by_cases hlk : l = k
    · subst hlk; exact hgt.le
    · rw [hfsupp k l hlk]; exact Nat.zero_le _

/-- For `C : Set (Fin n →₀ ℕ)`, `(upperClosure C : Set (Fin n →₀ ℕ))ᶜ` is finite if and only if
for every coordinate `k : Fin n` there is `β ∈ C` with `β l = 0` for all `l ≠ k`. -/
theorem finite_compl_upperClosure_iff {n : ℕ} (C : Set (Fin n →₀ ℕ)) :
    ((upperClosure C : Set (Fin n →₀ ℕ))ᶜ).Finite ↔ ∀ k : Fin n, ∃ β ∈ C, ∀ l ≠ k, β l = 0 :=
  finite_compl_upperClosure_iff_of_finite C

end Lemma23

end Papers.arxiv_2304_07701
