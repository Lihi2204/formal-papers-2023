module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Almost No Finite Subset of
   Integers Contains a $q^{th}$ Power Modulo Almost Every Prime", arXiv:2308.13167,
   https://arxiv.org/abs/2308.13167, DOI: https://doi.org/10.7169/facm/2122. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Chebotarev.Polynomial.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational Densities, Power Residues, and Hyperplane Coverings

Foundational carriers, additive/multiplicative integer and $k$-subset densities, relative prime
density, $q$-th power residue predicates, $q$-free radicals, and associated $\mathbb{F}_q$
hyperplane families from Bhawesh Mishra, *"Almost No Finite Subset of Integers Contains a $q^{th}$
Power Modulo Almost Every Prime"* (`arXiv:2308.13167v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_13167.IsPerfectPow`,
  `Papers.arxiv_2308_13167.one_lt_natAbs_of_not_isPerfectPow_of_odd`
- `Papers.arxiv_2308_13167.symmInterval`, `Papers.arxiv_2308_13167.HasAdditiveDensity`,
  `Papers.arxiv_2308_13167.intShift`, `Papers.arxiv_2308_13167.HasAdditiveDensity.intShift`,
  `Papers.arxiv_2308_13167.hasAdditiveDensity_fourMul`,
  `Papers.arxiv_2308_13167.hasAdditiveDensity_compl_fourMul`
- `Papers.arxiv_2308_13167.mulBoxElem`, `Papers.arxiv_2308_13167.mulBox`,
  `Papers.arxiv_2308_13167.mulBoxElem_injective`, `Papers.arxiv_2308_13167.card_mulBox`,
  `Papers.arxiv_2308_13167.HasMultiplicativeDensity`, `Papers.arxiv_2308_13167.intScale`,
  `Papers.arxiv_2308_13167.HasMultiplicativeDensity.intScale`,
  `Papers.arxiv_2308_13167.hasMultiplicativeDensity_fourMul`,
  `Papers.arxiv_2308_13167.hasMultiplicativeDensity_compl_fourMul`
- `Papers.arxiv_2308_13167.HasRelativePrimeDensity`,
  `Papers.arxiv_2308_13167.hasRelativePrimeDensity_iff_hasNaturalDensity`,
  `Papers.arxiv_2308_13167.ContainsQthPowerMod`,
  `Papers.arxiv_2308_13167.ContainsQthPowerModAlmostAllPrimes`,
  `Papers.arxiv_2308_13167.qthPowerPoly`,
  `Papers.arxiv_2308_13167.mem_modRootPrimeSet_qthPowerPoly_iff`
- `Papers.arxiv_2308_13167.kSubsets`, `Papers.arxiv_2308_13167.HasAdditiveSubsetDensity`,
  `Papers.arxiv_2308_13167.HasMultiplicativeSubsetDensity`,
  `Papers.arxiv_2308_13167.exists_pos_const_add_mul_le_of_tendsto_zero`,
  `Papers.arxiv_2308_13167.qthPowerAlmostAllSubsets`
- `Papers.arxiv_2308_13167.radQ`, `Papers.arxiv_2308_13167.IsLinearCovering`,
  `Papers.arxiv_2308_13167.IsHyperplaneCovering`, `Papers.arxiv_2308_13167.radQPrimeFactors`,
  `Papers.arxiv_2308_13167.hyperplaneExp`, `Papers.arxiv_2308_13167.associatedHyperplane`,
  `Papers.arxiv_2308_13167.associatedHyperplanes`,
  `Papers.arxiv_2308_13167.isHyperplaneCovering_associatedHyperplanes_iff_isLinearCovering`

## Source correspondence (`arXiv:2308.13167v1`, `Mishra_Density.tex`)

- Section 1.1 (lines 112–123): `symmInterval`, `HasAdditiveDensity`, `intShift`, `mulBox`,
  `HasMultiplicativeDensity`, `intScale`, worked examples on $4\mathbb{Z}$,
  `HasRelativePrimeDensity`, `ContainsQthPowerMod`, and `ContainsQthPowerModAlmostAllPrimes`.
- Section 1.2–1.3 (`\label{motivation}`, lines 125–154): `IsPerfectPow`, `qthPowerPoly`, `kSubsets`,
  `HasAdditiveSubsetDensity`, `HasMultiplicativeSubsetDensity`,
  `exists_pos_const_add_mul_le_of_tendsto_zero`, and `qthPowerAlmostAllSubsets`.
- Section 2.1–2.1.1 (`\label{preliminary}`, lines 169–173): `radQ`,
  `IsLinearCovering`, `IsHyperplaneCovering`, `radQPrimeFactors`, `hyperplaneExp`,
  `associatedHyperplane`, and `associatedHyperplanes`.

## Formalization Notes

None within the scope of this module (in Section 2.1.1, line 172, the summation upper index written
as $k$ is a benign index typo for the ambient dimension $r$).
-/

public section

open scoped NumberField Polynomial symmDiff
open Filter IsDedekindDomain

namespace Papers.arxiv_2308_13167

private theorem finsetRatio_nonneg {α : Type*} {F : ℕ → Finset α} {d : ℕ → ℝ} {A : Set α} {δ : ℝ}
    (hd : ∀ N, 0 ≤ d N)
    (h : Tendsto (fun N ↦ ((A ∩ (F N : Set α)).ncard : ℝ) / d N) atTop (nhds δ)) : 0 ≤ δ :=
  ge_of_tendsto' h fun N ↦ div_nonneg (Nat.cast_nonneg _) (hd N)

private theorem finsetRatio_le_one {α : Type*} {F : ℕ → Finset α} {d : ℕ → ℝ} {A : Set α} {δ : ℝ}
    (hcard : ∀ᶠ N in atTop, 0 < d N ∧ ((F N).card : ℝ) ≤ d N)
    (h : Tendsto (fun N ↦ ((A ∩ (F N : Set α)).ncard : ℝ) / d N) atTop (nhds δ)) : δ ≤ 1 := by
  refine le_of_tendsto h (hcard.mono fun N ⟨hpos, hle⟩ ↦ div_le_one_of_le₀ ?_ hpos.le)
  have hnc : (A ∩ (F N : Set α)).ncard ≤ (F N).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard Set.inter_subset_right (F N).finite_toSet
  exact (Nat.cast_le.mpr hnc).trans hle

private theorem finsetRatio_union {α : Type*} {F : ℕ → Finset α} {d : ℕ → ℝ} {A₁ A₂ : Set α}
    {δ₁ δ₂ : ℝ}
    (h₁ : Tendsto (fun N ↦ ((A₁ ∩ (F N : Set α)).ncard : ℝ) / d N) atTop (nhds δ₁))
    (h₂ : Tendsto (fun N ↦ ((A₂ ∩ (F N : Set α)).ncard : ℝ) / d N) atTop (nhds δ₂))
    (hd : Disjoint A₁ A₂) :
    Tendsto (fun N ↦ (((A₁ ∪ A₂) ∩ (F N : Set α)).ncard : ℝ) / d N) atTop (nhds (δ₁ + δ₂)) := by
  refine (h₁.add h₂).congr fun N ↦ ?_
  have hf₁ : (A₁ ∩ (F N : Set α)).Finite := (F N).finite_toSet.subset Set.inter_subset_right
  have hf₂ : (A₂ ∩ (F N : Set α)).Finite := (F N).finite_toSet.subset Set.inter_subset_right
  have hdN : Disjoint (A₁ ∩ (F N : Set α)) (A₂ ∩ (F N : Set α)) :=
    hd.mono Set.inter_subset_left Set.inter_subset_left
  simp only [Set.union_inter_distrib_right, Set.ncard_union_eq hdN hf₁ hf₂, Nat.cast_add, add_div]

private theorem finsetRatio_compl {α : Type*} {F : ℕ → Finset α} {d : ℕ → ℝ} {A : Set α} {δ : ℝ}
    (hd : ∀ N, d N ≠ 0 ∧ ((F N).card : ℝ) = d N)
    (h : Tendsto (fun N ↦ ((A ∩ (F N : Set α)).ncard : ℝ) / d N) atTop (nhds δ)) :
    Tendsto (fun N ↦ ((Aᶜ ∩ (F N : Set α)).ncard : ℝ) / d N) atTop (nhds (1 - δ)) := by
  refine (tendsto_const_nhds.sub h).congr fun N ↦ ?_
  have hf₁ : (A ∩ (F N : Set α)).Finite := (F N).finite_toSet.subset Set.inter_subset_right
  have hf₂ : (Aᶜ ∩ (F N : Set α)).Finite := (F N).finite_toSet.subset Set.inter_subset_right
  have hdisj : Disjoint (A ∩ (F N : Set α)) (Aᶜ ∩ (F N : Set α)) :=
    disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  have hsum : ((A ∩ (F N : Set α)).ncard : ℝ) + ((Aᶜ ∩ (F N : Set α)).ncard : ℝ) = d N := by
    rw [← Nat.cast_add, ← Set.ncard_union_eq hdisj hf₁ hf₂, ← Set.union_inter_distrib_right,
      Set.union_compl_self, Set.univ_inter, Set.ncard_coe_finset, (hd N).2]
  have hsub : ((Aᶜ ∩ (F N : Set α)).ncard : ℝ) = d N - ((A ∩ (F N : Set α)).ncard : ℝ) := by
    linarith
  rw [hsub, sub_div, div_self (hd N).1]

/-! ### 1. Perfect `q`-th powers in `ℤ` -/

/-- An integer `a` is a perfect `q`-th power if `z ^ q = a` for some integer `z`. -/
def IsPerfectPow (q : ℕ) (a : ℤ) : Prop := ∃ z : ℤ, z ^ q = a
theorem isPerfectPow_def (q : ℕ) (a : ℤ) : IsPerfectPow q a = (∃ z : ℤ, z ^ q = a) := by rfl
@[simp, grind =] theorem isPerfectPow_iff {q : ℕ} {a : ℤ} :
    IsPerfectPow q a ↔ ∃ z : ℤ, z ^ q = a := Iff.rfl

/-- `IsPerfectPow 2` coincides with `IsSquare` on `ℤ`. -/
theorem isPerfectPow_two_iff_isSquare {a : ℤ} : IsPerfectPow 2 a ↔ IsSquare a := by
  simp only [isPerfectPow_iff, IsSquare, sq, eq_comm]

/-- For `q ≠ 0`, `0` is a perfect `q`-th power. -/
theorem isPerfectPow_zero {q : ℕ} (hq : q ≠ 0) : IsPerfectPow q 0 := ⟨0, zero_pow hq⟩
/-- Every `1 : ℤ` is a perfect `q`-th power. -/
theorem isPerfectPow_one (q : ℕ) : IsPerfectPow q 1 := ⟨1, one_pow q⟩
/-- For odd `q`, `-1` is a perfect `q`-th power. -/
theorem isPerfectPow_neg_one_of_odd {q : ℕ} (hq : Odd q) : IsPerfectPow q (-1) :=
  ⟨-1, hq.neg_one_pow⟩

/-- Perfect `q`-th powers in `ℤ` are closed under multiplication. -/
theorem isPerfectPow_mul {q : ℕ} {a b : ℤ} (ha : IsPerfectPow q a) (hb : IsPerfectPow q b) :
    IsPerfectPow q (a * b) := by
  rcases ha with ⟨za, rfl⟩; rcases hb with ⟨zb, rfl⟩; exact ⟨za * zb, mul_pow za zb q⟩

/-- For `q ≠ 0`, an integer that is not a perfect `q`-th power is nonzero. -/
theorem ne_zero_of_not_isPerfectPow {q : ℕ} {b : ℤ} (hq : q ≠ 0) (hb : ¬ IsPerfectPow q b) :
    b ≠ 0 := fun h ↦ hb (h ▸ isPerfectPow_zero hq)

/-- For odd `q`, any `b : ℤ` with `¬ IsPerfectPow q b` satisfies `1 < b.natAbs`. -/
theorem one_lt_natAbs_of_not_isPerfectPow_of_odd {q : ℕ} {b : ℤ} (hq : Odd q)
    (hb : ¬ IsPerfectPow q b) : 1 < b.natAbs := by
  by_contra! hle; interval_cases h : b.natAbs
  · exact ne_zero_of_not_isPerfectPow hq.pos.ne' hb (Int.natAbs_eq_zero.mp h)
  · rcases Int.natAbs_eq_iff.mp h with rfl | rfl
    · exact hb (isPerfectPow_one q)
    · exact hb (isPerfectPow_neg_one_of_odd hq)

/-! ### 2. Symmetric intervals and additive density `d(A)` -/

/-- The symmetric integer interval `[-N, N] ∩ ℤ` as a `Finset ℤ`. -/
def symmInterval (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
theorem symmInterval_def (N : ℕ) : symmInterval N = Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

@[simp, grind =] theorem mem_symmInterval_iff {N : ℕ} {x : ℤ} :
    x ∈ symmInterval N ↔ -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := Finset.mem_Icc

/-- An integer lies in `symmInterval N` if and only if `x.natAbs ≤ N`. -/
theorem mem_symmInterval_iff_natAbs_le {N : ℕ} {x : ℤ} : x ∈ symmInterval N ↔ x.natAbs ≤ N := by
  rw [mem_symmInterval_iff]; omega

@[simp, grind =] theorem card_symmInterval (N : ℕ) : (symmInterval N).card = 2 * N + 1 := by
  rw [symmInterval_def, Int.card_Icc]; omega

/-- `symmInterval` is monotone in `N`. -/
theorem symmInterval_mono : Monotone symmInterval := fun _ _ hMN _ hx ↦
  mem_symmInterval_iff_natAbs_le.mpr ((mem_symmInterval_iff_natAbs_le.mp hx).trans hMN)

/-- A subset `A ⊆ ℤ` has *additive density* `δ` (`d(A) = δ`) if
`|A ∩ [-N, N]| / (2N + 1) → δ` as `N → ∞`. -/
def HasAdditiveDensity (A : Set ℤ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((A ∩ (symmInterval N : Set ℤ)).ncard : ℝ) / (2 * (N : ℝ) + 1))
    atTop (nhds δ)

theorem hasAdditiveDensity_def (A : Set ℤ) (δ : ℝ) :
    HasAdditiveDensity A δ =
      Tendsto (fun N : ℕ ↦ ((A ∩ (symmInterval N : Set ℤ)).ncard : ℝ) / (2 * (N : ℝ) + 1))
        atTop (nhds δ) := by rfl

theorem hasAdditiveDensity_iff {A : Set ℤ} {δ : ℝ} :
    HasAdditiveDensity A δ ↔
      Tendsto (fun N : ℕ ↦ ((A ∩ (symmInterval N : Set ℤ)).ncard : ℝ) / (2 * (N : ℝ) + 1))
        atTop (nhds δ) := Iff.rfl

/-- Additive density, when it exists, is unique. -/
theorem HasAdditiveDensity.unique {A : Set ℤ} {δ₁ δ₂ : ℝ}
    (h₁ : HasAdditiveDensity A δ₁) (h₂ : HasAdditiveDensity A δ₂) : δ₁ = δ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Additive density is nonnegative. -/
theorem HasAdditiveDensity.nonneg {A : Set ℤ} {δ : ℝ} (h : HasAdditiveDensity A δ) : 0 ≤ δ :=
  finsetRatio_nonneg (fun _ ↦ by positivity) h

/-- Additive density is at most `1`. -/
theorem HasAdditiveDensity.le_one {A : Set ℤ} {δ : ℝ} (h : HasAdditiveDensity A δ) : δ ≤ 1 :=
  finsetRatio_le_one (Eventually.of_forall fun N ↦ ⟨by positivity, by simp⟩) h

@[simp] theorem hasAdditiveDensity_empty : HasAdditiveDensity ∅ 0 := by
  simp [hasAdditiveDensity_iff]

@[simp] theorem hasAdditiveDensity_univ : HasAdditiveDensity Set.univ 1 := by
  rw [hasAdditiveDensity_iff]
  refine tendsto_const_nhds.congr fun N ↦ ?_
  rw [Set.univ_inter, Set.ncard_coe_finset, card_symmInterval]; push_cast
  exact (div_self (by positivity)).symm

/-- Additive density is finitely additive on disjoint subsets of `ℤ`. -/
theorem HasAdditiveDensity.union {A₁ A₂ : Set ℤ} {δ₁ δ₂ : ℝ}
    (h₁ : HasAdditiveDensity A₁ δ₁) (h₂ : HasAdditiveDensity A₂ δ₂) (hd : Disjoint A₁ A₂) :
    HasAdditiveDensity (A₁ ∪ A₂) (δ₁ + δ₂) := finsetRatio_union h₁ h₂ hd

/-- If `A` has additive density `δ`, then `Aᶜ` has additive density `1 - δ`. -/
theorem HasAdditiveDensity.compl {A : Set ℤ} {δ : ℝ} (h : HasAdditiveDensity A δ) :
    HasAdditiveDensity Aᶜ (1 - δ) := finsetRatio_compl (fun N ↦ ⟨by positivity, by simp⟩) h

/-- The additive translate `A + k = {a + k : a ∈ A}` of `A ⊆ ℤ` by `k ∈ ℤ`. -/
def intShift (A : Set ℤ) (k : ℤ) : Set ℤ := {m : ℤ | ∃ a ∈ A, a + k = m}
theorem intShift_def (A : Set ℤ) (k : ℤ) : intShift A k = {m : ℤ | ∃ a ∈ A, a + k = m} := by rfl
@[simp, grind =] theorem mem_intShift_iff {A : Set ℤ} {k m : ℤ} :
    m ∈ intShift A k ↔ ∃ a ∈ A, a + k = m := Iff.rfl
@[simp] theorem intShift_zero (A : Set ℤ) : intShift A 0 = A := by ext; simp

/-- Iterated integer translation adds the shift amounts. -/
theorem intShift_intShift (A : Set ℤ) (k₁ k₂ : ℤ) :
    intShift (intShift A k₁) k₂ = intShift A (k₁ + k₂) := by
  ext m; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a + k₁, ⟨a, ha, rfl⟩, by ring⟩

private theorem ncard_inter_symmInterval_le_intShift_add (B : Set ℤ) (k : ℤ) (N : ℕ) :
    (B ∩ (symmInterval N : Set ℤ)).ncard ≤
      (intShift B k ∩ (symmInterval N : Set ℤ)).ncard + 2 * k.natAbs := by
  have himg : (fun a : ℤ ↦ a + k) '' (B ∩ (symmInterval N : Set ℤ)) ⊆
      (intShift B k ∩ (symmInterval N : Set ℤ)) ∪
        ((symmInterval (N + k.natAbs) \ symmInterval N : Finset ℤ) : Set ℤ) := by
    rintro m ⟨a, ⟨haB, haN⟩, rfl⟩
    have haN' : a.natAbs ≤ N := mem_symmInterval_iff_natAbs_le.mp (Finset.mem_coe.mp haN)
    have hm_big : a + k ∈ symmInterval (N + k.natAbs) :=
      mem_symmInterval_iff_natAbs_le.mpr ((Int.natAbs_add_le a k).trans (by omega))
    by_cases hmN : a + k ∈ (symmInterval N : Set ℤ)
    · exact Or.inl ⟨⟨a, haB, rfl⟩, hmN⟩
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hm_big, Finset.mem_coe.not.mp hmN⟩))
  have hfin₁ : (intShift B k ∩ (symmInterval N : Set ℤ)).Finite :=
    (symmInterval N).finite_toSet.subset Set.inter_subset_right
  have hcard : (symmInterval (N + k.natAbs) \ symmInterval N).card = 2 * k.natAbs := by
    rw [Finset.card_sdiff_of_subset (symmInterval_mono (Nat.le_add_right N k.natAbs)),
      card_symmInterval, card_symmInterval]; omega
  calc (B ∩ (symmInterval N : Set ℤ)).ncard
      = ((fun a : ℤ ↦ a + k) '' (B ∩ (symmInterval N : Set ℤ))).ncard :=
        (Set.ncard_image_of_injective _ (add_left_injective k)).symm
    _ ≤ ((intShift B k ∩ (symmInterval N : Set ℤ)) ∪
          ((symmInterval (N + k.natAbs) \ symmInterval N : Finset ℤ) : Set ℤ)).ncard :=
        Set.ncard_le_ncard himg (hfin₁.union (Finset.finite_toSet _))
    _ ≤ (intShift B k ∩ (symmInterval N : Set ℤ)).ncard +
          (((symmInterval (N + k.natAbs) \ symmInterval N : Finset ℤ) : Set ℤ)).ncard :=
        Set.ncard_union_le _ _
    _ = (intShift B k ∩ (symmInterval N : Set ℤ)).ncard + 2 * k.natAbs := by
        rw [Set.ncard_coe_finset, hcard]

/-- **Shift invariance of additive density.** If `A ⊆ ℤ` has additive density `δ`, then for every
`k ∈ ℤ` the translate `A + k` also has additive density `δ`. -/
theorem HasAdditiveDensity.intShift {A : Set ℤ} {δ : ℝ} (h : HasAdditiveDensity A δ) (k : ℤ) :
    HasAdditiveDensity (Papers.arxiv_2308_13167.intShift A k) δ := by
  rw [hasAdditiveDensity_iff] at h ⊢
  have hzero : Tendsto (fun N : ℕ ↦ (2 * (k.natAbs : ℝ)) / (2 * (N : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using h.sub hzero)
    (by simpa only [add_zero] using h.add hzero) (fun N ↦ ?_) (fun N ↦ ?_)
  · have h1 : ((A ∩ (symmInterval N : Set ℤ)).ncard : ℝ) ≤
        ((Papers.arxiv_2308_13167.intShift A k ∩ (symmInterval N : Set ℤ)).ncard : ℝ) +
          2 * (k.natAbs : ℝ) := by exact_mod_cast ncard_inter_symmInterval_le_intShift_add A k N
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h2 := ncard_inter_symmInterval_le_intShift_add
      (Papers.arxiv_2308_13167.intShift A k) (-k) N
    rw [intShift_intShift, add_neg_cancel, intShift_zero, Int.natAbs_neg] at h2
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)

/-- Translating `A` by `k` preserves additive density in both directions. -/
theorem hasAdditiveDensity_intShift_iff {A : Set ℤ} {δ : ℝ} {k : ℤ} :
    HasAdditiveDensity (intShift A k) δ ↔ HasAdditiveDensity A δ :=
  ⟨fun h ↦ by simpa [intShift_intShift] using h.intShift (-k), fun h ↦ h.intShift k⟩

/-- The complement `ℤ \ 4ℤ` decomposes as `(4ℤ + 1) ∪ (4ℤ + 2) ∪ (4ℤ + 3)`. -/
theorem compl_fourMul_eq_biUnion_intShift :
    ({m : ℤ | 4 ∣ m}ᶜ : Set ℤ) =
      ⋃ i ∈ ({1, 2, 3} : Finset ℤ), intShift {m : ℤ | 4 ∣ m} i := by
  ext m
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_insert,
    Finset.mem_singleton, mem_intShift_iff]
  constructor
  · intro hm
    refine ⟨m % 4, ?_, 4 * (m / 4), ⟨m / 4, rfl⟩, by omega⟩
    have : m % 4 ≠ 0 := fun h0 ↦ hm (Int.dvd_of_emod_eq_zero h0)
    omega
  · rintro ⟨i, hi, _, ⟨q, rfl⟩, rfl⟩ ⟨q', hq'⟩
    rcases hi with rfl | rfl | rfl <;> omega

/-- The subgroup `4ℤ` of multiples of `4` has additive density `1 / 4`. -/
theorem hasAdditiveDensity_fourMul : HasAdditiveDensity {m : ℤ | 4 ∣ m} (1 / 4) := by
  rw [hasAdditiveDensity_iff]
  have hcount : ∀ N : ℕ, ({m : ℤ | 4 ∣ m} ∩ (symmInterval N : Set ℤ)).ncard =
      2 * (N / 4) + 1 := fun N ↦ by
    have himg : ({m : ℤ | 4 ∣ m} ∩ (symmInterval N : Set ℤ)) =
        (fun q : ℤ ↦ 4 * q) '' (symmInterval (N / 4) : Set ℤ) := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe,
        mem_symmInterval_iff_natAbs_le, Set.mem_image]
      constructor
      · rintro ⟨⟨q, rfl⟩, hm⟩
        exact ⟨q, by rw [Int.natAbs_mul] at hm; change 4 * q.natAbs ≤ N at hm; omega, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, rfl⟩, by rw [Int.natAbs_mul]; change 4 * q.natAbs ≤ N; omega⟩
    rw [himg, Set.ncard_image_of_injective _ (mul_right_injective₀ (by norm_num : (4 : ℤ) ≠ 0)),
      Set.ncard_coe_finset, card_symmInterval]
  have hzero : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (2 * (N : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hzero)
    (by simpa only [add_zero] using tendsto_const_nhds.add hzero)
    (fun N ↦ ?_) (fun N ↦ ?_)
  · rw [hcount N]
    have hpos : 0 < 2 * (N : ℝ) + 1 := by positivity
    have hnat : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : N ≤ 4 * (N / 4) + 3)
    have hEq : (1 / 4 : ℝ) - 2 / (2 * (N : ℝ) + 1) =
        ((1 / 4 : ℝ) * (2 * (N : ℝ) + 1) - 2) / (2 * (N : ℝ) + 1) := by field_simp
    rw [hEq]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    push_cast; linarith
  · rw [hcount N]
    have hpos : 0 < 2 * (N : ℝ) + 1 := by positivity
    have hnat : 4 * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 4
    have hEq : (1 / 4 : ℝ) + 2 / (2 * (N : ℝ) + 1) =
        ((1 / 4 : ℝ) * (2 * (N : ℝ) + 1) + 2) / (2 * (N : ℝ) + 1) := by field_simp
    rw [hEq]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    push_cast; linarith

/-- The complement `ℤ \ 4ℤ` has additive density `3 / 4`. -/
theorem hasAdditiveDensity_compl_fourMul : HasAdditiveDensity ({m : ℤ | 4 ∣ m}ᶜ) (3 / 4) := by
  convert hasAdditiveDensity_fourMul.compl using 1; norm_num

/-! ### 3. Multiplicative box `[N]^×` and multiplicative density `d^×(A)` -/

/-- The integer `(±1) · ∏_{i < N} p_{i+1}^{e_i}` determined by a sign `s : Bool` and an exponent
tuple `e : Fin N → Fin (N + 1)`, where `p_{i+1} = Nat.nth Nat.Prime i`. -/
noncomputable def mulBoxElem (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1)) : ℤ :=
  (if s then 1 else -1) * ∏ i : Fin N, (Nat.nth Nat.Prime i : ℤ) ^ (e i : ℕ)
theorem mulBoxElem_def (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1)) :
    mulBoxElem N s e =
      (if s then 1 else -1) * ∏ i : Fin N, (Nat.nth Nat.Prime i : ℤ) ^ (e i : ℕ) := by rfl

/-- The natural absolute value of `mulBoxElem N s e` is `∏_{i < N} p_{i+1}^{e_i}`. -/
theorem natAbs_mulBoxElem (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1)) :
    (mulBoxElem N s e).natAbs = ∏ i : Fin N, (Nat.nth Nat.Prime i) ^ (e i : ℕ) := by
  have hcast : (∏ i : Fin N, (Nat.nth Nat.Prime i : ℤ) ^ (e i : ℕ)) =
      ((∏ i : Fin N, (Nat.nth Nat.Prime i) ^ (e i : ℕ) : ℕ) : ℤ) := by push_cast; rfl
  rw [mulBoxElem_def, hcast, Int.natAbs_mul]; cases s <;> simp

/-- Every element `mulBoxElem N s e` is nonzero. -/
theorem mulBoxElem_ne_zero (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1)) :
    mulBoxElem N s e ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_mulBoxElem]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (Nat.prime_nth_prime i).ne_zero

/-- `mulBoxElem N s e` is positive if and only if `s = true`. -/
theorem mulBoxElem_pos_iff (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1)) :
    0 < mulBoxElem N s e ↔ s = true := by
  have hprod : (0 : ℤ) < ∏ i : Fin N, (Nat.nth Nat.Prime i : ℤ) ^ (e i : ℕ) :=
    Finset.prod_pos fun i _ ↦ pow_pos (by exact_mod_cast (Nat.prime_nth_prime i).pos) _
  rw [mulBoxElem_def]; cases s <;> simp [hprod, not_lt_of_ge hprod.le]

/-- Negating `mulBoxElem N s e` flips the sign bit `s`. -/
theorem neg_mulBoxElem (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1)) :
    -mulBoxElem N s e = mulBoxElem N (!s) e := by
  rw [mulBoxElem_def, mulBoxElem_def]; cases s <;> simp

/-- Prime factorization of `(mulBoxElem N s e).natAbs` at `Nat.nth Nat.Prime i` equals `e i`. -/
theorem factorization_natAbs_mulBoxElem_nth (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1))
    (i : Fin N) :
    (mulBoxElem N s e).natAbs.factorization (Nat.nth Nat.Prime i) = (e i : ℕ) := by
  rw [natAbs_mulBoxElem, Nat.factorization_prod_apply fun (j : Fin N) _ ↦
    pow_ne_zero _ (Nat.prime_nth_prime (j : ℕ)).ne_zero]
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hterm : ∀ j : Fin N,
      ((Nat.nth Nat.Prime (j : ℕ)) ^ (e j : ℕ)).factorization (Nat.nth Nat.Prime (i : ℕ)) =
        if j = i then (e j : ℕ) else 0 := fun j ↦ by
    rw [(Nat.prime_nth_prime (j : ℕ)).factorization_pow, Finsupp.single_apply]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (Fin.ext (hinj h₁)) h₂
    · exact absurd (congrArg (fun k : Fin N ↦ Nat.nth Nat.Prime (k : ℕ)) h₂) h₁
    · rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq' Finset.univ i]; simp

/-- Prime factorization of `(mulBoxElem N s e).natAbs` vanishes away from the first `N` primes. -/
theorem factorization_natAbs_mulBoxElem_of_forall_ne (N : ℕ) (s : Bool) (e : Fin N → Fin (N + 1))
    {p : ℕ} (hp : ∀ i : Fin N, p ≠ Nat.nth Nat.Prime i) :
    (mulBoxElem N s e).natAbs.factorization p = 0 := by
  rw [natAbs_mulBoxElem, Nat.factorization_prod_apply fun (j : Fin N) _ ↦
    pow_ne_zero _ (Nat.prime_nth_prime (j : ℕ)).ne_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(Nat.prime_nth_prime (j : ℕ)).factorization_pow, Finsupp.single_apply]
  split_ifs with h
  · exact absurd h.symm (hp j)
  · rfl

/-- By uniqueness of prime factorization and sign, `(s, e) ↦ mulBoxElem N s e` is injective. -/
theorem mulBoxElem_injective (N : ℕ) :
    Function.Injective (fun p : Bool × (Fin N → Fin (N + 1)) ↦ mulBoxElem N p.1 p.2) := by
  rintro ⟨s₁, e₁⟩ ⟨s₂, e₂⟩ h; dsimp only at h
  have hs : s₁ = s₂ := Bool.eq_iff_iff.mpr <| by
    rw [← mulBoxElem_pos_iff N s₁ e₁, ← mulBoxElem_pos_iff N s₂ e₂, h]
  have he : e₁ = e₂ := funext fun i ↦ Fin.ext <| by
    rw [← factorization_natAbs_mulBoxElem_nth N s₁ e₁ i,
      ← factorization_natAbs_mulBoxElem_nth N s₂ e₂ i, h]
  exact Prod.ext hs he

/-- The multiplicative box `[N]^× = {± p_1^{e_1} ⋯ p_N^{e_N} : 0 ≤ e_i ≤ N}` as a `Finset ℤ`. -/
noncomputable def mulBox (N : ℕ) : Finset ℤ :=
  Finset.univ.image (fun p : Bool × (Fin N → Fin (N + 1)) ↦ mulBoxElem N p.1 p.2)
theorem mulBox_def (N : ℕ) :
    mulBox N =
      Finset.univ.image (fun p : Bool × (Fin N → Fin (N + 1)) ↦ mulBoxElem N p.1 p.2) := by rfl

/-- Membership in `mulBox N` in terms of `mulBoxElem`. -/
theorem mem_mulBox_iff_exists {N : ℕ} {x : ℤ} :
    x ∈ mulBox N ↔ ∃ (s : Bool) (e : Fin N → Fin (N + 1)), mulBoxElem N s e = x := by
  simp [mulBox_def, Prod.exists]

@[simp, grind =] theorem card_mulBox (N : ℕ) : (mulBox N).card = 2 * (N + 1) ^ N := by
  rw [mulBox_def, Finset.card_image_of_injective _ (mulBoxElem_injective N), Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Zero never belongs to `mulBox N`. -/
theorem zero_notMem_mulBox (N : ℕ) : (0 : ℤ) ∉ mulBox N := by
  rw [mem_mulBox_iff_exists]; rintro ⟨s, e, h⟩; exact mulBoxElem_ne_zero N s e h

/-- `mulBox N` is closed under negation. -/
@[simp] theorem neg_mem_mulBox_iff {N : ℕ} {x : ℤ} : -x ∈ mulBox N ↔ x ∈ mulBox N := by
  have hneg : ∀ y : ℤ, y ∈ mulBox N → -y ∈ mulBox N := fun y hy ↦ by
    rcases mem_mulBox_iff_exists.mp hy with ⟨s, e, rfl⟩
    exact mem_mulBox_iff_exists.mpr ⟨!s, e, (neg_mulBoxElem N s e).symm⟩
  exact ⟨fun h ↦ by simpa using hneg (-x) h, hneg x⟩

/-- Prime-factorization characterization of membership in `mulBox N`. -/
theorem mem_mulBox_iff_factorization {N : ℕ} {x : ℤ} :
    x ∈ mulBox N ↔
      x ≠ 0 ∧ (∀ p ∈ x.natAbs.primeFactors, ∃ i : Fin N, p = Nat.nth Nat.Prime i) ∧
        ∀ i : Fin N, x.natAbs.factorization (Nat.nth Nat.Prime i) ≤ N := by
  constructor
  · rintro hx
    rcases mem_mulBox_iff_exists.mp hx with ⟨s, e, rfl⟩
    refine ⟨mulBoxElem_ne_zero N s e, fun p hp ↦ ?_, fun i ↦ ?_⟩
    · by_contra! hne
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      exact hp (factorization_natAbs_mulBoxElem_of_forall_ne N s e hne)
    · rw [factorization_natAbs_mulBoxElem_nth]
      exact Nat.le_of_lt_succ (e i).isLt
  · rintro ⟨hx0, hsupp, hle⟩
    rw [mem_mulBox_iff_exists]
    let e : Fin N → Fin (N + 1) :=
      fun i ↦ ⟨x.natAbs.factorization (Nat.nth Nat.Prime i), Nat.lt_succ_of_le (hle i)⟩
    refine ⟨decide (0 < x), e, ?_⟩
    have hnat : (mulBoxElem N (decide (0 < x)) e).natAbs = x.natAbs := by
      refine Nat.eq_of_factorization_eq
        (Int.natAbs_ne_zero.mpr (mulBoxElem_ne_zero N _ e))
        (Int.natAbs_ne_zero.mpr hx0) fun p ↦ ?_
      by_cases hp : ∃ i : Fin N, p = Nat.nth Nat.Prime i
      · rcases hp with ⟨i, rfl⟩
        exact factorization_natAbs_mulBoxElem_nth N _ e i
      · push Not at hp
        rw [factorization_natAbs_mulBoxElem_of_forall_ne N _ e hp]
        by_contra hfp
        have hmem : p ∈ x.natAbs.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact Ne.symm hfp
        rcases hsupp p hmem with ⟨i, hi⟩
        exact hp i hi
    rcases lt_trichotomy 0 x with hpos | rfl | hneg
    · have h1 : mulBoxElem N true e = ((mulBoxElem N true e).natAbs : ℤ) := by
        rw [natAbs_mulBoxElem, mulBoxElem_def]; push_cast; simp
      simp only [decide_eq_true hpos] at hnat ⊢
      rw [h1, hnat, Int.natAbs_of_nonneg hpos.le]
    · exact absurd rfl hx0
    · have h1 : mulBoxElem N false e = -((mulBoxElem N false e).natAbs : ℤ) := by
        rw [natAbs_mulBoxElem, mulBoxElem_def]; push_cast; simp
      simp only [decide_eq_false (not_lt.mpr hneg.le)] at hnat ⊢
      rw [h1, hnat, Int.ofNat_natAbs_of_nonpos hneg.le, neg_neg]

/-- A subset `A ⊆ ℤ` has *multiplicative density* `δ` (`d^×(A) = δ`) if
`|A ∩ [N]^×| / (2 (N + 1)^N) → δ` as `N → ∞`. -/
def HasMultiplicativeDensity (A : Set ℤ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((A ∩ (mulBox N : Set ℤ)).ncard : ℝ) / (2 * ((N : ℝ) + 1) ^ N))
    atTop (nhds δ)
theorem hasMultiplicativeDensity_def (A : Set ℤ) (δ : ℝ) :
    HasMultiplicativeDensity A δ =
      Tendsto (fun N : ℕ ↦ ((A ∩ (mulBox N : Set ℤ)).ncard : ℝ) / (2 * ((N : ℝ) + 1) ^ N))
        atTop (nhds δ) := by rfl
theorem hasMultiplicativeDensity_iff {A : Set ℤ} {δ : ℝ} :
    HasMultiplicativeDensity A δ ↔
      Tendsto (fun N : ℕ ↦ ((A ∩ (mulBox N : Set ℤ)).ncard : ℝ) / (2 * ((N : ℝ) + 1) ^ N))
        atTop (nhds δ) := Iff.rfl

/-- Multiplicative density, when it exists, is unique. -/
theorem HasMultiplicativeDensity.unique {A : Set ℤ} {δ₁ δ₂ : ℝ}
    (h₁ : HasMultiplicativeDensity A δ₁) (h₂ : HasMultiplicativeDensity A δ₂) : δ₁ = δ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Multiplicative density is nonnegative. -/
theorem HasMultiplicativeDensity.nonneg {A : Set ℤ} {δ : ℝ}
    (h : HasMultiplicativeDensity A δ) : 0 ≤ δ := finsetRatio_nonneg (fun _ ↦ by positivity) h

/-- Multiplicative density is at most `1`. -/
theorem HasMultiplicativeDensity.le_one {A : Set ℤ} {δ : ℝ}
    (h : HasMultiplicativeDensity A δ) : δ ≤ 1 :=
  finsetRatio_le_one (Eventually.of_forall fun N ↦ ⟨by positivity, by simp⟩) h

@[simp] theorem hasMultiplicativeDensity_empty : HasMultiplicativeDensity ∅ 0 := by
  simp [hasMultiplicativeDensity_iff]

@[simp] theorem hasMultiplicativeDensity_univ : HasMultiplicativeDensity Set.univ 1 := by
  rw [hasMultiplicativeDensity_iff]
  refine tendsto_const_nhds.congr fun N ↦ ?_
  rw [Set.univ_inter, Set.ncard_coe_finset, card_mulBox]; push_cast
  exact (div_self (by positivity)).symm

/-- Multiplicative density is finitely additive on disjoint subsets of `ℤ`. -/
theorem HasMultiplicativeDensity.union {A₁ A₂ : Set ℤ} {δ₁ δ₂ : ℝ}
    (h₁ : HasMultiplicativeDensity A₁ δ₁) (h₂ : HasMultiplicativeDensity A₂ δ₂)
    (hd : Disjoint A₁ A₂) : HasMultiplicativeDensity (A₁ ∪ A₂) (δ₁ + δ₂) :=
  finsetRatio_union h₁ h₂ hd

/-- If `A` has multiplicative density `δ`, then `Aᶜ` has multiplicative density `1 - δ`. -/
theorem HasMultiplicativeDensity.compl {A : Set ℤ} {δ : ℝ} (h : HasMultiplicativeDensity A δ) :
    HasMultiplicativeDensity Aᶜ (1 - δ) := finsetRatio_compl (fun N ↦ ⟨by positivity, by simp⟩) h

/-- The scaled integer set `kA = {m ∈ ℤ : k ∣ m ∧ m / k ∈ A}`. -/
def intScale (k : ℤ) (A : Set ℤ) : Set ℤ := {m : ℤ | k ∣ m ∧ m / k ∈ A}
theorem intScale_def (k : ℤ) (A : Set ℤ) : intScale k A = {m : ℤ | k ∣ m ∧ m / k ∈ A} := by rfl
@[simp, grind =] theorem mem_intScale_iff {k m : ℤ} {A : Set ℤ} :
    m ∈ intScale k A ↔ k ∣ m ∧ m / k ∈ A := Iff.rfl

/-- For `k ≠ 0`, `m ∈ intScale k A` if and only if `m = k * a` for some `a ∈ A`. -/
theorem mem_intScale_iff_exists_mul {k m : ℤ} {A : Set ℤ} (hk : k ≠ 0) :
    m ∈ intScale k A ↔ ∃ a ∈ A, k * a = m :=
  ⟨fun ⟨hdvd, hm⟩ ↦ ⟨m / k, hm, Int.mul_ediv_cancel' hdvd⟩,
    fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ⟨⟨a, rfl⟩, by rwa [Int.mul_ediv_cancel_left a hk]⟩⟩

@[simp] theorem intScale_one (A : Set ℤ) : intScale 1 A = A := by ext; simp
@[simp] theorem intScale_univ (k : ℤ) : intScale k Set.univ = {m : ℤ | k ∣ m} := by ext; simp

/-- For nonzero scalars `k₁, k₂`, `intScale (k₁ * k₂) A = intScale k₁ (intScale k₂ A)`. -/
theorem intScale_mul {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (A : Set ℤ) :
    intScale (k₁ * k₂) A = intScale k₁ (intScale k₂ A) := by
  ext m
  simp only [mem_intScale_iff_exists_mul (mul_ne_zero hk₁ hk₂), mem_intScale_iff_exists_mul hk₁,
    mem_intScale_iff_exists_mul hk₂]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨k₂ * a, ⟨a, ha, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩

private theorem hasMultiplicativeDensity_intScale_neg_one_iff {A : Set ℤ} {δ : ℝ} :
    HasMultiplicativeDensity (intScale (-1) A) δ ↔ HasMultiplicativeDensity A δ := by
  have hcard : ∀ N : ℕ, (intScale (-1) A ∩ (mulBox N : Set ℤ)).ncard =
      (A ∩ (mulBox N : Set ℤ)).ncard := fun N ↦ by
    have himg : intScale (-1) A ∩ (mulBox N : Set ℤ) = Neg.neg '' (A ∩ (mulBox N : Set ℤ)) := by
      ext m
      simp only [Set.mem_inter_iff, mem_intScale_iff_exists_mul (by norm_num : (-1 : ℤ) ≠ 0),
        Finset.mem_coe, Set.mem_image, neg_one_mul]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hm⟩; exact ⟨a, ⟨ha, neg_mem_mulBox_iff.mp hm⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haN⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, neg_mem_mulBox_iff.mpr haN⟩
    rw [himg, Set.ncard_image_of_injective _ neg_injective]
  simp only [hasMultiplicativeDensity_iff, hcard]

private theorem ncard_slice_factorization_eq_le {N : ℕ} (i₀ : Fin N) :
    ({x ∈ (mulBox N : Set ℤ) |
        x.natAbs.factorization (Nat.nth Nat.Prime i₀) = N}).ncard ≤
      2 * (N + 1) ^ (N - 1) := by
  classical
  let φ : Bool × ({j : Fin N // j ≠ i₀} → Fin (N + 1)) → ℤ := fun q ↦
    mulBoxElem N q.1 (fun j ↦ if hj : j = i₀ then ⟨N, Nat.lt_succ_self N⟩ else q.2 ⟨j, hj⟩)
  have hsub : {x ∈ (mulBox N : Set ℤ) |
      x.natAbs.factorization (Nat.nth Nat.Prime i₀) = N} ⊆
      ((Finset.univ.image φ : Finset ℤ) : Set ℤ) := by
    rintro x ⟨hx, hfac⟩
    rcases mem_mulBox_iff_exists.mp (Finset.mem_coe.mp hx) with ⟨s, e, rfl⟩
    rw [factorization_natAbs_mulBoxElem_nth] at hfac
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(s, fun j ↦ e j.1), Finset.mem_univ _, ?_⟩)
    dsimp only [φ]; congr 1; funext j; split_ifs with hj
    · subst hj; exact Fin.ext hfac.symm
    · rfl
  have hcard : (Finset.univ : Finset (Bool × ({j : Fin N // j ≠ i₀} → Fin (N + 1)))).card =
      2 * (N + 1) ^ (N - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans <| by
    rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans hcard.le

private theorem hasMultiplicativeDensity_intScale_prime_iff {p : ℕ} (hp : p.Prime)
    {A : Set ℤ} {δ : ℝ} :
    HasMultiplicativeDensity (intScale (p : ℤ) A) δ ↔ HasMultiplicativeDensity A δ := by
  set i₀ : ℕ := Nat.count Nat.Prime p
  have hi₀ : Nat.nth Nat.Prime i₀ = p := Nat.nth_count hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbij : ∀ N : ℕ, i₀ < N →
      (intScale (p : ℤ) A ∩ (mulBox N : Set ℤ)) =
        (fun a : ℤ ↦ (p : ℤ) * a) ''
          {a ∈ A ∩ (mulBox N : Set ℤ) | a.natAbs.factorization p < N} := by
    intro N hN
    let idx : Fin N := ⟨i₀, hN⟩
    ext m
    simp only [Set.mem_inter_iff, mem_intScale_iff_exists_mul hp0, Finset.mem_coe, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, haA, rfl⟩, hmBox⟩
      rcases mem_mulBox_iff_factorization.mp hmBox with ⟨hm0, hsupp, hle⟩
      have ha0 : a ≠ 0 := right_ne_zero_of_mul hm0
      have hnat : ((p : ℤ) * a).natAbs = p * a.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hfp : ((p : ℤ) * a).natAbs.factorization p = 1 + a.natAbs.factorization p := by
        rw [hnat, Nat.factorization_mul hp.ne_zero (Int.natAbs_ne_zero.mpr ha0),
          Finsupp.add_apply, hp.factorization_self]
      have haBox : a ∈ mulBox N := mem_mulBox_iff_factorization.mpr ⟨ha0, fun r hr ↦ hsupp r <| by
        rw [hnat]
        exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
          dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hr).2.1 p,
          mul_ne_zero hp.ne_zero (Int.natAbs_ne_zero.mpr ha0)⟩, fun i ↦ by
        refine le_trans ?_ (hle i)
        rw [hnat, Nat.factorization_mul hp.ne_zero (Int.natAbs_ne_zero.mpr ha0), Finsupp.add_apply]
        exact Nat.le_add_left _ _⟩
      have hbound := hle idx
      rw [show Nat.nth Nat.Prime (idx : ℕ) = p from hi₀, hfp] at hbound
      exact ⟨a, ⟨⟨haA, haBox⟩, by omega⟩, rfl⟩
    · rintro ⟨a, ⟨⟨haA, haBox⟩, hlt⟩, rfl⟩
      refine ⟨⟨a, haA, rfl⟩, mem_mulBox_iff_factorization.mpr ?_⟩
      rcases mem_mulBox_iff_factorization.mp haBox with ⟨ha0, hsupp, hle⟩
      have hnat : ((p : ℤ) * a).natAbs = p * a.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine ⟨mul_ne_zero hp0 ha0, fun r hr ↦ ?_, fun i ↦ ?_⟩
      · rw [hnat, Nat.primeFactors_mul hp.ne_zero (Int.natAbs_ne_zero.mpr ha0), hp.primeFactors,
          Finset.mem_union, Finset.mem_singleton] at hr
        exact hr.elim (fun hrp ↦ ⟨idx, hrp.trans hi₀.symm⟩) (hsupp r)
      · rw [hnat, Nat.factorization_mul hp.ne_zero (Int.natAbs_ne_zero.mpr ha0), Finsupp.add_apply]
        by_cases hpi : Nat.nth Nat.Prime (i : ℕ) = p
        · rw [hpi, hp.factorization_self]; omega
        · rw [hp.factorization, Finsupp.single_apply]
          split_ifs with h
          · exact absurd h.symm hpi
          · rw [zero_add]; exact hle i
  have hdiff : Tendsto (fun N : ℕ ↦
      ((A ∩ (mulBox N : Set ℤ)).ncard : ℝ) / (2 * ((N : ℝ) + 1) ^ N) -
        ((intScale (p : ℤ) A ∩ (mulBox N : Set ℤ)).ncard : ℝ) / (2 * ((N : ℝ) + 1) ^ N))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      ((eventually_gt_atTop i₀).mono fun N hN ↦ ?_) ((eventually_gt_atTop i₀).mono fun N hN ↦ ?_)
    · rw [hbij N hN, Set.ncard_image_of_injective _ (mul_right_injective₀ hp0), ← sub_div]
      refine div_nonneg ?_ (by positivity)
      have hle := Set.ncard_le_ncard
        (s := {a ∈ A ∩ (mulBox N : Set ℤ) | a.natAbs.factorization p < N})
        (fun _ h ↦ h.1) ((mulBox N).finite_toSet.subset Set.inter_subset_right)
      have hle' : (({a ∈ A ∩ (mulBox N : Set ℤ) | a.natAbs.factorization p < N}).ncard : ℝ) ≤
          ((A ∩ (mulBox N : Set ℤ)).ncard : ℝ) := by exact_mod_cast hle
      linarith
    · rw [hbij N hN, Set.ncard_image_of_injective _ (mul_right_injective₀ hp0), ← sub_div]
      let idx : Fin N := ⟨i₀, hN⟩
      have hcov : A ∩ (mulBox N : Set ℤ) ⊆
          {a ∈ A ∩ (mulBox N : Set ℤ) | a.natAbs.factorization p < N} ∪
            {x ∈ (mulBox N : Set ℤ) | x.natAbs.factorization (Nat.nth Nat.Prime idx) = N} :=
        fun a ha ↦ by
          have hleN := (mem_mulBox_iff_factorization.mp (Finset.mem_coe.mp ha.2)).2.2 idx
          rw [show Nat.nth Nat.Prime (idx : ℕ) = p from hi₀] at hleN
          exact (lt_or_eq_of_le hleN).elim (fun hlt ↦ Or.inl ⟨ha, hlt⟩)
            (fun heq ↦ Or.inr ⟨ha.2, by simpa [idx, hi₀] using heq⟩)
      have hfin₁ : ({a ∈ A ∩ (mulBox N : Set ℤ) | a.natAbs.factorization p < N}).Finite :=
        ((mulBox N).finite_toSet.subset Set.inter_subset_right).subset fun _ h ↦ h.1
      have hfin₂ : ({x ∈ (mulBox N : Set ℤ) |
          x.natAbs.factorization (Nat.nth Nat.Prime idx) = N}).Finite :=
        (mulBox N).finite_toSet.subset fun _ h ↦ h.1
      have hncard := (Set.ncard_le_ncard hcov (hfin₁.union hfin₂)).trans <|
        (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_slice_factorization_eq_le idx) _)
      have hcast : ((A ∩ (mulBox N : Set ℤ)).ncard : ℝ) ≤
          (({a ∈ A ∩ (mulBox N : Set ℤ) | a.natAbs.factorization p < N}).ncard : ℝ) +
            2 * ((N : ℝ) + 1) ^ (N - 1) := by exact_mod_cast hncard
      have hpN : ((N : ℝ) + 1) ^ N = ((N : ℝ) + 1) ^ (N - 1) * ((N : ℝ) + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hN)]
      have hpow : (2 * ((N : ℝ) + 1) ^ (N - 1)) / (2 * ((N : ℝ) + 1) ^ N) =
          1 / ((N : ℝ) + 1) := by
        rw [hpN]
        have : ((N : ℝ) + 1) ≠ 0 := by positivity
        have : ((N : ℝ) + 1) ^ (N - 1) ≠ 0 := by positivity
        field_simp
      rw [← hpow]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  simp only [hasMultiplicativeDensity_iff]
  exact ⟨fun hs ↦ by simpa [sub_add_cancel] using hdiff.add hs,
    fun hA ↦ by simpa [sub_sub_cancel] using hA.sub hdiff⟩

private theorem hasMultiplicativeDensity_intScale_nat_iff :
    ∀ n : ℕ, n ≠ 0 → ∀ {A : Set ℤ} {δ : ℝ},
      HasMultiplicativeDensity (intScale (n : ℤ) A) δ ↔ HasMultiplicativeDensity A δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 A δ
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      let m : ℕ := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm0 : m ≠ 0 := fun hm ↦ hn0 (by rw [← hpm, hm, mul_zero])
      have hmlt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have hcast : (n : ℤ) = (p : ℤ) * (m : ℤ) := by exact_mod_cast hpm.symm
      rw [hcast, intScale_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hm0),
        hasMultiplicativeDensity_intScale_prime_iff hp, ih m hmlt hm0]

/-- Scaling `A ⊆ ℤ` by any nonzero `k ∈ ℤ` preserves multiplicative density in both directions. -/
theorem hasMultiplicativeDensity_intScale_iff {k : ℤ} (hk : k ≠ 0) {A : Set ℤ} {δ : ℝ} :
    HasMultiplicativeDensity (intScale k A) δ ↔ HasMultiplicativeDensity A δ := by
  rcases lt_trichotomy 0 k with hpos | rfl | hneg
  · rw [(Int.natAbs_of_nonneg hpos.le).symm]
    exact hasMultiplicativeDensity_intScale_nat_iff k.natAbs (Int.natAbs_ne_zero.mpr hk)
  · exact absurd rfl hk
  · have hk_eq : k = (-1) * (k.natAbs : ℤ) := by
      rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos hneg.le, neg_neg]
    have hna : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
    rw [hk_eq, intScale_mul (by norm_num) (by exact_mod_cast hna),
      hasMultiplicativeDensity_intScale_neg_one_iff,
      hasMultiplicativeDensity_intScale_nat_iff k.natAbs hna]

/-- **Scaling invariance of multiplicative density.** If `A ⊆ ℤ` has multiplicative density `δ`,
then for every nonzero integer `k`, `kA` also has multiplicative density `δ`. -/
theorem HasMultiplicativeDensity.intScale {A : Set ℤ} {δ : ℝ} (h : HasMultiplicativeDensity A δ)
    {k : ℤ} (hk : k ≠ 0) : HasMultiplicativeDensity (Papers.arxiv_2308_13167.intScale k A) δ :=
  (hasMultiplicativeDensity_intScale_iff hk).mpr h

/-- The subgroup `4ℤ` of multiples of `4` has multiplicative density `1`. -/
theorem hasMultiplicativeDensity_fourMul : HasMultiplicativeDensity {m : ℤ | 4 ∣ m} 1 := by
  rw [← intScale_univ 4]; exact hasMultiplicativeDensity_univ.intScale (by norm_num)

/-- The complement `ℤ \ 4ℤ` has multiplicative density `0`. -/
theorem hasMultiplicativeDensity_compl_fourMul :
    HasMultiplicativeDensity ({m : ℤ | 4 ∣ m}ᶜ) 0 := by
  simpa using hasMultiplicativeDensity_fourMul.compl

/-! ### 4. Relative prime density `d_ℙ(S)` and `q`-th powers modulo almost every prime -/

/-- A subset `S ⊆ ℕ` has *relative prime density* `δ` (`d_ℙ(S) = δ`) if
`|S ∩ {1, …, N}| / |ℙ ∩ {1, …, N}| → δ` as `N → ∞`. -/
def HasRelativePrimeDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦
    ((S ∩ Set.Icc 1 N).ncard : ℝ) / (({p : ℕ | p.Prime} ∩ Set.Icc 1 N).ncard : ℝ)) atTop (nhds δ)
theorem hasRelativePrimeDensity_def (S : Set ℕ) (δ : ℝ) :
    HasRelativePrimeDensity S δ =
      Tendsto (fun N : ℕ ↦
        ((S ∩ Set.Icc 1 N).ncard : ℝ) / (({p : ℕ | p.Prime} ∩ Set.Icc 1 N).ncard : ℝ))
        atTop (nhds δ) := by rfl
theorem hasRelativePrimeDensity_iff {S : Set ℕ} {δ : ℝ} :
    HasRelativePrimeDensity S δ ↔
      Tendsto (fun N : ℕ ↦
        ((S ∩ Set.Icc 1 N).ncard : ℝ) / (({p : ℕ | p.Prime} ∩ Set.Icc 1 N).ncard : ℝ))
        atTop (nhds δ) := Iff.rfl

/-- Relative prime density, when it exists, is unique. -/
theorem HasRelativePrimeDensity.unique {S : Set ℕ} {δ₁ δ₂ : ℝ}
    (h₁ : HasRelativePrimeDensity S δ₁) (h₂ : HasRelativePrimeDensity S δ₂) : δ₁ = δ₂ :=
  tendsto_nhds_unique h₁ h₂

private theorem absNorm_asIdeal_injective :
    Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) := by
  intro 𝔭₁ 𝔭₂ h; dsimp only at h; apply HeightOneSpectrum.ext
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭₁.asIdeal,
    ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭₂.asIdeal, h]

private theorem primeCount_rat_natCast_eq_ncard {S : Set ℕ} (hS : S ⊆ {p : ℕ | p.Prime}) (N : ℕ) :
    TauCeti.primeCount ℚ
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ S} (N : ℝ) =
      ((S ∩ Set.Icc 1 N).ncard : ℝ) := by
  classical
  set T : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ S}
  rw [TauCeti.primeCount_eq_card]
  have himg : (((TauCeti.primesLE ℚ (N : ℝ)).filter (· ∈ T)).image
      (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) : Set ℕ) =
      S ∩ Set.Icc 1 N := by
    ext p
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      TauCeti.mem_normLE, Nat.cast_le, Set.mem_inter_iff, Set.mem_Icc, T, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨𝔭, ⟨hle, hpS⟩, rfl⟩; exact ⟨hpS, ⟨(hS hpS).pos, hle⟩⟩
    · rintro ⟨hpS, _, hle⟩
      obtain ⟨𝔭, h𝔭⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (hS hpS)
      exact ⟨𝔭, ⟨h𝔭.le.trans hle, h𝔭.symm ▸ hpS⟩, h𝔭⟩
  rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ absNorm_asIdeal_injective]

private theorem primeCount_rat_univ_natCast_eq_ncard (N : ℕ) :
    TauCeti.primeCount ℚ (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) (N : ℝ) =
      (({p : ℕ | p.Prime} ∩ Set.Icc 1 N).ncard : ℝ) := by
  have huniv : (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))) =
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ {p : ℕ | p.Prime}} :=
    Set.ext fun 𝔭 ↦ ⟨fun _ ↦ (Rat.HeightOneSpectrum.instFactPrimeAbsNormAsIdeal 𝔭).out,
      fun _ ↦ trivial⟩
  rw [huniv]; exact primeCount_rat_natCast_eq_ncard Set.Subset.rfl N

/-- **Bridge to `NumberField.Set.HasNaturalDensity` over `ℚ`.** For `S ⊆ ℙ`, `S` has relative prime
density `δ` if and only if `{𝔭 ∈ Spec_{≠ 0}(𝓞 ℚ) : N(𝔭) ∈ S}` has natural density `δ`. -/
theorem hasRelativePrimeDensity_iff_hasNaturalDensity {S : Set ℕ} (hS : S ⊆ {p : ℕ | p.Prime})
    {δ : ℝ} :
    HasRelativePrimeDensity S δ ↔
      NumberField.Set.HasNaturalDensity
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ S} δ := by
  set T : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ S}
  rw [hasRelativePrimeDensity_iff, NumberField.Set.hasNaturalDensity_def]
  have hfloor_tendsto : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    Nat.floor_mono.tendsto_atTop_atTop fun b ↦ ⟨(b : ℝ), by simp⟩
  constructor
  · intro hN
    refine (hN.comp hfloor_tendsto).congr fun x ↦ ?_
    change ((S ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) / (({p : ℕ | p.Prime} ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) =
      TauCeti.primeCount ℚ T x / TauCeti.primeCount ℚ Set.univ x
    rw [TauCeti.primeCount_eq_primeCount_natFloor T,
      TauCeti.primeCount_eq_primeCount_natFloor Set.univ,
      primeCount_rat_natCast_eq_ncard hS ⌊x⌋₊, primeCount_rat_univ_natCast_eq_ncard ⌊x⌋₊]
  · intro hx
    refine (hx.comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
    change TauCeti.primeCount ℚ T (N : ℝ) / TauCeti.primeCount ℚ Set.univ (N : ℝ) = _
    rw [primeCount_rat_natCast_eq_ncard hS N, primeCount_rat_univ_natCast_eq_ncard N]

@[simp] theorem hasRelativePrimeDensity_primes : HasRelativePrimeDensity {p : ℕ | p.Prime} 1 := by
  rw [hasRelativePrimeDensity_iff_hasNaturalDensity Set.Subset.rfl]
  convert NumberField.Set.hasNaturalDensity_univ (K := ℚ) using 1
  exact Set.ext fun 𝔭 ↦ ⟨fun _ ↦ trivial,
    fun _ ↦ (Rat.HeightOneSpectrum.instFactPrimeAbsNormAsIdeal 𝔭).out⟩

@[simp] theorem hasRelativePrimeDensity_empty : HasRelativePrimeDensity ∅ 0 := by
  simp [hasRelativePrimeDensity_iff]

/-- Every cofinite subset of the primes has relative prime density `1`. -/
theorem hasRelativePrimeDensity_one_of_cofinite {S : Set ℕ} (hS : S ⊆ {p : ℕ | p.Prime})
    (hfin : ({p : ℕ | p.Prime} \ S).Finite) : HasRelativePrimeDensity S 1 := by
  rw [hasRelativePrimeDensity_iff_hasNaturalDensity hS]
  set T : Set (HeightOneSpectrum (𝓞 ℚ)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal ∈ S}
  refine NumberField.Set.hasNaturalDensity_univ.of_finite_symmDiff ?_
  have hsymm : symmDiff T Set.univ =
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ {p : ℕ | p.Prime} \ S} :=
    Set.ext fun 𝔭 ↦
      ⟨fun h ↦ ⟨(Rat.HeightOneSpectrum.instFactPrimeAbsNormAsIdeal 𝔭).out,
          h.elim (fun h1 ↦ absurd trivial h1.2) (fun h2 ↦ h2.2)⟩,
        fun h ↦ Or.inr ⟨trivial, h.2⟩⟩
  rw [hsymm]
  exact Set.Finite.of_finite_image (hfin.subset fun _ ⟨𝔭, h𝔭, hEq⟩ ↦ hEq ▸ h𝔭)
    (fun _ _ _ _ h ↦ absNorm_asIdeal_injective h)

/-- Two subsets of the primes with finite symmetric difference have the same relative prime
densities. -/
theorem hasRelativePrimeDensity_iff_of_finite_symmDiff {S₁ S₂ : Set ℕ}
    (hS₁ : S₁ ⊆ {p : ℕ | p.Prime}) (hS₂ : S₂ ⊆ {p : ℕ | p.Prime}) (hfin : (S₁ ∆ S₂).Finite)
    {δ : ℝ} : HasRelativePrimeDensity S₁ δ ↔ HasRelativePrimeDensity S₂ δ := by
  rw [hasRelativePrimeDensity_iff_hasNaturalDensity hS₁,
    hasRelativePrimeDensity_iff_hasNaturalDensity hS₂]
  refine NumberField.Set.hasNaturalDensity_iff_of_finite_symmDiff ?_
  refine Set.Finite.of_finite_image (hfin.subset ?_) (fun _ _ _ _ h ↦ absNorm_asIdeal_injective h)
  rintro _ ⟨𝔭, h𝔭, rfl⟩; simpa [Set.mem_symmDiff] using h𝔭

/-- A subset `A ⊆ ℤ` *contains a `q`-th power modulo `p`* if `(a : ZMod p) = x ^ q` for some
`a ∈ A` and `x : ZMod p`. -/
def ContainsQthPowerMod (q p : ℕ) (A : Set ℤ) : Prop := ∃ a ∈ A, ∃ x : ZMod p, (a : ZMod p) = x ^ q
theorem containsQthPowerMod_def (q p : ℕ) (A : Set ℤ) :
    ContainsQthPowerMod q p A = (∃ a ∈ A, ∃ x : ZMod p, (a : ZMod p) = x ^ q) := by rfl
@[simp, grind =] theorem containsQthPowerMod_iff {q p : ℕ} {A : Set ℤ} :
    ContainsQthPowerMod q p A ↔ ∃ a ∈ A, ∃ x : ZMod p, (a : ZMod p) = x ^ q := Iff.rfl

/-- Congruence characterization of `ContainsQthPowerMod` via `Int.ModEq`. -/
theorem containsQthPowerMod_iff_modEq {q p : ℕ} {A : Set ℤ} :
    ContainsQthPowerMod q p A ↔ ∃ a ∈ A, ∃ x : ℤ, a ≡ x ^ q [ZMOD p] := by
  rw [containsQthPowerMod_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨?_, fun ⟨x, hx⟩ ↦
    ⟨(x : ZMod p), by simpa [Int.cast_pow] using (ZMod.intCast_eq_intCast_iff a (x ^ q) p).mpr hx⟩⟩
  rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨x, (ZMod.intCast_eq_intCast_iff a (x ^ q) p).mp (by simpa [Int.cast_pow] using hy)⟩

/-- `ContainsQthPowerMod` is monotone with respect to subset inclusion. -/
theorem ContainsQthPowerMod.mono {q p : ℕ} {A₁ A₂ : Set ℤ} (h : A₁ ⊆ A₂) :
    ContainsQthPowerMod q p A₁ → ContainsQthPowerMod q p A₂ := fun ⟨a, ha, x, hx⟩ ↦ ⟨a, h ha, x, hx⟩

/-- Any `A ⊆ ℤ` containing a perfect `q`-th power contains a `q`-th power modulo every `p`. -/
theorem containsQthPowerMod_of_exists_isPerfectPow {q p : ℕ} {A : Set ℤ}
    (h : ∃ a ∈ A, IsPerfectPow q a) : ContainsQthPowerMod q p A := by
  rcases h with ⟨_, ha, z, rfl⟩; exact ⟨z ^ q, ha, (z : ZMod p), by push_cast; rfl⟩

/-- A subset `A ⊆ ℤ` *contains a `q`-th power modulo almost every prime* if the set of primes `p`
modulo which `A` contains a `q`-th power has relative prime density `1`. -/
def ContainsQthPowerModAlmostAllPrimes (q : ℕ) (A : Set ℤ) : Prop :=
  HasRelativePrimeDensity {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p A} 1
theorem containsQthPowerModAlmostAllPrimes_def (q : ℕ) (A : Set ℤ) :
    ContainsQthPowerModAlmostAllPrimes q A =
      HasRelativePrimeDensity {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p A} 1 := by rfl
theorem containsQthPowerModAlmostAllPrimes_iff {q : ℕ} {A : Set ℤ} :
    ContainsQthPowerModAlmostAllPrimes q A ↔
      HasRelativePrimeDensity {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p A} 1 := Iff.rfl

/-- If `A` contains a `q`-th power modulo every prime, then `ContainsQthPowerModAlmostAllPrimes q A`
holds. -/
theorem containsQthPowerModAlmostAllPrimes_of_forall_prime {q : ℕ} {A : Set ℤ}
    (h : ∀ p : ℕ, p.Prime → ContainsQthPowerMod q p A) :
    ContainsQthPowerModAlmostAllPrimes q A := by
  rw [containsQthPowerModAlmostAllPrimes_iff]
  have hEq : {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p A} = {p : ℕ | p.Prime} :=
    Set.ext fun p ↦ ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, h p hp⟩⟩
  rw [hEq]; exact hasRelativePrimeDensity_primes

/-- If `A` contains a `q`-th power modulo all sufficiently large primes, then `A` contains a `q`-th
power modulo almost every prime. -/
theorem containsQthPowerModAlmostAllPrimes_of_eventually_prime {q : ℕ} {A : Set ℤ}
    (h : ∀ᶠ p in atTop, p.Prime → ContainsQthPowerMod q p A) :
    ContainsQthPowerModAlmostAllPrimes q A := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine hasRelativePrimeDensity_one_of_cofinite (fun _ hp ↦ hp.1)
    ((Set.finite_lt_nat M).subset fun p hp ↦ ?_)
  simp only [Set.mem_ofPred_eq]; by_contra! hge
  exact hp.2 ⟨hp.1, hM p hge hp.1⟩

/-- Any subset `A ⊆ ℤ` containing a perfect `q`-th power contains a `q`-th power modulo almost
every prime. -/
theorem containsQthPowerModAlmostAllPrimes_of_exists_isPerfectPow {q : ℕ} {A : Set ℤ}
    (h : ∃ a ∈ A, IsPerfectPow q a) : ContainsQthPowerModAlmostAllPrimes q A :=
  containsQthPowerModAlmostAllPrimes_of_forall_prime fun _ _ ↦
    containsQthPowerMod_of_exists_isPerfectPow h

/-- `ContainsQthPowerModAlmostAllPrimes` is monotone in `A`. -/
theorem ContainsQthPowerModAlmostAllPrimes.mono {q : ℕ} {A₁ A₂ : Set ℤ} (h : A₁ ⊆ A₂)
    (hA₁ : ContainsQthPowerModAlmostAllPrimes q A₁) :
    ContainsQthPowerModAlmostAllPrimes q A₂ := by
  rw [containsQthPowerModAlmostAllPrimes_iff, hasRelativePrimeDensity_iff] at hA₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA₁ tendsto_const_nhds
    (Eventually.of_forall fun N ↦ ?_) ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p A₁} ∩ Set.Icc 1 N ⊆
        {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p A₂} ∩ Set.Icc 1 N :=
      fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.mono h⟩, hp.2⟩
    exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
  · have hfin : ({p : ℕ | p.Prime} ∩ Set.Icc 1 N).Finite :=
      (Set.finite_Icc 1 N).subset Set.inter_subset_right
    have hpos : 0 < (({p : ℕ | p.Prime} ∩ Set.Icc 1 N).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hfin).mpr ⟨2, Nat.prime_two, by omega, hN⟩
    refine div_le_one_of_le₀ ?_ hpos.le
    have hsub : {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p A₂} ∩ Set.Icc 1 N ⊆
        {p : ℕ | p.Prime} ∩ Set.Icc 1 N := fun p hp ↦ ⟨hp.1.1, hp.2⟩
    exact_mod_cast Set.ncard_le_ncard hsub hfin

/-- The empty set does not contain a `q`-th power modulo almost every prime. -/
theorem not_containsQthPowerModAlmostAllPrimes_empty (q : ℕ) :
    ¬ ContainsQthPowerModAlmostAllPrimes q ∅ := by
  rw [containsQthPowerModAlmostAllPrimes_iff]
  have hEmpty : {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p ∅} = ∅ := by ext; simp
  rw [hEmpty]; exact fun h1 ↦ by linarith [hasRelativePrimeDensity_empty.unique h1]

/-- The integral product polynomial `f_B(X) = ∏_{b ∈ B} (X ^ q - b)`. -/
noncomputable def qthPowerPoly (q : ℕ) (B : Finset ℤ) : ℤ[X] :=
  ∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C b)
theorem qthPowerPoly_def (q : ℕ) (B : Finset ℤ) :
    qthPowerPoly q B = ∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C b) := by rfl

/-- For `q ≠ 0`, `qthPowerPoly q B` is monic. -/
theorem monic_qthPowerPoly {q : ℕ} (hq : q ≠ 0) (B : Finset ℤ) : (qthPowerPoly q B).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_pow_sub_C b hq

/-- For `q ≠ 0`, `qthPowerPoly q B` has degree `B.card * q`. -/
theorem natDegree_qthPowerPoly {q : ℕ} (hq : q ≠ 0) (B : Finset ℤ) :
    (qthPowerPoly q B).natDegree = B.card * q := by
  rw [qthPowerPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_pow_sub_C b hq]
  have hdeg : ∀ b ∈ B, (Polynomial.X ^ q - Polynomial.C b).natDegree = q :=
    fun b _ ↦ Polynomial.natDegree_X_pow_sub_C (n := q) (a := b)
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]

/-- For `q ≠ 0` and `(0 : ℤ) ∉ B`, `(qthPowerPoly q B).map (ℤ → ℚ)` is separable. -/
theorem separable_map_rat_qthPowerPoly {q : ℕ} (hq : q ≠ 0) {B : Finset ℤ} (hB : (0 : ℤ) ∉ B) :
    ((qthPowerPoly q B).map (Int.castRingHom ℚ)).Separable := by
  have hmap : (qthPowerPoly q B).map (Int.castRingHom ℚ) =
      ∏ b ∈ B, (Polynomial.X ^ q - Polynomial.C (b : ℚ)) := by
    simp [qthPowerPoly_def, Polynomial.map_prod]
  rw [hmap]
  refine Polynomial.separable_prod' (fun b _ c _ hbc ↦ ?_) fun b hb ↦ ?_
  · have hsub : (c : ℚ) - (b : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbc.symm)
    refine ⟨Polynomial.C (((c : ℚ) - (b : ℚ))⁻¹), -Polynomial.C (((c : ℚ) - (b : ℚ))⁻¹), ?_⟩
    have hdiff : (Polynomial.X ^ q - Polynomial.C (b : ℚ)) -
        (Polynomial.X ^ q - Polynomial.C (c : ℚ)) = Polynomial.C ((c : ℚ) - (b : ℚ)) := by
      rw [sub_sub_sub_cancel_left, ← Polynomial.C_sub]
    calc Polynomial.C (((c : ℚ) - (b : ℚ))⁻¹) * (Polynomial.X ^ q - Polynomial.C (b : ℚ)) +
          -Polynomial.C (((c : ℚ) - (b : ℚ))⁻¹) * (Polynomial.X ^ q - Polynomial.C (c : ℚ))
        = Polynomial.C (((c : ℚ) - (b : ℚ))⁻¹) *
            ((Polynomial.X ^ q - Polynomial.C (b : ℚ)) -
              (Polynomial.X ^ q - Polynomial.C (c : ℚ))) := by ring
      _ = 1 := by rw [hdiff, ← Polynomial.C_mul, inv_mul_cancel₀ hsub, Polynomial.C_1]
  · have hb0 : (b : ℚ) ≠ 0 := fun h0 ↦ hB ((Int.cast_eq_zero.mp h0) ▸ hb)
    rw [← (Polynomial.monic_X_pow_sub_C (b : ℚ) hq).discr_ne_zero_iff, Polynomial.discr_X_pow_sub_C]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq))) (pow_ne_zero _ (neg_ne_zero.mpr hb0))

/-- For `q ≠ 0` and `(0 : ℤ) ∉ B`, `(qthPowerPoly q B).discr ≠ 0`. -/
theorem discr_qthPowerPoly_ne_zero {q : ℕ} (hq : q ≠ 0) {B : Finset ℤ} (hB : (0 : ℤ) ∉ B) :
    (qthPowerPoly q B).discr ≠ 0 := by
  rw [(monic_qthPowerPoly hq B).discr_ne_zero_iff_separable_map ℚ,
    show algebraMap ℤ ℚ = Int.castRingHom ℚ from Subsingleton.elim _ _]
  exact separable_map_rat_qthPowerPoly hq hB

/-- Membership in `(qthPowerPoly q B).modRootPrimeSet` is equivalent to `B` containing a `q`-th
power modulo `N(𝔭)`. -/
theorem mem_modRootPrimeSet_qthPowerPoly_iff {q : ℕ} {B : Finset ℤ}
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ (qthPowerPoly q B).modRootPrimeSet ↔
      ContainsQthPowerMod q (Ideal.absNorm 𝔭.asIdeal) (B : Set ℤ) := by
  rw [Polynomial.mem_modRootPrimeSet_iff_eval_eq_zero, containsQthPowerMod_iff]
  have heval : ∀ x : ZMod (Ideal.absNorm 𝔭.asIdeal),
      ((qthPowerPoly q B).map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)))).eval x =
        ∏ b ∈ B, (x ^ q - (b : ZMod (Ideal.absNorm 𝔭.asIdeal))) := fun x ↦ by
    rw [qthPowerPoly_def, Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun b _ ↦ by
      rw [Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, Int.coe_castRingHom]
  constructor
  · rintro ⟨x, hx⟩
    rw [heval, Finset.prod_eq_zero_iff] at hx
    rcases hx with ⟨b, hb, hbx⟩
    exact ⟨b, Finset.mem_coe.mpr hb, x, (sub_eq_zero.mp hbx).symm⟩
  · rintro ⟨b, hb, x, hbx⟩
    exact ⟨x, (heval x).trans (Finset.prod_eq_zero_iff.mpr
      ⟨b, Finset.mem_coe.mp hb, sub_eq_zero.mpr hbx.symm⟩)⟩

/-- `B` contains a `q`-th power modulo almost every prime if and only if
`(qthPowerPoly q B).modRootPrimeSet` has natural density `1`. -/
theorem containsQthPowerModAlmostAllPrimes_coe_iff_hasNaturalDensity_modRootPrimeSet
    {q : ℕ} {B : Finset ℤ} :
    ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) ↔
      NumberField.Set.HasNaturalDensity (qthPowerPoly q B).modRootPrimeSet 1 := by
  rw [containsQthPowerModAlmostAllPrimes_iff,
    hasRelativePrimeDensity_iff_hasNaturalDensity
      (S := {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p (B : Set ℤ)}) (fun _ h ↦ h.1)]
  have hset : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      Ideal.absNorm 𝔭.asIdeal ∈ {p : ℕ | p.Prime ∧ ContainsQthPowerMod q p (B : Set ℤ)}} =
      (qthPowerPoly q B).modRootPrimeSet :=
    Set.ext fun 𝔭 ↦
      ⟨fun h ↦ mem_modRootPrimeSet_qthPowerPoly_iff.mpr h.2,
        fun h ↦ ⟨(Rat.HeightOneSpectrum.instFactPrimeAbsNormAsIdeal 𝔭).out,
          mem_modRootPrimeSet_qthPowerPoly_iff.mp h⟩⟩
  rw [hset]

/-! ### 5. Additive and multiplicative `k`-subset densities and `𝒮_{q, k}` -/

/-- The collection `𝔓_k(ℤ)` of all `k`-element finite subsets of `ℤ`. -/
def kSubsets (k : ℕ) : Set (Finset ℤ) := {B : Finset ℤ | B.card = k}
theorem kSubsets_def (k : ℕ) : kSubsets k = {B : Finset ℤ | B.card = k} := by rfl
@[simp, grind =] theorem mem_kSubsets_iff {k : ℕ} {B : Finset ℤ} :
    B ∈ kSubsets k ↔ B.card = k := Iff.rfl

/-- A family `𝒮` of finite subsets of `ℤ` has *additive `k`-subset density* `δ` (`D(𝒮) = δ`) if
`|𝒮 ∩ 𝔓_k([N])| / C(2N + 1, k) → δ` as `N → ∞`. -/
def HasAdditiveSubsetDensity (k : ℕ) (𝒮 : Set (Finset ℤ)) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦
    ((𝒮 ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) / ((2 * N + 1).choose k : ℝ))
    atTop (nhds δ)
theorem hasAdditiveSubsetDensity_def (k : ℕ) (𝒮 : Set (Finset ℤ)) (δ : ℝ) :
    HasAdditiveSubsetDensity k 𝒮 δ =
      Tendsto (fun N : ℕ ↦
        ((𝒮 ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) / ((2 * N + 1).choose k : ℝ))
        atTop (nhds δ) := by rfl
theorem hasAdditiveSubsetDensity_iff {k : ℕ} {𝒮 : Set (Finset ℤ)} {δ : ℝ} :
    HasAdditiveSubsetDensity k 𝒮 δ ↔
      Tendsto (fun N : ℕ ↦
        ((𝒮 ∩ ↑((symmInterval N).powersetCard k)).ncard : ℝ) / ((2 * N + 1).choose k : ℝ))
        atTop (nhds δ) := Iff.rfl

/-- Additive `k`-subset density, when it exists, is unique. -/
theorem HasAdditiveSubsetDensity.unique {k : ℕ} {𝒮 : Set (Finset ℤ)} {δ₁ δ₂ : ℝ}
    (h₁ : HasAdditiveSubsetDensity k 𝒮 δ₁) (h₂ : HasAdditiveSubsetDensity k 𝒮 δ₂) : δ₁ = δ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Additive `k`-subset density is nonnegative. -/
theorem HasAdditiveSubsetDensity.nonneg {k : ℕ} {𝒮 : Set (Finset ℤ)} {δ : ℝ}
    (h : HasAdditiveSubsetDensity k 𝒮 δ) : 0 ≤ δ := finsetRatio_nonneg (fun _ ↦ Nat.cast_nonneg _) h

/-- Additive `k`-subset density is at most `1`. -/
theorem HasAdditiveSubsetDensity.le_one {k : ℕ} {𝒮 : Set (Finset ℤ)} {δ : ℝ}
    (h : HasAdditiveSubsetDensity k 𝒮 δ) : δ ≤ 1 :=
  finsetRatio_le_one ((eventually_ge_atTop k).mono fun N hN ↦
    ⟨by exact_mod_cast Nat.choose_pos (by omega), by simp⟩) h

@[simp] theorem hasAdditiveSubsetDensity_empty (k : ℕ) : HasAdditiveSubsetDensity k ∅ 0 := by
  simp [hasAdditiveSubsetDensity_iff]

/-- A family `𝒯` of finite subsets of `ℤ` has *multiplicative `k`-subset density* `δ`
(`D^×(𝒯) = δ`) if `|𝒯 ∩ 𝔓_k([N]^×)| / C(2(N + 1)^N, k) → δ` as `N → ∞`. -/
def HasMultiplicativeSubsetDensity (k : ℕ) (𝒯 : Set (Finset ℤ)) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦
    ((𝒯 ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) / ((2 * (N + 1) ^ N).choose k : ℝ))
    atTop (nhds δ)
theorem hasMultiplicativeSubsetDensity_def (k : ℕ) (𝒯 : Set (Finset ℤ)) (δ : ℝ) :
    HasMultiplicativeSubsetDensity k 𝒯 δ =
      Tendsto (fun N : ℕ ↦
        ((𝒯 ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) / ((2 * (N + 1) ^ N).choose k : ℝ))
        atTop (nhds δ) := by rfl
theorem hasMultiplicativeSubsetDensity_iff {k : ℕ} {𝒯 : Set (Finset ℤ)} {δ : ℝ} :
    HasMultiplicativeSubsetDensity k 𝒯 δ ↔
      Tendsto (fun N : ℕ ↦
        ((𝒯 ∩ ↑((mulBox N).powersetCard k)).ncard : ℝ) / ((2 * (N + 1) ^ N).choose k : ℝ))
        atTop (nhds δ) := Iff.rfl

/-- Multiplicative `k`-subset density, when it exists, is unique. -/
theorem HasMultiplicativeSubsetDensity.unique {k : ℕ} {𝒯 : Set (Finset ℤ)} {δ₁ δ₂ : ℝ}
    (h₁ : HasMultiplicativeSubsetDensity k 𝒯 δ₁)
    (h₂ : HasMultiplicativeSubsetDensity k 𝒯 δ₂) : δ₁ = δ₂ := tendsto_nhds_unique h₁ h₂

/-- Multiplicative `k`-subset density is nonnegative. -/
theorem HasMultiplicativeSubsetDensity.nonneg {k : ℕ} {𝒯 : Set (Finset ℤ)} {δ : ℝ}
    (h : HasMultiplicativeSubsetDensity k 𝒯 δ) : 0 ≤ δ :=
  finsetRatio_nonneg (fun _ ↦ Nat.cast_nonneg _) h

/-- Multiplicative `k`-subset density is at most `1`. -/
theorem HasMultiplicativeSubsetDensity.le_one {k : ℕ} {𝒯 : Set (Finset ℤ)} {δ : ℝ}
    (h : HasMultiplicativeSubsetDensity k 𝒯 δ) : δ ≤ 1 :=
  finsetRatio_le_one ((eventually_ge_atTop (max k 1)).mono fun N hN ↦ by
    have hkN : k ≤ N := (le_max_left k 1).trans hN
    have h1N : 1 ≤ N := (le_max_right k 1).trans hN
    have hpow : N + 1 ≤ (N + 1) ^ N := Nat.le_self_pow (by omega) (N + 1)
    exact ⟨by exact_mod_cast Nat.choose_pos (by omega), by simp⟩) h

@[simp] theorem hasMultiplicativeSubsetDensity_empty (k : ℕ) :
    HasMultiplicativeSubsetDensity k ∅ 0 := by simp [hasMultiplicativeSubsetDensity_iff]

private theorem ncard_singleton_image_inter_powersetCard_one (A : Set ℤ) (F : Finset ℤ) :
    (((fun a : ℤ ↦ ({a} : Finset ℤ)) '' A) ∩ ↑(F.powersetCard 1)).ncard =
      (A ∩ (F : Set ℤ)).ncard := by
  have hEq : (((fun a : ℤ ↦ ({a} : Finset ℤ)) '' A) ∩ ↑(F.powersetCard 1)) =
      (fun a : ℤ ↦ ({a} : Finset ℤ)) '' (A ∩ (F : Set ℤ)) := by
    ext B
    simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hsub, _⟩
      exact ⟨a, ⟨ha, Finset.singleton_subset_iff.mp hsub⟩, rfl⟩
    · rintro ⟨a, ⟨ha, haF⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, Finset.singleton_subset_iff.mpr haF, Finset.card_singleton a⟩
  rw [hEq, Set.ncard_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]

/-- **Singleton bridge for additive density.** `A` has additive density `δ` if and only if
`{{a} : a ∈ A}` has additive `1`-subset density `δ`. -/
theorem hasAdditiveDensity_iff_hasAdditiveSubsetDensity_singleton {A : Set ℤ} {δ : ℝ} :
    HasAdditiveDensity A δ ↔
      HasAdditiveSubsetDensity 1 ((fun a : ℤ ↦ ({a} : Finset ℤ)) '' A) δ := by
  simp only [hasAdditiveDensity_iff, hasAdditiveSubsetDensity_iff,
    ncard_singleton_image_inter_powersetCard_one, Nat.choose_one_right, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- **Singleton bridge for multiplicative density.** `A` has multiplicative density `δ` if and only
if `{{a} : a ∈ A}` has multiplicative `1`-subset density `δ`. -/
theorem hasMultiplicativeDensity_iff_hasMultiplicativeSubsetDensity_singleton {A : Set ℤ}
    {δ : ℝ} :
    HasMultiplicativeDensity A δ ↔
      HasMultiplicativeSubsetDensity 1 ((fun a : ℤ ↦ ({a} : Finset ℤ)) '' A) δ := by
  simp only [hasMultiplicativeDensity_iff, hasMultiplicativeSubsetDensity_iff,
    ncard_singleton_image_inter_powersetCard_one, Nat.choose_one_right, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

/-- **Asymptotic absorption of lower-order positive terms.** If `f, g : ℕ → (0, ∞)` satisfy
`g N / f N → 0` as `N → ∞`, then for every `A : ℝ` there exists `C > 0` such that
`f N + A * g N ≤ C * f N` for all `N : ℕ`. -/
theorem exists_pos_const_add_mul_le_of_tendsto_zero {f g : ℕ → ℝ} (hf : ∀ N, 0 < f N)
    (hg : ∀ N, 0 < g N) (hlim : Tendsto (fun N ↦ g N / f N) atTop (nhds 0)) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, f N + A * g N ≤ C * f N := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
  let S : ℝ := ∑ M ∈ Finset.range N₀, |A| * (g M / f M)
  have hS : 0 ≤ S := Finset.sum_nonneg fun M _ ↦
    mul_nonneg (abs_nonneg A) (div_nonneg (hg M).le (hf M).le)
  refine ⟨1 + |A| + S, by positivity, fun N ↦ ?_⟩
  have hAg : A * g N ≤ |A| * g N := mul_le_mul_of_nonneg_right (le_abs_self A) (hg N).le
  by_cases hN : N₀ ≤ N
  · have hgf : g N ≤ f N := ((div_lt_one (hf N)).mp (hN₀ N hN)).le
    have hmul : |A| * g N ≤ |A| * f N := mul_le_mul_of_nonneg_left hgf (abs_nonneg A)
    nlinarith [hf N]
  · have hterm : |A| * (g N / f N) ≤ S :=
      Finset.single_le_sum (fun M _ ↦ mul_nonneg (abs_nonneg A) (div_nonneg (hg M).le (hf M).le))
        (Finset.mem_range.mpr (lt_of_not_ge hN))
    have hmul : |A| * g N ≤ S * f N := by
      have h1 := mul_le_mul_of_nonneg_right hterm (hf N).le
      rwa [mul_assoc, div_mul_cancel₀ _ (hf N).ne'] at h1
    nlinarith [hf N, abs_nonneg A]

/-- Lower bound `N ^ k ≤ k! * C(2N + 1, k)` for `N ≥ k`. -/
theorem pow_le_factorial_mul_choose_two_mul_add_one {k N : ℕ} (hN : k ≤ N) :
    N ^ k ≤ k.factorial * (2 * N + 1).choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have hconst : (∏ _i ∈ Finset.range k, N) = N ^ k := by simp [Finset.prod_const]
  rw [← hconst]; refine Finset.prod_le_prod fun i hi ↦ ?_
  have := Finset.mem_range.mp hi; omega

/-- Lower bound `N ^ (N * k) ≤ k! * C(2(N + 1)^N, k)` for `N ≥ k`. -/
theorem pow_mul_le_factorial_mul_choose_two_mul_pow {k N : ℕ} (hN : k ≤ N) :
    N ^ (N * k) ≤ k.factorial * (2 * (N + 1) ^ N).choose k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hpow : N + 1 ≤ (N + 1) ^ N := Nat.le_self_pow (by omega) (N + 1)
    have hNN : N ^ N ≤ (N + 1) ^ N := Nat.pow_le_pow_left (Nat.le_succ N) N
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range, pow_mul]
    have hconst : (∏ _i ∈ Finset.range k, N ^ N) = (N ^ N) ^ k := by simp [Finset.prod_const]
    rw [← hconst]; refine Finset.prod_le_prod fun i hi ↦ ?_
    have := Finset.mem_range.mp hi; omega

/-- The target family `𝒮_{q, k}` of all `k`-element subsets of `ℤ` that contain a `q`-th power
modulo almost every prime. -/
def qthPowerAlmostAllSubsets (q k : ℕ) : Set (Finset ℤ) :=
  {B : Finset ℤ | B.card = k ∧ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ)}
theorem qthPowerAlmostAllSubsets_def (q k : ℕ) :
    qthPowerAlmostAllSubsets q k =
      {B : Finset ℤ | B.card = k ∧ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ)} := by rfl
@[simp, grind =] theorem mem_qthPowerAlmostAllSubsets_iff {q k : ℕ} {B : Finset ℤ} :
    B ∈ qthPowerAlmostAllSubsets q k ↔
      B.card = k ∧ ContainsQthPowerModAlmostAllPrimes q (B : Set ℤ) := Iff.rfl

/-- Every member of `qthPowerAlmostAllSubsets q k` has cardinality `k`. -/
theorem qthPowerAlmostAllSubsets_subset_kSubsets (q k : ℕ) :
    qthPowerAlmostAllSubsets q k ⊆ kSubsets k := fun _ h ↦ h.1

/-- No `0`-element subset of `ℤ` contains a `q`-th power modulo almost every prime. -/
@[simp] theorem qthPowerAlmostAllSubsets_zero (q : ℕ) : qthPowerAlmostAllSubsets q 0 = ∅ := by
  ext B
  simp only [mem_qthPowerAlmostAllSubsets_iff, Finset.card_eq_zero, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro rfl; simpa using not_containsQthPowerModAlmostAllPrimes_empty q

/-! ### 6. The `q`-free radical `radQ` and associated `𝔽_q`-hyperplanes -/

/-- The `q`-free radical `rad_q(n) = ∏_{p ∣ n} p^{v_p(n) mod q}` of a natural number `n`. -/
def radQ (q n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % q)
theorem radQ_def (q n : ℕ) : radQ q n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % q) := by rfl
@[simp] theorem radQ_zero (q : ℕ) : radQ q 0 = 1 := by simp [radQ_def]
@[simp] theorem radQ_one (q : ℕ) : radQ q 1 = 1 := by simp [radQ_def]

/-- `radQ q n` is strictly positive for all `q, n : ℕ`. -/
theorem radQ_pos (q n : ℕ) : 0 < radQ q n :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
/-- `radQ q n` is nonzero for all `q, n : ℕ`. -/
theorem radQ_ne_zero (q n : ℕ) : radQ q n ≠ 0 := (radQ_pos q n).ne'

private theorem factorization_prod_primeFactors_pow (n : ℕ) (f : ℕ → ℕ) (p : ℕ) :
    (∏ r ∈ n.primeFactors, r ^ f r).factorization p = if p ∈ n.primeFactors then f p else 0 := by
  rw [Nat.factorization_prod_apply fun r hr ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero]
  have hterm : ∀ r ∈ n.primeFactors, (r ^ f r).factorization p = if r = p then f r else 0 :=
    fun r hr ↦ by rw [(Nat.prime_of_mem_primeFactors hr).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' n.primeFactors p f]

/-- For all `q, n, p : ℕ` (including `n = 0` and `q = 0`), `(radQ q n).factorization p` equals
`n.factorization p % q`. -/
@[simp, grind =] theorem factorization_radQ (q n p : ℕ) :
    (radQ q n).factorization p = n.factorization p % q := by
  rw [radQ_def, factorization_prod_primeFactors_pow]; split_ifs with hp
  · rfl
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp; rw [hp, Nat.zero_mod]

/-- `radQ q n` always divides `n`. -/
theorem radQ_dvd (q n : ℕ) : radQ q n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact (Nat.factorization_le_iff_dvd (radQ_ne_zero q n) hn).mp fun p ↦ by
      rw [factorization_radQ]; exact Nat.mod_le _ _

@[simp] theorem radQ_idem (q n : ℕ) : radQ q (radQ q n) = radQ q n :=
  Nat.eq_of_factorization_eq (radQ_ne_zero q _) (radQ_ne_zero q n) fun _ ↦ by simp

/-- Multiplying a nonzero `a : ℕ` by a nonzero `q`-th power `m ^ q` leaves `radQ q` unchanged. -/
theorem radQ_mul_pow {q a m : ℕ} (ha : a ≠ 0) (hm : m ≠ 0) : radQ q (a * m ^ q) = radQ q a :=
  Nat.eq_of_factorization_eq (radQ_ne_zero q _) (radQ_ne_zero q a) fun p ↦ by
    rw [factorization_radQ, factorization_radQ, Nat.factorization_mul ha (pow_ne_zero q hm),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.add_mul_mod_self_left]

/-- Exact `q`-th power extraction: `n = radQ q n * (∏_{p ∣ n} p^{v_p(n) / q}) ^ q` for `n ≠ 0`. -/
theorem radQ_mul_pow_eq {q n : ℕ} (hn : n ≠ 0) :
    radQ q n * (∏ p ∈ n.primeFactors, p ^ (n.factorization p / q)) ^ q = n := by
  have hprod_ne : (∏ p ∈ n.primeFactors, p ^ (n.factorization p / q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  refine Nat.eq_of_factorization_eq
    (mul_ne_zero (radQ_ne_zero q n) (pow_ne_zero q hprod_ne)) hn fun p ↦ ?_
  rw [Nat.factorization_mul (radQ_ne_zero q n) (pow_ne_zero q hprod_ne), Finsupp.add_apply,
    factorization_radQ, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_prod_primeFactors_pow]
  split_ifs with hp
  · exact Nat.mod_add_div _ _
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [hp, mul_zero, Nat.zero_mod, add_zero]

/-- For `q ≠ 0` and `n ≠ 0`, `radQ q n = 1` if and only if `n` is a `q`-th power in `ℕ`. -/
theorem radQ_eq_one_iff_exists_pow {q n : ℕ} (hq : q ≠ 0) (hn : n ≠ 0) :
    radQ q n = 1 ↔ ∃ m : ℕ, m ^ q = n := by
  refine ⟨fun h1 ↦ ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / q), ?_⟩, ?_⟩
  · have h := radQ_mul_pow_eq (q := q) hn; rwa [h1, one_mul] at h
  · rintro ⟨m, rfl⟩; have hm : m ≠ 0 := fun h0 ↦ hn (by rw [h0, zero_pow hq])
    simpa using radQ_mul_pow (q := q) (a := 1) one_ne_zero hm

/-- For odd `q` and nonzero `b : ℤ`, `b = radQ q |b| * z ^ q` for some nonzero `z : ℤ`. -/
theorem exists_int_pow_mul_radQ_eq {q : ℕ} {b : ℤ} (hq : Odd q) (hb : b ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ (radQ q b.natAbs : ℤ) * z ^ q = b := by
  let m : ℕ := ∏ p ∈ b.natAbs.primeFactors, p ^ (b.natAbs.factorization p / q)
  have hbm : radQ q b.natAbs * m ^ q = b.natAbs := radQ_mul_pow_eq (Int.natAbs_ne_zero.mpr hb)
  have hm0 : m ≠ 0 := fun h0 ↦ hb <| Int.natAbs_eq_zero.mp <| by
    rw [← hbm, h0, zero_pow hq.pos.ne', mul_zero]
  rcases le_or_gt 0 b with hb_pos | hb_neg
  · refine ⟨(m : ℤ), Nat.cast_ne_zero.mpr hm0, ?_⟩
    rw [show (radQ q b.natAbs : ℤ) * (m : ℤ) ^ q = ((radQ q b.natAbs * m ^ q : ℕ) : ℤ) by
      push_cast; rfl, hbm, Int.natAbs_of_nonneg hb_pos]
  · refine ⟨-(m : ℤ), neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm0), ?_⟩
    rw [show (radQ q b.natAbs : ℤ) * (-(m : ℤ)) ^ q = -((radQ q b.natAbs * m ^ q : ℕ) : ℤ) by
      rw [hq.neg_pow]; push_cast; ring, hbm, Int.ofNat_natAbs_of_nonpos hb_neg.le, neg_neg]

/-- For odd `q`, `radQ q b.natAbs = 1` if and only if `b` is a perfect `q`-th power. -/
theorem radQ_natAbs_eq_one_iff_isPerfectPow {q : ℕ} {b : ℤ} (hq : Odd q) :
    radQ q b.natAbs = 1 ↔ IsPerfectPow q b := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨fun _ ↦ isPerfectPow_zero hq.pos.ne', fun _ ↦ radQ_zero q⟩
  · refine ⟨fun h1 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨z, _, hz⟩ := exists_int_pow_mul_radQ_eq hq hb
      exact ⟨z, by rwa [h1, Nat.cast_one, one_mul] at hz⟩
    · subst hz; have hna : (z ^ q).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
      rw [Int.natAbs_pow] at hna ⊢
      exact (radQ_eq_one_iff_exists_pow hq.pos.ne' hna).mpr ⟨z.natAbs, rfl⟩

/-- A family `{W_j}_{j ∈ J}` of `K`-subspaces of `V` is a *linear covering* if `⋃_j W_j = V`. -/
def IsLinearCovering {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {J : Type*}
    (W : J → Submodule K V) : Prop := (⋃ j : J, (W j : Set V)) = Set.univ
theorem isLinearCovering_def {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {J : Type*} (W : J → Submodule K V) :
    IsLinearCovering W = ((⋃ j : J, (W j : Set V)) = Set.univ) := by rfl

/-- Pointwise characterization of `IsLinearCovering`. -/
theorem isLinearCovering_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {J : Type*} {W : J → Submodule K V} : IsLinearCovering W ↔ ∀ v : V, ∃ j : J, v ∈ W j := by
  rw [isLinearCovering_def, Set.eq_univ_iff_forall]; simp only [Set.mem_iUnion, SetLike.mem_coe]

/-- A family `{W_j}_{j ∈ J}` of subspaces of `𝔽_q^r` is a *covering by hyperplanes* if it is a
linear covering and each `W_j` is cut out by a nonzero linear form `∑_i ν_i x_i = 0`. -/
def IsHyperplaneCovering (q r : ℕ) [Fact q.Prime] {J : Type*}
    (W : J → Submodule (ZMod q) (Fin r → ZMod q)) : Prop :=
  IsLinearCovering W ∧ ∀ j : J, ∃ ν : Fin r → ZMod q, ν ≠ 0 ∧
    ∀ x : Fin r → ZMod q, x ∈ W j ↔ ∑ i : Fin r, ν i * x i = 0
theorem isHyperplaneCovering_def (q r : ℕ) [Fact q.Prime] {J : Type*}
    (W : J → Submodule (ZMod q) (Fin r → ZMod q)) :
    IsHyperplaneCovering q r W = (IsLinearCovering W ∧ ∀ j : J, ∃ ν : Fin r → ZMod q, ν ≠ 0 ∧
      ∀ x : Fin r → ZMod q, x ∈ W j ↔ ∑ i : Fin r, ν i * x i = 0) := by rfl
theorem isHyperplaneCovering_iff {q r : ℕ} [Fact q.Prime] {J : Type*}
    {W : J → Submodule (ZMod q) (Fin r → ZMod q)} :
    IsHyperplaneCovering q r W ↔ IsLinearCovering W ∧ ∀ j : J, ∃ ν : Fin r → ZMod q, ν ≠ 0 ∧
      ∀ x : Fin r → ZMod q, x ∈ W j ↔ ∑ i : Fin r, ν i * x i = 0 := Iff.rfl

/-- The finite set of all primes dividing `radQ q |b|` for at least one `b ∈ B`. -/
def radQPrimeFactors (q : ℕ) (B : Finset ℤ) : Finset ℕ :=
  B.biUnion fun b ↦ (radQ q b.natAbs).primeFactors
theorem radQPrimeFactors_def (q : ℕ) (B : Finset ℤ) :
    radQPrimeFactors q B = B.biUnion fun b ↦ (radQ q b.natAbs).primeFactors := by rfl
@[simp, grind =] theorem mem_radQPrimeFactors_iff {q : ℕ} {B : Finset ℤ} {p : ℕ} :
    p ∈ radQPrimeFactors q B ↔ ∃ b ∈ B, p ∈ (radQ q b.natAbs).primeFactors := Finset.mem_biUnion

/-- Every element of `radQPrimeFactors q B` is prime. -/
theorem prime_of_mem_radQPrimeFactors {q : ℕ} {B : Finset ℤ} {p : ℕ}
    (hp : p ∈ radQPrimeFactors q B) : p.Prime := by
  rcases mem_radQPrimeFactors_iff.mp hp with ⟨_, _, hp'⟩; exact Nat.prime_of_mem_primeFactors hp'

/-- The exponent `ν_{i, b} = v_{p_i}(radQ q |b|)` of the `i`-th prime of `radQPrimeFactors q B`. -/
def hyperplaneExp (q : ℕ) (B : Finset ℤ) (i : Fin (radQPrimeFactors q B).card) (b : ℤ) : ℕ :=
  (radQ q b.natAbs).factorization ((radQPrimeFactors q B).orderEmbOfFin rfl i)
theorem hyperplaneExp_def (q : ℕ) (B : Finset ℤ) (i : Fin (radQPrimeFactors q B).card) (b : ℤ) :
    hyperplaneExp q B i b =
      (radQ q b.natAbs).factorization ((radQPrimeFactors q B).orderEmbOfFin rfl i) := by rfl

/-- `hyperplaneExp q B i b` equals `v_{p_i}(|b|) mod q`. -/
theorem hyperplaneExp_eq_factorization_mod (q : ℕ) (B : Finset ℤ)
    (i : Fin (radQPrimeFactors q B).card) (b : ℤ) :
    hyperplaneExp q B i b =
      b.natAbs.factorization ((radQPrimeFactors q B).orderEmbOfFin rfl i) % q := by
  rw [hyperplaneExp_def, factorization_radQ]

/-- For `0 < q`, every `hyperplaneExp q B i b` is strictly less than `q`. -/
theorem hyperplaneExp_lt {q : ℕ} (hq : 0 < q) (B : Finset ℤ)
    (i : Fin (radQPrimeFactors q B).card) (b : ℤ) : hyperplaneExp q B i b < q := by
  rw [hyperplaneExp_eq_factorization_mod]; exact Nat.mod_lt _ hq

/-- The subspace `{x ∈ (ZMod q)^r : ∑_i ν_{i, b} x_i = 0}` associated with `b` and `(q, B)`. -/
def associatedHyperplane (q : ℕ) (B : Finset ℤ) (b : ℤ) :
    Submodule (ZMod q) (Fin (radQPrimeFactors q B).card → ZMod q) where
  carrier := {x | ∑ i : Fin (radQPrimeFactors q B).card, (hyperplaneExp q B i b : ZMod q) * x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i, _ = 0 at hx hy ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ i, _ = 0 at hx ⊢
    have h : (∑ i : Fin (radQPrimeFactors q B).card,
        (hyperplaneExp q B i b : ZMod q) * (c • x) i) =
        c * ∑ i : Fin (radQPrimeFactors q B).card, (hyperplaneExp q B i b : ZMod q) * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
    rw [h, hx, mul_zero]

@[simp, grind =] theorem mem_associatedHyperplane_iff {q : ℕ} {B : Finset ℤ} {b : ℤ}
    {x : Fin (radQPrimeFactors q B).card → ZMod q} :
    x ∈ associatedHyperplane q B b ↔
      ∑ i : Fin (radQPrimeFactors q B).card, (hyperplaneExp q B i b : ZMod q) * x i = 0 := Iff.rfl

/-- The `B`-indexed family `b ↦ associatedHyperplane q B b.1` of subspaces in `𝔽_q^r`. -/
def associatedHyperplanes (q : ℕ) (B : Finset ℤ) (b : B) :
    Submodule (ZMod q) (Fin (radQPrimeFactors q B).card → ZMod q) := associatedHyperplane q B b.1
theorem associatedHyperplanes_def (q : ℕ) (B : Finset ℤ) (b : B) :
    associatedHyperplanes q B b = associatedHyperplane q B b.1 := by rfl
@[simp, grind =] theorem associatedHyperplanes_apply (q : ℕ) (B : Finset ℤ) (b : B) :
    associatedHyperplanes q B b = associatedHyperplane q B b.1 := by rfl
theorem mem_associatedHyperplanes_iff {q : ℕ} {B : Finset ℤ} {b : B}
    {x : Fin (radQPrimeFactors q B).card → ZMod q} :
    x ∈ associatedHyperplanes q B b ↔
      ∑ i : Fin (radQPrimeFactors q B).card, (hyperplaneExp q B i b.1 : ZMod q) * x i = 0 := Iff.rfl

/-- For an odd prime `q` and `b ∈ B` with `¬ IsPerfectPow q b`, the coefficient vector
`i ↦ (hyperplaneExp q B i b : ZMod q)` is nonzero. -/
theorem hyperplaneExp_cast_ne_zero {q : ℕ} [Fact q.Prime] (hq : Odd q) {B : Finset ℤ} {b : ℤ}
    (hbB : b ∈ B) (hb : ¬ IsPerfectPow q b) :
    (fun i : Fin (radQPrimeFactors q B).card ↦ (hyperplaneExp q B i b : ZMod q)) ≠ 0 := by
  have hqp : q.Prime := Fact.out
  have hrad_ne_one : radQ q b.natAbs ≠ 1 :=
    mt (radQ_natAbs_eq_one_iff_isPerfectPow hq).mp hb
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hrad_ne_one
  have hp_mem : p ∈ (radQ q b.natAbs).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, radQ_ne_zero q b.natAbs⟩
  have hp_rad : p ∈ (radQPrimeFactors q B : Set ℕ) :=
    Finset.mem_coe.mpr (mem_radQPrimeFactors_iff.mpr ⟨b, hbB, hp_mem⟩)
  rw [← Finset.range_orderEmbOfFin (radQPrimeFactors q B) rfl] at hp_rad
  rcases hp_rad with ⟨i, hi⟩
  intro hzero
  have hdvd : q ∣ hyperplaneExp q B i b := (ZMod.natCast_eq_zero_iff _ q).mp (congrFun hzero i)
  have hpos : 0 < hyperplaneExp q B i b := by
    rw [hyperplaneExp_def, hi]; rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp_mem
    exact Nat.pos_of_ne_zero hp_mem
  exact Nat.not_dvd_of_pos_of_lt hpos (hyperplaneExp_lt hqp.pos B i b) hdvd

/-- For an odd prime `q` and `B ⊆ ℤ` containing no perfect `q`-th power, `associatedHyperplanes q B`
forms a covering by hyperplanes if and only if it forms a linear covering of `𝔽_q^r`. -/
theorem isHyperplaneCovering_associatedHyperplanes_iff_isLinearCovering {q : ℕ} [Fact q.Prime]
    (hq : Odd q) {B : Finset ℤ} (hB : ∀ b ∈ B, ¬ IsPerfectPow q b) :
    IsHyperplaneCovering q (radQPrimeFactors q B).card (associatedHyperplanes q B) ↔
      IsLinearCovering (associatedHyperplanes q B) :=
  ⟨fun h ↦ h.1, fun hcov ↦ ⟨hcov, fun ⟨b, hbB⟩ ↦
    ⟨fun i ↦ (hyperplaneExp q B i b : ZMod q),
      hyperplaneExp_cast_ne_zero hq hbB (hB b hbB),
      fun _ ↦ mem_associatedHyperplane_iff⟩⟩⟩

end Papers.arxiv_2308_13167
