module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chizewer, "On Restricted
   Intersections and the Sunflower Problem", arXiv:2307.01374, https://arxiv.org/abs/2307.01374,
   DOI: https://doi.org/10.1007/s00373-024-02760-1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation
public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Slice

import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold
import PaperLib.Combinatorics.SetFamily.LinearAlgebra
import Mathlib.Tactic.Linarith

/-!
# Definitions for Restricted Intersections and the Sunflower Problem

Core definitions and structural API for Jeremy Chizewer, *On Restricted Intersections and the
Sunflower Problem* (`arXiv:2307.01374`, DOI `10.1007/s00373-024-02760-1`), built directly on the
canonical shared carriers `Set.IsSunflower`, `Set.IsIntersectingOf`, `Finset.linkAt`,
`Finset.starAt`, `BooleanFunction.pBiasedMeasure`, and `BooleanFunction.upperClosureFamily`.

## Main declarations

- `Papers.arxiv_2307_01374.HasRSunflower`, `Papers.arxiv_2307_01374.IsRSunflowerFree`:
  existence and absence of an `r`-sunflower subfamily in a finite set family.
- `Papers.arxiv_2307_01374.ErdosRadoSunflowerConjectureAt`,
  `Papers.arxiv_2307_01374.LinearIntersectionQuestion`:
  per-`r` Erdős–Rado sunflower conjecture and linear pairwise-intersection
  question.
- `Papers.arxiv_2307_01374.IsDIntersecting`:
  `{0, …, d}`-intersecting families (`Set.IsIntersectingOf (Set.Iic d)`).
- `Papers.arxiv_2307_01374.IsKappaSpread`:
  `κ`-spread `n`-uniform set families.
- `Papers.arxiv_2307_01374.IsWeightFunction`,
  `Papers.arxiv_2307_01374.weightSum`,
  `Papers.arxiv_2307_01374.WeightProfile`,
  `Papers.arxiv_2307_01374.IsProfileSpread`,
  `Papers.arxiv_2307_01374.IsFamilyProfileSpread`:
  rational weight functions, nonincreasing spread profiles, and `s`-spread families.
- `Papers.arxiv_2307_01374.IsSatisfying`,
  `Papers.arxiv_2307_01374.IsProfileSatisfying`:
  `(α, β)`-satisfying families and profiles under the `α`-biased product measure.
- `Papers.arxiv_2307_01374.IsGoodPair`, `Papers.arxiv_2307_01374.IsBadPair`,
  `Papers.arxiv_2307_01374.badMembers`:
  good and bad pairs `(W, S)_w`.

## Source correspondence

From `main.tex` (`arXiv:2307.01374`):
- Definition (Sunflower, `main.tex:83-86`): `Set.IsSunflower`, `HasRSunflower`,
  `IsRSunflowerFree`.
- Conjecture `\label{erdos-conj}` (`main.tex:97-101`): `ErdosRadoSunflowerConjectureAt`.
- Definition ($L$-intersecting, `main.tex:107-111`): `Set.IsIntersectingOf`.
- Definition ($d$-intersecting, `main.tex:125-126`): `IsDIntersecting`.
- Problem `\label{lin-int-quest}` (`main.tex:144-148`): `LinearIntersectionQuestion`.
- Definition (link $\mathcal{F}_T$, `main.tex:171-175`): `Finset.linkAt`.
- Definition (`κ`-spread, `main.tex:226-229`): `IsKappaSpread`.
- Definition (weight function, `main.tex:234-239`): `IsWeightFunction`, `weightSum`.
- Definition (`s`-spread, `main.tex:244-250`): `WeightProfile`, `IsProfileSpread`,
  `IsFamilyProfileSpread`.
- Definition `\label{sat}` (`main.tex:257-267`): `IsSatisfying`, `IsProfileSatisfying`.
- Definition `\label{goodbad}` (`main.tex:297-304`): `IsGoodPair`, `IsBadPair`, `badMembers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01374

open Finset BooleanFunction

/-! ### 1. Sunflowers, Conjecture Predicates, and Restricted Intersections -/

section SunflowersAndIntersections

/-- Compatibility alias for `PaperLib.Sunflower.IsSunflower`. -/
abbrev _root_.Set.IsSunflower {L : Type*} [SemilatticeInf L] (s : Set L) : Prop :=
  PaperLib.Sunflower.IsSunflower s

variable {α : Type*}

/-- A finite set family `ℱ` contains an `r`-sunflower if there exists a subfamily `𝒮 ⊆ ℱ` of
cardinality `r` that is a sunflower. -/
def HasRSunflower [DecidableEq α] (r : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∃ 𝒮 ⊆ ℱ, #𝒮 = r ∧ (𝒮 : Set (Finset α)).IsSunflower

/-- Definitional unfolding of `HasRSunflower`. -/
theorem hasRSunflower_def [DecidableEq α] (r : ℕ) (ℱ : Finset (Finset α)) :
    HasRSunflower r ℱ ↔ ∃ 𝒮 ⊆ ℱ, #𝒮 = r ∧ (𝒮 : Set (Finset α)).IsSunflower :=
  Iff.rfl

/-- Elementwise characterization of `HasRSunflower`. -/
@[simp, grind =]
theorem hasRSunflower_iff [DecidableEq α] (r : ℕ) (ℱ : Finset (Finset α)) :
    HasRSunflower r ℱ ↔ ∃ 𝒮 ⊆ ℱ, #𝒮 = r ∧ (𝒮 : Set (Finset α)).IsSunflower :=
  Iff.rfl

/-- A finite set family `ℱ` is `r`-sunflower-free if it contains no `r`-sunflower. -/
def IsRSunflowerFree [DecidableEq α] (r : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ¬ HasRSunflower r ℱ

/-- Definitional unfolding of `IsRSunflowerFree`. -/
theorem isRSunflowerFree_def [DecidableEq α] (r : ℕ) (ℱ : Finset (Finset α)) :
    IsRSunflowerFree r ℱ ↔ ¬ HasRSunflower r ℱ :=
  Iff.rfl

/-- Characterization of `IsRSunflowerFree`. -/
@[simp, grind =]
theorem isRSunflowerFree_iff [DecidableEq α] (r : ℕ) (ℱ : Finset (Finset α)) :
    IsRSunflowerFree r ℱ ↔ ¬ HasRSunflower r ℱ :=
  Iff.rfl

/-- Downward monotonicity of `IsRSunflowerFree`. -/
theorem IsRSunflowerFree.mono [DecidableEq α] {r : ℕ} {ℱ 𝒢 : Finset (Finset α)} (hsub : ℱ ⊆ 𝒢)
    (h𝒢 : IsRSunflowerFree r 𝒢) : IsRSunflowerFree r ℱ := by
  intro ⟨𝒮, h𝒮ℱ, hcard, hsun⟩
  exact h𝒢 ⟨𝒮, h𝒮ℱ.trans hsub, hcard, hsun⟩

/-- Transferring an `r`-sunflower along an injection from `α` into `β`. -/
theorem HasRSunflower.image_map [DecidableEq α] {β : Type*} [DecidableEq β] {r : ℕ}
    {ℱ : Finset (Finset α)} (f : α ↪ β) (h : HasRSunflower r ℱ) :
    HasRSunflower r (ℱ.image (Finset.map f)) := by
  obtain ⟨𝒮, h𝒮ℱ, hcard, hsun⟩ := h
  dsimp only [Set.IsSunflower] at hsun
  rw [PaperLib.Sunflower.isSunflower_iff] at hsun
  obtain ⟨c, hc⟩ := hsun
  refine ⟨𝒮.image (Finset.map f), Finset.image_subset_image h𝒮ℱ, ?_, ?_⟩
  · exact (Finset.card_image_of_injective 𝒮 (Finset.map_injective f)).trans hcard
  · dsimp only [Set.IsSunflower]
    rw [PaperLib.Sunflower.isSunflower_iff]
    refine ⟨c.map f, fun x hx y hy hne ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hAB : A ≠ B := fun hEq ↦ hne (congr_arg (Finset.map f) hEq)
    change (A.map f) ∩ (B.map f) = c.map f
    rw [← Finset.map_inter]
    exact congr_arg (Finset.map f) (hc (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hAB)

/-- Lifting an `r`-sunflower from the link `ℱ.linkAt T` back to `ℱ`. -/
theorem HasRSunflower.of_linkAt [DecidableEq α] {r : ℕ} {ℱ : Finset (Finset α)} {T : Finset α}
    (h : HasRSunflower r (ℱ.linkAt T)) : HasRSunflower r ℱ := by
  obtain ⟨𝒮, h𝒮link, hcard, hsun⟩ := h
  dsimp only [Set.IsSunflower] at hsun
  rw [PaperLib.Sunflower.isSunflower_iff] at hsun
  obtain ⟨c, hc⟩ := hsun
  have hinj : Set.InjOn (· ∪ T) (𝒮 : Set (Finset α)) := by
    intro A hA B hB hEq
    have hdA : Disjoint A T := Finset.disjoint_of_mem_linkAt (h𝒮link (Finset.mem_coe.mp hA))
    have hdB : Disjoint B T := Finset.disjoint_of_mem_linkAt (h𝒮link (Finset.mem_coe.mp hB))
    have hdiff := congr_arg (· \ T) hEq
    simpa [Finset.union_sdiff_cancel_right hdA, Finset.union_sdiff_cancel_right hdB] using hdiff
  refine ⟨𝒮.image (· ∪ T), ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hF
    exact (Finset.mem_linkAt.mp (h𝒮link hA)).2
  · exact (Finset.card_image_of_injOn hinj).trans hcard
  · dsimp only [Set.IsSunflower]
    rw [PaperLib.Sunflower.isSunflower_iff]
    refine ⟨c ∪ T, fun x hx y hy hne ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hAB : A ≠ B := fun hEq ↦ hne (congr_arg (· ∪ T) hEq)
    change (A ∪ T) ∩ (B ∪ T) = c ∪ T
    rw [← Finset.inter_union_distrib_right]
    exact congr_arg (· ∪ T) (hc (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) hAB)

/-- Every `0`-uniform family has cardinality at most `1`. -/
theorem card_le_one_of_sized_zero {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized 0) :
    #ℱ ≤ 1 := by
  have hsub : ℱ ⊆ {∅} := fun A hA ↦ Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (hℱ hA))
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton ∅)

/-- The Erdős–Rado sunflower conjecture at fixed petal count `r`: there exists a constant `C > 0`
(depending only on `r`) such that every `n`-uniform family on `ℕ` with `#ℱ > C ^ n` contains an
`r`-sunflower. -/
def ErdosRadoSunflowerConjectureAt (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ℱ : Finset (Finset ℕ)),
    (ℱ : Set (Finset ℕ)).Sized n → C ^ n < (#ℱ : ℝ) → HasRSunflower r ℱ

/-- Definitional unfolding of `ErdosRadoSunflowerConjectureAt`. -/
theorem erdosRadoSunflowerConjectureAt_def (r : ℕ) :
    ErdosRadoSunflowerConjectureAt r ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ℱ : Finset (Finset ℕ)),
        (ℱ : Set (Finset ℕ)).Sized n → C ^ n < (#ℱ : ℝ) → HasRSunflower r ℱ :=
  Iff.rfl

/-- Linear pairwise-intersection question at fixed petal count `r`:
there exist constants `C, c > 0` depending on `r` such that every `n`-uniform (`n ≥ 1`)
`r`-sunflower-free family `ℱ` of size `#ℱ ≥ C ^ n` contains two distinct sets `F₁ ≠ F₂` with
`#(F₁ ∩ F₂) ≥ c * n`. -/
def LinearIntersectionQuestion (r : ℕ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (ℱ : Finset (Finset ℕ)),
    1 ≤ n → (ℱ : Set (Finset ℕ)).Sized n → IsRSunflowerFree r ℱ →
      C ^ n ≤ (#ℱ : ℝ) →
        ∃ F₁ ∈ ℱ, ∃ F₂ ∈ ℱ, F₁ ≠ F₂ ∧ c * (n : ℝ) ≤ (#(F₁ ∩ F₂) : ℝ)

/-- Definitional unfolding of `LinearIntersectionQuestion`. -/
theorem linearIntersectionQuestion_def (r : ℕ) :
    LinearIntersectionQuestion r ↔
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (ℱ : Finset (Finset ℕ)),
        1 ≤ n → (ℱ : Set (Finset ℕ)).Sized n → IsRSunflowerFree r ℱ →
          C ^ n ≤ (#ℱ : ℝ) →
            ∃ F₁ ∈ ℱ, ∃ F₂ ∈ ℱ, F₁ ≠ F₂ ∧ c * (n : ℝ) ≤ (#(F₁ ∩ F₂) : ℝ) :=
  Iff.rfl

/-- A set family `ℱ` is *`d`-intersecting* if it is `{0, …, d}`-intersecting, i.e., every pair
of distinct members intersects in at most `d` elements. -/
def IsDIntersecting [DecidableEq α] (d : ℕ) (ℱ : Set (Finset α)) : Prop :=
  Set.IsIntersectingOf (Set.Iic d) ℱ

/-- Definitional unfolding of `IsDIntersecting`. -/
theorem isDIntersecting_def [DecidableEq α] (d : ℕ) (ℱ : Set (Finset α)) :
    IsDIntersecting d ℱ ↔ Set.IsIntersectingOf (Set.Iic d) ℱ :=
  Iff.rfl

/-- Elementwise characterization of `IsDIntersecting`. -/
@[simp, grind =]
theorem isDIntersecting_iff [DecidableEq α] (d : ℕ) (ℱ : Set (Finset α)) :
    IsDIntersecting d ℱ ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → #(A ∩ B) ≤ d :=
  Set.isIntersectingOf_iff

/-- Downward monotonicity of `IsDIntersecting` in the family. -/
theorem IsDIntersecting.mono [DecidableEq α] {d : ℕ} {ℱ 𝒢 : Set (Finset α)} (hsub : ℱ ⊆ 𝒢)
    (h𝒢 : IsDIntersecting d 𝒢) : IsDIntersecting d ℱ :=
  Set.Pairwise.mono hsub h𝒢

/-- Links of a `d`-intersecting family at `T` are `(d - #T)`-intersecting. -/
theorem IsDIntersecting.linkAt [DecidableEq α] {d : ℕ} {ℱ : Finset (Finset α)} {T : Finset α}
    (hℱ : IsDIntersecting d (ℱ : Set (Finset α))) (hTd : #T ≤ d) :
    IsDIntersecting (d - #T) ((ℱ.linkAt T : Finset (Finset α)) : Set (Finset α)) := by
  rw [isDIntersecting_iff] at hℱ ⊢
  intro A hA B hB hne
  obtain ⟨hdA, hAT⟩ := Finset.mem_linkAt.mp (Finset.mem_coe.mp hA)
  obtain ⟨hdB, hBT⟩ := Finset.mem_linkAt.mp (Finset.mem_coe.mp hB)
  have hne' : A ∪ T ≠ B ∪ T := by
    intro hEq
    apply hne
    have hdiff := congr_arg (· \ T) hEq
    simpa [Finset.union_sdiff_cancel_right hdA, Finset.union_sdiff_cancel_right hdB] using hdiff
  have hle : #((A ∪ T) ∩ (B ∪ T)) ≤ d := hℱ hAT hBT hne'
  rw [← Finset.inter_union_distrib_right,
    Finset.card_union_of_disjoint (hdA.mono_left Finset.inter_subset_left)] at hle
  omega

/-- Links of an `n`-uniform family at `T` are `(n - #T)`-uniform. -/
theorem sized_linkAt [DecidableEq α] {n : ℕ} {ℱ : Finset (Finset α)} {T : Finset α}
    (hℱ : (ℱ : Set (Finset α)).Sized n) :
    ((ℱ.linkAt T : Finset (Finset α)) : Set (Finset α)).Sized (n - #T) := by
  intro A hA
  obtain ⟨hd, hAT⟩ := Finset.mem_linkAt.mp (Finset.mem_coe.mp hA)
  have hcard : #(A ∪ T) = n := hℱ hAT
  rw [Finset.card_union_of_disjoint hd] at hcard
  omega

end SunflowersAndIntersections

/-! ### 2. `κ`-Spreadness, Weight Profiles, Satisfaction, and Good/Bad Pairs -/

section SpreadAndSatisfaction

variable {α : Type*}

/-- An `n`-uniform family `ℱ` over `Finset α` is *`κ`-spread* if `(#ℱ : ℝ) ≥ κ ^ n` and for
every subset `T` with `#T ≤ n`, `#(ℱ.linkAt T) ≤ κ ^ (-#T) * #ℱ`. -/
def IsKappaSpread [DecidableEq α] (κ : ℝ) (n : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  (ℱ : Set (Finset α)).Sized n ∧ κ ^ n ≤ (#ℱ : ℝ) ∧
    ∀ T : Finset α, #T ≤ n → (#(ℱ.linkAt T) : ℝ) ≤ κ ^ (- (#T : ℤ)) * (#ℱ : ℝ)

/-- Definitional unfolding of `IsKappaSpread`. -/
theorem isKappaSpread_def [DecidableEq α] (κ : ℝ) (n : ℕ) (ℱ : Finset (Finset α)) :
    IsKappaSpread κ n ℱ ↔ (ℱ : Set (Finset α)).Sized n ∧ κ ^ n ≤ (#ℱ : ℝ) ∧
      ∀ T : Finset α, #T ≤ n → (#(ℱ.linkAt T) : ℝ) ≤ κ ^ (- (#T : ℤ)) * (#ℱ : ℝ) :=
  Iff.rfl

/-- Characterization of `IsKappaSpread`. -/
@[simp, grind =]
theorem isKappaSpread_iff [DecidableEq α] (κ : ℝ) (n : ℕ) (ℱ : Finset (Finset α)) :
    IsKappaSpread κ n ℱ ↔ (ℱ : Set (Finset α)).Sized n ∧ κ ^ n ≤ (#ℱ : ℝ) ∧
      ∀ T : Finset α, #T ≤ n → (#(ℱ.linkAt T) : ℝ) ≤ κ ^ (- (#T : ℤ)) * (#ℱ : ℝ) :=
  Iff.rfl

/-- Transfer from Chizewer's `IsKappaSpread` (`κ > 0`) to `BooleanFunction.IsSpreadFamily`. -/
theorem IsKappaSpread.isSpreadFamily [DecidableEq α] {κ : ℝ} {n : ℕ} {ℱ : Finset (Finset α)}
    (hκ : 0 < κ) (hℱ : IsKappaSpread κ n ℱ) : BooleanFunction.IsSpreadFamily κ⁻¹ ℱ := by
  have hne : ℱ.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (#ℱ : ℝ) := lt_of_lt_of_le (pow_pos hκ n) hℱ.2.1
    exact_mod_cast hpos
  rw [BooleanFunction.isSpreadFamily_def]
  refine ⟨inv_nonneg.mpr hκ.le, hne, fun T ↦ ?_⟩
  have hfilt : ℱ.filter (fun A ↦ T ⊆ A) = ℱ.starAt T := (Finset.starAt_def ℱ T).symm
  rw [hfilt]
  by_cases hTn : #T ≤ n
  · have hlink := hℱ.2.2 T hTn
    rw [Finset.card_linkAt] at hlink
    simpa [zpow_neg, zpow_natCast, inv_pow] using hlink
  · have hzero : #(ℱ.starAt T) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨hAℱ, hTA⟩ := Finset.mem_starAt.mp hA
      have : #T ≤ #A := Finset.card_le_card hTA
      rw [hℱ.1 hAℱ] at this
      exact hTn this
    rw [hzero, Nat.cast_zero]
    positivity

/-- A rational weight function `σ : Finset α → ℚ` on `ℱ`: non-vanishing on `ℱ` (meaning some
member of `ℱ` has nonzero weight). -/
def IsWeightFunction (ℱ : Finset (Finset α)) (σ : Finset α → ℚ) : Prop :=
  ∃ S ∈ ℱ, σ S ≠ 0

/-- Definitional unfolding of `IsWeightFunction`. -/
theorem isWeightFunction_def (ℱ : Finset (Finset α)) (σ : Finset α → ℚ) :
    IsWeightFunction ℱ σ ↔ ∃ S ∈ ℱ, σ S ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsWeightFunction`. -/
@[simp, grind =]
theorem isWeightFunction_iff (ℱ : Finset (Finset α)) (σ : Finset α → ℚ) :
    IsWeightFunction ℱ σ ↔ ∃ S ∈ ℱ, σ S ≠ 0 :=
  Iff.rfl

/-- Total weight `σ(𝒮) = ∑ S ∈ 𝒮, σ S`. -/
def weightSum (σ : Finset α → ℚ) (𝒮 : Finset (Finset α)) : ℚ :=
  ∑ S ∈ 𝒮, σ S

/-- Definitional unfolding of `weightSum`. -/
theorem weightSum_eq (σ : Finset α → ℚ) (𝒮 : Finset (Finset α)) :
    weightSum σ 𝒮 = ∑ S ∈ 𝒮, σ S := by
  rfl

/-- A weight profile `s = (s₀; s₁, …, s_n)` of length `n` (`s_0 ≥ s_1 ≥ … ≥ s_n ≥ 0`), stored as
`width : ℕ` together with `bound : ℕ → ℝ` satisfying `AntitoneOn` on `{0, …, width}` and
nonnegativity. -/
@[ext]
structure WeightProfile where
  /-- Uniform upper bound `n` on set sizes governed by the profile. -/
  width : ℕ
  /-- Nonincreasing nonnegative bounds `s k` (`0 ≤ k ≤ width`). -/
  bound : ℕ → ℝ
  /-- Bounds are nonincreasing on `0 ≤ i ≤ j ≤ width`. -/
  antitone : AntitoneOn bound (Set.Iic width)
  /-- All bounds are nonnegative on `0 ≤ k ≤ width`. -/
  nonneg : ∀ k ≤ width, 0 ≤ bound k

/-- A pair `(ℱ, σ)` over `Finset α` is *`s`-spread* (for a weight profile `s`) if every set in
`ℱ` has size at most `s.width`, `σ` is a weight function on `ℱ`, `σ(ℱ) ≥ s.bound 0`, and for every
nonempty `T` with `#T ≤ s.width`, `σ(ℱ.starAt T) ≤ s.bound #T`. -/
def IsProfileSpread [DecidableEq α] (s : WeightProfile) (ℱ : Finset (Finset α))
    (σ : Finset α → ℚ) : Prop :=
  (∀ F ∈ ℱ, #F ≤ s.width) ∧ IsWeightFunction ℱ σ ∧
    s.bound 0 ≤ (weightSum σ ℱ : ℝ) ∧
    ∀ T : Finset α, 1 ≤ #T → #T ≤ s.width → (weightSum σ (ℱ.starAt T) : ℝ) ≤ s.bound #T

/-- Definitional unfolding of `IsProfileSpread`. -/
theorem isProfileSpread_def [DecidableEq α] (s : WeightProfile) (ℱ : Finset (Finset α))
    (σ : Finset α → ℚ) :
    IsProfileSpread s ℱ σ ↔ (∀ F ∈ ℱ, #F ≤ s.width) ∧ IsWeightFunction ℱ σ ∧
      s.bound 0 ≤ (weightSum σ ℱ : ℝ) ∧
      ∀ T : Finset α, 1 ≤ #T → #T ≤ s.width → (weightSum σ (ℱ.starAt T) : ℝ) ≤ s.bound #T :=
  Iff.rfl

/-- A set family `ℱ` is *`s`-spread* if there exists a nonnegative weight function `σ` making
`(ℱ, σ)` `s`-spread. (Note: for profiles `s` with trailing bound `1` at `s.width`, any rational
weight function is forced to be identically `1` on `ℱ`, hence nonnegative.) -/
def IsFamilyProfileSpread [DecidableEq α] (s : WeightProfile) (ℱ : Finset (Finset α)) : Prop :=
  ∃ σ : Finset α → ℚ, (∀ F ∈ ℱ, 0 ≤ σ F) ∧ IsProfileSpread s ℱ σ

/-- Definitional unfolding of `IsFamilyProfileSpread`. -/
theorem isFamilyProfileSpread_def [DecidableEq α] (s : WeightProfile) (ℱ : Finset (Finset α)) :
    IsFamilyProfileSpread s ℱ ↔ ∃ σ : Finset α → ℚ, (∀ F ∈ ℱ, 0 ≤ σ F) ∧ IsProfileSpread s ℱ σ :=
  Iff.rfl

/-- A finite set family `ℱ` over a finite ground type `X` is *`(α, β)`-satisfying* (`0 < α, β < 1`)
if `pBiasedMeasure α (upperClosureFamily ℱ) > 1 - β`. -/
def IsSatisfying {X : Type*} [Fintype X] (α β : ℝ) (ℱ : Finset (Finset X)) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
    1 - β < BooleanFunction.pBiasedMeasure α (BooleanFunction.upperClosureFamily ℱ)

/-- Definitional unfolding of `IsSatisfying`. -/
theorem isSatisfying_def {X : Type*} [Fintype X] (α β : ℝ) (ℱ : Finset (Finset X)) :
    IsSatisfying α β ℱ ↔ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      1 - β < BooleanFunction.pBiasedMeasure α (BooleanFunction.upperClosureFamily ℱ) :=
  Iff.rfl

/-- Characterization of `IsSatisfying`. -/
@[simp, grind =]
theorem isSatisfying_iff {X : Type*} [Fintype X] (α β : ℝ) (ℱ : Finset (Finset X)) :
    IsSatisfying α β ℱ ↔ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      1 - β < BooleanFunction.pBiasedMeasure α (BooleanFunction.upperClosureFamily ℱ) :=
  Iff.rfl

/-- A weight profile `s` is *`(α, β)`-satisfying* at universe level `u` if every finite `s`-spread
family on any finite type `X : Type u` is `(α, β)`-satisfying. -/
def IsProfileSatisfying.{u} (s : WeightProfile) (α β : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
    ∀ {X : Type u} [Fintype X] [DecidableEq X] (ℱ : Finset (Finset X)),
      IsFamilyProfileSpread s ℱ → IsSatisfying α β ℱ

/-- Definitional unfolding of `IsProfileSatisfying`. -/
theorem isProfileSatisfying_def.{u} (s : WeightProfile) (α β : ℝ) :
    IsProfileSatisfying.{u} s α β ↔
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
        ∀ {X : Type u} [Fintype X] [DecidableEq X] (ℱ : Finset (Finset X)),
          IsFamilyProfileSpread s ℱ → IsSatisfying α β ℱ :=
  Iff.rfl

/-- Given `ℱ` and `W`, a pair `(W, S)_w` (`S ∈ ℱ`) is *good* if there exists `S' ∈ ℱ` with
`S' \ W ⊆ S \ W` and `#(S' \ W) ≤ w`. -/
def IsGoodPair [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W S : Finset α) : Prop :=
  S ∈ ℱ ∧ ∃ S' ∈ ℱ, S' \ W ⊆ S \ W ∧ #(S' \ W) ≤ w

/-- Definitional unfolding of `IsGoodPair`. -/
theorem isGoodPair_def [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W S : Finset α) :
    IsGoodPair ℱ w W S ↔ S ∈ ℱ ∧ ∃ S' ∈ ℱ, S' \ W ⊆ S \ W ∧ #(S' \ W) ≤ w :=
  Iff.rfl

/-- Characterization of `IsGoodPair`. -/
@[simp, grind =]
theorem isGoodPair_iff [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W S : Finset α) :
    IsGoodPair ℱ w W S ↔ S ∈ ℱ ∧ ∃ S' ∈ ℱ, S' \ W ⊆ S \ W ∧ #(S' \ W) ≤ w :=
  Iff.rfl

/-- A pair `(W, S)_w` (`S ∈ ℱ`) is *bad* if `S ∈ ℱ` and `(W, S)_w` is not good. -/
def IsBadPair [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W S : Finset α) : Prop :=
  S ∈ ℱ ∧ ¬ IsGoodPair ℱ w W S

/-- Definitional unfolding of `IsBadPair`. -/
theorem isBadPair_def [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W S : Finset α) :
    IsBadPair ℱ w W S ↔ S ∈ ℱ ∧ ¬ IsGoodPair ℱ w W S :=
  Iff.rfl

/-- Characterization of `IsBadPair`. -/
@[simp, grind =]
theorem isBadPair_iff [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W S : Finset α) :
    IsBadPair ℱ w W S ↔ S ∈ ℱ ∧ ∀ S' ∈ ℱ, S' \ W ⊆ S \ W → w < #(S' \ W) := by
  rw [isBadPair_def, isGoodPair_iff]
  constructor
  · rintro ⟨hS, hnot⟩
    refine ⟨hS, fun S' hS' hsub ↦ ?_⟩
    by_contra! hle
    exact hnot ⟨hS, S', hS', hsub, hle⟩
  · rintro ⟨hS, hgt⟩
    refine ⟨hS, ?_⟩
    rintro ⟨_, S', hS', hsub, hle⟩
    exact (hgt S' hS' hsub).not_ge hle

/-- The set `𝒮(W) = {S ∈ ℱ | (W, S)_w is bad}` of bad sets in `ℱ` relative to `W`. -/
def badMembers [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W : Finset α) :
    Finset (Finset α) :=
  ℱ.filter fun S ↦ ∀ S' ∈ ℱ, S' \ W ⊆ S \ W → w < #(S' \ W)

/-- Definitional unfolding of `badMembers`. -/
theorem badMembers_eq [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W : Finset α) :
    badMembers ℱ w W = ℱ.filter fun S ↦ ∀ S' ∈ ℱ, S' \ W ⊆ S \ W → w < #(S' \ W) := by
  rfl

/-- Membership characterization for `badMembers`. -/
@[simp, grind =]
theorem mem_badMembers [DecidableEq α] {ℱ : Finset (Finset α)} {w : ℕ} {W S : Finset α} :
    S ∈ badMembers ℱ w W ↔ IsBadPair ℱ w W S := by
  simp [badMembers_eq, isBadPair_iff]

/-- Every member of `badMembers ℱ w W` belongs to `ℱ`. -/
theorem badMembers_subset [DecidableEq α] (ℱ : Finset (Finset α)) (w : ℕ) (W : Finset α) :
    badMembers ℱ w W ⊆ ℱ :=
  Finset.filter_subset _ ℱ

end SpreadAndSatisfaction

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete nontrivial witness: `Fin 3` admits a `1`-intersecting `2`-uniform `3`-sunflower-free
family of size `3` (`{0, 1}, {0, 2}, {1, 2}` has pairwise intersections of size `1`), while
`{{0, 1}, {0, 2}, {0, 3}}` on `Fin 4` has a `3`-sunflower. -/
theorem exists_isDIntersecting_and_hasRSunflower_witness :
    ∃ (ℱ₁ : Finset (Finset (Fin 3))) (ℱ₂ : Finset (Finset (Fin 4))),
      (ℱ₁ : Set (Finset (Fin 3))).Sized 2 ∧ IsDIntersecting 1 (ℱ₁ : Set (Finset (Fin 3))) ∧
        IsRSunflowerFree 3 ℱ₁ ∧
      (ℱ₂ : Set (Finset (Fin 4))).Sized 2 ∧ IsDIntersecting 1 (ℱ₂ : Set (Finset (Fin 4))) ∧
        HasRSunflower 3 ℱ₂ := by
  refine ⟨{{(0 : Fin 3), 1}, {0, 2}, {1, 2}}, {{(0 : Fin 4), 1}, {0, 2}, {0, 3}},
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> decide
  · simp [isDIntersecting_iff]
  · rw [isRSunflowerFree_iff, hasRSunflower_iff]
    rintro ⟨𝒮, h𝒮sub, h𝒮card, hsun⟩
    have hcard : #({{(0 : Fin 3), 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) = 3 := by decide
    have h𝒮eq : 𝒮 = {{(0 : Fin 3), 1}, {0, 2}, {1, 2}} :=
      Finset.eq_of_subset_of_card_le h𝒮sub (by rw [hcard, h𝒮card])
    subst h𝒮eq
    dsimp only [Set.IsSunflower] at hsun
    rw [PaperLib.Sunflower.isSunflower_iff] at hsun
    obtain ⟨c, hc⟩ := hsun
    have hc1 : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = c :=
      hc (by simp) (by simp) (by decide)
    have hc2 : ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = c :=
      hc (by simp) (by simp) (by decide)
    have hneq : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} ≠ {0, 1} ∩ {1, 2} := by decide
    exact hneq (hc1.trans hc2.symm)
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> decide
  · simp [isDIntersecting_iff]
  · refine ⟨{{(0 : Fin 4), 1}, {0, 2}, {0, 3}}, Finset.Subset.rfl, by decide, ?_⟩
    dsimp only [Set.IsSunflower]
    rw [PaperLib.Sunflower.isSunflower_iff]
    refine ⟨{0}, ?_⟩
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide

end Witnesses

end Papers.arxiv_2307_01374
