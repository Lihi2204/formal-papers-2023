module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Defs
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Variance

/-!
# Definitions for Fractional Certificates for Bounded Functions

This module defines the query-complexity measures, fractional relaxations, smooth/cover
probabilities, convex-hull distances, set influences, and conjectures studied in
"Fractional Certificates for Bounded Functions" (`lipics-itcs-2023-84`).
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

/-! ## Bounded Functions and Degree -/

/-- A function on the Boolean cube taking values in `[0, 1]`. -/
@[expose] def IsBoundedCube {n : ℕ} (f : BitString n → ℝ) : Prop :=
  ∀ x : BitString n, f x ∈ Set.Icc (0 : ℝ) 1

/-- A function computed by a real multilinear polynomial of degree at most `d`. -/
@[expose] def HasDegreeLe {n : ℕ} (f : BitString n → ℝ) (d : ℕ) : Prop :=
  f ∈ lowDegree ℝ (Fin n) d

theorem hasDegreeLe_iff {n d : ℕ} {f : BitString n → ℝ} :
    HasDegreeLe f d ↔ f ∈ lowDegree ℝ (Fin n) d := Iff.rfl

/-- The maximum of a pointwise complexity measure over all `x : BitString n`. -/
@[expose] noncomputable def measureMax {n : ℕ} (m : BitString n → ℝ) : ℝ :=
  (Finset.univ.image m).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

theorem measureMax_eq {n : ℕ} (m : BitString n → ℝ) :
    measureMax m = (Finset.univ.image m).max' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
  rfl

@[simp] theorem le_measureMax {n : ℕ} (m : BitString n → ℝ) (x : BitString n) :
    m x ≤ measureMax m :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem m (Finset.mem_univ x))

theorem measureMax_le_iff {n : ℕ} (m : BitString n → ℝ) {b : ℝ} :
    measureMax m ≤ b ↔ ∀ x : BitString n, m x ≤ b := by
  rw [measureMax, Finset.max'_le_iff]
  simp

theorem exists_eq_measureMax {n : ℕ} (m : BitString n → ℝ) :
    ∃ x : BitString n, m x = measureMax m := by
  have hx := Finset.max'_mem (Finset.univ.image m)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rcases Finset.mem_image.mp hx with ⟨x, _, hxm⟩
  exact ⟨x, hxm⟩

/-! ## Sensitive Blocks, Block Sensitivity, and Certificates (Definitions 5, 6, 11) -/

/-- The family `S_ε(f, x)` of `ε`-sensitive blocks for `f` at `x`. -/
@[expose] noncomputable def sensBlocksEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ)
    (x : BitString n) : Finset (Block n) := by
  classical
  exact Finset.univ.filter fun B => ε ≤ |f (flipBlock B x) - f x|

@[simp] theorem mem_sensBlocksEps {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} {x : BitString n}
    {B : Block n} : B ∈ sensBlocksEps f ε x ↔ ε ≤ |f (flipBlock B x) - f x| := by
  classical
  simp [sensBlocksEps]

theorem empty_notMem_sensBlocksEps {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (x : BitString n) : (∅ : Block n) ∉ sensBlocksEps f ε x := by
  simp [hε]

/-- A finite collection of pairwise disjoint blocks inside `S_ε(f, x)`. -/
@[expose] def IsDisjointSensFamily {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) (x : BitString n)
    (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, B ∈ sensBlocksEps f ε x) ∧ (F : Set (Block n)).PairwiseDisjoint id

theorem empty_isDisjointSensFamily {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) (x : BitString n) :
    IsDisjointSensFamily f ε x ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp⟩

/-- **Definition 5** (`BS_ε(f, x)`): maximum number of pairwise disjoint `ε`-sensitive blocks
at `x`. -/
@[expose] noncomputable def bsEpsAt {n : ℕ} (f : BitString n → ℝ) (ε : ℝ)
    (x : BitString n) : ℕ := by
  classical
  exact (Finset.univ.filter (IsDisjointSensFamily f ε x)).sup Finset.card

theorem le_bsEpsAt_of_isDisjointSensFamily {n : ℕ} {f : BitString n → ℝ} {ε : ℝ}
    {x : BitString n} {F : Finset (Block n)} (hF : IsDisjointSensFamily f ε x F) :
    #F ≤ bsEpsAt f ε x := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)

theorem bsEpsAt_eq_zero_of_not_nonempty {n : ℕ} {f : BitString n → ℝ} {ε : ℝ}
    {x : BitString n} (hS : ¬(sensBlocksEps f ε x).Nonempty) :
    bsEpsAt f ε x = 0 := by
  classical
  unfold bsEpsAt
  rw [Finset.sup_eq_zero]
  intro F hF
  rw [Finset.mem_filter] at hF
  rw [Finset.card_eq_zero]
  by_contra hFne
  rcases Finset.nonempty_iff_ne_empty.mpr hFne with ⟨B, hB⟩
  exact hS ⟨B, hF.2.1 B hB⟩

/-- Global `ε`-block sensitivity `BS_ε(f) = max_x BS_ε(f, x)`. -/
@[expose] noncomputable def bsEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) : ℕ :=
  Finset.univ.sup (bsEpsAt f ε)

theorem bsEpsAt_le_bsEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) (x : BitString n) :
    bsEpsAt f ε x ≤ bsEps f ε :=
  Finset.le_sup (Finset.mem_univ x)

theorem exists_eq_bsEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) :
    ∃ x : BitString n, bsEps f ε = bsEpsAt f ε x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (bsEpsAt f ε)
  exact ⟨x, hx⟩

theorem exists_disjointSensFamily_eq_bsEpsAt {n : ℕ} (f : BitString n → ℝ) (ε : ℝ)
    (x : BitString n) :
    ∃ F : Finset (Block n), IsDisjointSensFamily f ε x F ∧ #F = bsEpsAt f ε x := by
  classical
  have hne : (Finset.univ.filter (IsDisjointSensFamily f ε x)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty_isDisjointSensFamily f ε x⟩⟩
  obtain ⟨F, hF_mem, hF_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨F, (Finset.mem_filter.mp hF_mem).2, hF_eq.symm⟩

/-- A coordinate set `I ⊆ [n]` is an `ε`-hitting certificate for `S_ε(f, x)` if it intersects
every block `B ∈ S_ε(f, x)`. -/
@[expose] def HitsAllBlocks {n : ℕ} (S : Finset (Block n)) (I : Finset (Fin n)) : Prop :=
  ∀ B ∈ S, ¬ Disjoint I B

theorem univ_hitsAllBlocks_of_empty_notMem {n : ℕ} {S : Finset (Block n)} (h0 : ∅ ∉ S) :
    HitsAllBlocks S Finset.univ := by
  intro B hB hdisj
  have hB0 : B = ∅ := by
    ext i
    simp [Finset.disjoint_left.mp hdisj (Finset.mem_univ i)]
  exact h0 (hB0 ▸ hB)

/-- **Definition 6** (`C_ε(f, x)`): minimum size of a set hitting every block in `S_ε(f, x)`
(defaulting to `0` if no hitting set exists, which only happens when `∅ ∈ S`, i.e., `ε ≤ 0`). -/
@[expose] noncomputable def certEpsAt {n : ℕ} (f : BitString n → ℝ) (ε : ℝ)
    (x : BitString n) : ℕ := by
  classical
  exact if h : (Finset.univ.filter (HitsAllBlocks (sensBlocksEps f ε x))).Nonempty then
    ((Finset.univ.filter (HitsAllBlocks (sensBlocksEps f ε x))).image Finset.card).min'
      (Finset.image_nonempty.mpr h)
  else 0

theorem exists_hittingSet_eq_certEpsAt {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : BitString n) :
    ∃ I : Finset (Fin n), HitsAllBlocks (sensBlocksEps f ε x) I ∧ #I = certEpsAt f ε x := by
  classical
  have h0 : (∅ : Block n) ∉ sensBlocksEps f ε x := empty_notMem_sensBlocksEps hε x
  have hhit : (Finset.univ.filter (HitsAllBlocks (sensBlocksEps f ε x))).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, univ_hitsAllBlocks_of_empty_notMem h0⟩⟩
  have hmem := Finset.min'_mem
    ((Finset.univ.filter (HitsAllBlocks (sensBlocksEps f ε x))).image Finset.card)
    (Finset.image_nonempty.mpr hhit)
  rcases Finset.mem_image.mp hmem with ⟨I, hI_mem, hI_card⟩
  refine ⟨I, (Finset.mem_filter.mp hI_mem).2, ?_⟩
  simp only [certEpsAt, hhit, ↓reduceDIte, hI_card]

theorem certEpsAt_le_hitsAllBlocks {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) (x : BitString n)
    {I : Finset (Fin n)} (hI : HitsAllBlocks (sensBlocksEps f ε x) I) :
    certEpsAt f ε x ≤ #I := by
  classical
  have hhit : (Finset.univ.filter (HitsAllBlocks (sensBlocksEps f ε x))).Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
  simp only [certEpsAt, hhit, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finset.card
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩))

/-- Global `ε`-certificate complexity `C_ε(f) = max_x C_ε(f, x)`. -/
@[expose] noncomputable def certEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) : ℕ :=
  Finset.univ.sup (certEpsAt f ε)

theorem certEpsAt_le_certEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) (x : BitString n) :
    certEpsAt f ε x ≤ certEps f ε :=
  Finset.le_sup (Finset.mem_univ x)

theorem certEps_le_iff {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} {k : ℕ} :
    certEps f ε ≤ k ↔ ∀ x : BitString n, certEpsAt f ε x ≤ k := by
  simp [certEps, Finset.sup_le_iff]

/-- All pairwise-disjoint collections of coordinate blocks. -/
@[expose] noncomputable def disjointFamilies (n : ℕ) : Finset (Finset (Block n)) := by
  classical
  exact Finset.univ.filter fun F : Finset (Block n) => (F : Set (Block n)).PairwiseDisjoint id

@[simp] theorem mem_disjointFamilies {n : ℕ} {F : Finset (Block n)} :
    F ∈ disjointFamilies n ↔ (F : Set (Block n)).PairwiseDisjoint id := by
  classical
  simp [disjointFamilies]

theorem empty_mem_disjointFamilies (n : ℕ) : (∅ : Finset (Block n)) ∈ disjointFamilies n := by
  classical
  simp [disjointFamilies]

theorem disjointFamilies_nonempty (n : ℕ) : (disjointFamilies n).Nonempty :=
  ⟨∅, empty_mem_disjointFamilies n⟩

/-- **Definition 11** (`BS(f, x)`): maximum sum of `|f(x) - f(x ⊕ B_i)|` over pairwise disjoint
blocks `B_i`. -/
@[expose] noncomputable def bsAt {n : ℕ} (f : BitString n → ℝ) (x : BitString n) : ℝ :=
  ((disjointFamilies n).image fun F => ∑ B ∈ F, |f x - f (flipBlock B x)|).max'
    (Finset.image_nonempty.mpr (disjointFamilies_nonempty n))

theorem bsAt_eq {n : ℕ} (f : BitString n → ℝ) (x : BitString n) :
    bsAt f x =
      ((disjointFamilies n).image fun F => ∑ B ∈ F, |f x - f (flipBlock B x)|).max'
        (Finset.image_nonempty.mpr (disjointFamilies_nonempty n)) :=
  rfl

theorem sum_abs_sub_le_bsAt {n : ℕ} (f : BitString n → ℝ) (x : BitString n)
    {F : Finset (Block n)} (hF : (F : Set (Block n)).PairwiseDisjoint id) :
    ∑ B ∈ F, |f x - f (flipBlock B x)| ≤ bsAt f x := by
  rw [bsAt_eq]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun F : Finset (Block n) => ∑ B ∈ F, |f x - f (flipBlock B x)|)
      (mem_disjointFamilies.mpr hF))

theorem bsAt_le_iff {n : ℕ} {f : BitString n → ℝ} {x : BitString n} {b : ℝ} :
    bsAt f x ≤ b ↔
      ∀ F : Finset (Block n), (F : Set (Block n)).PairwiseDisjoint id →
        ∑ B ∈ F, |f x - f (flipBlock B x)| ≤ b := by
  rw [bsAt, Finset.max'_le_iff]
  constructor
  · intro h F hF
    exact h _ (Finset.mem_image_of_mem _ (mem_disjointFamilies.mpr hF))
  · intro h _ hmem
    rcases Finset.mem_image.mp hmem with ⟨F, hF, rfl⟩
    exact h F (mem_disjointFamilies.mp hF)

/-- Global block sensitivity `BS(f) = max_x BS(f, x)`. -/
@[expose] noncomputable def bs {n : ℕ} (f : BitString n → ℝ) : ℝ :=
  measureMax (bsAt f)

theorem bs_le_iff {n : ℕ} {f : BitString n → ℝ} {b : ℝ} :
    bs f ≤ b ↔ ∀ x : BitString n, bsAt f x ≤ b :=
  measureMax_le_iff (bsAt f)

theorem bsAt_nonneg {n : ℕ} (f : BitString n → ℝ) (x : BitString n) : 0 ≤ bsAt f x := by
  unfold bsAt
  refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _
    (empty_mem_disjointFamilies n)))
  simp

theorem bs_nonneg {n : ℕ} (f : BitString n → ℝ) : 0 ≤ bs f :=
  (bsAt_nonneg f (fun _ => false)).trans (le_measureMax (bsAt f) _)

theorem bsAt_le_bs {n : ℕ} (f : BitString n → ℝ) (x : BitString n) : bsAt f x ≤ bs f :=
  le_measureMax (bsAt f) x

/-! ## Distributions, Smoothness, and Fractional Covers (Definitions 7, 8, 16, 17, 18) -/

/-- A probability distribution on `α` supported on a finset `S`. -/
@[expose] def IsProbDistOn {α : Type*} [Fintype α] (ν : α → ℝ) (S : Finset α) : Prop :=
  (∀ a, 0 ≤ ν a) ∧ (∑ a, ν a = 1) ∧ (∀ a ∉ S, ν a = 0)

/-- **Definition 16**: A distribution `ν` over `Block n` (equivalently `{0, 1}^n`) is
`p`-smooth if for every coordinate `i`, `Pr_{B ~ ν}[i ∈ B] ≤ p`. -/
@[expose] def IsSmoothOn {n : ℕ} (ν : Block n → ℝ) (p : ℝ) : Prop :=
  ∀ i : Fin n, (∑ B with i ∈ B, ν B) ≤ p

/-- A distribution `π` over `[n]` is a `p`-cover for `S` if for all `B ∈ S`,
`Pr_{i ~ π}[i ∈ B] ≥ p`. -/
@[expose] def IsCoverOn {n : ℕ} (π : Fin n → ℝ) (S : Finset (Block n)) (p : ℝ) : Prop :=
  ∀ B ∈ S, p ≤ ∑ i ∈ B, π i

/-- Identify `x : BitString n` with the block `{i | x i = true}`. -/
@[expose] def blockOfBitString {n : ℕ} (x : BitString n) : Block n :=
  Finset.univ.filter fun i => x i = true

/-- Identify `B : Block n` with its indicator `BitString n`. -/
@[expose] def bitStringOfBlock {n : ℕ} (B : Block n) : BitString n :=
  fun i => decide (i ∈ B)

@[simp] theorem mem_blockOfBitString {n : ℕ} {x : BitString n} {i : Fin n} :
    i ∈ blockOfBitString x ↔ x i = true := by
  simp [blockOfBitString]

@[simp] theorem bitStringOfBlock_apply {n : ℕ} (B : Block n) (i : Fin n) :
    bitStringOfBlock B i = decide (i ∈ B) := rfl

@[simp] theorem blockOfBitString_bitStringOfBlock {n : ℕ} (B : Block n) :
    blockOfBitString (bitStringOfBlock B) = B := by
  ext i
  simp

@[simp] theorem bitStringOfBlock_blockOfBitString {n : ℕ} (x : BitString n) :
    bitStringOfBlock (blockOfBitString x) = x := by
  funext i
  cases hx : x i <;> simp [hx]

/-- **Definition 17** (`p_smooth(S)`): infimum of `p ≥ 0` admitting a `p`-smooth probability
distribution supported on `S`. -/
@[expose] noncomputable def pSmooth {n : ℕ} (S : Finset (Block n)) : ℝ :=
  sInf {p : ℝ | 0 ≤ p ∧ ∃ ν : Block n → ℝ, IsProbDistOn ν S ∧ IsSmoothOn ν p}

/-- **Definition 18** (`p_cover(S)`): supremum of `p` admitting a distribution `π` over `[n]`
satisfying `∑ i ∈ B, π i ≥ p` for all `B ∈ S`. -/
@[expose] noncomputable def pCover {n : ℕ} (S : Finset (Block n)) : ℝ :=
  sSup {p : ℝ | ∃ π : Fin n → ℝ, IsProbDistOn π Finset.univ ∧ IsCoverOn π S p}

/-- **Definition 7** (`FBS_ε(f, x)`): fractional `ε`-block sensitivity at `x`
(`1 / pSmooth (sensBlocksEps f ε x)` when `sensBlocksEps f ε x` is nonempty, `0` otherwise). -/
@[expose] noncomputable def fbsEpsAt {n : ℕ} (f : BitString n → ℝ) (ε : ℝ)
    (x : BitString n) : ℝ := by
  classical
  exact if (sensBlocksEps f ε x).Nonempty then (pSmooth (sensBlocksEps f ε x))⁻¹ else 0

theorem fbsEpsAt_eq_of_nonempty {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} {x : BitString n}
    (hS : (sensBlocksEps f ε x).Nonempty) :
    fbsEpsAt f ε x = (pSmooth (sensBlocksEps f ε x))⁻¹ := by
  classical
  simp [fbsEpsAt, hS]

theorem fbsEpsAt_eq_zero {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} {x : BitString n}
    (hS : ¬(sensBlocksEps f ε x).Nonempty) :
    fbsEpsAt f ε x = 0 := by
  classical
  simp [fbsEpsAt, hS]

/-- Global `ε`-fractional block sensitivity `FBS_ε(f) = max_x FBS_ε(f, x)`. -/
@[expose] noncomputable def fbsEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) : ℝ :=
  measureMax (fbsEpsAt f ε)

theorem fbsEps_eq {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) :
    fbsEps f ε = measureMax (fbsEpsAt f ε) := rfl

theorem fbsEps_le_iff {n : ℕ} {f : BitString n → ℝ} {ε b : ℝ} :
    fbsEps f ε ≤ b ↔ ∀ x : BitString n, fbsEpsAt f ε x ≤ b :=
  measureMax_le_iff (fbsEpsAt f ε)

/-- **Definition 8** (`FC_ε(f, x)`): fractional `ε`-certificate complexity at `x`
(`1 / pCover (sensBlocksEps f ε x)` when `sensBlocksEps f ε x` is nonempty, `0` otherwise). -/
@[expose] noncomputable def fcEpsAt {n : ℕ} (f : BitString n → ℝ) (ε : ℝ)
    (x : BitString n) : ℝ := by
  classical
  exact if (sensBlocksEps f ε x).Nonempty then (pCover (sensBlocksEps f ε x))⁻¹ else 0

theorem fcEpsAt_eq_of_nonempty {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} {x : BitString n}
    (hS : (sensBlocksEps f ε x).Nonempty) :
    fcEpsAt f ε x = (pCover (sensBlocksEps f ε x))⁻¹ := by
  classical
  simp [fcEpsAt, hS]

theorem fcEpsAt_eq_zero {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} {x : BitString n}
    (hS : ¬(sensBlocksEps f ε x).Nonempty) :
    fcEpsAt f ε x = 0 := by
  classical
  simp [fcEpsAt, hS]

/-- Global `ε`-fractional certificate complexity `FC_ε(f) = max_x FC_ε(f, x)`. -/
@[expose] noncomputable def fcEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) : ℝ :=
  measureMax (fcEpsAt f ε)

theorem fcEps_eq {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) :
    fcEps f ε = measureMax (fcEpsAt f ε) := rfl

theorem fcEps_le_iff {n : ℕ} {f : BitString n → ℝ} {ε b : ℝ} :
    fcEps f ε ≤ b ↔ ∀ x : BitString n, fcEpsAt f ε x ≤ b :=
  measureMax_le_iff (fcEpsAt f ε)

theorem fbsEpsAt_le_fbsEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) (x : BitString n) :
    fbsEpsAt f ε x ≤ fbsEps f ε :=
  le_measureMax (fbsEpsAt f ε) x

theorem fcEpsAt_le_fcEps {n : ℕ} (f : BitString n → ℝ) (ε : ℝ) (x : BitString n) :
    fcEpsAt f ε x ≤ fcEps f ε :=
  le_measureMax (fcEpsAt f ε) x

/-! ## Euclidean and L_∞ Convex-Hull Distances & Small Block Sensitivity (Def 26) -/

/-- Embed `x : BitString n` into `Fin n → ℝ` via `0`/`1` bit values. -/
@[expose] noncomputable def bitVec {n : ℕ} (x : BitString n) : Fin n → ℝ :=
  fun i => bitVal ℝ (x i)

@[simp] theorem bitVec_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    bitVec x i = bitVal ℝ (x i) := rfl

/-- The squared `L_2` distance from `x` to the convex hull of `Y` in `ℝ^n`. -/
@[expose] noncomputable def l2DistSqConv {n : ℕ} (x : BitString n)
    (Y : Finset (BitString n)) : ℝ :=
  ⨅ y : convexHull ℝ (bitVec '' (Y : Set (BitString n))),
    ∑ i : Fin n, (bitVec x i - y.1 i) ^ 2

theorem l2DistSqConv_eq {n : ℕ} (x : BitString n) (Y : Finset (BitString n)) :
    l2DistSqConv x Y =
      ⨅ y : convexHull ℝ (bitVec '' (Y : Set (BitString n))),
        ∑ i : Fin n, (bitVec x i - y.1 i) ^ 2 := rfl

/-- The `L_2` distance `d_2(x, conv(Y))`. -/
@[expose] noncomputable def l2DistConv {n : ℕ} (x : BitString n)
    (Y : Finset (BitString n)) : ℝ :=
  Real.sqrt (l2DistSqConv x Y)

theorem l2DistConv_eq {n : ℕ} (x : BitString n) (Y : Finset (BitString n)) :
    l2DistConv x Y = Real.sqrt (l2DistSqConv x Y) := rfl

/-- The `L_∞` distance `d_∞(x, conv(Y))`. -/
@[expose] noncomputable def lInftyDistConv {n : ℕ} (x : BitString n)
    (Y : Finset (BitString n)) : ℝ :=
  ⨅ y : convexHull ℝ (bitVec '' (Y : Set (BitString n))), ‖bitVec x - y.1‖

/-- **Definition 26**: `x` is `(r, ε)`-sensitive for `f` if there exists a block `B` with
`#B ≤ r` such that `|f(x) - f(x ⊕ B)| ≥ ε`. -/
@[expose] def IsSmallSensitive {n : ℕ} (f : BitString n → ℝ) (r : ℝ) (ε : ℝ)
    (x : BitString n) : Prop :=
  ∃ B : Block n, (#B : ℝ) ≤ r ∧ ε ≤ |f x - f (flipBlock B x)|

/-- `x` is `(r, ε)`-insensitive if no block of size at most `r` is `ε`-sensitive at `x`. -/
@[expose] def IsSmallInsensitive {n : ℕ} (f : BitString n → ℝ) (r : ℝ) (ε : ℝ)
    (x : BitString n) : Prop :=
  ¬ IsSmallSensitive f r ε x

/-! ## Boolean Cube Variance, Conditioning, and Set Influence (Definition 36) -/

/-- Variance of `f : BitString n → ℝ` under the uniform distribution on `{0, 1}^n`. -/
@[expose] noncomputable def cubeVar {n : ℕ} (f : BitString n → ℝ) : ℝ :=
  𝔼 x : BitString n, (f x - 𝔼 y : BitString n, f y) ^ 2

theorem cubeVar_eq {n : ℕ} (f : BitString n → ℝ) :
    cubeVar f = 𝔼 x : BitString n, (f x - 𝔼 y : BitString n, f y) ^ 2 := rfl

/-- Subcube of inputs agreeing with `b` on coordinates in `B`. -/
@[expose] noncomputable def subcube {n : ℕ} (B : Finset (Fin n)) (b : BitString n) :
    Finset (BitString n) := by
  classical
  exact Finset.univ.filter fun x => ∀ i ∈ B, x i = b i

@[simp] theorem mem_subcube {n : ℕ} {B : Finset (Fin n)} {b x : BitString n} :
    x ∈ subcube B b ↔ ∀ i ∈ B, x i = b i := by
  classical
  simp [subcube]

theorem subcube_nonempty {n : ℕ} (B : Finset (Fin n)) (b : BitString n) :
    (subcube B b).Nonempty := by
  classical
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩

/-- Conditional variance `Var[f(x) | x_B = b]`. -/
@[expose] noncomputable def condVar {n : ℕ} (f : BitString n → ℝ) (B : Finset (Fin n))
    (b : BitString n) : ℝ :=
  let S := subcube B b
  let μ := 𝔼 x ∈ S, f x
  𝔼 x ∈ S, (f x - μ) ^ 2

theorem condVar_eq {n : ℕ} (f : BitString n → ℝ) (B : Finset (Fin n)) (b : BitString n) :
    condVar f B b = 𝔼 x ∈ subcube B b, (f x - 𝔼 y ∈ subcube B b, f y) ^ 2 := rfl

/-- **Definition 36** (`Inf_i[X]`): fraction of `x ∈ X` whose `i`-th bit flip lies outside `X`. -/
@[expose] noncomputable def infSet {n : ℕ} (X : Finset (BitString n)) (i : Fin n) : ℝ :=
  if X.Nonempty then
    (#(X.filter fun x => Function.update x i (!x i) ∉ X) : ℝ) / (#X : ℝ)
  else 0

theorem infSet_eq_of_nonempty {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty) (i : Fin n) :
    infSet X i = (#(X.filter fun x => Function.update x i (!x i) ∉ X) : ℝ) / (#X : ℝ) := by
  simp [infSet, hX]

theorem infSet_eq_zero {n : ℕ} {X : Finset (BitString n)} (hX : ¬X.Nonempty) (i : Fin n) :
    infSet X i = 0 := by
  simp [infSet, hX]

/-- **Definition 36** (`Inf_∞[X]`): maximum coordinate influence of a set `X ⊆ {0, 1}^n`. -/
@[expose] noncomputable def maxInfSet {n : ℕ} (X : Finset (BitString n)) : ℝ :=
  if h : 0 < n then
    have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    (Finset.univ.image (infSet X)).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  else 0

theorem infSet_le_maxInfSet {n : ℕ} (X : Finset (BitString n)) (i : Fin n) :
    infSet X i ≤ maxInfSet X := by
  have hn : 0 < n := Fin.pos i
  simp only [maxInfSet, hn, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (infSet X) (Finset.mem_univ i))

theorem maxInfSet_le_iff {n : ℕ} (hn : 0 < n) (X : Finset (BitString n)) {τ : ℝ} :
    maxInfSet X ≤ τ ↔ ∀ i : Fin n, infSet X i ≤ τ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [maxInfSet, hn, ↓reduceDIte, Finset.max'_le_iff]
  simp

/-! ## Open Conjectures (Conjectures 1, 32, 37) -/

/-- **Conjecture 1** (Aaronson–Ambainis conjecture): every bounded degree-`d` polynomial
`f : {0, 1}^n → [0, 1]` can be `ε`-approximated in `L_1` by a decision tree of depth
`poly(d, 1/ε)`. -/
@[expose] def AaronsonAmbainisConjecture : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ {n d : ℕ} (f : BitString n → ℝ),
    IsBoundedCube f → HasDegreeLe f d → ∀ {ε : ℝ}, 0 < ε →
      ∃ T : DecisionTree (Fin n) ℝ,
        (T.depth : ℝ) ≤ C * ((d : ℝ) + 1 / ε + 1) ^ K ∧
        (𝔼 x : BitString n, |f x - T.eval x|) ≤ ε

/-- **Conjecture 32** (Small-coalition formulation of the AA conjecture): for every bounded
degree-`d` polynomial `f` and `ε > 0`, there is a set `B` of size `poly(d, 1/ε)` and an assignment
`b` making `Var[f(x) | x_B = b] ≤ ε`. -/
@[expose] def SmallCoalitionConjecture : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ {n d : ℕ} (f : BitString n → ℝ),
    IsBoundedCube f → HasDegreeLe f d → ∀ {ε : ℝ}, 0 < ε →
      ∃ (B : Finset (Fin n)) (b : BitString n),
        (#B : ℝ) ≤ C * ((d : ℝ) + 1 / ε + 1) ^ K ∧ condVar f B b ≤ ε

/-- **Conjecture 37** (Talagrand's inequality for `L_∞`): if nonempty sets `X, Y ⊆ {0, 1}^n`
have all set influences at most `τ`, then some `x ∈ X` has `d_∞(x, conv(Y)) ≤ poly(τ)`. -/
@[expose] def TalagrandLInftyConjecture : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ {n : ℕ}, 0 < n →
    ∀ (X Y : Finset (BitString n)), X.Nonempty → Y.Nonempty →
      ∀ {τ : ℝ}, 0 < τ → (∀ i : Fin n, infSet X i ≤ τ) → (∀ i : Fin n, infSet Y i ≤ τ) →
        ∃ x ∈ X, lInftyDistConv x Y ≤ C * τ ^ (1 / (K : ℝ))

end Papers.lipics_itcs_2023_84
