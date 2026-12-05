module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v1),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.Defs
public import PaperLib.Dynamics.Circle.ThreeDistance
public import PaperLib.NumberTheory.Discrepancy.Sequence
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import Papers.arxiv_2312_11105.DiscrepancyCorr
import Papers.arxiv_2312_11105.GapObstruction
import Papers.arxiv_2312_11105.EquivCorr
import PaperLib.NumberTheory.Discrepancy.Rotation
import PaperLib.Dynamics.Circle.Ostrowski
import PaperLib.Dynamics.Circle.ConvergentError
import PaperLib.Dynamics.Circle.OstrowskiBirkhoff

/-!
# Functional Gap Obstructions and Kronecker Sequence Examples

Gap-obstruction corollaries for functional $(k, 1)$-Poissonian correlations, invariance of
circular gap sets under rigid circle rotations, and complete analysis of Kronecker sequences
$\{n \alpha\}$ (including badly approximable $\alpha$ and $\alpha = \frac{1}{5}\sqrt{2}$) from
Fiedler and Weiß, *"Weak Poissonian box correlations of higher order"* (`arXiv:2312.11105v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».not_hasPoissonianCorr_of_frequently_subset_hasAtMostCircleGaps`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianCorr_of_frequently_hasAtMostCircleGaps`:
  finite-gap obstructions to functional $(k, 1)$-Poissonian correlations (`k ≥ 2`).
* `Papers.«arxiv-2312.11105».sortedCircleGaps_eq_of_strictMono`,
  `Papers.«arxiv-2312.11105».sortedCircleGaps_fract_add`,
  `Papers.«arxiv-2312.11105».sortedDistIntGaps_fract_add`: partition-gap representation and
  invariance of gap sets under rigid circle rotations $x \mapsto \{x + c\}$.
* `Papers.«arxiv-2312.11105».kroneckerSeq`,
  `Papers.«arxiv-2312.11105».hasAtMostCircleGaps_kroneckerSeq_Icc`,
  `Papers.«arxiv-2312.11105».exists_seqExtremeDiscrepancy_kroneckerSeq_le`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_kroneckerSeq`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianBoxCorr_kroneckerSeq_one`: three-gap bounds,
  $O(\log N / N)$ discrepancy for badly approximable slopes, $(k, \beta)$-Poissonian box
  correlations ($0 < \beta < 1$), failure at $\beta = 1$, and $\alpha = \frac{1}{5}\sqrt{2}$.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v1`, Sections 1 and 3):
  - Line 563: `not_hasPoissonianCorr_of_frequently_subset_hasAtMostCircleGaps`,
    `not_hasPoissonianCorr_of_frequently_subset_hasAtMostDistIntGaps`,
    `not_hasPoissonianCorr_of_frequently_hasAtMostCircleGaps`,
    `not_hasPoissonianCorr_of_frequently_hasAtMostDistIntGaps`.
  - Line 179, Section 3 Kronecker example (lines 450–456), and Figure 1 (`kronecker.png`,
    lines 457–462): `kroneckerSeq`, `hasAtMostCircleGaps_kroneckerSeq_range`,
    `hasAtMostCircleGaps_kroneckerSeq_Icc`, `exists_seqExtremeDiscrepancy_kroneckerSeq_le`,
    `hasPoissonianBoxCorr_kroneckerSeq`, `not_hasPoissonianBoxCorr_kroneckerSeq_one`,
    `badlyApproximable_one_fifth_mul_sqrt_two`,
    `hasPoissonianBoxCorr_kroneckerSeq_one_fifth_mul_sqrt_two`,
    `not_hasPoissonianBoxCorr_kroneckerSeq_one_fifth_mul_sqrt_two_one`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

/-! ### 1. Gap-Obstruction Corollaries for Functional `(k, 1)`-Poissonian Correlations -/

/-- Positive-density subset finite-gap obstruction for functional `(k, 1)`-Poissonian
correlations with circular arc gap lengths (`k ≥ 2`). -/
theorem not_hasPoissonianCorr_of_frequently_subset_hasAtMostCircleGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ (N : ℕ) in Filter.atTop, ∃ S ⊆ Finset.Icc 1 N,
      γ * (N : ℝ) ≤ (S.card : ℝ) ∧ HasAtMostCircleGaps x S Z)
    {k : ℕ} (hk : 2 ≤ k) : ¬ HasPoissonianCorr x k 1 := fun hCorr ↦
  not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostCircleGaps x hx hgap hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 hCorr)

/-- Positive-density subset finite-gap obstruction for functional `(k, 1)`-Poissonian
correlations with nearest-integer gap lengths (`k ≥ 2`). -/
theorem not_hasPoissonianCorr_of_frequently_subset_hasAtMostDistIntGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ (N : ℕ) in Filter.atTop, ∃ S ⊆ Finset.Icc 1 N,
      γ * (N : ℝ) ≤ (S.card : ℝ) ∧ HasAtMostDistIntGaps x S Z)
    {k : ℕ} (hk : 2 ≤ k) : ¬ HasPoissonianCorr x k 1 := fun hCorr ↦
  not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostDistIntGaps x hx hgap hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 hCorr)

/-- Full-prefix finite-gap obstruction for functional `(k, 1)`-Poissonian correlations with
circular arc gap lengths (`k ≥ 2`). -/
theorem not_hasPoissonianCorr_of_frequently_hasAtMostCircleGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ᶠ N in Filter.atTop, HasAtMostCircleGaps x (Finset.Icc 1 N) Z)
    {k : ℕ} (hk : 2 ≤ k) : ¬ HasPoissonianCorr x k 1 := fun hCorr ↦
  not_hasPoissonianBoxCorr_of_frequently_hasAtMostCircleGaps x hx hgap hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 hCorr)

/-- Full-prefix finite-gap obstruction for functional `(k, 1)`-Poissonian correlations with
nearest-integer gap lengths (`k ≥ 2`). -/
theorem not_hasPoissonianCorr_of_frequently_hasAtMostDistIntGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ᶠ N in Filter.atTop, HasAtMostDistIntGaps x (Finset.Icc 1 N) Z)
    {k : ℕ} (hk : 2 ≤ k) : ¬ HasPoissonianCorr x k 1 := fun hCorr ↦
  not_hasPoissonianBoxCorr_of_frequently_hasAtMostDistIntGaps x hx hgap hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 hCorr)

/-! ### 2. Monotone Sorting Uniqueness and Rigid Circle Rotations -/

private lemma monotone_eq_of_card_fiber_eq {M : ℕ} {f₁ f₂ : Fin M → ℝ}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hcard : ∀ r : ℝ, (Finset.univ.filter fun i : Fin M ↦ f₁ i = r).card =
      (Finset.univ.filter fun i : Fin M ↦ f₂ i = r).card) : f₁ = f₂ := by
  classical
  have hle_card : ∀ r : ℝ, (Finset.univ.filter fun i : Fin M ↦ f₁ i ≤ r).card =
      (Finset.univ.filter fun i : Fin M ↦ f₂ i ≤ r).card := fun r ↦ by
    let V := (Finset.univ.image f₁ ∪ Finset.univ.image f₂).filter (· ≤ r)
    have hsum : ∀ f : Fin M → ℝ, (∀ i, f i ∈ Finset.univ.image f₁ ∪ Finset.univ.image f₂) →
        (Finset.univ.filter fun i : Fin M ↦ f i ≤ r).card =
          ∑ v ∈ V, (Finset.univ.filter fun i : Fin M ↦ f i = v).card := fun f hmem ↦ by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := V)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨hmem i, (Finset.mem_filter.mp hi).2⟩)]
      refine Finset.sum_congr rfl fun v hv ↦ congrArg Finset.card ?_
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hv).2, h⟩⟩
    rw [hsum f₁ (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      hsum f₂ (fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact Finset.sum_congr rfl fun v _ ↦ hcard v
  have hpoint : ∀ {g₁ g₂ : Fin M → ℝ}, Monotone g₁ → Monotone g₂ →
      (∀ r : ℝ, (Finset.univ.filter fun i : Fin M ↦ g₁ i ≤ r).card =
        (Finset.univ.filter fun i : Fin M ↦ g₂ i ≤ r).card) → ∀ j : Fin M, g₂ j ≤ g₁ j :=
    fun {g₁ g₂} hg₁ hg₂ hle j ↦ by
      by_contra hlt; push Not at hlt
      have h1 : (Finset.Iic j).card ≤ (Finset.univ.filter fun i : Fin M ↦ g₁ i ≤ g₁ j).card :=
        Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hg₁ (Finset.mem_Iic.mp hi)⟩
      have h2 : (Finset.univ.filter fun i : Fin M ↦ g₂ i ≤ g₁ j).card ≤ (Finset.Iio j).card :=
        Finset.card_le_card fun i hi ↦ Finset.mem_Iio.mpr <| by
          by_contra hge
          exact not_lt_of_ge (Finset.mem_filter.mp hi).2 (hlt.trans_le (hg₂ (not_lt.mp hge)))
      have hstrict : (Finset.Iio j).card < (Finset.Iic j).card :=
        Finset.card_lt_card ⟨fun i hi ↦ Finset.mem_Iic.mpr (Finset.mem_Iio.mp hi).le,
          fun h ↦ (Finset.mem_Iio.mp (h (Finset.mem_Iic.mpr le_rfl))).false⟩
      rw [hle (g₁ j)] at h1; omega
  ext j
  exact le_antisymm (hpoint hf₂ hf₁ (fun r ↦ (hle_card r).symm) j) (hpoint hf₁ hf₂ hle_card j)

private lemma card_filter_fin_cast {M N : ℕ} (hMN : N = M) (p : ℝ → Prop) [DecidablePred p]
    (g : Fin N → ℝ) :
    (Finset.univ.filter fun i : Fin M ↦ p (g (i.cast hMN.symm))).card =
      (Finset.univ.filter fun j : Fin N ↦ p (g j)).card :=
  Finset.card_bij (fun (i : Fin M) _ ↦ i.cast hMN.symm)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.cast_injective hMN.symm h)
    (fun j hj ↦ ⟨j.cast hMN, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)

private lemma sortedPoints_eq_of_monotone_count {x : ℕ → ℝ} {S : Finset ℕ} {M : ℕ}
    (hM : S.card = M) {f : Fin M → ℝ} (hf : Monotone f)
    (hcnt : ∀ r : ℝ, (Finset.univ.filter fun i : Fin M ↦ f i = r).card =
      (S.filter fun n ↦ x n = r).card) (j : Fin S.card) :
    sortedPoints x S j = f (j.cast hM) := by
  let g : Fin M → ℝ := fun i ↦ sortedPoints x S (i.cast hM.symm)
  have hg_mono : Monotone g := fun i₁ i₂ hi ↦ monotone_sortedPoints x S (Fin.le_def.mpr hi)
  have hg_eq : g = f := monotone_eq_of_card_fiber_eq hg_mono hf fun r ↦ by
    rw [hcnt r, ← count_sortedPoints_eq x S r]
    exact card_filter_fin_cast hM (· = r) (sortedPoints x S)
  exact congrFun hg_eq (j.cast hM)

private lemma sortedCircleGaps_eq_image_circlePartitionGap {x : ℕ → ℝ} {S : Finset ℕ} {M : ℕ}
    (hM : S.card = M + 1) {f : Fin (M + 1) → ℝ} (hf : Monotone f)
    (hcnt : ∀ r : ℝ, (Finset.univ.filter fun i : Fin (M + 1) ↦ f i = r).card =
      (S.filter fun n ↦ x n = r).card) :
    sortedCircleGaps x S = Finset.univ.image (Dynamics.circlePartitionGap f) := by
  have hne : S.card ≠ 0 := by omega
  rw [sortedCircleGaps_def, dite_eq_right hne]
  ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; refine ⟨j.cast hM, ?_⟩
    rw [Dynamics.circlePartitionGap_def]; split_ifs with h1 h2
    · rw [sortedPoints_eq_of_monotone_count hM hf hcnt ⟨j.val + 1, h2⟩,
        sortedPoints_eq_of_monotone_count hM hf hcnt j]; rfl
    · simp only [Fin.val_cast] at h1; omega
    · simp only [Fin.val_cast] at h1; omega
    · rw [sortedPoints_eq_of_monotone_count hM hf hcnt ⟨0, Nat.pos_of_ne_zero hne⟩,
        sortedPoints_eq_of_monotone_count hM hf hcnt j]; rfl
  · rintro ⟨i, rfl⟩; refine ⟨i.cast hM.symm, ?_⟩
    rw [Dynamics.circlePartitionGap_def]; split_ifs with h1 h2
    · rw [sortedPoints_eq_of_monotone_count hM hf hcnt ⟨(i.cast hM.symm).val + 1, h1⟩,
        sortedPoints_eq_of_monotone_count hM hf hcnt (i.cast hM.symm)]
      rw [show (⟨(i.cast hM.symm).val + 1, h1⟩ : Fin S.card).cast hM =
          ⟨i.val + 1, Nat.succ_lt_succ h2⟩ by ext; simp,
        show (i.cast hM.symm).cast hM = i by ext; simp]
    · simp only [Fin.val_cast] at h1; omega
    · simp only [Fin.val_cast] at h1; omega
    · rw [sortedPoints_eq_of_monotone_count hM hf hcnt ⟨0, Nat.pos_of_ne_zero hne⟩,
        sortedPoints_eq_of_monotone_count hM hf hcnt (i.cast hM.symm)]
      rw [show (i.cast hM.symm).cast hM = i by ext; simp]; rfl

/-- If `f : Fin (M + 1) → ℝ` is strictly monotone and enumerates values of `x` on a finset `S` of
cardinality `M + 1`, then `sortedCircleGaps x S` equals the image of
`Dynamics.circlePartitionGap f`. -/
theorem sortedCircleGaps_eq_of_strictMono {x : ℕ → ℝ} {S : Finset ℕ} {M : ℕ}
    (hM : S.card = M + 1) {f : Fin (M + 1) → ℝ} (hf : StrictMono f)
    (hmem : ∀ i : Fin (M + 1), ∃ n ∈ S, x n = f i) :
    sortedCircleGaps x S = Finset.univ.image (Dynamics.circlePartitionGap f) := by
  classical
  let e : Fin (M + 1) → ℕ := fun i ↦ Classical.choose (hmem i)
  have he_mem : ∀ i, e i ∈ S := fun i ↦ (Classical.choose_spec (hmem i)).1
  have he_val : ∀ i, x (e i) = f i := fun i ↦ (Classical.choose_spec (hmem i)).2
  have he_inj : Function.Injective e := fun i₁ i₂ h ↦
    hf.injective (by rw [← he_val i₁, ← he_val i₂, h])
  have himg : Finset.univ.image e = S := Finset.eq_of_subset_of_card_le
    (fun n hn ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn; exact he_mem i)
    (by rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin, hM])
  refine sortedCircleGaps_eq_image_circlePartitionGap hM hf.monotone fun r ↦ ?_
  rw [← himg]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e (Finset.mem_univ i),
      by rw [he_val]; exact (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ he_inj h)
    (fun n hn ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hn).1
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, by rw [← he_val]; exact (Finset.mem_filter.mp hn).2⟩, rfl⟩)

private lemma sortedCircleGaps_map_emb (x : ℕ → ℝ) (S : Finset ℕ) (e : ℕ ↪ ℕ) :
    sortedCircleGaps x (S.map e) = sortedCircleGaps (x ∘ e) S := by
  rcases eq_or_ne S.card 0 with h0 | hne
  · simp [sortedCircleGaps_def, h0, show (S.map e).card = 0 by rw [Finset.card_map, h0]]
  · let M : ℕ := S.card - 1
    have hM : S.card = M + 1 := by omega
    have hMe : (S.map e).card = M + 1 := by rw [Finset.card_map, hM]
    let f : Fin (M + 1) → ℝ := fun i ↦ sortedPoints (x ∘ e) S (i.cast hM.symm)
    have hf_mono : Monotone f :=
      fun i₁ i₂ hi ↦ monotone_sortedPoints (x ∘ e) S (Fin.le_def.mpr hi)
    have hcnt_S : ∀ r : ℝ, (Finset.univ.filter fun i : Fin (M + 1) ↦ f i = r).card =
        (S.filter fun n ↦ (x ∘ e) n = r).card := fun r ↦ by
      rw [← count_sortedPoints_eq (x ∘ e) S r]
      exact card_filter_fin_cast hM (· = r) (sortedPoints (x ∘ e) S)
    have hcnt_map : ∀ r : ℝ, (Finset.univ.filter fun i : Fin (M + 1) ↦ f i = r).card =
        ((S.map e).filter fun n ↦ x n = r).card := fun r ↦ by
      rw [hcnt_S r]
      exact Finset.card_bij (fun n _ ↦ e n)
        (fun n hn ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_map_of_mem e (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun m hm ↦ by
          obtain ⟨hmS, hxm⟩ := Finset.mem_filter.mp hm
          obtain ⟨n, hnS, rfl⟩ := Finset.mem_map.mp hmS
          exact ⟨n, Finset.mem_filter.mpr ⟨hnS, hxm⟩, rfl⟩)
    rw [sortedCircleGaps_eq_image_circlePartitionGap hMe hf_mono hcnt_map,
      sortedCircleGaps_eq_image_circlePartitionGap hM hf_mono hcnt_S]

private def rotPerm (M K : ℕ) (hK : K ≤ M + 1) : Equiv.Perm (Fin (M + 1)) where
  toFun j := ⟨if j.val < M + 1 - K then j.val + K else j.val - (M + 1 - K), by split_ifs <;> omega⟩
  invFun i := ⟨if i.val < K then i.val + (M + 1 - K) else i.val - K, by split_ifs <;> omega⟩
  left_inv j := by ext; dsimp only; split_ifs <;> omega
  right_inv i := by ext; dsimp only; split_ifs <;> omega

private lemma rotPerm_val {M K : ℕ} (hK : K ≤ M + 1) (j : Fin (M + 1)) :
    (rotPerm M K hK j).val = if j.val < M + 1 - K then j.val + K else j.val - (M + 1 - K) := rfl

private lemma rotPerm_gap_eq {M K : ℕ} (hK : K ≤ M + 1) {f : Fin (M + 1) → ℝ} {c₀ : ℝ}
    {g : Fin (M + 1) → ℝ}
    (hg : ∀ j : Fin (M + 1), g j = if j.val < M + 1 - K then f (rotPerm M K hK j) + c₀ - 1
      else f (rotPerm M K hK j) + c₀) (j : Fin (M + 1)) :
    Dynamics.circlePartitionGap g j = Dynamics.circlePartitionGap f (rotPerm M K hK j) := by
  let e := rotPerm M K hK
  let nxt : Fin (M + 1) → Fin (M + 1) :=
    fun i ↦ if hi : i.val < M then ⟨i.val + 1, Nat.succ_lt_succ hi⟩ else 0
  have hnxt_val : ∀ x : Fin (M + 1), (nxt x).val = if x.val < M then x.val + 1 else 0 :=
    fun x ↦ by dsimp only [nxt]; split_ifs <;> rfl
  have hgap : ∀ (h : Fin (M + 1) → ℝ) (i : Fin (M + 1)),
      Dynamics.circlePartitionGap h i = h (nxt i) - h i + if i.val < M then 0 else 1 := fun h i ↦ by
    rw [Dynamics.circlePartitionGap_def]; dsimp only [nxt]; split_ifs <;> ring
  have he_nxt : nxt (e j) = e (nxt j) := by
    have := j.isLt
    ext
    rw [hnxt_val, rotPerm_val, rotPerm_val, hnxt_val]
    split_ifs <;> omega
  change Dynamics.circlePartitionGap g j = Dynamics.circlePartitionGap f (e j)
  suffices h_ind : (if (nxt j).val < M + 1 - K then (-1 : ℝ) else 0) -
      (if j.val < M + 1 - K then (-1 : ℝ) else 0) + (if j.val < M then (0 : ℝ) else 1) =
      if (e j).val < M then 0 else 1 by
    have hg1 : g (nxt j) =
        f (e (nxt j)) + c₀ + if (nxt j).val < M + 1 - K then -1 else 0 := by
      rw [hg (nxt j)]; change (if _ then f (e (nxt j)) + c₀ - 1 else _) = _; split_ifs <;> ring
    have hg0 : g j = f (e j) + c₀ + if j.val < M + 1 - K then -1 else 0 := by
      rw [hg j]; change (if _ then f (e j) + c₀ - 1 else _) = _; split_ifs <;> ring
    rw [hgap g j, hgap f (e j), he_nxt, hg1, hg0]; linarith
  have := j.isLt
  rw [hnxt_val, rotPerm_val]
  split_ifs <;> first | omega | norm_num

/-- Rigid circle rotations `n ↦ Int.fract (x n + c)` preserve the set of circular arc gap lengths
of any finite point family in `[0, 1)`. -/
theorem sortedCircleGaps_fract_add (x : ℕ → ℝ) (S : Finset ℕ)
    (hx : ∀ n ∈ S, x n ∈ Set.Ico (0 : ℝ) 1) (c : ℝ) :
    sortedCircleGaps (fun n ↦ Int.fract (x n + c)) S = sortedCircleGaps x S := by
  classical
  rcases eq_or_ne S.card 0 with h0 | hne
  · simp [sortedCircleGaps_def, h0]
  let M : ℕ := S.card - 1
  have hM : S.card = M + 1 := by omega
  let c₀ : ℝ := Int.fract c
  have hc₀0 : 0 ≤ c₀ := Int.fract_nonneg c
  have hc₀1 : c₀ < 1 := Int.fract_lt_one c
  have hfract_eq : ∀ n ∈ S, Int.fract (x n + c) = Int.fract (x n + c₀) := fun n _ ↦ by
    have h := Int.fract_add_floor c
    rw [show x n + c = (x n + c₀) + (⌊c⌋ : ℝ) by dsimp [c₀]; linarith, Int.fract_add_intCast]
  let f : Fin (M + 1) → ℝ := fun i ↦ sortedPoints x S (i.cast hM.symm)
  have hf_mono : Monotone f := fun i₁ i₂ hi ↦ monotone_sortedPoints x S (Fin.le_def.mpr hi)
  have hf_mem : ∀ i : Fin (M + 1), f i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    obtain ⟨n, hn, hfn⟩ := sortedPoints_mem_image x (i.cast hM.symm)
    change sortedPoints x S (i.cast hM.symm) ∈ Set.Ico (0 : ℝ) 1; rw [hfn]; exact hx n hn
  have hf_cnt : ∀ r : ℝ, (Finset.univ.filter fun i : Fin (M + 1) ↦ f i = r).card =
      (S.filter fun n ↦ x n = r).card := fun r ↦ by
    rw [← count_sortedPoints_eq x S r]; exact card_filter_fin_cast hM (· = r) (sortedPoints x S)
  obtain ⟨K, hK_def⟩ :
      ∃ K : ℕ, K = (Finset.univ.filter fun i : Fin (M + 1) ↦ f i + c₀ < 1).card := ⟨_, rfl⟩
  have hK_le : K ≤ M + 1 := by
    rw [hK_def]
    exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  have hK_iff : ∀ i : Fin (M + 1), f i + c₀ < 1 ↔ i.val < K := fun i ↦ by
    rw [hK_def]; constructor
    · intro hi
      have hle := Finset.card_le_card (show Finset.Iic i ⊆
          Finset.univ.filter fun j : Fin (M + 1) ↦ f j + c₀ < 1 from fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith [hf_mono (Finset.mem_Iic.mp hj)]⟩)
      have hic : (Finset.Iic i).card = i.val + 1 := by simp
      omega
    · intro hi; by_contra hge; push Not at hge
      have hle := Finset.card_le_card
        (show (Finset.univ.filter fun j : Fin (M + 1) ↦ f j + c₀ < 1) ⊆ Finset.Iio i from
          fun j hj ↦ Finset.mem_Iio.mpr <| by
            by_contra hji; exact not_le_of_gt (Finset.mem_filter.mp hj).2
              (hge.trans (by linarith [hf_mono (not_lt.mp hji)])))
      have hiio : (Finset.Iio i).card = i.val := by simp
      omega
  clear hK_def
  let e := rotPerm M K hK_le
  let g : Fin (M + 1) → ℝ := fun j ↦ Int.fract (f (e j) + c₀)
  have hg_val : ∀ j : Fin (M + 1),
      g j = if j.val < M + 1 - K then f (e j) + c₀ - 1 else f (e j) + c₀ := fun j ↦ by
    dsimp only [g]; by_cases hj : j.val < M + 1 - K
    · have hnot : ¬ (e j).val < K := by
        dsimp [e]; rw [rotPerm_val]; simp only [hj, ↓reduceIte]; omega
      have hge1 : 1 ≤ f (e j) + c₀ := not_lt.mp (mt (hK_iff _).mp hnot)
      have hlt2 : f (e j) + c₀ < 2 := by linarith [(hf_mem (e j)).2]
      simp only [hj, ↓reduceIte]
      calc Int.fract (f (e j) + c₀)
          = Int.fract ((f (e j) + c₀ - 1) + (1 : ℤ)) := by congr 1; push_cast; ring
        _ = f (e j) + c₀ - 1 := by
            rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    · have hltK : (e j).val < K := by
        have := j.isLt; dsimp [e]; rw [rotPerm_val]; simp only [hj, ↓reduceIte]; omega
      simp only [hj, ↓reduceIte]
      exact Int.fract_eq_self.mpr ⟨by linarith [(hf_mem (e j)).1], (hK_iff _).mpr hltK⟩
  have hg_mono : Monotone g := fun j₁ j₂ hj ↦ by
    rw [hg_val j₁, hg_val j₂]; have hj_le : j₁.val ≤ j₂.val := Fin.le_def.mp hj
    split_ifs with h1 h2 h3
    · have hle : e j₁ ≤ e j₂ := Fin.le_def.mpr
        (by dsimp [e]; rw [rotPerm_val, rotPerm_val]; simp only [h1, h2, ↓reduceIte]; omega)
      linarith [hf_mono hle]
    · linarith [(hf_mem (e j₁)).2, (hf_mem (e j₂)).1]
    · omega
    · have hle : e j₁ ≤ e j₂ := Fin.le_def.mpr
        (by dsimp [e]; rw [rotPerm_val, rotPerm_val]; simp only [h1, h3, ↓reduceIte]; omega)
      linarith [hf_mono hle]
  have hg_cnt : ∀ r : ℝ, (Finset.univ.filter fun j : Fin (M + 1) ↦ g j = r).card =
      (S.filter fun n ↦ Int.fract (x n + c) = r).card := fun r ↦ by
    have he_card : (Finset.univ.filter fun j : Fin (M + 1) ↦ g j = r).card =
        (Finset.univ.filter fun i : Fin (M + 1) ↦ Int.fract (f i + c₀) = r).card :=
      Finset.card_bij (fun j _ ↦ e j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [g] using (Finset.mem_filter.mp hi).2⟩,
          e.apply_symm_apply i⟩)
    have hS_eq : (S.filter fun n ↦ Int.fract (x n + c) = r) =
        (S.filter fun n ↦ Int.fract (x n + c₀) = r) :=
      Finset.filter_congr fun n hn ↦ by rw [hfract_eq n hn]
    rw [he_card, hS_eq]
    let W := (Finset.univ.image f ∪ S.image x).filter fun v ↦ Int.fract (v + c₀) = r
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := W) (fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          (Finset.mem_filter.mp hi).2⟩),
      Finset.card_eq_sum_card_fiberwise (f := x) (t := W) (fun n hn ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hn).1),
          (Finset.mem_filter.mp hn).2⟩)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_eq := (Finset.mem_filter.mp hv).2
    have h1 : ((Finset.univ.filter fun i ↦ Int.fract (f i + c₀) = r).filter fun i ↦ f i = v) =
        Finset.univ.filter fun i ↦ f i = v := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv_eq, h⟩⟩
    have h2 : ((S.filter fun n ↦ Int.fract (x n + c₀) = r).filter fun n ↦ x n = v) =
        S.filter fun n ↦ x n = v := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hv_eq⟩, h.2⟩⟩
    rw [h1, h2, hf_cnt v]
  rw [sortedCircleGaps_eq_image_circlePartitionGap hM hg_mono hg_cnt,
    sortedCircleGaps_eq_image_circlePartitionGap hM hf_mono hf_cnt]
  ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hr⟩ ↦ ⟨e j, by rwa [← rotPerm_gap_eq hK_le hg_val j]⟩,
    fun ⟨i, hr⟩ ↦ ⟨e.symm i, by rw [rotPerm_gap_eq hK_le hg_val, e.apply_symm_apply, hr]⟩⟩

/-- Rigid circle rotations `n ↦ Int.fract (x n + c)` preserve the set of nearest-integer gap
lengths of any finite point family in `[0, 1)`. -/
theorem sortedDistIntGaps_fract_add (x : ℕ → ℝ) (S : Finset ℕ)
    (hx : ∀ n ∈ S, x n ∈ Set.Ico (0 : ℝ) 1) (c : ℝ) :
    sortedDistIntGaps (fun n ↦ Int.fract (x n + c)) S = sortedDistIntGaps x S := by
  rw [sortedDistIntGaps_eq_image_distInt, sortedDistIntGaps_eq_image_distInt,
    sortedCircleGaps_fract_add x S hx c]

private lemma card_sortedCircleGaps_le_card_image_add_one (x : ℕ → ℝ) (S : Finset ℕ) :
    (sortedCircleGaps x S).card ≤ (S.image x).card + 1 := by
  classical
  rcases eq_or_ne S.card 0 with h0 | hne
  · simp [sortedCircleGaps_def, h0]
  let y : Fin S.card → ℝ := sortedPoints x S
  have hy_mono : Monotone y := monotone_sortedPoints x S
  have hy_mem : ∀ j : Fin S.card, y j ∈ S.image x := fun j ↦ by
    obtain ⟨n, hn, hyn⟩ := sortedPoints_mem_image x j; exact Finset.mem_image.mpr ⟨n, hn, hyn.symm⟩
  let gfn : Fin S.card → ℝ := fun j ↦
    if hj : j.val + 1 < S.card then y ⟨j.val + 1, hj⟩ - y j
    else 1 + y ⟨0, Nat.pos_of_ne_zero hne⟩ - y j
  have hlast_ex : ∀ v ∈ S.image x, ∃ j : Fin S.card, y j = v ∧
      ∀ k : Fin S.card, y k = v → k ≤ j := fun v hv ↦ by
    obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hv
    have hnonempty : (Finset.univ.filter fun j : Fin S.card ↦ y j = x n₀).Nonempty := by
      rw [← Finset.card_pos, count_sortedPoints_eq]
      exact Finset.card_pos.mpr ⟨n₀, Finset.mem_filter.mpr ⟨hn₀, rfl⟩⟩
    exact ⟨(Finset.univ.filter fun j : Fin S.card ↦ y j = x n₀).max' hnonempty,
      (Finset.mem_filter.mp (Finset.max'_mem _ hnonempty)).2,
      fun k hk ↦ Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
  let lastIdx : ℝ → Fin S.card := fun v ↦
    if hv : v ∈ S.image x then Classical.choose (hlast_ex v hv) else ⟨0, Nat.pos_of_ne_zero hne⟩
  have hsub : sortedCircleGaps x S ⊆ insert (0 : ℝ) ((S.image x).image (gfn ∘ lastIdx)) := by
    intro g hg; rw [sortedCircleGaps_def, dite_eq_right hne, Finset.mem_image] at hg
    obtain ⟨j, _, rfl⟩ := hg; change gfn j ∈ _
    have hjv : y j ∈ S.image x := hy_mem j
    have hspec := Classical.choose_spec (hlast_ex (y j) hjv)
    by_cases hjeq : j = lastIdx (y j)
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y j, hjv, ?_⟩)
      dsimp only [Function.comp_apply]; rw [← hjeq]
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      have hjle : j ≤ lastIdx (y j) := by
        dsimp [lastIdx]; rw [dite_eq_left hjv]; exact hspec.2 j rfl
      have hjlt : j.val < (lastIdx (y j)).val :=
        lt_of_le_of_ne (Fin.le_def.mp hjle) (fun h ↦ hjeq (Fin.ext h))
      have hj1 : j.val + 1 < S.card := Nat.lt_of_le_of_lt hjlt (lastIdx (y j)).isLt
      have hylast : y (lastIdx (y j)) = y j := by
        dsimp [lastIdx]; rw [dite_eq_left hjv]; exact hspec.1
      have hy1 : y j ≤ y ⟨j.val + 1, hj1⟩ := hy_mono (Fin.le_def.mpr (Nat.le_succ j.val))
      have hy2 : y ⟨j.val + 1, hj1⟩ ≤ y (lastIdx (y j)) := hy_mono (Fin.le_def.mpr hjlt)
      dsimp only [gfn]; rw [dite_eq_left hj1]; linarith
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

/-! ### 3. Kronecker Sequences, Three-Gap Bounds, and Badly Approximable Discrepancy -/

/-- The Kronecker sequence `x_n = {n * α}` in `[0, 1)`. -/
noncomputable def kroneckerSeq (α : ℝ) (n : ℕ) : ℝ := Int.fract ((n : ℝ) * α)

/-- Unapplied definitional unfolding of `kroneckerSeq`. -/
theorem kroneckerSeq_def (α : ℝ) : kroneckerSeq α = fun (n : ℕ) ↦ Int.fract ((n : ℝ) * α) := by
  unfold kroneckerSeq; rfl

/-- Pointwise evaluation of `kroneckerSeq`. -/
@[simp, grind =]
theorem kroneckerSeq_apply (α : ℝ) (n : ℕ) : kroneckerSeq α n = Int.fract ((n : ℝ) * α) := by
  unfold kroneckerSeq; rfl

/-- Initial value `kroneckerSeq α 0 = 0`. -/
theorem kroneckerSeq_zero (α : ℝ) : kroneckerSeq α 0 = 0 := by simp

/-- One-step rotation recurrence `kroneckerSeq α (n + 1) = Int.fract (kroneckerSeq α n + α)`. -/
theorem kroneckerSeq_succ (α : ℝ) (n : ℕ) :
    kroneckerSeq α (n + 1) = Int.fract (kroneckerSeq α n + α) := by
  rw [kroneckerSeq_apply, kroneckerSeq_apply]
  have h := Int.fract_add_floor ((n : ℝ) * α)
  rw [show ((n + 1 : ℕ) : ℝ) * α = (Int.fract ((n : ℝ) * α) + α) + (⌊(n : ℝ) * α⌋ : ℝ) by
    push_cast; linarith, Int.fract_add_intCast]

/-- Every term of `kroneckerSeq α` lies in `[0, 1)`. -/
theorem kroneckerSeq_mem_Ico (α : ℝ) (n : ℕ) : kroneckerSeq α n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Every term of `kroneckerSeq α` lies in `[0, 1]`. -/
theorem kroneckerSeq_mem_Icc (α : ℝ) (n : ℕ) : kroneckerSeq α n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- When `α` is irrational, `kroneckerSeq α` is injective on `ℕ`. -/
theorem injective_kroneckerSeq {α : ℝ} (hα : Irrational α) :
    Function.Injective (kroneckerSeq α) := fun n₁ n₂ h ↦ by
  have hinj := Dynamics.injective_fractOrbitPt hα (max n₁ n₂)
  have heq : Dynamics.fractOrbitPt α (max n₁ n₂) ⟨n₁, Nat.lt_succ_of_le (le_max_left _ _)⟩ =
      Dynamics.fractOrbitPt α (max n₁ n₂) ⟨n₂, Nat.lt_succ_of_le (le_max_right _ _)⟩ := by
    simpa [Dynamics.fractOrbitPt_def, kroneckerSeq_apply] using h
  exact congrArg Fin.val (hinj heq)

/-- For every `α : ℝ` and `n : ℕ`, the circular gap set of `kroneckerSeq α` on `{1, ..., n + 1}`
equals its circular gap set on `{0, ..., n}`. -/
theorem sortedCircleGaps_kroneckerSeq_Icc_eq_range (α : ℝ) (n : ℕ) :
    sortedCircleGaps (kroneckerSeq α) (Finset.Icc 1 (n + 1)) =
      sortedCircleGaps (kroneckerSeq α) (Finset.range (n + 1)) := by
  let emb : ℕ ↪ ℕ := ⟨(· + 1), add_left_injective 1⟩
  have hmap : Finset.Icc 1 (n + 1) = (Finset.range (n + 1)).map emb := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
  rw [hmap, sortedCircleGaps_map_emb,
    show (kroneckerSeq α ∘ emb) = fun k ↦ Int.fract (kroneckerSeq α k + α) from
      funext (kroneckerSeq_succ α)]
  exact sortedCircleGaps_fract_add (kroneckerSeq α) (Finset.range (n + 1))
    (fun k _ ↦ kroneckerSeq_mem_Ico α k) α

/-- For every `α : ℝ` and `n : ℕ`, the nearest-integer gap set of `kroneckerSeq α` on
`{1, ..., n + 1}` equals its nearest-integer gap set on `{0, ..., n}`. -/
theorem sortedDistIntGaps_kroneckerSeq_Icc_eq_range (α : ℝ) (n : ℕ) :
    sortedDistIntGaps (kroneckerSeq α) (Finset.Icc 1 (n + 1)) =
      sortedDistIntGaps (kroneckerSeq α) (Finset.range (n + 1)) := by
  rw [sortedDistIntGaps_eq_image_distInt, sortedDistIntGaps_eq_image_distInt,
    sortedCircleGaps_kroneckerSeq_Icc_eq_range]

/-- Three-gap bound on `{0, ..., n}` (`Finset.range (n + 1)`) for circular arc gap lengths of
an irrational Kronecker sequence. -/
theorem hasAtMostCircleGaps_kroneckerSeq_range {α : ℝ} (hα : Irrational α) (n : ℕ) :
    HasAtMostCircleGaps (kroneckerSeq α) (Finset.range (n + 1)) 3 := by
  rw [hasAtMostCircleGaps_def]
  have hmem : ∀ i : Fin (n + 1), ∃ k ∈ Finset.range (n + 1),
      kroneckerSeq α k = Dynamics.sortedOrbitPt hα n i := fun i ↦ by
    let σ := Dynamics.sortPerm (Dynamics.fractOrbitPt α n) (Dynamics.injective_fractOrbitPt hα n)
    exact ⟨(σ i).val, Finset.mem_range.mpr (σ i).isLt, by
      rw [Dynamics.sortedOrbitPt_def, ← Dynamics.apply_sortPerm, Dynamics.fractOrbitPt_def,
        kroneckerSeq_apply]⟩
  rw [sortedCircleGaps_eq_of_strictMono (Finset.card_range (n + 1))
      (Dynamics.strictMono_sortedOrbitPt hα n) hmem,
    Finset.image_congr fun i _ ↦ (Dynamics.orbitPartitionGap_def hα n i).symm]
  cases n with
  | zero => exact Finset.card_image_le.trans (by simp)
  | succ m =>
    have hrep := Dynamics.isOstrowskiRep_ostrowskiLevel hα (Nat.succ_pos m)
    let T : Finset ℝ :=
      {Dynamics.threeDistGapOne α (Dynamics.ostrowskiLevel α (m + 1)),
       Dynamics.threeDistGapTwo α (Dynamics.ostrowskiLevel α (m + 1))
         (Dynamics.ostrowskiMul α (m + 1)),
       Dynamics.threeDistGapThree α (Dynamics.ostrowskiLevel α (m + 1))
         (Dynamics.ostrowskiMul α (m + 1))}
    have hsub : Finset.univ.image (Dynamics.orbitPartitionGap hα (m + 1)) ⊆ T := fun g hg ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      simpa [T] using Dynamics.orbitPartitionGap_mem_threeDist hα hrep i
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))

/-- Three-gap bound on `{0, ..., n}` (`Finset.range (n + 1)`) for nearest-integer gap lengths
of an irrational Kronecker sequence. -/
theorem hasAtMostDistIntGaps_kroneckerSeq_range {α : ℝ} (hα : Irrational α) (n : ℕ) :
    HasAtMostDistIntGaps (kroneckerSeq α) (Finset.range (n + 1)) 3 :=
  (card_sortedDistIntGaps_le_card_sortedCircleGaps _ _).trans
    (hasAtMostCircleGaps_kroneckerSeq_range hα n)

/-- Three-gap bound on `{1, ..., N}` (`Finset.Icc 1 N`) for circular arc gap lengths of an
irrational Kronecker sequence. -/
theorem hasAtMostCircleGaps_kroneckerSeq_Icc {α : ℝ} (hα : Irrational α) (N : ℕ) :
    HasAtMostCircleGaps (kroneckerSeq α) (Finset.Icc 1 N) 3 := by
  cases N with
  | zero => simp [hasAtMostCircleGaps_def, sortedCircleGaps_def]
  | succ n =>
    rw [hasAtMostCircleGaps_def, sortedCircleGaps_kroneckerSeq_Icc_eq_range]
    exact hasAtMostCircleGaps_kroneckerSeq_range hα n

/-- Three-gap bound on `{1, ..., N}` (`Finset.Icc 1 N`) for nearest-integer gap lengths of an
irrational Kronecker sequence. -/
theorem hasAtMostDistIntGaps_kroneckerSeq_Icc {α : ℝ} (hα : Irrational α) (N : ℕ) :
    HasAtMostDistIntGaps (kroneckerSeq α) (Finset.Icc 1 N) 3 :=
  (card_sortedDistIntGaps_le_card_sortedCircleGaps _ _).trans
    (hasAtMostCircleGaps_kroneckerSeq_Icc hα N)

/-- For every `α : ℝ`, there exists `Z : ℕ` bounding the number of circular arc gaps of
`kroneckerSeq α` on every prefix `{1, ..., N}` (`Z = 3` for irrational `α`, and `Z = q + 1` for
rational `α = p / q`). -/
theorem exists_hasAtMostCircleGaps_kroneckerSeq_Icc (α : ℝ) :
    ∃ Z : ℕ, ∀ N : ℕ, HasAtMostCircleGaps (kroneckerSeq α) (Finset.Icc 1 N) Z := by
  by_cases hα : Irrational α
  · exact ⟨3, hasAtMostCircleGaps_kroneckerSeq_Icc hα⟩
  · rw [Irrational, not_not] at hα; obtain ⟨r, rfl⟩ := hα
    refine ⟨r.den + 1, fun N ↦ (card_sortedCircleGaps_le_card_image_add_one _ _).trans
      (Nat.add_le_add_right ?_ 1)⟩
    have hsub : (Finset.Icc 1 N).image (kroneckerSeq (r : ℝ)) ⊆
        (Finset.range r.den).image (kroneckerSeq (r : ℝ)) := fun y hy ↦ by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨n % r.den, Finset.mem_range.mpr (Nat.mod_lt n r.pos), ?_⟩
      simp only [kroneckerSeq_apply]
      let q : ℕ := n / r.den
      let rem : ℕ := n % r.den
      have hdiv : n = r.den * q + rem := (Nat.div_add_mod n r.den).symm
      have hnum : (n : ℝ) * (r : ℝ) = (rem : ℝ) * (r : ℝ) + ((q : ℤ) * r.num : ℤ) := by
        have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        rw [hdiv, Rat.cast_def]
        push_cast
        field_simp [hden]
        ring
      rw [hnum, Int.fract_add_intCast]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- No irrational Kronecker sequence has `(k, 1)`-Poissonian box correlations (`k ≥ 2`). -/
theorem not_hasPoissonianBoxCorr_kroneckerSeq_one_of_irrational {α : ℝ} (hα : Irrational α)
    {k : ℕ} (hk : 2 ≤ k) : ¬ HasPoissonianBoxCorr (kroneckerSeq α) k 1 :=
  not_hasPoissonianBoxCorr_of_frequently_hasAtMostCircleGaps (kroneckerSeq α)
    (kroneckerSeq_mem_Ico α)
    ⟨3, (Filter.Eventually.of_forall (hasAtMostCircleGaps_kroneckerSeq_Icc hα)).frequently⟩ hk

/-- No Kronecker sequence (for rational or irrational slope `α : ℝ`) has `(k, 1)`-Poissonian box
correlations (`k ≥ 2`). -/
theorem not_hasPoissonianBoxCorr_kroneckerSeq_one (α : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianBoxCorr (kroneckerSeq α) k 1 := by
  obtain ⟨Z, hZ⟩ := exists_hasAtMostCircleGaps_kroneckerSeq_Icc α
  exact not_hasPoissonianBoxCorr_of_frequently_hasAtMostCircleGaps (kroneckerSeq α)
    (kroneckerSeq_mem_Ico α) ⟨Z, (Filter.Eventually.of_forall hZ).frequently⟩ hk

/-- No irrational Kronecker sequence has functional `(k, 1)`-Poissonian correlations (`k ≥ 2`). -/
theorem not_hasPoissonianCorr_kroneckerSeq_one_of_irrational {α : ℝ} (hα : Irrational α)
    {k : ℕ} (hk : 2 ≤ k) : ¬ HasPoissonianCorr (kroneckerSeq α) k 1 := fun h ↦
  not_hasPoissonianBoxCorr_kroneckerSeq_one_of_irrational hα hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr _ hk 1 h)

/-- No Kronecker sequence (for any `α : ℝ`) has functional `(k, 1)`-Poissonian correlations
(`k ≥ 2`). -/
theorem not_hasPoissonianCorr_kroneckerSeq_one (α : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianCorr (kroneckerSeq α) k 1 := fun h ↦
  not_hasPoissonianBoxCorr_kroneckerSeq_one α hk
    (hasPoissonianBoxCorr_of_hasPoissonianCorr _ hk 1 h)

/-- No irrational Kronecker sequence has classical Poissonian pair correlations. -/
theorem not_hasPoissonianPairCorr_kroneckerSeq_of_irrational {α : ℝ} (hα : Irrational α) :
    ¬ HasPoissonianPairCorr (kroneckerSeq α) :=
  not_hasPoissonianBoxCorr_kroneckerSeq_one_of_irrational hα le_rfl

/-- No Kronecker sequence (for any `α : ℝ`) has classical Poissonian pair correlations. -/
theorem not_hasPoissonianPairCorr_kroneckerSeq (α : ℝ) :
    ¬ HasPoissonianPairCorr (kroneckerSeq α) :=
  not_hasPoissonianBoxCorr_kroneckerSeq_one α le_rfl

private lemma abs_card_Ico_add_le (f : ℕ → ℝ) (M L₁ L₂ : ℕ) {a d E₁ E₂ : ℝ}
    (h₁ : |(((Finset.Ico M (M + L₁)).filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) -
        (L₁ : ℝ) * (d - a)| ≤ E₁)
    (h₂ : |(((Finset.Ico (M + L₁) (M + L₁ + L₂)).filter fun n ↦
        a ≤ f n ∧ f n < d).card : ℝ) - (L₂ : ℝ) * (d - a)| ≤ E₂) :
    |(((Finset.Ico M (M + (L₁ + L₂))).filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) -
        ((L₁ + L₂ : ℕ) : ℝ) * (d - a)| ≤ E₁ + E₂ := by
  classical
  let A₁ := Finset.Ico M (M + L₁)
  let A₂ := Finset.Ico (M + L₁) (M + L₁ + L₂)
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
    have := (Finset.mem_Ico.mp hn1).2; have := (Finset.mem_Ico.mp hn2).1; omega
  have hunion : Finset.Ico M (M + (L₁ + L₂)) = A₁ ∪ A₂ := by
    ext n; simp only [A₁, A₂, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Nat.cast_add]
  have hsplit : (((A₁.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) +
        ((A₂.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ)) - ((L₁ + L₂ : ℕ) : ℝ) * (d - a) =
      (((A₁.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) - (L₁ : ℝ) * (d - a)) +
        (((A₂.filter fun n ↦ a ≤ f n ∧ f n < d).card : ℝ) - (L₂ : ℝ) * (d - a)) := by
    push_cast; ring
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private lemma abs_card_Icc_add_le (f : ℕ → ℝ) (M L₁ L₂ : ℕ) {a b E₁ E₂ : ℝ}
    (h₁ : |(((Finset.Icc (M + 1) (M + L₁)).filter fun n ↦ a ≤ f n ∧ f n < b).card : ℝ) -
        (L₁ : ℝ) * (b - a)| ≤ E₁)
    (h₂ : |(((Finset.Icc (M + L₁ + 1) (M + L₁ + L₂)).filter fun n ↦
        a ≤ f n ∧ f n < b).card : ℝ) - (L₂ : ℝ) * (b - a)| ≤ E₂) :
    |(((Finset.Icc (M + 1) (M + (L₁ + L₂))).filter fun n ↦ a ≤ f n ∧ f n < b).card : ℝ) -
        ((L₁ + L₂ : ℕ) : ℝ) * (b - a)| ≤ E₁ + E₂ := by
  have hIcc : ∀ u v : ℕ, Finset.Icc (u + 1) (u + v) = Finset.Ico (u + 1) (u + 1 + v) := fun u v ↦ by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc M L₁] at h₁; rw [hIcc (M + L₁) L₂, show M + L₁ + 1 = M + 1 + L₁ by omega] at h₂
  rw [hIcc M (L₁ + L₂)]; exact abs_card_Ico_add_le f (M + 1) L₁ L₂ h₁ h₂

private lemma abs_card_Icc_shift_convDen_le {α : ℝ} (hα : Irrational α) (M ℓ : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(((Finset.Icc (M + 1) (M + Dynamics.convDen α ℓ)).filter fun n ↦
        a ≤ kroneckerSeq α n ∧ kroneckerSeq α n < b).card : ℝ) -
      (Dynamics.convDen α ℓ : ℝ) * (b - a)| ≤ 8 := by
  classical
  let q := Dynamics.convDen α ℓ
  have hq1 : 1 ≤ q := Dynamics.one_le_convDen hα ℓ
  have hunshift : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      |(((Finset.Icc 1 q).filter fun j ↦
          u ≤ kroneckerSeq α j ∧ kroneckerSeq α j < v).card : ℝ) -
        (q : ℝ) * (v - u)| ≤ 4 := fun {u v} hu huv hv ↦ by
    have h1 := abs_card_filter_Ico_sub_le_seqExtremeDiscrepancy (kroneckerSeq α) hq1 hu huv hv
    have h2 := NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_mul_convDen_le hα ℓ
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hqpos.le).trans_eq (mul_div_cancel₀ 4 hqpos.ne'))
  let c : ℝ := kroneckerSeq α M
  obtain ⟨hc0, hc1⟩ := kroneckerSeq_mem_Ico α M
  have hshift_val : ∀ j : ℕ, kroneckerSeq α (M + j) = Int.fract (kroneckerSeq α j + c) := fun j ↦ by
    have hM := Int.fract_add_floor ((M : ℝ) * α)
    have hj := Int.fract_add_floor ((j : ℝ) * α)
    dsimp [c, kroneckerSeq]
    rw [show ((M + j : ℕ) : ℝ) * α = (Int.fract ((j : ℝ) * α) + Int.fract ((M : ℝ) * α)) +
        (⌊(M : ℝ) * α⌋ + ⌊(j : ℝ) * α⌋ : ℤ) by push_cast; linarith, Int.fract_add_intCast]
  let emb : ℕ ↪ ℕ := ⟨(M + ·), add_right_injective M⟩
  have hIcc_map : Finset.Icc (M + 1) (M + q) = (Finset.Icc 1 q).map emb := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - M, ⟨by omega, by omega⟩, by omega⟩,
      by rintro ⟨j, ⟨h1, h2⟩, rfl⟩; omega⟩
  have hcongr : ((Finset.Icc 1 q).filter ((fun n ↦ a ≤ kroneckerSeq α n ∧ kroneckerSeq α n < b) ∘
        emb)) = ((Finset.Icc 1 q).filter fun j ↦
      a ≤ Int.fract (kroneckerSeq α j + c) ∧ Int.fract (kroneckerSeq α j + c) < b) :=
    Finset.filter_congr fun j _ ↦ by dsimp [emb]; rw [hshift_val j]
  rw [hIcc_map, Finset.filter_map, Finset.card_map, hcongr]
  have hfract_split : ∀ y : ℝ, 0 ≤ y → y < 1 →
      Int.fract (y + c) = if y + c < 1 then y + c else y + c - 1 := fun y hy0 hy1 ↦ by
    split_ifs with hlt
    · exact Int.fract_eq_self.mpr ⟨by linarith, hlt⟩
    · calc Int.fract (y + c) = Int.fract ((y + c - 1) + (1 : ℤ)) := by congr 1; push_cast; ring
        _ = y + c - 1 := by
            rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  by_cases hca : c ≤ a
  · have hfilt : ((Finset.Icc 1 q).filter fun j ↦
        a ≤ Int.fract (kroneckerSeq α j + c) ∧ Int.fract (kroneckerSeq α j + c) < b) =
        ((Finset.Icc 1 q).filter fun j ↦
          a - c ≤ kroneckerSeq α j ∧ kroneckerSeq α j < b - c) :=
      Finset.filter_congr fun j _ ↦ by
        obtain ⟨hy0, hy1⟩ := kroneckerSeq_mem_Ico α j
        rw [hfract_split _ hy0 hy1]
        split_ifs with hlt <;> constructor <;> intro h <;> constructor <;> linarith
    rw [hfilt, show b - a = (b - c) - (a - c) by ring]
    exact (hunshift (by linarith) (by linarith) (by linarith)).trans (by norm_num)
  · by_cases hbc : b ≤ c
    · have hfilt : ((Finset.Icc 1 q).filter fun j ↦
          a ≤ Int.fract (kroneckerSeq α j + c) ∧ Int.fract (kroneckerSeq α j + c) < b) =
          ((Finset.Icc 1 q).filter fun j ↦
            a + 1 - c ≤ kroneckerSeq α j ∧ kroneckerSeq α j < b + 1 - c) :=
        Finset.filter_congr fun j _ ↦ by
          obtain ⟨hy0, hy1⟩ := kroneckerSeq_mem_Ico α j
          rw [hfract_split _ hy0 hy1]
          split_ifs with hlt <;> constructor <;> intro h <;> constructor <;> linarith
      rw [hfilt, show b - a = (b + 1 - c) - (a + 1 - c) by ring]
      exact (hunshift (by linarith) (by linarith) (by linarith)).trans (by norm_num)
    · let S₁ := (Finset.Icc 1 q).filter fun j ↦ 0 ≤ kroneckerSeq α j ∧ kroneckerSeq α j < b - c
      let S₂ := (Finset.Icc 1 q).filter fun j ↦
        a + 1 - c ≤ kroneckerSeq α j ∧ kroneckerSeq α j < 1
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        linarith [(Finset.mem_filter.mp hj1).2.2, (Finset.mem_filter.mp hj2).2.1]
      have hunion : ((Finset.Icc 1 q).filter fun j ↦
          a ≤ Int.fract (kroneckerSeq α j + c) ∧ Int.fract (kroneckerSeq α j + c) < b) =
          S₁ ∪ S₂ := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        obtain ⟨hy0, hy1⟩ := kroneckerSeq_mem_Ico α j
        rw [hfract_split _ hy0 hy1]; split_ifs with hlt
        · exact ⟨fun ⟨hjI, _, h2⟩ ↦ Or.inl ⟨hjI, hy0, by linarith⟩,
            fun h ↦ h.elim (fun ⟨hjI, _, h2⟩ ↦ ⟨hjI, by linarith, by linarith⟩)
              (fun ⟨_, h1, _⟩ ↦ by exfalso; linarith)⟩
        · exact ⟨fun ⟨hjI, h1, _⟩ ↦ Or.inr ⟨hjI, by linarith, hy1⟩,
            fun h ↦ h.elim (fun ⟨_, _, h2⟩ ↦ by exfalso; linarith)
              (fun ⟨hjI, h1, _⟩ ↦ ⟨hjI, by linarith, by linarith⟩)⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
        show ((S₁.card : ℝ) + (S₂.card : ℝ)) - (q : ℝ) * (b - a) =
          ((S₁.card : ℝ) - (q : ℝ) * (b - c - 0)) +
            ((S₂.card : ℝ) - (q : ℝ) * (1 - (a + 1 - c))) by ring]
      have hb1 := hunshift (le_rfl : (0 : ℝ) ≤ 0) (by linarith : 0 ≤ b - c) (by linarith)
      have hb2 := hunshift (by linarith : 0 ≤ a + 1 - c) (by linarith : a + 1 - c ≤ 1) le_rfl
      exact (abs_add_le _ _).trans (by linarith)

private lemma seqExtremeDiscrepancy_finOne_le_of_abs_card_Icc_le (f : ℕ → ℝ) {N : ℕ} {B : ℝ}
    (hN : 1 ≤ N)
    (hB : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |(((Finset.Icc 1 N).filter fun n ↦ a ≤ f n ∧ f n < b).card : ℝ) - (N : ℝ) * (b - a)| ≤ B) :
    NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun n (_ : Fin 1) ↦ f n) N ≤ B / (N : ℝ) := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun n _ ↦ f n
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [NumberTheory.Discrepancy.seqExtremeDiscrepancy_def]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rw [NumberTheory.Discrepancy.linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|NumberTheory.Discrepancy.localDiscrepancy
      (NumberTheory.Discrepancy.seqPrefix ω N) (NumberTheory.Discrepancy.axisBox 0 0)|,
      0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hvol : volume.real (NumberTheory.Discrepancy.axisBox x y) = y 0 - x 0 := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox hxy]; simp
  have hcnt : NumberTheory.Discrepancy.pointCount (NumberTheory.Discrepancy.seqPrefix ω N)
      (NumberTheory.Discrepancy.axisBox x y) =
      ((Finset.Icc 1 N).filter fun n ↦ x 0 ≤ f n ∧ f n < y 0).card := by
    rw [NumberTheory.Discrepancy.pointCount_seqPrefix_eq_card_Icc]
    refine congrArg Finset.card (Finset.filter_congr fun n _ ↦ ?_)
    rw [NumberTheory.Discrepancy.mem_axisBox]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  rw [NumberTheory.Discrepancy.localDiscrepancy_def, hcnt, hvol]
  exact hB (x 0) (y 0) (hx.1 0) (hxy 0) (hy.2 0)

private lemma abs_card_Icc_mul_convDen_le {α : ℝ} (hα : Irrational α) (M m ℓ : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(((Finset.Icc (M + 1) (M + m * Dynamics.convDen α ℓ)).filter fun n ↦
        a ≤ kroneckerSeq α n ∧ kroneckerSeq α n < b).card : ℝ) -
      ((m * Dynamics.convDen α ℓ : ℕ) : ℝ) * (b - a)| ≤ 8 * (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * Dynamics.convDen α ℓ = m * Dynamics.convDen α ℓ + Dynamics.convDen α ℓ by
      ring]
    refine (abs_card_Icc_add_le (kroneckerSeq α) M _ _ ih
      (abs_card_Icc_shift_convDen_le hα (M + m * Dynamics.convDen α ℓ) ℓ ha hab hb)).trans_eq ?_
    push_cast; ring

private lemma abs_card_Icc_sum_convDen_le {α : ℝ} (hα : Irrational α) (d : ℕ → ℕ) (K : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(((Finset.Icc 1 (∑ ℓ ∈ Finset.range K, d ℓ * Dynamics.convDen α ℓ)).filter fun n ↦
        a ≤ kroneckerSeq α n ∧ kroneckerSeq α n < b).card : ℝ) -
      ((∑ ℓ ∈ Finset.range K, d ℓ * Dynamics.convDen α ℓ : ℕ) : ℝ) * (b - a)| ≤
      8 * ∑ ℓ ∈ Finset.range K, (d ℓ : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have ih0 : |(((Finset.Icc (0 + 1)
        (0 + ∑ ℓ ∈ Finset.range K, d ℓ * Dynamics.convDen α ℓ)).filter fun n ↦
          a ≤ kroneckerSeq α n ∧ kroneckerSeq α n < b).card : ℝ) -
        ((∑ ℓ ∈ Finset.range K, d ℓ * Dynamics.convDen α ℓ : ℕ) : ℝ) * (b - a)| ≤
        8 * ∑ ℓ ∈ Finset.range K, (d ℓ : ℝ) := by simpa using ih
    have hm := abs_card_Icc_mul_convDen_le hα
      (0 + ∑ ℓ ∈ Finset.range K, d ℓ * Dynamics.convDen α ℓ) (d K) K ha hab hb
    have hstep := abs_card_Icc_add_le (kroneckerSeq α) 0 _ _ ih0 hm
    rw [zero_add, zero_add] at hstep
    exact hstep.trans_eq (by ring)

/-- For badly approximable `α : ℝ`, the Kronecker sequence `kroneckerSeq α` has extreme
discrepancy `D_N(kroneckerSeq α) = O(log N / N)` for all `N ≥ 2`. -/
theorem exists_seqExtremeDiscrepancy_kroneckerSeq_le {α : ℝ}
    (hα : TauCeti.BadlyApproximable α) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun n (_ : Fin 1) ↦ kroneckerSeq α n) N ≤ C * Real.log (N : ℝ) / (N : ℝ) := by
  have hα_irr : Irrational α := hα.irrational
  obtain ⟨A, hA⟩ := PaperLib.Dynamics.exists_cfPartQuotNat_bound_of_badlyApproximable hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 32 * ((A : ℝ) + 1) / Real.log 2
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  let m : ℕ := Nat.log 2 N + 1
  let K : ℕ := 2 * m
  have hK_cf : (K : ℕ∞) ≤ Dynamics.cfLength α := by
    rw [Dynamics.cfLength_eq_top_iff.mpr hα_irr]; exact le_top
  have hN_lt : N < Dynamics.convDen α K :=
    (Nat.lt_pow_succ_log_self one_lt_two N).trans_le
      (by simpa [K, Dynamics.convDen_zero] using
        PaperLib.Dynamics.two_pow_mul_convDen_le hα_irr 0 m)
  have hsum_N := Dynamics.sum_ostrowskiDigit_mul_convDen_eq hK_cf hN_lt
  have hadm := (Dynamics.isOstrowskiAdmissible_iff.mp
    (Dynamics.isOstrowskiAdmissible_ostrowskiDigit hK_cf hN_lt)).2.1
  have hsum_digits : ∑ ℓ ∈ Finset.range K, (Dynamics.ostrowskiDigit α N ℓ : ℝ) ≤
      (K : ℝ) * ((A : ℝ) + 1) := by
    calc ∑ ℓ ∈ Finset.range K, (Dynamics.ostrowskiDigit α N ℓ : ℝ)
        ≤ ∑ _ℓ ∈ Finset.range K, ((A : ℝ) + 1) := Finset.sum_le_sum fun ℓ hℓ ↦ by
          have h3 : (Dynamics.ostrowskiDigit α N ℓ : ℝ) ≤ (A : ℝ) := by
            exact_mod_cast (hadm ℓ (Finset.mem_range.mp hℓ)).trans (hA (ℓ + 1) (Nat.succ_pos ℓ))
          linarith
      _ = (K : ℝ) * ((A : ℝ) + 1) := by simp; ring
  have hK_le : (K : ℝ) ≤ 4 * (Real.log (N : ℝ) / Real.log 2) := by
    have h1 : 1 ≤ Real.log (N : ℝ) / Real.log 2 :=
      (one_le_div hlog2).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hN))
    have hlog_nat : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2, ← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0))
    have hK_cast : (K : ℝ) = 2 * ((Nat.log 2 N : ℝ) + 1) := by push_cast [K, m]; ring
    linarith
  refine seqExtremeDiscrepancy_finOne_le_of_abs_card_Icc_le (kroneckerSeq α) (by omega)
    fun a b ha hab hb ↦ ?_
  have hbound := abs_card_Icc_sum_convDen_le hα_irr (Dynamics.ostrowskiDigit α N) K ha hab hb
  rw [hsum_N] at hbound
  calc |(((Finset.Icc 1 N).filter fun n ↦
          a ≤ kroneckerSeq α n ∧ kroneckerSeq α n < b).card : ℝ) - (N : ℝ) * (b - a)|
      ≤ 8 * ∑ ℓ ∈ Finset.range K, (Dynamics.ostrowskiDigit α N ℓ : ℝ) := hbound
    _ ≤ 8 * ((K : ℝ) * ((A : ℝ) + 1)) := by linarith
    _ ≤ 8 * ((4 * (Real.log (N : ℝ) / Real.log 2)) * ((A : ℝ) + 1)) := by nlinarith
    _ = C * Real.log (N : ℝ) := by dsimp [C]; ring

/-- For badly approximable `α : ℝ` and every `ε > 0`, `N^{1 - ε} D_N(kroneckerSeq α) → 0`
as `N → ∞`. -/
theorem tendsto_rpow_mul_seqExtremeDiscrepancy_kroneckerSeq_zero {α : ℝ}
    (hα : TauCeti.BadlyApproximable α) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - ε) * NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun n (_ : Fin 1) ↦ kroneckerSeq α n) N) Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := exists_seqExtremeDiscrepancy_kroneckerSeq_le hα
  exact tendsto_rpow_mul_seqExtremeDiscrepancy_zero_of_log_div hε
    ((Filter.eventually_ge_atTop 2).mono hC)

/-- Every Kronecker sequence with badly approximable slope `α` has `(k, β)`-Poissonian box
correlations for all `1 ≤ k` and `0 < β < 1`. -/
theorem hasPoissonianBoxCorr_kroneckerSeq {α : ℝ} (hα : TauCeti.BadlyApproximable α)
    {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasPoissonianBoxCorr (kroneckerSeq α) k β :=
  hasPoissonianBoxCorr_of_tendsto_seqExtremeDiscrepancy_of_one_le (kroneckerSeq_mem_Icc α)
    (ε := (1 - β) / 2) (by linarith)
    (tendsto_rpow_mul_seqExtremeDiscrepancy_kroneckerSeq_zero hα (by linarith))
    hk hβ0 (by linarith)

/-- The concrete slope `(1 / 5 : ℝ) * Real.sqrt 2` is badly approximable. -/
theorem badlyApproximable_one_fifth_mul_sqrt_two :
    TauCeti.BadlyApproximable ((1 / 5 : ℝ) * Real.sqrt 2) := by
  simpa using TauCeti.badlyApproximable_sqrt_two.ratCast_mul (s := (1 / 5 : ℚ)) (by norm_num)

/-- The concrete slope `(1 / 5 : ℝ) * Real.sqrt 2` is irrational. -/
theorem irrational_one_fifth_mul_sqrt_two : Irrational ((1 / 5 : ℝ) * Real.sqrt 2) :=
  badlyApproximable_one_fifth_mul_sqrt_two.irrational

/-- Every prefix of `kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)` has at most three circular arc
gap lengths on both `{0, ..., n}` and `{1, ..., n}`. -/
theorem hasAtMostCircleGaps_kroneckerSeq_one_fifth_mul_sqrt_two (n : ℕ) :
    HasAtMostCircleGaps (kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)) (Finset.range (n + 1)) 3 ∧
      HasAtMostCircleGaps (kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)) (Finset.Icc 1 n) 3 :=
  ⟨hasAtMostCircleGaps_kroneckerSeq_range irrational_one_fifth_mul_sqrt_two n,
   hasAtMostCircleGaps_kroneckerSeq_Icc irrational_one_fifth_mul_sqrt_two n⟩

/-- `kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)` has `(k, β)`-Poissonian box correlations for all
`1 ≤ k` and `0 < β < 1`. -/
theorem hasPoissonianBoxCorr_kroneckerSeq_one_fifth_mul_sqrt_two
    {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasPoissonianBoxCorr (kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)) k β :=
  hasPoissonianBoxCorr_kroneckerSeq badlyApproximable_one_fifth_mul_sqrt_two hk hβ0 hβ1

/-- `kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)` does not have `(k, 1)`-Poissonian box correlations
for any `2 ≤ k`. -/
theorem not_hasPoissonianBoxCorr_kroneckerSeq_one_fifth_mul_sqrt_two_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianBoxCorr (kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)) k 1 :=
  not_hasPoissonianBoxCorr_kroneckerSeq_one ((1 / 5 : ℝ) * Real.sqrt 2) hk

/-- `kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)` does not have functional `(k, 1)`-Poissonian
correlations for any `2 ≤ k`. -/
theorem not_hasPoissonianCorr_kroneckerSeq_one_fifth_mul_sqrt_two_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianCorr (kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)) k 1 :=
  not_hasPoissonianCorr_kroneckerSeq_one ((1 / 5 : ℝ) * Real.sqrt 2) hk

/-- `kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)` does not have classical Poissonian pair
correlations. -/
theorem not_hasPoissonianPairCorr_kroneckerSeq_one_fifth_mul_sqrt_two :
    ¬ HasPoissonianPairCorr (kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)) :=
  not_hasPoissonianPairCorr_kroneckerSeq ((1 / 5 : ℝ) * Real.sqrt 2)

end Papers.arxiv_2312_11105
