module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10129.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Hierarchical Grid Blocks and Random Point-Set Construction

Formalizes the hierarchical block families $\mathcal{B}, \mathcal{B}^-$ (`tupleSumFinset`,
`gridBlock`, `blockFamily`, `subBlockFamily`, `IsGenericCubePoint`) and Lemma 3.1
(`exists_pointset_blocks` under `cubeUnifMeasure`) from Section 3 of István Tomon, *Coloring
lines and Delaunay graphs with respect to boxes* (`main.tex`, lines 287–322).
-/

public section

namespace Papers.arxiv_2301_10129

open Finset MeasureTheory
open scoped ENNReal

/-! ### 1. Weak Compositions `tupleSumFinset` -/

/-- The finite set `T_l` of `d`-tuples `t : Fin d → ℕ` whose coordinates sum to `l`. -/
def tupleSumFinset (d l : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (l + 1)).filter fun t ↦ ∑ i, t i = l

/-- Definitional expansion of `tupleSumFinset`. -/
theorem tupleSumFinset_def (d l : ℕ) : tupleSumFinset d l =
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (l + 1)).filter fun t ↦ ∑ i, t i = l := by rfl

/-- A tuple `t : Fin d → ℕ` belongs to `tupleSumFinset d l` iff `∑ i, t i = l`. -/
@[simp, grind =] theorem mem_tupleSumFinset_iff {d l : ℕ} {t : Fin d → ℕ} :
    t ∈ tupleSumFinset d l ↔ ∑ i, t i = l := by
  rw [tupleSumFinset_def, mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ mem_range.mpr
    (Nat.lt_succ_of_le ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq h)), h⟩⟩

/-- Every coordinate of `t ∈ tupleSumFinset d l` is at most `l`. -/
theorem le_of_mem_tupleSumFinset {d l : ℕ} {t : Fin d → ℕ} (ht : t ∈ tupleSumFinset d l)
    (i : Fin d) : t i ≤ l :=
  (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq (mem_tupleSumFinset_iff.mp ht)

/-- When `1 ≤ d`, `tupleSumFinset d l` is nonempty. -/
theorem nonempty_tupleSumFinset {d l : ℕ} (hd : 1 ≤ d) : (tupleSumFinset d l).Nonempty :=
  ⟨fun i ↦ if i = ⟨0, hd⟩ then l else 0, mem_tupleSumFinset_iff.mpr (by simp)⟩

/-- Stars-and-bars cardinality `(tupleSumFinset d l).card = Nat.choose (l + d - 1) (d - 1)`. -/
theorem card_tupleSumFinset {d l : ℕ} (hd : 1 ≤ d) :
    (tupleSumFinset d l).card = Nat.choose (l + d - 1) (d - 1) := by
  rw [show tupleSumFinset d l = Finset.piAntidiag Finset.univ l by
      ext; simp [Finset.mem_piAntidiag],
    ← Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin d)) l, Finset.card_map,
    show (Finset.univ : Finset (Fin d)).sym l = Finset.univ by ext; simp, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin, ← Nat.choose_symm (by omega : l ≤ d + l - 1)]
  congr 1 <;> omega

/-- When `1 ≤ d`, `tupleSumFinset d l` has strictly positive cardinality. -/
theorem card_tupleSumFinset_pos {d l : ℕ} (hd : 1 ≤ d) : 0 < (tupleSumFinset d l).card :=
  (nonempty_tupleSumFinset hd).card_pos

private lemma choose_add_sub_one_le_pow {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.choose (k + d - 1) (d - 1) ≤ k ^ d := by
  induction d, hd using Nat.le_induction with
  | base => rw [show k + 2 - 1 = k + 1 by omega]; simp [Nat.choose_one_right]; nlinarith
  | succ d hd ih =>
    rw [show k + (d + 1) - 1 = k + d by omega, show d + 1 - 1 = d by omega]
    have hmul := Nat.add_one_mul_choose_eq (k + d - 1) (d - 1)
    rw [show k + d - 1 + 1 = k + d by omega, show d - 1 + 1 = d by omega] at hmul
    exact Nat.le_of_mul_le_mul_right (calc
      Nat.choose (k + d) d * d = (k + d) * Nat.choose (k + d - 1) (d - 1) := hmul.symm
      _ ≤ (k * d) * k ^ d := Nat.mul_le_mul (by nlinarith) ih
      _ = k ^ (d + 1) * d := by ring) (by omega)

/-- For `2 ≤ d`, `2 ≤ k`, and `l ≤ k`, `(tupleSumFinset d l).card ≤ k ^ d`. -/
theorem card_tupleSumFinset_le_pow_of_le {d k l : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) (hl : l ≤ k) :
    (tupleSumFinset d l).card ≤ k ^ d :=
  (card_tupleSumFinset (by omega)).trans_le
    ((Nat.choose_le_choose (d - 1) (by omega)).trans (choose_add_sub_one_le_pow hd hk))

/-- For `2 ≤ d` and `2 ≤ k`, `(tupleSumFinset d k).card ≤ k ^ d`. -/
theorem card_tupleSumFinset_le_pow {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    (tupleSumFinset d k).card ≤ k ^ d := card_tupleSumFinset_le_pow_of_le hd hk le_rfl

/-- For `2 ≤ d` and `2 ≤ k`, `(tupleSumFinset d (k - 1)).card ≤ k ^ d`. -/
theorem card_tupleSumFinset_pred_le_pow {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    (tupleSumFinset d (k - 1)).card ≤ k ^ d :=
  card_tupleSumFinset_le_pow_of_le hd hk (Nat.sub_le k 1)

/-- Lower bound `(k : ℝ) ^ (d - 1) / (d - 1)! ≤ (tupleSumFinset d k).card` for `1 ≤ d`. -/
theorem pow_div_factorial_le_card_tupleSumFinset {d k : ℕ} (hd : 1 ≤ d) :
    (k : ℝ) ^ (d - 1) / (Nat.factorial (d - 1) : ℝ) ≤ ((tupleSumFinset d k).card : ℝ) := by
  rw [card_tupleSumFinset hd]
  have hdesc : k ^ (d - 1) ≤ (k + d - 1).descFactorial (d - 1) := by
    rw [Nat.descFactorial_eq_prod_range, show k ^ (d - 1) = ∏ _ ∈ Finset.range (d - 1), k by simp]
    exact Finset.prod_le_prod fun i hi ↦ by rw [Finset.mem_range] at hi; omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at hdesc
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr (by exact_mod_cast hdesc)

/-! ### 2. Hierarchical Grid Blocks `gridBlock`, `blockFamily`, `subBlockFamily` -/

/-- Closed `s`-adic grid box `∏ i, [s^(t i) * p i, s^(t i) * p i + s^(t i)]` in `ℝᵈ`. -/
def gridBlock (d s : ℕ) (t p : Fin d → ℕ) : AxisBox d :=
  ⟨fun i ↦ ((s ^ t i * p i : ℕ) : ℝ), fun i ↦ ((s ^ t i * p i + s ^ t i : ℕ) : ℝ),
    fun _ ↦ Nat.cast_le.mpr (Nat.le_add_right _ _)⟩

/-- Definitional expansion of `gridBlock`. -/
theorem gridBlock_def (d s : ℕ) (t p : Fin d → ℕ) : gridBlock d s t p =
    ⟨fun i ↦ ((s ^ t i * p i : ℕ) : ℝ), fun i ↦ ((s ^ t i * p i + s ^ t i : ℕ) : ℝ),
      fun _ ↦ Nat.cast_le.mpr (Nat.le_add_right _ _)⟩ := by rfl

/-- Lower coordinate `i` of `gridBlock d s t p`. -/
@[simp, grind =] theorem lower_gridBlock (d s : ℕ) (t p : Fin d → ℕ) (i : Fin d) :
    (gridBlock d s t p).lower i = ((s ^ t i * p i : ℕ) : ℝ) := by rfl

/-- Upper coordinate `i` of `gridBlock d s t p`. -/
@[simp, grind =] theorem upper_gridBlock (d s : ℕ) (t p : Fin d → ℕ) (i : Fin d) :
    (gridBlock d s t p).upper i = ((s ^ t i * p i + s ^ t i : ℕ) : ℝ) := by rfl

/-- Membership characterization for `gridBlock d s t p`. -/
@[grind =] theorem mem_gridBlock_iff {d s : ℕ} {t p : Fin d → ℕ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ gridBlock d s t p ↔
      ∀ i, ((s ^ t i * p i : ℕ) : ℝ) ≤ x i ∧ x i ≤ ((s ^ t i * p i + s ^ t i : ℕ) : ℝ) := by
  rw [mem_axisBox_iff]; simp only [lower_gridBlock, upper_gridBlock]

private lemma gridBlock_fst_eq {d s : ℕ} (hs : 2 ≤ s) {t₁ t₂ p₁ p₂ : Fin d → ℕ}
    (heq : gridBlock d s t₁ p₁ = gridBlock d s t₂ p₂) : t₁ = t₂ := by
  ext i; have hsub := congr_arg (fun B : AxisBox d ↦ B.upper i - B.lower i) heq
  simp only [upper_gridBlock, lower_gridBlock, Nat.cast_add] at hsub
  exact Nat.pow_right_injective hs (Nat.cast_injective (by linarith : ((s ^ t₁ i : ℕ) : ℝ) = _))

private lemma gridBlock_snd_eq {d s : ℕ} (hs : 2 ≤ s) {t p₁ p₂ : Fin d → ℕ}
    (heq : gridBlock d s t p₁ = gridBlock d s t p₂) : p₁ = p₂ := by
  ext i; have hlo := congr_arg (fun B : AxisBox d ↦ B.lower i) heq
  simp only [lower_gridBlock] at hlo
  exact Nat.mul_left_cancel (Nat.pow_pos (by omega)) (Nat.cast_injective hlo)

/-- For `2 ≤ s`, `(t, p) ↦ gridBlock d s t p` is injective. -/
theorem gridBlock_injective {d s : ℕ} (hs : 2 ≤ s) :
    Function.Injective (fun tp : (Fin d → ℕ) × (Fin d → ℕ) ↦ gridBlock d s tp.1 tp.2) := by
  rintro ⟨t₁, p₁⟩ ⟨t₂, p₂⟩ heq; obtain rfl := gridBlock_fst_eq hs heq
  exact Prod.ext rfl (gridBlock_snd_eq hs heq)

private noncomputable def levelBlockFamily (d s k l : ℕ) : Finset (AxisBox d) :=
  let _ := Classical.decEq (AxisBox d); (tupleSumFinset d l).biUnion fun t ↦
    (Fintype.piFinset fun i : Fin d ↦ Finset.range (s ^ (k - t i))).image (gridBlock d s t)

private lemma mem_levelBlockFamily_iff {d s k l : ℕ} {B : AxisBox d} :
    B ∈ levelBlockFamily d s k l ↔ ∃ t ∈ tupleSumFinset d l, ∃ p : Fin d → ℕ,
      (∀ i, p i < s ^ (k - t i)) ∧ B = gridBlock d s t p := by
  classical
  rw [show levelBlockFamily d s k l = (tupleSumFinset d l).biUnion fun t ↦ (Fintype.piFinset
    fun i : Fin d ↦ Finset.range (s ^ (k - t i))).image (gridBlock d s t) from rfl]
  simp only [mem_biUnion, mem_image, Fintype.mem_piFinset, mem_range, eq_comm (b := B)]

/-- The family `ℬ` of `s`-adic grid blocks of volume `m = s ^ k` contained in `[0, m]^d`. -/
noncomputable def blockFamily (d s k : ℕ) : Finset (AxisBox d) := levelBlockFamily d s k k

/-- Definitional expansion of `blockFamily`. -/
theorem blockFamily_def (d s k : ℕ) : blockFamily d s k = let _ := Classical.decEq (AxisBox d)
    (tupleSumFinset d k).biUnion fun t ↦ (Fintype.piFinset fun i : Fin d ↦
      Finset.range (s ^ (k - t i))).image (gridBlock d s t) := by rfl

/-- Membership characterization for `blockFamily d s k`. -/
@[simp, grind =] theorem mem_blockFamily_iff {d s k : ℕ} {B : AxisBox d} :
    B ∈ blockFamily d s k ↔ ∃ t ∈ tupleSumFinset d k, ∃ p : Fin d → ℕ,
      (∀ i, p i < s ^ (k - t i)) ∧ B = gridBlock d s t p := mem_levelBlockFamily_iff

/-- The family `ℬ⁻` of `s`-adic grid blocks of type `t ∈ T_{k-1}` contained in `[0, m]^d`. -/
noncomputable def subBlockFamily (d s k : ℕ) : Finset (AxisBox d) :=
  levelBlockFamily d s k (k - 1)

/-- Definitional expansion of `subBlockFamily`. -/
theorem subBlockFamily_def (d s k : ℕ) : subBlockFamily d s k =
    let _ := Classical.decEq (AxisBox d)
    (tupleSumFinset d (k - 1)).biUnion fun t ↦ (Fintype.piFinset fun i : Fin d ↦
      Finset.range (s ^ (k - t i))).image (gridBlock d s t) := by rfl

/-- Membership characterization for `subBlockFamily d s k`. -/
@[simp, grind =] theorem mem_subBlockFamily_iff {d s k : ℕ} {B : AxisBox d} :
    B ∈ subBlockFamily d s k ↔ ∃ t ∈ tupleSumFinset d (k - 1), ∃ p : Fin d → ℕ,
      (∀ i, p i < s ^ (k - t i)) ∧ B = gridBlock d s t p := mem_levelBlockFamily_iff

private lemma card_levelBlockFamily {d s k l : ℕ} (hs : 2 ≤ s) (hl : l ≤ k) :
    (levelBlockFamily d s k l).card = (tupleSumFinset d l).card * s ^ (d * k - l) := by
  classical
  rw [show levelBlockFamily d s k l = (tupleSumFinset d l).biUnion fun t ↦ (Fintype.piFinset
    fun i : Fin d ↦ Finset.range (s ^ (k - t i))).image (gridBlock d s t) from rfl,
    Finset.card_biUnion]
  · refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ gridBlock_snd_eq hs h),
      Fintype.card_piFinset]; simp only [Finset.card_range, Finset.prod_pow_eq_pow_sum]; congr 1
    have hsum : ∑ i, (k - t i) + ∑ i, t i = d * k := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦
        Nat.sub_add_cancel ((le_of_mem_tupleSumFinset ht i).trans hl), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mem_tupleSumFinset_iff.mp ht] at hsum; omega
  · intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro B hB₁ hB₂
    rcases mem_image.mp hB₁ with ⟨_, _, rfl⟩; rcases mem_image.mp hB₂ with ⟨_, _, heq⟩
    exact hne (gridBlock_fst_eq hs heq.symm)

/-- Exact cardinality `(blockFamily d s k).card = (tupleSumFinset d k).card * m ^ (d - 1)`. -/
theorem card_blockFamily {d s k m : ℕ} (hd : 1 ≤ d) (hs : 2 ≤ s) (hm : m = s ^ k) :
    (blockFamily d s k).card = (tupleSumFinset d k).card * m ^ (d - 1) := by
  subst hm; rw [show blockFamily d s k = levelBlockFamily d s k k from rfl,
    card_levelBlockFamily hs le_rfl, ← pow_mul]; congr 2
  rw [show d * k = (d - 1) * k + k by rw [← Nat.add_one_mul, Nat.sub_add_cancel hd],
    mul_comm (d - 1) k]; omega

/-- Cardinality of `subBlockFamily d s k`. -/
theorem card_subBlockFamily {d s k m : ℕ} (hd : 1 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hm : m = s ^ k) :
    (subBlockFamily d s k).card = (tupleSumFinset d (k - 1)).card * s * m ^ (d - 1) := by
  subst hm; rw [show subBlockFamily d s k = levelBlockFamily d s k (k - 1) from rfl,
    card_levelBlockFamily hs (Nat.sub_le k 1), mul_assoc,
    show d * k - (k - 1) = 1 + k * (d - 1) by
      rw [show d * k = (d - 1) * k + k by rw [← Nat.add_one_mul, Nat.sub_add_cancel hd],
        mul_comm (d - 1) k]; omega,
    pow_add, pow_one, pow_mul]

private lemma lower_nonneg_upper_le_of_mem_levelBlockFamily {d s k l m : ℕ} (hs : 1 ≤ s)
    (hl : l ≤ k) (hm : m = s ^ k) {B : AxisBox d} (hB : B ∈ levelBlockFamily d s k l)
    (i : Fin d) : (0 : ℝ) ≤ B.lower i ∧ B.upper i ≤ (m : ℝ) ∧ B.lower i < B.upper i := by
  subst hm; rcases mem_levelBlockFamily_iff.mp hB with ⟨t, ht, p, hp, rfl⟩
  refine ⟨Nat.cast_nonneg _, ?_, by
    simp only [lower_gridBlock, upper_gridBlock]
    exact_mod_cast Nat.lt_add_of_pos_right (Nat.pow_pos hs)⟩
  simp only [upper_gridBlock]; norm_cast
  calc s ^ t i * p i + s ^ t i = s ^ t i * (p i + 1) := by ring
    _ ≤ s ^ t i * s ^ (k - t i) := Nat.mul_le_mul_left _ (hp i)
    _ = s ^ k := by rw [← pow_add, Nat.add_sub_of_le ((le_of_mem_tupleSumFinset ht i).trans hl)]

/-- Every `B ∈ blockFamily d s k` lies in `[0, m]^d` with `B.lower i < B.upper i`. -/
theorem lower_nonneg_upper_le_of_mem_blockFamily {d s k m : ℕ} (hs : 1 ≤ s) (hm : m = s ^ k)
    {B : AxisBox d} (hB : B ∈ blockFamily d s k) (i : Fin d) :
    (0 : ℝ) ≤ B.lower i ∧ B.upper i ≤ (m : ℝ) ∧ B.lower i < B.upper i :=
  lower_nonneg_upper_le_of_mem_levelBlockFamily hs le_rfl hm hB i

/-- Every `B ∈ subBlockFamily d s k` lies in `[0, m]^d` with `B.lower i < B.upper i`. -/
theorem lower_nonneg_upper_le_of_mem_subBlockFamily {d s k m : ℕ} (hs : 1 ≤ s) (hm : m = s ^ k)
    {B : AxisBox d} (hB : B ∈ subBlockFamily d s k) (i : Fin d) :
    (0 : ℝ) ≤ B.lower i ∧ B.upper i ≤ (m : ℝ) ∧ B.lower i < B.upper i :=
  lower_nonneg_upper_le_of_mem_levelBlockFamily hs (Nat.sub_le k 1) hm hB i

/-- Every box in `blockFamily` and `subBlockFamily` lies in `[0, m]^d` with positive sides. -/
theorem gridBlock_subset_cube {d s k m : ℕ} (hs : 1 ≤ s) (hm : m = s ^ k) :
    (∀ B ∈ blockFamily d s k, (∀ x ∈ B, ∀ i : Fin d, (0 : ℝ) ≤ x i ∧ x i ≤ (m : ℝ)) ∧
        ∀ i : Fin d, B.lower i < B.upper i) ∧
    (∀ B ∈ subBlockFamily d s k, (∀ x ∈ B, ∀ i : Fin d, (0 : ℝ) ≤ x i ∧ x i ≤ (m : ℝ)) ∧
        ∀ i : Fin d, B.lower i < B.upper i) :=
  ⟨fun _ hB ↦ ⟨fun _ hx i ↦ let hb := lower_nonneg_upper_le_of_mem_blockFamily hs hm hB i
      ⟨hb.1.trans ((mem_axisBox_iff.mp hx) i).1, ((mem_axisBox_iff.mp hx) i).2.trans hb.2.1⟩,
      fun i ↦ (lower_nonneg_upper_le_of_mem_blockFamily hs hm hB i).2.2⟩,
   fun _ hB ↦ ⟨fun _ hx i ↦ let hb := lower_nonneg_upper_le_of_mem_subBlockFamily hs hm hB i
      ⟨hb.1.trans ((mem_axisBox_iff.mp hx) i).1, ((mem_axisBox_iff.mp hx) i).2.trans hb.2.1⟩,
      fun i ↦ (lower_nonneg_upper_le_of_mem_subBlockFamily hs hm hB i).2.2⟩⟩

/-- A *generic cube point* in `[0, m]^d` lies strictly in `(0, m)^d` with non-integer coords. -/
def IsGenericCubePoint (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, 0 < x i ∧ x i < (m : ℝ) ∧ ∀ z : ℤ, x i ≠ (z : ℝ)

/-- Definitional expansion of `IsGenericCubePoint`. -/
theorem isGenericCubePoint_def (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    IsGenericCubePoint d m x ↔ ∀ i, 0 < x i ∧ x i < (m : ℝ) ∧ ∀ z : ℤ, x i ≠ (z : ℝ) := by rfl

/-- Characterization of `IsGenericCubePoint`. -/
@[simp, grind =] theorem isGenericCubePoint_iff {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsGenericCubePoint d m x ↔ ∀ i, 0 < x i ∧ x i < (m : ℝ) ∧ ∀ z : ℤ, x i ≠ (z : ℝ) := by rfl

/-- Every generic cube point lies in the closed cube `[0, m]^d`. -/
theorem mem_cube_of_isGenericCubePoint {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsGenericCubePoint d m x) (i : Fin d) : (0 : ℝ) ≤ x i ∧ x i ≤ (m : ℝ) :=
  ⟨(hx i).1.le, (hx i).2.1.le⟩

private lemma floor_div_pow_eq_of_mem_gridBlock {d s m : ℕ} (hs : 1 ≤ s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsGenericCubePoint d m x) {t p : Fin d → ℕ}
    (hxp : x ∈ gridBlock d s t p) : p = fun i ↦ Nat.floor (x i / (s ^ t i : ℝ)) := by
  rw [mem_gridBlock_iff] at hxp; ext i; have hpow : (0 : ℝ) < (s ^ t i : ℝ) := by positivity
  have hne : x i ≠ ((s ^ t i * p i + s ^ t i : ℕ) : ℝ) := by
    simpa using (hx i).2.2 ((s ^ t i * p i + s ^ t i : ℕ) : ℤ)
  refine ((Nat.floor_eq_iff (div_nonneg (hx i).1.le hpow.le)).mpr ⟨?_, ?_⟩).symm
  · rw [le_div_iff₀ hpow]; have hq := (hxp i).1; push_cast at hq; linarith
  · rw [div_lt_iff₀ hpow]; have hq := lt_of_le_of_ne (hxp i).2 hne; push_cast at hq; linarith

private lemma existsUnique_mem_gridBlock_of_le {d s k m : ℕ} (hs : 1 ≤ s) (hm : m = s ^ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsGenericCubePoint d m x)
    {t : Fin d → ℕ} (ht : ∀ i, t i ≤ k) :
    ∃! p : Fin d → ℕ, (∀ i, p i < s ^ (k - t i)) ∧ x ∈ gridBlock d s t p := by
  subst hm; refine ⟨fun i ↦ Nat.floor (x i / (s ^ t i : ℝ)),
    ⟨fun i ↦ ?_, mem_gridBlock_iff.mpr fun i ↦ ?_⟩,
    fun _ ⟨_, hxq⟩ ↦ floor_div_pow_eq_of_mem_gridBlock hs hx hxq⟩
  · have hpow : (0 : ℝ) < (s ^ t i : ℝ) := by positivity
    have hpow_eq : ((s ^ k : ℕ) : ℝ) = ((s ^ (k - t i) : ℕ) : ℝ) * (s ^ t i : ℝ) := by
      norm_cast; rw [mul_comm, ← pow_add, Nat.add_sub_of_le (ht i)]
    exact Nat.cast_lt.mp ((Nat.floor_le (div_nonneg (hx i).1.le hpow.le)).trans_lt
      ((div_lt_iff₀ hpow).mpr (by simpa [hpow_eq] using (hx i).2.1)))
  · have hpow : (0 : ℝ) < (s ^ t i : ℝ) := by positivity
    have hlo := (le_div_iff₀ hpow).mp (Nat.floor_le (div_nonneg (hx i).1.le hpow.le))
    have hhi := (div_lt_iff₀ hpow).mp (Nat.lt_floor_add_one (x i / (s ^ t i : ℝ)))
    push_cast; exact ⟨by linarith, by linarith⟩

/-- For generic `x` in `[0, m]^d` and `t ∈ tupleSumFinset d k`, a unique `p` gives `x ∈ B ∈ ℬ`. -/
theorem existsUnique_mem_blockFamily_of_type {d s k m : ℕ} (hs : 1 ≤ s) (hm : m = s ^ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsGenericCubePoint d m x)
    {t : Fin d → ℕ} (ht : t ∈ tupleSumFinset d k) :
    ∃! p : Fin d → ℕ, gridBlock d s t p ∈ blockFamily d s k ∧ x ∈ gridBlock d s t p := by
  obtain ⟨p, ⟨hp, hxp⟩, _⟩ :=
    existsUnique_mem_gridBlock_of_le hs hm hx (fun i ↦ le_of_mem_tupleSumFinset ht i)
  exact ⟨p, ⟨mem_blockFamily_iff.mpr ⟨t, ht, p, hp, rfl⟩, hxp⟩, fun _ ⟨_, hxq⟩ ↦
    (floor_div_pow_eq_of_mem_gridBlock hs hx hxq).trans
      (floor_div_pow_eq_of_mem_gridBlock hs hx hxp).symm⟩

/-- Every generic `x` in `[0, m]^d` lies in `(tupleSumFinset d k).card` boxes of `blockFamily`. -/
theorem card_filter_mem_blockFamily_eq {d s k m : ℕ} (hs : 2 ≤ s) (hm : m = s ^ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsGenericCubePoint d m x)
    [DecidablePred fun B : AxisBox d ↦ x ∈ B] :
    ((blockFamily d s k).filter fun B ↦ x ∈ B).card = (tupleSumFinset d k).card := by
  symm; refine Finset.card_bij
    (fun t _ ↦ gridBlock d s t (fun i ↦ Nat.floor (x i / (s ^ t i : ℝ)))) ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_filter]
    obtain ⟨p, ⟨hp, hxp⟩, _⟩ :=
      existsUnique_mem_gridBlock_of_le (by omega) hm hx (fun i ↦ le_of_mem_tupleSumFinset ht i)
    rw [← floor_div_pow_eq_of_mem_gridBlock (by omega) hx hxp]
    exact ⟨mem_blockFamily_iff.mpr ⟨t, ht, p, hp, rfl⟩, hxp⟩
  · intro _ _ _ _ heq; exact gridBlock_fst_eq hs heq
  · intro B hB; rw [Finset.mem_filter] at hB
    rcases mem_blockFamily_iff.mp hB.1 with ⟨t, ht, _, _, rfl⟩
    exact ⟨t, ht, by rw [← floor_div_pow_eq_of_mem_gridBlock (by omega) hx hB.2]⟩

/-- For `1 ≤ d`, `1 ≤ s`, and `1 ≤ k`, every generic `x` in `[0, m]^d` belongs to some
`B ∈ subBlockFamily d s k`. -/
theorem exists_mem_subBlockFamily_of_generic {d s k m : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hm : m = s ^ k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsGenericCubePoint d m x) :
    ∃ B ∈ subBlockFamily d s k, x ∈ B := by
  obtain ⟨t, ht⟩ := nonempty_tupleSumFinset (l := k - 1) hd
  have hk_le : k - 1 ≤ k := (Nat.sub_lt hk Nat.zero_lt_one).le
  obtain ⟨p, ⟨hp, hxp⟩, _⟩ := existsUnique_mem_gridBlock_of_le hs hm hx
    (fun i ↦ (le_of_mem_tupleSumFinset ht i).trans hk_le)
  exact ⟨gridBlock d s t p, mem_subBlockFamily_iff.mpr ⟨t, ht, p, hp, rfl⟩, hxp⟩

/-- Distinct blocks in `blockFamily` containing generic `x` and `y` lie in some `B' ∈ ℬ⁻`. -/
theorem exists_mem_subBlockFamily_of_two_mem_two_blockFamily {d s k m : ℕ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : m = s ^ k)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : IsGenericCubePoint d m x)
    {B₁ B₂ : AxisBox d} (hB₁ : B₁ ∈ blockFamily d s k) (hB₂ : B₂ ∈ blockFamily d s k)
    (hne : B₁ ≠ B₂) (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) (hy₁ : y ∈ B₁) (hy₂ : y ∈ B₂) :
    ∃ B' ∈ subBlockFamily d s k, x ∈ B' ∧ y ∈ B' := by
  rcases mem_blockFamily_iff.mp hB₁ with ⟨t₁, ht₁, p₁, hp₁, rfl⟩
  rcases mem_blockFamily_iff.mp hB₂ with ⟨t₂, ht₂, p₂, hp₂, rfl⟩
  have ht_ne : t₁ ≠ t₂ := fun hteq ↦ by
    subst hteq; exact hne (congr_arg (gridBlock d s t₁)
      ((existsUnique_mem_blockFamily_of_type (by omega) hm hx ht₁).unique ⟨hB₁, hx₁⟩ ⟨hB₂, hx₂⟩))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, t₂ i₀ < t₁ i₀ := by
    by_contra hno; push Not at hno
    exact ht_ne (funext fun i ↦ (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hno j)).mp
      ((mem_tupleSumFinset_iff.mp ht₁).trans (mem_tupleSumFinset_iff.mp ht₂).symm) i (mem_univ i))
  let t' : Fin d → ℕ := fun i ↦ min (t₁ i) (t₂ i)
  let p' : Fin d → ℕ := fun i ↦ if t₁ i ≤ t₂ i then p₁ i else p₂ i
  have ht'_sum_lt : ∑ i : Fin d, t' i < k := (mem_tupleSumFinset_iff.mp ht₁) ▸
    Finset.sum_lt_sum (fun i _ ↦ min_le_left _ _) ⟨i₀, mem_univ i₀, by
      dsimp only [t']; rw [min_eq_right hi₀.le]; exact hi₀⟩
  let tSub : Fin d → ℕ := fun i ↦ if i = ⟨0, hd⟩ then t' i + ((k - 1) - ∑ j, t' j) else t' i
  have htSub_mem : tSub ∈ tupleSumFinset d (k - 1) := by
    rw [mem_tupleSumFinset_iff]
    have hite (i) : tSub i = t' i + if i = ⟨0, hd⟩ then (k - 1) - ∑ j, t' j else 0 := by
      dsimp only [tSub]; split_ifs <;> omega
    simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have ht'_le (i) : t' i ≤ tSub i := by dsimp only [tSub]; split_ifs <;> omega
  let pSub : Fin d → ℕ := fun i ↦ p' i / s ^ (tSub i - t' i)
  have hpSub (i) : pSub i < s ^ (k - tSub i) := by
    have hle := (le_of_mem_tupleSumFinset htSub_mem i).trans (Nat.sub_le k 1)
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← pow_add,
      show (k - tSub i) + (tSub i - t' i) = k - t' i by have := ht'_le i; omega]
    dsimp only [t', p']; split_ifs with hle'
    · rw [min_eq_left hle']; exact hp₁ i
    · rw [min_eq_right (Nat.le_of_not_le hle')]; exact hp₂ i
  have hsub {z} (hz₁ : z ∈ gridBlock d s t₁ p₁) (hz₂ : z ∈ gridBlock d s t₂ p₂) :
      z ∈ gridBlock d s tSub pSub := mem_gridBlock_iff.mpr fun i ↦ by
    have hz' : ((s ^ t' i * p' i : ℕ) : ℝ) ≤ z i ∧
        z i ≤ ((s ^ t' i * p' i + s ^ t' i : ℕ) : ℝ) := by
      dsimp only [t', p']; split_ifs with hle
      · rw [min_eq_left hle]; exact (mem_gridBlock_iff.mp hz₁) i
      · rw [min_eq_right (Nat.le_of_not_le hle)]; exact (mem_gridBlock_iff.mp hz₂) i
    have ht_eq : tSub i = t' i + (tSub i - t' i) := (Nat.add_sub_of_le (ht'_le i)).symm
    have hlo : s ^ tSub i * pSub i ≤ s ^ t' i * p' i := by
      conv_lhs => rw [ht_eq, pow_add, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    have hhi : s ^ t' i * p' i + s ^ t' i ≤ s ^ tSub i * pSub i + s ^ tSub i := calc
      s ^ t' i * p' i + s ^ t' i = s ^ t' i * (p' i + 1) := by ring
      _ ≤ s ^ t' i * (s ^ (tSub i - t' i) * (pSub i + 1)) :=
          Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ (p' i) (Nat.pow_pos (by omega)))
      _ = s ^ tSub i * pSub i + s ^ tSub i := by rw [← mul_assoc, ← pow_add, ← ht_eq]; ring
    exact ⟨(Nat.cast_le.mpr hlo).trans hz'.1, hz'.2.trans (Nat.cast_le.mpr hhi)⟩
  exact ⟨gridBlock d s tSub pSub, mem_subBlockFamily_iff.mpr ⟨tSub, htSub_mem, pSub, hpSub, rfl⟩,
    hsub hx₁ hx₂, hsub hy₁ hy₂⟩

/-! ### 3. Uniform Measure on `[0, m]^d` and Point-Set Lemma -/

/-- The uniform probability measure on `[0, m]^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cubeUnifMeasure (d m : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ (ENNReal.ofReal (m : ℝ))⁻¹ •
    volume.restrict (Set.Icc (0 : ℝ) m)).map (WithLp.equiv 2 (Fin d → ℝ)).symm

/-- Definitional expansion of `cubeUnifMeasure`. -/
theorem cubeUnifMeasure_def (d m : ℕ) : cubeUnifMeasure d m =
    (Measure.pi fun _ : Fin d ↦ (ENNReal.ofReal (m : ℝ))⁻¹ •
      volume.restrict (Set.Icc (0 : ℝ) m)).map (WithLp.equiv 2 (Fin d → ℝ)).symm := by rfl

private lemma isProbabilityMeasure_coordUnif {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure ((ENNReal.ofReal (m : ℝ))⁻¹ • volume.restrict (Set.Icc (0 : ℝ) m)) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Icc, sub_zero]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hm)).ne'
        ENNReal.ofReal_ne_top⟩

/-- For `1 ≤ m`, `cubeUnifMeasure d m` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_cubeUnifMeasure {d m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (cubeUnifMeasure d m) :=
  let _ := isProbabilityMeasure_coordUnif hm
  ⟨by rw [cubeUnifMeasure_def, WithLp.equiv_symm_apply, Measure.map_apply
    (WithLp.measurable_toLp 2 (Fin d → ℝ)) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Measurability of any closed axis-parallel box `B : AxisBox d` in `ℝᵈ`. -/
theorem measurableSet_axisBox {d : ℕ} (B : AxisBox d) :
    MeasurableSet (B : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [show (B : Set (EuclideanSpace ℝ (Fin d))) =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (B.lower i) (B.upper i)) by
    ext; simp only [SetLike.mem_coe, mem_axisBox_iff, Set.mem_preimage, Set.mem_univ_pi,
      Set.mem_Icc]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (WithLp.measurable_ofLp 2 _)

/-- Exact probability of any box `B ⊆ [0, m]^d` under `cubeUnifMeasure d m`. -/
theorem cubeUnifMeasure_real_axisBox {d m : ℕ} (hm : 1 ≤ m) {B : AxisBox d}
    (hB : ∀ i : Fin d, 0 ≤ B.lower i ∧ B.upper i ≤ (m : ℝ)) :
    (cubeUnifMeasure d m).real (B : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ i : Fin d, (B.upper i - B.lower i) / (m : ℝ) := by
  have _ := isProbabilityMeasure_coordUnif hm
  rw [measureReal_def, cubeUnifMeasure_def, WithLp.equiv_symm_apply,
    Measure.map_apply (WithLp.measurable_toLp 2 (Fin d → ℝ)) (measurableSet_axisBox B),
    show WithLp.toLp 2 ⁻¹' (B : Set (EuclideanSpace ℝ (Fin d))) =
      Set.univ.pi fun i ↦ Set.Icc (B.lower i) (B.upper i) by
      ext; simp only [Set.mem_preimage, SetLike.mem_coe, mem_axisBox_iff, Set.mem_univ_pi,
        Set.mem_Icc], Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc (hB i).1 (hB i).2), Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Nat.cast_nonneg m),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (B.lower_le_upper i))]; ring

private lemma cubeUnifMeasure_real_mem_levelBlockFamily {d s k l m : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (hl : l ≤ k) (hm : m = s ^ k) {B : AxisBox d} (hB : B ∈ levelBlockFamily d s k l) :
    (cubeUnifMeasure d m).real (B : Set (EuclideanSpace ℝ (Fin d))) =
      ((s : ℝ) ^ (k - l) * (m : ℝ) ^ (d - 1))⁻¹ := by
  have hbd (i) : 0 ≤ B.lower i ∧ B.upper i ≤ (m : ℝ) :=
    ⟨(lower_nonneg_upper_le_of_mem_levelBlockFamily hs hl hm hB i).1,
      (lower_nonneg_upper_le_of_mem_levelBlockFamily hs hl hm hB i).2.1⟩
  rcases mem_levelBlockFamily_iff.mp hB with ⟨t, ht, p, _, rfl⟩
  rw [cubeUnifMeasure_real_axisBox (hm ▸ Nat.one_le_pow k s hs) hbd,
    Finset.prod_congr rfl fun i _ ↦ show ((gridBlock d s t p).upper i -
      (gridBlock d s t p).lower i) / (m : ℝ) = ((s : ℝ) ^ t i) / (m : ℝ) by
      simp only [upper_gridBlock, lower_gridBlock, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      ring,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, mem_tupleSumFinset_iff.mp ht,
    show (m : ℝ) ^ d = (s : ℝ) ^ l * (s : ℝ) ^ (k - l) * (m : ℝ) ^ (d - 1) by
      rw [show (m : ℝ) ^ d = (m : ℝ) * (m : ℝ) ^ (d - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hd]]; congr 1
      rw [hm]; norm_cast; rw [← pow_add, Nat.add_sub_of_le hl]]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hm]; positivity)
  field_simp [hs_ne, hm_ne]

private lemma measure_pi_eval_preimage_eq_zero {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i : ι) {s : Set α} (hs : ν s = 0) :
    (Measure.pi fun _ : ι ↦ ν) ((fun f : ι → α ↦ f i) ⁻¹' s) = 0 := by
  classical
  rw [show (fun f : ι → α ↦ f i) ⁻¹' s = Set.univ.pi (Function.update (fun _ ↦ Set.univ) i s) by
      ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun hf j ↦ by by_cases hj : j = i <;> simp [hj, hf], fun hf ↦ by simpa using hf i⟩,
    Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_self]; exact hs)

private lemma genericSet_eq_iInter {d m : ℕ} :
    {x : EuclideanSpace ℝ (Fin d) | IsGenericCubePoint d m x} =
      ⋂ i : Fin d, {x | x i ∈ Set.Ioo (0 : ℝ) m \ Set.range (Int.cast : ℤ → ℝ)} := by
  ext x; simp only [Set.mem_ofPred_eq, isGenericCubePoint_iff, Set.mem_iInter, Set.mem_sdiff,
    Set.mem_Ioo, Set.mem_range, not_exists, ne_eq]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun z hz ↦ h3 z hz.symm⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun z hz ↦ h3 z hz.symm⟩⟩

private lemma measurableSet_genericSet {d m : ℕ} :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | IsGenericCubePoint d m x} := by
  rw [genericSet_eq_iInter]; exact MeasurableSet.iInter fun i ↦
    (measurableSet_Ioo.diff (Set.countable_range (Int.cast : ℤ → ℝ)).measurableSet).preimage
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ)))

/-- Generic points have full probability `1` under `cubeUnifMeasure d m` when `1 ≤ m`. -/
theorem cubeUnifMeasure_real_generic {d m : ℕ} (hm : 1 ≤ m) :
    (cubeUnifMeasure d m).real {x : EuclideanSpace ℝ (Fin d) | IsGenericCubePoint d m x} = 1 := by
  have _ := isProbabilityMeasure_coordUnif hm
  have _ := isProbabilityMeasure_cubeUnifMeasure (d := d) hm
  let badCoord : Set ℝ := (Set.Ioo (0 : ℝ) m \ Set.range (Int.cast : ℤ → ℝ))ᶜ
  have hbad_meas : MeasurableSet badCoord :=
    (measurableSet_Ioo.diff (Set.countable_range (Int.cast : ℤ → ℝ)).measurableSet).compl
  have hbad_null : ((ENNReal.ofReal (m : ℝ))⁻¹ •
      volume.restrict (Set.Icc (0 : ℝ) m)) badCoord = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hbad_meas]
    have hsub : badCoord ∩ Set.Icc (0 : ℝ) m ⊆ Set.range (Int.cast : ℤ → ℝ) :=
      fun r ⟨hb, h0, hm⟩ ↦ (lt_or_eq_of_le h0).elim (fun h0' ↦ (lt_or_eq_of_le hm).elim
        (fun hm' ↦ by by_contra hno; exact hb ⟨⟨h0', hm'⟩, hno⟩)
        fun hmeq ↦ ⟨m, hmeq ▸ Int.cast_natCast m⟩) fun h0eq ↦ ⟨0, h0eq.symm ▸ Int.cast_zero⟩
    exact mul_eq_zero_of_right _
      (measure_mono_null hsub ((Set.countable_range (Int.cast : ℤ → ℝ)).measure_zero volume))
  have hGc_null : cubeUnifMeasure d m {x | IsGenericCubePoint d m x}ᶜ = 0 := by
    rw [show ({x : EuclideanSpace ℝ (Fin d) | IsGenericCubePoint d m x})ᶜ =
      ⋃ i : Fin d, {x | x i ∈ badCoord} by rw [genericSet_eq_iInter, Set.compl_iInter]; rfl]
    refine measure_iUnion_null fun i ↦ ?_
    have hi_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x i ∈ badCoord} :=
      hbad_meas.preimage ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ)))
    rw [cubeUnifMeasure_def, WithLp.equiv_symm_apply,
      Measure.map_apply (WithLp.measurable_toLp 2 (Fin d → ℝ)) hi_meas]
    exact measure_pi_eval_preimage_eq_zero _ i hbad_null
  rw [measure_compl measurableSet_genericSet (measure_ne_top _ _), measure_univ,
    tsub_eq_zero_iff_le] at hGc_null
  rw [measureReal_def, le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    hGc_null, ENNReal.toReal_one]

private lemma measureReal_pi_nongen_eq_zero {N d m : ℕ} (hm : 1 ≤ m) :
    (Measure.pi fun _ : Fin N ↦ cubeUnifMeasure d m).real
      {ω : Fin N → EuclideanSpace ℝ (Fin d) | ¬ ∀ i, IsGenericCubePoint d m (ω i)} = 0 := by
  let ν := cubeUnifMeasure d m
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_cubeUnifMeasure hm
  have hnull : ν {x | ¬ IsGenericCubePoint d m x} = 0 := by
    rw [show {x | ¬ IsGenericCubePoint d m x} = {x | IsGenericCubePoint d m x}ᶜ from rfl,
      measure_compl measurableSet_genericSet (measure_ne_top ν _), measure_univ,
      (ENNReal.toReal_eq_one_iff _).mp (cubeUnifMeasure_real_generic hm), tsub_self]
  rw [measureReal_def, show {ω : Fin N → EuclideanSpace ℝ (Fin d) |
      ¬ ∀ i, IsGenericCubePoint d m (ω i)} = ⋃ i : Fin N, (fun ω ↦ ω i) ⁻¹'
      {x | ¬ IsGenericCubePoint d m x} by ext ω; simp]
  exact (ENNReal.toReal_eq_zero_iff _).mpr
    (Or.inl (measure_iUnion_null fun i ↦ measure_pi_eval_preimage_eq_zero ν i hnull))

private lemma measureReal_pi_card_badSubsets_ge_le {N d r : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    [∀ (B : AxisBox d) (x : EuclideanSpace ℝ (Fin d)), Decidable (x ∈ B)]
    (ℱ : Finset (AxisBox d)) {p C ε : ℝ} (hC : 0 < C) (hp : ∀ B ∈ ℱ, ν.real (B : Set _) = p)
    (hbound : (N.choose r : ℝ) * (ℱ.card : ℝ) * p ^ r ≤ C * ε) :
    (Measure.pi fun _ : Fin N ↦ ν).real {ω | C ≤ ((((Finset.univ : Finset (Fin N)).powersetCard
      r).filter fun q ↦ ∃ B ∈ ℱ, ∀ i ∈ q, ω i ∈ B).card : ℝ)} ≤ ε := by
  let μ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ ν
  let S := (Finset.univ : Finset (Fin N)).powersetCard r
  let E (q : Finset (Fin N)) : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {ω | ∃ B ∈ ℱ, ∀ i ∈ q, ω i ∈ B}
  have hmeas (q) : MeasurableSet (E q) := by
    rw [show E q = ⋃ B ∈ ℱ, ⋂ i ∈ q, (fun ω ↦ ω i) ⁻¹' (B : Set _) by
      ext; simp [E, SetLike.mem_coe]]
    exact Finset.measurableSet_biUnion ℱ fun B _ ↦ Finset.measurableSet_biInter q
      fun i _ ↦ (measurableSet_axisBox B).preimage (measurable_pi_apply i)
  let f (ω : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ := ∑ q ∈ S, (E q).indicator (fun _ ↦ (1 : ℝ)) ω
  have hf_eq (ω) : ((S.filter fun q ↦ ∃ B ∈ ℱ, ∀ i ∈ q, ω i ∈ B).card : ℝ) = f ω := by
    simp only [f, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [E, Set.indicator_apply]
  have hterm : ∀ q ∈ S, μ.real (E q) ≤ (ℱ.card : ℝ) * p ^ r := fun q hq ↦ by
    rw [show E q = ⋃ B ∈ ℱ, {ω | ∀ i ∈ q, ω i ∈ B} by ext; simp [E]]
    refine (measureReal_biUnion_finset_le ℱ _).trans ?_
    rw [Finset.sum_congr rfl fun B hB ↦ by
      rw [measureReal_def, show {ω : Fin N → EuclideanSpace ℝ (Fin d) | ∀ i ∈ q, ω i ∈ B} =
          (q : Set (Fin N)).pi fun _ ↦ (B : Set _) by ext; simp [SetLike.mem_coe],
        Measure.pi_pi_finset, ENNReal.toReal_prod, Finset.prod_const, ← measureReal_def,
        hp B hB, (Finset.mem_powersetCard.mp hq).2], Finset.sum_const, nsmul_eq_mul]
  have hmul : C * μ.real {ω | C ≤ f ω} ≤ C * ε :=
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (integrable_finsetSum S fun q _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas q)) C).trans
      (calc ∫ ω, f ω ∂μ = ∑ q ∈ S, μ.real (E q) :=
              (integral_finsetSum S fun q _ ↦
                (integrable_const (1 : ℝ)).indicator (hmeas q)).trans
                (Finset.sum_congr rfl fun q _ ↦ integral_indicator_one (hmeas q))
        _ ≤ ∑ _ ∈ S, (ℱ.card : ℝ) * p ^ r := Finset.sum_le_sum hterm
        _ = (N.choose r : ℝ) * (ℱ.card : ℝ) * p ^ r := by
            rw [Finset.sum_const, nsmul_eq_mul]; simp [S]; ring
        _ ≤ C * ε := hbound)
  dsimp only [μ] at hmul; simp_rw [← hf_eq] at hmul; exact le_of_mul_le_mul_left hmul hC

/-- **Lemma 3.1**: for `2 ≤ d`, `2 ≤ k`, `100 * k ^ (2 * d) ≤ s`,
`m = s ^ k`, and `n = m ^ (d - 1) * (tupleSumFinset d k).card`, there exists an `n`-element set
`P` of generic points in `[0, m]^d` such that every block of `subBlockFamily d s k` contains at
most `1` point of `P`, and at most `32 * (tupleSumFinset d k).card ^ 3 * n` triples of `P` lie
in a common block of `blockFamily d s k`. -/
theorem exists_pointset_blocks {d k s m n : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (hs : 100 * k ^ (2 * d) ≤ s) (hm : m = s ^ k)
    (hn : n = m ^ (d - 1) * (tupleSumFinset d k).card) :
    let _ : ∀ (B : AxisBox d) (x : EuclideanSpace ℝ (Fin d)), Decidable (x ∈ B) :=
      fun _ _ ↦ Classical.propDecidable _
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧ (∀ x ∈ P, IsGenericCubePoint d m x) ∧
      (∀ B ∈ subBlockFamily d s k, (P.filter (· ∈ B)).card ≤ 1) ∧
      ((P.powersetCard 3).filter fun t ↦ ∃ B ∈ blockFamily d s k, ∀ x ∈ t, x ∈ B).card ≤
        32 * (tupleSumFinset d k).card ^ 3 * n := by
  classical
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hs2 : 2 ≤ s := by
    have := (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 2 * d)).trans
      (Nat.pow_le_pow_left hk (2 * d)); omega
  have hs1 : 1 ≤ s := by omega
  have hm1 : 1 ≤ m := hm ▸ Nat.one_le_pow k s hs1
  have _ : IsProbabilityMeasure (cubeUnifMeasure d m) := isProbabilityMeasure_cubeUnifMeasure hm1
  let μ := Measure.pi fun _ : Fin (2 * n) ↦ cubeUnifMeasure d m
  let pairSet := (Finset.univ : Finset (Fin (2 * n))).powersetCard 2
  let tripleSet := (Finset.univ : Finset (Fin (2 * n))).powersetCard 3
  let E_nongen : Set (Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :=
    {ω | ¬ ∀ i, IsGenericCubePoint d m (ω i)}
  let E_pairs : Set (Fin (2 * n) → EuclideanSpace ℝ (Fin d)) := {ω | (n : ℝ) / 2 ≤
    ((pairSet.filter fun q ↦ ∃ B ∈ subBlockFamily d s k, ∀ i ∈ q, ω i ∈ B).card : ℝ)}
  let Tbound : ℝ := 32 * ((tupleSumFinset d k).card : ℝ) ^ 3 * (n : ℝ)
  let E_triples : Set (Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :=
    {ω | Tbound ≤ ((tripleSet.filter fun q ↦ ∃ B ∈ blockFamily d s k, ∀ i ∈ q, ω i ∈ B).card : ℝ)}
  have hn_pos : 0 < n := hn ▸ Nat.mul_pos (Nat.pow_pos hm1) (card_tupleSumFinset_pos hd1)
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d - 1) := by positivity
  have hn_real : (n : ℝ) = (m : ℝ) ^ (d - 1) * ((tupleSumFinset d k).card : ℝ) := by
    rw [hn]; push_cast; rfl
  have hch (r : ℕ) : ((2 * n).choose r : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)).trans
      (Nat.descFactorial_eq_factorial_mul_choose (2 * n) r ▸ Nat.descFactorial_le_pow (2 * n) r)
  have hE_pairs : μ.real E_pairs ≤ 2 / 25 := by
    have hTk : ((tupleSumFinset d k).card : ℝ) ≤ (k : ℝ) ^ d :=
      by exact_mod_cast card_tupleSumFinset_le_pow hd hk
    have hTkm : ((tupleSumFinset d (k - 1)).card : ℝ) ≤ (k : ℝ) ^ d :=
      by exact_mod_cast card_tupleSumFinset_pred_le_pow hd hk
    have hs_real : 100 * (k : ℝ) ^ (2 * d) ≤ (s : ℝ) := by exact_mod_cast hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    refine measureReal_pi_card_badSubsets_ge_le (N := 2 * n) (r := 2) _ (subBlockFamily d s k)
      (by positivity) (fun _ hB ↦ by
        have hp := cubeUnifMeasure_real_mem_levelBlockFamily hd1 hs1 (Nat.sub_le k 1) hm hB
        rwa [show k - (k - 1) = 1 by omega, pow_one] at hp) ?_
    rw [card_subBlockFamily hd1 hs2 (by omega) hm]; push_cast
    calc ((2 * n).choose 2 : ℝ) * (((tupleSumFinset d (k - 1)).card : ℝ) * (s : ℝ) *
          (m : ℝ) ^ (d - 1)) * ((s : ℝ) * (m : ℝ) ^ (d - 1))⁻¹ ^ 2
        ≤ (2 * (n : ℝ)) ^ 2 * (((tupleSumFinset d (k - 1)).card : ℝ) * (s : ℝ) *
            (m : ℝ) ^ (d - 1)) * ((s : ℝ) * (m : ℝ) ^ (d - 1))⁻¹ ^ 2 := by gcongr; exact hch 2
      _ = 4 * (n : ℝ) * ((tupleSumFinset d k).card : ℝ) *
            ((tupleSumFinset d (k - 1)).card : ℝ) / (s : ℝ) := by
            rw [show (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) * (n : ℝ) by ring]
            conv_lhs => lhs; lhs; rhs; rw [hn_real]
            field_simp [hs_pos.ne', hm_pos.ne']
      _ ≤ 4 * (n : ℝ) * (k : ℝ) ^ d * (k : ℝ) ^ d / (s : ℝ) := by gcongr
      _ ≤ 4 * (n : ℝ) * (k : ℝ) ^ (2 * d) / (100 * (k : ℝ) ^ (2 * d)) := by
            rw [mul_assoc (4 * (n : ℝ)), ← pow_add, show d + d = 2 * d by ring]; gcongr
      _ = (n : ℝ) / 2 * (2 / 25) := by
            have hk_ne : (k : ℝ) ^ (2 * d) ≠ 0 := by positivity
            field_simp [hk_ne]; norm_num
  have hE_triples : μ.real E_triples ≤ 1 / 4 := by
    have hTb_pos : 0 < Tbound := by
      have := card_tupleSumFinset_pos (l := k) hd1; dsimp only [Tbound]; positivity
    refine measureReal_pi_card_badSubsets_ge_le (N := 2 * n) (r := 3) _ (blockFamily d s k)
      hTb_pos (fun _ hB ↦ by
        have hp := cubeUnifMeasure_real_mem_levelBlockFamily hd1 hs1 le_rfl hm hB
        rwa [Nat.sub_self, pow_zero, one_mul] at hp) ?_
    rw [card_blockFamily hd1 hs2 hm]; push_cast
    calc ((2 * n).choose 3 : ℝ) * (((tupleSumFinset d k).card : ℝ) * (m : ℝ) ^ (d - 1)) *
          ((m : ℝ) ^ (d - 1))⁻¹ ^ 3
        ≤ (2 * (n : ℝ)) ^ 3 * (((tupleSumFinset d k).card : ℝ) * (m : ℝ) ^ (d - 1)) *
            ((m : ℝ) ^ (d - 1))⁻¹ ^ 3 := by gcongr; exact hch 3
      _ = 8 * ((tupleSumFinset d k).card : ℝ) ^ 3 * (n : ℝ) := by
            rw [show (2 * (n : ℝ)) ^ 3 = 8 * (n : ℝ) * (n : ℝ) * (n : ℝ) by ring]
            conv_lhs => lhs; lhs; lhs; rw [hn_real]
            conv_lhs => lhs; lhs; rhs; rw [hn_real]
            field_simp [hm_pos.ne']; rw [hn_real]; ring
      _ ≤ Tbound * (1 / 4) := by dsimp only [Tbound]; linarith
  obtain ⟨ω, hω⟩ : (E_nongen ∪ (E_pairs ∪ E_triples))ᶜ.Nonempty := by
    have hunion_lt : μ.real (E_nongen ∪ (E_pairs ∪ E_triples)) < 1 := by
      have h0 : μ.real E_nongen = 0 := measureReal_pi_nongen_eq_zero hm1
      have h1 := measureReal_union_le (μ := μ) E_nongen (E_pairs ∪ E_triples)
      have h2 := measureReal_union_le (μ := μ) E_pairs E_triples; linarith
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    rw [hne, measureReal_def, measure_univ, ENNReal.toReal_one] at hunion_lt; linarith
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω
  rcases hω with ⟨hgen_not, hX_lt, hT_lt⟩
  have hgen : ∀ i, IsGenericCubePoint d m (ω i) := by
    simpa only [E_nongen, Set.mem_ofPred_eq, not_not] using hgen_not
  let badPairs := pairSet.filter fun q ↦ ∃ B ∈ subBlockFamily d s k, ∀ i ∈ q, ω i ∈ B
  have hbadT : (tripleSet.filter fun q ↦ ∃ B ∈ blockFamily d s k, ∀ i ∈ q, ω i ∈ B).card ≤
      32 * (tupleSumFinset d k).card ^ 3 * n :=
    (Nat.cast_lt (α := ℝ).mp (by
      simp only [E_triples, Set.mem_ofPred_eq, not_le, Tbound] at hT_lt; exact_mod_cast hT_lt)).le
  obtain ⟨I, hI_sub, hI_card⟩ : ∃ I ⊆ Finset.univ \ badPairs.biUnion id, I.card = n :=
    Finset.exists_subset_card_eq (by
      simp only [E_pairs, Set.mem_ofPred_eq, not_le] at hX_lt
      have hbP : 2 * badPairs.card ≤ n :=
        (Nat.cast_lt.mp (by push_cast; linarith : ((2 * badPairs.card : ℕ) : ℝ) < (n : ℝ))).le
      have hbadIdx : (badPairs.biUnion id).card ≤ n :=
        (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul badPairs _ 2 fun q hq ↦
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2.le)).trans
          (by rw [smul_eq_mul, mul_comm]; exact hbP)
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega)
  have hno_pair {a b} (ha : a ∈ I) (hab : a ≠ b) :
      ¬ ∃ B ∈ subBlockFamily d s k, ω a ∈ B ∧ ω b ∈ B := fun ⟨B, hB, hBa, hBb⟩ ↦
    (Finset.mem_sdiff.mp (hI_sub ha)).2 (Finset.mem_biUnion.mpr ⟨{a, b}, by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, Finset.card_pair hab⟩, B, hB, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hBa
      · rw [Finset.mem_singleton.mp hi']; exact hBb, by simp⟩)
  have hinj : Set.InjOn ω (I : Set (Fin (2 * n))) := fun a ha b _ heq ↦ by
    by_contra hab; obtain ⟨B, hB, hBa⟩ :=
      exists_mem_subBlockFamily_of_generic hd1 hs1 (by omega) hm (hgen a)
    exact hno_pair ha hab ⟨B, hB, hBa, heq ▸ hBa⟩
  refine ⟨I.image ω, Finset.card_image_of_injOn hinj ▸ hI_card,
    fun x hx ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp hx; ha ▸ hgen a, fun B hB ↦ ?_, ?_⟩
  · by_contra hgt; obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
      (by omega : 1 < ((I.image ω).filter (· ∈ B)).card)
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨_, _, rfl⟩
    exact hno_pair ha (fun h ↦ hxy (congr_arg ω h))
      ⟨B, hB, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
  · have himg_eq {t} (ht_sub : t ⊆ I.image ω) : (I.filter fun i ↦ ω i ∈ t).image ω = t := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, ha⟩, h⟩ ↦ h ▸ ha,
        fun hx ↦ let ⟨a, ha, h⟩ := Finset.mem_image.mp (ht_sub hx); ⟨a, ⟨ha, h ▸ hx⟩, h⟩⟩
    refine (Finset.card_le_card_of_injOn (fun t ↦ I.filter fun i ↦ ω i ∈ t) ?_ ?_).trans hbadT
    · intro t ht; dsimp only [tripleSet]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
      rcases ht with ⟨⟨ht_sub, ht_card⟩, B, hB, hBt⟩
      exact ⟨⟨Finset.subset_univ _, by
        rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ I)), himg_eq ht_sub,
          ht_card]⟩, B, hB, fun i hi ↦ hBt (ω i) hi.2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at ht₁ ht₂
      dsimp only at heq; rw [← himg_eq ht₁.1.1, ← himg_eq ht₂.1.1, heq]

end Papers.arxiv_2301_10129
