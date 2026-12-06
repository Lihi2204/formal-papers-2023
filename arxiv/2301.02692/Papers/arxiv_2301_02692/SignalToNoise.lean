module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, Johanna Ziegel,
   "Isotonic Recalibration under a Low Signal-to-Noise Ratio", arXiv:2301.02692 (v1),
   https://arxiv.org/abs/2301.02692v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2301_02692.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Signal-to-Noise Monotonicity of Isotonic Recalibration Complexity

Formalizes Section 2.2 (`signal-to-noise theorem`, Remark on ties among location parameters)
and Appendix A.2 of Wüthrich–Ziegel (`arXiv:2301.02692v1`) under standard Lean axioms:
isotone-shift refinement, positive homogeneity, the exact PAVA merge condition, pointwise and
expected complexity monotonicity in the scale parameter `σ > 0`, strict monotonicity under
full-support noise (allowing ties between some, but not all, `μ_i`), and a non-degenerate
`Fin 2 → ℝ` standard Gaussian product witness.
-/

public section

namespace Papers.arxiv_2301_02692

open MeasureTheory

/-! ### Weighted-mean algebra and location-scale responses -/

section WeightedMeanAlgebra

theorem locationScaleY_eq_add_smul {n : ℕ} (μ ε : Fin n → ℝ) (σ : ℝ) :
    locationScaleY μ ε σ = μ + σ • ε := by
  ext i; simp only [locationScaleY_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem weightedMean_add {ι : Type*} (w z₁ z₂ : ι → ℝ) (S : Finset ι) :
    ProbabilityTheory.weightedMean w (z₁ + z₂) S =
      ProbabilityTheory.weightedMean w z₁ S + ProbabilityTheory.weightedMean w z₂ S := by
  simp only [ProbabilityTheory.weightedMean_def, Pi.add_apply, ← add_div,
    ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem weightedMean_sub {ι : Type*} (w z₁ z₂ : ι → ℝ) (S : Finset ι) :
    ProbabilityTheory.weightedMean w (z₁ - z₂) S =
      ProbabilityTheory.weightedMean w z₁ S - ProbabilityTheory.weightedMean w z₂ S := by
  simp only [ProbabilityTheory.weightedMean_def, Pi.sub_apply, ← sub_div,
    ← Finset.sum_sub_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem weightedMean_smul {ι : Type*} (w : ι → ℝ) (c : ℝ) (z : ι → ℝ) (S : Finset ι) :
    ProbabilityTheory.weightedMean w (c • z) S = c * ProbabilityTheory.weightedMean w z S := by
  simp only [ProbabilityTheory.weightedMean_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc',
    Finset.mul_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp, grind =] theorem weightedMean_locationScaleY {n : ℕ} (w μ ε : Fin n → ℝ) (σ : ℝ)
    (S : Finset (Fin n)) :
    ProbabilityTheory.weightedMean w (locationScaleY μ ε σ) S =
      ProbabilityTheory.weightedMean w μ S + σ * ProbabilityTheory.weightedMean w ε S := by
  rw [locationScaleY_eq_add_smul, weightedMean_add, weightedMean_smul]

end WeightedMeanAlgebra

/-! ### Isotone-shift refinement, positive homogeneity, and PAVA merge monotonicity -/

section PointwiseMonotonicity

private theorem isotoneLSE_eq_of_isotone_sub_aux {n : ℕ} {w z₁ z₂ : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hmono : Monotone (z₁ - z₂)) {i i' : Fin n} (hii : i'.1 = i.1 + 1)
    (heq : ProbabilityTheory.isotoneLSE id w z₁ i =
      ProbabilityTheory.isotoneLSE id w z₁ i') :
    ProbabilityTheory.isotoneLSE id w z₂ i = ProbabilityTheory.isotoneLSE id w z₂ i' := by
  let f₂ := ProbabilityTheory.isotoneLSE (id : Fin n → Fin n) w z₂
  have hf₂_mono : Monotone f₂ := ProbabilityTheory.mem_isotoneCone_iff_monotone.mp
    (ProbabilityTheory.isotoneLSE_mem_isotoneCone id w z₂)
  rcases eq_or_lt_of_le (hf₂_mono (Fin.mk_le_mk.mpr (by omega : i.1 ≤ i'.1))) with h | hf₂_lt
  · exact h
  · exfalso
    obtain ⟨k, hk⟩ := exists_mem_blockFinset w z₁ i
    have hk' : i' ∈ blockFinset w z₁ k := by
      rw [blockFinset_eq_levelFinset hw z₁ k, ProbabilityTheory.mem_levelFinset_iff]
      exact heq.symm.trans (isotoneLSE_eq_blockMean_of_mem hw z₁ hk)
    have hmem1 := (mem_blockFinset_iff w z₁ k i).mp hk
    have hmem2 := (mem_blockFinset_iff w z₁ k i').mp hk'
    let a := blockLeft w z₁ k; let b := blockRight w z₁ k; let r := i'.1
    have har : a < r := by omega
    have hrb : r < b := hmem2.2; have hbn : b ≤ n := blockRight_le w z₁ k
    let I₁ := ProbabilityTheory.finInterval n a r; let I₂ := ProbabilityTheory.finInterval n r b
    have hI₁_ne := ProbabilityTheory.finInterval_nonempty har (le_trans hrb.le hbn)
    have hI₂_ne := ProbabilityTheory.finInterval_nonempty hrb hbn
    have hklt : k.1 < (ProbabilityTheory.isotoneStandardPavaStack w z₁).length := by
      rw [← complexityNumber_def]; exact k.isLt
    have hsplit := (ProbabilityTheory.isDualSplitBlock_of_mem_isotoneStandardPavaStack hw
      (List.getElem_mem hklt)).2.2.2.2 r (by rw [← blockLeft_def]; exact har)
      (by rw [← blockRight_def]; exact hrb)
    have hz₁_le : ProbabilityTheory.weightedMean w z₁ I₂ ≤
        ProbabilityTheory.weightedMean w z₁ I₁ := by
      simpa only [← blockLeft_def, ← blockRight_def, ← blockMean_def] using
        hsplit.2.trans hsplit.1
    let g := ProbabilityTheory.antitoneLSE (id : Fin n → Fin n) w (-z₂)
    have hg_neg (j) : g j = -f₂ j := by
      have h : f₂ j = -g j := ProbabilityTheory.isotoneLSE_apply (id : Fin n → Fin n) w z₂ j
      linarith
    have hneg (S : Finset (Fin n)) : ProbabilityTheory.weightedMean w (-z₂) S =
        -ProbabilityTheory.weightedMean w z₂ S := by
      simp only [ProbabilityTheory.weightedMean_def, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, neg_div]
    let U := Finset.univ.filter fun j : Fin n ↦ a ≤ j.1
    have hU : U ∈ ProbabilityTheory.inducedUpperSets (id : Fin n → Fin n) :=
      ProbabilityTheory.mem_inducedUpperSets_iff.mpr fun _ _ hj₁ h12 ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj₁).2 h12⟩
    have hI₁_eq : U ∩ ProbabilityTheory.geFinset g (-f₂ i) = I₁ := by
      ext j; simp only [U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        ProbabilityTheory.mem_geFinset_iff, I₁, ProbabilityTheory.mem_finInterval_iff, hg_neg j,
        neg_le_neg_iff]
      refine and_congr_right fun _ ↦ ⟨fun hle ↦ ?_,
        fun _ ↦ hf₂_mono (Fin.mk_le_mk.mpr (by omega))⟩
      by_contra; exact not_lt_of_ge hle
        (lt_of_lt_of_le hf₂_lt (hf₂_mono (Fin.mk_le_mk.mpr (by omega) : i' ≤ j)))
    have hI₁_bound : ProbabilityTheory.weightedMean w z₂ I₁ ≤ f₂ i := by
      have h := ProbabilityTheory.le_weightedMean_inter_geFinset_antitoneLSE hw hU
        (by rw [hI₁_eq]; exact hI₁_ne)
      rw [hI₁_eq, hneg] at h; linarith
    let L := Finset.univ.filter fun j : Fin n ↦ j.1 < b
    have hL : L ∈ ProbabilityTheory.inducedLowerSets (id : Fin n → Fin n) :=
      ProbabilityTheory.mem_inducedLowerSets_iff.mpr fun _ _ hj₂ h12 ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt h12 (Finset.mem_filter.mp hj₂).2⟩
    have hI₂_eq : L ∩ ProbabilityTheory.leFinset g (-f₂ i') = I₂ := by
      ext j; simp only [L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        ProbabilityTheory.mem_leFinset_iff, I₂, ProbabilityTheory.mem_finInterval_iff, hg_neg j,
        neg_le_neg_iff, and_comm]
      refine and_congr_left fun _ ↦ ⟨fun hle ↦ ?_, fun hlt ↦ hf₂_mono (Fin.mk_le_mk.mpr hlt)⟩
      by_contra; exact not_lt_of_ge hle
        (lt_of_le_of_lt (hf₂_mono (Fin.mk_le_mk.mpr (by omega) : j ≤ i)) hf₂_lt)
    have hI₂_bound : f₂ i' ≤ ProbabilityTheory.weightedMean w z₂ I₂ := by
      have h := ProbabilityTheory.weightedMean_inter_leFinset_antitoneLSE_le hw hL
        (by rw [hI₂_eq]; exact hI₂_ne)
      rw [hI₂_eq, hneg] at h; linarith
    have hdiff₁ : ProbabilityTheory.weightedMean w (z₁ - z₂) I₁ ≤ (z₁ - z₂) i :=
      ProbabilityTheory.weightedMean_le_of_forall_le hw hI₁_ne fun j hj ↦ hmono (Fin.mk_le_mk.mpr
        (by have := ProbabilityTheory.mem_finInterval_iff.mp hj; omega))
    have hdiff₂ : (z₁ - z₂) i' ≤ ProbabilityTheory.weightedMean w (z₁ - z₂) I₂ :=
      ProbabilityTheory.le_weightedMean_of_forall_le hw hI₂_ne fun l hl ↦
        hmono (Fin.mk_le_mk.mpr (ProbabilityTheory.mem_finInterval_iff.mp hl).1)
    have hdiff_le := le_trans hdiff₁ (le_trans (hmono (Fin.mk_le_mk.mpr (by omega))) hdiff₂)
    rw [weightedMean_sub, weightedMean_sub] at hdiff_le; linarith

/-- Isotone-shift refinement: if `z₁ - z₂` is monotone, any tie in `isotoneLSE id w z₁` at
adjacent indices persists in `isotoneLSE id w z₂`. -/
theorem isotoneLSE_eq_succ_of_isotone_sub {n : ℕ} {w z₁ z₂ : Fin (n + 1) → ℝ}
    (hw : ∀ j, 0 < w j) (hmono : Monotone (z₁ - z₂)) (i : Fin n)
    (heq : ProbabilityTheory.isotoneLSE id w z₁ i.castSucc =
      ProbabilityTheory.isotoneLSE id w z₁ i.succ) :
    ProbabilityTheory.isotoneLSE id w z₂ i.castSucc =
      ProbabilityTheory.isotoneLSE id w z₂ i.succ :=
  isotoneLSE_eq_of_isotone_sub_aux hw hmono rfl heq

/-- Jump-count formula: for `0 < n` and positive weights, `complexityNumber w y` equals `1` plus
the number of strict jumps between adjacent fitted values of `isotoneLSE id w y`. -/
theorem complexityNumber_eq_one_add_card_jumps {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    complexityNumber w y = 1 + (Finset.univ.filter fun i : Fin (n - 1) ↦
      ProbabilityTheory.isotoneLSE id w y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
        ProbabilityTheory.isotoneLSE id w y ⟨i.1 + 1, by omega⟩).card := by
  let S := Finset.univ.filter fun i : Fin (n - 1) ↦
    ProbabilityTheory.isotoneLSE id w y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
      ProbabilityTheory.isotoneLSE id w y ⟨i.1 + 1, by omega⟩
  have hpos := complexityNumber_pos hn w y
  suffices hcard : S.card = complexityNumber w y - 1 by rw [hcard]; omega
  let f : Fin (complexityNumber w y - 1) → Fin (n - 1) := fun k ↦
    ⟨blockRight w y ⟨k.1, by omega⟩ - 1, by
      have := blockLeft_lt_blockRight w y ⟨k.1, by omega⟩
      have := blockRight_le_blockLeft_of_lt w y (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1) :
        (⟨k.1, by omega⟩ : Fin (complexityNumber w y)) < ⟨k.1 + 1, by omega⟩)
      have := blockLeft_lt_blockRight w y ⟨k.1 + 1, by omega⟩
      have := blockRight_le w y ⟨k.1 + 1, by omega⟩; omega⟩
  rw [← Finset.card_fin (complexityNumber w y - 1)]
  refine (Finset.card_bij (fun k _ ↦ f k) (fun k _ ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
    (fun i hi ↦ ?_)).symm
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt1 : k.1 < complexityNumber w y := by omega
    have hlt2 : k.1 + 1 < complexityNumber w y := by omega
    have := blockRight_eq_blockLeft_succ w y k.1 hlt2
    have := blockLeft_lt_blockRight w y ⟨k.1, hlt1⟩
    have := blockLeft_lt_blockRight w y ⟨k.1 + 1, hlt2⟩
    have hm1 : (⟨(f k).1, Nat.lt_of_lt_of_le (f k).isLt (Nat.sub_le n 1)⟩ : Fin n) ∈
        blockFinset w y ⟨k.1, hlt1⟩ :=
      (mem_blockFinset_iff w y ⟨k.1, hlt1⟩ _).mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    have hm2 : (⟨(f k).1 + 1, by omega⟩ : Fin n) ∈ blockFinset w y ⟨k.1 + 1, hlt2⟩ :=
      (mem_blockFinset_iff w y ⟨k.1 + 1, hlt2⟩ _).mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    rw [isotoneLSE_eq_blockMean_of_mem hw y hm1, isotoneLSE_eq_blockMean_of_mem hw y hm2]
    exact strictMono_blockMean hw y (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
  · have := blockLeft_lt_blockRight w y ⟨k₁.1, by omega⟩
    have := blockLeft_lt_blockRight w y ⟨k₂.1, by omega⟩
    have hfv := congrArg Fin.val heq; dsimp [f] at hfv
    exact Fin.ext (congrArg (Fin.val : Fin (complexityNumber w y) → ℕ)
      ((strictMono_blockRight w y).injective
        (show blockRight w y ⟨k₁.1, by omega⟩ = blockRight w y ⟨k₂.1, by omega⟩ by omega)))
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let i₀ : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
    obtain ⟨k₁, hk₁⟩ := exists_mem_blockFinset w y i₀
    obtain ⟨k₂, hk₂⟩ := exists_mem_blockFinset w y i₁
    have hk₁₂ : k₁ < k₂ := (strictMono_blockMean hw y).lt_iff_lt.mp (by
      rwa [← isotoneLSE_eq_blockMean_of_mem hw y hk₁, ← isotoneLSE_eq_blockMean_of_mem hw y hk₂])
    have := (mem_blockFinset_iff w y k₁ i₀).mp hk₁; have := (mem_blockFinset_iff w y k₂ i₁).mp hk₂
    have := blockRight_le_blockLeft_of_lt w y hk₁₂
    refine ⟨⟨k₁.1, by change k₁.1 < k₂.1 at hk₁₂; omega⟩, Finset.mem_univ _,
      Fin.ext (by dsimp [f, i₀, i₁] at *; omega)⟩

/-- Pointwise complexity monotonicity under monotone differences (`Appendix A.2`): if `z₁ - z₂`
is monotone, then `complexityNumber w z₂ ≤ complexityNumber w z₁`. -/
theorem complexityNumber_le_of_monotone_sub {n : ℕ} {w z₁ z₂ : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hmono : Monotone (z₁ - z₂)) :
    complexityNumber w z₂ ≤ complexityNumber w z₁ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [complexityNumber_eq_one_add_card_jumps hn hw z₂,
      complexityNumber_eq_one_add_card_jumps hn hw z₁]
    refine Nat.add_le_add_left (Finset.card_le_card fun i hi ↦ ?_) 1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; by_contra hnot
    have hf₁_mono := ProbabilityTheory.mem_isotoneCone_iff_monotone.mp
      (ProbabilityTheory.isotoneLSE_mem_isotoneCone id w z₁)
    have hle := hf₁_mono (Fin.mk_le_mk.mpr (Nat.le_succ i.1) :
      (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ≤ ⟨i.1 + 1, by omega⟩)
    exact hi.ne (isotoneLSE_eq_of_isotone_sub_aux hw hmono rfl (le_antisymm hle (not_lt.mp hnot)))

/-- Positive homogeneity of `isotoneLSE` in the response vector. -/
theorem isotoneLSE_smul_pos {ι X : Type*} [Fintype ι] [LE X] (x : ι → X) (w z : ι → ℝ)
    {c : ℝ} (hc : 0 < c) :
    ProbabilityTheory.isotoneLSE x w (c • z) = c • ProbabilityTheory.isotoneLSE x w z := by
  rw [ProbabilityTheory.isotoneLSE_def, show -(c • z) = c • (-z) by ext; simp,
    ProbabilityTheory.antitoneLSE_smul_nonneg hc.le, ProbabilityTheory.isotoneLSE_def, smul_neg]

private def scalePavaBlock (c : ℝ) (B : ProbabilityTheory.PavaBlock) :
    ProbabilityTheory.PavaBlock := ⟨B.left, B.right, B.weight, c * B.mean⟩

private theorem scalePavaBlock_merge (c : ℝ) (A B : ProbabilityTheory.PavaBlock) :
    scalePavaBlock c (A.merge B) = (scalePavaBlock c A).merge (scalePavaBlock c B) := by
  simp only [scalePavaBlock, ProbabilityTheory.PavaBlock.merge_def]
  congr 1; rw [mul_div_assoc']; congr 1; ring

private theorem pavaPoolRev_map_scalePavaBlock {c : ℝ} (hc : 0 < c) :
    ∀ (rev : List ProbabilityTheory.PavaBlock) (B : ProbabilityTheory.PavaBlock),
      ProbabilityTheory.pavaPoolRev (rev.map (scalePavaBlock c)) (scalePavaBlock c B) =
        (ProbabilityTheory.pavaPoolRev rev B).map (scalePavaBlock c)
  | [], _ => rfl
  | prev :: rest, B => by
    rw [List.map_cons, ProbabilityTheory.pavaPoolRev_cons, ProbabilityTheory.pavaPoolRev_cons]
    have hiff : c * prev.mean ≤ c * B.mean ↔ prev.mean ≤ B.mean := mul_le_mul_iff_right₀ hc
    by_cases hle : prev.mean ≤ B.mean
    · simp only [scalePavaBlock, hle, hiff.mpr hle, ↓reduceIte]
      change ProbabilityTheory.pavaPoolRev (rest.map (scalePavaBlock c))
          ((scalePavaBlock c prev).merge (scalePavaBlock c B)) =
        (ProbabilityTheory.pavaPoolRev rest (prev.merge B)).map (scalePavaBlock c)
      rw [← scalePavaBlock_merge, pavaPoolRev_map_scalePavaBlock hc rest (prev.merge B)]
    · simp [scalePavaBlock, hle, mt hiff.mp hle]

private theorem pavaRunBlocks_map_scalePavaBlock {c : ℝ} (hc : 0 < c)
    (blocks : List ProbabilityTheory.PavaBlock) :
    ProbabilityTheory.pavaRunBlocks (blocks.map (scalePavaBlock c)) =
      (ProbabilityTheory.pavaRunBlocks blocks).map (scalePavaBlock c) := by
  induction blocks using List.reverseRecOn with
  | nil => simp [ProbabilityTheory.pavaRunBlocks_nil]
  | append_singleton bs B ih =>
    rw [List.map_append, List.map_singleton, ProbabilityTheory.pavaRunBlocks_append_singleton,
      ProbabilityTheory.pavaRunBlocks_append_singleton, ProbabilityTheory.pavaPushBlock_def,
      ProbabilityTheory.pavaPushBlock_def, ih, ← List.map_reverse,
      pavaPoolRev_map_scalePavaBlock hc, List.map_reverse]

/-- Positive homogeneity of the PAVA complexity number `complexityNumber`. -/
theorem complexityNumber_smul_pos {n : ℕ} (w z : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    complexityNumber w (c • z) = complexityNumber w z := by
  rw [complexityNumber_def, complexityNumber_def,
    ProbabilityTheory.isotoneStandardPavaStack_eq_map_negMean,
    ProbabilityTheory.isotoneStandardPavaStack_eq_map_negMean, List.length_map, List.length_map,
    ProbabilityTheory.standardPavaStack_def, ProbabilityTheory.standardPavaStack_def,
    show ProbabilityTheory.singletonPavaBlocks w (-(c • z)) =
        (ProbabilityTheory.singletonPavaBlocks w (-z)).map (scalePavaBlock c) by
      rw [ProbabilityTheory.singletonPavaBlocks_def, ProbabilityTheory.singletonPavaBlocks_def,
        List.map_map]; exact List.map_congr_left fun j _ ↦ by simp [scalePavaBlock],
    pavaRunBlocks_map_scalePavaBlock hc, List.length_map]

/-- Exact `(A.6)` PAVA merge condition in the location-scale model (`Manuscript.tex:1220-1226`).
-/
theorem pava_merge_condition_iff {n : ℕ} (w μ ε : Fin n → ℝ) (σ : ℝ) (I₁ I₂ : Finset (Fin n)) :
    ProbabilityTheory.weightedMean w (locationScaleY μ ε σ) I₂ <
        ProbabilityTheory.weightedMean w (locationScaleY μ ε σ) I₁ ↔
      ProbabilityTheory.weightedMean w μ I₂ - ProbabilityTheory.weightedMean w μ I₁ <
        σ * (ProbabilityTheory.weightedMean w ε I₁ - ProbabilityTheory.weightedMean w ε I₂) := by
  rw [weightedMean_locationScaleY, weightedMean_locationScaleY]
  constructor <;> intro h <;> linarith

/-- Monotonicity of the `(A.6)` PAVA merge condition in the noise scale `σ`: any pair of ordered
blocks merged at `σ > 0` also satisfies the merge inequality at any `σ' ≥ σ`. -/
theorem pava_merge_condition_mono_sigma {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {μ : Fin n → ℝ} (hμ : Monotone μ) (ε : Fin n → ℝ) {I₁ I₂ : Finset (Fin n)}
    (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) (hord : ∀ j ∈ I₁, ∀ l ∈ I₂, j ≤ l)
    {σ σ' : ℝ} (hσ : 0 < σ) (hσσ' : σ ≤ σ')
    (hmerge : ProbabilityTheory.weightedMean w (locationScaleY μ ε σ) I₂ <
      ProbabilityTheory.weightedMean w (locationScaleY μ ε σ) I₁) :
    ProbabilityTheory.weightedMean w (locationScaleY μ ε σ') I₂ <
      ProbabilityTheory.weightedMean w (locationScaleY μ ε σ') I₁ := by
  rw [pava_merge_condition_iff] at hmerge ⊢
  have hμ_le := ProbabilityTheory.le_weightedMean_of_forall_le hw hI₂ fun l hl ↦
    ProbabilityTheory.weightedMean_le_of_forall_le hw hI₁ fun j hj ↦ hμ (hord j hj l hl)
  have hε_pos := (mul_pos_iff_of_pos_left hσ).mp (lt_of_le_of_lt (sub_nonneg.mpr hμ_le) hmerge)
  exact lt_of_lt_of_le hmerge (mul_le_mul_of_nonneg_right hσσ' hε_pos.le)

/-- Pointwise sample-path monotonicity of `complexityNumber` in `σ > 0` (`Manuscript.tex:1227`).
-/
theorem complexityNumber_locationScale_antitone {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {μ : Fin n → ℝ} (hμ : Monotone μ) (ε : Fin n → ℝ) :
    AntitoneOn (fun σ ↦ complexityNumber w (locationScaleY μ ε σ)) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hle
  have hσ₁_pos : 0 < σ₁ := hσ₁; have hσ₂_pos : 0 < σ₂ := hσ₂; dsimp only
  rw [← complexityNumber_smul_pos w (locationScaleY μ ε σ₁) (inv_pos.mpr hσ₁_pos),
    ← complexityNumber_smul_pos w (locationScaleY μ ε σ₂) (inv_pos.mpr hσ₂_pos)]
  refine complexityNumber_le_of_monotone_sub hw fun i j hij ↦ ?_
  have hsub (k) : (σ₁⁻¹ • locationScaleY μ ε σ₁ - σ₂⁻¹ • locationScaleY μ ε σ₂) k =
      (σ₁⁻¹ - σ₂⁻¹) * μ k := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, locationScaleY_apply, mul_add]
    rw [← mul_assoc, inv_mul_cancel₀ hσ₁_pos.ne', one_mul, ← mul_assoc,
      inv_mul_cancel₀ hσ₂_pos.ne', one_mul]; ring
  rw [hsub i, hsub j]
  exact mul_le_mul_of_nonneg_left (hμ hij) (sub_nonneg.mpr (inv_anti₀ hσ₁_pos hle))

end PointwiseMonotonicity

/-! ### Continuity, Borel measurability, integrability, and Theorem 2.3 Part 1 -/

section ContinuityMeasurabilityAndPart1

/-- Continuity of `y ↦ isotoneLSE id w y j` on `Fin n → ℝ` from the finite min-max formula. -/
theorem continuous_isotoneLSE {n : ℕ} (w : Fin n → ℝ) (j : Fin n) :
    Continuous (fun y : Fin n → ℝ ↦ ProbabilityTheory.isotoneLSE id w y j) := by
  by_cases hw : ∀ k, 0 < w k
  · simp_rw [ProbabilityTheory.isotoneLSE_fin_eq_inf'_sup' hw]
    refine Continuous.finset_inf'_apply ⟨j, Finset.mem_Ici.mpr le_rfl⟩ fun b _ ↦
      Continuous.finset_sup'_apply ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun a _ ↦ ?_
    simp only [ProbabilityTheory.weightedMean_def]; refine Continuous.div_const ?_ _
    induction (Finset.Icc a b) using Finset.induction with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      have hfun : (fun y : Fin n → ℝ ↦ ∑ x ∈ insert k s, w x * y x) =
          fun y ↦ w k * y k + ∑ x ∈ s, w x * y x := funext fun y ↦ Finset.sum_insert hk
      rw [hfun]; exact (continuous_const.mul (continuous_apply k)).add ih
  · have h0 : (fun y : Fin n → ℝ ↦ ProbabilityTheory.isotoneLSE id w y j) = fun _ ↦ 0 :=
      funext fun y ↦ by rw [ProbabilityTheory.isotoneLSE_apply,
        ProbabilityTheory.antitoneLSE_of_not_forall_pos hw, Pi.zero_apply, neg_zero]
    rw [h0]; exact continuous_const

private inductive BlockSym (n : ℕ) : Type
  | single : Fin n → BlockSym n | merge : BlockSym n → BlockSym n → BlockSym n

private def BlockSym.encode {n : ℕ} : BlockSym n → ℕ
  | .single j => Nat.pair 0 j.1 | .merge a b => Nat.pair (a.encode + 1) b.encode

private theorem BlockSym.encode_injective {n : ℕ} :
    Function.Injective (BlockSym.encode (n := n)) := by
  intro x; induction x with
  | single => intro y hy; cases y with
    | single => exact congrArg BlockSym.single (Fin.ext (Nat.pair_eq_pair.mp hy).2)
    | merge => have := (Nat.pair_eq_pair.mp hy).1; omega
  | merge _ _ iha ihb => intro y hy; cases y with
    | single => have := (Nat.pair_eq_pair.mp hy).1; omega
    | merge => have hp := Nat.pair_eq_pair.mp hy
               exact congrArg₂ BlockSym.merge (iha (by omega)) (ihb hp.2)

private noncomputable def BlockSym.eval {n : ℕ} (w z : Fin n → ℝ) :
    BlockSym n → ProbabilityTheory.PavaBlock
  | .single j => ⟨j.1, j.1 + 1, w j, z j⟩ | .merge a b => (a.eval w z).merge (b.eval w z)

private theorem BlockSym.eval_weight {n : ℕ} (w z₁ z₂ : Fin n → ℝ) (s : BlockSym n) :
    (s.eval w z₁).weight = (s.eval w z₂).weight := by
  induction s with | single => rfl | merge _ _ iha ihb => simp [BlockSym.eval, iha, ihb]

private theorem BlockSym.measurable_eval_mean {n : ℕ} (w : Fin n → ℝ) (s : BlockSym n) :
    Measurable (fun z : Fin n → ℝ ↦ (s.eval w z).mean) := by
  induction s with
  | single j => exact measurable_pi_apply j
  | merge a b iha ihb =>
    rw [show (fun z : Fin n → ℝ ↦ ((BlockSym.merge a b).eval w z).mean) = fun z ↦
        ((a.eval w 0).weight * (a.eval w z).mean + (b.eval w 0).weight * (b.eval w z).mean) /
          ((a.eval w 0).weight + (b.eval w 0).weight) by
      ext z; simp only [BlockSym.eval, ProbabilityTheory.PavaBlock.merge_mean,
        BlockSym.eval_weight w z 0 a, BlockSym.eval_weight w z 0 b]]
    exact ((measurable_const.mul iha).add (measurable_const.mul ihb)).div_const _

private noncomputable def poolSym {n : ℕ} (w z : Fin n → ℝ) :
    List (BlockSym n) → BlockSym n → List (BlockSym n)
  | [], B => [B]
  | prev :: rest, B => if (prev.eval w z).mean ≤ (B.eval w z).mean then
      poolSym w z rest (BlockSym.merge prev B) else B :: prev :: rest

private noncomputable def runSym {n : ℕ} (w z : Fin n → ℝ) (blocks : List (BlockSym n)) :
    List (BlockSym n) := blocks.foldl (fun stk B ↦ (poolSym w z stk.reverse B).reverse) []

private theorem map_poolSym {n : ℕ} (w z : Fin n → ℝ) :
    ∀ (rev : List (BlockSym n)) (B : BlockSym n), (poolSym w z rev B).map (BlockSym.eval w z) =
      ProbabilityTheory.pavaPoolRev (rev.map (BlockSym.eval w z)) (B.eval w z)
  | [], _ => rfl
  | prev :: rest, B => by
    simp only [poolSym, List.map_cons, ProbabilityTheory.pavaPoolRev_cons]
    split_ifs <;> simp [map_poolSym, BlockSym.eval]

private theorem map_runSym {n : ℕ} (w z : Fin n → ℝ) (blocks : List (BlockSym n)) :
    (runSym w z blocks).map (BlockSym.eval w z) =
      ProbabilityTheory.pavaRunBlocks (blocks.map (BlockSym.eval w z)) := by
  induction blocks using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs B ih =>
    rw [show runSym w z (bs ++ [B]) = (poolSym w z (runSym w z bs).reverse B).reverse by
        simp [runSym], List.map_append, List.map_singleton,
      ProbabilityTheory.pavaRunBlocks_append_singleton, ← ih, List.map_reverse, map_poolSym,
      List.map_reverse, ProbabilityTheory.pavaPushBlock_def]

private theorem measurableSet_poolSym {n : ℕ} (w : Fin n → ℝ) :
    ∀ (rev : List (BlockSym n)) (B : BlockSym n) (L : List (BlockSym n)),
      MeasurableSet {z : Fin n → ℝ | poolSym w z rev B = L}
  | [], B, L => by by_cases h : [B] = L <;> simp [poolSym, h]
  | prev :: rest, B, L => by
    have hle := measurableSet_le (BlockSym.measurable_eval_mean w prev)
      (BlockSym.measurable_eval_mean w B)
    rw [show {z : Fin n → ℝ | poolSym w z (prev :: rest) B = L} =
        ({z | (prev.eval w z).mean ≤ (B.eval w z).mean} ∩
          {z | poolSym w z rest (BlockSym.merge prev B) = L}) ∪
        ({z | (prev.eval w z).mean ≤ (B.eval w z).mean}ᶜ ∩ {z | B :: prev :: rest = L}) by
      ext z; simp only [poolSym, Set.mem_union, Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]]
    refine (hle.inter (measurableSet_poolSym w rest (BlockSym.merge prev B) L)).union
      (hle.compl.inter ?_); by_cases h : B :: prev :: rest = L <;> simp [h]

private theorem measurableSet_runSym {n : ℕ} (w : Fin n → ℝ) (blocks : List (BlockSym n))
    (L : List (BlockSym n)) : MeasurableSet {z : Fin n → ℝ | runSym w z blocks = L} := by
  have : Countable (BlockSym n) := BlockSym.encode_injective.countable
  induction blocks using List.reverseRecOn generalizing L with
  | nil => simp only [runSym, List.foldl_nil]; by_cases h : ([] : List _) = L <;> simp [h]
  | append_singleton bs B ih =>
    rw [show {z : Fin n → ℝ | runSym w z (bs ++ [B]) = L} = ⋃ S : List (BlockSym n),
        {z | runSym w z bs = S} ∩ {z | poolSym w z S.reverse B = L.reverse} by
      ext z; simp [runSym, List.reverse_eq_iff]]
    exact MeasurableSet.iUnion fun S ↦
      (ih S).inter (measurableSet_poolSym w S.reverse B L.reverse)

/-- Borel measurability of `y ↦ complexityNumber w y` on `Fin n → ℝ`. -/
theorem measurable_complexityNumber {n : ℕ} (w : Fin n → ℝ) :
    Measurable (fun y : Fin n → ℝ ↦ complexityNumber w y) := by
  have : Countable (BlockSym n) := BlockSym.encode_injective.countable
  let singles : List (BlockSym n) := (List.finRange n).map BlockSym.single
  have hlen (y : Fin n → ℝ) : complexityNumber w y = (runSym w (-y) singles).length := by
    rw [complexityNumber_def, ProbabilityTheory.isotoneStandardPavaStack_eq_map_negMean,
      List.length_map, ProbabilityTheory.standardPavaStack_def,
      show ProbabilityTheory.singletonPavaBlocks w (-y) = singles.map (BlockSym.eval w (-y)) by
        simp only [singles, ProbabilityTheory.singletonPavaBlocks_def, List.map_map]; rfl,
      ← map_runSym, List.length_map]
  intro s _
  rw [show (fun y : Fin n → ℝ ↦ complexityNumber w y) ⁻¹' s = ⋃ L : List (BlockSym n),
      ⋃ (_ : L.length ∈ s), (fun y : Fin n → ℝ ↦ -y) ⁻¹' {z | runSym w z singles = L} by
    ext y; simp only [Set.mem_preimage, hlen y, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨runSym w (-y) singles, h, rfl⟩, fun ⟨L, hL, hEq⟩ ↦ hEq ▸ hL⟩]
  exact MeasurableSet.iUnion fun L ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_runSym w singles L).preimage measurable_neg

/-- Integrability of `(complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ)` on any finite
measure space when `ε` is measurable. -/
theorem integrable_complexityNumber_locationScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (w μ : Fin n → ℝ) {ε : Ω → Fin n → ℝ}
    (hε : Measurable ε) (σ : ℝ) :
    Integrable (fun ω ↦ (complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ)) P := by
  have hls : Measurable (fun e : Fin n → ℝ ↦ locationScaleY μ e σ) :=
    measurable_pi_iff.mpr fun i ↦ by
      simp_rw [locationScaleY_apply]
      exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  exact MeasureTheory.Integrable.of_mem_Icc 0 (n : ℝ)
    (measurable_from_top.comp ((measurable_complexityNumber w).comp (hls.comp hε))).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦
      ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (complexityNumber_le w (locationScaleY μ (ε ω) σ))⟩)

/-- **Theorem 2.3, Part 1** (`Manuscript.tex:373-377`): the expected complexity number of isotonic
regression in the location-scale model is decreasing in the noise scale `σ > 0`. -/
theorem expected_complexityNumber_antitone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {μ : Fin n → ℝ} (hμ : Monotone μ) {ε : Ω → Fin n → ℝ} (hε : Measurable ε) :
    AntitoneOn
      (fun σ ↦ ∫ ω, (complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ) ∂P) (Set.Ioi 0) :=
  fun _ hσ₁ _ hσ₂ hle ↦ MeasureTheory.integral_mono
    (integrable_complexityNumber_locationScale w μ hε _)
    (integrable_complexityNumber_locationScale w μ hε _) fun ω ↦
      Nat.cast_le.mpr (complexityNumber_locationScale_antitone hw hμ (ε ω) hσ₁ hσ₂ hle)

end ContinuityMeasurabilityAndPart1

/-! ### Full-support strict monotonicity (`Theorem 2.3, Part 2` and Remark, line 385) -/

section StrictMonotonicityAndCone

/-- Maximal complexity `complexityNumber w y = n` holds iff `y` is strictly increasing. -/
theorem complexityNumber_eq_card_iff_strictMono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) : complexityNumber w y = n ↔ StrictMono y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [complexityNumber_zero, true_iff]; exact fun i ↦ i.elim0
  · constructor
    · intro hcard i j hij
      have hlen : ∀ k : Fin (complexityNumber w y), blockRight w y k = blockLeft w y k + 1 := by
        have hpart : ∑ k : Fin (complexityNumber w y), (blockFinset w y k).card = n := by
          rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_blockFinset w y hne),
            show Finset.univ.biUnion (blockFinset w y) = Finset.univ by
              ext m; simpa using exists_mem_blockFinset w y m, Finset.card_univ, Fintype.card_fin]
        have hsum : ∑ k : Fin (complexityNumber w y), (blockRight w y k - blockLeft w y k) = n :=
          (Finset.sum_congr rfl fun k _ ↦ by
            rw [blockFinset_eq_finInterval,
              show ProbabilityTheory.finInterval n (blockLeft w y k) (blockRight w y k) =
                (Finset.Ico (blockLeft w y k) (blockRight w y k)).attachFin
                  (fun m hm ↦ lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 (blockRight_le w y k)) by
                ext m; simp [ProbabilityTheory.mem_finInterval_iff],
              Finset.card_attachFin, Nat.card_Ico]).trans hpart
        have hpos (k) : 1 ≤ blockRight w y k - blockLeft w y k := by
          have := blockLeft_lt_blockRight w y k; omega
        by_contra hnot; push Not at hnot; obtain ⟨k₀, hk₀⟩ := hnot
        have hlt := Finset.sum_lt_sum (fun k _ ↦ hpos k)
          ⟨k₀, Finset.mem_univ k₀, by have := hpos k₀; omega⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          hcard] at hlt; omega
      have hlse_eq : ProbabilityTheory.isotoneLSE (id : Fin n → Fin n) w y = y := by
        ext m; obtain ⟨k, hk⟩ := exists_mem_blockFinset w y m
        have := (mem_blockFinset_iff w y k m).mp hk; have := hlen k
        rw [isotoneLSE_eq_blockMean_of_mem hw y hk,
          ← weightedMean_blockFinset_eq_blockMean hw y k,
          show blockFinset w y k = {m} by
            ext m'; rw [mem_blockFinset_iff, Finset.mem_singleton, Fin.ext_iff]; omega,
          ProbabilityTheory.weightedMean_singleton y (hw m)]
      obtain ⟨ki, hki⟩ := exists_mem_blockFinset w y i
      obtain ⟨kj, hkj⟩ := exists_mem_blockFinset w y j
      have hk_lt : ki < kj := by
        have := (mem_blockFinset_iff w y ki i).mp hki
        have := (mem_blockFinset_iff w y kj j).mp hkj
        have := hlen ki; have : i.1 < j.1 := hij
        by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
        · omega
        · have := blockRight_le_blockLeft_of_lt w y hgt; omega
      rw [← hlse_eq, isotoneLSE_eq_blockMean_of_mem hw y hki,
        isotoneLSE_eq_blockMean_of_mem hw y hkj]
      exact strictMono_blockMean hw y hk_lt
    · intro hmono
      have hlse_eq : ProbabilityTheory.isotoneLSE (id : Fin n → Fin n) w y = y := by
        rw [ProbabilityTheory.isotoneLSE_def, ProbabilityTheory.antitoneLSE_eq_self_of_mem hw
          (ProbabilityTheory.neg_mem_antitoneCone_iff.mpr
            (ProbabilityTheory.mem_isotoneCone_iff_monotone.mpr hmono.monotone)), neg_neg]
      rw [complexityNumber_eq_one_add_card_jumps hn hw y, hlse_eq,
        show (Finset.univ.filter fun i : Fin (n - 1) ↦
            y ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ < y ⟨i.1 + 1, by omega⟩) =
          Finset.univ by ext i; simpa using hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)),
        Finset.card_univ, Fintype.card_fin]; omega

/-- The no-pooling open polyhedral cone `\tilde{A}_σ = {e ∈ ℝ^n | μ + σ e is strictly
increasing}` (`Manuscript.tex:1261`). -/
@[nolint defsWithUnderscore]
def noPoolingCone {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ) : Set (Fin n → ℝ) :=
  {e | StrictMono (locationScaleY μ e σ)}

theorem noPoolingCone_def {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ) :
    noPoolingCone μ σ = {e | StrictMono (locationScaleY μ e σ)} := by rfl

@[simp, grind =] theorem mem_noPoolingCone_iff {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ)
    (e : Fin n → ℝ) : e ∈ noPoolingCone μ σ ↔ StrictMono (locationScaleY μ e σ) := by rfl

/-- Exact scaling relation `\tilde{A}_σ = (1/σ) \tilde{A}_1` (`Manuscript.tex:1261`). -/
theorem noPoolingCone_eq_smul {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ) (e : Fin n → ℝ) :
    e ∈ noPoolingCone μ σ ↔ (σ • e) ∈ noPoolingCone μ 1 := by
  simp only [mem_noPoolingCone_iff, show locationScaleY μ (σ • e) 1 = locationScaleY μ e σ by
    ext i; simp only [locationScaleY_apply, Pi.smul_apply, smul_eq_mul, one_mul]]

/-- Monotonicity (nesting) of `noPoolingCone` in `σ > 0` when `μ` is monotone:
`σ ≤ σ'` implies `\tilde{A}_{σ'} ⊆ \tilde{A}_σ`. -/
theorem noPoolingCone_antitone {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ)
    {σ σ' : ℝ} (hσ : 0 < σ) (hle : σ ≤ σ') :
    noPoolingCone μ σ' ⊆ noPoolingCone μ σ := by
  intro e he i j hij
  have he' := he hij; simp only [locationScaleY_apply] at he' ⊢; have hμ_le := hμ hij.le
  rcases le_or_gt (e i) (e j) with hij_e | hji_e
  · rcases eq_or_lt_of_le hij_e with heq | hlt
    · rw [heq] at he' ⊢; linarith [lt_of_add_lt_add_right he']
    · nlinarith
  · have := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hji_e).le; linarith

/-- `noPoolingCone μ σ` is open in `Fin n → ℝ`. -/
theorem isOpen_noPoolingCone {n : ℕ} (μ : Fin n → ℝ) (σ : ℝ) : IsOpen (noPoolingCone μ σ) := by
  rw [show noPoolingCone μ σ = ⋂ (p : {p : Fin n × Fin n // p.1 < p.2}),
      {e : Fin n → ℝ | locationScaleY μ e σ p.1.1 < locationScaleY μ e σ p.1.2} by
    ext e; simp [mem_noPoolingCone_iff, StrictMono]]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt ?_ ?_ <;>
    · simp_rw [locationScaleY_apply]; exact continuous_const.add (continuous_const.mul
        (continuous_apply _))

/-- `noPoolingCone μ σ` is nonempty for `σ > 0` and monotone `μ` (e.g., `e i = i`). -/
theorem nonempty_noPoolingCone {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ) {σ : ℝ}
    (hσ : 0 < σ) : (noPoolingCone μ σ).Nonempty :=
  ⟨fun i ↦ (i.1 : ℝ), fun _ _ hij ↦ by
    simp only [locationScaleY_apply]
    exact add_lt_add_of_le_of_lt (hμ hij.le) (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hσ)⟩

/-- Under full-support noise, the no-pooling event `{ω | ε ω ∈ noPoolingCone μ σ}` has strictly
positive probability for every `σ > 0`. -/
theorem pos_measure_noPoolingCone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ) {ε : Ω → Fin n → ℝ} (hε : Measurable ε)
    (hsupp : (P.map ε).IsOpenPosMeasure) {σ : ℝ} (hσ : 0 < σ) :
    0 < P {ω | ε ω ∈ noPoolingCone μ σ} := by
  change 0 < P (ε ⁻¹' noPoolingCone μ σ)
  rw [← Measure.map_apply hε (isOpen_noPoolingCone μ σ).measurableSet]
  exact (isOpen_noPoolingCone μ σ).measure_pos (P.map ε) (nonempty_noPoolingCone hμ hσ)

private theorem exists_adj_lt_of_exists_lt {n : ℕ} {μ : Fin n → ℝ} (hμ : Monotone μ)
    (hμ_lt : ∃ i j : Fin n, μ i < μ j) :
    ∃ k : Fin n, ∃ hk : k.1 + 1 < n, μ k < μ ⟨k.1 + 1, hk⟩ := by
  obtain ⟨i, j, hij⟩ := hμ_lt
  have hij_lt : i < j := by by_contra hnot; exact not_lt_of_ge (hμ (not_lt.mp hnot)) hij
  by_contra hnone; push Not at hnone
  have hconst : ∀ d : ℕ, ∀ hid : i.1 + d < n, μ ⟨i.1 + d, hid⟩ ≤ μ i := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hid; exact le_trans (hnone ⟨i.1 + d, by omega⟩ hid) (ih (by omega))
  have hj_le := hconst (j.1 - i.1) (by omega)
  rw [show (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j from
    Fin.ext (Nat.add_sub_of_le (Fin.lt_def.mp hij_lt).le)] at hj_le
  exact not_lt_of_ge hj_le hij

/-- Strict monotonicity of `σ ↦ P {K(Y_σ) = n}` on `(0, ∞)` under full-support noise, allowing
ties between some (but not all) `μ_i` per the Remark at `Manuscript.tex:385`. -/
theorem strictAntiOn_measure_noPooling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {μ : Fin n → ℝ} (hμ : Monotone μ) (hμ_lt : ∃ i j : Fin n, μ i < μ j)
    {ε : Ω → Fin n → ℝ} (hε : Measurable ε) (hsupp : (P.map ε).IsOpenPosMeasure) :
    StrictAntiOn (fun σ ↦ P {ω | complexityNumber w (locationScaleY μ (ε ω) σ) = n})
      (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have hσ₁_pos : 0 < σ₁ := hσ₁; have hσ₂_pos : 0 < σ₂ := hσ₂; dsimp only
  have hcone_eq (σ) : {ω | complexityNumber w (locationScaleY μ (ε ω) σ) = n} =
      ε ⁻¹' noPoolingCone μ σ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_noPoolingCone_iff,
      complexityNumber_eq_card_iff_strictMono hw]
  rw [hcone_eq σ₁, hcone_eq σ₂, ← Measure.map_apply hε (isOpen_noPoolingCone μ σ₁).measurableSet,
    ← Measure.map_apply hε (isOpen_noPoolingCone μ σ₂).measurableSet]
  obtain ⟨k₀, hk₀, hμk⟩ := exists_adj_lt_of_exists_lt hμ hμ_lt
  let k₁ : Fin n := ⟨k₀.1 + 1, hk₀⟩; let Δ := μ k₁ - μ k₀; let d := (Δ / σ₂ + Δ / σ₁) / 2
  have hd_div := div_lt_div_of_pos_left (sub_pos.mpr hμk) hσ₁_pos hlt
  have hd₁ : σ₁ * d < Δ := (lt_div_iff₀' hσ₁_pos).mp (by dsimp only [d]; linarith)
  have hd₂ : Δ < σ₂ * d := (div_lt_iff₀' hσ₂_pos).mp (by dsimp only [d]; linarith)
  let e₀ : Fin n → ℝ := fun i ↦ if i.1 ≤ k₀.1 then (i.1 : ℝ) else (i.1 : ℝ) - (d + 1)
  let U : Set (Fin n → ℝ) :=
    noPoolingCone μ σ₁ ∩ {e : Fin n → ℝ | μ k₁ + σ₂ * e k₁ < μ k₀ + σ₂ * e k₀}
  have hek0 : e₀ k₀ = (k₀.1 : ℝ) := by simp [e₀]
  have hek1 : e₀ k₁ = (k₀.1 : ℝ) + 1 - (d + 1) := by
    simp only [e₀, k₁]; split_ifs with h <;> [omega; simp]
  have he₀_mem : e₀ ∈ U := by
    refine ⟨?_, by change μ k₁ + σ₂ * e₀ k₁ < μ k₀ + σ₂ * e₀ k₀; rw [hek0, hek1]; linarith⟩
    have hadj (m : Fin n) (hm : m.1 + 1 < n) :
        locationScaleY μ e₀ σ₁ m < locationScaleY μ e₀ σ₁ ⟨m.1 + 1, hm⟩ := by
      simp only [locationScaleY_apply]
      have hμm := hμ (Fin.mk_le_mk.mpr (Nat.le_succ m.1) : m ≤ ⟨m.1 + 1, hm⟩)
      by_cases hmk : m.1 + 1 ≤ k₀.1
      · have hm0 : m.1 ≤ k₀.1 := by omega
        simp only [e₀, hm0, hmk, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith
      · by_cases hm0 : m.1 ≤ k₀.1
        · rw [show (⟨m.1 + 1, hm⟩ : Fin n) = k₁ from Fin.ext (by simp [k₁]; omega),
            show m = k₀ from Fin.ext (by omega), hek0, hek1]; linarith
        · simp only [e₀, hm0, hmk, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith
    intro i j hij
    have hstep : ∀ t : ℕ, ∀ hit : i.1 + 1 + t < n,
        locationScaleY μ e₀ σ₁ i < locationScaleY μ e₀ σ₁ ⟨i.1 + 1 + t, hit⟩ := fun t ↦ by
      induction t with
      | zero => intro hit; exact hadj i hit
      | succ t ih =>
        intro hit; exact lt_trans (ih (by omega)) (hadj ⟨i.1 + 1 + t, by omega⟩ hit)
    rw [← show (⟨i.1 + 1 + (j.1 - i.1 - 1), by omega⟩ : Fin n) = j from
      Fin.ext (by dsimp; change i.1 < j.1 at hij; omega)]
    exact hstep (j.1 - i.1 - 1) (by omega)
  have hU_disj : Disjoint U (noPoolingCone μ σ₂) := Set.disjoint_left.mpr fun e heU he₂ ↦ by
    have h1 := he₂ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k₀.1) : k₀ < k₁)
    simp only [locationScaleY_apply] at h1; exact not_lt_of_ge h1.le heU.2
  have hU_pos : 0 < (P.map ε) U := ((isOpen_noPoolingCone μ σ₁).inter
    (isOpen_lt (continuous_const.add (continuous_const.mul (continuous_apply k₁)))
      (continuous_const.add (continuous_const.mul (continuous_apply k₀))))).measure_pos
      (P.map ε) ⟨e₀, he₀_mem⟩
  have hfin : (P.map ε) (noPoolingCone μ σ₂) ≠ ⊤ := by
    rw [Measure.map_apply hε (isOpen_noPoolingCone μ σ₂).measurableSet]; exact measure_ne_top P _
  calc (P.map ε) (noPoolingCone μ σ₂)
      < (P.map ε) (noPoolingCone μ σ₂) + (P.map ε) U := ENNReal.lt_add_right hfin hU_pos.ne'
    _ = (P.map ε) (U ∪ noPoolingCone μ σ₂) := by
        rw [add_comm, ← measure_union hU_disj (isOpen_noPoolingCone μ σ₂).measurableSet]
    _ ≤ (P.map ε) (noPoolingCone μ σ₁) := measure_mono (Set.union_subset Set.inter_subset_left
        (noPoolingCone_antitone hμ hσ₁_pos hlt.le))

/-- **Theorem 2.3, Part 2 (generalization allowing ties, Remark at `Manuscript.tex:385`)**:
if `μ` is monotone with at least two distinct values (`∃ i j, μ i < μ j`) and the noise has
full support on `ℝ^n`, then `σ ↦ E[K(Y_σ)]` is strictly decreasing on `(0, ∞)`. -/
theorem expected_complexityNumber_strictAnti_of_exists_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {μ : Fin n → ℝ} (hμ : Monotone μ) (hμ_lt : ∃ i j : Fin n, μ i < μ j)
    {ε : Ω → Fin n → ℝ} (hε : Measurable ε) (hsupp : (P.map ε).IsOpenPosMeasure) :
    StrictAntiOn
      (fun σ ↦ ∫ ω, (complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ) ∂P) (Set.Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have hσ₁_pos : 0 < σ₁ := hσ₁; have hσ₂_pos : 0 < σ₂ := hσ₂; dsimp only
  let K₁ : Ω → ℝ := fun ω ↦ (complexityNumber w (locationScaleY μ (ε ω) σ₁) : ℝ)
  let K₂ : Ω → ℝ := fun ω ↦ (complexityNumber w (locationScaleY μ (ε ω) σ₂) : ℝ)
  let S₁ : Set Ω := {ω | complexityNumber w (locationScaleY μ (ε ω) σ₁) = n}
  let S₂ : Set Ω := {ω | complexityNumber w (locationScaleY μ (ε ω) σ₂) = n}
  let E : Set Ω := S₁ \ S₂
  have hS_meas (σ) : MeasurableSet {ω | complexityNumber w (locationScaleY μ (ε ω) σ) = n} := by
    rw [show {ω | complexityNumber w (locationScaleY μ (ε ω) σ) = n} =
        ε ⁻¹' noPoolingCone μ σ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_noPoolingCone_iff,
        complexityNumber_eq_card_iff_strictMono hw]]
    exact hε (isOpen_noPoolingCone μ σ).measurableSet
  have hE_meas : MeasurableSet E := (hS_meas σ₁).diff (hS_meas σ₂)
  have hS₂_sub : S₂ ⊆ S₁ := fun ω hω ↦ by
    have hle := complexityNumber_locationScale_antitone hw hμ (ε ω) hσ₁_pos hσ₂_pos hlt.le
    have := complexityNumber_le w (locationScaleY μ (ε ω) σ₁); dsimp only at hle
    change complexityNumber w (locationScaleY μ (ε ω) σ₂) = n at hω
    change complexityNumber w (locationScaleY μ (ε ω) σ₁) = n; omega
  have hE_pos : 0 < P E := by
    rw [show E = S₁ \ S₂ from rfl, MeasureTheory.measure_sdiff hS₂_sub
      (hS_meas σ₂).nullMeasurableSet (measure_ne_top P S₂)]
    exact tsub_pos_of_lt (strictAntiOn_measure_noPooling hw hμ hμ_lt hε hsupp hσ₁ hσ₂ hlt)
  have hE_toReal_pos : 0 < (P E).toReal := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top P E)
  have hpt (ω) : K₂ ω + E.indicator (1 : Ω → ℝ) ω ≤ K₁ ω := by
    have hle := complexityNumber_locationScale_antitone hw hμ (ε ω) hσ₁_pos hσ₂_pos hlt.le
    dsimp only [K₁, K₂] at hle ⊢
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have h1 : complexityNumber w (locationScaleY μ (ε ω) σ₁) = n := hω.1
      have h2 : complexityNumber w (locationScaleY μ (ε ω) σ₂) ≠ n := hω.2
      have := complexityNumber_le w (locationScaleY μ (ε ω) σ₂)
      exact_mod_cast (by omega : complexityNumber w (locationScaleY μ (ε ω) σ₂) + 1 ≤
        complexityNumber w (locationScaleY μ (ε ω) σ₁))
    · rw [Set.indicator_of_notMem hω, add_zero]; exact Nat.cast_le.mpr hle
  have hK₁_int := integrable_complexityNumber_locationScale (P := P) w μ hε σ₁
  have hK₂_int := integrable_complexityNumber_locationScale (P := P) w μ hε σ₂
  have hind_int : Integrable (E.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hint := MeasureTheory.integral_mono (hK₂_int.add hind_int) hK₁_int hpt
  change (∫ ω, (K₂ ω + E.indicator (1 : Ω → ℝ) ω) ∂P) ≤ ∫ ω, K₁ ω ∂P at hint
  rw [MeasureTheory.integral_add hK₂_int hind_int,
    MeasureTheory.integral_indicator_one hE_meas, MeasureTheory.measureReal_def] at hint
  change (∫ ω, K₂ ω ∂P) + (P E).toReal ≤ ∫ ω, K₁ ω ∂P at hint; linarith

/-- **Theorem 2.3, Part 2** (`Manuscript.tex:373-377`): when `2 ≤ n`, `StrictMono μ`, and the
noise vector `ε` has full support on `ℝ^n`, `σ ↦ E[K(Y_σ)]` is strictly decreasing on `(0, ∞)`.
-/
theorem expected_complexityNumber_strictAnti {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {μ : Fin n → ℝ} (hμ : StrictMono μ) {ε : Ω → Fin n → ℝ}
    (hε : Measurable ε) (hsupp : (P.map ε).IsOpenPosMeasure) :
    StrictAntiOn
      (fun σ ↦ ∫ ω, (complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ) ∂P) (Set.Ioi 0) :=
  expected_complexityNumber_strictAnti_of_exists_lt hw hμ.monotone
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hμ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)⟩ hε hsupp

end StrictMonotonicityAndCone

/-! ### Non-degenerate intended-domain witness -/

section ConcreteGaussianWitness

/-- Standard `n`-dimensional i.i.d. standard Gaussian product measure on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def stdGaussianProductMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)

theorem stdGaussianProductMeasure_def (n : ℕ) :
    stdGaussianProductMeasure n =
      Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) := by rfl

theorem isProbabilityMeasure_stdGaussianProductMeasure (n : ℕ) :
    IsProbabilityMeasure (stdGaussianProductMeasure n) := by
  rw [stdGaussianProductMeasure_def]; infer_instance

theorem isOpenPosMeasure_stdGaussianProductMeasure (n : ℕ) :
    (stdGaussianProductMeasure n).IsOpenPosMeasure := by
  have : ∀ _ : Fin n, (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure := fun _ ↦
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [stdGaussianProductMeasure_def]; infer_instance

/-- Concrete witness instantiating all hypotheses of `Theorem 2.3` simultaneously on
`Ω = Fin 2 → ℝ` with standard Gaussian product noise, weights `![1, 2]`, and means `![0, 1]`. -/
theorem strictAntiOn_expected_complexityNumber_stdGaussian_fin_two :
    StrictAntiOn
      (fun σ ↦ ∫ ω : Fin 2 → ℝ,
        (complexityNumber (![1, 2] : Fin 2 → ℝ) (locationScaleY ![0, 1] ω σ) : ℝ)
          ∂stdGaussianProductMeasure 2)
      (Set.Ioi 0) := by
  have hprob := isProbabilityMeasure_stdGaussianProductMeasure 2
  have hsupp : ((stdGaussianProductMeasure 2).map id).IsOpenPosMeasure := by
    rw [Measure.map_id]; exact isOpenPosMeasure_stdGaussianProductMeasure 2
  have hw : ∀ j : Fin 2, (0 : ℝ) < ![1, 2] j :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hμ : StrictMono (![0, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact expected_complexityNumber_strictAnti (le_refl 2) hw hμ measurable_id hsupp

end ConcreteGaussianWitness

end Papers.arxiv_2301_02692
