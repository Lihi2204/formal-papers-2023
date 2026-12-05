module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403, https://arxiv.org/abs/2306.16403, DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16403.DyadicOrder
public import Papers.arxiv_2306_16403.FramedCompression
public import Papers.arxiv_2306_16403.WeakDependence
public import Papers.arxiv_2306_16403.FramedEstimate
public import Papers.arxiv_2306_16403.Compression
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Moment and Sub-Gaussian Bounds on Hyperrectangles

Formalizes the main theorem under standard Lean axioms by strong
induction on the hyperrectangle cardinality:

1. **Rectangle-intersection bridges for `psiFunc`**: `card_rectOne_inter_rectOne_pow`,
   `psiFunc_eq_rectOne`, `rectMaxLog_eq_toNat_sup'_floor_logb`, and the inductive contraction
   estimate `psiFunc_framePart_le`.
2. **Inductive bounds on zero-based rectangles**: `rectZero_lpNorm_le` (`2 ≤ p < ∞`) and
   `rectZero_subgaussian_le` (`p = ∞`), combining the framed estimate with coordinate compression
   over the frame slices `framePart δ i`.
3. **Main theorem on one-based rectangles**: `thm_mres_rect2_new_lp`, `thm_mres_rect2_new_subg`,
   and the explicit `⌊Real.logb 2 (N i)⌋` variants `thm_mres_rect2_new_lp_floor_logb` and
   `thm_mres_rect2_new_subg_floor_logb`.

## Main declarations

* `Papers.arxiv_2306_16403.card_rectOne_inter_rectOne_pow`,
  `Papers.arxiv_2306_16403.psiFunc_eq_rectOne`,
  `Papers.arxiv_2306_16403.psiFunc_framePart_le`
* `Papers.arxiv_2306_16403.rectZero_lpNorm_le`,
  `Papers.arxiv_2306_16403.rectZero_subgaussian_le`
* `Papers.arxiv_2306_16403.thm_mres_rect2_new_lp`,
  `Papers.arxiv_2306_16403.thm_mres_rect2_new_subg`,
  `Papers.arxiv_2306_16403.thm_mres_rect2_new_lp_floor_logb`,
  `Papers.arxiv_2306_16403.thm_mres_rect2_new_subg_floor_logb`

## Source correspondence

Source: `rev_bernoulli_dependentspatialsprocesses.tex`
(`arXiv:2306.16403`):

* `\label{eq:psi_func}`: `card_rectOne_inter_rectOne_pow`, `psiFunc_eq_rectOne`.
* `\label{eq:estpsi_01}`: `psiFunc_framePart_le`.
* `\label{subsec:FDIS}`: `rectZero_lpNorm_le`, `rectZero_subgaussian_le`.
* `\label{thm:mres_rect2_new}`: `thm_mres_rect2_new_lp`, `thm_mres_rect2_new_subg`,
  `thm_mres_rect2_new_lp_floor_logb`, `thm_mres_rect2_new_subg_floor_logb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16403

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Rectangle-intersection bridges and inductive contraction for `psiFunc` -/

section PsiBridges

/-- Cardinality of the intersection of the one-based dyadic cube `rectOne (fun _ ↦ 2 ^ k)` with
`rectOne N` equals the cardinality of `dyadicCellZero k ∩ rectZero N`. -/
theorem card_rectOne_inter_rectOne_pow {d : ℕ} (N : Fin d → ℕ) (k : ℕ) :
    (rectOne (fun _ : Fin d ↦ 2 ^ k) ∩ rectOne N).card =
      (dyadicCellZero k ∩ rectZero N).card := by
  have hinter :
      rectOne (fun _ : Fin d ↦ 2 ^ k) ∩ rectOne N = rectOne (fun i ↦ min (2 ^ k) (N i)) := by
    ext t
    simp only [Finset.mem_inter, mem_rectOne, Nat.cast_min]
    constructor
    · intro ⟨h1, h2⟩ i
      exact ⟨(h1 i).1, le_min (h1 i).2 (h2 i).2⟩
    · intro h
      exact ⟨fun i ↦ ⟨(h i).1, (h i).2.trans (min_le_left _ _)⟩,
        fun i ↦ ⟨(h i).1, (h i).2.trans (min_le_right _ _)⟩⟩
  rw [hinter, card_rectOne, card_dyadicCellZero_inter_rectZero]

/-- Rewrites `psiFunc M φ δ N` in terms of cardinalities of one-based rectangles `rectOne N` and
intersections `rectOne (fun _ ↦ 2 ^ k) ∩ rectOne N`. -/
theorem psiFunc_eq_rectOne {d : ℕ} (M : ℝ) (φ : ℝ → ℝ) (δ : ℕ → ℕ) (N : Fin d → ℕ) :
    psiFunc M φ δ N =
      2 * M * Real.sqrt ((rectOne N).card : ℝ) *
        (2 + ∑ k ∈ Finset.Icc 1 (rectMaxLog N + 1),
          φ ((δ (k - 1) : ℝ) + 1) *
            Real.sqrt ((rectOne (fun _ : Fin d ↦ 2 ^ k) ∩ rectOne N).card : ℝ)) := by
  rw [psiFunc_def, card_rectZero, ← card_rectOne N]
  simp_rw [card_rectOne_inter_rectOne_pow]

/-- For nonempty dimension `d` and positive sidelengths, `rectMaxLog N` equals the nonnegative
integer part of `sup_i ⌊log_2 (N i)⌋`. -/
theorem rectMaxLog_eq_toNat_sup'_floor_logb {d : ℕ} [NeZero d] {N : Fin d → ℕ}
    (hN : ∀ i, 1 ≤ N i) :
    rectMaxLog N =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⌊Real.logb 2 (N i : ℝ)⌋).toNat := by
  rw [← Int.toNat_natCast (rectMaxLog N), intCast_rectMaxLog_eq_sup'_floor_logb hN]

private lemma psiFunc_eq_factor_M {d : ℕ} (M : ℝ) (φ : ℝ → ℝ) (δ : ℕ → ℕ) (N : Fin d → ℕ) :
    psiFunc M φ δ N =
      2 * Real.sqrt ((rectZero N).card : ℝ) *
        (2 * M + ∑ k ∈ Finset.Icc 1 (rectMaxLog N + 1),
          M * φ ((δ (k - 1) : ℝ) + 1) *
            Real.sqrt ((dyadicCellZero k ∩ rectZero N).card : ℝ)) := by
  rw [psiFunc_def, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma rectMaxLog_mono_of_le {d : ℕ} {N' N : Fin d → ℕ} (h : ∀ j, N' j ≤ N j) :
    rectMaxLog N' ≤ rectMaxLog N := by
  rw [rectMaxLog_def]
  exact Finset.sup_le fun j _ ↦ (Nat.log_mono_right (h j)).trans (natLog_le_rectMaxLog N j)

/-- Contraction of `psiFunc` under passage to the compressed frame slice along coordinate `i`. -/
theorem psiFunc_framePart_le {d : ℕ} {N : Fin d → ℕ} {δ : ℕ → ℕ}
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2))
    (i : Fin d) {M : ℝ} {φ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ k ∈ Finset.Icc 1 (rectMaxLog N + 1), 0 ≤ M * φ ((δ (k - 1) : ℝ) + 1)) :
    let N' : Fin d → ℕ := fun j ↦ (framePartSlices N δ i j).card
    psiFunc M φ δ N' ≤ (1 / (2 * (d : ℝ))) * psiFunc M φ δ N := by
  intro N'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr i.pos
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hN'_le : ∀ j, N' j ≤ N j := fun j ↦ card_framePartSlices_le N δ i j
  have hmax_le : rectMaxLog N' ≤ rectMaxLog N := rectMaxLog_mono_of_le hN'_le
  have hcard_rect : ((rectZero N').card : ℝ) ≤ ((rectZero N).card : ℝ) / (4 * (d : ℝ) ^ 2) := by
    rw [card_rectZero]
    simp only [N']
    rw [← Fintype.card_piFinset, ← filter_framePart_eq_piFinset]
    exact card_rectZero_filter_framePart_le i hδ
  have hsqrt_rect :
      Real.sqrt ((rectZero N').card : ℝ) ≤
        (1 / (2 * (d : ℝ))) * Real.sqrt ((rectZero N).card : ℝ) := by
    have heq : ((rectZero N).card : ℝ) / (4 * (d : ℝ) ^ 2) =
        (1 / (2 * (d : ℝ))) ^ 2 * ((rectZero N).card : ℝ) := by
      field_simp
      ring
    calc Real.sqrt ((rectZero N').card : ℝ)
        ≤ Real.sqrt (((rectZero N).card : ℝ) / (4 * (d : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt hcard_rect
      _ = Real.sqrt ((1 / (2 * (d : ℝ))) ^ 2 * ((rectZero N).card : ℝ)) := by rw [heq]
      _ = (1 / (2 * (d : ℝ))) * Real.sqrt ((rectZero N).card : ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  let S' : ℝ :=
    2 * M + ∑ k ∈ Finset.Icc 1 (rectMaxLog N' + 1),
      M * φ ((δ (k - 1) : ℝ) + 1) * Real.sqrt ((dyadicCellZero k ∩ rectZero N').card : ℝ)
  let S : ℝ :=
    2 * M + ∑ k ∈ Finset.Icc 1 (rectMaxLog N + 1),
      M * φ ((δ (k - 1) : ℝ) + 1) * Real.sqrt ((dyadicCellZero k ∩ rectZero N).card : ℝ)
  have hIcc_sub : Finset.Icc 1 (rectMaxLog N' + 1) ⊆ Finset.Icc 1 (rectMaxLog N + 1) :=
    Finset.Icc_subset_Icc_right (Nat.add_le_add_right hmax_le 1)
  have hS'_nn : 0 ≤ S' := by
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
    exact mul_nonneg (hφ k (hIcc_sub hk)) (Real.sqrt_nonneg _)
  have hS'_le_S : S' ≤ S := by
    refine add_le_add le_rfl ?_
    calc ∑ k ∈ Finset.Icc 1 (rectMaxLog N' + 1),
          M * φ ((δ (k - 1) : ℝ) + 1) * Real.sqrt ((dyadicCellZero k ∩ rectZero N').card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (rectMaxLog N' + 1),
            M * φ ((δ (k - 1) : ℝ) + 1) * Real.sqrt ((dyadicCellZero k ∩ rectZero N).card : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (hφ k (hIcc_sub hk))
          exact_mod_cast (by
            rw [card_dyadicCellZero_inter_rectZero, card_dyadicCellZero_inter_rectZero]
            exact Finset.prod_le_prod fun j _ ↦ min_le_min_left (2 ^ k) (hN'_le j))
      _ ≤ ∑ k ∈ Finset.Icc 1 (rectMaxLog N + 1),
            M * φ ((δ (k - 1) : ℝ) + 1) * Real.sqrt ((dyadicCellZero k ∩ rectZero N).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun k hk _ ↦
            mul_nonneg (hφ k hk) (Real.sqrt_nonneg _)
  rw [psiFunc_eq_factor_M, psiFunc_eq_factor_M]
  change 2 * Real.sqrt ((rectZero N').card : ℝ) * S' ≤
    (1 / (2 * (d : ℝ))) * (2 * Real.sqrt ((rectZero N).card : ℝ) * S)
  calc 2 * Real.sqrt ((rectZero N').card : ℝ) * S'
      ≤ 2 * ((1 / (2 * (d : ℝ))) * Real.sqrt ((rectZero N).card : ℝ)) * S :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_rect zero_le_two) hS'_le_S hS'_nn
          (by positivity)
    _ = (1 / (2 * (d : ℝ))) * (2 * Real.sqrt ((rectZero N).card : ℝ) * S) := by ring

end PsiBridges

/-! ### Inductive proof on zero-based rectangles -/

section InductiveBounds

private lemma rectZero_card_eq_one_imp_eq_one {d : ℕ} {N : Fin d → ℕ}
    (hcard : (rectZero N).card = 1) (j : Fin d) : N j = 1 := by
  have hprod : ∏ k, N k = 1 := (card_rectZero N).symm.trans hcard
  have hpos : ∀ k, 1 ≤ N k := fun k ↦ Nat.pos_of_ne_zero fun hk ↦ by
    have h0 : ∏ m, N m = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    omega
  have hle : N j ≤ 1 := by
    calc N j = N j * 1 := (Nat.mul_one _).symm
      _ ≤ N j * ∏ k ∈ Finset.univ.erase j, N k :=
          Nat.mul_le_mul_left _ (Finset.one_le_prod fun k _ ↦ hpos k)
      _ = ∏ k, N k := Finset.mul_prod_erase Finset.univ N (Finset.mem_univ j)
      _ = 1 := hprod
  exact le_antisymm hle (hpos j)

private lemma rectZero_eq_singleton_zero_of_card_eq_one {d : ℕ} {N : Fin d → ℕ}
    (hcard : (rectZero N).card = 1) : rectZero N = {0} := by
  have h1 := rectZero_card_eq_one_imp_eq_one hcard
  ext t
  simp only [mem_rectZero, Finset.mem_singleton, funext_iff, Pi.zero_apply]
  exact forall_congr' fun j ↦ by have := h1 j; omega

private lemma four_mul_le_psiFunc_of_card_eq_one {d : ℕ} {M : ℝ} {φ : ℝ → ℝ} {δ : ℕ → ℕ}
    {N : Fin d → ℕ} (hcard : (rectZero N).card = 1)
    (hφ : ∀ k ∈ Finset.Icc 1 (rectMaxLog N + 1), 0 ≤ M * φ ((δ (k - 1) : ℝ) + 1)) :
    4 * M ≤ psiFunc M φ δ N := by
  rw [psiFunc_eq_factor_M, hcard, Nat.cast_one, Real.sqrt_one, mul_one]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (rectMaxLog N + 1),
      M * φ ((δ (k - 1) : ℝ) + 1) * Real.sqrt ((dyadicCellZero k ∩ rectZero N).card : ℝ) :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hφ k hk) (Real.sqrt_nonneg _)
  linarith

private lemma centeredSum_rectZero_eq_add_sum {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    (N : Fin d → ℕ) (δ : ℕ → ℕ) (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (ω : Ω) :
    centeredSum ((rectZero N).image natCastVec) X P ω =
      centeredSum (((rectZero N).filter (· ∈ framedSet δ)).image natCastVec) X P ω +
        ∑ i : Fin d,
          centeredSum (((rectZero N).filter (· ∈ framePart δ i)).image natCastVec) X P ω := by
  let A : Finset (Fin d → ℕ) := (rectZero N).filter (· ∈ framedSet δ)
  let B : Fin d → Finset (Fin d → ℕ) := fun i ↦ (rectZero N).filter (· ∈ framePart δ i)
  let f : (Fin d → ℕ) → ℝ := fun t ↦ X (natCastVec t) ω - ∫ ω', X (natCastVec t) ω' ∂P
  have hsum_img : ∀ S : Finset (Fin d → ℕ),
      centeredSum (S.image natCastVec) X P ω = ∑ t ∈ S, f t := fun S ↦ by
    rw [centeredSum_def, Finset.sum_image fun _ _ _ _ h ↦ natCastVec_injective h]
  have hunion : rectZero N = A ∪ Finset.univ.biUnion B := by
    ext t
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, A, B,
      Finset.mem_filter]
    refine ⟨fun htR ↦ ?_, fun h ↦ h.elim And.left fun ⟨_, hi⟩ ↦ hi.1⟩
    by_cases htF : t ∈ framedSet δ
    · exact Or.inl ⟨htR, htF⟩
    · have hcomp : t ∈ (framedSet δ)ᶜ := htF
      rw [compl_framedSet_eq_iUnion_framePart] at hcomp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcomp
      exact Or.inr ⟨i, htR, hi⟩
  have hdisj_AB : Disjoint A (Finset.univ.biUnion B) := by
    rw [Finset.disjoint_left]
    intro t htA htB
    rcases Finset.mem_biUnion.mp htB with ⟨i, _, htBi⟩
    exact (mem_framedSet.mp (Finset.mem_filter.mp htA).2 i)
      (mem_framePart.mp (Finset.mem_filter.mp htBi).2).2
  have hdisj_B : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint B := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t hti htj
    exact Set.disjoint_left.mp (pairwise_disjoint_framePart δ hij)
      (Finset.mem_filter.mp hti).2 (Finset.mem_filter.mp htj).2
  calc centeredSum ((rectZero N).image natCastVec) X P ω
      = ∑ t ∈ rectZero N, f t := hsum_img (rectZero N)
    _ = ∑ t ∈ A ∪ Finset.univ.biUnion B, f t := by rw [hunion]
    _ = (∑ t ∈ A, f t) + ∑ t ∈ Finset.univ.biUnion B, f t := Finset.sum_union hdisj_AB
    _ = (∑ t ∈ A, f t) + ∑ i : Fin d, ∑ t ∈ B i, f t := by rw [Finset.sum_biUnion hdisj_B]
    _ = centeredSum (A.image natCastVec) X P ω +
          ∑ i : Fin d, centeredSum ((B i).image natCastVec) X P ω := by
        rw [← hsum_img A]
        refine congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
        exact (hsum_img (B i)).symm

private lemma natCastVec_zero {d : ℕ} : natCastVec (d := d) 0 = 0 :=
  funext fun _ ↦ by simp [natCastVec_apply]

private lemma natCastVec_eq_fun {d : ℕ} :
    (natCastVec (d := d)) = fun t i ↦ (t i : ℤ) :=
  funext fun _ ↦ natCastVec_def _

private lemma sum_Icc_le_of_rectMaxLog_le {d : ℕ} {N' N : Fin d → ℕ} {δ : ℕ → ℕ}
    (hmax : rectMaxLog N' ≤ rectMaxLog N)
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2)) :
    ∑ k ∈ Finset.Icc 1 (rectMaxLog N'), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2) :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmax)
    fun _ _ _ ↦ by positivity).trans hδ

/-- Inductive $L^p$ moment bound on zero-based rectangles `rectZero N` for `2 ≤ p < ∞`. -/
theorem rectZero_lpNorm_le {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {δ : ℕ → ℕ} (hδ0 : δ 0 = 0)
    (hδ_mono : Monotone δ) {p M : ℝ} {φ : ℝ → ℝ} (hp : (2 : ℝ) ≤ p)
    {N : Fin d → ℕ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P (ENNReal.ofReal p) M φ)
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2)) :
    lpNorm (centeredSum ((rectZero N).image natCastVec) X P) (ENNReal.ofReal p) P ≤
      4 * Real.sqrt p * psiFunc M φ δ N := by
  have hp1_real : (1 : ℝ) ≤ p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1_real
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  refine Nat.strong_induction_on
    (motive := fun m ↦ ∀ (N : Fin d → ℕ), (rectZero N).card = m →
      ∀ (X : (Fin d → ℤ) → Ω → ℝ), IsWeakDep X P (ENNReal.ofReal p) M φ →
      (∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
        1 / (4 * (d : ℝ) ^ 2)) →
      lpNorm (centeredSum ((rectZero N).image natCastVec) X P) (ENNReal.ofReal p) P ≤
        4 * Real.sqrt p * psiFunc M φ δ N)
    (rectZero N).card (fun m ih N' hm X' hX' hδ' ↦ ?_) N rfl X hX hδ
  have hpsi_nn : 0 ≤ psiFunc M φ δ N' :=
    psiFunc_nonneg_of_mul_phi_nonneg hX'.M_nonneg fun _ _ ↦ hX'.mul_phi_nonneg (by positivity)
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm_gt
  · have hm_eq0 : (rectZero N').card = 0 := by omega
    have hrect0 : rectZero N' = ∅ := Finset.card_eq_zero.mp hm_eq0
    rw [hrect0, Finset.image_empty, centeredSum_empty, lpNorm_zero]
    exact mul_nonneg (by positivity) hpsi_nn
  · have hrect1 : rectZero N' = {0} := rectZero_eq_singleton_zero_of_card_eq_one hm
    have himg1 : (rectZero N').image natCastVec = {0} := by
      rw [hrect1, Finset.image_singleton, natCastVec_zero]
    have hcenter : centeredSum ((rectZero N').image natCastVec) X' P =
        fun ω ↦ X' 0 ω - ∫ ω', X' 0 ω' ∂P := by
      ext ω
      rw [himg1, centeredSum_singleton]
    rw [hcenter]
    have h1 : lpNorm (fun ω ↦ X' 0 ω - ∫ ω', X' 0 ω' ∂P) (ENNReal.ofReal p) P ≤ M :=
      hX'.centered_lpNorm_le hp1 0
    have h4M : 4 * M ≤ psiFunc M φ δ N' :=
      four_mul_le_psiFunc_of_card_eq_one hm fun _ _ ↦ hX'.mul_phi_nonneg (by positivity)
    have hM_psi : M ≤ psiFunc M φ δ N' := by linarith [hX'.M_nonneg]
    have hsqrt_p : 1 ≤ Real.sqrt p := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hp1_real
    calc lpNorm (fun ω ↦ X' 0 ω - ∫ ω', X' 0 ω' ∂P) (ENNReal.ofReal p) P
        ≤ M := h1
      _ ≤ psiFunc M φ δ N' := hM_psi
      _ ≤ 4 * Real.sqrt p * psiFunc M φ δ N' := by nlinarith
  · have hN'_pos : ∀ j, 1 ≤ N' j :=
      (rectZero_nonempty_iff N').mp (Finset.card_pos.mp (by omega))
    let A : Finset (Fin d → ℕ) := (rectZero N').filter (· ∈ framedSet δ)
    let B : Fin d → Finset (Fin d → ℕ) := fun i ↦ (rectZero N').filter (· ∈ framePart δ i)
    have hsplit : centeredSum ((rectZero N').image natCastVec) X' P =
        centeredSum (A.image natCastVec) X' P +
          ∑ i : Fin d, centeredSum ((B i).image natCastVec) X' P := by
      ext ω
      simp only [Pi.add_apply, Finset.sum_apply]
      exact centeredSum_rectZero_eq_add_sum N' δ X' P ω
    have hmemA : MemLp (centeredSum (A.image natCastVec) X' P) (ENNReal.ofReal p) P :=
      memLp_centeredSum _ fun t _ ↦ hX'.memLp t
    have hmemB : ∀ i : Fin d,
        MemLp (centeredSum ((B i).image natCastVec) X' P) (ENNReal.ofReal p) P := fun i ↦
      memLp_centeredSum _ fun t _ ↦ hX'.memLp t
    have htri : lpNorm (centeredSum ((rectZero N').image natCastVec) X' P) (ENNReal.ofReal p) P ≤
        lpNorm (centeredSum (A.image natCastVec) X' P) (ENNReal.ofReal p) P +
          ∑ i : Fin d, lpNorm (centeredSum ((B i).image natCastVec) X' P) (ENNReal.ofReal p) P := by
      rw [hsplit]
      exact (lpNorm_add_le hmemA hp1).trans
        (add_le_add le_rfl (lpNorm_sum_le (fun i _ ↦ hmemB i) hp1))
    have hA_bound : lpNorm (centeredSum (A.image natCastVec) X' P) (ENNReal.ofReal p) P ≤
        2 * Real.sqrt p * psiFunc M φ δ N' :=
      prop_framedestimate_01_lp hδ0 hδ_mono hp hX'
    have hB_bound : ∀ i : Fin d,
        lpNorm (centeredSum ((B i).image natCastVec) X' P) (ENNReal.ofReal p) P ≤
          4 * Real.sqrt p * ((1 / (2 * (d : ℝ))) * psiFunc M φ δ N') := by
      intro i
      let N'' : Fin d → ℕ := fun j ↦ (framePartSlices N' δ i j).card
      have hssub := compressRect_framePartSlices_ssubset_rectZero i hN'_pos hδ'
      have hm_lt : (rectZero N'').card < m := by
        rw [← hm, ← compressRect_def]
        exact Finset.card_lt_card hssub
      have hmax_le : rectMaxLog N'' ≤ rectMaxLog N' :=
        rectMaxLog_mono_of_le fun j ↦ card_framePartSlices_le N' δ i j
      have hδ'' := sum_Icc_le_of_rectMaxLog_le hmax_le hδ'
      have hX'' := isWeakDep_compressProcess (framePartSlices N' δ i) hp1 hX'
      have hB_eq : centeredSum ((B i).image natCastVec) X' P =
          centeredSum ((rectZero N'').image natCastVec)
            (compressProcess (framePartSlices N' δ i) X') P := by
        dsimp only [B]
        rw [filter_framePart_eq_piFinset, ← compressRect_def, natCastVec_eq_fun]
        exact (centeredSum_compressProcess_eq (framePartSlices N' δ i) X' P).symm
      rw [hB_eq]
      exact (ih (rectZero N'').card hm_lt N'' rfl _ hX'' hδ'').trans
        (mul_le_mul_of_nonneg_left
          (psiFunc_framePart_le hδ' i hX'.M_nonneg fun _ _ ↦ hX'.mul_phi_nonneg (by positivity))
          (by positivity))
    have hsumB : ∑ i : Fin d,
        lpNorm (centeredSum ((B i).image natCastVec) X' P) (ENNReal.ofReal p) P ≤
        2 * Real.sqrt p * psiFunc M φ δ N' := by
      calc ∑ i : Fin d, lpNorm (centeredSum ((B i).image natCastVec) X' P) (ENNReal.ofReal p) P
          ≤ ∑ _i : Fin d, 4 * Real.sqrt p * ((1 / (2 * (d : ℝ))) * psiFunc M φ δ N') :=
            Finset.sum_le_sum fun i _ ↦ hB_bound i
        _ = (d : ℝ) * (4 * Real.sqrt p * ((1 / (2 * (d : ℝ))) * psiFunc M φ δ N')) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * Real.sqrt p * psiFunc M φ δ N' := by
            field_simp
            ring
    calc lpNorm (centeredSum ((rectZero N').image natCastVec) X' P) (ENNReal.ofReal p) P
        ≤ lpNorm (centeredSum (A.image natCastVec) X' P) (ENNReal.ofReal p) P +
            ∑ i : Fin d,
              lpNorm (centeredSum ((B i).image natCastVec) X' P) (ENNReal.ofReal p) P := htri
      _ ≤ 2 * Real.sqrt p * psiFunc M φ δ N' + 2 * Real.sqrt p * psiFunc M φ δ N' :=
          add_le_add hA_bound hsumB
      _ = 4 * Real.sqrt p * psiFunc M φ δ N' := by ring

/-- Inductive sub-Gaussian bound on zero-based rectangles `rectZero N` for `p = ∞`. -/
theorem rectZero_subgaussian_le {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {δ : ℕ → ℕ} (hδ0 : δ 0 = 0)
    (hδ_mono : Monotone δ) {M : ℝ} {φ : ℝ → ℝ}
    {N : Fin d → ℕ} {X : (Fin d → ℤ) → Ω → ℝ}
    (hX : IsWeakDep X P ⊤ M φ)
    (hδ : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2)) :
    IsSubgaussian (centeredSum ((rectZero N).image natCastVec) X P) P ∧
      subgaussianNorm (centeredSum ((rectZero N).image natCastVec) X P) P ≤
        10 * psiFunc M φ δ N := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  refine Nat.strong_induction_on
    (motive := fun m ↦ ∀ (N : Fin d → ℕ), (rectZero N).card = m →
      ∀ (X : (Fin d → ℤ) → Ω → ℝ), IsWeakDep X P ⊤ M φ →
      (∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
        1 / (4 * (d : ℝ) ^ 2)) →
      IsSubgaussian (centeredSum ((rectZero N).image natCastVec) X P) P ∧
        subgaussianNorm (centeredSum ((rectZero N).image natCastVec) X P) P ≤
          10 * psiFunc M φ δ N)
    (rectZero N).card (fun m ih N' hm X' hX' hδ' ↦ ?_) N rfl X hX hδ
  have hpsi_nn : 0 ≤ psiFunc M φ δ N' :=
    psiFunc_nonneg_of_mul_phi_nonneg hX'.M_nonneg fun _ _ ↦ hX'.mul_phi_nonneg (by positivity)
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm_gt
  · have hm_eq0 : (rectZero N').card = 0 := by omega
    have hrect0 : rectZero N' = ∅ := Finset.card_eq_zero.mp hm_eq0
    rw [hrect0, Finset.image_empty, centeredSum_empty]
    refine ⟨isSubgaussian_zero P, ?_⟩
    rw [subgaussianNorm_zero]
    exact mul_nonneg (by norm_num) hpsi_nn
  · have hrect1 : rectZero N' = {0} := rectZero_eq_singleton_zero_of_card_eq_one hm
    have himg1 : (rectZero N').image natCastVec = {0} := by
      rw [hrect1, Finset.image_singleton, natCastVec_zero]
    have hcenter : centeredSum ((rectZero N').image natCastVec) X' P =
        fun ω ↦ X' 0 ω - ∫ ω', X' 0 ω' ∂P := by
      ext ω
      rw [himg1, centeredSum_singleton]
    rw [hcenter]
    set Z : Ω → ℝ := fun ω ↦ X' 0 ω - ∫ ω', X' 0 ω' ∂P
    have hZ_mem : MemLp Z ⊤ P := (hX'.memLp 0).sub (memLp_const _)
    have hZ_lp : lpNorm Z ⊤ P ≤ M := hX'.centered_lpNorm_le le_top 0
    have hZ_bound : ∀ᵐ ω ∂P, Z ω ∈ Set.Icc (-M) M := by
      filter_upwards [ae_le_lpNorm_exponent_top hZ_mem] with ω hω
      rw [Real.norm_eq_abs] at hω
      exact abs_le.mp (hω.trans hZ_lp)
    have hZ_mean : P[Z] = 0 := by
      dsimp only [Z]
      rw [integral_sub ((hX'.memLp 0).integrable le_top) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    have haz := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((hX'.measurable 0).sub measurable_const).aemeasurable hZ_bound hZ_mean
    have hproxy : (‖M - -M‖₊ / 2) ^ 2 = (⟨M ^ 2, sq_nonneg M⟩ : ℝ≥0) := by
      apply Subtype.ext
      change ((‖M - -M‖₊ / 2 : ℝ≥0) ^ 2 : ℝ) = M ^ 2
      push_cast
      rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul,
        abs_of_nonneg (mul_nonneg zero_le_two hX'.M_nonneg), mul_div_cancel_left₀ _ two_ne_zero]
    have haz' : HasSubgaussianMGF Z ⟨M ^ 2, sq_nonneg M⟩ P := hproxy ▸ haz
    have h4M : 4 * M ≤ psiFunc M φ δ N' :=
      four_mul_le_psiFunc_of_card_eq_one hm fun _ _ ↦ hX'.mul_phi_nonneg (by positivity)
    refine ⟨isSubgaussian_of_hasSubgaussianMGF haz', ?_⟩
    exact (subgaussianNorm_le_of_hasSubgaussianMGF hX'.M_nonneg haz').trans
      (by linarith [hX'.M_nonneg])
  · have hN'_pos : ∀ j, 1 ≤ N' j :=
      (rectZero_nonempty_iff N').mp (Finset.card_pos.mp (by omega))
    let A : Finset (Fin d → ℕ) := (rectZero N').filter (· ∈ framedSet δ)
    let B : Fin d → Finset (Fin d → ℕ) := fun i ↦ (rectZero N').filter (· ∈ framePart δ i)
    have hsplit : centeredSum ((rectZero N').image natCastVec) X' P =
        fun ω ↦ centeredSum (A.image natCastVec) X' P ω +
          ∑ i : Fin d, centeredSum ((B i).image natCastVec) X' P ω :=
      funext fun ω ↦ centeredSum_rectZero_eq_add_sum N' δ X' P ω
    have hA_res := prop_framedestimate_01_subg (N := N') hδ0 hδ_mono hX'
    have hB_res : ∀ i : Fin d,
        IsSubgaussian (centeredSum ((B i).image natCastVec) X' P) P ∧
          subgaussianNorm (centeredSum ((B i).image natCastVec) X' P) P ≤
            10 * ((1 / (2 * (d : ℝ))) * psiFunc M φ δ N') := by
      intro i
      let N'' : Fin d → ℕ := fun j ↦ (framePartSlices N' δ i j).card
      have hssub := compressRect_framePartSlices_ssubset_rectZero i hN'_pos hδ'
      have hm_lt : (rectZero N'').card < m := by
        rw [← hm, ← compressRect_def]
        exact Finset.card_lt_card hssub
      have hmax_le : rectMaxLog N'' ≤ rectMaxLog N' :=
        rectMaxLog_mono_of_le fun j ↦ card_framePartSlices_le N' δ i j
      have hδ'' := sum_Icc_le_of_rectMaxLog_le hmax_le hδ'
      have hX'' := isWeakDep_compressProcess (framePartSlices N' δ i) le_top hX'
      have hB_eq : centeredSum ((B i).image natCastVec) X' P =
          centeredSum ((rectZero N'').image natCastVec)
            (compressProcess (framePartSlices N' δ i) X') P := by
        dsimp only [B]
        rw [filter_framePart_eq_piFinset, ← compressRect_def, natCastVec_eq_fun]
        exact (centeredSum_compressProcess_eq (framePartSlices N' δ i) X' P).symm
      rw [hB_eq]
      obtain ⟨hsg_i, hnorm_i⟩ := ih (rectZero N'').card hm_lt N'' rfl _ hX'' hδ''
      exact ⟨hsg_i, hnorm_i.trans (mul_le_mul_of_nonneg_left
        (psiFunc_framePart_le hδ' i hX'.M_nonneg fun _ _ ↦ hX'.mul_phi_nonneg (by positivity))
        (by norm_num))⟩
    have hsum_sg :
        IsSubgaussian (fun ω ↦ ∑ i : Fin d, centeredSum ((B i).image natCastVec) X' P ω) P :=
      isSubgaussian_sum fun i _ ↦ (hB_res i).1
    have hsg : IsSubgaussian (centeredSum ((rectZero N').image natCastVec) X' P) P := by
      rw [hsplit]
      exact isSubgaussian_add hA_res.1 hsum_sg
    have hnorm_sum :
        subgaussianNorm
            (fun ω ↦ ∑ i : Fin d, centeredSum ((B i).image natCastVec) X' P ω) P ≤
          5 * psiFunc M φ δ N' := by
      calc subgaussianNorm (fun ω ↦ ∑ i : Fin d, centeredSum ((B i).image natCastVec) X' P ω) P
          ≤ ∑ i : Fin d, subgaussianNorm (centeredSum ((B i).image natCastVec) X' P) P :=
            subgaussianNorm_sum_le fun i _ ↦ (hB_res i).1
        _ ≤ ∑ _i : Fin d, 10 * ((1 / (2 * (d : ℝ))) * psiFunc M φ δ N') :=
            Finset.sum_le_sum fun i _ ↦ (hB_res i).2
        _ = (d : ℝ) * (10 * ((1 / (2 * (d : ℝ))) * psiFunc M φ δ N')) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = 5 * psiFunc M φ δ N' := by
            field_simp
            ring
    have hnorm : subgaussianNorm (centeredSum ((rectZero N').image natCastVec) X' P) P ≤
        10 * psiFunc M φ δ N' := by
      rw [hsplit]
      calc subgaussianNorm (fun ω ↦ centeredSum (A.image natCastVec) X' P ω +
            ∑ i : Fin d, centeredSum ((B i).image natCastVec) X' P ω) P
          ≤ subgaussianNorm (centeredSum (A.image natCastVec) X' P) P +
              subgaussianNorm
                (fun ω ↦ ∑ i : Fin d, centeredSum ((B i).image natCastVec) X' P ω) P :=
            subgaussianNorm_add_le hA_res.1 hsum_sg
        _ ≤ 5 * psiFunc M φ δ N' + 5 * psiFunc M φ δ N' := add_le_add hA_res.2 hnorm_sum
        _ = 10 * psiFunc M φ δ N' := by ring
    exact ⟨hsg, hnorm⟩

end InductiveBounds

/-! ### Main theorem on one-based hyperrectangles -/

section MainTheorem

/-- Main $L^p$ moment inequality on one-based hyperrectangles `rectOne N` for `2 ≤ p < ∞`. -/
theorem thm_mres_rect2_new_lp {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Fin d → ℕ} {δ : ℕ → ℕ}
    (hδ0 : δ 0 = 0) (hδ_mono : Monotone δ)
    (hδ_sum : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2))
    {p M : ℝ} {φ : ℝ → ℝ} (hp : (2 : ℝ) ≤ p)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : IsWeakDep X P (ENNReal.ofReal p) M φ) :
    lpNorm (centeredSum (rectOne N) X P) (ENNReal.ofReal p) P ≤
      4 * Real.sqrt p * psiFunc M φ δ N := by
  rw [centeredSum_rectOne_eq_shiftField,
    show (fun t : Fin d → ℕ ↦ fun i ↦ (t i : ℤ)) = natCastVec from
      funext fun _ ↦ (natCastVec_def _).symm]
  exact rectZero_lpNorm_le hδ0 hδ_mono hp (isWeakDep_shiftField hX) hδ_sum

/-- Main sub-Gaussian norm bound on one-based hyperrectangles `rectOne N` for `p = ∞`. -/
theorem thm_mres_rect2_new_subg {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Fin d → ℕ} {δ : ℕ → ℕ}
    (hδ0 : δ 0 = 0) (hδ_mono : Monotone δ)
    (hδ_sum : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2))
    {M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ} (hX : IsWeakDep X P ⊤ M φ) :
    IsSubgaussian (centeredSum (rectOne N) X P) P ∧
      subgaussianNorm (centeredSum (rectOne N) X P) P ≤ 10 * psiFunc M φ δ N := by
  rw [centeredSum_rectOne_eq_shiftField,
    show (fun t : Fin d → ℕ ↦ fun i ↦ (t i : ℤ)) = natCastVec from
      funext fun _ ↦ (natCastVec_def _).symm]
  exact rectZero_subgaussian_le hδ0 hδ_mono (isWeakDep_shiftField hX) hδ_sum

/-- Literal $L^p$ main bound on `rectOne N` with `N i ≥ 1`, `m(R) = sup_i ⌊log_2 (N i)⌋`, and
one-based dyadic cube intersections `rectOne (fun _ ↦ 2 ^ k) ∩ rectOne N`. -/
theorem thm_mres_rect2_new_lp_floor_logb {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Fin d → ℕ} (hN : ∀ i, 1 ≤ N i)
    {δ : ℕ → ℕ} (hδ0 : δ 0 = 0) (hδ_mono : Monotone δ)
    (hδ_sum : ∑ k ∈ Finset.Icc 1
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⌊Real.logb 2 (N i : ℝ)⌋).toNat,
        (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2))
    {p M : ℝ} {φ : ℝ → ℝ} (hp : (2 : ℝ) ≤ p)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : IsWeakDep X P (ENNReal.ofReal p) M φ) :
    let mR := (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⌊Real.logb 2 (N i : ℝ)⌋).toNat
    lpNorm (centeredSum (rectOne N) X P) (ENNReal.ofReal p) P ≤
      4 * Real.sqrt p * (2 * M * Real.sqrt ((rectOne N).card : ℝ) *
        (2 + ∑ k ∈ Finset.Icc 1 (mR + 1),
          φ ((δ (k - 1) : ℝ) + 1) *
            Real.sqrt ((rectOne (fun _ : Fin d ↦ 2 ^ k) ∩ rectOne N).card : ℝ))) := by
  intro mR
  have hmR : rectMaxLog N = mR := rectMaxLog_eq_toNat_sup'_floor_logb hN
  have hδ_sum' : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2) := by
    simpa only [mR, hmR] using hδ_sum
  have hbound := thm_mres_rect2_new_lp hδ0 hδ_mono hδ_sum' hp hX
  simpa only [psiFunc_eq_rectOne, hmR] using hbound

/-- Literal sub-Gaussian main bound on `rectOne N` with `N i ≥ 1`, `m(R) = sup_i ⌊log_2 (N i)⌋`,
and one-based dyadic cube intersections `rectOne (fun _ ↦ 2 ^ k) ∩ rectOne N`. -/
theorem thm_mres_rect2_new_subg_floor_logb {Ω : Type*} {d : ℕ} [NeZero d] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Fin d → ℕ} (hN : ∀ i, 1 ≤ N i)
    {δ : ℕ → ℕ} (hδ0 : δ 0 = 0) (hδ_mono : Monotone δ)
    (hδ_sum : ∑ k ∈ Finset.Icc 1
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⌊Real.logb 2 (N i : ℝ)⌋).toNat,
        (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / (4 * (d : ℝ) ^ 2))
    {M : ℝ} {φ : ℝ → ℝ} {X : (Fin d → ℤ) → Ω → ℝ} (hX : IsWeakDep X P ⊤ M φ) :
    let mR := (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⌊Real.logb 2 (N i : ℝ)⌋).toNat
    IsSubgaussian (centeredSum (rectOne N) X P) P ∧
      subgaussianNorm (centeredSum (rectOne N) X P) P ≤
        10 * (2 * M * Real.sqrt ((rectOne N).card : ℝ) *
          (2 + ∑ k ∈ Finset.Icc 1 (mR + 1),
            φ ((δ (k - 1) : ℝ) + 1) *
              Real.sqrt ((rectOne (fun _ : Fin d ↦ 2 ^ k) ∩ rectOne N).card : ℝ))) := by
  intro mR
  have hmR : rectMaxLog N = mR := rectMaxLog_eq_toNat_sup'_floor_logb hN
  have hδ_sum' : ∑ k ∈ Finset.Icc 1 (rectMaxLog N), (δ k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤
      1 / (4 * (d : ℝ) ^ 2) := by
    simpa only [mR, hmR] using hδ_sum
  have hbound := thm_mres_rect2_new_subg hδ0 hδ_mono hδ_sum' hX
  simpa only [psiFunc_eq_rectOne, hmR] using hbound

end MainTheorem

end Papers.arxiv_2306_16403
