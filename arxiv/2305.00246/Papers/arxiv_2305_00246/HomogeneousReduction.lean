module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00246.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2305_00246.Multinomial

/-!
# Reduction to Homogeneous RIFSs and Difference RIFSs

Formalizes Section 3 (with the Appendix proof in Section 9) and Proposition `\label{y46}` in
Section 4 of Michel Dekking, Károly Simon, Balázs Székely, and Nóra Szekeres,
*The interior of randomly perturbed self-similar sets on the line* (`arXiv:2305.00246`).

## Main declarations and source correspondence

- `\label{y89}`: `Papers.arxiv_2305_00246.exists_homogeneous_subRIFS` (approximation of any RIFS
  from below in attractor and similarity dimension by a uniform-length homogeneous subsystem
  `F.subsystem n hn U`, proved via `exists_multinomial_ge_farkas_peres_shmerkin`).
- `Papers.arxiv_2305_00246.subsystem_simDim_le`,
  `Papers.arxiv_2305_00246.subsystem_simDim_lt_of_ssubset`,
  `Papers.arxiv_2305_00246.exists_strictSubcritical_homogeneous_subRIFS`: refinement yielding a
  homogeneous subsystem with `1 / 2 < simDim < 1` from any RIFS with `1 / 2 < simDim ≤ 1`.
- `\label{y46}`: `Papers.arxiv_2305_00246.differenceRIFS`,
  `Papers.arxiv_2305_00246.differenceRIFS_r`,
  `Papers.arxiv_2305_00246.differenceRIFS_t`,
  `Papers.arxiv_2305_00246.differenceRIFS_θ`,
  `Papers.arxiv_2305_00246.differenceRIFS_φ`,
  `Papers.arxiv_2305_00246.differenceRIFS_simDim`,
  `Papers.arxiv_2305_00246.differenceRIFS_map_TWord`.

## Formalization Notes

See `README.md#formalization-notes` regarding the correlation across level-2 subtrees in
`\label{y46}`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2305_00246

/-! ### Homogeneous sub-RIFS reduction -/

private lemma exists_max_abs_r {L : ℕ} (hL : 0 < L) (F : RandomIFS L) :
    ∃ rmax : ℝ, 0 < rmax ∧ rmax < 1 ∧ ∀ i : Fin L, |F.r i| ≤ rmax := by
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |F.r i|), ?_, ?_,
    fun i ↦ Finset.le_sup' (f := fun j ↦ |F.r j|) (Finset.mem_univ i)⟩
  · exact lt_of_lt_of_le (abs_pos.2 (F.r_ne_zero ⟨0, hL⟩))
      (Finset.le_sup' (f := fun j ↦ |F.r j|) (Finset.mem_univ ⟨0, hL⟩))
  · exact (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ F.abs_r_lt_one i

private lemma rWord_ofFn_eq_prod_pow {L k : ℕ} (F : RandomIFS L) {counts : Fin L → ℕ}
    {w : Fin k → Fin L} (hw : w ∈ multinomialWordSet k counts) :
    F.rWord (List.ofFn w) = ∏ l : Fin L, (F.r l) ^ (counts l) := by
  have h1 : F.rWord (List.ofFn w) = ∏ j : Fin k, F.r (w j) := by
    rw [RandomIFS.rWord_def, List.map_ofFn, List.prod_ofFn]; rfl
  rw [h1, ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := w) (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ F.r (w j))]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hcard := (mem_multinomialWordSet.1 hw) l
  rw [Finset.prod_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]),
    Finset.prod_const, hcard]

private lemma list_ofFn_split {L k : ℕ} (u : Fin (2 * k) → Fin L) :
    List.ofFn u =
      List.ofFn (fun j : Fin k ↦ u ⟨j.1, by omega⟩) ++
        List.ofFn (fun j : Fin k ↦ u ⟨k + j.1, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_
  rw [List.getElem_append]; split_ifs with hlt
  · simp only [List.getElem_ofFn]
  · simp only [List.length_ofFn, List.getElem_ofFn] at hlt ⊢
    exact congrArg u (Fin.ext (by dsimp; omega))

private lemma card_pair_multinomial {L k : ℕ} (counts : Fin L → ℕ) :
    (Finset.univ.filter fun u : Fin (2 * k) → Fin L ↦
      (fun j : Fin k ↦ u ⟨j.1, by omega⟩) ∈ multinomialWordSet k counts ∧
      (fun j : Fin k ↦ u ⟨k + j.1, by omega⟩) ∈ multinomialWordSet k counts).card =
      (multinomialWordSet k counts).card ^ 2 := by
  classical
  let U : Finset (Fin (2 * k) → Fin L) := Finset.univ.filter fun u ↦
    (fun j : Fin k ↦ u ⟨j.1, by omega⟩) ∈ multinomialWordSet k counts ∧
    (fun j : Fin k ↦ u ⟨k + j.1, by omega⟩) ∈ multinomialWordSet k counts
  let toPair : U → multinomialWordSet k counts × multinomialWordSet k counts := fun u ↦
    (⟨fun j ↦ u.1 ⟨j.1, by omega⟩, (Finset.mem_filter.1 u.2).2.1⟩,
     ⟨fun j ↦ u.1 ⟨k + j.1, by omega⟩, (Finset.mem_filter.1 u.2).2.2⟩)
  let fromPair : multinomialWordSet k counts × multinomialWordSet k counts → U := fun p ↦
    ⟨fun m ↦ if hm : m.1 < k then p.1.1 ⟨m.1, hm⟩ else p.2.1 ⟨m.1 - k, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by
          dsimp only
          have h1 : (fun j : Fin k ↦
              if hm : j.1 < k then p.1.1 ⟨j.1, hm⟩ else p.2.1 ⟨j.1 - k, by omega⟩) =
              p.1.1 := funext fun j ↦ by
            split_ifs with hm
            · rfl
            · exact absurd j.2 hm
          rw [h1]; exact p.1.2,
        by
          dsimp only
          have h2 : (fun j : Fin k ↦
              if hm : k + j.1 < k then p.1.1 ⟨k + j.1, hm⟩ else p.2.1 ⟨k + j.1 - k, by omega⟩) =
              p.2.1 := funext fun j ↦ by
            split_ifs with hm
            · omega
            · exact congrArg p.2.1 (Fin.ext (by dsimp; omega))
          rw [h2]; exact p.2.2⟩⟩
  have hequiv : U ≃ multinomialWordSet k counts × multinomialWordSet k counts :=
    { toFun := toPair
      invFun := fromPair
      left_inv := fun u ↦ Subtype.ext (funext fun m ↦ by
        dsimp only [fromPair, toPair]; split_ifs with hm
        · rfl
        · exact congrArg u.1 (Fin.ext (by dsimp; omega)))
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (funext fun j ↦ by
          dsimp only [fromPair, toPair]; split_ifs with hm
          · rfl
          · exact absurd j.2 hm))
        (Subtype.ext (funext fun j ↦ by
          dsimp only [fromPair, toPair]; split_ifs with hm
          · omega
          · exact congrArg p.2.1 (Fin.ext (by dsimp; omega)))) }
  have hcard := Fintype.card_congr hequiv
  rwa [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, ← sq] at hcard

/-- **Proposition `\label{y89}`**: For every RIFS `F` (`0 < L`) and `ε > 0`, there exist a word
length `n ≥ 1`, a nonempty subset `U ⊆ (Fin n → Fin L)`, and a uniform positive contraction ratio
`a ∈ (0, 1)` such that the subsystem `F.subsystem n hn U` satisfies `(F.subsystem n hn U).r j = a`
for all `j`, `C_{F_U} ⊆ C_F` on `F.goodSampleSet`, and `s(F) - ε < s(F_U)`. -/
theorem exists_homogeneous_subRIFS {L : ℕ} (hL : 0 < L) (F : RandomIFS L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (hn : 0 < n) (U : Finset (Fin n → Fin L)) (a : ℝ),
      U.Nonempty ∧ 0 < a ∧ a < 1 ∧ (∀ j, (F.subsystem n hn U).r j = a) ∧
      (∀ ω ∈ F.goodSampleSet,
        (F.subsystem n hn U).attractor (F.subsystemMap n U ω) ⊆ F.attractor ω) ∧
      F.simDim - ε < (F.subsystem n hn U).simDim := by
  by_cases hsneg : F.simDim - ε < 0
  · let w0 : Fin 2 → Fin L := fun _ ↦ ⟨0, hL⟩
    let U : Finset (Fin 2 → Fin L) := {w0}
    let a : ℝ := (F.r ⟨0, hL⟩) ^ 2
    have ha0 : 0 < a := sq_pos_of_ne_zero (F.r_ne_zero ⟨0, hL⟩)
    have ha1 : a < 1 := by
      rw [show a = |F.r ⟨0, hL⟩| ^ 2 from (sq_abs _).symm]
      exact pow_lt_one₀ (abs_nonneg _) (F.abs_r_lt_one ⟨0, hL⟩) (by norm_num)
    refine ⟨2, by norm_num, U, a, Finset.singleton_nonempty w0, ha0, ha1, fun j ↦ ?_,
      fun ω hω ↦ F.subsystem_attractor_subset 2 (by norm_num) U hω,
      lt_of_lt_of_le hsneg (F.subsystem 2 (by norm_num) U).simDim_nonneg⟩
    have hj : (U.equivFin.symm j).1 = w0 := Finset.mem_singleton.1 (U.equivFin.symm j).2
    change F.rWord (List.ofFn (U.equivFin.symm j).1) = a
    rw [hj, RandomIFS.rWord_def, List.map_ofFn, List.prod_ofFn]
    simp [a, w0, sq]
  · push Not at hsneg
    let p : Fin L → ℝ := fun i ↦ |F.r i| ^ F.simDim
    have hp_pos : ∀ i, 0 < p i := fun i ↦ Real.rpow_pos_of_pos (abs_pos.2 (F.r_ne_zero i)) _
    have hp_sum : ∑ i, p i = 1 := F.sum_abs_r_rpow_simDim hL
    obtain ⟨C, hC_pos, hFPS⟩ := exists_multinomial_ge_farkas_peres_shmerkin hL p hp_pos hp_sum
    obtain ⟨rmax, hrmax_pos, hrmax_lt, hrmax_le⟩ := exists_max_abs_r hL F
    let q : ℝ := rmax ^ (2 * ε)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos hrmax_pos (2 * ε)
    have hq_lt : q < 1 := Real.rpow_lt_one hrmax_pos.le hrmax_lt (by positivity)
    have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ L * q ^ k) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one L hq_pos.le hq_lt
    obtain ⟨k0, hk0⟩ :=
      Filter.eventually_atTop.1 ((tendsto_order.1 htend).2 (C ^ 2) (sq_pos_of_pos hC_pos))
    let k : ℕ := max k0 1
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right k0 1)
    have hk2_pos : 0 < 2 * k := by omega
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
    obtain ⟨counts, hcounts_sum, hcard_ge⟩ := hFPS k hk_pos
    let U : Finset (Fin (2 * k) → Fin L) := Finset.univ.filter fun u ↦
      (fun j : Fin k ↦ u ⟨j.1, by omega⟩) ∈ multinomialWordSet k counts ∧
      (fun j : Fin k ↦ u ⟨k + j.1, by omega⟩) ∈ multinomialWordSet k counts
    let b : ℝ := ∏ l : Fin L, |F.r l| ^ counts l
    have hb_pos : 0 < b := Finset.prod_pos fun l _ ↦ pow_pos (abs_pos.2 (F.r_ne_zero l)) _
    have hb_le : b ≤ rmax ^ k := by
      calc b ≤ ∏ l : Fin L, rmax ^ counts l := Finset.prod_le_prod₀
            (fun l _ ↦ pow_nonneg (abs_nonneg _) _)
            (fun l _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hrmax_le l) _)
        _ = rmax ^ (∑ l : Fin L, counts l) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = rmax ^ k := by rw [hcounts_sum]
    let a : ℝ := b ^ 2
    have ha_pos : 0 < a := sq_pos_of_pos hb_pos
    have ha_le : a ≤ rmax ^ (2 * k) := by
      rw [show a = b ^ 2 from rfl, show 2 * k = k * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ hb_pos.le hb_le 2
    have ha_lt : a < 1 := lt_of_le_of_lt ha_le (pow_lt_one₀ hrmax_pos.le hrmax_lt hk2_pos.ne')
    have hr_eq : ∀ j : Fin U.card, (F.subsystem (2 * k) hk2_pos U).r j = a := by
      intro j
      have hj : (U.equivFin.symm j).1 ∈ U := (U.equivFin.symm j).2
      have hj1 := (Finset.mem_filter.1 hj).2.1
      have hj2 := (Finset.mem_filter.1 hj).2.2
      change F.rWord (List.ofFn (U.equivFin.symm j).1) = a
      rw [list_ofFn_split, F.rWord_append, rWord_ofFn_eq_prod_pow F hj1,
        rWord_ofFn_eq_prod_pow F hj2, ← sq, ← Finset.prod_pow]
      have hsq : ∀ l : Fin L, (F.r l ^ counts l) ^ 2 = (|F.r l| ^ counts l) ^ 2 := fun l ↦ by
        rw [← pow_mul, mul_comm (counts l) 2, pow_mul, ← sq_abs, ← pow_mul, mul_comm 2 (counts l),
          pow_mul]
      simp_rw [hsq]
      rw [Finset.prod_pow]
    have hprod_p_eq : ∏ i : Fin L, (p i) ^ (-(counts i : ℤ)) = b ^ (-F.simDim) := by
      have hterm :
          ∀ i : Fin L, (p i) ^ (-(counts i : ℤ)) = (|F.r i| ^ counts i) ^ (-F.simDim) := by
        intro i
        have hpos_i : 0 < |F.r i| := abs_pos.2 (F.r_ne_zero i)
        rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (p i), ← Real.rpow_neg (hp_pos i).le,
          show p i = |F.r i| ^ F.simDim from rfl, ← Real.rpow_mul hpos_i.le,
          ← Real.rpow_natCast |F.r i|, ← Real.rpow_mul hpos_i.le]
        congr 1; ring
      simp_rw [hterm]
      exact Real.finsetProd_rpow Finset.univ (fun i ↦ |F.r i| ^ counts i)
        (fun i _ ↦ pow_nonneg (abs_nonneg _) _) (-F.simDim)
    have hcard_sq_ge :
        C ^ 2 * (k : ℝ) ^ (-(L : ℝ)) * a ^ (-F.simDim) ≤ (U.card : ℝ) := by
      have hU_eq : (U.card : ℝ) = ((multinomialWordSet k counts).card : ℝ) ^ 2 := by
        exact_mod_cast card_pair_multinomial counts
      have hpow_k : ((k : ℝ) ^ (-(L : ℝ) / 2)) ^ 2 = (k : ℝ) ^ (-(L : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_real_pos.le]
        congr 1; ring
      have hpow_b : (b ^ (-F.simDim)) ^ 2 = a ^ (-F.simDim) := by
        rw [show a = b ^ 2 from rfl, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb_pos.le,
          ← Real.rpow_natCast (b ^ (-F.simDim)) 2, ← Real.rpow_mul hb_pos.le]
        congr 1; ring
      have hbase_nn :
          0 ≤ C * (k : ℝ) ^ (-(L : ℝ) / 2) * (∏ i : Fin L, (p i) ^ (-(counts i : ℤ))) := by
        positivity
      calc C ^ 2 * (k : ℝ) ^ (-(L : ℝ)) * a ^ (-F.simDim)
          = (C * (k : ℝ) ^ (-(L : ℝ) / 2) * b ^ (-F.simDim)) ^ 2 := by
            rw [mul_pow, mul_pow, hpow_k, hpow_b]
        _ = (C * (k : ℝ) ^ (-(L : ℝ) / 2) * ∏ i : Fin L, (p i) ^ (-(counts i : ℤ))) ^ 2 := by
            rw [hprod_p_eq]
        _ ≤ ((multinomialWordSet k counts).card : ℝ) ^ 2 := pow_le_pow_left₀ hbase_nn hcard_ge 2
        _ = (U.card : ℝ) := hU_eq.symm
    have hq_pow_eq : (rmax ^ (2 * k : ℕ)) ^ (-ε) = (q ^ k)⁻¹ := by
      rw [← Real.rpow_natCast rmax (2 * k), ← Real.rpow_mul hrmax_pos.le,
        show q = rmax ^ (2 * ε) from rfl, ← Real.rpow_natCast (rmax ^ (2 * ε)) k,
        ← Real.rpow_mul hrmax_pos.le, ← Real.rpow_neg hrmax_pos.le]
      congr 1; push_cast; ring
    have ha_rpow_ge : (q ^ k)⁻¹ ≤ a ^ (-ε) := by
      rw [← hq_pow_eq]
      exact Real.rpow_le_rpow_of_nonpos ha_pos ha_le (by linarith)
    have hkq_lt : (k : ℝ) ^ L * q ^ k < C ^ 2 := hk0 k (le_max_left k0 1)
    have hmain_gt : 1 < C ^ 2 * (k : ℝ) ^ (-(L : ℝ)) * (q ^ k)⁻¹ := by
      have h1 : (k : ℝ) ^ (-(L : ℝ)) = ((k : ℝ) ^ L)⁻¹ := by
        rw [Real.rpow_neg hk_real_pos.le, Real.rpow_natCast]
      have hpos1 : 0 < (k : ℝ) ^ L * q ^ k := mul_pos (pow_pos hk_real_pos L) (pow_pos hq_pos k)
      rw [h1, mul_assoc, ← mul_inv, lt_mul_inv_iff₀ hpos1, one_mul]
      linarith
    have hmoran_gt : 1 < (U.card : ℝ) * a ^ (F.simDim - ε) := by
      have hexp : a ^ (-ε) = a ^ (-F.simDim) * a ^ (F.simDim - ε) := by
        rw [← Real.rpow_add ha_pos]; congr 1; ring
      calc (1 : ℝ) < C ^ 2 * (k : ℝ) ^ (-(L : ℝ)) * (q ^ k)⁻¹ := hmain_gt
        _ ≤ C ^ 2 * (k : ℝ) ^ (-(L : ℝ)) * a ^ (-ε) := by gcongr
        _ = (C ^ 2 * (k : ℝ) ^ (-(L : ℝ)) * a ^ (-F.simDim)) * a ^ (F.simDim - ε) := by
            rw [hexp]; ring
        _ ≤ (U.card : ℝ) * a ^ (F.simDim - ε) := by gcongr
    have hU_ne : U.Nonempty := by
      by_contra hU_empty
      rw [Finset.not_nonempty_iff_eq_empty.1 hU_empty, Finset.card_empty] at hmoran_gt
      simp at hmoran_gt
      linarith
    have hU_pos : 0 < U.card := hU_ne.card_pos
    refine ⟨2 * k, hk2_pos, U, a, hU_ne, ha_pos, ha_lt, hr_eq,
      fun ω hω ↦ F.subsystem_attractor_subset (2 * k) hk2_pos U hω, ?_⟩
    rw [(F.subsystem (2 * k) hk2_pos U).lt_simDim_iff hU_pos]
    simpa [hr_eq, abs_of_pos ha_pos] using hmoran_gt

private lemma sum_abs_rWord_fin_rpow {L n : ℕ} (F : RandomIFS L) (s : ℝ) :
    ∑ w : Fin n → Fin L, |F.rWord (List.ofFn w)| ^ s = (∑ i : Fin L, |F.r i| ^ s) ^ n := by
  have hprod : ∀ w : Fin n → Fin L,
      |F.rWord (List.ofFn w)| ^ s = ∏ k : Fin n, |F.r (w k)| ^ s := by
    intro w
    rw [show F.rWord (List.ofFn w) = ∏ k : Fin n, F.r (w k) by
        rw [RandomIFS.rWord_def, List.map_ofFn, List.prod_ofFn]; rfl,
      Finset.abs_prod]
    classical
    refine Finset.induction_on Finset.univ (by simp) fun a t ha ih ↦ ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _), ih]
  simp_rw [hprod]
  simpa using (Fintype.prod_sum (fun (_ : Fin n) (i : Fin L) ↦ |F.r i| ^ s)).symm

private lemma sum_subsystem_abs_r_rpow {L n : ℕ} (F : RandomIFS L) (hn : 0 < n)
    (U : Finset (Fin n → Fin L)) (s : ℝ) :
    ∑ j : Fin U.card, |(F.subsystem n hn U).r j| ^ s =
      ∑ u ∈ U, |F.rWord (List.ofFn u)| ^ s := by
  change ∑ j : Fin U.card, |F.rWord (List.ofFn (U.equivFin.symm j).1)| ^ s = _
  rw [Fintype.sum_equiv U.equivFin.symm _ (fun u : U ↦ |F.rWord (List.ofFn u.1)| ^ s)
    (fun _ ↦ rfl)]
  exact Finset.sum_coe_sort U (fun u ↦ |F.rWord (List.ofFn u)| ^ s)

/-- Any nonempty level-`n` subsystem has similarity dimension at most `F.simDim`. -/
theorem subsystem_simDim_le {L : ℕ} (hL : 0 < L) (F : RandomIFS L) (n : ℕ) (hn : 0 < n)
    {U : Finset (Fin n → Fin L)} (hU : U.Nonempty) :
    (F.subsystem n hn U).simDim ≤ F.simDim := by
  have hle : ∑ j : Fin U.card, |(F.subsystem n hn U).r j| ^ F.simDim ≤ 1 := by
    rw [sum_subsystem_abs_r_rpow F hn U F.simDim]
    calc ∑ u ∈ U, |F.rWord (List.ofFn u)| ^ F.simDim
        ≤ ∑ u : Fin n → Fin L, |F.rWord (List.ofFn u)| ^ F.simDim :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      _ = (∑ i : Fin L, |F.r i| ^ F.simDim) ^ n := sum_abs_rWord_fin_rpow F F.simDim
      _ = 1 := by rw [F.sum_abs_r_rpow_simDim hL, one_pow]
  by_contra hgt
  push Not at hgt
  linarith [((F.subsystem n hn U).lt_simDim_iff hU.card_pos).1 hgt]

/-- A proper nonempty level-`n` subsystem has similarity dimension strictly less than `F.simDim`. -/
theorem subsystem_simDim_lt_of_ssubset {L : ℕ} (hL : 0 < L) (F : RandomIFS L) (n : ℕ) (hn : 0 < n)
    {U : Finset (Fin n → Fin L)} (hU : U.Nonempty) (hssub : U ⊂ Finset.univ) :
    (F.subsystem n hn U).simDim < F.simDim := by
  obtain ⟨w₀, -, hw₀_not⟩ := Finset.exists_of_ssubset hssub
  have hterm_pos : 0 < |F.rWord (List.ofFn w₀)| ^ F.simDim :=
    Real.rpow_pos_of_pos (abs_pos.2 (F.rWord_ne_zero _)) _
  have hlt : ∑ j : Fin U.card, |(F.subsystem n hn U).r j| ^ F.simDim < 1 := by
    rw [sum_subsystem_abs_r_rpow F hn U F.simDim]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n → Fin L))
      (fun u ↦ |F.rWord (List.ofFn u)| ^ F.simDim) (Finset.mem_univ w₀)
    have hsub : U ⊆ Finset.univ.erase w₀ := fun u hu ↦
      Finset.mem_erase.2 ⟨fun heq ↦ hw₀_not (heq ▸ hu), Finset.mem_univ u⟩
    calc ∑ u ∈ U, |F.rWord (List.ofFn u)| ^ F.simDim
        ≤ ∑ u ∈ Finset.univ.erase w₀, |F.rWord (List.ofFn u)| ^ F.simDim :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      _ < |F.rWord (List.ofFn w₀)| ^ F.simDim +
            ∑ u ∈ Finset.univ.erase w₀, |F.rWord (List.ofFn u)| ^ F.simDim := by linarith
      _ = ∑ u : Fin n → Fin L, |F.rWord (List.ofFn u)| ^ F.simDim := hsplit
      _ = 1 := by rw [sum_abs_rWord_fin_rpow F F.simDim, F.sum_abs_r_rpow_simDim hL, one_pow]
  exact ((F.subsystem n hn U).simDim_lt_iff hU.card_pos).2 hlt

/-- Every RIFS `F` with `1 / 2 < F.simDim ≤ 1` contains a homogeneous subsystem `H` with
`1 / 2 < H.simDim < 1`, positive uniform contraction ratio `a ∈ (0, 1)`, and a measurable
measure-preserving coupling `π` with `H.attractor (π ω) ⊆ F.attractor ω` on `F.goodSampleSet`. -/
theorem exists_strictSubcritical_homogeneous_subRIFS {L : ℕ} (hL : 0 < L) (F : RandomIFS L)
    (hlo : 1 / 2 < F.simDim) (hhi : F.simDim ≤ 1) :
    ∃ (M : ℕ) (_ : 0 < M) (H : RandomIFS M) (π : SampleSpace L → SampleSpace M) (a : ℝ),
      Measurable π ∧ F.probMeasure.map π = H.probMeasure ∧
      0 < a ∧ a < 1 ∧ (∀ j, H.r j = a) ∧
      (∀ ω ∈ F.goodSampleSet, H.attractor (π ω) ⊆ F.attractor ω) ∧
      1 / 2 < H.simDim ∧ H.simDim < 1 := by
  have hε : 0 < (F.simDim - 1 / 2) / 2 := by linarith
  obtain ⟨n, hn, U, a₀, hU, ha₀_pos, ha₀_lt, hr₀, hsub₀, hdim₀⟩ :=
    exists_homogeneous_subRIFS hL F hε
  let H₀ := F.subsystem n hn U
  have hdim₀_lo : 1 / 2 < H₀.simDim := by linarith
  have hdim₀_le : H₀.simDim ≤ 1 := (subsystem_simDim_le hL F n hn hU).trans hhi
  by_cases hlt : H₀.simDim < 1
  · exact ⟨U.card, hU.card_pos, H₀, F.subsystemMap n U, a₀,
      F.measurable_subtreeMap _, F.map_subsystemMap_eq_probMeasure n hn U,
      ha₀_pos, ha₀_lt, hr₀, hsub₀, hdim₀_lo, hlt⟩
  · have hdim₀_eq : H₀.simDim = 1 := le_antisymm hdim₀_le (not_lt.1 hlt)
    have hmoran1 : (U.card : ℝ) * a₀ = 1 := by
      have hs := H₀.sum_abs_r_rpow_simDim hU.card_pos
      simpa [H₀, hr₀, hdim₀_eq, abs_of_pos ha₀_pos] using hs
    have hU2 : 2 ≤ U.card := by
      by_contra hlt2
      have hcard1 : U.card = 1 := by have := hU.card_pos; omega
      rw [hcard1] at hmoran1; norm_num at hmoran1; linarith
    have hgt1 : 1 < (U.card : ℝ) * a₀ ^ (3 / 4 : ℝ) := by
      have hpow : a₀ < a₀ ^ (3 / 4 : ℝ) := by
        simpa using Real.rpow_lt_rpow_of_exponent_gt ha₀_pos ha₀_lt (by norm_num : (3 / 4 : ℝ) < 1)
      nlinarith [show (0 : ℝ) < (U.card : ℝ) from Nat.cast_pos.2 hU.card_pos]
    obtain ⟨m0, hm0⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hgt1).eventually_gt_atTop (2 : ℝ)).exists
    let m : ℕ := max m0 1
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right m0 1)
    have hm_pow_gt : 2 < ((U.card : ℝ) * a₀ ^ (3 / 4 : ℝ)) ^ m :=
      lt_of_lt_of_le hm0 (pow_le_pow_right₀ hgt1.le (le_max_left m0 1))
    let w0 : Fin m → Fin U.card := fun _ ↦ ⟨0, hU.card_pos⟩
    let V : Finset (Fin m → Fin U.card) := Finset.univ.erase w0
    have hV_ssub : V ⊂ Finset.univ := Finset.erase_ssubset (Finset.mem_univ w0)
    have hV_card : V.card = U.card ^ m - 1 := by
      simp [V, Finset.card_erase_of_mem (Finset.mem_univ w0), Fintype.card_fin]
    have hUm_ge : 2 ≤ U.card ^ m := by
      calc 2 ≤ U.card ^ 1 := by simpa using hU2
        _ ≤ U.card ^ m := Nat.pow_le_pow_right (by omega) hm_pos
    have hV_ne : V.Nonempty := Finset.card_pos.1 (by omega)
    let H := H₀.subsystem m hm_pos V
    let a : ℝ := a₀ ^ m
    have ha_pos : 0 < a := pow_pos ha₀_pos m
    have ha_lt : a < 1 := pow_lt_one₀ ha₀_pos.le ha₀_lt hm_pos.ne'
    have hr_eq : ∀ j, H.r j = a := fun j ↦ by
      change H₀.rWord (List.ofFn (V.equivFin.symm j).1) = a₀ ^ m
      rw [RandomIFS.rWord_def, List.map_ofFn, List.prod_ofFn]
      change ∏ x : Fin m, H₀.r ((V.equivFin.symm j).1 x) = a₀ ^ m
      rw [Finset.prod_congr rfl (fun x _ ↦ hr₀ ((V.equivFin.symm j).1 x)), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hdim_lt : H.simDim < 1 :=
      hdim₀_eq ▸ subsystem_simDim_lt_of_ssubset hU.card_pos H₀ m hm_pos hV_ne hV_ssub
    have hdim_gt : 3 / 4 < H.simDim := by
      rw [H.lt_simDim_iff hV_ne.card_pos]
      have hcast : (V.card : ℝ) = (U.card : ℝ) ^ m - 1 := by
        rw [hV_card, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
      have harpow : a ^ (3 / 4 : ℝ) = (a₀ ^ (3 / 4 : ℝ)) ^ m := by
        rw [show a = a₀ ^ m from rfl, ← Real.rpow_natCast a₀ m, ← Real.rpow_mul ha₀_pos.le,
          ← Real.rpow_natCast (a₀ ^ (3 / 4 : ℝ)) m, ← Real.rpow_mul ha₀_pos.le, mul_comm]
      have harpow_le : a ^ (3 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one ha_pos.le ha_lt.le (by norm_num)
      calc (1 : ℝ) < ((U.card : ℝ) * a₀ ^ (3 / 4 : ℝ)) ^ m - 1 := by linarith
        _ ≤ ((U.card : ℝ) * a₀ ^ (3 / 4 : ℝ)) ^ m - a ^ (3 / 4 : ℝ) := by linarith
        _ = (V.card : ℝ) * a ^ (3 / 4 : ℝ) := by
            rw [hcast, sub_mul, mul_pow, harpow, one_mul]
        _ = ∑ j : Fin V.card, |H.r j| ^ (3 / 4 : ℝ) := by
            simp [hr_eq, abs_of_pos ha_pos]
    let π : SampleSpace L → SampleSpace V.card := (H₀.subsystemMap m V) ∘ (F.subsystemMap n U)
    have hmeasF : Measurable (F.subsystemMap n U) := F.measurable_subtreeMap _
    have hmeasH : Measurable (H₀.subsystemMap m V) := H₀.measurable_subtreeMap _
    refine ⟨V.card, hV_ne.card_pos, H, π, a, hmeasH.comp hmeasF, ?_,
      ha_pos, ha_lt, hr_eq, fun ω hω ↦ ?_, by linarith, hdim_lt⟩
    · dsimp only [π]
      rw [← Measure.map_map hmeasH hmeasF,
        F.map_subsystemMap_eq_probMeasure n hn U,
        H₀.map_subsystemMap_eq_probMeasure m hm_pos V]
    · have hω₀ : F.subsystemMap n U ω ∈ H₀.goodSampleSet :=
        F.subtreeMap_mem_goodSampleSet _ _ hω
      exact Subset.trans (H₀.subsystem_attractor_subset m hm_pos V hω₀) (hsub₀ ω hω)

/-! ### Difference RIFS -/

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    show (fun ω : α × β ↦ (ω.1, ω.2)) = id from funext fun _ ↦ rfl,
    Measure.map_id, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]

/-- The `L^2`-branch homogeneous difference RIFS `ℋ^\circleddash` associated with
a homogeneous RIFS `H` of contraction ratio `a ∈ (0, 1)`. -/
noncomputable def differenceRIFS {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) : RandomIFS (L * L) :=
  let e : Fin L × Fin L ≃ Fin (L * L) := finProdFinEquiv
  let pairMap : (Fin L → ℝ) × (Fin L → ℝ) → (Fin (L * L) → ℝ) := fun q k ↦
    let p := e.symm k; q.1 p.1 - q.2 p.2
  have hpair_meas : Measurable pairMap := measurable_pi_iff.2 fun k ↦
    ((measurable_pi_apply (e.symm k).1).comp measurable_fst).sub
      ((measurable_pi_apply (e.symm k).2).comp measurable_snd)
  { r := fun _ ↦ a
    t := fun k ↦ let p := e.symm k; H.t p.1 - H.t p.2
    θ := fun k ↦ let p := e.symm k; H.θ p.1 + H.θ p.2
    φ := fun k ↦ let p := e.symm k; densityConv (H.φ p.1) (fun y ↦ H.φ p.2 (-y))
    law := (H.law.prod H.law).map pairMap
    isProb_law := (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).2 inferInstance
    r_ne_zero := fun _ ↦ ha0.ne'
    abs_r_lt_one := fun _ ↦ by rwa [abs_of_pos ha0]
    isDensity := fun k ↦ by
      simpa [sub_eq_add_neg] using (H.isDensity (e.symm k).1).conv (H.isDensity (e.symm k).2).neg
    marginal_law := fun k ↦ by
      have _ := hr
      let p := e.symm k
      rw [Measure.map_map (measurable_pi_apply k) hpair_meas]
      let X : (Fin L → ℝ) × (Fin L → ℝ) → ℝ := fun q ↦ q.1 p.1
      let Y : (Fin L → ℝ) × (Fin L → ℝ) → ℝ := fun q ↦ q.2 p.2
      have hX_meas : Measurable X := (measurable_pi_apply p.1).comp measurable_fst
      have hY_meas : Measurable Y := (measurable_pi_apply p.2).comp measurable_snd
      have hInd : IndepFun X Y (H.law.prod H.law) :=
        (indepFun_fst_snd_prod H.law H.law).comp (measurable_pi_apply p.1) (measurable_pi_apply p.2)
      have hlawX : (H.law.prod H.law).map X =
          volume.withDensity (fun x ↦ ENNReal.ofReal (H.φ p.1 x)) := by
        change (H.law.prod H.law).map ((fun v : Fin L → ℝ ↦ v p.1) ∘ Prod.fst) = _
        rw [← Measure.map_map (measurable_pi_apply p.1) measurable_fst,
          measurePreserving_fst.map_eq, H.marginal_law p.1]
      have hlawY : (H.law.prod H.law).map Y =
          volume.withDensity (fun x ↦ ENNReal.ofReal (H.φ p.2 x)) := by
        change (H.law.prod H.law).map ((fun v : Fin L → ℝ ↦ v p.2) ∘ Prod.snd) = _
        rw [← Measure.map_map (measurable_pi_apply p.2) measurable_snd,
          measurePreserving_snd.map_eq, H.marginal_law p.2]
      exact (H.isDensity p.1).map_sub_of_indepFun
        hX_meas hY_meas hInd (H.isDensity p.2) hlawX hlawY }

@[simp] lemma differenceRIFS_r {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) (k : Fin (L * L)) : (differenceRIFS H ha0 ha1 hr).r k = a := rfl

@[simp] lemma differenceRIFS_t {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) (k : Fin (L * L)) :
    (differenceRIFS H ha0 ha1 hr).t k =
      H.t (finProdFinEquiv.symm k).1 - H.t (finProdFinEquiv.symm k).2 := rfl

@[simp] lemma differenceRIFS_θ {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) (k : Fin (L * L)) :
    (differenceRIFS H ha0 ha1 hr).θ k =
      H.θ (finProdFinEquiv.symm k).1 + H.θ (finProdFinEquiv.symm k).2 := rfl

@[simp] lemma differenceRIFS_φ {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) (k : Fin (L * L)) :
    (differenceRIFS H ha0 ha1 hr).φ k =
      densityConv (H.φ (finProdFinEquiv.symm k).1)
        (fun y ↦ H.φ (finProdFinEquiv.symm k).2 (-y)) := rfl

/-- Similarity dimension of the difference RIFS: `s(ℋ^\circleddash) = 2 * s(ℋ)`. -/
theorem differenceRIFS_simDim {L : ℕ} (H : RandomIFS L) (hL : 0 < L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr : ∀ i, H.r i = a) :
    (differenceRIFS H ha0 ha1 hr).simDim = 2 * H.simDim := by
  symm
  refine (differenceRIFS H ha0 ha1 hr).simDim_unique (mul_pos hL hL) ?_
  have hH_sum : (L : ℝ) * a ^ H.simDim = 1 := by
    have hs := H.sum_abs_r_rpow_simDim hL
    simpa [hr, abs_of_pos ha0] using hs
  have ha_sq : a ^ (2 * H.simDim) = (a ^ H.simDim) ^ 2 := by
    rw [mul_comm, Real.rpow_mul ha0.le]; norm_cast
  calc ∑ k : Fin (L * L), |(differenceRIFS H ha0 ha1 hr).r k| ^ (2 * H.simDim)
      = ((L : ℝ) * a ^ H.simDim) ^ 2 := by
        simp only [differenceRIFS_r, abs_of_pos ha0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ha_sq]
        ring
    _ = 1 := by rw [hH_sum, one_pow]

private lemma prod_prod_map_comm {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map
      (fun ab : (α₁ × β₁) × (α₂ × β₂) ↦ ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  let sw : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun ab ↦ ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))
  have hsw : Measurable sw :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hsw,
    lintegral_prod (fun a ↦ f (sw a)) (hf.comp hsw).aemeasurable,
    lintegral_prod f hf.aemeasurable]
  have hinner : ∀ x : α₁ × β₁,
      ∫⁻ y : α₂ × β₂, f (sw (x, y)) ∂(μ₂.prod ν₂) =
      ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂, f ((x.1, x₂), (x.2, y₂)) ∂ν₂ ∂μ₂ := fun x ↦
    lintegral_prod (fun y ↦ f ((x.1, y.1), (x.2, y.2)))
      ((hf.comp hsw).comp measurable_prodMk_left).aemeasurable
  simp_rw [hinner]
  have hL : ∀ x₁ : α₁,
      ∫⁻ y₁ : β₁, ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂, f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂μ₂ ∂ν₁ =
      ∫⁻ x₂ : α₂, ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂, f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂ν₁ ∂μ₂ := by
    intro x₁
    have hm : Measurable (Function.uncurry fun y₁ x₂ ↦
        ∫⁻ y₂ : β₂, f ((x₁, x₂), (y₁, y₂)) ∂ν₂) := by
      have hm₀ : Measurable (fun p : (β₁ × α₂) × β₂ ↦ f ((x₁, p.1.2), (p.1.1, p.2))) :=
        hf.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact hm₀.lintegral_prod_right'
    exact lintegral_lintegral_swap hm.aemeasurable
  have h1 :
      ∫⁻ x : α₁ × β₁, ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂, f ((x.1, x₂), (x.2, y₂)) ∂ν₂ ∂μ₂ ∂(μ₁.prod ν₁) =
      ∫⁻ x₁ : α₁, ∫⁻ y₁ : β₁, ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂,
        f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂μ₂ ∂ν₁ ∂μ₁ := by
    refine lintegral_prod _ ?_
    have hm₀ : Measurable (fun p : (α₁ × β₁) × α₂ ↦
        ∫⁻ y₂ : β₂, f ((p.1.1, p.2), (p.1.2, y₂)) ∂ν₂) := by
      have h' : Measurable (fun q : ((α₁ × β₁) × α₂) × β₂ ↦
          f ((q.1.1.1, q.1.2), (q.1.1.2, q.2))) :=
        hf.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
      exact h'.lintegral_prod_right'
    exact hm₀.lintegral_prod_right'.aemeasurable
  have h2 :
      ∫⁻ x₁ : α₁, ∫⁻ x₂ : α₂, ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂,
        f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂ν₁ ∂μ₂ ∂μ₁ =
      ∫⁻ p : α₁ × α₂, ∫⁻ q : β₁ × β₂, f (p, q) ∂(ν₁.prod ν₂) ∂(μ₁.prod μ₂) := by
    have hm₁ : ∀ p : α₁ × α₂,
        ∫⁻ q : β₁ × β₂, f (p, q) ∂(ν₁.prod ν₂) =
        ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂, f (p, (y₁, y₂)) ∂ν₂ ∂ν₁ := fun p ↦
      lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
    simp_rw [hm₁]
    have hm₂ : Measurable (fun p : α₁ × α₂ ↦
        ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂, f (p, (y₁, y₂)) ∂ν₂ ∂ν₁) := by
      have hm_inner : Measurable (fun q : (α₁ × α₂) × β₁ ↦
          ∫⁻ y₂ : β₂, f (q.1, (q.2, y₂)) ∂ν₂) :=
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
      exact hm_inner.lintegral_prod_right'
    exact (lintegral_prod
      (fun p : α₁ × α₂ ↦ ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂, f (p, (y₁, y₂)) ∂ν₂ ∂ν₁)
      hm₂.aemeasurable).symm
  rw [h1]
  simp_rw [hL]
  exact h2

/-- Word-level translation law equality in `\label{y46}`: for any word `w : List (Fin (L * L))`,
the random difference translation `H.TWord ω₁ w₁ - H.TWord ω₂ w₂` under `H.probMeasure.prod
H.probMeasure` has the exact same law as `(differenceRIFS H ...).TWord ω w`. Note that this
marginal equality fails jointly across correlated level-`≥ 2` cylinders (see
`README.md#formalization-notes`). -/
theorem differenceRIFS_map_TWord {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : ∀ i, H.r i = a) (w : List (Fin (L * L))) :
    (H.probMeasure.prod H.probMeasure).map (fun p : SampleSpace L × SampleSpace L ↦
      H.TWord p.1 (w.map (fun k ↦ (finProdFinEquiv.symm k).1)) -
        H.TWord p.2 (w.map (fun k ↦ (finProdFinEquiv.symm k).2))) =
      (differenceRIFS H ha0 ha1 hr).probMeasure.map
        (fun ω ↦ (differenceRIFS H ha0 ha1 hr).TWord ω w) := by
  let D := differenceRIFS H ha0 ha1 hr
  induction w with
  | nil => simp [RandomIFS.TWord_nil]
  | cons k u ih =>
    let p := finProdFinEquiv.symm k
    let u₁ := u.map (fun j ↦ (finProdFinEquiv.symm j).1)
    let u₂ := u.map (fun j ↦ (finProdFinEquiv.symm j).2)
    have hsplit : (fun q : SampleSpace L × SampleSpace L ↦
        H.TWord q.1 (p.1 :: u₁) - H.TWord q.2 (p.2 :: u₂)) =
        fun q ↦ (q.1 [] p.1 - q.2 [] p.2) +
          a * (H.TWord (shiftSample q.1 [p.1]) u₁ - H.TWord (shiftSample q.2 [p.2]) u₂) := by
      ext q; simp only [RandomIFS.TWord_cons, hr]; ring
    let X : SampleSpace L × SampleSpace L → ℝ := fun q ↦ q.1 [] p.1 - q.2 [] p.2
    let Y : SampleSpace L × SampleSpace L → ℝ :=
      fun q ↦ a * (H.TWord (shiftSample q.1 [p.1]) u₁ - H.TWord (shiftSample q.2 [p.2]) u₂)
    let X' : SampleSpace (L * L) → ℝ := fun ω ↦ ω [] k
    let Y' : SampleSpace (L * L) → ℝ := fun ω ↦ a * D.TWord (shiftSample ω [k]) u
    have hX_law : (H.probMeasure.prod H.probMeasure).map X = D.probMeasure.map X' := by
      let evF : (Fin L → ℝ) × (Fin L → ℝ) → ℝ := fun z ↦ z.1 p.1 - z.2 p.2
      have hevF : Measurable evF :=
        ((measurable_pi_apply p.1).comp measurable_fst).sub
          ((measurable_pi_apply p.2).comp measurable_snd)
      let ev0 : SampleSpace L × SampleSpace L → (Fin L → ℝ) × (Fin L → ℝ) :=
        Prod.map (fun ω : SampleSpace L ↦ ω []) (fun ω : SampleSpace L ↦ ω [])
      have hev0 : Measurable ev0 :=
        ((measurable_pi_apply []).comp measurable_fst).prodMk
          ((measurable_pi_apply []).comp measurable_snd)
      have hpair : (H.probMeasure.prod H.probMeasure).map ev0 = H.law.prod H.law := by
        dsimp only [ev0]
        rw [← Measure.map_prod_map _ _ (measurable_pi_apply []) (measurable_pi_apply []),
          H.probMeasure_def, Measure.infinitePi_map_eval]
      have h1 : X = evF ∘ ev0 := rfl
      have h_ev : D.probMeasure.map (fun ω : SampleSpace (L * L) ↦ ω []) = D.law := by
        rw [D.probMeasure_def, Measure.infinitePi_map_eval]
      have h2 : X' = (fun v : Fin (L * L) → ℝ ↦ v k) ∘
          (fun ω : SampleSpace (L * L) ↦ ω []) := rfl
      rw [h1, ← Measure.map_map hevF hev0, hpair, h2,
        ← Measure.map_map (measurable_pi_apply k) (measurable_pi_apply []), h_ev]
      have hpair_meas' : Measurable (fun (q : (Fin L → ℝ) × (Fin L → ℝ)) (j : Fin (L * L)) ↦
          have p := finProdFinEquiv.symm j; q.1 p.1 - q.2 p.2) :=
        measurable_pi_iff.2 fun j ↦
          ((measurable_pi_apply (finProdFinEquiv.symm j).1).comp measurable_fst).sub
            ((measurable_pi_apply (finProdFinEquiv.symm j).2).comp measurable_snd)
      change (H.law.prod H.law).map evF =
        ((H.law.prod H.law).map (fun q j ↦
          have p := finProdFinEquiv.symm j; q.1 p.1 - q.2 p.2)).map
          (fun v : Fin (L * L) → ℝ ↦ v k)
      rw [Measure.map_map (measurable_pi_apply k) hpair_meas']
      rfl
    have hY_law : (H.probMeasure.prod H.probMeasure).map Y = D.probMeasure.map Y' := by
      let S : SampleSpace L × SampleSpace L → SampleSpace L × SampleSpace L :=
        Prod.map (fun ω ↦ shiftSample ω [p.1]) (fun ω ↦ shiftSample ω [p.2])
      have hS_mp : MeasurePreserving S (H.probMeasure.prod H.probMeasure)
          (H.probMeasure.prod H.probMeasure) :=
        (H.measurePreserving_shiftSample [p.1]).prod (H.measurePreserving_shiftSample [p.2])
      have hY_eq : Y = (fun z : ℝ ↦ a * z) ∘
          ((fun q : SampleSpace L × SampleSpace L ↦ H.TWord q.1 u₁ - H.TWord q.2 u₂) ∘ S) := rfl
      have hY'_eq : Y' = (fun z : ℝ ↦ a * z) ∘
          ((fun ω ↦ D.TWord ω u) ∘ (fun ω : SampleSpace (L * L) ↦ shiftSample ω [k])) := rfl
      have hdiff_meas : Measurable (fun q : SampleSpace L × SampleSpace L ↦
          H.TWord q.1 u₁ - H.TWord q.2 u₂) :=
        ((H.measurable_TWord u₁).comp measurable_fst).sub
          ((H.measurable_TWord u₂).comp measurable_snd)
      rw [hY_eq, ← Measure.map_map (measurable_const_mul a) (hdiff_meas.comp hS_mp.measurable),
        ← Measure.map_map hdiff_meas hS_mp.measurable, hS_mp.map_eq, ih,
        hY'_eq, ← Measure.map_map (measurable_const_mul a)
          ((D.measurable_TWord u).comp (measurable_shiftSample [k])),
        ← Measure.map_map (D.measurable_TWord u) (measurable_shiftSample [k]),
        (D.measurePreserving_shiftSample [k]).map_eq]
    have hX_meas : Measurable X := by
      dsimp only [X]
      fun_prop
    have hY_meas : Measurable Y := by
      dsimp only [Y]
      exact (measurable_const_mul a).comp
        (((H.measurable_TWord u₁).comp ((measurable_shiftSample [p.1]).comp measurable_fst)).sub
          ((H.measurable_TWord u₂).comp ((measurable_shiftSample [p.2]).comp measurable_snd)))
    have hX'_meas : Measurable X' := by
      dsimp only [X']
      exact (measurable_pi_apply k).comp (measurable_pi_apply ([] : List (Fin (L * L))))
    have hY'_meas : Measurable Y' := by
      dsimp only [Y']
      exact (measurable_const_mul a).comp ((D.measurable_TWord u).comp (measurable_shiftSample [k]))
    have hInd1 : IndepFun X Y (H.probMeasure.prod H.probMeasure) := by
      have h_single : ∀ {L' : ℕ} (M : RandomIFS L') (j : Fin L'),
          IndepFun (fun ω : SampleSpace L' ↦ ω []) (fun ω ↦ shiftSample ω [j]) M.probMeasure := by
        intro L' M j
        have hind_all : iIndepFun (fun (w : List (Fin L')) (ω : SampleSpace L') ↦ ω w)
            M.probMeasure :=
          M.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
        have hind_set := hind_all.indepFun_set ({[]} : Set (List (Fin L')))
          {w : List (Fin L') | [j] <+: w} (by rw [Set.disjoint_singleton_left]; simp)
          (fun w ↦ measurable_pi_apply w)
        have hf₁ : Measurable (fun g : ({[]} : Set (List (Fin L'))) → (Fin L' → ℝ) ↦
            g ⟨[], mem_singleton []⟩) :=
          measurable_pi_apply (⟨[], mem_singleton []⟩ : ({[]} : Set (List (Fin L'))))
        have hf₂ : Measurable (fun (g : ({w : List (Fin L') | [j] <+: w}) → (Fin L' → ℝ))
            (w : List (Fin L')) ↦ g ⟨j :: w, ⟨w, rfl⟩⟩) := measurable_pi_iff.2 fun w ↦
          measurable_pi_apply (⟨j :: w, ⟨w, rfl⟩⟩ : {w : List (Fin L') | [j] <+: w})
        exact hind_set.comp hf₁ hf₂
      have h_prod_ind : IndepFun (fun q : SampleSpace L × SampleSpace L ↦ (q.1 [], q.2 []))
          (fun q : SampleSpace L × SampleSpace L ↦
            (shiftSample q.1 [p.1], shiftSample q.2 [p.2])) (H.probMeasure.prod H.probMeasure) := by
        have hm₁ : Measurable (fun q : SampleSpace L × SampleSpace L ↦ (q.1 [], q.2 [])) :=
          ((measurable_pi_apply ([] : List (Fin L))).comp measurable_fst).prodMk
            ((measurable_pi_apply ([] : List (Fin L))).comp measurable_snd)
        have hm₂ : Measurable (fun q : SampleSpace L × SampleSpace L ↦
            (shiftSample q.1 [p.1], shiftSample q.2 [p.2])) :=
          ((measurable_shiftSample [p.1]).comp measurable_fst).prodMk
            ((measurable_shiftSample [p.2]).comp measurable_snd)
        rw [indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable]
        have hind1 := h_single H p.1
        have hind2 := h_single H p.2
        rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply []).aemeasurable
          (measurable_shiftSample [p.1]).aemeasurable] at hind1
        rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply []).aemeasurable
          (measurable_shiftSample [p.2]).aemeasurable] at hind2
        have hLHS :
            (H.probMeasure.prod H.probMeasure).map
              (fun q : SampleSpace L × SampleSpace L ↦
                ((q.1 [], q.2 []), (shiftSample q.1 [p.1], shiftSample q.2 [p.2]))) =
            (((H.probMeasure.map (fun ω : SampleSpace L ↦ (ω [], shiftSample ω [p.1]))).prod
              (H.probMeasure.map (fun ω : SampleSpace L ↦ (ω [], shiftSample ω [p.2])))).map
                (fun ab ↦ ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2)))) := by
          have hf₁ : Measurable (fun ab :
              ((Fin L → ℝ) × SampleSpace L) × ((Fin L → ℝ) × SampleSpace L) ↦
              ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))) :=
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk
                (measurable_snd.comp measurable_snd))
          have hf₂ : Measurable (Prod.map (fun ω : SampleSpace L ↦ (ω [], shiftSample ω [p.1]))
              (fun ω : SampleSpace L ↦ (ω [], shiftSample ω [p.2]))) :=
            (((measurable_pi_apply ([] : List (Fin L))).prodMk
                (measurable_shiftSample [p.1])).comp measurable_fst).prodMk
              (((measurable_pi_apply ([] : List (Fin L))).prodMk
                (measurable_shiftSample [p.2])).comp measurable_snd)
          rw [Measure.map_prod_map _ _
              ((measurable_pi_apply []).prodMk (measurable_shiftSample [p.1]))
              ((measurable_pi_apply []).prodMk (measurable_shiftSample [p.2])),
            Measure.map_map hf₁ hf₂]
          rfl
        have hRHS :
            (((H.probMeasure.prod H.probMeasure).map
                (fun q : SampleSpace L × SampleSpace L ↦ (q.1 [], q.2 []))).prod
              ((H.probMeasure.prod H.probMeasure).map
                (fun q : SampleSpace L × SampleSpace L ↦
                  (shiftSample q.1 [p.1], shiftSample q.2 [p.2])))) =
            ((((H.probMeasure.map (fun ω : SampleSpace L ↦ ω [])).prod
                (H.probMeasure.map (fun ω : SampleSpace L ↦ shiftSample ω [p.1]))).prod
              ((H.probMeasure.map (fun ω : SampleSpace L ↦ ω [])).prod
                (H.probMeasure.map (fun ω : SampleSpace L ↦ shiftSample ω [p.2])))).map
                (fun ab ↦ ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2)))) := by
          rw [show (fun q : SampleSpace L × SampleSpace L ↦ (q.1 [], q.2 [])) =
              Prod.map (fun ω : SampleSpace L ↦ ω []) (fun ω : SampleSpace L ↦ ω []) from rfl,
            show (fun q : SampleSpace L × SampleSpace L ↦
                (shiftSample q.1 [p.1], shiftSample q.2 [p.2])) =
              Prod.map (fun ω : SampleSpace L ↦ shiftSample ω [p.1])
                (fun ω : SampleSpace L ↦ shiftSample ω [p.2]) from rfl,
            ← Measure.map_prod_map _ _ (measurable_pi_apply []) (measurable_pi_apply []),
            ← Measure.map_prod_map _ _ (measurable_shiftSample [p.1])
              (measurable_shiftSample [p.2])]
          exact (prod_prod_map_comm _ _ _ _).symm
        rw [hLHS, hind1, hind2, ← hRHS]
      exact h_prod_ind.comp
        (((measurable_pi_apply p.1).comp measurable_fst).sub
          ((measurable_pi_apply p.2).comp measurable_snd))
        ((measurable_const_mul a).comp
          (((H.measurable_TWord u₁).comp measurable_fst).sub
            ((H.measurable_TWord u₂).comp measurable_snd)))
    have hInd2 : IndepFun X' Y' D.probMeasure := by
      have hind_all : iIndepFun (fun (w : List (Fin (L * L))) (ω : SampleSpace (L * L)) ↦ ω w)
          D.probMeasure :=
        D.probMeasure_def ▸ iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
      have hind_set := hind_all.indepFun_set ({[]} : Set (List (Fin (L * L))))
        {w : List (Fin (L * L)) | [k] <+: w} (by rw [Set.disjoint_singleton_left]; simp)
        (fun w ↦ measurable_pi_apply w)
      have hf₁ : Measurable (fun g : ({[]} : Set (List (Fin (L * L)))) → (Fin (L * L) → ℝ) ↦
          g ⟨[], mem_singleton []⟩ k) := (measurable_pi_apply k).comp
        (measurable_pi_apply (⟨[], mem_singleton []⟩ : ({[]} : Set (List (Fin (L * L))))))
      have hlift₂ : Measurable (fun (g : ({w : List (Fin (L * L)) | [k] <+: w}) →
            (Fin (L * L) → ℝ)) (w : List (Fin (L * L))) ↦ g ⟨k :: w, ⟨w, rfl⟩⟩) :=
        measurable_pi_iff.2 fun w ↦
          measurable_pi_apply (⟨k :: w, ⟨w, rfl⟩⟩ : {w : List (Fin (L * L)) | [k] <+: w})
      exact hind_set.comp hf₁ ((measurable_const_mul a).comp ((D.measurable_TWord u).comp hlift₂))
    change (H.probMeasure.prod H.probMeasure).map
        (fun q ↦ H.TWord q.1 (p.1 :: u₁) - H.TWord q.2 (p.2 :: u₂)) = _
    rw [hsplit]
    change (H.probMeasure.prod H.probMeasure).map (X + Y) = _
    have hDcons : (fun ω : SampleSpace (L * L) ↦ D.TWord ω (k :: u)) = X' + Y' := by
      ext ω; simp [X', Y', D, differenceRIFS, RandomIFS.TWord_cons]
    rw [hDcons, hInd1.map_add_eq_map_conv_map hX_meas hY_meas,
      hInd2.map_add_eq_map_conv_map hX'_meas hY'_meas, hX_law, hY_law]

end Papers.arxiv_2305_00246
