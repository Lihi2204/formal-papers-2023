module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.SimplexDefs
public import Papers.arxiv_2309_01800.LinearProgramming

import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Linear Programming Relaxation and Minimax Duality for List-Decoding Radii

LP relaxation and minimax characterization of `radRelaxed` for `arXiv:2309.01800v1`
(`list-dec-radius.tex`):

- `radH_le_radRelaxed_add`: `radH c ≤ radRelaxed (phiVec ∘ c) + L / n` via
  `exists_basic_feasible_sol`.
- `avgRad_eq_sum_sub_maxOmega` and `avgRad_eq_one_sub_sum_tupleType`: weighted average radius via
  `maxOmega` and `tupleType`.
- `exists_mem_stdSimplex_avgRad_eq_radRelaxed` and `radRelaxed_eq_sSup_avgRad`: minimax duality via
  `Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn`.
- `exists_finset_omega_radRelaxed`: finite maximizing weight set
  `Ω ⊆ Optimization.piStdSimplex (Fin L)` from extreme points of signature polytopes.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace Papers.arxiv_2309_01800

/-! ### 1. LP Relaxation Rounding -/

section LPRelaxation

private lemma continuous_dSimplexVec {q n : ℕ} (x : Fin n → Fin q → ℝ) :
    Continuous fun y : Fin n → Fin q → ℝ ↦ dSimplexVec x y := by
  simp_rw [dSimplexVec_def, dSimplex_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul <| continuous_finsetSum Finset.univ fun k _ ↦ by fun_prop

private lemma continuous_sup'_univ {ι E : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace E]
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) := by
  classical
  suffices ∀ s : Finset ι, (hs : s.Nonempty) → Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) from
    this Finset.univ Finset.univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => intro hs; simp at hs
  | @insert a s _ ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a
    · simp_rw [Finset.sup'_insert hs']; exact (hf a).max (ih hs')

private lemma sum_indicator_ne_eq_dSimplexVec {q n : ℕ} (c : Fin n → Fin q)
    {y : Fin n → Fin q → ℝ} (hy : y ∈ simplexBlockSet n (Fin q)) :
    ∑ j : Fin n, ∑ k : Fin q, (if c j = k then (0 : ℝ) else 1) * y j k =
      dSimplexVec (phiVec c) y := by
  rw [dSimplexVec_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hyj := mem_simplexBlockSet_iff.mp hy j
  have hy_prob := Optimization.mem_piStdSimplex_iff.mp hyj
  rw [phiVec_apply, dSimplex_phi_eq (c j) hyj]
  have hsplit : ∑ k : Fin q, (if c j = k then (0 : ℝ) else 1) * y j k =
      (∑ k : Fin q, y j k) - ∑ k : Fin q, (if c j = k then y j k else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hsplit, hy_prob.sum_eq_one, Finset.sum_ite_eq]; simp

private lemma radRelaxed_eq_inv_mul_min_sup {q n L : ℕ} [NeZero q] (hL : 0 < L)
    (c : Fin L → Fin n → Fin q) :
    ∃ y₀ ∈ simplexBlockSet n (Fin q),
      (n : ℝ)⁻¹ * (Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        fun i : Fin L ↦ dSimplexVec (phiVec (c i)) y₀) = radRelaxed (phiVec ∘ c) := by
  have : Nonempty (Fin q) := ⟨⟨0, NeZero.pos q⟩⟩
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let f : (Fin n → Fin q → ℝ) → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin L ↦ dSimplexVec (phiVec (c i)) y
  have hf_cont : Continuous f :=
    continuous_sup'_univ (fun i y ↦ dSimplexVec (phiVec (c i)) y) fun i ↦
      continuous_dSimplexVec (phiVec (c i))
  obtain ⟨y₀, hy₀, hy₀_min⟩ :=
    isCompact_simplexBlockSet.exists_isMinOn nonempty_simplexBlockSet hf_cont.continuousOn
  have hsInf : sInf (f '' simplexBlockSet n (Fin q)) = f y₀ :=
    le_antisymm (csInf_le ⟨f y₀, fun _ ⟨_, hy, heq⟩ ↦ heq ▸ hy₀_min hy⟩ ⟨y₀, hy₀, rfl⟩)
      (le_csInf ⟨f y₀, y₀, hy₀, rfl⟩ fun _ ⟨_, hy, heq⟩ ↦ heq ▸ hy₀_min hy)
  refine ⟨y₀, hy₀, ?_⟩
  rw [radRelaxed_def]; simp only [hL, dite_true, Function.comp_apply]
  change (n : ℝ)⁻¹ * f y₀ = (n : ℝ)⁻¹ * sInf (f '' simplexBlockSet n (Fin q))
  rw [hsInf]

private noncomputable def lpMatrix {q n L : ℕ} (c : Fin L → Fin n → Fin q) :
    Matrix (Fin n ⊕ Fin L) ((Fin n × Fin q) ⊕ Fin L) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl j, Sum.inl jk => if j = jk.1 then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr i, Sum.inl jk => if c i jk.1 = jk.2 then 0 else 1
    | Sum.inr i, Sum.inr i' => if i = i' then 1 else 0

private lemma lpMatrix_mulVec_inl {q n L : ℕ} (c : Fin L → Fin n → Fin q)
    (x : (Fin n × Fin q) ⊕ Fin L → ℝ) (j : Fin n) :
    (lpMatrix c *ᵥ x) (Sum.inl j) = ∑ k : Fin q, x (Sum.inl (j, k)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj'.symm]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

private lemma lpMatrix_mulVec_inr {q n L : ℕ} (c : Fin L → Fin n → Fin q)
    (y : Fin n → Fin q → ℝ) (z : Fin L → ℝ) (i : Fin L)
    (hy : y ∈ simplexBlockSet n (Fin q)) :
    (lpMatrix c *ᵥ Sum.elim (fun jk ↦ y jk.1 jk.2) z) (Sum.inr i) =
      dSimplexVec (phiVec (c i)) y + z i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpMatrix,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [sum_indicator_ne_eq_dSimplexVec (c i) hy]
  congr 1
  have hterm : ∀ i' : Fin L, (if i = i' then (1 : ℝ) else 0) * z i' =
      if i = i' then z i' else 0 := fun i' ↦ by split_ifs <;> simp
  simp [hterm]

private lemma round_bfs_to_word {q n L : ℕ} [NeZero q] (c : Fin L → Fin n → Fin q)
    {yStar : Fin n → Fin q → ℝ} (hyStar : yStar ∈ simplexBlockSet n (Fin q))
    {t : ℝ} (ht : ∀ i : Fin L, dSimplexVec (phiVec (c i)) yStar ≤ t)
    (hsupp_le : (Finset.univ.filter fun jk : Fin n × Fin q ↦ yStar jk.1 jk.2 ≠ 0).card ≤
      n + L) :
    ∃ r : Fin n → Fin q, ∀ i : Fin L, (hammingDist (c i) r : ℝ) ≤ t + (L : ℝ) := by
  classical
  let supp : Fin n → Finset (Fin q) := fun j ↦ Finset.univ.filter fun k ↦ yStar j k ≠ 0
  have hsupp_pos : ∀ j : Fin n, 1 ≤ (supp j).card := fun j ↦ by
    by_contra! hlt
    have hempty : supp j = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
    have hzero : ∀ k : Fin q, yStar j k = 0 := fun k ↦ by
      by_contra hne
      have hk : k ∈ supp j := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      rw [hempty] at hk; exact Finset.notMem_empty k hk
    have hsum1 :=
      (Optimization.mem_piStdSimplex_iff.mp (mem_simplexBlockSet_iff.mp hyStar j)).sum_eq_one
    simp [hzero] at hsum1
  have hsum_supp : ∑ j : Fin n, (supp j).card ≤ n + L := by
    have hcard : (Finset.univ.filter fun jk : Fin n × Fin q ↦ yStar jk.1 jk.2 ≠ 0).card =
        ∑ j : Fin n, (supp j).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.card_filter _ _).symm
    exact hcard ▸ hsupp_le
  let good : Finset (Fin n) := Finset.univ.filter fun j ↦ (supp j).card = 1
  let bad : Finset (Fin n) := Finset.univ.filter fun j ↦ (supp j).card ≠ 1
  have hpart_card : good.card + bad.card = n := by
    simpa [good, bad] using
      (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (fun j ↦ (supp j).card = 1)
  have hbad_le : bad.card ≤ L := by
    have hsum_split : ∑ j ∈ good, (supp j).card + ∑ j ∈ bad, (supp j).card =
        ∑ j : Fin n, (supp j).card :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ (supp j).card = 1)
        (fun j ↦ (supp j).card)
    have hgood_sum : ∑ j ∈ good, (supp j).card = good.card := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    have hbad_sum : 2 * bad.card ≤ ∑ j ∈ bad, (supp j).card := by
      calc 2 * bad.card = ∑ _j ∈ bad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ bad, (supp j).card := Finset.sum_le_sum fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2; have := hsupp_pos j; omega
    omega
  let r : Fin n → Fin q := fun j ↦
    if hj : (supp j).card = 1 then (Finset.card_eq_one.mp hj).choose else ⟨0, NeZero.pos q⟩
  have hr_good : ∀ j ∈ good, yStar j = phi (r j) := by
    intro j hj
    have hj1 : (supp j).card = 1 := (Finset.mem_filter.mp hj).2
    have hspec : supp j = {r j} := by
      dsimp only [r]; simp only [hj1, dite_true]; exact (Finset.card_eq_one.mp hj1).choose_spec
    have hzero : ∀ k : Fin q, k ≠ r j → yStar j k = 0 := fun k hk ↦ by
      by_contra hne
      have hmem : k ∈ supp j := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      rw [hspec, Finset.mem_singleton] at hmem; exact hk hmem
    have hy1 : yStar j (r j) = 1 := by
      have hsum1 :=
        (Optimization.mem_piStdSimplex_iff.mp (mem_simplexBlockSet_iff.mp hyStar j)).sum_eq_one
      rw [← Finset.add_sum_erase Finset.univ (yStar j) (Finset.mem_univ (r j))] at hsum1
      have htail : ∑ k ∈ Finset.univ.erase (r j), yStar j k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hzero k (Finset.mem_erase.mp hk).1
      linarith
    ext k; rw [phi_apply]; split_ifs with hk
    · subst hk; exact hy1
    · exact hzero k hk
  refine ⟨r, fun i ↦ ?_⟩
  have hham : (hammingDist (c i) r : ℝ) = ∑ j : Fin n, if c i j = r j then (0 : ℝ) else 1 := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : c i j = r j <;> simp [h]
  have hdiff : (hammingDist (c i) r : ℝ) - dSimplexVec (phiVec (c i)) yStar ≤ (bad.card : ℝ) := by
    rw [hham, dSimplexVec_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ (supp j).card = 1)]
    have hgood_zero : ∑ j ∈ good,
        ((if c i j = r j then (0 : ℝ) else 1) - dSimplex (phiVec (c i) j) (yStar j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [phiVec_apply, hr_good j hj, dSimplex_phi_phi, sub_self]
    have hbad_bound : ∑ j ∈ bad,
        ((if c i j = r j then (0 : ℝ) else 1) - dSimplex (phiVec (c i) j) (yStar j)) ≤
        (bad.card : ℝ) := by
      calc ∑ j ∈ bad,
              ((if c i j = r j then (0 : ℝ) else 1) - dSimplex (phiVec (c i) j) (yStar j))
          ≤ ∑ _j ∈ bad, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have h1 : (if c i j = r j then (0 : ℝ) else 1) ≤ (1 : ℝ) := by split_ifs <;> norm_num
            have h2 := dSimplex_phi_nonneg (c i j) (mem_simplexBlockSet_iff.mp hyStar j)
            rw [← phiVec_apply] at h2; linarith
        _ = (bad.card : ℝ) := by simp
    change ∑ j ∈ good, _ + ∑ j ∈ bad, _ ≤ (bad.card : ℝ); linarith
  have hbad_real : (bad.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hbad_le
  linarith [ht i]

/-- **LP relaxation rounding** (`list-dec-radius.tex`): the Hamming
Chebyshev radius of an `L`-tuple `c` in `[q]^n` exceeds its simplex-relaxed Chebyshev radius by
at most `L / n`. -/
theorem radH_le_radRelaxed_add {q n L : ℕ} (c : Fin L → Fin n → Fin q) :
    radH c ≤ radRelaxed (phiVec ∘ c) + (L : ℝ) / (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; rw [radH_def, radRelaxed_def]; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hL : L = 0
    · subst hL
      have hnat0 : natRadH c = 0 := by
        rw [natRadH_def]
        by_cases hne : Nonempty (Fin n → Fin q)
        · exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨Classical.arbitrary _, fun i ↦ Fin.elim0 i⟩)
        · have hemp : {m : ℕ | ∃ r : Fin n → Fin q, ∀ i : Fin 0, hammingDist (c i) r ≤ m} = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ hne ⟨r⟩
          rw [hemp, Nat.sInf_empty]
      rw [radH_def, hnat0, radRelaxed_def]; simp
    · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
      have : NeZero q := ⟨(c ⟨0, hL_pos⟩ ⟨0, hn_pos⟩).pos.ne'⟩
      obtain ⟨y₀, hy₀, hrad_eq⟩ := radRelaxed_eq_inv_mul_min_sup hL_pos c
      let t : ℝ := Finset.univ.sup' ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩
        fun i : Fin L ↦ dSimplexVec (phiVec (c i)) y₀
      have ht_nn : 0 ≤ t := le_trans (by
        rw [dSimplexVec_def]; exact Finset.sum_nonneg fun j _ ↦ by
          rw [phiVec_apply]; exact dSimplex_phi_nonneg _ (mem_simplexBlockSet_iff.mp hy₀ j))
        (Finset.le_sup' (fun i : Fin L ↦ dSimplexVec (phiVec (c i)) y₀)
          (Finset.mem_univ ⟨0, hL_pos⟩))
      let b : Fin n ⊕ Fin L → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ t)
      let z₀ : Fin L → ℝ := fun i ↦ t - dSimplexVec (phiVec (c i)) y₀
      let x₀ : (Fin n × Fin q) ⊕ Fin L → ℝ := Sum.elim (fun jk ↦ y₀ jk.1 jk.2) z₀
      have hx₀_feas : LinearProgramming.IsPrimalFeasible (lpMatrix c) b x₀ := by
        rw [LinearProgramming.isPrimalFeasible_iff]
        refine ⟨?_, ?_⟩
        · ext row
          rcases row with j | i
          · rw [lpMatrix_mulVec_inl]
            exact (Optimization.mem_piStdSimplex_iff.mp
              (mem_simplexBlockSet_iff.mp hy₀ j)).sum_eq_one
          · dsimp only [x₀]; rw [lpMatrix_mulVec_inr c y₀ z₀ i hy₀]; simp [b, z₀]
        · rintro (⟨j, k⟩ | i)
          · exact (Optimization.mem_piStdSimplex_iff.mp (mem_simplexBlockSet_iff.mp hy₀ j)).nonneg k
          · exact sub_nonneg.mpr (Finset.le_sup' (fun i' : Fin L ↦ dSimplexVec (phiVec (c i')) y₀)
              (Finset.mem_univ i))
      obtain ⟨xStar, hxStar_bfs, hxStar_card⟩ :=
        exists_basic_feasible_sol (lpMatrix c) b ⟨x₀, hx₀_feas⟩
      let yStar : Fin n → Fin q → ℝ := fun j k ↦ xStar (Sum.inl (j, k))
      let zStar : Fin L → ℝ := fun i ↦ xStar (Sum.inr i)
      have hxStar_feas := hxStar_bfs.isPrimalFeasible
      have hyStar_mem : yStar ∈ simplexBlockSet n (Fin q) := by
        rw [mem_simplexBlockSet_iff]; intro j
        rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
        refine ⟨fun k ↦ hxStar_feas.nonneg (Sum.inl (j, k)), ?_⟩
        have hrow := congrFun hxStar_feas.mulVec_eq (Sum.inl j)
        rw [lpMatrix_mulVec_inl] at hrow; exact hrow.trans (by simp [b])
      have hzStar_le : ∀ i : Fin L, dSimplexVec (phiVec (c i)) yStar ≤ t := fun i ↦ by
        have hrow := congrFun hxStar_feas.mulVec_eq (Sum.inr i)
        have hsum_eq : Sum.elim (fun jk : Fin n × Fin q ↦ yStar jk.1 jk.2) zStar = xStar := by
          ext (⟨j, k⟩ | i') <;> rfl
        rw [← hsum_eq, lpMatrix_mulVec_inr c yStar zStar i hyStar_mem] at hrow
        simp only [b, Sum.elim_inr] at hrow
        linarith [hxStar_feas.nonneg (Sum.inr i)]
      have hsupp_le : (Finset.univ.filter fun jk : Fin n × Fin q ↦ yStar jk.1 jk.2 ≠ 0).card ≤
          n + L := by
        let S : Finset (Fin n × Fin q) :=
          Finset.univ.filter fun jk : Fin n × Fin q ↦ yStar jk.1 jk.2 ≠ 0
        have hsub : S.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ activeSupport xStar := by
          intro col hcol
          obtain ⟨jk, hjk, rfl⟩ := Finset.mem_map.mp hcol
          rw [mem_activeSupport]; exact (Finset.mem_filter.mp hjk).2
        have hcard_le := (Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩).symm.trans_le
          ((Finset.card_le_card hsub).trans hxStar_card)
        simpa [Fintype.card_sum] using hcard_le
      obtain ⟨r, hr⟩ := round_bfs_to_word c hyStar_mem hzStar_le hsupp_le
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hrad_nn : 0 ≤ radRelaxed (phiVec ∘ c) := by
        rw [← hrad_eq]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ht_nn
      refine (radH_le_iff hn_pos (add_nonneg hrad_nn (by positivity))).mpr ⟨r, fun i ↦ ?_⟩
      have hdiv : (hammingDist (c i) r : ℝ) / n ≤ t / n + (L : ℝ) / n := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (hr i) hnpos.le
      have ht_div : t / n = radRelaxed (phiVec ∘ c) := by rw [div_eq_inv_mul]; exact hrad_eq
      rwa [ht_div] at hdiv

end LPRelaxation

/-! ### 2. Weighted Average Radius Formula -/

section WeightedAverageRadius

private lemma avgRad_objective_eq {q n L : ℕ}
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) {y : Fin n → Fin q → ℝ}
    (hy : y ∈ simplexBlockSet n (Fin q)) :
    ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) y =
      (n : ℝ) - ∑ j : Fin n, ∑ a : Fin q,
        y j a * ∑ i : Fin L, (if c i j = a then ω i else 0) := by
  have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
  have hterm : ∀ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) y =
      ∑ j : Fin n, ω i * (1 - y j (c i j)) := fun i ↦ by
    dsimp only [Function.comp_apply]; rw [dSimplexVec_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [phiVec_apply, dSimplex_phi_eq (c i j) (mem_simplexBlockSet_iff.mp hy j)]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hcol : ∀ j : Fin n, ∑ i : Fin L, ω i * (1 - y j (c i j)) =
      1 - ∑ a : Fin q, y j a * ∑ i : Fin L, (if c i j = a then ω i else 0) := fun j ↦ by
    have hsplit : ∑ i : Fin L, ω i * (1 - y j (c i j)) =
        (∑ i : Fin L, ω i) - ∑ i : Fin L, ω i * y j (c i j) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have hswap : ∑ a : Fin q, y j a * (∑ i : Fin L, if c i j = a then ω i else 0) =
        ∑ i : Fin L, ω i * y j (c i j) := by
      calc ∑ a : Fin q, y j a * (∑ i : Fin L, if c i j = a then ω i else 0)
          = ∑ a : Fin q, ∑ i : Fin L, if c i j = a then ω i * y j a else 0 :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        _ = ∑ i : Fin L, ∑ a : Fin q, if c i j = a then ω i * y j a else 0 := Finset.sum_comm
        _ = ∑ i : Fin L, ω i * y j (c i j) := by simp
    rw [hsplit, hω_prob.sum_eq_one, hswap]
  simp_rw [hcol, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- **Weighted average radius closed form** (`list-dec-radius.tex`):
for `0 < q`, `0 < n`, and `ω ∈ Δ([L])`, `avgRad ω (phiVec ∘ c)` equals
`1 - n⁻¹ ∑_j maxOmega ω (fun i ↦ c i j)`. -/
theorem avgRad_eq_sum_sub_maxOmega {q n L : ℕ} (hq : 0 < q) (hn : 0 < n)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRad ω (phiVec ∘ c) = 1 - (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let q₀ : Fin q := ⟨0, hq⟩
  have hmax_def : ∀ j : Fin n, maxOmega ω (fun i ↦ c i j) =
      Finset.univ.sup' ⟨q₀, Finset.mem_univ q₀⟩
        fun a : Fin q ↦ ∑ i : Fin L, if c i j = a then ω i else 0 := fun j ↦ by
    rw [maxOmega_def]; simp [hq]
  have hlow : ∀ y ∈ simplexBlockSet n (Fin q),
      (n : ℝ) - ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) ≤
        ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) y := fun y hy ↦ by
    rw [avgRad_objective_eq hω c hy]
    refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) _
    have hyj := Optimization.mem_piStdSimplex_iff.mp (mem_simplexBlockSet_iff.mp hy j)
    have hle : ∀ a : Fin q,
        (∑ i : Fin L, if c i j = a then ω i else 0) ≤ maxOmega ω (fun i ↦ c i j) := fun a ↦ by
      rw [hmax_def j]
      exact Finset.le_sup' (fun a' : Fin q ↦ ∑ i : Fin L, if c i j = a' then ω i else 0)
        (Finset.mem_univ a)
    calc ∑ a : Fin q, y j a * ∑ i : Fin L, (if c i j = a then ω i else 0)
        ≤ ∑ a : Fin q, y j a * maxOmega ω (fun i ↦ c i j) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle a) (hyj.nonneg a)
      _ = (∑ a : Fin q, y j a) * maxOmega ω (fun i ↦ c i j) := (Finset.sum_mul _ _ _).symm
      _ = maxOmega ω (fun i ↦ c i j) := by rw [hyj.sum_eq_one, one_mul]
  have hmax_ex : ∀ j : Fin n, ∃ a : Fin q,
      (∑ i : Fin L, if c i j = a then ω i else 0) = maxOmega ω (fun i ↦ c i j) := fun j ↦ by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨q₀, Finset.mem_univ q₀⟩
      (fun a : Fin q ↦ ∑ i : Fin L, if c i j = a then ω i else 0)
    exact ⟨a, by rw [hmax_def j, ha]⟩
  choose aStar haStar using hmax_ex
  let yStar : Fin n → Fin q → ℝ := fun j ↦ phi (aStar j)
  have hyStar_mem : yStar ∈ simplexBlockSet n (Fin q) :=
    mem_simplexBlockSet_iff.mpr fun j ↦ phi_mem_stdSimplex (aStar j)
  have hyStar_val : ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) yStar =
      (n : ℝ) - ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) := by
    rw [avgRad_objective_eq hω c hyStar_mem]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_a : ∑ a : Fin q, yStar j a * ∑ i : Fin L, (if c i j = a then ω i else 0) =
        ∑ i : Fin L, if c i j = aStar j then ω i else 0 := by simp [yStar, phi_apply]
    rw [hsum_a, haStar j]
  have hsInf : sInf ((fun y : Fin n → Fin q → ℝ ↦
      ∑ i : Fin L, ω i * dSimplexVec ((phiVec ∘ c) i) y) '' simplexBlockSet n (Fin q)) =
      (n : ℝ) - ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) :=
    le_antisymm (csInf_le ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy⟩
      ⟨yStar, hyStar_mem, hyStar_val⟩)
      (le_csInf (nonempty_simplexBlockSet.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy))
  rw [avgRad_def, hsInf, mul_sub, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne']

private lemma sum_maxOmega_eq_sum_tupleType {q n L : ℕ}
    (ω : Fin L → ℝ) (c : Fin L → Fin n → Fin q) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) =
      ∑ u : Fin L → Fin q, tupleType c u * maxOmega ω u := by
  classical
  have hsplit : ∑ j : Fin n, maxOmega ω (fun i ↦ c i j) =
      ∑ u : Fin L → Fin q,
        ((Finset.univ.filter fun j : Fin n ↦ (fun i ↦ c i j) = u).card : ℝ) *
          maxOmega ω u := by
    have hpt : ∀ j : Fin n, maxOmega ω (fun i ↦ c i j) =
        ∑ u : Fin L → Fin q, if (fun i ↦ c i j) = u then maxOmega ω u else 0 := fun j ↦ by simp
    simp_rw [hpt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [tupleType_def, mul_assoc]

/-- Type-grouped expression for the weighted average radius in terms of `tupleType` and
`maxOmega` (`list-dec-radius.tex`). -/
theorem avgRad_eq_one_sub_sum_tupleType {q n L : ℕ} (hq : 0 < q) (hn : 0 < n)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRad ω (phiVec ∘ c) = 1 - ∑ u : Fin L → Fin q, tupleType c u * maxOmega ω u := by
  rw [avgRad_eq_sum_sub_maxOmega hq hn hω c, sum_maxOmega_eq_sum_tupleType ω c]

end WeightedAverageRadius

/-! ### 3. Minimax Duality for Relaxed Radius -/

section MinimaxDuality

/-- **Minimax attainment for relaxed radius**: for `0 < L` and `0 < q`, there exists a weight
distribution `ω ∈ Optimization.piStdSimplex (Fin L)` whose weighted average radius attains
`radRelaxed (phiVec ∘ c)` (`list-dec-radius.tex`, minimax lemma). -/
theorem exists_mem_stdSimplex_avgRad_eq_radRelaxed {q n L : ℕ} [NeZero q] (hL : 0 < L)
    (c : Fin L → Fin n → Fin q) :
    ∃ ω ∈ Optimization.piStdSimplex (Fin L), avgRad ω (phiVec ∘ c) = radRelaxed (phiVec ∘ c) := by
  have : Nonempty (Fin q) := ⟨⟨0, NeZero.pos q⟩⟩
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let X : Set (Fin n → Fin q → ℝ) := simplexBlockSet n (Fin q)
  let Y : Set (Fin L → ℝ) := Optimization.piStdSimplex (Fin L)
  let K : (Fin n → Fin q → ℝ) → (Fin L → ℝ) → ℝ :=
    fun y ω ↦ ∑ i : Fin L, ω i * dSimplexVec (phiVec (c i)) y
  have hbdd_below : ∀ ω ∈ Y, BddBelow ((fun y ↦ K y ω) '' X) := fun ω hω ↦ ⟨0, by
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((Optimization.mem_piStdSimplex_iff.mp hω).nonneg i) (by
        rw [dSimplexVec_def]; exact Finset.sum_nonneg fun j _ ↦ by
          rw [phiVec_apply]; exact dSimplex_phi_nonneg (c i j) (mem_simplexBlockSet_iff.mp hy j))⟩
  have hlsc : ∀ ω ∈ Y, LowerSemicontinuousOn (fun y ↦ K y ω) X := fun ω _ ↦
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul
        (continuous_dSimplexVec (phiVec (c i)))).continuousOn.lowerSemicontinuousOn
  have hqconv : ∀ ω ∈ Y, QuasiconvexOn ℝ X (fun y ↦ K y ω) := fun ω _ ↦
    ConvexOn.quasiconvexOn ⟨convex_simplexBlockSet, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      have hcomb : a • y₁ + b • y₂ ∈ X := convex_simplexBlockSet hy₁ hy₂ ha hb hab
      have hlin : ∀ i : Fin L, dSimplexVec (phiVec (c i)) (a • y₁ + b • y₂) =
          a * dSimplexVec (phiVec (c i)) y₁ + b * dSimplexVec (phiVec (c i)) y₂ := fun i ↦ by
        rw [dSimplexVec_def, dSimplexVec_def, dSimplexVec_def, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [phiVec_apply, dSimplex_phi_eq (c i j) (mem_simplexBlockSet_iff.mp hcomb j),
          dSimplex_phi_eq (c i j) (mem_simplexBlockSet_iff.mp hy₁ j),
          dSimplex_phi_eq (c i j) (mem_simplexBlockSet_iff.mp hy₂ j)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc 1 - (a * y₁ j (c i j) + b * y₂ j (c i j))
            = (a + b) - (a * y₁ j (c i j) + b * y₂ j (c i j)) := by rw [hab]
          _ = a * (1 - y₁ j (c i j)) + b * (1 - y₂ j (c i j)) := by ring
      dsimp only [K]
      simp_rw [hlin, mul_add, Finset.sum_add_distrib]
      exact le_of_eq (congrArg₂ (· + ·)
        (by simp only [smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring)
        (by simp only [smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring))⟩
  have husc : ∀ y ∈ X, UpperSemicontinuousOn (fun ω ↦ K y ω) Y := fun y _ ↦
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ y ∈ X, QuasiconcaveOn ℝ Y (fun ω ↦ K y ω) := fun y _ ↦
    ConcaveOn.quasiconcaveOn ⟨Optimization.convex_piStdSimplex, fun ω₁ _ ω₂ _ a b _ _ _ ↦ by
      dsimp only [K]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      exact le_of_eq (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ by ring) (Finset.sum_congr rfl fun i _ ↦ by ring))⟩
  obtain ⟨ωStar, hωStar, hEq, _⟩ := Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
    nonempty_simplexBlockSet Optimization.nonempty_piStdSimplex Optimization.isCompact_piStdSimplex
    hbdd_below hlsc hqconv husc hqconc
  have hsup : ∀ y : Fin n → Fin q → ℝ, sSup ((fun ω ↦ K y ω) '' Y) =
      Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        fun i : Fin L ↦ dSimplexVec (phiVec (c i)) y := fun y ↦ by
    classical
    let g : Fin L → ℝ := fun i ↦ dSimplexVec (phiVec (c i)) y
    have hle : ∀ ω ∈ Y, K y ω ≤ Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ g := fun ω hω ↦ by
      have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
      calc K y ω
          ≤ ∑ i : Fin L, ω i * Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ g :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ i)) (hω_prob.nonneg i)
        _ = (∑ i : Fin L, ω i) * Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ g :=
            (Finset.sum_mul _ _ _).symm
        _ = Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ g := by rw [hω_prob.sum_eq_one, one_mul]
    obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ g
    have hsingle : K y (Pi.single iStar (1 : ℝ)) = g iStar := by simp [K, g, Pi.single_apply]
    refine le_antisymm (csSup_le (Optimization.nonempty_piStdSimplex.image _) fun _ ⟨ω, hω, heq⟩ ↦
      heq ▸ hle ω hω) ?_
    rw [hiStar, ← hsingle]
    exact le_csSup ⟨Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ g,
      fun _ ⟨ω, hω, heq⟩ ↦ heq ▸ hle ω hω⟩
      ⟨Pi.single iStar 1, Optimization.single_mem_piStdSimplex iStar, rfl⟩
  have hminimax : GameTheory.minimaxValue X Y K =
      sInf ((fun y : Fin n → Fin q → ℝ ↦
        Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          fun i : Fin L ↦ dSimplexVec ((phiVec ∘ c) i) y) '' X) := by
    rw [GameTheory.minimaxValue_def]; congr 1; ext z
    simp only [Set.mem_image]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by
      dsimp only [Function.comp_apply]; rw [hsup y]
  refine ⟨ωStar, hωStar, ?_⟩
  rw [avgRad_def, radRelaxed_def]; simp only [hL, dite_true, Function.comp_apply]
  exact congrArg (fun v : ℝ ↦ (n : ℝ)⁻¹ * v) (hEq.trans hminimax)

/-- **Minimax duality for relaxed radius** (`list-dec-radius.tex`): for `0 < L` and `0 < q`,
`radRelaxed (phiVec ∘ c) = sSup ((fun ω ↦ avgRad ω (phiVec ∘ c)) '' piStdSimplex (Fin L))`. -/
theorem radRelaxed_eq_sSup_avgRad {q n L : ℕ} [NeZero q] (hL : 0 < L)
    (c : Fin L → Fin n → Fin q) :
    radRelaxed (phiVec ∘ c) =
      sSup ((fun ω ↦ avgRad ω (phiVec ∘ c)) '' Optimization.piStdSimplex (Fin L)) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨ωStar, hωStar, heq⟩ := exists_mem_stdSimplex_avgRad_eq_radRelaxed hL c
  have hbdd : BddAbove ((fun ω ↦ avgRad ω (phiVec ∘ c)) '' Optimization.piStdSimplex (Fin L)) :=
    ⟨radRelaxed (phiVec ∘ c), fun _ ⟨_, hω, h⟩ ↦ h ▸ avgRad_le_radRelaxed hL hω c⟩
  exact le_antisymm (heq ▸ le_csSup hbdd ⟨ωStar, hωStar, rfl⟩)
    (csSup_le (Optimization.nonempty_piStdSimplex.image _)
      fun _ ⟨_, hω, h⟩ ↦ h ▸ avgRad_le_radRelaxed hL hω c)

end MinimaxDuality

/-! ### 4. Finiteness of Maximizing Weights -/

section FiniteWeights

private def sigPolytope {q L : ℕ} (S : (Fin L → Fin q) → Fin q) : Set (Fin L → ℝ) :=
  {ω ∈ Optimization.piStdSimplex (Fin L) |
    ∀ (u : Fin L → Fin q) (y : Fin q),
      (∑ i : Fin L, if u i = y then ω i else 0) ≤
        ∑ i : Fin L, if u i = S u then ω i else 0}

private def linSubConstAffine {L : ℕ} (w : Fin L → ℝ) (b : ℝ) : (Fin L → ℝ) →ᴬ[ℝ] ℝ where
  toFun ω := (∑ i : Fin L, w i * ω i) - b
  linear := ∑ i : Fin L, w i • LinearMap.proj i
  map_vadd' p v := by
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    ring
  cont :=
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i)).sub continuous_const

private lemma linSubConstAffine_apply {L : ℕ} (w : Fin L → ℝ) (b : ℝ) (ω : Fin L → ℝ) :
    linSubConstAffine w b ω = (∑ i : Fin L, w i * ω i) - b := rfl

private lemma isConvexPolyhedron_sigPolytope {q L : ℕ} (S : (Fin L → Fin q) → Fin q) :
    TauCeti.IsConvexPolyhedron (sigPolytope S) := by
  classical
  let g : (Fin L ⊕ Bool) ⊕ ((Fin L → Fin q) × Fin q) → ((Fin L → ℝ) →ᴬ[ℝ] ℝ)
    | Sum.inl (Sum.inl i) => linSubConstAffine (fun k ↦ if k = i then -1 else 0) 0
    | Sum.inl (Sum.inr true) => linSubConstAffine (fun _ ↦ 1) 1
    | Sum.inl (Sum.inr false) => linSubConstAffine (fun _ ↦ -1) (-1)
    | Sum.inr (u, y) =>
        linSubConstAffine (fun i ↦ (if u i = y then (1 : ℝ) else 0) - if u i = S u then 1 else 0) 0
  have heq : sigPolytope S = {ω : Fin L → ℝ | ∀ idx, g idx ω ≤ 0} := by
    ext ω
    simp only [sigPolytope, ProbabilityTheory.isProbDist_iff,
      Set.mem_ofPred_eq, Sum.forall, Bool.forall_bool, Prod.forall, g, linSubConstAffine_apply]
    have hdiff : ∀ (u : Fin L → Fin q) (y : Fin q),
        ∑ i : Fin L, ((if u i = y then (1 : ℝ) else 0) - if u i = S u then 1 else 0) * ω i =
          (∑ i : Fin L, if u i = y then ω i else 0) -
            ∑ i : Fin L, if u i = S u then ω i else 0 := fun u y ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    refine ⟨fun ⟨⟨hnn, hsum1⟩, hsig⟩ ↦ ⟨⟨fun i ↦ by simp; linarith [hnn i],
        by simp; linarith, by simp; linarith⟩, fun u y ↦ by rw [hdiff]; linarith [hsig u y]⟩,
      fun ⟨⟨hnn, hge1, hle1⟩, hsig⟩ ↦ ⟨⟨fun i ↦ by have := hnn i; simp at this; linarith,
        by simp at hge1 hle1; linarith⟩,
        fun u y ↦ by have := hsig u y; rw [hdiff] at this; linarith⟩⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isCompact_sigPolytope {q L : ℕ} (S : (Fin L → Fin q) → Fin q) :
    IsCompact (sigPolytope S) :=
  Optimization.isCompact_piStdSimplex.of_isClosed_subset
    (isConvexPolyhedron_sigPolytope S).isClosed fun _ hω ↦ hω.1

private lemma finite_extremePoints_sigPolytope {q L : ℕ} (S : (Fin L → Fin q) → Fin q) :
    ((sigPolytope S).extremePoints ℝ).Finite := by
  by_cases hne : (sigPolytope S).Nonempty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (Convex.isCompactPolyhedron_iff.mpr
        ⟨hne, isCompact_sigPolytope S, isConvexPolyhedron_sigPolytope S⟩)).2.extremePoints_finite
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, extremePoints_empty]
    exact Set.finite_empty

/-- **Finite maximizing weight set** (`list-dec-radius.tex`): for any
`q > 0` and `L > 0`, there exists a finite set `Ω ⊆ Optimization.piStdSimplex (Fin L)` (depending
only on `q` and `L`) such that for every `n` and every `L`-tuple `c : Fin L → Fin n → Fin q`,
`radRelaxed (phiVec ∘ c)` is attained by `avgRad ω (phiVec ∘ c)` for some `ω ∈ Ω`. -/
theorem exists_finset_omega_radRelaxed (q L : ℕ) [NeZero q] (hL : 0 < L) :
    ∃ Ω : Finset (Fin L → ℝ),
      (∀ ω ∈ Ω, ω ∈ Optimization.piStdSimplex (Fin L)) ∧
        ∀ (n : ℕ) (c : Fin L → Fin n → Fin q),
          ∃ ω ∈ Ω, avgRad ω (phiVec ∘ c) = radRelaxed (phiVec ∘ c) := by
  classical
  have hq : 0 < q := NeZero.pos q
  let extFinset : ((Fin L → Fin q) → Fin q) → Finset (Fin L → ℝ) :=
    fun S ↦ (finite_extremePoints_sigPolytope S).toFinset
  let Ω : Finset (Fin L → ℝ) := Finset.univ.biUnion extFinset
  refine ⟨Ω, fun ω hω ↦ ?_, fun n c ↦ ?_⟩
  · obtain ⟨S, _, hωS⟩ := Finset.mem_biUnion.mp hω
    exact (extremePoints_subset ((finite_extremePoints_sigPolytope S).mem_toFinset.mp hωS)).1
  · obtain ⟨ωStar, hωStar_simp, hωStar_eq⟩ := exists_mem_stdSimplex_avgRad_eq_radRelaxed hL c
    have hsig_ex : ∀ u : Fin L → Fin q, ∃ y : Fin q,
        (∑ i : Fin L, if u i = y then ωStar i else 0) = maxOmega ωStar u := fun u ↦ by
      rw [maxOmega_def]; simp only [hq, dite_true]
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
        fun a : Fin q ↦ ∑ i : Fin L, if u i = a then ωStar i else 0
      exact ⟨y, hy.symm⟩
    let S : (Fin L → Fin q) → Fin q := fun u ↦ Classical.choose (hsig_ex u)
    have hωStar_mem : ωStar ∈ sigPolytope S := by
      refine ⟨hωStar_simp, fun u y ↦ ?_⟩
      rw [Classical.choose_spec (hsig_ex u), maxOmega_def]; simp only [hq, dite_true]
      exact Finset.le_sup' (fun a : Fin q ↦ ∑ i : Fin L, if u i = a then ωStar i else 0)
        (Finset.mem_univ y)
    have hPoly : Convex.IsPolytope (sigPolytope S) :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
        (Convex.isCompactPolyhedron_iff.mpr
          ⟨⟨ωStar, hωStar_mem⟩, isCompact_sigPolytope S, isConvexPolyhedron_sigPolytope S⟩)).2
    have hhull : ωStar ∈ convexHull ℝ ((extFinset S : Set (Fin L → ℝ))) := by
      rw [(finite_extremePoints_sigPolytope S).coe_toFinset, ← hPoly.convexHull_extremePoints]
      exact hωStar_mem
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hhull
    have hExt_ne : (extFinset S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hw_sum
      exact zero_ne_one hw_sum
    by_cases hn : n = 0
    · obtain ⟨ωMax, hωMax_ext⟩ := hExt_ne
      refine ⟨ωMax, Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, hωMax_ext⟩, ?_⟩
      subst hn; rw [avgRad_def, radRelaxed_def]; simp [hL]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let L_c : (Fin L → ℝ) →ₗ[ℝ] ℝ :=
        ∑ u : Fin L → Fin q, tupleType c u •
          ∑ i : Fin L, if u i = S u then LinearMap.proj i else 0
      let g : (Fin L → ℝ) → ℝ := fun ω ↦ 1 - L_c ω
      have hL_c : ∀ ω : Fin L → ℝ, L_c ω =
          ∑ u : Fin L → Fin q, tupleType c u * ∑ i : Fin L, if u i = S u then ω i else 0 :=
        fun ω ↦ by
          simp only [L_c, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun u _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          split_ifs <;> simp
      have havg_eq : ∀ ω ∈ sigPolytope S, avgRad ω (phiVec ∘ c) = g ω := fun ω hω ↦ by
        rw [avgRad_eq_one_sub_sum_tupleType hq hn_pos hω.1 c]
        dsimp only [g]; rw [hL_c ω]
        congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_; congr 1
        rw [maxOmega_def]; simp only [hq, dite_true]
        exact le_antisymm (Finset.sup'_le _ _ fun y _ ↦ hω.2 u y)
          (Finset.le_sup' (fun y : Fin q ↦ ∑ i : Fin L, if u i = y then ω i else 0)
            (Finset.mem_univ (S u)))
      obtain ⟨ωMax, hωMax_ext, hωMax_sup⟩ := Finset.exists_mem_eq_sup' hExt_ne g
      have hωMax_poly : ωMax ∈ sigPolytope S :=
        extremePoints_subset ((finite_extremePoints_sigPolytope S).mem_toFinset.mp hωMax_ext)
      have hωStar_le : g ωStar ≤ g ωMax := by
        have hlin_sum : g ωStar = ∑ e ∈ extFinset S, w e * g e := by
          dsimp only [g]; rw [← hw_eq, map_sum]
          have hsm : ∑ e ∈ extFinset S, L_c (w e • e) = ∑ e ∈ extFinset S, w e * L_c e :=
            Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, smul_eq_mul]
          rw [hsm]
          calc 1 - ∑ e ∈ extFinset S, w e * L_c e
              = (∑ e ∈ extFinset S, w e) * 1 - ∑ e ∈ extFinset S, w e * L_c e := by
                rw [hw_sum, one_mul]
            _ = ∑ e ∈ extFinset S, w e * (1 - L_c e) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun e _ ↦ by ring
        calc g ωStar = ∑ e ∈ extFinset S, w e * g e := hlin_sum
          _ ≤ ∑ e ∈ extFinset S, w e * g ωMax :=
              Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left
                (hωMax_sup ▸ Finset.le_sup' g he) (hw_nn e he)
          _ = (∑ e ∈ extFinset S, w e) * g ωMax := (Finset.sum_mul _ _ _).symm
          _ = g ωMax := by rw [hw_sum, one_mul]
      refine ⟨ωMax, Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, hωMax_ext⟩, ?_⟩
      refine le_antisymm (avgRad_le_radRelaxed hL hωMax_poly.1 c) ?_
      rw [← hωStar_eq, havg_eq ωStar hωStar_mem, havg_eq ωMax hωMax_poly]
      exact hωStar_le

end FiniteWeights

end Papers.arxiv_2309_01800
