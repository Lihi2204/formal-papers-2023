module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyile Liang, Yaling Wang, Yi Wang,
   "Analytic aspects of generalized central trinomial coefficients", arXiv:2303.06922,
   https://arxiv.org/abs/2303.06922, DOI: https://doi.org/10.1016/j.jmaa.2023.127424. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Combinatorics.Enumerative.CentralTrinomial
public import PaperLib.Probability.CentralLimitTheorem.BenderLocal
public import Papers.arxiv_2303_06922.Defs
public import Papers.arxiv_2303_06922.PolyaFrequency

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2: Real-Rootedness, Total Positivity, and Asymptotic Normality

Formalization of Section 2 of Huyile Liang, Yaling Wang, and Yi Wang, *Analytic aspects of
generalized central trinomial coefficients* (`arXiv:2303.06922`, JMAA 2023):

- **Theorem 2.1** (`centralTrinomialPoly_isPosLeadRealRooted`,
  `centralTrinomialPoly_strictlyInterlaces_succ`,
  `centralTrinomialPoly_strictlyInterlaces_add_two`): every central trinomial polynomial
  `\mathscr{T}_n(x) = ∑_{k=0}^{⌊n/2⌋} T(n, k) x^k` is real-rooted with positive leading
  coefficient and strictly interlaces both `\mathscr{T}_{n+1}` and `\mathscr{T}_{n+2}`.
- **Theorem 2.2** (`isPolyaFreq_inv_factorial`, `trinomialMatrix_isTotallyNonneg`): the
  reciprocal factorial sequence `(1 / k!)_{k ≥ 0}` is a Pólya frequency sequence, and the
  infinite trinomial matrix `[T(n, k)]_{n, k ≥ 0}` is totally nonnegative (totally positive
  in Karlin's sense).
- **Lemma 2.3** (`lemma_bender_realRooted_asymptoticallyNormal`) and **Theorem 2.4**
  (`trinomialEntry_isAsymptoticallyNormal`): asymptotic normality (both central and local
  limit theorems) of `T(n, k)`, together with the counterexamples at `n = 4` to the
  paper's stated range `n ≥ 4` and monotonicity direction for `T_{n-1} / T_n`, and the sharp
  log-convexity bound `T_n^2 ≤ T_{n-1} T_{n+1}` for all `n ≥ 5`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_06922

open scoped BigOperators Nat Topology
open Filter Matrix Polynomial ProbabilityTheory

/-! ### 1. Real-Rootedness and Strict Interlacing (Theorem 2.1) -/

private lemma root_lt_zero_of_coeff_nonneg_of_eval_zero_pos {f : ℝ[X]}
    (hcoeff : ∀ k, 0 ≤ f.coeff k) (h0 : 0 < f.eval 0) {r : ℝ} (hr : r ∈ f.roots) : r < 0 := by
  have hf0 : f ≠ 0 := ne_zero_of_mem_roots hr
  have hfr : f.eval r = 0 := (mem_roots hf0).mp hr
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hpos
  · linarith
  · linarith [eval_pos_of_coeff_nonneg hf0 hcoeff hpos]

private lemma sign_mul_list_prod_sub :
    ∀ (L : List ℝ) (x : ℝ) (k : ℕ), k ≤ L.length →
      (∀ j (hj : j < L.length), j < k → x < L[j]) →
      (∀ j (hj : j < L.length), k ≤ j → L[j] < x) →
      0 < (-1 : ℝ) ^ k * (L.map fun r ↦ x - r).prod
  | [], _, k, hk, _, _ => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; simp
  | a :: tl, x, 0, _, _, hpos => by
    have ha : a < x := hpos 0 (by simp) (Nat.zero_le _)
    have htl := sign_mul_list_prod_sub tl x 0 (Nat.zero_le _)
      (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))
      (fun j hj _ ↦ hpos (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.zero_le _))
    simp only [pow_zero, one_mul, List.map_cons, List.prod_cons] at htl ⊢
    exact mul_pos (sub_pos.mpr ha) htl
  | a :: tl, x, k + 1, hk, hneg, hpos => by
    have ha : x < a := hneg 0 (by simp) (Nat.zero_lt_succ _)
    have htl := sign_mul_list_prod_sub tl x k (Nat.le_of_succ_le_succ hk)
      (fun j hj hjk ↦ hneg (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjk))
      (fun j hj hkj ↦ hpos (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_le_succ hkj))
    simp only [List.map_cons, List.prod_cons]
    have hrew : (-1 : ℝ) ^ (k + 1) * ((x - a) * (tl.map fun r ↦ x - r).prod) =
        (a - x) * ((-1 : ℝ) ^ k * (tl.map fun r ↦ x - r).prod) := by
      rw [pow_succ]; ring
    rw [hrew]
    exact mul_pos (sub_pos.mpr ha) htl

private lemma strictlyInterlaces_strictAnti_left {g f : ℝ[X]} (h : StrictlyInterlaces g f)
    {i j : ℕ} (hi : i < g.sortedRootsDesc.length) (hj : j < g.sortedRootsDesc.length)
    (hij : i < j) : g.sortedRootsDesc[j] < g.sortedRootsDesc[i] := by
  rw [strictlyInterlaces_iff] at h
  obtain ⟨hg, hf, hdeg, h1, h2⟩ := h
  have hgl : g.sortedRootsDesc.length = g.natDegree := length_sortedRootsDesc_of_splits hg.splits
  have hfl : f.sortedRootsDesc.length = f.natDegree := length_sortedRootsDesc_of_splits hf.splits
  calc g.sortedRootsDesc[j]
      < f.sortedRootsDesc[j]'(by omega) := h1 j hj (by omega)
    _ ≤ f.sortedRootsDesc[i + 1]'(by omega) := sortedRootsDesc_antitone (by omega) (by omega) hij
    _ < g.sortedRootsDesc[i] := h2 i hi (by omega)

private lemma strictlyInterlaces_strictAnti_right {g f : ℝ[X]} (h : StrictlyInterlaces g f)
    {i j : ℕ} (hi : i < f.sortedRootsDesc.length) (hj : j < f.sortedRootsDesc.length)
    (hij : i < j) : f.sortedRootsDesc[j] < f.sortedRootsDesc[i] := by
  rw [strictlyInterlaces_iff] at h
  obtain ⟨hg, hf, hdeg, h1, h2⟩ := h
  have hgl : g.sortedRootsDesc.length = g.natDegree := length_sortedRootsDesc_of_splits hg.splits
  have hfl : f.sortedRootsDesc.length = f.natDegree := length_sortedRootsDesc_of_splits hf.splits
  calc f.sortedRootsDesc[j]
      ≤ f.sortedRootsDesc[i + 1]'(by omega) := sortedRootsDesc_antitone (by omega) hj hij
    _ < g.sortedRootsDesc[i]'(by omega) := h2 i (by omega) (by omega)
    _ < f.sortedRootsDesc[i] := h1 i (by omega) hi

private lemma strictlyInterlaces_sign_left {g f : ℝ[X]} (h : StrictlyInterlaces g f)
    {i : ℕ} (hi : i < f.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ i * g.eval f.sortedRootsDesc[i] := by
  rw [strictlyInterlaces_iff] at h
  obtain ⟨hg, hf, hdeg, h1, h2⟩ := h
  have hgl : g.sortedRootsDesc.length = g.natDegree := length_sortedRootsDesc_of_splits hg.splits
  have hfl : f.sortedRootsDesc.length = f.natDegree := length_sortedRootsDesc_of_splits hf.splits
  rw [eval_eq_leadingCoeff_mul_prod_sortedRootsDesc hg.splits, ← mul_assoc,
    mul_comm ((-1 : ℝ) ^ i) g.leadingCoeff, mul_assoc]
  refine mul_pos hg.leadingCoeff_pos (sign_mul_list_prod_sub _ _ i (by omega) ?_ ?_)
  · intro j hj hji
    exact lt_of_le_of_lt (sortedRootsDesc_antitone (by omega) hi hji) (h2 j hj (by omega))
  · intro j hj hij
    exact lt_of_le_of_lt (sortedRootsDesc_antitone (by omega) hj hij) (h1 i (by omega) hi)

private lemma strictlyInterlaces_sign_right {g f : ℝ[X]} (h : StrictlyInterlaces g f)
    {i : ℕ} (hi : i < g.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ (i + 1) * f.eval g.sortedRootsDesc[i] := by
  rw [strictlyInterlaces_iff] at h
  obtain ⟨hg, hf, hdeg, h1, h2⟩ := h
  have hgl : g.sortedRootsDesc.length = g.natDegree := length_sortedRootsDesc_of_splits hg.splits
  have hfl : f.sortedRootsDesc.length = f.natDegree := length_sortedRootsDesc_of_splits hf.splits
  rw [eval_eq_leadingCoeff_mul_prod_sortedRootsDesc hf.splits, ← mul_assoc,
    mul_comm ((-1 : ℝ) ^ (i + 1)) f.leadingCoeff, mul_assoc]
  refine mul_pos hf.leadingCoeff_pos (sign_mul_list_prod_sub _ _ (i + 1) (by omega) ?_ ?_)
  · intro j hj hji
    exact lt_of_le_of_lt (sortedRootsDesc_antitone (by omega) hi (Nat.lt_succ_iff.mp hji))
      (h1 j (by omega) hj)
  · intro j hj hij
    exact lt_of_le_of_lt (sortedRootsDesc_antitone (by omega) hj hij) (h2 i hi (by omega))

private lemma exists_lt_sign_eval_pos {f : ℝ[X]} (hf : 0 < f.leadingCoeff)
    (hdeg : 1 ≤ f.natDegree) (B : ℝ) :
    ∃ t : ℝ, t < B ∧ 0 < (-1 : ℝ) ^ f.natDegree * f.eval t := by
  set m := f.natDegree
  set S : ℝ := ∑ k ∈ Finset.range m, |f.coeff k|
  set u : ℝ := max (max 1 (-B + 1)) (S / f.leadingCoeff + 1)
  have hu1 : 1 ≤ u := le_trans (le_max_left 1 _) (le_max_left _ _)
  have huB : -u < B := by
    linarith [le_trans (le_max_right 1 (-B + 1)) (le_max_left _ (S / f.leadingCoeff + 1))]
  have huS : S / f.leadingCoeff + 1 ≤ u := le_max_right _ _
  refine ⟨-u, huB, ?_⟩
  rw [eval_eq_sum_range, Finset.sum_range_succ, mul_add]
  have hlead : (-1 : ℝ) ^ m * (f.coeff m * (-u) ^ m) = f.leadingCoeff * u ^ m := by
    rw [← leadingCoeff, neg_pow]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    linear_combination f.leadingCoeff * u ^ m * hsq
  rw [hlead]
  have hbound : |∑ k ∈ Finset.range m, f.coeff k * (-u) ^ k| ≤ S * u ^ (m - 1) := by
    calc |∑ k ∈ Finset.range m, f.coeff k * (-u) ^ k|
        ≤ ∑ k ∈ Finset.range m, |f.coeff k * (-u) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, |f.coeff k| * u ^ (m - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (show 0 ≤ u by linarith)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hu1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (abs_nonneg _)
      _ = S * u ^ (m - 1) := (Finset.sum_mul _ _ _).symm
  have habs_rest : |(-1 : ℝ) ^ m * ∑ k ∈ Finset.range m, f.coeff k * (-u) ^ k| ≤
      S * u ^ (m - 1) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hbound
  have hgt : S * u ^ (m - 1) < f.leadingCoeff * u ^ m := by
    have hpow : u ^ m = u * u ^ (m - 1) := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ, mul_comm]
    rw [hpow, ← mul_assoc]
    have hcoeff : S < f.leadingCoeff * u := by
      have hdiv : S / f.leadingCoeff < u := by linarith
      rw [mul_comm]; exact (div_lt_iff₀ hf).mp hdiv
    exact mul_lt_mul_of_pos_right hcoeff (pow_pos (by linarith) _)
  linarith [(abs_le.mp habs_rest).1]

private lemma exists_root_Ioo_of_mul_neg {f : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : f.eval a * f.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, f.eval r = 0 := by
  have hcont : ContinuousOn (fun x ↦ f.eval x) (Set.Icc a b) := f.continuous.continuousOn
  have ha0 : f.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb0 : f.eval b ≠ 0 := fun h ↦ by simp [h] at hsign
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · obtain ⟨r, hrIcc, hfr⟩ := intermediate_value_Icc hab.le hcont ⟨ha_neg.le, by nlinarith⟩
    refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩, hfr⟩
    · rintro rfl; exact ha0 hfr
    · rintro rfl; exact hb0 hfr
  · obtain ⟨r, hrIcc, hfr⟩ := intermediate_value_Icc' hab.le hcont ⟨by nlinarith, ha_pos.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hrIcc.1 ?_, lt_of_le_of_ne hrIcc.2 ?_⟩, hfr⟩
    · rintro rfl; exact ha0 hfr
    · rintro rfl; exact hb0 hfr

private lemma mul_neg_of_alt_sign {a b : ℝ} {k : ℕ}
    (ha : 0 < (-1 : ℝ) ^ (k + 1) * a) (hb : 0 < (-1 : ℝ) ^ k * b) : a * b < 0 := by
  have hpow : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
  have hprod := mul_pos ha hb
  have hrew : ((-1 : ℝ) ^ (k + 1) * a) * ((-1 : ℝ) ^ k * b) =
      ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (a * b) := by ring
  rw [hrew, hpow] at hprod
  linarith

private lemma strictlyInterlaces_of_sign_changes {g f : ℝ[X]}
    (hg : g.IsPosLeadRealRooted)
    (hg_strict : ∀ i j (hi : i < g.sortedRootsDesc.length) (hj : j < g.sortedRootsDesc.length),
      i < j → g.sortedRootsDesc[j] < g.sortedRootsDesc[i])
    (hg_neg : ∀ r ∈ g.roots, r < 0)
    (hf_lead : 0 < f.leadingCoeff)
    (hf_deg : f.natDegree = g.natDegree ∨ f.natDegree = g.natDegree + 1)
    (hf_zero : 0 < f.eval 0)
    (hsign : ∀ i (hi : i < g.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ (i + 1) * f.eval g.sortedRootsDesc[i]) :
    StrictlyInterlaces g f := by
  classical
  have hf0 : f ≠ 0 := leadingCoeff_ne_zero.mp hf_lead.ne'
  set d := g.natDegree
  set m := f.natDegree
  have hgl : g.sortedRootsDesc.length = d := length_sortedRootsDesc_of_splits hg.splits
  by_cases hm0 : m = 0
  · have hf_eq : f = C f.leadingCoeff := by
      rw [leadingCoeff, show f.natDegree = 0 from hm0]; exact eq_C_of_natDegree_eq_zero hm0
    have hf_prr : f.IsPosLeadRealRooted := hf_eq ▸ isPosLeadRealRooted_C_of_pos hf_lead
    rw [strictlyInterlaces_iff]
    exact ⟨hg, hf_prr, hf_deg, fun i hi _ ↦ by omega, fun i hi _ ↦ by omega⟩
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hex : ∀ i : Fin m, ∃ r : ℝ, f.eval r = 0 ∧
        (∀ hi : i.val < d, g.sortedRootsDesc[i.val]'(by omega) < r) ∧
        (∀ hi : 0 < i.val, r < g.sortedRootsDesc[i.val - 1]'(by omega)) := by
      intro ⟨i, him⟩
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hd0 : d = 0
        · obtain ⟨t, ht0, hft⟩ := exists_lt_sign_eval_pos hf_lead hm_pos 0
          have hm1 : f.natDegree = 1 := by omega
          rw [hm1] at hft; norm_num at hft
          obtain ⟨r, _, hfr⟩ := exists_root_Ioo_of_mul_neg ht0 (by nlinarith)
          exact ⟨r, hfr, fun h ↦ by omega, fun h ↦ by omega⟩
        · have h0d : 0 < g.sortedRootsDesc.length := by omega
          have hr0_neg : g.sortedRootsDesc[0]'h0d < 0 :=
            hg_neg _ (mem_sortedRootsDesc.mp (List.getElem_mem h0d))
          have hf_r0 : f.eval (g.sortedRootsDesc[0]'h0d) < 0 := by
            have hs := hsign 0 h0d; norm_num at hs; linarith
          obtain ⟨r, hrIoo, hfr⟩ := exists_root_Ioo_of_mul_neg hr0_neg (by nlinarith)
          exact ⟨r, hfr, fun _ ↦ hrIoo.1, fun h ↦ by omega⟩
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        by_cases hid : i < d
        · have hi_gl : i < g.sortedRootsDesc.length := by omega
          have hi1_gl : i - 1 < g.sortedRootsDesc.length := by omega
          have hlt := hg_strict (i - 1) i hi1_gl hi_gl (by omega)
          have hmul_neg := mul_neg_of_alt_sign (k := i) (hsign i hi_gl)
            (by simpa only [show i - 1 + 1 = i by omega] using hsign (i - 1) hi1_gl)
          obtain ⟨r, hrIoo, hfr⟩ := exists_root_Ioo_of_mul_neg hlt hmul_neg
          exact ⟨r, hfr, fun _ ↦ hrIoo.1, fun _ ↦ hrIoo.2⟩
        · have hi1_gl : i - 1 < g.sortedRootsDesc.length := by omega
          obtain ⟨t, htB, hft⟩ := exists_lt_sign_eval_pos hf_lead hm_pos
            (g.sortedRootsDesc[i - 1]'hi1_gl)
          have hmul_neg := mul_neg_of_alt_sign (k := d)
            (by rw [show f.natDegree = d + 1 by omega] at hft; exact hft)
            (by simpa [show i - 1 + 1 = d by omega] using hsign (i - 1) hi1_gl)
          obtain ⟨r, hrIoo, hfr⟩ := exists_root_Ioo_of_mul_neg htB hmul_neg
          exact ⟨r, hfr, fun h ↦ by omega, fun _ ↦ hrIoo.2⟩
    choose x hx_eval hx_gt hx_lt using hex
    have hx_anti : StrictAnti x := by
      intro i j hij
      calc x j
          < g.sortedRootsDesc[j.val - 1]'(by omega) := hx_lt j (by omega)
        _ ≤ g.sortedRootsDesc[i.val]'(by omega) :=
            sortedRootsDesc_antitone (by omega) (by omega) (by omega)
        _ < x i := hx_gt i (by omega)
    have hL_nodup : (List.ofFn x).Nodup := List.nodup_ofFn.mpr hx_anti.injective
    have hL_le : (List.ofFn x : Multiset ℝ) ≤ f.roots := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ List.ofFn x
      · rw [Multiset.coe_count, List.count_eq_one_of_mem hL_nodup ha]
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact Multiset.count_pos.mpr ((mem_roots hf0).mpr (hx_eval i))
      · rw [Multiset.coe_count, List.count_eq_zero_of_not_mem ha]; exact Nat.zero_le _
    have hL_eq : (List.ofFn x : Multiset ℝ) = f.roots := by
      refine Multiset.eq_of_le_of_card_le hL_le ?_
      rw [Multiset.coe_card, List.length_ofFn]
      exact card_roots' f
    have hf_splits : f.Splits := by
      rw [splits_iff_card_roots, ← hL_eq, Multiset.coe_card, List.length_ofFn]
    have hf_prr : f.IsPosLeadRealRooted := (isPosLeadRealRooted_iff f).mpr ⟨hf_splits, hf_lead⟩
    have hsorted_eq : f.sortedRootsDesc = List.ofFn x := by
      have hperm : f.sortedRootsDesc.Perm (List.ofFn x) := by
        rw [← Multiset.coe_eq_coe, coe_sortedRootsDesc, hL_eq]
      have hp2 : (List.ofFn x).Pairwise (· ≥ ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.length_ofFn] at ha hb
        simp only [List.getElem_ofFn]
        exact (hx_anti (show (⟨a, ha⟩ : Fin m) < ⟨b, hb⟩ from hab)).le
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
        (pairwise_ge_sortedRootsDesc f) hp2
    rw [strictlyInterlaces_iff]
    refine ⟨hg, hf_prr, hf_deg, ?_, ?_⟩
    · intro i hi hi'
      have him : i < m := by rw [hsorted_eq, List.length_ofFn] at hi'; exact hi'
      simp only [hsorted_eq, List.getElem_ofFn]
      exact hx_gt ⟨i, him⟩ (show i < d by omega)
    · intro i hi hi'
      have hi1m : i + 1 < m := by rw [hsorted_eq, List.length_ofFn] at hi'; exact hi'
      simp only [hsorted_eq, List.getElem_ofFn]
      simpa using hx_lt ⟨i + 1, hi1m⟩ (Nat.zero_lt_succ i)

/-- Simultaneous induction for Theorem 2.1: `\mathscr{T}_n ≺ \mathscr{T}_{n+1}` for all `n ≥ 0`
(`main.tex`, Theorem 2.1). -/
theorem centralTrinomialPoly_strictlyInterlaces_succ (n : ℕ) :
    StrictlyInterlaces (centralTrinomialPoly n) (centralTrinomialPoly (n + 1)) := by
  induction n with
  | zero =>
    rw [centralTrinomialPoly_zero, centralTrinomialPoly_one, strictlyInterlaces_iff]
    have h1 : (1 : ℝ[X]).IsPosLeadRealRooted := isPosLeadRealRooted_one
    have hl : (1 : ℝ[X]).sortedRootsDesc.length = 0 := by
      rw [length_sortedRootsDesc_of_splits h1.splits, natDegree_one]
    exact ⟨h1, h1, Or.inl rfl, fun i hi _ ↦ by omega, fun i hi _ ↦ by omega⟩
  | succ n ih =>
    have hg : (centralTrinomialPoly (n + 1)).IsPosLeadRealRooted :=
      ((strictlyInterlaces_iff _ _).mp ih).2.1
    refine strictlyInterlaces_of_sign_changes hg
      (fun i j hi hj hij ↦ strictlyInterlaces_strictAnti_right ih hi hj hij)
      (fun r hr ↦ root_lt_zero_of_coeff_nonneg_of_eval_zero_pos
        (coeff_centralTrinomialPoly_nonneg (n + 1))
        (by rw [eval_zero_centralTrinomialPoly]; exact zero_lt_one) hr)
      (leadingCoeff_centralTrinomialPoly_pos (n + 2))
      (by rw [natDegree_centralTrinomialPoly, natDegree_centralTrinomialPoly]; omega)
      (by rw [eval_zero_centralTrinomialPoly]; exact zero_lt_one) ?_
    intro i hi
    set r := (centralTrinomialPoly (n + 1)).sortedRootsDesc[i]'hi
    have hr_mem : r ∈ (centralTrinomialPoly (n + 1)).roots :=
      mem_sortedRootsDesc.mp (List.getElem_mem hi)
    have hr_eval : (centralTrinomialPoly (n + 1)).eval r = 0 :=
      (mem_roots (centralTrinomialPoly_ne_zero (n + 1))).mp hr_mem
    have hr_neg : r < 0 := root_lt_zero_of_coeff_nonneg_of_eval_zero_pos
      (coeff_centralTrinomialPoly_nonneg (n + 1))
      (by rw [eval_zero_centralTrinomialPoly]; exact zero_lt_one) hr_mem
    have heval := congrArg (fun p : ℝ[X] ↦ p.eval r) (centralTrinomialPoly_recurrence n)
    simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, hr_eval, mul_zero,
      zero_add] at heval
    have hsign_n : 0 < (-1 : ℝ) ^ i * (centralTrinomialPoly n).eval r :=
      strictlyInterlaces_sign_left ih hi
    have hpos1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (1 - 4 * r) :=
      mul_pos (by positivity) (by linarith)
    have hmul : ((n + 2 : ℕ) : ℝ) * ((-1 : ℝ) ^ (i + 1) * (centralTrinomialPoly (n + 2)).eval r) =
        (((n + 1 : ℕ) : ℝ) * (1 - 4 * r)) *
          ((-1 : ℝ) ^ i * (centralTrinomialPoly n).eval r) := by
      rw [show (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) by rw [pow_succ]; ring]
      linear_combination -((-1 : ℝ) ^ i) * heval
    exact pos_of_mul_pos_right (hmul ▸ mul_pos hpos2 hsign_n) hpos1.le

/-- **Theorem 2.1 (real-rootedness)**: every central trinomial polynomial `\mathscr{T}_n(x)` is
real-rooted with positive leading coefficient (`main.tex`, Theorem 2.1). -/
theorem centralTrinomialPoly_isPosLeadRealRooted (n : ℕ) :
    (centralTrinomialPoly n).IsPosLeadRealRooted :=
  ((strictlyInterlaces_iff _ _).mp (centralTrinomialPoly_strictlyInterlaces_succ n)).1

/-- Every central trinomial polynomial `\mathscr{T}_n(x)` has only nonpositive (in fact negative)
real roots (`main.tex`, Theorem 2.1). -/
theorem centralTrinomialPoly_isNonposRealRooted (n : ℕ) :
    (centralTrinomialPoly n).IsNonposRealRooted :=
  (centralTrinomialPoly_isPosLeadRealRooted n).isNonposRealRooted_of_coeff_nonneg
    (coeff_centralTrinomialPoly_nonneg n)

/-- **Theorem 2.1 (skip-two interlacing)**: `\mathscr{T}_n ≺ \mathscr{T}_{n+2}` for all `n ≥ 0`
(`main.tex`, Theorem 2.1). -/
theorem centralTrinomialPoly_strictlyInterlaces_add_two (n : ℕ) :
    StrictlyInterlaces (centralTrinomialPoly n) (centralTrinomialPoly (n + 2)) := by
  have ih := centralTrinomialPoly_strictlyInterlaces_succ n
  refine strictlyInterlaces_of_sign_changes ((strictlyInterlaces_iff _ _).mp ih).1
    (fun i j hi hj hij ↦ strictlyInterlaces_strictAnti_left ih hi hj hij)
    (fun r hr ↦ root_lt_zero_of_coeff_nonneg_of_eval_zero_pos
      (coeff_centralTrinomialPoly_nonneg n)
      (by rw [eval_zero_centralTrinomialPoly]; exact zero_lt_one) hr)
    (leadingCoeff_centralTrinomialPoly_pos (n + 2))
    (Or.inr (by rw [natDegree_centralTrinomialPoly, natDegree_centralTrinomialPoly]; omega))
    (by rw [eval_zero_centralTrinomialPoly]; exact zero_lt_one) ?_
  intro i hi
  set r := (centralTrinomialPoly n).sortedRootsDesc[i]'hi
  have hr_eval : (centralTrinomialPoly n).eval r = 0 :=
    (mem_roots (centralTrinomialPoly_ne_zero n)).mp (mem_sortedRootsDesc.mp (List.getElem_mem hi))
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval r) (centralTrinomialPoly_recurrence n)
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, hr_eval, mul_zero,
    add_zero] at heval
  have hsign_s : 0 < (-1 : ℝ) ^ (i + 1) * (centralTrinomialPoly (n + 1)).eval r :=
    strictlyInterlaces_sign_right ih hi
  have hpos1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
  have hmul : ((n + 2 : ℕ) : ℝ) * ((-1 : ℝ) ^ (i + 1) * (centralTrinomialPoly (n + 2)).eval r) =
      ((2 * n + 3 : ℕ) : ℝ) * ((-1 : ℝ) ^ (i + 1) * (centralTrinomialPoly (n + 1)).eval r) := by
    linear_combination ((-1 : ℝ) ^ (i + 1)) * heval
  exact pos_of_mul_pos_right (hmul ▸ mul_pos hpos2 hsign_s) hpos1.le

/-- **Theorem 2.1 (paper indexing)**: `\mathscr{T}_{n-1} ≺ \mathscr{T}_{n+1}` for all `n ≥ 1`
(`main.tex`, Theorem 2.1). -/
theorem centralTrinomialPoly_pred_strictlyInterlaces_succ {n : ℕ} (hn : 1 ≤ n) :
    StrictlyInterlaces (centralTrinomialPoly (n - 1)) (centralTrinomialPoly (n + 1)) := by
  have h := centralTrinomialPoly_strictlyInterlaces_add_two (n - 1)
  rwa [show n - 1 + 2 = n + 1 by omega] at h

/-! ### 2. Pólya Frequency and Total Positivity (Theorem 2.2) -/

/-- **Aissen–Schoenberg–Whitney Theorem**: a nonzero finite real sequence is a Pólya frequency
sequence if and only if its generating polynomial is nonpositive-real-rooted (`main.tex`, §2). -/
theorem aissen_schoenberg_whitney {n : ℕ} {a : Fin (n + 1) → ℝ} (ha0 : a ≠ 0) :
    IsFinitePolyaFreq a ↔ (∑ k : Fin (n + 1), C (a k) * X ^ k.val).IsNonposRealRooted :=
  isFinitePolyaFreq_iff_isNonposRealRooted ha0

/-- Each row `(T(n, k))_{k ≥ 0}` of the central trinomial triangle is a Pólya frequency sequence. -/
theorem isPolyaFreq_trinomialEntry_row (n : ℕ) :
    IsPolyaFreq (fun k ↦ (trinomialEntry n k : ℝ)) := by
  have h := isPolyaFreq_coeff_of_isNonposRealRooted (centralTrinomialPoly_isNonposRealRooted n)
  have hfun : (centralTrinomialPoly n).coeff = fun k ↦ (trinomialEntry n k : ℝ) :=
    funext (coeff_centralTrinomialPoly n)
  rwa [hfun] at h

private lemma isNonposRealRooted_pow {p : ℝ[X]} (hp : p.IsNonposRealRooted) :
    ∀ m : ℕ, (p ^ m).IsNonposRealRooted
  | 0 => by
    rw [pow_zero]
    simpa only [map_one] using isNonposRealRooted_C_of_pos (c := 1) zero_lt_one
  | m + 1 => by
    rw [pow_succ]
    exact isNonposRealRooted_mul (isNonposRealRooted_pow hp m) hp

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_one_add_C_mul_X_pow (c : ℝ) (m k : ℕ) :
    ((1 + C c * X : ℝ[X]) ^ m).coeff k = (m.choose k : ℝ) * c ^ k := by
  rw [add_pow]
  change (lcoeff ℝ k) (∑ j ∈ Finset.range (m + 1),
    (1 : ℝ[X]) ^ j * (C c * X) ^ (m - j) * (m.choose j : ℝ[X])) = _
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (lcoeff ℝ k) ((1 : ℝ[X]) ^ j * (C c * X) ^ (m - j) * (m.choose j : ℝ[X])) =
        if m - j = k then (m.choose j : ℝ) * c ^ (m - j) else 0 := by
    intro j _
    rw [one_pow, one_mul, mul_pow, ← C_pow, ← C_eq_natCast, lcoeff_apply]
    have hmul : C (c ^ (m - j)) * X ^ (m - j) * C (m.choose j : ℝ) =
        C ((m.choose j : ℝ) * c ^ (m - j)) * X ^ (m - j) := by
      simp only [map_mul]; ring
    rw [hmul, coeff_C_mul_X_pow]
    simp only [eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single (m - k)]
    · rw [show m - (m - k) = k by omega, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Nat.choose_symm hkm]
    · intro j hj hne
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_right_iff]; intro heq; omega
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ite_eq_right_iff]; intro heq; omega

private lemma descFactorial_cast_eq_prod : ∀ (k m : ℕ), k ≤ m →
    ((m.descFactorial k : ℕ) : ℝ) = ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))
  | 0, _, _ => by simp
  | k + 1, m, hkm => by
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul,
      descFactorial_cast_eq_prod k m (by omega), Nat.cast_sub (by omega)]
    ring

private lemma tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (m.choose k : ℝ) / (m : ℝ) ^ k) atTop (𝓝 (((k ! : ℝ))⁻¹)) := by
  have hprod : Tendsto (fun m : ℕ ↦ ((k ! : ℝ))⁻¹ *
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ))) atTop (𝓝 (((k ! : ℝ))⁻¹)) := by
    have h1 : Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ)))
        atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
      refine tendsto_finset_prod_real _ _ _ fun i _ ↦ ?_
      have hdiv : Tendsto (fun m : ℕ ↦ (i : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hdiv
    simpa using h1.const_mul (((k ! : ℝ))⁻¹)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with m hm
  have hkm : k ≤ m := le_trans (le_max_left k 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right k 1) hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k ! : ℝ) ≠ 0 := by positivity
  have hpow : (m : ℝ) ^ k = ∏ _i ∈ Finset.range k, (m : ℝ) := by simp
  have hdesc : ((m.descFactorial k : ℕ) : ℝ) / (m : ℝ) ^ k =
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ)) := by
    rw [descFactorial_cast_eq_prod k m hkm, hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_div, div_self hm0]
  rw [← hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- The reciprocal factorial sequence `(1 / k!)_{k ≥ 0}` is a Pólya frequency sequence
(`main.tex`, proof of Theorem 2.2), proved directly as the limit of `(1 + x / m)^m` under standard
Lean axioms. -/
theorem isPolyaFreq_inv_factorial : IsPolyaFreq (fun k : ℕ ↦ ((k ! : ℝ))⁻¹) := by
  rw [isPolyaFreq_iff]
  intro r row col hrow hcol
  let P : ℕ → ℝ[X] := fun m ↦ (1 + C ((m : ℝ)⁻¹) * X) ^ m
  have hPF : ∀ m : ℕ, 1 ≤ m → IsPolyaFreq (P m).coeff := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlin : (1 + C ((m : ℝ)⁻¹) * X : ℝ[X]) = C ((m : ℝ)⁻¹) * (X + C (m : ℝ)) := by
      rw [mul_add, ← C_mul, inv_mul_cancel₀ hm_pos.ne', map_one]; ring
    have hbase : (1 + C ((m : ℝ)⁻¹) * X : ℝ[X]).IsNonposRealRooted := by
      rw [hlin]
      exact isNonposRealRooted_mul (isNonposRealRooted_C_of_pos (inv_pos.mpr hm_pos))
        (isNonposRealRooted_X_add_C_of_nonneg hm_pos.le)
    exact isPolyaFreq_coeff_of_isNonposRealRooted (isNonposRealRooted_pow hbase m)
  have hentry : ∀ i j : Fin r,
      Tendsto (fun m : ℕ ↦ ((seqToeplitz (P m).coeff).submatrix row col) i j) atTop
        (𝓝 (((seqToeplitz (fun k ↦ ((k ! : ℝ))⁻¹)).submatrix row col) i j)) := by
    intro i j
    simp only [Matrix.submatrix_apply, seqToeplitz_apply]
    by_cases hij : row i ≤ col j
    · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      have hcoef : ∀ m : ℕ, (P m).coeff (col j - row i) =
          (m.choose (col j - row i) : ℝ) / (m : ℝ) ^ (col j - row i) := fun m ↦ by
        simp only [P, coeff_one_add_C_mul_X_pow, inv_pow, div_eq_mul_inv]
      simpa only [hcoef] using tendsto_choose_div_pow (col j - row i)
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      exact tendsto_const_nhds
  have hdet : Tendsto (fun m : ℕ ↦ ((seqToeplitz (P m).coeff).submatrix row col).det) atTop
      (𝓝 (((seqToeplitz (fun k ↦ ((k ! : ℝ))⁻¹)).submatrix row col).det)) := by
    simp only [Matrix.det_apply]
    refine tendsto_finset_sum_real _ _ _ fun σ _ ↦ ?_
    refine (tendsto_finset_prod_real _ _ _ fun i _ ↦ hentry (σ i) i).const_smul _
  refine ge_of_tendsto hdet ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (isPolyaFreq_iff _).mp (hPF m hm) r row col hrow hcol

/-- **Theorem 2.2 (matrix predicate form)**: the infinite central trinomial matrix
`T = [T(n, k)]_{n, k ≥ 0}` is totally nonnegative (totally positive in Karlin's sense)
(`main.tex`, Theorem 2.2). -/
theorem trinomialMatrix_isTotallyNonnegRect : trinomialMatrix.IsTotallyNonnegRect := by
  have hpf : (seqToeplitz (fun k : ℕ ↦ ((k ! : ℝ))⁻¹)).IsTotallyNonnegRect := by
    rw [Matrix.isTotallyNonnegRect_def]
    intro r row col hrow hcol
    exact (isPolyaFreq_iff _).mp isPolyaFreq_inv_factorial r row col hrow hcol
  set A : Matrix ℕ ℕ ℝ :=
    ((seqToeplitz (fun k : ℕ ↦ ((k ! : ℝ))⁻¹))ᵀ).submatrix id (fun k ↦ 2 * k)
  have hA : A.IsTotallyNonnegRect :=
    hpf.transpose.submatrix strictMono_id (fun _ _ h ↦ by omega)
  rw [Matrix.isTotallyNonnegRect_def]
  intro r row col hrow hcol
  have hsub : trinomialMatrix.submatrix row col =
      Matrix.diagonal (fun i : Fin r ↦ ((row i)! : ℝ)) * (A.submatrix row col) *
        Matrix.diagonal (fun j : Fin r ↦ (((col j)! : ℝ) * ((col j)! : ℝ))⁻¹) := by
    ext i j
    simp only [Matrix.submatrix_apply, trinomialMatrix_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, A, Matrix.transpose_apply, seqToeplitz_apply, id_eq]
    by_cases hle : 2 * col j ≤ row i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), trinomialEntry_cast_eq_div hle]
      field_simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
        trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero]
      ring
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hA_det : 0 ≤ (A.submatrix row col).det :=
    (Matrix.isTotallyNonnegRect_def A).mp hA hrow hcol
  have hd1 : 0 ≤ ∏ i : Fin r, ((row i)! : ℝ) := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hd2 : 0 ≤ ∏ j : Fin r, (((col j)! : ℝ) * ((col j)! : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  exact mul_nonneg (mul_nonneg hd1 hA_det) hd2

/-- **Theorem 2.2 (explicit minor form)**: every finite minor of `trinomialMatrix` is nonnegative
(`main.tex`, Theorem 2.2). -/
theorem trinomialMatrix_isTotallyNonneg :
    ∀ (r : ℕ) (row col : Fin r → ℕ), StrictMono row → StrictMono col →
      0 ≤ (trinomialMatrix.submatrix row col).det :=
  fun _ _ _ hrow hcol ↦
    (Matrix.isTotallyNonnegRect_def trinomialMatrix).mp trinomialMatrix_isTotallyNonnegRect
      hrow hcol

/-- **Theorem 2.2 (finite truncation form)**: every finite top-left block `[T(n, k)]_{n<M, k<N}`
of `trinomialMatrix` is totally nonnegative. -/
theorem trinomialMatrix_finBlock_isTotallyNonnegRect (M N : ℕ) :
    (trinomialMatrix.submatrix (Fin.val : Fin M → ℕ)
      (Fin.val : Fin N → ℕ)).IsTotallyNonnegRect :=
  trinomialMatrix_isTotallyNonnegRect.submatrix Fin.val_strictMono Fin.val_strictMono

/-! ### 3. Bender's Criterion, Log-Convexity Repair, and Asymptotic Normality (2.3 & 2.4) -/

/-- **Lemma 2.3 (Bender's real-rootedness criterion)**: if `A_n(x) = ∑_{k=0}^n a(n, k) x^k` has
only real roots and nonnegative coefficients, and the variance
`σ_n^2 = A_n''(1)/A_n(1) + μ_n - μ_n^2` (with `μ_n = A_n'(1)/A_n(1)`) diverges to `+∞`, then
`a(n, k)` is asymptotically normal by both central and local limit theorems
(`main.tex`, Lemma 2.3). -/
theorem lemma_bender_realRooted_asymptoticallyNormal {a : ℕ → ℕ → ℝ}
    (hsplit : ∀ n, (polyOfCoeff a n).Splits)
    (hcoeff : ∀ n k, k ≤ n → 0 ≤ a n k)
    (hvar : Tendsto (fun n ↦
      (derivative (derivative (polyOfCoeff a n))).eval 1 / (polyOfCoeff a n).eval 1 +
        ((derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1) -
        ((derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1) ^ 2) atTop atTop) :
    IsAsymptoticallyNormal a
      (fun n ↦ (derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1)
      (fun n ↦ Real.sqrt (
        (derivative (derivative (polyOfCoeff a n))).eval 1 / (polyOfCoeff a n).eval 1 +
          ((derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1) -
          ((derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1) ^ 2)) := by
  have hμ : (fun n ↦ (derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1) =
      seqMean a := by
    ext n; rw [seqMean_def, polyMean_def]
  have hσ2_pt : ∀ n,
      (derivative (derivative (polyOfCoeff a n))).eval 1 / (polyOfCoeff a n).eval 1 +
        ((derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1) -
        ((derivative (polyOfCoeff a n)).eval 1 / (polyOfCoeff a n).eval 1) ^ 2 =
      seqVariance a n := fun n ↦ by rw [seqVariance_def, polyVariance_def, polyMean_def]
  simp_rw [hσ2_pt] at hvar ⊢
  rw [hμ]
  exact isAsymptoticallyNormal_of_splits (Eventually.of_forall hsplit)
    (Eventually.of_forall hcoeff) hvar

private lemma centralTrinomial_five : Nat.centralTrinomial 5 = 51 := by
  have h := centralTrinomial_recurrence 3
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.centralTrinomial_three,
    Nat.centralTrinomial_four] at h
  omega

private lemma centralTrinomial_six : Nat.centralTrinomial 6 = 141 := by
  have h := centralTrinomial_recurrence 4
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.centralTrinomial_four,
    centralTrinomial_five] at h
  omega

/-- Counterexample at `n = 4` to the paper's claimed range `T_{n-1} T_{n+1} ≥ T_n^2` for `n ≥ 4`
(`main.tex`, proof of Theorem 2.4): `T_3 T_5 = 7 · 51 = 357 < 361 = 19^2 = T_4^2`. -/
theorem centralTrinomial_logConvex_counterexample_four :
    Nat.centralTrinomial 3 * Nat.centralTrinomial 5 < Nat.centralTrinomial 4 ^ 2 := by
  rw [Nat.centralTrinomial_three, Nat.centralTrinomial_four, centralTrinomial_five]
  norm_num

/-- Counterexample to the paper's statement that `T_{n-1} / T_n` is non-decreasing:
`T_4 / T_5 = 19 / 51 > 51 / 141 = T_5 / T_6` (log-convexity makes `T_{n-1} / T_n`
non-increasing for `n ≥ 5`, not non-decreasing). -/
theorem centralTrinomial_ratio_not_nondecreasing :
    (Nat.centralTrinomial 5 : ℝ) / (Nat.centralTrinomial 6 : ℝ) <
      (Nat.centralTrinomial 4 : ℝ) / (Nat.centralTrinomial 5 : ℝ) := by
  rw [Nat.centralTrinomial_four, centralTrinomial_five, centralTrinomial_six]
  norm_num

private lemma centralTrinomial_ratio_bounds (m : ℕ) (hm : 6 ≤ m) :
    6 * (m - 1) * Nat.centralTrinomial (m - 1) ≤ (2 * m - 1) * Nat.centralTrinomial m ∧
      (2 * m + 1) * Nat.centralTrinomial m ≤ 6 * m * Nat.centralTrinomial (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, centralTrinomial_five,
      centralTrinomial_six]
    omega
  | succ m hm ih =>
    have hrec := centralTrinomial_recurrence (m - 1)
    rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega,
      show 2 * (m - 1) + 3 = 2 * m + 1 by omega] at hrec
    rw [Nat.add_sub_cancel]
    have hlo : 6 * ((m : ℤ) - 1) * (Nat.centralTrinomial (m - 1) : ℤ) ≤
        (2 * (m : ℤ) - 1) * (Nat.centralTrinomial m : ℤ) := by
      have := ih.1; zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega] at this; linarith
    have hhi : (2 * (m : ℤ) + 1) * (Nat.centralTrinomial m : ℤ) ≤
        6 * (m : ℤ) * (Nat.centralTrinomial (m - 1) : ℤ) := by
      have := ih.2; zify at this; linarith
    have hrz : ((m : ℤ) + 1) * (Nat.centralTrinomial (m + 1) : ℤ) =
        (2 * (m : ℤ) + 1) * (Nat.centralTrinomial m : ℤ) +
          3 * (m : ℤ) * (Nat.centralTrinomial (m - 1) : ℤ) := by
      zify at hrec; linarith
    have hmZ : (6 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hTmZ : (0 : ℤ) ≤ (Nat.centralTrinomial m : ℤ) := Nat.cast_nonneg _
    constructor
    · zify [show 1 ≤ 2 * (m + 1) by omega]
      have h1 : 2 * ((m : ℤ) + 1) * (6 * (m : ℤ) * (Nat.centralTrinomial m : ℤ)) ≤
          2 * ((m : ℤ) + 1) * ((2 * (m : ℤ) + 1) * (Nat.centralTrinomial (m + 1) : ℤ)) := by
        have hstep : (2 * (m : ℤ) + 1) * ((2 * (m : ℤ) + 1) * (Nat.centralTrinomial m : ℤ)) ≤
            (2 * (m : ℤ) + 1) * (6 * (m : ℤ) * (Nat.centralTrinomial (m - 1) : ℤ)) :=
          mul_le_mul_of_nonneg_left hhi (by linarith)
        nlinarith
      nlinarith
    · zify
      have h2 : 2 * ((m : ℤ) - 1) * ((m : ℤ) + 1) *
            ((2 * (m : ℤ) + 3) * (Nat.centralTrinomial (m + 1) : ℤ)) ≤
          2 * ((m : ℤ) - 1) * ((m : ℤ) + 1) *
            (6 * ((m : ℤ) + 1) * (Nat.centralTrinomial m : ℤ)) := by
        have hstep : (m : ℤ) * (2 * (m : ℤ) + 3) *
              (6 * ((m : ℤ) - 1) * (Nat.centralTrinomial (m - 1) : ℤ)) ≤
            (m : ℤ) * (2 * (m : ℤ) + 3) *
              ((2 * (m : ℤ) - 1) * (Nat.centralTrinomial m : ℤ)) :=
          mul_le_mul_of_nonneg_left hlo (by nlinarith)
        have hmul_rec := congrArg (2 * ((m : ℤ) - 1) * (2 * (m : ℤ) + 3) * ·) hrz
        have hdiff : (0 : ℤ) ≤ ((m : ℤ) - 6) * (Nat.centralTrinomial m : ℤ) :=
          mul_nonneg (by linarith) hTmZ
        have hident : 2 * ((m : ℤ) - 1) * ((m : ℤ) + 1) *
              (6 * ((m : ℤ) + 1) * (Nat.centralTrinomial m : ℤ)) -
            (2 * ((m : ℤ) - 1) * (2 * (m : ℤ) + 3) *
              ((2 * (m : ℤ) + 1) * (Nat.centralTrinomial m : ℤ)) +
              (m : ℤ) * (2 * (m : ℤ) + 3) *
                ((2 * (m : ℤ) - 1) * (Nat.centralTrinomial m : ℤ))) =
            ((m : ℤ) - 6) * (Nat.centralTrinomial m : ℤ) := by ring
        linarith
      nlinarith

/-- Sharp log-convexity repair for `Nat.centralTrinomial`: `T_n^2 ≤ T_{n-1} T_{n+1}` for all
`n ≥ 5` (sharp, since it fails at `n = 4`). -/
theorem centralTrinomial_sq_le_mul_succ (n : ℕ) (hn : 5 ≤ n) :
    Nat.centralTrinomial n ^ 2 ≤ Nat.centralTrinomial (n - 1) * Nat.centralTrinomial (n + 1) := by
  by_cases hn5 : n = 5
  · subst hn5
    rw [Nat.centralTrinomial_four, centralTrinomial_five, centralTrinomial_six]
    norm_num
  · have hhi := (centralTrinomial_ratio_bounds n (by omega)).2
    have hlo := (centralTrinomial_ratio_bounds (n + 1) (by omega)).1
    rw [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at hlo
    have hpos : 0 < 6 * n * (2 * n + 1) := by positivity
    have hmul : 6 * n * (2 * n + 1) * Nat.centralTrinomial n ^ 2 ≤
        6 * n * (2 * n + 1) * (Nat.centralTrinomial (n - 1) * Nat.centralTrinomial (n + 1)) := by
      calc 6 * n * (2 * n + 1) * Nat.centralTrinomial n ^ 2
          = ((2 * n + 1) * Nat.centralTrinomial n) * (6 * n * Nat.centralTrinomial n) := by ring
        _ ≤ (6 * n * Nat.centralTrinomial (n - 1)) *
              ((2 * n + 1) * Nat.centralTrinomial (n + 1)) := Nat.mul_le_mul hhi hlo
        _ = 6 * n * (2 * n + 1) *
              (Nat.centralTrinomial (n - 1) * Nat.centralTrinomial (n + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Bridge: `ProbabilityTheory.polyOfCoeff` of `trinomialEntry` is `centralTrinomialPoly`. -/
theorem polyOfCoeff_trinomialEntry (n : ℕ) :
    polyOfCoeff (fun m k ↦ (trinomialEntry m k : ℝ)) n = centralTrinomialPoly n := by
  ext k
  rw [coeff_polyOfCoeff, coeff_centralTrinomialPoly]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
      trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Derivative identity at `x = 1` (`main.tex`, proof of Theorem 2.4):
`\mathscr{T}_n'(1) = (n / 2) (T_n - T_{n-1})` for `n ≥ 1`. -/
theorem eval_one_derivative_centralTrinomialPoly {n : ℕ} (hn : 1 ≤ n) :
    (derivative (centralTrinomialPoly n)).eval 1 =
      (n : ℝ) / 2 * ((Nat.centralTrinomial n : ℝ) - (Nat.centralTrinomial (n - 1) : ℝ)) := by
  rw [← polyOfCoeff_trinomialEntry, eval_one_derivative_polyOfCoeff]
  have hterm : ∀ k : ℕ, 2 * ((k : ℝ) * (trinomialEntry n k : ℝ)) =
      (n : ℝ) * ((trinomialEntry n k : ℝ) - (trinomialEntry (n - 1) k : ℝ)) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hmul : (2 * (k + 1)) * n.choose (2 * (k + 1)) =
          n * (n - 1).choose (2 * k + 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (2 * k + 1)
        rw [show n - 1 + 1 = n by omega, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
        linarith
      have hpas : n.choose (2 * (k + 1)) =
          (n - 1).choose (2 * k + 1) + (n - 1).choose (2 * (k + 1)) := by
        have h := Nat.choose_succ_succ (n - 1) (2 * k + 1)
        simp only [Nat.succ_eq_add_one] at h
        rw [show n - 1 + 1 = n by omega, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
        exact h
      have h1 : (2 * ((k + 1 : ℕ) : ℝ)) * (n.choose (2 * (k + 1)) : ℝ) =
          (n : ℝ) * ((n - 1).choose (2 * k + 1) : ℝ) := by exact_mod_cast hmul
      have h2 : (n.choose (2 * (k + 1)) : ℝ) =
          ((n - 1).choose (2 * k + 1) : ℝ) + ((n - 1).choose (2 * (k + 1)) : ℝ) := by
        exact_mod_cast hpas
      have hreal : (2 * ((k + 1 : ℕ) : ℝ)) * (n.choose (2 * (k + 1)) : ℝ) =
          (n : ℝ) * ((n.choose (2 * (k + 1)) : ℝ) - ((n - 1).choose (2 * (k + 1)) : ℝ)) := by
        linear_combination h1 - (n : ℝ) * h2
      simp only [trinomialEntry_def, Nat.cast_mul]
      linear_combination ((2 * (k + 1)).choose (k + 1) : ℝ) * hreal
  have hsum_eq : ∀ m : ℕ, m ≤ n →
      ∑ k ∈ Finset.range (n + 1), (trinomialEntry m k : ℝ) = (Nat.centralTrinomial m : ℝ) := by
    intro m hmn
    have hsub : Finset.range (m / 2 + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [← Nat.cast_sum, sum_trinomialEntry_eq_centralTrinomial]
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero]
  have h2 : 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (trinomialEntry n k : ℝ) =
      (n : ℝ) * ((Nat.centralTrinomial n : ℝ) - (Nat.centralTrinomial (n - 1) : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum_eq n le_rfl, hsum_eq (n - 1) (by omega)]
  linarith

/-- Second-moment identity at `x = 1` (`main.tex` (2.9)):
`\mathscr{T}_n''(1) + \mathscr{T}_n'(1) = n (n - 1) T_{n-2}` for `n ≥ 2`. -/
theorem eval_one_derivative_two_add_centralTrinomialPoly {n : ℕ} (hn : 2 ≤ n) :
    (derivative (derivative (centralTrinomialPoly n))).eval 1 +
        (derivative (centralTrinomialPoly n)).eval 1 =
      (n : ℝ) * ((n : ℝ) - 1) * (Nat.centralTrinomial (n - 2) : ℝ) := by
  rw [← polyOfCoeff_trinomialEntry, eval_one_derivative_two_polyOfCoeff,
    eval_one_derivative_polyOfCoeff, ← Finset.sum_add_distrib]
  have hsq : ∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) * ((k : ℝ) - 1) * (trinomialEntry n k : ℝ) +
        (k : ℝ) * (trinomialEntry n k : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), ((k ^ 2 * trinomialEntry n k : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [hsq, Finset.sum_range_succ']
  simp only [Nat.zero_pow (by decide : 0 < 2), zero_mul, Nat.cast_zero, add_zero]
  have hshift : ∀ j : ℕ, (j + 1) ^ 2 * trinomialEntry n (j + 1) =
      n * (n - 1) * trinomialEntry (n - 2) j := by
    intro j
    by_cases hj : 2 * j ≤ n - 2
    · have h1 := factorial_mul_trinomialEntry (n := n) (k := j + 1) (by omega)
      have h2 := factorial_mul_trinomialEntry (n := n - 2) (k := j) hj
      have hfac_n : n ! = n * (n - 1) * (n - 2)! := by
        rw [← Nat.mul_factorial_pred (by omega : n ≠ 0),
          ← Nat.mul_factorial_pred (by omega : n - 1 ≠ 0), mul_assoc,
          show n - 1 - 1 = n - 2 by omega]
      have hsub : n - 2 * (j + 1) = n - 2 - 2 * j := by omega
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < j ! * j ! * (n - 2 - 2 * j)!)
      calc j ! * j ! * (n - 2 - 2 * j)! * ((j + 1) ^ 2 * trinomialEntry n (j + 1))
          = (j + 1)! * (j + 1)! * (n - 2 * (j + 1))! * trinomialEntry n (j + 1) := by
            rw [hsub, Nat.factorial_succ j]; ring
        _ = n ! := h1
        _ = n * (n - 1) * (j ! * j ! * (n - 2 - 2 * j)! * trinomialEntry (n - 2) j) := by
            rw [hfac_n, h2]
        _ = j ! * j ! * (n - 2 - 2 * j)! * (n * (n - 1) * trinomialEntry (n - 2) j) := by ring
    · rw [trinomialEntry_eq_zero_of_lt (by omega), trinomialEntry_eq_zero_of_lt (by omega),
        mul_zero, mul_zero]
  have hcast_eq : ∀ j : ℕ, (((j + 1) ^ 2 * trinomialEntry n (j + 1) : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * (trinomialEntry (n - 2) j : ℝ) := fun j ↦ by
    rw [hshift j, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hcast_eq j, ← Finset.mul_sum]
  congr 1
  have hsub : Finset.range ((n - 2) / 2 + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [← Nat.cast_sum, sum_trinomialEntry_eq_centralTrinomial]
  · intro j _ hj
    simp only [Finset.mem_range] at hj
    rw [trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma tendsto_centralTrinomial_pred_div :
    Tendsto (fun n : ℕ ↦ (Nat.centralTrinomial (n - 1) : ℝ) / (Nat.centralTrinomial n : ℝ))
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hinv : Tendsto (fun m : ℕ ↦ (Nat.centralTrinomial m : ℝ) /
      (Nat.centralTrinomial (m + 1) : ℝ)) atTop (𝓝 ((3 : ℝ)⁻¹)) :=
    (Nat.tendsto_centralTrinomial_succ_div.inv₀ (by norm_num)).congr fun m ↦ by simp [inv_div]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Nat.add_sub_cancel, one_div] using hinv

/-- Mean asymptotic (`main.tex`, proof of Theorem 2.4): `μ_n / n → 1 / 3` as `n → ∞`. -/
theorem tendsto_seqMean_trinomialEntry_div :
    Tendsto (fun n : ℕ ↦ seqMean (fun m k ↦ (trinomialEntry m k : ℝ)) n / (n : ℝ))
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ ↦
      (1 - (Nat.centralTrinomial (n - 1) : ℝ) / (Nat.centralTrinomial n : ℝ)) / 2)
      atTop (𝓝 ((1 - (1 / 3 : ℝ)) / 2)) :=
    (tendsto_const_nhds.sub tendsto_centralTrinomial_pred_div).div_const 2
  rw [show (1 - (1 / 3 : ℝ)) / 2 = 1 / 3 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [seqMean_def, polyOfCoeff_trinomialEntry, polyMean_def,
    eval_one_derivative_centralTrinomialPoly hn, eval_one_centralTrinomialPoly]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTn0 : (Nat.centralTrinomial n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralTrinomial_ne_zero n)
  field_simp

/-- Variance lower bound (`main.tex`, proof of Theorem 2.4): for all `n ≥ 6`,
`σ_n^2 ≥ n (T_{n-1} - T_{n-2}) / (4 T_n)`. -/
theorem seqVariance_trinomialEntry_ge {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) * ((Nat.centralTrinomial (n - 1) : ℝ) - (Nat.centralTrinomial (n - 2) : ℝ)) /
        (4 * (Nat.centralTrinomial n : ℝ)) ≤
      seqVariance (fun m k ↦ (trinomialEntry m k : ℝ)) n := by
  rw [seqVariance_def, polyOfCoeff_trinomialEntry, polyVariance_def, polyMean_def]
  have h1 := eval_one_derivative_centralTrinomialPoly (n := n) (by omega)
  have h2 := eval_one_derivative_two_add_centralTrinomialPoly (n := n) (by omega)
  have hTn : (0 : ℝ) < (Nat.centralTrinomial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.centralTrinomial_pos n)
  have hvar_eq : (derivative (derivative (centralTrinomialPoly n))).eval 1 /
        (centralTrinomialPoly n).eval 1 +
        (derivative (centralTrinomialPoly n)).eval 1 / (centralTrinomialPoly n).eval 1 -
        ((derivative (centralTrinomialPoly n)).eval 1 / (centralTrinomialPoly n).eval 1) ^ 2 =
      ((n : ℝ) * (4 * ((n : ℝ) - 1) * (Nat.centralTrinomial (n - 2) : ℝ) *
          (Nat.centralTrinomial n : ℝ) - (n : ℝ) * (Nat.centralTrinomial n : ℝ) ^ 2 +
          2 * (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) * (Nat.centralTrinomial n : ℝ) -
          (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) ^ 2)) /
        (4 * (Nat.centralTrinomial n : ℝ) ^ 2) := by
    rw [← add_div, h2, h1, eval_one_centralTrinomialPoly]
    field_simp [hTn.ne']
    ring
  rw [hvar_eq]
  have hlogc_nat := centralTrinomial_sq_le_mul_succ (n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 + 1 = n by omega] at hlogc_nat
  have hlogc : (Nat.centralTrinomial (n - 1) : ℝ) ^ 2 ≤
      (Nat.centralTrinomial (n - 2) : ℝ) * (Nat.centralTrinomial n : ℝ) := by
    exact_mod_cast hlogc_nat
  have hrec_nat := centralTrinomial_recurrence (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega,
    show 2 * (n - 2) + 3 = 2 * n - 1 by omega] at hrec_nat
  have hrec : (n : ℝ) * (Nat.centralTrinomial n : ℝ) =
      (2 * (n : ℝ) - 1) * (Nat.centralTrinomial (n - 1) : ℝ) +
        3 * ((n : ℝ) - 1) * (Nat.centralTrinomial (n - 2) : ℝ) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hrec_nat
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ 2 * n by omega)] at hcast
    linarith
  have hnum : (n : ℝ) * ((Nat.centralTrinomial (n - 1) : ℝ) -
        (Nat.centralTrinomial (n - 2) : ℝ)) * (Nat.centralTrinomial n : ℝ) ≤
      (n : ℝ) * (4 * ((n : ℝ) - 1) * (Nat.centralTrinomial (n - 2) : ℝ) *
          (Nat.centralTrinomial n : ℝ) - (n : ℝ) * (Nat.centralTrinomial n : ℝ) ^ 2 +
          2 * (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) * (Nat.centralTrinomial n : ℝ) -
          (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) ^ 2) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hsq_le : (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) ^ 2 ≤
        (n : ℝ) * ((Nat.centralTrinomial (n - 2) : ℝ) * (Nat.centralTrinomial n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogc hn_nn
    have hsub : ((Nat.centralTrinomial (n - 1) : ℝ) - (Nat.centralTrinomial (n - 2) : ℝ)) *
        (Nat.centralTrinomial n : ℝ) =
      4 * ((n : ℝ) - 1) * (Nat.centralTrinomial (n - 2) : ℝ) * (Nat.centralTrinomial n : ℝ) -
        (n : ℝ) * (Nat.centralTrinomial n : ℝ) ^ 2 +
        2 * (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) * (Nat.centralTrinomial n : ℝ) -
        (n : ℝ) * ((Nat.centralTrinomial (n - 2) : ℝ) * (Nat.centralTrinomial n : ℝ)) := by
      linear_combination (Nat.centralTrinomial n : ℝ) * hrec
    have hmul_le := mul_le_mul_of_nonneg_left (show
        4 * ((n : ℝ) - 1) * (Nat.centralTrinomial (n - 2) : ℝ) * (Nat.centralTrinomial n : ℝ) -
          (n : ℝ) * (Nat.centralTrinomial n : ℝ) ^ 2 +
          2 * (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) * (Nat.centralTrinomial n : ℝ) -
          (n : ℝ) * ((Nat.centralTrinomial (n - 2) : ℝ) * (Nat.centralTrinomial n : ℝ)) ≤
        4 * ((n : ℝ) - 1) * (Nat.centralTrinomial (n - 2) : ℝ) * (Nat.centralTrinomial n : ℝ) -
          (n : ℝ) * (Nat.centralTrinomial n : ℝ) ^ 2 +
          2 * (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) * (Nat.centralTrinomial n : ℝ) -
          (n : ℝ) * (Nat.centralTrinomial (n - 1) : ℝ) ^ 2 by linarith) hn_nn
    linarith [congrArg ((n : ℝ) * ·) hsub]
  rw [show (n : ℝ) * ((Nat.centralTrinomial (n - 1) : ℝ) -
        (Nat.centralTrinomial (n - 2) : ℝ)) / (4 * (Nat.centralTrinomial n : ℝ)) =
      (n : ℝ) * ((Nat.centralTrinomial (n - 1) : ℝ) - (Nat.centralTrinomial (n - 2) : ℝ)) *
        (Nat.centralTrinomial n : ℝ) / (4 * (Nat.centralTrinomial n : ℝ) ^ 2) by
    field_simp [hTn.ne']]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Variance divergence (`main.tex`, proof of Theorem 2.4): `σ_n^2 → +∞` as `n → ∞`. -/
theorem tendsto_seqVariance_trinomialEntry :
    Tendsto (seqVariance (fun m k ↦ (trinomialEntry m k : ℝ))) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ ↦
      (Nat.centralTrinomial (n - 2) : ℝ) / (Nat.centralTrinomial (n - 1) : ℝ))
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have hinv : Tendsto (fun m : ℕ ↦ (Nat.centralTrinomial m : ℝ) /
        (Nat.centralTrinomial (m + 1) : ℝ)) atTop (𝓝 (1 / 3 : ℝ)) := by
      rw [one_div]
      exact (Nat.tendsto_centralTrinomial_succ_div.inv₀ (by norm_num)).congr fun m ↦ by
        simp [inv_div]
    rw [← tendsto_add_atTop_iff_nat 2]
    simpa only [Nat.add_sub_cancel, show ∀ m : ℕ, m + 2 - 1 = m + 1 by omega] using hinv
  have hcoeff : Tendsto (fun n : ℕ ↦
      ((Nat.centralTrinomial (n - 1) : ℝ) / (Nat.centralTrinomial n : ℝ)) *
        (1 - (Nat.centralTrinomial (n - 2) : ℝ) / (Nat.centralTrinomial (n - 1) : ℝ)) / 4)
      atTop (𝓝 ((1 / 3 : ℝ) * (1 - 1 / 3) / 4)) :=
    (tendsto_centralTrinomial_pred_div.mul (tendsto_const_nhds.sub h2)).div_const 4
  have hlow : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (((Nat.centralTrinomial (n - 1) : ℝ) / (Nat.centralTrinomial n : ℝ)) *
        (1 - (Nat.centralTrinomial (n - 2) : ℝ) / (Nat.centralTrinomial (n - 1) : ℝ)) / 4))
      atTop atTop :=
    Tendsto.atTop_mul_pos (by norm_num) tendsto_natCast_atTop_atTop hcoeff
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hTn : (Nat.centralTrinomial n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralTrinomial_ne_zero n)
  have hTn1 : (Nat.centralTrinomial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralTrinomial_ne_zero (n - 1))
  have hrew : (n : ℝ) * (((Nat.centralTrinomial (n - 1) : ℝ) / (Nat.centralTrinomial n : ℝ)) *
      (1 - (Nat.centralTrinomial (n - 2) : ℝ) / (Nat.centralTrinomial (n - 1) : ℝ)) / 4) =
      (n : ℝ) * ((Nat.centralTrinomial (n - 1) : ℝ) - (Nat.centralTrinomial (n - 2) : ℝ)) /
        (4 * (Nat.centralTrinomial n : ℝ)) := by
    field_simp
  rw [hrew]
  exact seqVariance_trinomialEntry_ge hn

/-- **Theorem 2.4 (asymptotic normality)**: the numbers `T(n, k)` are asymptotically normal
(both central and local limit theorems) with mean `μ_n` and variance `σ_n^2`
(`main.tex`, Theorem 2.4). -/
theorem trinomialEntry_isAsymptoticallyNormal :
    IsAsymptoticallyNormal (fun n k ↦ (trinomialEntry n k : ℝ))
      (seqMean (fun n k ↦ (trinomialEntry n k : ℝ)))
      (fun n ↦ Real.sqrt (seqVariance (fun n k ↦ (trinomialEntry n k : ℝ)) n)) :=
  isAsymptoticallyNormal_of_splits
    (Eventually.of_forall fun n ↦ by
      rw [polyOfCoeff_trinomialEntry]
      exact (centralTrinomialPoly_isPosLeadRealRooted n).splits)
    (Eventually.of_forall fun n k _ ↦ Nat.cast_nonneg _)
    tendsto_seqVariance_trinomialEntry

/-- **Theorem 2.4 (lower-triangular matrix form)**: the triangle `T(n, k)` is an asymptotically
normal lower-triangular matrix. -/
theorem trinomialEntry_isAsymptoticallyNormalMatrix :
    IsAsymptoticallyNormalMatrix (fun n k ↦ (trinomialEntry n k : ℝ))
      (seqMean (fun n k ↦ (trinomialEntry n k : ℝ)))
      (fun n ↦ Real.sqrt (seqVariance (fun n k ↦ (trinomialEntry n k : ℝ)) n)) :=
  (isAsymptoticallyNormalMatrix_iff _ _ _).mpr
    ⟨(isLowerTriangularMatrix_iff _).mpr fun n k hnk ↦ by
      rw [trinomialEntry_eq_zero_of_lt (by omega), Nat.cast_zero],
      trinomialEntry_isAsymptoticallyNormal⟩

/-- **Theorem 2.4 (local limit theorem)**: the numbers `T(n, k)` satisfy the uniform local limit
theorem. -/
theorem trinomialEntry_isAsymptoticallyNormalLLT :
    IsAsymptoticallyNormalLLT (fun n k ↦ (trinomialEntry n k : ℝ))
      (seqMean (fun n k ↦ (trinomialEntry n k : ℝ)))
      (fun n ↦ Real.sqrt (seqVariance (fun n k ↦ (trinomialEntry n k : ℝ)) n)) :=
  trinomialEntry_isAsymptoticallyNormal.isAsymptoticallyNormalLLT

/-- **Theorem 2.4 (central limit theorem)**: the numbers `T(n, k)` satisfy the uniform central
limit theorem. -/
theorem trinomialEntry_isAsymptoticallyNormalCLT :
    IsAsymptoticallyNormalCLT (fun n k ↦ (trinomialEntry n k : ℝ))
      (seqMean (fun n k ↦ (trinomialEntry n k : ℝ)))
      (fun n ↦ Real.sqrt (seqVariance (fun n k ↦ (trinomialEntry n k : ℝ)) n)) :=
  trinomialEntry_isAsymptoticallyNormal.isAsymptoticallyNormalCLT

end Papers.arxiv_2303_06922
