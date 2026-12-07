module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-Ratio Consequences of Small Marginal Information

Formalizes Claims `claim:q(S)-lb`, `claim:mext-bounds`, and `claim:R-bound-for-Braverman` from
Section 6 (`consequences.tex`) of Iyer and Rao (arXiv:2312.03076).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section Consequences

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
private lemma q_measure_le_of_inter_support {M : Type*}
    (q : PMF (X × Y × M)) {A B : Set (X × Y × M)} (hsub : A ∩ q.support ⊆ B) :
    (q.toOuterMeasure A).toReal ≤ (q.toOuterMeasure B).toReal := by
  have hsame : (q.toOuterMeasure A).toReal = (q.toOuterMeasure (A ∩ q.support)).toReal := by
    congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
  rw [hsame]
  exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)

omit [Fintype X] [Fintype Y] in
private lemma q_measure_add_compl [Finite X] [Finite Y] {M : Type*} [Finite M]
    (q : PMF (X × Y × M)) (A : Set (X × Y × M)) :
    (q.toOuterMeasure A).toReal + (q.toOuterMeasure Aᶜ).toReal = 1 := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
    ← Finset.sum_add_distrib, ← PMF.sum_toReal q]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u ∈ A <;> simp [h]

omit [Fintype X] [Fintype Y] in
private lemma q_measure_compl_le_of_inter_support {M : Type*}
    (q : PMF (X × Y × M)) {A B : Set (X × Y × M)} (hsub : Aᶜ ∩ q.support ⊆ B) :
    (q.toOuterMeasure Aᶜ).toReal ≤ (q.toOuterMeasure B).toReal :=
  q_measure_le_of_inter_support q hsub

omit [Fintype X] [Fintype Y] in
private lemma q_measure_union3_le [Finite X] [Finite Y] {M : Type*} [Finite M]
    (q : PMF (X × Y × M)) (A B C : Set (X × Y × M)) :
    (q.toOuterMeasure (A ∪ B ∪ C)).toReal ≤
      (q.toOuterMeasure A).toReal + (q.toOuterMeasure B).toReal + (q.toOuterMeasure C).toReal := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
    PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases h1 : u ∈ A <;> by_cases h2 : u ∈ B <;> by_cases h3 : u ∈ C <;>
    simp [h1, h2, h3, Set.mem_union]

private lemma q_measure_compl_le_of_ratio {M : Type*} [Fintype M]
    (q : PMF (X × Y × M)) (G : Set (X × Y × M)) (w : X × Y × M → ℝ) {c : ℝ}
    (hw_nn : ∀ u, 0 ≤ w u) (hw_sum : ∑ u, w u ≤ 1) (hc : 0 < c)
    (hsub : Gᶜ ∩ q.support ⊆ { u | (q u).toReal < c * w u }) :
    (q.toOuterMeasure Gᶜ).toReal ≤ c := by
  have hsame : (q.toOuterMeasure Gᶜ).toReal = (q.toOuterMeasure (Gᶜ ∩ q.support)).toReal := by
    congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
  rw [hsame]
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
    (q_measure_lt_of_ratio q w hw_nn hw_sum hc.le)

omit [Fintype X] [Fintype Y] in
private lemma q_measure_condXGivenYM_compl_le [Finite X] [Finite Y] {M : Type*} [Finite M]
    (p q : PMF (X × Y × M)) {c : ℝ} (hc : 0 < c) :
    (q.toOuterMeasure ({ u : X × Y × M |
      c * condXGivenY (margXY p) u.1 u.2.1 ≤ condXGivenYM q u.1 u.2.1 u.2.2 })ᶜ).toReal ≤ c := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  refine q_measure_compl_le_of_ratio q _ (fun u =>
      (margYM q (u.2.1, u.2.2)).toReal * condXGivenY (margXY p) u.1 u.2.1)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_ hc ?_
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_x : ∀ y m, (∑ x : X, (margYM q (y, m)).toReal * condXGivenY (margXY p) x y) ≤
        (margYM q (y, m)).toReal := by
      intro y m; rw [← Finset.mul_sum]; refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hy : ((margXY p).map Prod.snd y).toReal = 0
      · simp only [condXGivenY_eq_div, hy, div_zero, Finset.sum_const_zero, zero_le_one]
      · simp_rw [condXGivenY_eq_div]
        rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy))]
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
        · exact le_of_eq (Finset.sum_congr rfl fun x _ => by simp)
        · intro y' _ hy'; exact Finset.sum_eq_zero fun x _ => by simp [hy'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    calc
      (∑ x : X, ∑ y : Y, ∑ m : M, (margYM q (y, m)).toReal * condXGivenY (margXY p) x y) =
          ∑ y : Y, ∑ m : M, ∑ x : X, (margYM q (y, m)).toReal * condXGivenY (margXY p) x y := by
        calc
          _ = ∑ x : X, ∑ m : M, ∑ y : Y, (margYM q (y, m)).toReal * condXGivenY (margXY p) x y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ m : M, ∑ x : X, ∑ y : Y, (margYM q (y, m)).toReal * condXGivenY (margXY p) x y :=
            Finset.sum_comm
          _ = ∑ m : M, ∑ y : Y, ∑ x : X, (margYM q (y, m)).toReal * condXGivenY (margXY p) x y :=
            Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ y : Y, ∑ m : M, (margYM q (y, m)).toReal :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => hsum_x y m
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  · intro ⟨x, y, m⟩ ⟨hmem, huq⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
    have hym_pos : 0 < (margYM q (y, m)).toReal := (marg_pos_of_mem_support huq).2.2.2.2.2.2
    simp_rw [condXGivenYM_eq_div] at hmem
    have := (div_lt_iff₀ hym_pos).mp hmem; linarith

omit [Fintype X] [Fintype Y] in
private lemma q_measure_condYGivenXM_compl_le [Finite X] [Finite Y] {M : Type*} [Finite M]
    (p q : PMF (X × Y × M)) {c : ℝ} (hc : 0 < c) :
    (q.toOuterMeasure ({ u : X × Y × M |
      c * condYGivenX (margXY p) u.1 u.2.1 ≤ condYGivenXM q u.1 u.2.1 u.2.2 })ᶜ).toReal ≤ c := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  refine q_measure_compl_le_of_ratio q _ (fun u =>
      (margXM q (u.1, u.2.2)).toReal * condYGivenX (margXY p) u.1 u.2.1)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_ hc ?_
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_y : ∀ x m, (∑ y : Y, (margXM q (x, m)).toReal * condYGivenX (margXY p) x y) ≤
        (margXM q (x, m)).toReal := by
      intro x m; rw [← Finset.mul_sum]; refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hx : ((margXY p).map Prod.fst x).toReal = 0
      · simp only [condYGivenX_eq_div, hx, div_zero, Finset.sum_const_zero, zero_le_one]
      · simp_rw [condYGivenX_eq_div]
        rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx))]
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · exact le_of_eq (Finset.sum_congr rfl fun y _ => by simp)
        · intro x' _ hx'; exact Finset.sum_eq_zero fun y _ => by simp [hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    calc
      (∑ x : X, ∑ y : Y, ∑ m : M, (margXM q (x, m)).toReal * condYGivenX (margXY p) x y) =
          ∑ x : X, ∑ m : M, ∑ y : Y, (margXM q (x, m)).toReal * condYGivenX (margXY p) x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ∑ x : X, ∑ m : M, (margXM q (x, m)).toReal :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ => hsum_y x m
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  · intro ⟨x, y, m⟩ ⟨hmem, huq⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
    have hxm_pos : 0 < (margXM q (x, m)).toReal := (marg_pos_of_mem_support huq).2.2.2.2.2.1
    simp_rw [condYGivenXM_eq_div] at hmem
    have := (div_lt_iff₀ hxm_pos).mp hmem; linarith

omit [Fintype X] [Fintype Y] in
private lemma marg_condXY_pos [Finite X] [Finite Y] {M : Type*} [Finite M] {p : PMF (X × Y × M)}
    {x : X} {y : Y} {m : M} (hpm : (x, y, m) ∈ p.support) :
    ((margXY p).map Prod.snd y).toReal = (margY p y).toReal ∧
    ((margXY p).map Prod.fst x).toReal = (margX p x).toReal ∧
    0 < condXGivenY (margXY p) x y ∧ 0 < condYGivenX (margXY p) x y := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite M
  have hpos := marg_pos_of_mem_support hpm
  have hmy : ((margXY p).map Prod.snd y).toReal = (margY p y).toReal := by
    simp [margXY_eq_map, margY_eq_map, PMF.map_comp, Function.comp_def]
  have hmx : ((margXY p).map Prod.fst x).toReal = (margX p x).toReal := by
    simp [margXY_eq_map, margX_eq_map, PMF.map_comp, Function.comp_def]
  refine ⟨hmy, hmx, ?_, ?_⟩
  · simp_rw [condXGivenY_eq_div]; rw [hmy]; exact div_pos hpos.2.1 hpos.2.2.2.1
  · simp_rw [condYGivenX_eq_div]; rw [hmx]; exact div_pos hpos.2.1 hpos.2.2.1

private lemma marginalInfoDist_logb_split {M : Type*} [Finite M]
    {p q : PMF (X × Y × M)} {f : X → Y → Bool} {I Mval : ℝ}
    {x : X} {y : Y} {m : M} (hmem : (x, y, m) ∈ q.support) (hpm_mem : (x, y, m) ∈ p.support)
    (ha0 : condAdv q f m ≠ 0)
    (hlog : Real.logb 2 ((condXGivenYM q x y m / condXGivenY (margXY p) x y) *
      (condYGivenXM q x y m / condYGivenX (margXY p) x y) *
      ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
      |condAdv q f m| ^ (-12 * I / deltaConst)) ≤ Mval) :
    Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) +
    Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) +
    I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) +
    (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| ≤ Mval := by
  have := Fintype.ofFinite M
  have hpos := marg_pos_of_mem_support hmem
  have hpm := marg_pos_of_mem_support hpm_mem
  obtain ⟨_, _, hcxy, hcyx⟩ := marg_condXY_pos hpm_mem
  have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y :=
    div_pos (div_pos hpos.1 hpos.2.2.2.2.2.2) hcxy
  have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
    div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) hcyx
  have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
  have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
  have hc3r : 0 < ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I := Real.rpow_pos_of_pos hc3 I
  have hc4r : 0 < |condAdv q f m| ^ (-12 * I / deltaConst) :=
    Real.rpow_pos_of_pos hc4 (-12 * I / deltaConst)
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
    ← Real.logb_mul hc1.ne' hc2.ne',
    ← Real.logb_mul (mul_pos hc1 hc2).ne' hc3r.ne',
    ← Real.logb_mul (mul_pos (mul_pos hc1 hc2) hc3r).ne' hc4r.ne']
  exact hlog

/-- Pointwise membership helper for `setS` from `G1`, `G2`, `G3` ratio bounds. -/
private theorem setS_mem_of_bounds {M : Type*} [Finite M]
    {p q : PMF (X × Y × M)} {g₁ : X → M → ℝ} {g₂ : Y → M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 3 ≤ K)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal))
    {x : X} {y : Y} {m : M} (hmem : (x, y, m) ∈ q.support)
    (h1 : (2 : ℝ) ^ (-((Mval + K * I) / I)) * condXGivenY (margXY p) x y ≤ condXGivenYM q x y m)
    (h2 : (2 : ℝ) ^ (-((Mval + K * I) / I)) * condYGivenX (margXY p) x y ≤ condYGivenXM q x y m)
    (h3 : (2 : ℝ) ^ (-3 * ((Mval + K * I) / I)) * (p (x, y, m)).toReal ≤ (q (x, y, m)).toReal) :
    (x, y, m) ∈ setS g₁ g₂ I Mval K := by
  have := Fintype.ofFinite M
  have hM_nn : 0 ≤ Mval := marginalInfoDist_nonneg (by linarith) hM
  have hI_pos : 0 < I := by linarith
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨a, b, c⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt a b c h).1))
  let t : ℝ := (Mval + K * I) / I
  obtain ⟨_, ha0, hlog⟩ := hpt x y m hmem
  have hpos := marg_pos_of_mem_support hmem
  have hpm := marg_pos_of_mem_support (hsupp hmem)
  obtain ⟨hg1, hg2, hqp⟩ := hg x y m hmem
  obtain ⟨_, _, hcxy, hcyx⟩ := marg_condXY_pos (hsupp hmem)
  have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y :=
    div_pos (div_pos hpos.1 hpos.2.2.2.2.2.2) hcxy
  have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
    div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) hcyx
  have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
  have hsplit := marginalInfoDist_logb_split hmem (hsupp hmem) ha0 hlog
  have hlog1 : -t ≤ Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc1, le_div_iff₀ hcxy]; exact h1
  have hlog2 : -t ≤ Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc2, le_div_iff₀ hcyx]; exact h2
  have hlog3 : -3 * t ≤ Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc3, le_div_iff₀ hpm.1]; exact h3
  have hlog4 : 0 ≤ (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| :=
    mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
      (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m))
  have hlog_qp_eq : Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) =
      Real.logb 2 (g₁ x m) + Real.logb 2 (g₂ y m) := by
    rw [hqp, Real.logb_mul hg1.ne' hg2.ne']
  have hceil_lt : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) - 1 < Real.logb 2 (g₁ x m) :=
    int_sub_one_lt_ceil _
  have hceil_ge : Real.logb 2 (g₁ x m) ≤ (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) := Int.le_ceil _
  have hupper : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) ≤ 3 * t := by
    have hI_qp : I * ((Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1) ≤
        Mval + 2 * t := by
      have hstep := mul_le_mul_of_nonneg_left
        (show (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1 ≤
          Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) by linarith) hI_pos.le
      linarith
    have hdiv : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1 ≤
        (Mval + 2 * t) / I := (le_div_iff₀ hI_pos).mpr (by linarith)
    have hIt : (Mval + 2 * t) / I + 1 ≤ 3 * t := by
      rw [div_add_one hI_pos.ne', div_le_iff₀ hI_pos]
      have hMt : Mval + K * I = I * t := by dsimp [t]; field_simp
      have ht_nn : 0 ≤ t :=
        div_nonneg (add_nonneg hM_nn (mul_nonneg (by linarith) hI_pos.le)) hI_pos.le
      nlinarith
    linarith
  have ht_eq : 3 * t = 3 * (Mval + K * I) / I := by dsimp [t]; ring
  change |(Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m)| ≤ 3 * (Mval + K * I) / I
  rw [← ht_eq]
  exact abs_le.mpr ⟨by linarith only [hlog3, hlog_qp_eq, hceil_ge], by linarith only [hupper]⟩

/-! ### Claim `claim:q(S)-lb` (`consequences.tex:32-85`) -/

/-- **Claim (`claim:q(S)-lb`, `consequences.tex:32-85`)**:
For `I ≥ 1`, `K ≥ 3`, and `marginalInfoDist I q p f ≤ Mval` (with `p` a protocol distribution
with `r ≥ 1` rounds and `q/p = g₁ * g₂`), we have
`q(S_K^c) ≤ 5 * 2^(-(Mval + K*I)/I)` and `q(R_K^c | S_K) ≤ 5 * 2^(-(Mval + K*I)/I)`. -/
theorem claim_q_S_lb {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {g₁ : X → Transcript M → ℝ} {g₂ : Y → Transcript M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 3 ≤ K)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal ≤ 5 * (2 : ℝ) ^ (-(Mval + K * I) / I) ∧
    (q.toOuterMeasure ((setR p hr I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal /
      (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal ≤
        5 * (2 : ℝ) ^ (-(Mval + K * I) / I) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  have hM_nn : 0 ≤ Mval := marginalInfoDist_nonneg (by linarith) hM
  have hI_pos : 0 < I := by linarith
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  let t : ℝ := (Mval + K * I) / I
  have ht_ge3 : 3 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ hI_pos]; nlinarith
  have h2t_le : (2 : ℝ) ^ (-t) ≤ 1 / 8 := by
    have h1 : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    exact h1.trans_eq h2
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  let G1 : Set (X × Y × Transcript M) :=
    { u | (2 : ℝ) ^ (-t) * condXGivenY (margXY p) u.1 u.2.1 ≤ condXGivenYM q u.1 u.2.1 u.2.2 }
  let G2 : Set (X × Y × Transcript M) :=
    { u | (2 : ℝ) ^ (-t) * condYGivenX (margXY p) u.1 u.2.1 ≤ condYGivenXM q u.1 u.2.1 u.2.2 }
  let G3 : Set (X × Y × Transcript M) :=
    { u | (2 : ℝ) ^ (-3 * t) * (p u).toReal ≤ (q u).toReal }
  let condXGivenY1 : X → Y → Transcript M → ℝ := fun x y m =>
    (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal /
      (margYPrefixLE p i1 (y, prefixLE m i1)).toReal
  let G4 : Set (X × Y × Transcript M) :=
    { u | (2 : ℝ) ^ (-t) * condXGivenY1 u.1 u.2.1 u.2.2 ≤ condXGivenYM q u.1 u.2.1 u.2.2 }
  have hG1c : (q.toOuterMeasure G1ᶜ).toReal ≤ (2 : ℝ) ^ (-t) :=
    q_measure_condXGivenYM_compl_le p q (by positivity)
  have hG2c : (q.toOuterMeasure G2ᶜ).toReal ≤ (2 : ℝ) ^ (-t) :=
    q_measure_condYGivenXM_compl_le p q (by positivity)
  have hG3c : (q.toOuterMeasure G3ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G3ᶜ ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-3 * t) * (p u).toReal } := by
      intro u hu; simp only [G3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hu ⊢; exact hu
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)
    refine (hmono.trans (q_measure_lt_of_ratio q (fun u => (p u).toReal)
      (fun _ => ENNReal.toReal_nonneg) (le_of_eq (PMF.sum_toReal p)) (by positivity))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hG4c : (q.toOuterMeasure G4ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G4ᶜ ∩ q.support ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-t) *
        ((margYM q (u.2.1, u.2.2)).toReal * condXGivenY1 u.1 u.2.1 u.2.2) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩
      simp only [G4, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
      have hym_pos : 0 < (margYM q (y, m)).toReal := (marg_pos_of_mem_support huq).2.2.2.2.2.2
      simp_rw [condXGivenYM_eq_div] at hmem
      have := (div_lt_iff₀ hym_pos).mp hmem
      linarith
    refine q_measure_compl_le_of_ratio q G4 _ (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ?_ (by positivity) hsub
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_x : ∀ y m, (∑ x : X, (margYM q (y, m)).toReal * condXGivenY1 x y m) ≤
        (margYM q (y, m)).toReal := by
      intro y m
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hden : (margYPrefixLE p i1 (y, prefixLE m i1)).toReal = 0
      · simp [condXGivenY1, hden]
      · dsimp only [condXGivenY1]
        rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden))]
        rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
        have hrewrite : ∀ x : X, (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal =
            ∑ u : X × Y × Transcript M,
              if (x, y, prefixLE m i1) = (u.1, u.2.1, prefixLE u.2.2 i1) then (p u).toReal else 0 :=
          fun x => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hrewrite]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : (y, prefixLE m i1) = (u.2.1, prefixLE u.2.2 i1)
        · rw [Finset.sum_eq_single u.1]
          · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
          have hne : (x, y, prefixLE m i1) ≠ (u.1, u.2.1, prefixLE u.2.2 i1) := by
            intro h; exact hu (by simp only [Prod.mk.injEq] at h ⊢; exact h.2)
          simp [hne]
    calc
      (∑ x : X, ∑ y : Y, ∑ m : Transcript M, (margYM q (y, m)).toReal * condXGivenY1 x y m) =
          ∑ y : Y, ∑ m : Transcript M, ∑ x : X, (margYM q (y, m)).toReal * condXGivenY1 x y m := by
        calc
          _ = ∑ x : X, ∑ m : Transcript M, ∑ y : Y, (margYM q (y, m)).toReal * condXGivenY1 x y m :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ m : Transcript M, ∑ x : X, ∑ y : Y, (margYM q (y, m)).toReal * condXGivenY1 x y m :=
            Finset.sum_comm
          _ = ∑ m : Transcript M, ∑ y : Y, ∑ x : X, (margYM q (y, m)).toReal * condXGivenY1 x y m :=
            Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ y : Y, ∑ m : Transcript M, (margYM q (y, m)).toReal :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => hsum_x y m
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  have hS_sub : G1 ∩ G2 ∩ G3 ∩ q.support ⊆ setS g₁ g₂ I Mval K :=
    fun ⟨_, _, _⟩ ⟨⟨⟨h1, h2⟩, h3⟩, hmem⟩ => setS_mem_of_bounds hg hI hK hM hmem h1 h2 h3
  have hqSc : (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal ≤ 3 * (2 : ℝ) ^ (-t) := by
    have hsub : (setS g₁ g₂ I Mval K)ᶜ ∩ q.support ⊆ G1ᶜ ∪ G2ᶜ ∪ G3ᶜ := by
      intro u ⟨huS, huq⟩; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact huS (hS_sub ⟨⟨hnot.1, hnot.2⟩, huq⟩)
    have hle :=
      (q_measure_compl_le_of_inter_support q hsub).trans (q_measure_union3_le q G1ᶜ G2ᶜ G3ᶜ)
    linarith
  -- Show `G2 ∩ G3 ∩ G4 ∩ q.support ⊆ setR`.
  have hR_sub : G2 ∩ G3 ∩ G4 ∩ q.support ⊆ setR p hr I Mval K := by
    intro ⟨x, y, m⟩ ⟨⟨⟨h2, h3⟩, h4⟩, hmem⟩
    obtain ⟨hp0, ha0, hlog⟩ := hpt x y m hmem
    have hpos := marg_pos_of_mem_support hmem
    have hpm := marg_pos_of_mem_support (hsupp hmem)
    -- Use `IsProtocolDist.margXYPrefixLE_eq_of_mem_support` at `i1` and `0`!
    have hm1_eq := hp.margXYPrefixLE_eq_of_mem_support i1 (hsupp hmem)
    have hm0_eq := hp.margXYPrefixLE_zero_eq x y m
    have hprod1 : (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal =
        (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal * condMsgGivenX p i1 x m := by
      rw [hm1_eq]
      congr 1
      have hsing : (Finset.univ : Finset { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ i1.val }) =
          {⟨i1, by dsimp [i1]; omega, le_rfl⟩} := by
        ext ⟨j, hj1, hj2⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Fin.ext (by dsimp [i1] at hj2 ⊢; omega)
      rw [hsing, Finset.prod_singleton]
      simp [i1]
    have hprod1_y : (margYPrefixLE p i1 (y, prefixLE m i1)).toReal =
        ((margXY p).map Prod.snd y).toReal * (margM0 p (m 0)).toReal * condMsgGivenY p i1 y m := by
      -- Since `p(y, m₀) = p(y) * p(m₀)`, `p(y, m₀, m₁) = p(y, m₀) * p(m₁ | y, m₀)`.
      have hy_m0 : (margYPrefixLT p i1 (y, prefixLT m i1)).toReal =
          ((margXY p).map Prod.snd y).toReal * (margM0 p (m 0)).toReal := by
        -- Sum `margXYPrefixLE_zero_eq` over `x' : X`!
        have h1 : ∀ x' : X, (margXYPrefixLE p 0 (x', y, prefixLE m 0)).toReal =
            (margXY p (x', y)).toReal * (margM0 p (m 0)).toReal := fun x' =>
          hp.margXYPrefixLE_zero_eq x' y m
        have hsum_l : (∑ x' : X, (margXYPrefixLE p 0 (x', y, prefixLE m 0)).toReal) =
            (margYPrefixLT p i1 (y, prefixLT m i1)).toReal := by
          have hm0_map : ∀ x' : X, (margXYPrefixLE p 0 (x', y, prefixLE m 0)).toReal =
              ∑ u : X × Y × Transcript M,
                if (x', y, prefixLE m 0) =
                  (u.1, u.2.1, prefixLE u.2.2 0) then (p u).toReal else 0 :=
            fun x' => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          simp_rw [hm0_map]
          rw [Finset.sum_comm, margYPrefixLT_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hiff : ((y, prefixLT m i1) = (u.2.1, prefixLT u.2.2 i1)) ↔
              ((y, prefixLE m 0) = (u.2.1, prefixLE u.2.2 0)) := by
            simp only [Prod.mk.injEq]
            constructor
            · rintro ⟨hy, hm⟩
              exact ⟨hy, funext fun j =>
                congrFun hm ⟨j.1, by have hj := j.2; dsimp [i1] at hj ⊢; omega⟩⟩
            · rintro ⟨hy, hm⟩
              exact ⟨hy, funext fun j =>
                congrFun hm ⟨j.1, by have hj := j.2; dsimp [i1] at hj ⊢; omega⟩⟩
          by_cases hu : (y, prefixLT m i1) = (u.2.1, prefixLT u.2.2 i1)
          · rw [Finset.sum_eq_single u.1]
            · have h2 := hiff.mp hu
              simp only [hu, ↓reduceIte]; simp only [Prod.mk.injEq] at h2 ⊢; simp [h2.1, h2.2]
            · intro x' _ hx'; simp [hx']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hu, ↓reduceIte]
            refine Finset.sum_eq_zero fun x' _ => ?_
            have hne : (x', y, prefixLE m 0) ≠ (u.1, u.2.1, prefixLE u.2.2 0) := by
              intro h; exact hu (hiff.mpr (by simp only [Prod.mk.injEq] at h ⊢; exact h.2))
            simp [hne]
        have hsum_r : (∑ x' : X, (margXY p (x', y)).toReal * (margM0 p (m 0)).toReal) =
            ((margXY p).map Prod.snd y).toReal * (margM0 p (m 0)).toReal := by
          rw [← Finset.sum_mul]
          congr 1
          rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
          · refine Finset.sum_congr rfl fun x' _ => by simp
          · intro y' _ hy'; exact Finset.sum_eq_zero fun x' _ => by simp [hy'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hsum_l, ← hsum_r]
        exact Finset.sum_congr rfl fun x' _ => h1 x'
      have hmy : ((margXY p).map Prod.snd y).toReal = (margY p y).toReal := by
        simp [margXY_eq_map, margY_eq_map, PMF.map_comp, Function.comp_def]
      have hden_pos : 0 < (margYPrefixLT p i1 (y, prefixLT m i1)).toReal := by
        rw [hy_m0, hmy]
        have hm0_pos : 0 < (margM0 p (m 0)).toReal := by
          have : (p (x, y, m)).toReal ≤ (margM0 p (m 0)).toReal := by
            rw [margM0_eq_map, PMF.map_apply_toReal]
            exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_univ (x, y, m))).trans' (by simp)
          linarith [hpm.1]
        exact mul_pos hpm.2.2.2.1 hm0_pos
      simp_rw [condMsgGivenY_eq_div]
      rw [← hy_m0, mul_div_cancel₀ _ hden_pos.ne']
    have hpy_le_pos : 0 < (margYPrefixLE p i1 (y, prefixLE m i1)).toReal := by
      have : (p (x, y, m)).toReal ≤ (margYPrefixLE p i1 (y, prefixLE m i1)).toReal := by
        rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith [hpm.1]
    have hpx_pos : 0 < condMsgGivenX p i1 x m := by
      by_contra hle; push Not at hle
      have h0 : condMsgGivenX p i1 x m = 0 :=
        le_antisymm hle (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [h0, mul_zero] at hprod1
      have : (p (x, y, m)).toReal ≤ (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal := by
        rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith [hpm.1]
    have hpy_pos : 0 < condMsgGivenY p i1 y m := by
      by_contra hle; push Not at hle
      have h0 : condMsgGivenY p i1 y m = 0 :=
        le_antisymm hle (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [h0, mul_zero] at hprod1_y; linarith
    have hm0_pos : 0 < (margM0 p (m 0)).toReal := by
      by_contra hle; push Not at hle
      have h0 : (margM0 p (m 0)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      rw [h0, mul_zero, zero_mul] at hprod1_y; linarith
    obtain ⟨hmy, _, hcxy, hcyx⟩ := marg_condXY_pos (hsupp hmem)
    have hcqxy : 0 < condXGivenYM q x y m := div_pos hpos.1 hpos.2.2.2.2.2.2
    have hratio : condMsgGivenX p i1 x m / condMsgGivenY p i1 y m =
        (condXGivenY1 x y m / condXGivenYM q x y m) *
          (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by
      have h1 : condXGivenY1 x y m / condXGivenY (margXY p) x y =
          condMsgGivenX p i1 x m / condMsgGivenY p i1 y m := by
        dsimp only [condXGivenY1, condXGivenY_eq_div]
        rw [hprod1, hprod1_y, hmy]
        have hμ_ne : (margXY p (x, y)).toReal ≠ 0 := hpm.2.1.ne'
        have hy_ne : (margY p y).toReal ≠ 0 := hpm.2.2.2.1.ne'
        have hm0_ne : (margM0 p (m 0)).toReal ≠ 0 := hm0_pos.ne'
        have hpy_ne : condMsgGivenY p i1 y m ≠ 0 := hpy_pos.ne'
        field_simp
      rw [← h1]
      have hq_ne : condXGivenYM q x y m ≠ 0 := hcqxy.ne'
      field_simp
    -- Now use `hlog`, `h2`, `h3`, `h4`.
    have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y := div_pos hcqxy hcxy
    have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
      div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) hcyx
    have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
    have hsplit := marginalInfoDist_logb_split hmem (hsupp hmem) ha0 hlog
    have hlog2 : -t ≤ Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hc2, le_div_iff₀ hcyx]; exact h2
    have hlog3 : -3 * t ≤ Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hc3, le_div_iff₀ hpm.1]; exact h3
    have hlog4 : 0 ≤ (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| :=
      mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
        (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m))
    have hc_y1 : 0 < condXGivenY1 x y m :=
      div_pos (by rw [hprod1]; exact mul_pos (mul_pos hpm.2.1 hm0_pos) hpx_pos)
        (by rw [hprod1_y, hmy]; exact mul_pos (mul_pos hpm.2.2.2.1 hm0_pos) hpy_pos)
    have hlog_y1 : Real.logb 2 (condXGivenY1 x y m / condXGivenYM q x y m) ≤ t := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (div_pos hc_y1 hcqxy), div_le_iff₀ hcqxy]
      have h4' : condXGivenY1 x y m ≤ (2 : ℝ) ^ t * condXGivenYM q x y m := by
        have := mul_le_mul_of_nonneg_left h4
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t).le
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
          Real.rpow_zero, one_mul] at this
        exact this
      linarith only [h4']
    have hlog_r : Real.logb 2 (condMsgGivenX p i1 x m / condMsgGivenY p i1 y m) ≤
        6 * (Mval + K * I) := by
      rw [hratio, Real.logb_mul (div_pos hc_y1 hcqxy).ne' hc1.ne']
      have hIt_eq : I * t = Mval + K * I := by dsimp [t]; field_simp
      have ht_nn : 0 ≤ t :=
        div_nonneg (add_nonneg hM_nn (mul_nonneg (by linarith only [hK]) hI_pos.le)) hI_pos.le
      have ht_le : t ≤ Mval + K * I := by nlinarith only [hIt_eq, hI, ht_nn]
      have hI3t : -3 * (Mval + K * I) ≤
        I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
        have := mul_le_mul_of_nonneg_left hlog3 hI_pos.le
        nlinarith only [this, hIt_eq]
      have hKI_nn : 0 ≤ K * I := by nlinarith only [hK, hI_pos]
      linarith only [hsplit, hlog2, hlog4, hlog_y1, hI3t, ht_le, hKI_nn, hM_nn]
    simp only [mem_setR]
    rw [← div_le_iff₀ hpy_pos, ← Real.logb_le_iff_le_rpow (by norm_num) (div_pos hpx_pos hpy_pos)]
    exact hlog_r
  -- Combine `hqSc` and `hR_sub` for the two conclusions.
  refine ⟨hqSc.trans (by
    have hneg : -(Mval + K * I) / I = -t := by dsimp [t]; ring
    rw [hneg]
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
    linarith only [h2t_pos]), ?_⟩
  have hqS_ge : (5 / 8 : ℝ) ≤ (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal := by
    have hcompl := q_measure_add_compl q (setS g₁ g₂ I Mval K)
    linarith only [hcompl, hqSc, h2t_le]
  have hnum : (q.toOuterMeasure ((setR p hr I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
      3 * (2 : ℝ) ^ (-t) := by
    have hsub : (setR p hr I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K ∩ q.support ⊆ G2ᶜ ∪ G3ᶜ ∪ G4ᶜ := by
      intro u ⟨⟨huR, _⟩, huq⟩; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact huR (hR_sub ⟨⟨hnot.1, hnot.2⟩, huq⟩)
    have hle := (q_measure_le_of_inter_support q hsub).trans (q_measure_union3_le q G2ᶜ G3ᶜ G4ᶜ)
    linarith
  have hdiv : (q.toOuterMeasure ((setR p hr I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal /
      (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal ≤ 3 * (2 : ℝ) ^ (-t) / (5 / 8) :=
    div_le_div₀ (by positivity) hnum (by linarith) hqS_ge
  refine hdiv.trans ?_
  have : 3 * (2 : ℝ) ^ (-t) / (5 / 8) = (24 / 5 : ℝ) * (2 : ℝ) ^ (-t) := by ring
  rw [this]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-t) := by positivity
  have hneg : -(Mval + K * I) / I = -t := by dsimp [t]; ring
  rw [hneg]
  linarith

/-! ### Claim `claim:mext-bounds` (`consequences.tex:89-148`) -/

/-- **Claim (`claim:mext-bounds`, `consequences.tex:89-148`)**:
External marginal information counterpart of `claim_q_S_lb`. For `I ≥ 1`, `K ≥ 2`, and
`extMarginalInfoDist I q p f ≤ Mval` (with `p` a protocol distribution with `r ≥ 1` rounds and
`q/p = g₁ * g₂`), we have
`q(S_K^c) ≤ 4 * 2^(-(Mval + K*I)/I)` and `q((R_K^{ext})^c | S_K) ≤ 4 * 2^(-(Mval + K*I)/I)`. -/
theorem claim_mext_bounds {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {g₁ : X → Transcript M → ℝ} {g₂ : Y → Transcript M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 2 ≤ K)
    (hM : extMarginalInfoDist I q p f ≤ (Mval : EReal)) :
    (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal ≤ 4 * (2 : ℝ) ^ (-(Mval + K * I) / I) ∧
    (q.toOuterMeasure ((setRExt p hr I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal /
      (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal ≤
        4 * (2 : ℝ) ^ (-(Mval + K * I) / I) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  have hM_nn : 0 ≤ Mval := extMarginalInfoDist_nonneg (by linarith) hM
  have hI_pos : 0 < I := by linarith
  have hpt := extMarginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  let t : ℝ := (Mval + K * I) / I
  have ht_ge2 : 2 ≤ t := by dsimp [t]; rw [le_div_iff₀ hI_pos]; nlinarith
  have h2t_le : (2 : ℝ) ^ (-t) ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    exact h1.trans_eq h2
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  let G1 : Set (X × Y × Transcript M) :=
    { u | (2 : ℝ) ^ (-t) * (margXY p (u.1, u.2.1)).toReal ≤ condXYGivenM q u.1 u.2.1 u.2.2 }
  let G2 : Set (X × Y × Transcript M) :=
    { u | (2 : ℝ) ^ (-3 * t) * (p u).toReal ≤ (q u).toReal }
  let condXYGiven1 : X → Y → Transcript M → ℝ := fun x y m =>
    (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal /
      (margPrefixLE p i1 (prefixLE m i1)).toReal
  let G3 : Set (X × Y × Transcript M) :=
    { u | (2 : ℝ) ^ (-t) * condXYGiven1 u.1 u.2.1 u.2.2 ≤ condXYGivenM q u.1 u.2.1 u.2.2 }
  have hG1c : (q.toOuterMeasure G1ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G1ᶜ ∩ q.support ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-t) *
        ((margM q u.2.2).toReal * (margXY p (u.1, u.2.1)).toReal) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩
      simp only [G1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
      have hm_pos : 0 < (margM q m).toReal := (marg_pos_of_mem_support huq).2.2.2.2.1
      simp_rw [condXYGivenM_eq_div] at hmem
      have := (div_lt_iff₀ hm_pos).mp hmem
      linarith
    refine q_measure_compl_le_of_ratio q G1 _ (fun _ => by positivity) ?_ (by positivity) hsub
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hrew : (∑ x : X, ∑ y : Y, ∑ m : Transcript M,
        (margM q m).toReal * (margXY p (x, y)).toReal) =
        (∑ m : Transcript M, (margM q m).toReal) *
          (∑ x : X, ∑ y : Y, (margXY p (x, y)).toReal) := by
      rw [Finset.sum_mul]
      calc
        _ = ∑ x : X, ∑ m : Transcript M, ∑ y : Y,
            (margM q m).toReal * (margXY p (x, y)).toReal :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ m : Transcript M, ∑ x : X, ∑ y : Y,
            (margM q m).toReal * (margXY p (x, y)).toReal := Finset.sum_comm
        _ = ∑ m : Transcript M, (margM q m).toReal *
            (∑ x : X, ∑ y : Y, (margXY p (x, y)).toReal) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    rw [hrew, PMF.sum_toReal, (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _), mul_one]
  have hG2c : (q.toOuterMeasure G2ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G2ᶜ ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-3 * t) * (p u).toReal } := by
      intro u hu; simp only [G2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hu ⊢; exact hu
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)
    refine (hmono.trans (q_measure_lt_of_ratio q (fun u => (p u).toReal)
      (fun _ => ENNReal.toReal_nonneg) (le_of_eq (PMF.sum_toReal p)) (by positivity))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hG3c : (q.toOuterMeasure G3ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G3ᶜ ∩ q.support ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-t) *
        ((margM q u.2.2).toReal * condXYGiven1 u.1 u.2.1 u.2.2) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩
      simp only [G3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
      have hm_pos : 0 < (margM q m).toReal := (marg_pos_of_mem_support huq).2.2.2.2.1
      simp_rw [condXYGivenM_eq_div] at hmem
      have := (div_lt_iff₀ hm_pos).mp hmem
      linarith
    refine q_measure_compl_le_of_ratio q G3 _ (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ?_ (by positivity) hsub
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_xy : ∀ m, (∑ x : X, ∑ y : Y, (margM q m).toReal * condXYGiven1 x y m) ≤
        (margM q m).toReal := by
      intro m
      have h1 : (∑ x : X, ∑ y : Y, (margM q m).toReal * condXYGiven1 x y m) =
          (margM q m).toReal * ∑ x : X, ∑ y : Y, condXYGiven1 x y m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      rw [h1]
      refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hden : (margPrefixLE p i1 (prefixLE m i1)).toReal = 0
      · simp [condXYGiven1, hden]
      · dsimp only [condXYGiven1]
        simp_rw [← Finset.sum_div]
        rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden))]
        rw [margPrefixLE_eq_map, PMF.map_apply_toReal]
        have hrew : ∀ x y, (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal =
            ∑ u : X × Y × Transcript M,
              if (x, y, prefixLE m i1) = (u.1, u.2.1, prefixLE u.2.2 i1) then (p u).toReal else 0 :=
          fun x y => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hrew]
        have hswap' : (∑ x : X, ∑ y : Y, ∑ u : X × Y × Transcript M,
            if (x, y, prefixLE m i1) = (u.1, u.2.1, prefixLE u.2.2 i1) then (p u).toReal else 0) =
            ∑ u : X × Y × Transcript M, ∑ x : X, ∑ y : Y,
              if (x, y, prefixLE m i1) =
                (u.1, u.2.1, prefixLE u.2.2 i1) then (p u).toReal else 0 := by
          calc
            _ = ∑ x : X, ∑ u : X × Y × Transcript M, ∑ y : Y,
                if (x, y, prefixLE m i1) =
                  (u.1, u.2.1, prefixLE u.2.2 i1) then (p u).toReal else 0 :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ u : X × Y × Transcript M, ∑ x : X, ∑ y : Y,
                if (x, y, prefixLE m i1) =
                  (u.1, u.2.1, prefixLE u.2.2 i1) then (p u).toReal else 0 := Finset.sum_comm
        rw [hswap']
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : prefixLE m i1 = prefixLE u.2.2 i1
        · rw [Finset.sum_eq_single u.1, Finset.sum_eq_single u.2.1]
          · simp [hu]
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          refine le_of_eq (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_)
          have hne : (x, y, prefixLE m i1) ≠ (u.1, u.2.1, prefixLE u.2.2 i1) := by
            intro h; exact hu (by simp only [Prod.mk.injEq] at h; exact h.2.2)
          simp [hne]
    calc
      (∑ x : X, ∑ y : Y, ∑ m : Transcript M, (margM q m).toReal * condXYGiven1 x y m) =
          ∑ m : Transcript M, ∑ x : X, ∑ y : Y, (margM q m).toReal * condXYGiven1 x y m := by
        calc
          _ = ∑ x : X, ∑ m : Transcript M, ∑ y : Y, (margM q m).toReal * condXYGiven1 x y m :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ m : Transcript M, (margM q m).toReal := Finset.sum_le_sum fun m _ => hsum_xy m
      _ = 1 := PMF.sum_toReal _
  -- `G1 ∩ G2 ∩ q.support ⊆ setS`.
  have hS_sub : G1 ∩ G2 ∩ q.support ⊆ setS g₁ g₂ I Mval K := by
    intro ⟨x, y, m⟩ ⟨⟨h1, h2⟩, hmem⟩
    obtain ⟨hp0, ha0, hlog⟩ := hpt x y m hmem
    have hpos := marg_pos_of_mem_support hmem
    have hpm := marg_pos_of_mem_support (hsupp hmem)
    obtain ⟨hg1, hg2, hqp⟩ := hg x y m hmem
    have hc1 : 0 < condXYGivenM q x y m / (margXY p (x, y)).toReal :=
      div_pos (div_pos hpos.1 hpos.2.2.2.2.1) hpm.2.1
    have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
    have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
    have hsplit : Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) +
        I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) +
        (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| ≤ Mval := by
      rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
        ← Real.logb_mul (by positivity) (by positivity),
        ← Real.logb_mul (by positivity) (by positivity)]
      exact hlog
    have hlog1 : -t ≤ Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hc1, le_div_iff₀ hpm.2.1]; exact h1
    have hlog2 : -3 * t ≤ Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hc3, le_div_iff₀ hpm.1]; exact h2
    have hlog4 : 0 ≤ (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| :=
      mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
        (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m))
    have hlog_qp : Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) =
        Real.logb 2 (g₁ x m) + Real.logb 2 (g₂ y m) := by
      rw [hqp, Real.logb_mul hg1.ne' hg2.ne']
    have hceil_lt : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) - 1 < Real.logb 2 (g₁ x m) :=
      int_sub_one_lt_ceil _
    have hceil_ge : Real.logb 2 (g₁ x m) ≤ (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) := Int.le_ceil _
    have hupper : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) ≤ 3 * t := by
      have hI_qp : I * ((Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1) ≤
          Mval + t := by
        have hstep := mul_le_mul_of_nonneg_left
          (show (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1 ≤
            Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) by linarith) hI_pos.le
        linarith
      have hdiv : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1 ≤
          (Mval + t) / I := (le_div_iff₀ hI_pos).mpr (by linarith)
      have hIt : (Mval + t) / I + 1 ≤ 3 * t := by
        rw [div_add_one hI_pos.ne', div_le_iff₀ hI_pos]
        have hMt : Mval + K * I = I * t := by dsimp [t]; field_simp
        nlinarith
      linarith
    have ht_eq : 3 * t = 3 * (Mval + K * I) / I := by dsimp [t]; ring
    change |(Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m)| ≤ 3 * (Mval + K * I) / I
    rw [← ht_eq]
    exact abs_le.mpr ⟨by linarith only [hlog2, hlog_qp, hceil_ge],
      by linarith only [hupper]⟩
  have hqSc : (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal ≤ 2 * (2 : ℝ) ^ (-t) := by
    have hsub : (setS g₁ g₂ I Mval K)ᶜ ∩ q.support ⊆ G1ᶜ ∪ G2ᶜ := by
      intro u ⟨huS, huq⟩; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact huS (hS_sub ⟨hnot, huq⟩)
    refine (q_measure_compl_le_of_inter_support q hsub).trans ?_
    have hunion : (q.toOuterMeasure (G1ᶜ ∪ G2ᶜ)).toReal ≤
        (q.toOuterMeasure G1ᶜ).toReal + (q.toOuterMeasure G2ᶜ).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h1 : u ∈ G1ᶜ <;> by_cases h2 : u ∈ G2ᶜ <;>
        simp [h1, h2, Set.mem_union]
    linarith
  -- `G2 ∩ G3 ∩ q.support ⊆ setRExt`.
  have hR_sub : G2 ∩ G3 ∩ q.support ⊆ setRExt p hr I Mval K := by
    intro ⟨x, y, m⟩ ⟨⟨h2, h3⟩, hmem⟩
    obtain ⟨hp0, ha0, hlog⟩ := hpt x y m hmem
    have hpos := marg_pos_of_mem_support hmem
    have hpm := marg_pos_of_mem_support (hsupp hmem)
    have hm1_eq := hp.margXYPrefixLE_eq_of_mem_support i1 (hsupp hmem)
    have hprod1 : (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal =
        (margXY p (x, y)).toReal * (margM0 p (m 0)).toReal * condMsgGivenX p i1 x m := by
      rw [hm1_eq]; congr 1
      have hsing : (Finset.univ : Finset { i : Fin (r + 1) // 0 < i.val ∧ i.val ≤ i1.val }) =
          {⟨i1, by dsimp [i1]; omega, le_rfl⟩} := by
        ext ⟨j, hj1, hj2⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Fin.ext (by dsimp [i1] at hj2 ⊢; omega)
      rw [hsing, Finset.prod_singleton]; simp [i1]
    have hprod1_m : (margPrefixLE p i1 (prefixLE m i1)).toReal =
        (margM0 p (m 0)).toReal * condMsgGivenPrefix p i1 m := by
      have hm0_pre : (margPrefixLT p i1 (prefixLT m i1)).toReal = (margM0 p (m 0)).toReal := by
        rw [margPrefixLT_eq_map, margM0_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
          tsum_fintype]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : prefixLT m i1 = prefixLT u.2.2 i1 ↔ m 0 = u.2.2 0 := by
          constructor
          · intro h; exact congrFun h ⟨0, by dsimp [i1]; omega⟩
          · intro h; funext j
            have hj : j.1 = 0 := Fin.ext (by
              have hj2 := j.2; dsimp [i1] at hj2; rw [Fin.val_zero]; omega)
            dsimp only [prefixLT_apply]; rw [hj, h]
        by_cases h : m 0 = u.2.2 0 <;> simp [h, hiff]
      have hm0_pos : 0 < (margM0 p (m 0)).toReal := by
        have : (p (x, y, m)).toReal ≤ (margM0 p (m 0)).toReal := by
          rw [margM0_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)
        linarith [hpm.1]
      simp_rw [condMsgGivenPrefix_eq_div]
      rw [hm0_pre, mul_div_cancel₀ _ hm0_pos.ne']
    have hple_pos : 0 < (margPrefixLE p i1 (prefixLE m i1)).toReal := by
      have : (p (x, y, m)).toReal ≤ (margPrefixLE p i1 (prefixLE m i1)).toReal := by
        rw [margPrefixLE_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith [hpm.1]
    have hpx_pos : 0 < condMsgGivenX p i1 x m := by
      by_contra hle; push Not at hle
      have h0 : condMsgGivenX p i1 x m = 0 :=
        le_antisymm hle (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [h0, mul_zero] at hprod1
      have : (p (x, y, m)).toReal ≤ (margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal := by
        rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith [hpm.1]
    have hpm_pos : 0 < condMsgGivenPrefix p i1 m := by
      by_contra hle; push Not at hle
      have h0 : condMsgGivenPrefix p i1 m = 0 :=
        le_antisymm hle (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      rw [h0, mul_zero] at hprod1_m; linarith
    have hm0_pos : 0 < (margM0 p (m 0)).toReal := by
      by_contra hle; push Not at hle
      have h0 : (margM0 p (m 0)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      rw [h0, zero_mul] at hprod1_m; linarith
    have hratio : condMsgGivenX p i1 x m / condMsgGivenPrefix p i1 m =
        (condXYGiven1 x y m / condXYGivenM q x y m) *
          (condXYGivenM q x y m / (margXY p (x, y)).toReal) := by
      have h1 : condXYGiven1 x y m / (margXY p (x, y)).toReal =
          condMsgGivenX p i1 x m / condMsgGivenPrefix p i1 m := by
        dsimp only [condXYGiven1]
        rw [hprod1, hprod1_m]
        have hμ_ne : (margXY p (x, y)).toReal ≠ 0 := hpm.2.1.ne'
        have hm0_ne : (margM0 p (m 0)).toReal ≠ 0 := hm0_pos.ne'
        have hpm_ne : condMsgGivenPrefix p i1 m ≠ 0 := hpm_pos.ne'
        field_simp
      rw [← h1]
      have hq_ne : condXYGivenM q x y m ≠ 0 := (div_pos hpos.1 hpos.2.2.2.2.1).ne'
      field_simp
    have hc1 : 0 < condXYGivenM q x y m / (margXY p (x, y)).toReal :=
      div_pos (div_pos hpos.1 hpos.2.2.2.2.1) hpm.2.1
    have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
    have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
    have hsplit : Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) +
        I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) +
        (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| ≤ Mval := by
      rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
        ← Real.logb_mul (by positivity) (by positivity),
        ← Real.logb_mul (by positivity) (by positivity)]
      exact hlog
    have hlog2 : -3 * t ≤ Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hc3, le_div_iff₀ hpm.1]; exact h2
    have hlog4 : 0 ≤ (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| :=
      mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
        (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m))
    have hcqxy : 0 < condXYGivenM q x y m := div_pos hpos.1 hpos.2.2.2.2.1
    have hc_xy1 : 0 < condXYGiven1 x y m :=
      div_pos (by rw [hprod1]; exact mul_pos (mul_pos hpm.2.1 hm0_pos) hpx_pos)
        (by rw [hprod1_m]; exact mul_pos hm0_pos hpm_pos)
    have hlog_xy1 : Real.logb 2 (condXYGiven1 x y m / condXYGivenM q x y m) ≤ t := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (div_pos hc_xy1 hcqxy), div_le_iff₀ hcqxy]
      have h3' : condXYGiven1 x y m ≤ (2 : ℝ) ^ t * condXYGivenM q x y m := by
        have := mul_le_mul_of_nonneg_left h3
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t).le
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
          Real.rpow_zero, one_mul] at this
        exact this
      linarith only [h3']
    have hlog_r : Real.logb 2 (condMsgGivenX p i1 x m / condMsgGivenPrefix p i1 m) ≤
        5 * (Mval + K * I) := by
      rw [hratio, Real.logb_mul (div_pos hc_xy1 hcqxy).ne' hc1.ne']
      have hIt_eq : I * t = Mval + K * I := by dsimp [t]; field_simp
      have ht_nn : 0 ≤ t :=
        div_nonneg (add_nonneg hM_nn (mul_nonneg (by linarith only [hK]) hI_pos.le)) hI_pos.le
      have ht_le : t ≤ Mval + K * I := by nlinarith only [hIt_eq, hI, ht_nn]
      have hI3t : -3 * (Mval + K * I) ≤
          I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
        have := mul_le_mul_of_nonneg_left hlog2 hI_pos.le
        nlinarith only [this, hIt_eq]
      have hKI_nn : 0 ≤ K * I := by nlinarith only [hK, hI_pos]
      linarith only [hsplit, hlog4, hlog_xy1, ht_le, hI3t, hKI_nn, hM_nn]
    simp only [mem_setRExt]
    rw [← div_le_iff₀ hpm_pos,
      ← Real.logb_le_iff_le_rpow (by norm_num) (div_pos hpx_pos hpm_pos)]
    exact hlog_r
  refine ⟨hqSc.trans (by
    have hneg : -(Mval + K * I) / I = -t := by dsimp [t]; ring
    rw [hneg]
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
    linarith only [h2t_pos]), ?_⟩
  have hqS_ge : (1 / 2 : ℝ) ≤ (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal := by
    have hcompl := q_measure_add_compl q (setS g₁ g₂ I Mval K)
    linarith only [hcompl, hqSc, h2t_le]
  have hnum : (q.toOuterMeasure ((setRExt p hr I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
      2 * (2 : ℝ) ^ (-t) := by
    have hsub : (setRExt p hr I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K ∩ q.support ⊆ G2ᶜ ∪ G3ᶜ := by
      intro u ⟨⟨huR, _⟩, huq⟩; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact huR (hR_sub ⟨hnot, huq⟩)
    refine (q_measure_le_of_inter_support q hsub).trans ?_
    have hunion : (q.toOuterMeasure (G2ᶜ ∪ G3ᶜ)).toReal ≤
        (q.toOuterMeasure G2ᶜ).toReal + (q.toOuterMeasure G3ᶜ).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h1 : u ∈ G2ᶜ <;> by_cases h2 : u ∈ G3ᶜ <;>
        simp [h1, h2, Set.mem_union]
    linarith
  have hdiv := div_le_div₀ (by positivity) hnum (by linarith) hqS_ge
  have hneg : -(Mval + K * I) / I = -t := by dsimp [t]; ring
  rw [hneg]
  linarith

/-! ### Claim `claim:R-bound-for-Braverman` (`consequences.tex:237-274`) -/

/-- **Claim (`claim:R-bound-for-Braverman`, `consequences.tex:237-274`)**:
For any finite message type `M`, `I ≥ 1`, `K ≥ 3`, and `marginalInfoDist I q p f ≤ Mval`
(with `q/p = g₁ * g₂`), we have
`q(T_K^c | S_K) ≤ 6 * 2^(-(Mval + K*I)/I)`. -/
theorem claim_R_bound_for_Braverman {M : Type*} [Finite M]
    {p q : PMF (X × Y × M)}
    {g₁ : X → M → ℝ} {g₂ : Y → M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 3 ≤ K)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (q.toOuterMeasure ((setTBraverman p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal /
      (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal ≤
        6 * (2 : ℝ) ^ (-(Mval + K * I) / I) := by
  classical
  have := Fintype.ofFinite M
  have hM_nn : 0 ≤ Mval := marginalInfoDist_nonneg (by linarith) hM
  have hI_pos : 0 < I := by linarith
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  let t : ℝ := (Mval + K * I) / I
  have ht_ge3 : 3 ≤ t := by dsimp [t]; rw [le_div_iff₀ hI_pos]; nlinarith
  have h2t_le : (2 : ℝ) ^ (-t) ≤ 1 / 8 := by
    have h1 : (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    exact h1.trans_eq h2
  let condXGivenYMP : X → Y → M → ℝ := fun x y m => (p (x, y, m)).toReal / (margYM p (y, m)).toReal
  let condYGivenXMP : X → Y → M → ℝ := fun x y m => (p (x, y, m)).toReal / (margXM p (x, m)).toReal
  let G1 : Set (X × Y × M) :=
    { u | (1 / 4 : ℝ) * (2 : ℝ) ^ (-t) * condXGivenYMP u.1 u.2.1 u.2.2 ≤
      condXGivenYM q u.1 u.2.1 u.2.2 }
  let G1' : Set (X × Y × M) :=
    { u | (1 / 4 : ℝ) * (2 : ℝ) ^ (-t) * condYGivenXMP u.1 u.2.1 u.2.2 ≤
      condYGivenXM q u.1 u.2.1 u.2.2 }
  let G2 : Set (X × Y × M) :=
    { u | (2 : ℝ) ^ (-t) * condXGivenY (margXY p) u.1 u.2.1 ≤ condXGivenYM q u.1 u.2.1 u.2.2 }
  let G3 : Set (X × Y × M) :=
    { u | (2 : ℝ) ^ (-t) * condYGivenX (margXY p) u.1 u.2.1 ≤ condYGivenXM q u.1 u.2.1 u.2.2 }
  let G0 : Set (X × Y × M) := { u | (2 : ℝ) ^ (-3 * t) * (p u).toReal ≤ (q u).toReal }
  -- Bound `q(G1^c) ≤ (1/4)*2^(-t)`, `q(G1'^c) ≤ (1/4)*2^(-t)`, `q(G2^c) ≤ 2^(-t)`, `q(G3^c) ≤
  -- 2^(-t)`.
  have hG1c : (q.toOuterMeasure G1ᶜ).toReal ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-t) := by
    have hsub : G1ᶜ ∩ q.support ⊆ { u | (q u).toReal < ((1 / 4 : ℝ) * (2 : ℝ) ^ (-t)) *
        ((margYM q (u.2.1, u.2.2)).toReal * condXGivenYMP u.1 u.2.1 u.2.2) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩
      simp only [G1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
      have hym_pos : 0 < (margYM q (y, m)).toReal := (marg_pos_of_mem_support huq).2.2.2.2.2.2
      simp_rw [condXGivenYM_eq_div] at hmem
      have := (div_lt_iff₀ hym_pos).mp hmem; linarith
    have hsame : (q.toOuterMeasure G1ᶜ).toReal = (q.toOuterMeasure (G1ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)
    refine hmono.trans (q_measure_lt_of_ratio q _ (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ?_ (by positivity))
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_x : ∀ y m, (∑ x : X, (margYM q (y, m)).toReal * condXGivenYMP x y m) ≤
        (margYM q (y, m)).toReal := by
      intro y m
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hden : (margYM p (y, m)).toReal = 0
      · simp [condXGivenYMP, hden]
      · dsimp only [condXGivenYMP]
        rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden))]
        rw [margYM_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single y]
        · rw [Finset.sum_comm, Finset.sum_eq_single m]
          · exact le_of_eq (Finset.sum_congr rfl fun x _ => by simp)
          · intro m' _ hm'; exact Finset.sum_eq_zero fun x _ => by simp [hm'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y' _ hy'; exact Finset.sum_eq_zero fun m' _ =>
            Finset.sum_eq_zero fun x _ => by simp [hy'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    calc
      (∑ x : X, ∑ y : Y, ∑ m : M, (margYM q (y, m)).toReal * condXGivenYMP x y m) =
          ∑ y : Y, ∑ m : M, ∑ x : X, (margYM q (y, m)).toReal * condXGivenYMP x y m := by
        calc
          _ = ∑ x : X, ∑ m : M, ∑ y : Y, (margYM q (y, m)).toReal * condXGivenYMP x y m :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ m : M, ∑ x : X, ∑ y : Y, (margYM q (y, m)).toReal * condXGivenYMP x y m :=
            Finset.sum_comm
          _ = ∑ m : M, ∑ y : Y, ∑ x : X, (margYM q (y, m)).toReal * condXGivenYMP x y m :=
            Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ y : Y, ∑ m : M, (margYM q (y, m)).toReal :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => hsum_x y m
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  have hG1'c : (q.toOuterMeasure G1'ᶜ).toReal ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-t) := by
    have hsub : G1'ᶜ ∩ q.support ⊆ { u | (q u).toReal < ((1 / 4 : ℝ) * (2 : ℝ) ^ (-t)) *
        ((margXM q (u.1, u.2.2)).toReal * condYGivenXMP u.1 u.2.1 u.2.2) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩
      simp only [G1', Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
      have hxm_pos : 0 < (margXM q (x, m)).toReal := (marg_pos_of_mem_support huq).2.2.2.2.2.1
      simp_rw [condYGivenXM_eq_div] at hmem
      have := (div_lt_iff₀ hxm_pos).mp hmem; linarith
    have hsame : (q.toOuterMeasure G1'ᶜ).toReal = (q.toOuterMeasure (G1'ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)
    refine hmono.trans (q_measure_lt_of_ratio q _ (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ?_ (by positivity))
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_y : ∀ x m, (∑ y : Y, (margXM q (x, m)).toReal * condYGivenXMP x y m) ≤
        (margXM q (x, m)).toReal := by
      intro x m
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hden : (margXM p (x, m)).toReal = 0
      · simp [condYGivenXMP, hden]
      · dsimp only [condYGivenXMP]
        rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden))]
        rw [margXM_eq_map, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_comm, Finset.sum_eq_single m]
          · exact le_of_eq (Finset.sum_congr rfl fun y _ => by simp)
          · intro m' _ hm'; exact Finset.sum_eq_zero fun y _ => by simp [hm'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'; exact Finset.sum_eq_zero fun y _ =>
            Finset.sum_eq_zero fun m' _ => by simp [hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    calc
      (∑ x : X, ∑ y : Y, ∑ m : M, (margXM q (x, m)).toReal * condYGivenXMP x y m) =
          ∑ x : X, ∑ m : M, ∑ y : Y, (margXM q (x, m)).toReal * condYGivenXMP x y m :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ∑ x : X, ∑ m : M, (margXM q (x, m)).toReal :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ => hsum_y x m
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  have hG2c : (q.toOuterMeasure G2ᶜ).toReal ≤ (2 : ℝ) ^ (-t) :=
    q_measure_condXGivenYM_compl_le p q (by positivity)
  have hG3c : (q.toOuterMeasure G3ᶜ).toReal ≤ (2 : ℝ) ^ (-t) :=
    q_measure_condYGivenXM_compl_le p q (by positivity)
  have hG0c : (q.toOuterMeasure G0ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G0ᶜ ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-3 * t) * (p u).toReal } := by
      intro u hu; simp only [G0, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hu ⊢; exact hu
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)
    refine (hmono.trans (q_measure_lt_of_ratio q (fun u => (p u).toReal)
      (fun _ => ENNReal.toReal_nonneg) (le_of_eq (PMF.sum_toReal p)) (by positivity))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- `q(S_K) ≥ 5/8` because `G2 ∩ G3 ∩ G0 ∩ q.support ⊆ setS`.
  have hqS_ge : (5 / 8 : ℝ) ≤ (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal := by
    have hS_sub : G2 ∩ G3 ∩ G0 ∩ q.support ⊆ setS g₁ g₂ I Mval K :=
      fun ⟨_, _, _⟩ ⟨⟨⟨h2, h3⟩, h0⟩, hmem⟩ => setS_mem_of_bounds hg hI hK hM hmem h2 h3 h0
    have hqSc : (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal ≤ 3 * (2 : ℝ) ^ (-t) := by
      have hsub : (setS g₁ g₂ I Mval K)ᶜ ∩ q.support ⊆ G2ᶜ ∪ G3ᶜ ∪ G0ᶜ := by
        intro u ⟨huS, huq⟩; by_contra hnot
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
        exact huS (hS_sub ⟨⟨hnot.1, hnot.2⟩, huq⟩)
      have hle :=
        (q_measure_compl_le_of_inter_support q hsub).trans (q_measure_union3_le q G2ᶜ G3ᶜ G0ᶜ)
      linarith
    have hcompl := q_measure_add_compl q (setS g₁ g₂ I Mval K)
    linarith only [hcompl, hqSc, h2t_le]
  -- Show `G1 ∩ G1' ∩ G2 ∩ G3 ∩ setS ∩ q.support ⊆ setTBraverman`.
  have hT_sub : G1 ∩ G1' ∩ G2 ∩ G3 ∩ setS g₁ g₂ I Mval K ∩ q.support ⊆
      setTBraverman p I Mval K := by
    intro ⟨x, y, m⟩ ⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, hS⟩, hmem⟩
    obtain ⟨_, ha0, hlog⟩ := hpt x y m hmem
    have hpos := marg_pos_of_mem_support hmem
    have hpm := marg_pos_of_mem_support (hsupp hmem)
    have hS_bounds := prop_S_ub_lb (hg x y m hmem) hS
    obtain ⟨hmy, hmx, hcxy, hcyx⟩ := marg_condXY_pos (hsupp hmem)
    have hcqxy : 0 < condXGivenYM q x y m := div_pos hpos.1 hpos.2.2.2.2.2.2
    have hcqyx : 0 < condYGivenXM q x y m := div_pos hpos.1 hpos.2.2.2.2.2.1
    have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y := div_pos hcqxy hcxy
    have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y := div_pos hcqyx hcyx
    have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
    have hsplit := marginalInfoDist_logb_split hmem (hsupp hmem) ha0 hlog
    have hlog1 : -t ≤ Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hc1, le_div_iff₀ hcxy]
      exact h2
    have hlog2 : -t ≤ Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hc2, le_div_iff₀ hcyx]
      exact h3
    have hlog4 : 0 ≤ (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| :=
      mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
        (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m))
    have hlogI : -3 * (Mval + K * I) - I ≤
        I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
      have := mul_le_mul_of_nonneg_left hS_bounds.1 hI_pos.le
      have hIt : I * (-(3 * (Mval + K * I) / I) - 1) = -3 * (Mval + K * I) - I := by field_simp
      linarith
    have hpm_y : 0 < (margYM p (y, m)).toReal / (margY p y).toReal :=
      div_pos hpm.2.2.2.2.2.2 hpm.2.2.2.1
    have hpm_x : 0 < (margXM p (x, m)).toReal / (margX p x).toReal :=
      div_pos hpm.2.2.2.2.2.1 hpm.2.2.1
    have hpm_xy : 0 < (p (x, y, m)).toReal / (margXY p (x, y)).toReal := div_pos hpm.1 hpm.2.1
    -- `p(m|xy) / p(m|y) = p(x|ym) / p(x|y)`
    have hby_y : ((p (x, y, m)).toReal / (margXY p (x, y)).toReal) /
        ((margYM p (y, m)).toReal / (margY p y).toReal) =
        (condXGivenYMP x y m / condXGivenYM q x y m) *
          (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by
      dsimp only [condXGivenYMP, condXGivenYM_eq_div, condXGivenY_eq_div]
      rw [hmy]
      have h1 : (margXY p (x, y)).toReal ≠ 0 := hpm.2.1.ne'
      have h2' : (margYM p (y, m)).toReal ≠ 0 := hpm.2.2.2.2.2.2.ne'
      have h3' : (margY p y).toReal ≠ 0 := hpm.2.2.2.1.ne'
      have h4' : (q (x, y, m)).toReal ≠ 0 := hpos.1.ne'
      have h5' : (margYM q (y, m)).toReal ≠ 0 := hpos.2.2.2.2.2.2.ne'
      field_simp
    -- `p(m|xy) / p(m|x) = p(y|xm) / p(y|x)`
    have hby_x : ((p (x, y, m)).toReal / (margXY p (x, y)).toReal) /
        ((margXM p (x, m)).toReal / (margX p x).toReal) =
        (condYGivenXMP x y m / condYGivenXM q x y m) *
          (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by
      dsimp only [condYGivenXMP, condYGivenXM_eq_div, condYGivenX_eq_div]
      rw [hmx]
      have h1 : (margXY p (x, y)).toReal ≠ 0 := hpm.2.1.ne'
      have h2' : (margXM p (x, m)).toReal ≠ 0 := hpm.2.2.2.2.2.1.ne'
      have h3' : (margX p x).toReal ≠ 0 := hpm.2.2.1.ne'
      have h4' : (q (x, y, m)).toReal ≠ 0 := hpos.1.ne'
      have h5' : (margXM q (x, m)).toReal ≠ 0 := hpos.2.2.2.2.2.1.ne'
      field_simp
    have hlog_g1 : Real.logb 2 (condXGivenYMP x y m / condXGivenYM q x y m) ≤ t + 2 := by
      have hc_g1 : 0 < condXGivenYMP x y m / condXGivenYM q x y m :=
        div_pos (div_pos hpm.1 hpm.2.2.2.2.2.2) hcqxy
      have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
      rw [Real.logb_le_iff_le_rpow (by norm_num) hc_g1, div_le_iff₀ hcqxy]
      have h4_eq : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by
        rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
      rw [h4_eq]
      have hmul_le := mul_le_mul_of_nonneg_left h1 (mul_pos (by norm_num : (0 : ℝ) < 4) h2t_pos).le
      have hcancel : 4 * (2 : ℝ) ^ t * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-t) * condXGivenYMP x y m) =
          condXGivenYMP x y m := by
        have hmul : (2 : ℝ) ^ t * (2 : ℝ) ^ (-t) = 1 := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        calc
          4 * (2 : ℝ) ^ t * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-t) * condXGivenYMP x y m) =
              ((2 : ℝ) ^ t * (2 : ℝ) ^ (-t)) * condXGivenYMP x y m := by ring
          _ = condXGivenYMP x y m := by rw [hmul, one_mul]
      linarith only [hmul_le, hcancel]
    have hlog_g1' : Real.logb 2 (condYGivenXMP x y m / condYGivenXM q x y m) ≤ t + 2 := by
      have hc_g1' : 0 < condYGivenXMP x y m / condYGivenXM q x y m :=
        div_pos (div_pos hpm.1 hpm.2.2.2.2.2.1) hcqyx
      have h2t_pos : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
      rw [Real.logb_le_iff_le_rpow (by norm_num) hc_g1', div_le_iff₀ hcqyx]
      have h4_eq : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
      rw [h4_eq]
      have hmul_le := mul_le_mul_of_nonneg_left h1' (mul_pos (by norm_num : (0 : ℝ) < 4) h2t_pos).le
      have hcancel : 4 * (2 : ℝ) ^ t * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-t) * condYGivenXMP x y m) =
          condYGivenXMP x y m := by
        have hmul : (2 : ℝ) ^ t * (2 : ℝ) ^ (-t) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
        calc
          4 * (2 : ℝ) ^ t * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-t) * condYGivenXMP x y m) =
              ((2 : ℝ) ^ t * (2 : ℝ) ^ (-t)) * condYGivenXMP x y m := by ring
          _ = condYGivenXMP x y m := by rw [hmul, one_mul]
      linarith only [hmul_le, hcancel]
    have hkey_arith : Mval + 2 * t + 3 * (Mval + K * I) + I + 2 ≤ 6 * (Mval + K * I) := by
      have hIt : I * t = Mval + K * I := by dsimp [t]; field_simp
      have h2t : 2 * t ≤ 2 * (Mval / I) + 2 * K := by dsimp [t]; field_simp; ring_nf; rfl
      have hM_div : Mval / I ≤ Mval := div_le_self hM_nn hI
      have hKI : 2 * K + 2 + I ≤ 3 * (K * I) := by nlinarith only [hI, hK]
      linarith only [h2t, hM_div, hKI]
    have hbound_y : (p (x, y, m)).toReal / (margXY p (x, y)).toReal ≤
        (2 : ℝ) ^ (6 * (Mval + K * I)) * ((margYM p (y, m)).toReal / (margY p y).toReal) := by
      rw [← div_le_iff₀ hpm_y,
        ← Real.logb_le_iff_le_rpow (by norm_num) (div_pos hpm_xy hpm_y), hby_y,
        Real.logb_mul (div_pos (div_pos hpm.1 hpm.2.2.2.2.2.2) hcqxy).ne' hc1.ne']
      linarith only [hsplit, hlog2, hlog4, hlogI, hlog_g1, hkey_arith]
    have hbound_x : (p (x, y, m)).toReal / (margXY p (x, y)).toReal ≤
        (2 : ℝ) ^ (6 * (Mval + K * I)) * ((margXM p (x, m)).toReal / (margX p x).toReal) := by
      rw [← div_le_iff₀ hpm_x,
        ← Real.logb_le_iff_le_rpow (by norm_num) (div_pos hpm_xy hpm_x), hby_x,
        Real.logb_mul (div_pos (div_pos hpm.1 hpm.2.2.2.2.2.1) hcqyx).ne' hc2.ne']
      linarith only [hsplit, hlog1, hlog4, hlogI, hlog_g1', hkey_arith]
    simp only [mem_setTBraverman, mul_min_of_nonneg _ _ (show 0 ≤
      (2 : ℝ) ^ (6 * (Mval + K * I)) by positivity)]
    exact le_min hbound_x hbound_y
  have hnum : (q.toOuterMeasure ((setTBraverman p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
      (5 / 2 : ℝ) * (2 : ℝ) ^ (-t) := by
    have hsub : (setTBraverman p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K ∩ q.support ⊆
        G1ᶜ ∪ G1'ᶜ ∪ G2ᶜ ∪ G3ᶜ := by
      intro u ⟨⟨huT, huS⟩, huq⟩; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact huT (hT_sub ⟨⟨⟨⟨⟨hnot.1.1.1, hnot.1.1.2⟩, hnot.1.2⟩, hnot.2⟩, huS⟩, huq⟩)
    refine (q_measure_le_of_inter_support q hsub).trans ?_
    have hunion : (q.toOuterMeasure (G1ᶜ ∪ G1'ᶜ ∪ G2ᶜ ∪ G3ᶜ)).toReal ≤
        (q.toOuterMeasure G1ᶜ).toReal + (q.toOuterMeasure G1'ᶜ).toReal +
          (q.toOuterMeasure G2ᶜ).toReal + (q.toOuterMeasure G3ᶜ).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        PMF.toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h1 : u ∈ G1ᶜ <;> by_cases h2 : u ∈ G1'ᶜ <;>
        by_cases h3 : u ∈ G2ᶜ <;> by_cases h4 : u ∈ G3ᶜ <;>
        simp [h1, h2, h3, h4, Set.mem_union]; linarith [ENNReal.toReal_nonneg (a := q u)]
    linarith
  have h2t_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-t) := (Real.rpow_pos_of_pos (by norm_num) (-t)).le
  have hdiv := div_le_div₀ (by linarith only [h2t_nn]) hnum (by norm_num) hqS_ge
  have hneg : -(Mval + K * I) / I = -t := by dsimp [t]; ring
  rw [hneg]
  linarith only [hdiv, h2t_nn]

end Consequences

end Papers.arxiv_2312_03076
