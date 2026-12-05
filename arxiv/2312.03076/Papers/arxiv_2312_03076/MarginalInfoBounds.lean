module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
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
# Basic Marginal Information Bounds and Consequence Sets

Basic non-negativity of marginal and external marginal information, the $g_1 \cdot g_2$
factorization (`eq:g1g2`), the sets $S_K, R_K, R_K^{\mathrm{ext}}, T_K$, and Proposition
`eq:S-ub-lb` (`consequences.tex:1-29`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section MarginalInfoBounds

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Helper inequalities for `marginalInfoDist` and `extMarginalInfoDist` -/

/-- Unpacking a real upper bound on `marginalInfoDist` into a pointwise `Real.logb 2` inequality
on the support of `q` (also implying `q.support ⊆ p.support` and `condAdv q f m ≠ 0`). -/
theorem marginalInfoDist_le_iff {M : Type*} {I Mval : ℝ}
    {q p : PMF (X × Y × M)} {f : X → Y → Bool} :
    marginalInfoDist I q p f ≤ (Mval : EReal) ↔
      ∀ x y m, (x, y, m) ∈ q.support →
        (p (x, y, m)).toReal ≠ 0 ∧ condAdv q f m ≠ 0 ∧
        Real.logb 2
          ((condXGivenYM q x y m / condXGivenY (margXY p) x y) *
           (condYGivenXM q x y m / condYGivenX (margXY p) x y) *
           ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
           |condAdv q f m| ^ (-12 * I / deltaConst)) ≤ Mval := by
  simp_rw [marginalInfoDist_eq_iSup]
  simp only [iSup_le_iff]
  constructor
  · intro h x y m hmem
    have ht := h (x, y, m) hmem
    simp_rw [marginalInfoTerm_eq_ite] at ht
    by_cases hbad : (p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0
    · simp only [hbad, ↓reduceIte] at ht
      exact absurd ht (not_le.mpr (EReal.coe_lt_top Mval))
    · simp only [hbad, ↓reduceIte, EReal.coe_le_coe_iff] at ht
      push Not at hbad
      exact ⟨hbad.1, hbad.2, ht⟩
  · intro h ⟨x, y, m⟩ hmem
    obtain ⟨hp0, ha0, hlog⟩ := h x y m hmem
    simp_rw [marginalInfoTerm_eq_ite]
    have hbad : ¬((p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0) := by
      push Not; exact ⟨hp0, ha0⟩
    simp only [hbad, ↓reduceIte, EReal.coe_le_coe_iff]
    exact hlog

/-- Unpacking a real upper bound on `extMarginalInfoDist` into a pointwise `Real.logb 2`
inequality on the support of `q`. -/
theorem extMarginalInfoDist_le_iff {M : Type*} {I Mval : ℝ}
    {q p : PMF (X × Y × M)} {f : X → Y → Bool} :
    extMarginalInfoDist I q p f ≤ (Mval : EReal) ↔
      ∀ x y m, (x, y, m) ∈ q.support →
        (p (x, y, m)).toReal ≠ 0 ∧ condAdv q f m ≠ 0 ∧
        Real.logb 2
          ((condXYGivenM q x y m / (margXY p (x, y)).toReal) *
           ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
           |condAdv q f m| ^ (-12 * I / deltaConst)) ≤ Mval := by
  simp_rw [extMarginalInfoDist_eq_iSup]
  simp only [iSup_le_iff]
  constructor
  · intro h x y m hmem
    have ht := h (x, y, m) hmem
    simp_rw [extMarginalInfoTerm_eq_ite] at ht
    by_cases hbad : (p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0
    · simp only [hbad, ↓reduceIte] at ht
      exact absurd ht (not_le.mpr (EReal.coe_lt_top Mval))
    · simp only [hbad, ↓reduceIte, EReal.coe_le_coe_iff] at ht
      push Not at hbad
      exact ⟨hbad.1, hbad.2, ht⟩
  · intro h ⟨x, y, m⟩ hmem
    obtain ⟨hp0, ha0, hlog⟩ := h x y m hmem
    simp_rw [extMarginalInfoTerm_eq_ite]
    have hbad : ¬((p (x, y, m)).toReal = 0 ∨ condAdv q f m = 0) := by
      push Not; exact ⟨hp0, ha0⟩
    simp only [hbad, ↓reduceIte, EReal.coe_le_coe_iff]
    exact hlog

omit [Fintype X] [Fintype Y] in
/-- Positivity of marginals on `q.support` and `p.support`. -/
theorem marg_pos_of_mem_support {M : Type*}
    {q : PMF (X × Y × M)} {x : X} {y : Y} {m : M} (h : (x, y, m) ∈ q.support) :
    0 < (q (x, y, m)).toReal ∧ 0 < (margXY q (x, y)).toReal ∧
    0 < (margX q x).toReal ∧ 0 < (margY q y).toReal ∧ 0 < (margM q m).toReal ∧
    0 < (margXM q (x, m)).toReal ∧ 0 < (margYM q (y, m)).toReal := by
  have hq : 0 < (q (x, y, m)).toReal := (pmf_toReal_pos_iff q (x, y, m)).mpr h
  exact ⟨hq,
    lt_of_lt_of_le hq (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply q (fun t => (t.1, t.2.1)) (x, y, m))),
    lt_of_lt_of_le hq (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply q Prod.fst (x, y, m))),
    lt_of_lt_of_le hq (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply q (fun t => t.2.1) (x, y, m))),
    lt_of_lt_of_le hq (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply q (fun t => t.2.2) (x, y, m))),
    lt_of_lt_of_le hq (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply q (fun t => (t.1, t.2.2)) (x, y, m))),
    lt_of_lt_of_le hq (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply q (fun t => (t.2.1, t.2.2)) (x, y, m)))⟩

/-- Helper: `∑_{x,y,m} q(x,y,m) * log₂(q(x|ym) / p(x|y)) ≥ 0` (by Gibbs' inequality on `q(·|ym)`).
-/
theorem sum_q_logb_condXGivenYM_nonneg {M : Type*} [Fintype M]
    {q p : PMF (X × Y × M)} (hsupp : q.support ⊆ p.support) :
    0 ≤ ∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1) := by
  classical
  -- Group by `(y, m)` and apply `klDivBits_nonneg` on each `(y, m)` in the support of `margYM q`.
  have hrew : (∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1)) =
      ∑ ym : Y × M, (margYM q ym).toReal *
        ∑ x : X, condXGivenYM q x ym.1 ym.2 *
          Real.logb 2 (condXGivenYM q x ym.1 ym.2 / condXGivenY (margXY p) x ym.1) := by
    have hlhs : (∑ t : X × Y × M, (q t).toReal *
        Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1)) =
        ∑ x : X, ∑ y : Y, ∑ m : M, (q (x, y, m)).toReal *
          Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hlhs, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hym : (margYM q (y, m)).toReal = 0
    · have hq0 : (q (x, y, m)).toReal = 0 := by
        by_contra hne
        have hmem : (x, y, m) ∈ q.support :=
          (pmf_toReal_pos_iff q _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
        linarith [(marg_pos_of_mem_support hmem).2.2.2.2.2.2]
      simp [hym, hq0]
    · simp_rw [condXGivenYM_eq_div]
      have hmul : (margYM q (y, m)).toReal * ((q (x, y, m)).toReal / (margYM q (y, m)).toReal) =
          (q (x, y, m)).toReal := mul_div_cancel₀ _ hym
      rw [← mul_assoc, hmul]
  rw [hrew]
  refine Finset.sum_nonneg fun ym _ => ?_
  by_cases hym : (margYM q ym).toReal = 0
  · simp [hym]
  · refine mul_nonneg ENNReal.toReal_nonneg ?_
    -- Construct PMF `a(x) = q(x | y, m)` and `b(x) = p(x | y)`.
    have hym_pos : 0 < (margYM q ym).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hym)
    have hex_x : ∃ x : X, (x, ym.1, ym.2) ∈ q.support := by
      by_contra hall; push Not at hall
      have : (margYM q ym).toReal = 0 := by
        rw [margYM_apply_toReal]
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0 : q (x, ym.1, ym.2) = 0 := (q.apply_eq_zero_iff _).mpr (hall x)
        simp [h0]
      linarith
    obtain ⟨x₀, hx₀⟩ := hex_x
    have hy_pos : 0 < ((margXY p).map Prod.snd ym.1).toReal := by
      have hp0 := hsupp hx₀
      have h1 : 0 < (margXY p (x₀, ym.1)).toReal := (marg_pos_of_mem_support hp0).2.1
      have h2 : (margXY p (x₀, ym.1)).toReal ≤ ((margXY p).map Prod.snd ym.1).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.le_map_apply _ Prod.snd (x₀, ym.1))
      exact lt_of_lt_of_le h1 h2
    have ha_sum : ∑ x : X, ENNReal.ofReal (condXGivenYM q x ym.1 ym.2) = 1 := by
      have hreal : ∑ x : X, condXGivenYM q x ym.1 ym.2 = 1 := by
        simp_rw [condXGivenYM_eq_div]
        rw [← Finset.sum_div, div_eq_one_iff_eq hym, margYM_apply_toReal]
      calc
        ∑ x : X, ENNReal.ofReal (condXGivenYM q x ym.1 ym.2)
          = ENNReal.ofReal (∑ x : X, condXGivenYM q x ym.1 ym.2) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
              div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
        _ = 1 := by rw [hreal, ENNReal.ofReal_one]
    have hb_sum : ∑ x : X, ENNReal.ofReal (condXGivenY (margXY p) x ym.1) = 1 := by
      have hreal : ∑ x : X, condXGivenY (margXY p) x ym.1 = 1 := by
        simp_rw [condXGivenY_eq_div]
        rw [← Finset.sum_div, div_eq_one_iff_eq hy_pos.ne']
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ym.1]
        · refine Finset.sum_congr rfl fun x _ => by simp
        · intro y _ hy; exact Finset.sum_eq_zero fun x _ => by simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc
        ∑ x : X, ENNReal.ofReal (condXGivenY (margXY p) x ym.1)
          = ENNReal.ofReal (∑ x : X, condXGivenY (margXY p) x ym.1) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
              div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
        _ = 1 := by rw [hreal, ENNReal.ofReal_one]
    let a : PMF X := PMF.ofFintype (fun x => ENNReal.ofReal (condXGivenYM q x ym.1 ym.2)) ha_sum
    let b : PMF X := PMF.ofFintype (fun x => ENNReal.ofReal (condXGivenY (margXY p) x ym.1)) hb_sum
    have ha_toReal : ∀ x, (a x).toReal = condXGivenYM q x ym.1 ym.2 := fun x =>
      ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hb_toReal : ∀ x, (b x).toReal = condXGivenY (margXY p) x ym.1 := fun x =>
      ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hkl : 0 ≤ klDivBits a b := by
      refine klDivBits_nonneg fun x hx => ?_
      have hax : 0 < (a x).toReal := (pmf_toReal_pos_iff a x).mpr hx
      rw [ha_toReal] at hax
      have hqx : 0 < (q (x, ym.1, ym.2)).toReal := by
        simp_rw [condXGivenYM_eq_div] at hax
        exact ((div_pos_iff.mp hax).resolve_right fun ⟨_, hneg⟩ =>
          not_lt_of_ge ENNReal.toReal_nonneg hneg).1
      have hpx : (x, ym.1, ym.2) ∈ p.support := hsupp ((pmf_toReal_pos_iff q _).mp hqx)
      have hpx_pos : 0 < (margXY p (x, ym.1)).toReal := (marg_pos_of_mem_support hpx).2.1
      rw [← pmf_toReal_pos_iff, hb_toReal]
      exact div_pos hpx_pos hy_pos
    simpa [klDivBits_eq_sum, ha_toReal, hb_toReal] using hkl

/-- Helper: `∑_{x,y,m} q(x,y,m) * log₂(q(y|xm) / p(y|x)) ≥ 0`. -/
theorem sum_q_logb_condYGivenXM_nonneg {M : Type*} [Fintype M]
    {q p : PMF (X × Y × M)} (hsupp : q.support ⊆ p.support) :
    0 ≤ ∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1) := by
  classical
  -- Symmetric to `sum_q_logb_condXGivenYM_nonneg`: swap `X` and `Y`.
  let q' : PMF (Y × X × M) := q.map fun t => (t.2.1, t.1, t.2.2)
  let p' : PMF (Y × X × M) := p.map fun t => (t.2.1, t.1, t.2.2)
  have hsupp' : q'.support ⊆ p'.support := by
    intro t ht
    rw [PMF.mem_support_map_iff] at ht ⊢
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨s, hsupp hs, rfl⟩
  have hnn := sum_q_logb_condXGivenYM_nonneg hsupp'
  -- Relate the two sums via the equivalence `(x, y, m) ↦ (y, x, m)`.
  let e : X × Y × M ≃ Y × X × M :=
    { toFun := fun t => (t.2.1, t.1, t.2.2)
      invFun := fun t => (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hmap_eq : ∀ t : X × Y × M, q' (e t) = q t := fun t => by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
    · simp [e]
    · intro s _ hs
      have hne : e t ≠ e s := fun h => hs (e.injective h.symm)
      exact ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ t) h
  have hmarg_xm : ∀ x m, margYM q' (x, m) = margXM q (x, m) := fun x m => by
    rw [margYM_eq_map, margXM_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
      ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hmap_eq t]; simp [e]
  have hmarg_x : ∀ x, ((margXY p').map Prod.snd) x = ((margXY p).map Prod.fst) x := fun x => by
    simp only [margXY_eq_map, PMF.map_comp, Function.comp_def]
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hp_eq : p' (e t) = p t := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
      · simp [e]
      · intro s _ hs
        have hne : e t ≠ e s := fun h => hs (e.injective h.symm)
        exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [hp_eq]; simp [e]
  have hmarg_xy : ∀ x y, margXY p' (y, x) = margXY p (x, y) := fun x y => by
    rw [margXY_eq_map, margXY_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hp_eq : p' (e t) = p t := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
      · simp [e]
      · intro s _ hs
        have hne : e t ≠ e s := fun h => hs (e.injective h.symm)
        exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [hp_eq]
    simp [e, Prod.mk.injEq, and_comm]
  rw [← Equiv.sum_comp e] at hnn
  refine hnn.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  have hc1 : condXGivenYM q' (e t).1 (e t).2.1 (e t).2.2 = condYGivenXM q t.1 t.2.1 t.2.2 := by
    simp_rw [condXGivenYM_eq_div, condYGivenXM_eq_div]
    rw [hmap_eq t, show (e t).2.1 = t.1 from rfl, show (e t).2.2 = t.2.2 from rfl, hmarg_xm]
  have hc2 : condXGivenY (margXY p') (e t).1 (e t).2.1 = condYGivenX (margXY p) t.1 t.2.1 := by
    simp_rw [condXGivenY_eq_div, condYGivenX_eq_div]
    rw [show (e t).1 = t.2.1 from rfl, show (e t).2.1 = t.1 from rfl, hmarg_xy, hmarg_x]
  rw [hmap_eq t, hc1, hc2]

/-- Helper: `∑_{x,y,m} q(x,y,m) * log₂(q(xy|m) / p(xy)) ≥ 0`. -/
theorem sum_q_logb_condXYGivenM_nonneg {M : Type*} [Fintype M]
    {q p : PMF (X × Y × M)} (hsupp : q.support ⊆ p.support) :
    0 ≤ ∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal) := by
  classical
  have hrew : (∑ t : X × Y × M, (q t).toReal *
      Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal)) =
      ∑ m : M, (margM q m).toReal *
        ∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m *
          Real.logb 2 (condXYGivenM q xy.1 xy.2 m / (margXY p xy).toReal) := by
    have hlhs : (∑ t : X × Y × M, (q t).toReal *
        Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal)) =
        ∑ x : X, ∑ y : Y, ∑ m : M, (q (x, y, m)).toReal *
          Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hlhs]
    calc
      (∑ x : X, ∑ y : Y, ∑ m : M, (q (x, y, m)).toReal *
          Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal)) =
          ∑ m : M, ∑ x : X, ∑ y : Y, (q (x, y, m)).toReal *
            Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) := by
        calc
          _ = ∑ x : X, ∑ m : M, ∑ y : Y, (q (x, y, m)).toReal *
              Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ m : M, ∑ x : X, ∑ y : Y, (q (x, y, m)).toReal *
              Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) := Finset.sum_comm
      _ = ∑ m : M, (margM q m).toReal *
          ∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m *
            Real.logb 2 (condXYGivenM q xy.1 xy.2 m / (margXY p xy).toReal) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hm : (margM q m).toReal = 0
        · have hq0 : (q (x, y, m)).toReal = 0 := by
            by_contra hne
            have hmem : (x, y, m) ∈ q.support :=
              (pmf_toReal_pos_iff q _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
            linarith [(marg_pos_of_mem_support hmem).2.2.2.2.1]
          simp [hm, hq0]
        · simp_rw [condXYGivenM_eq_div]
          rw [← mul_assoc, mul_div_cancel₀ _ hm]
  rw [hrew]
  refine Finset.sum_nonneg fun m _ => ?_
  by_cases hm : (margM q m).toReal = 0
  · simp [hm]
  · refine mul_nonneg ENNReal.toReal_nonneg ?_
    have ha_sum : ∑ xy : X × Y, ENNReal.ofReal (condXYGivenM q xy.1 xy.2 m) = 1 := by
      have hreal : ∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m = 1 := by
        simp_rw [condXYGivenM_eq_div]
        rw [← Finset.sum_div, div_eq_one_iff_eq hm, margM_apply_toReal, Fintype.sum_prod_type]
      calc
        ∑ xy : X × Y, ENNReal.ofReal (condXYGivenM q xy.1 xy.2 m)
          = ENNReal.ofReal (∑ xy : X × Y, condXYGivenM q xy.1 xy.2 m) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
              div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
        _ = 1 := by rw [hreal, ENNReal.ofReal_one]
    let a : PMF (X × Y) := PMF.ofFintype
      (fun xy => ENNReal.ofReal (condXYGivenM q xy.1 xy.2 m)) ha_sum
    have ha_toReal : ∀ xy, (a xy).toReal = condXYGivenM q xy.1 xy.2 m := fun xy =>
      ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hkl : 0 ≤ klDivBits a (margXY p) := by
      refine klDivBits_nonneg fun xy hxy => ?_
      have hax : 0 < (a xy).toReal := (pmf_toReal_pos_iff a xy).mpr hxy
      rw [ha_toReal] at hax
      have hqx : 0 < (q (xy.1, xy.2, m)).toReal := by
        simp_rw [condXYGivenM_eq_div] at hax
        exact ((div_pos_iff.mp hax).resolve_right fun ⟨_, hneg⟩ =>
          not_lt_of_ge ENNReal.toReal_nonneg hneg).1
      have hpx : (xy.1, xy.2, m) ∈ p.support := hsupp ((pmf_toReal_pos_iff q _).mp hqx)
      rw [← pmf_toReal_pos_iff]
      exact (marg_pos_of_mem_support hpx).2.1
    simpa [klDivBits_eq_sum, ha_toReal] using hkl

/-- Non-negativity of `marginalInfoDist` for `I ≥ 0`. -/
theorem marginalInfoDist_nonneg {M : Type*} [Finite M] {I Mval : ℝ} (hI : 0 ≤ I)
    {q p : PMF (X × Y × M)} {f : X → Y → Bool}
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) : 0 ≤ Mval := by
  have := Fintype.ofFinite M
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  have hsum_le : ∑ t : X × Y × M, (q t).toReal *
      (Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1) +
       Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1) +
       I * Real.logb 2 ((q t).toReal / (p t).toReal) +
       (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by
    calc
      _ ≤ ∑ t : X × Y × M, (q t).toReal * Mval := by
        refine Finset.sum_le_sum fun ⟨x, y, m⟩ _ => ?_
        by_cases hmem : (x, y, m) ∈ q.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨hp0, ha0, hlog⟩ := hpt x y m hmem
          have hpos := marg_pos_of_mem_support hmem
          have hp_pos : 0 < (p (x, y, m)).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
          have hpm_pos := marg_pos_of_mem_support (hsupp hmem)
          have hpx_pos : 0 < ((margXY p).map Prod.fst x).toReal :=
            lt_of_lt_of_le hpm_pos.2.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
              (PMF.le_map_apply _ Prod.fst (x, y)))
          have hpy_pos : 0 < ((margXY p).map Prod.snd y).toReal :=
            lt_of_lt_of_le hpm_pos.2.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
              (PMF.le_map_apply _ Prod.snd (x, y)))
          have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y :=
            div_pos (div_pos hpos.1 hpos.2.2.2.2.2.2) (div_pos hpm_pos.2.1 hpy_pos)
          have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
            div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) (div_pos hpm_pos.2.1 hpx_pos)
          have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hp_pos
          have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
          have hsplit : Real.logb 2
              ((condXGivenYM q x y m / condXGivenY (margXY p) x y) *
               (condYGivenXM q x y m / condYGivenX (margXY p) x y) *
               ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
               |condAdv q f m| ^ (-12 * I / deltaConst)) =
              Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) +
              Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) +
              I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) +
              (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| := by
            rw [Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity),
              Real.logb_rpow_eq_mul_logb_of_pos hc3, Real.logb_rpow_eq_mul_logb_of_pos hc4]
          linarith
        · have hq0 : (q (x, y, m)).toReal = 0 := by
            rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero]
          simp [hq0]
      _ = Mval := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have h1 := sum_q_logb_condXGivenYM_nonneg hsupp
  have h2 := sum_q_logb_condYGivenXM_nonneg hsupp
  have h3 : 0 ≤ ∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) :=
    klDivBits_nonneg hsupp
  have h4 : 0 ≤ ∑ t : X × Y × M, (q t).toReal *
      ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) := by
    refine Finset.sum_nonneg fun ⟨x, y, m⟩ _ => ?_
    by_cases hmem : (x, y, m) ∈ q.support
    · refine mul_nonneg ENNReal.toReal_nonneg ?_
      have ha0 := (hpt x y m hmem).2.1
      have hle1 : |condAdv q f m| ≤ 1 := abs_condAdv_le_one q f m
      have hlog_le : Real.logb 2 |condAdv q f m| ≤ 0 :=
        Real.logb_nonpos (by norm_num) (abs_nonneg _) hle1
      have hcoeff : -12 * I / deltaConst ≤ 0 := by
        simp_rw [deltaConst_eq_val]; linarith
      exact mul_nonneg_of_nonpos_of_nonpos hcoeff hlog_le
    · have hq0 : (q (x, y, m)).toReal = 0 := by
        rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero]
      simp [hq0]
  have hsum_split :
      (∑ t : X × Y × M, (q t).toReal *
        (Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1) +
         Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1) +
         I * Real.logb 2 ((q t).toReal / (p t).toReal) +
         (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) =
      (∑ t : X × Y × M, (q t).toReal *
        Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1)) +
      (∑ t : X × Y × M, (q t).toReal *
        Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1)) +
      I * (∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal)) +
      (∑ t : X × Y × M, (q t).toReal *
        ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsum_split] at hsum_le
  have hI3 : 0 ≤ I * (∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal)) :=
    mul_nonneg hI h3
  linarith

/-- Non-negativity of `extMarginalInfoDist` for `I ≥ 0`. -/
theorem extMarginalInfoDist_nonneg {M : Type*} [Finite M] {I Mval : ℝ} (hI : 0 ≤ I)
    {q p : PMF (X × Y × M)} {f : X → Y → Bool}
    (hM : extMarginalInfoDist I q p f ≤ (Mval : EReal)) : 0 ≤ Mval := by
  have := Fintype.ofFinite M
  have hpt := extMarginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  have hsum_le : ∑ t : X × Y × M, (q t).toReal *
      (Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal) +
       I * Real.logb 2 ((q t).toReal / (p t).toReal) +
       (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) ≤ Mval := by
    calc
      _ ≤ ∑ t : X × Y × M, (q t).toReal * Mval := by
        refine Finset.sum_le_sum fun ⟨x, y, m⟩ _ => ?_
        by_cases hmem : (x, y, m) ∈ q.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨hp0, ha0, hlog⟩ := hpt x y m hmem
          have hpos := marg_pos_of_mem_support hmem
          have hp_pos : 0 < (p (x, y, m)).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
          have hpm_pos := marg_pos_of_mem_support (hsupp hmem)
          have hc1 : 0 < condXYGivenM q x y m / (margXY p (x, y)).toReal :=
            div_pos (div_pos hpos.1 hpos.2.2.2.2.1) hpm_pos.2.1
          have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hp_pos
          have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
          have hsplit : Real.logb 2
              ((condXYGivenM q x y m / (margXY p (x, y)).toReal) *
               ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I *
               |condAdv q f m| ^ (-12 * I / deltaConst)) =
              Real.logb 2 (condXYGivenM q x y m / (margXY p (x, y)).toReal) +
              I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) +
              (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| := by
            rw [Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity),
              Real.logb_rpow_eq_mul_logb_of_pos hc3, Real.logb_rpow_eq_mul_logb_of_pos hc4]
          linarith
        · have hq0 : (q (x, y, m)).toReal = 0 := by
            rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero]
          simp [hq0]
      _ = Mval := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have h1 := sum_q_logb_condXYGivenM_nonneg hsupp
  have h3 : 0 ≤ ∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) :=
    klDivBits_nonneg hsupp
  have h4 : 0 ≤ ∑ t : X × Y × M, (q t).toReal *
      ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) := by
    refine Finset.sum_nonneg fun ⟨x, y, m⟩ _ => ?_
    by_cases hmem : (x, y, m) ∈ q.support
    · refine mul_nonneg ENNReal.toReal_nonneg ?_
      have ha0 := (hpt x y m hmem).2.1
      have hlog_le : Real.logb 2 |condAdv q f m| ≤ 0 :=
        Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m)
      have hcoeff : -12 * I / deltaConst ≤ 0 := by simp_rw [deltaConst_eq_val]; linarith
      exact mul_nonneg_of_nonpos_of_nonpos hcoeff hlog_le
    · have hq0 : (q (x, y, m)).toReal = 0 := by
        rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero]
      simp [hq0]
  have hsum_split :
      (∑ t : X × Y × M, (q t).toReal *
        (Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal) +
         I * Real.logb 2 ((q t).toReal / (p t).toReal) +
         (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) =
      (∑ t : X × Y × M, (q t).toReal *
        Real.logb 2 (condXYGivenM q t.1 t.2.1 t.2.2 / (margXY p (t.1, t.2.1)).toReal)) +
      I * (∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal)) +
      (∑ t : X × Y × M, (q t).toReal *
        ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsum_split] at hsum_le
  have hI3 : 0 ≤ I * (∑ t : X × Y × M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal)) :=
    mul_nonneg hI h3
  linarith

/-! ### Factorization `q(xym) / p(xym) = g₁(xm) * g₂(ym)` (`eq:g1g2`) -/

omit [Fintype X] [Fintype Y] in
/-- **Equation (`eq:g1g2`, `consequences.tex:4`)**:
If `p` is a protocol distribution and `q` is rectangular with respect to `margXY p` with
`q.support ⊆ p.support`, then there exist nonnegative functions `g₁ : X → Transcript M → ℝ` and
`g₂ : Y → Transcript M → ℝ` such that `(q (x,y,m)).toReal / (p (x,y,m)).toReal = g₁ x m * g₂ y m`
(and `0 < g₁ x m`, `0 < g₂ y m`) for all `(x, y, m) ∈ q.support`. -/
theorem exists_g1_g2_factorization {r : ℕ} {M : Fin (r + 1) → Type*}
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (hq : IsRectangularDist (margXY p) q) (hsupp : q.support ⊆ p.support) :
    ∃ (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ),
      (∀ x m, 0 ≤ g₁ x m) ∧ (∀ y m, 0 ≤ g₂ y m) ∧
      ∀ x y m, (x, y, m) ∈ q.support →
        0 < g₁ x m ∧ 0 < g₂ y m ∧
        (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m := by
  classical
  obtain ⟨A, B, hA, hB, hq_eq⟩ := hq
  let P₁ : X → Transcript M → ℝ := fun x m =>
    (margM0 p (m 0)).toReal *
      ∏ i : { i : Fin (r + 1) // 0 < i.val },
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else 1
  let P₂ : Y → Transcript M → ℝ := fun y m =>
    ∏ i : { i : Fin (r + 1) // 0 < i.val },
      if i.1.val % 2 = 1 then 1 else condMsgGivenY p i.1 y m
  have hp_eq : ∀ x y m, (p (x, y, m)).toReal = (margXY p (x, y)).toReal * P₁ x m * P₂ y m := by
    intro x y m
    rw [hp x y m, mul_assoc, mul_assoc]
    congr 1
    rw [mul_assoc]
    congr 1
    dsimp only [P₁, P₂]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hP₁_nn : ∀ x m, 0 ≤ P₁ x m := fun x m =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => by
      split_ifs
      · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · exact zero_le_one)
  have hP₂_nn : ∀ y m, 0 ≤ P₂ y m := fun y m =>
    Finset.prod_nonneg fun _ _ => by
      split_ifs
      · exact zero_le_one
      · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨fun x m => A x m / P₁ x m, fun y m => B y m / P₂ y m,
    fun x m => div_nonneg (hA x m) (hP₁_nn x m),
    fun y m => div_nonneg (hB y m) (hP₂_nn y m),
    fun x y m hmem => ?_⟩
  have hq_pos : 0 < (q (x, y, m)).toReal := (pmf_toReal_pos_iff q _).mpr hmem
  have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
  have hA_pos : 0 < A x m := by
    have := hq_eq x y m
    by_contra hle; push Not at hle
    have h0 : A x m = 0 := le_antisymm hle (hA x m)
    rw [h0, mul_zero, zero_mul] at this; linarith
  have hB_pos : 0 < B y m := by
    have := hq_eq x y m
    by_contra hle; push Not at hle
    have h0 : B y m = 0 := le_antisymm hle (hB y m)
    rw [h0, mul_zero] at this; linarith
  have hP₁_pos : 0 < P₁ x m := by
    have := hp_eq x y m
    by_contra hle; push Not at hle
    have h0 : P₁ x m = 0 := le_antisymm hle (hP₁_nn x m)
    rw [h0, mul_zero, zero_mul] at this; linarith
  have hP₂_pos : 0 < P₂ y m := by
    have := hp_eq x y m
    by_contra hle; push Not at hle
    have h0 : P₂ y m = 0 := le_antisymm hle (hP₂_nn y m)
    rw [h0, mul_zero] at this; linarith
  have hμ_pos : 0 < (margXY p (x, y)).toReal := (marg_pos_of_mem_support (hsupp hmem)).2.1
  refine ⟨div_pos hA_pos hP₁_pos, div_pos hB_pos hP₂_pos, ?_⟩
  rw [hq_eq x y m, hp_eq x y m]
  field_simp

/-! ### Sets `S_K`, `R_K`, `T_K` and Proposition `eq:S-ub-lb` -/

/-- Set $S_K$ (`eq:def-S`, `consequences.tex:10`):
`{|⌈log₂ g₁(xm)⌉ + log₂ g₂(ym)| ≤ 3 * (M + K * I) / I}`. -/
@[expose] def setS {M : Type*} (g₁ : X → M → ℝ) (g₂ : Y → M → ℝ) (I Mval K : ℝ) :
    Set (X × Y × M) :=
  { t | |((Int.ceil (Real.logb 2 (g₁ t.1 t.2.2)) : ℤ) : ℝ) + Real.logb 2 (g₂ t.2.1 t.2.2)| ≤
    3 * (Mval + K * I) / I }

/-- Set $R_K$ (`eq:R`, `consequences.tex:11`):
`{p(m₁ | x m₀) ≤ 2^(6*(M + K*I)) * p(m₁ | y m₀)}`. -/
@[expose] def setR {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (hr : 0 < r) (I Mval K : ℝ) :
    Set (X × Y × Transcript M) :=
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  { t | condMsgGivenX p i1 t.1 t.2.2 ≤
    (2 : ℝ) ^ (6 * (Mval + K * I)) * condMsgGivenY p i1 t.2.1 t.2.2 }

/-- Set $R_K^{\mathrm{ext}}$ (`eq:mext-R`, `consequences.tex:93`):
`{p(m₁ | x m₀) ≤ 2^(5*(M + K*I)) * p(m₁ | m₀)}`. -/
@[expose] def setRExt {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (hr : 0 < r) (I Mval K : ℝ) :
    Set (X × Y × Transcript M) :=
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  { t | condMsgGivenX p i1 t.1 t.2.2 ≤
    (2 : ℝ) ^ (5 * (Mval + K * I)) * condMsgGivenPrefix p i1 t.2.2 }

/-- Bounded-round set $T_K$ (`claim:R-dense-in-S`, `consequences.tex:157`). -/
@[expose] def setTRounds {r : ℕ} {M : Fin (r + 1) → Type*}
    (p : PMF (X × Y × Transcript M)) (I Mval K : ℝ) : Set (X × Y × Transcript M) :=
  { t | ∀ i : Fin (r + 1),
    condMsgGivenXY p i t.1 t.2.1 t.2.2 ≤
      (2 : ℝ) ^ (14 * (Mval + K * I)) * ((r : ℝ) + 1) ^ 5 * condMsgGivenY p i t.2.1 t.2.2 ∧
    condMsgGivenXY p i t.1 t.2.1 t.2.2 ≤
      (2 : ℝ) ^ (14 * (Mval + K * I)) * ((r : ℝ) + 1) ^ 5 * condMsgGivenX p i t.1 t.2.2 }

/-- Braverman-simulation set $T_K$ (`eq:def-R-b`, `consequences.tex:240`):
`{p(m | xy) ≤ 2^(6*(M + K*I)) * min(p(m | x), p(m | y))}`. -/
@[expose] def setTBraverman {M : Type*} (p : PMF (X × Y × M)) (I Mval K : ℝ) :
    Set (X × Y × M) :=
  { t | (p t).toReal / (margXY p (t.1, t.2.1)).toReal ≤
    (2 : ℝ) ^ (6 * (Mval + K * I)) *
      min ((margXM p (t.1, t.2.2)).toReal / (margX p t.1).toReal)
          ((margYM p (t.2.1, t.2.2)).toReal / (margY p t.2.1).toReal) }

omit [Fintype X] [Fintype Y] in
theorem mem_setS {M : Type*} {g₁ : X → M → ℝ} {g₂ : Y → M → ℝ} {I Mval K : ℝ}
    {t : X × Y × M} :
    t ∈ setS g₁ g₂ I Mval K ↔
      |((Int.ceil (Real.logb 2 (g₁ t.1 t.2.2)) : ℤ) : ℝ) + Real.logb 2 (g₂ t.2.1 t.2.2)| ≤
        3 * (Mval + K * I) / I := Iff.rfl

omit [Fintype X] [Fintype Y] in
theorem mem_setR {r : ℕ} {M : Fin (r + 1) → Type*} {p : PMF (X × Y × Transcript M)}
    {hr : 0 < r} {I Mval K : ℝ} {t : X × Y × Transcript M} :
    t ∈ setR p hr I Mval K ↔
      condMsgGivenX p ⟨1, by omega⟩ t.1 t.2.2 ≤
        (2 : ℝ) ^ (6 * (Mval + K * I)) * condMsgGivenY p ⟨1, by omega⟩ t.2.1 t.2.2 := Iff.rfl

omit [Fintype X] [Fintype Y] in
theorem mem_setRExt {r : ℕ} {M : Fin (r + 1) → Type*} {p : PMF (X × Y × Transcript M)}
    {hr : 0 < r} {I Mval K : ℝ} {t : X × Y × Transcript M} :
    t ∈ setRExt p hr I Mval K ↔
      condMsgGivenX p ⟨1, by omega⟩ t.1 t.2.2 ≤
        (2 : ℝ) ^ (5 * (Mval + K * I)) * condMsgGivenPrefix p ⟨1, by omega⟩ t.2.2 := Iff.rfl

omit [Fintype X] [Fintype Y] in
theorem mem_setTBraverman {M : Type*} {p : PMF (X × Y × M)} {I Mval K : ℝ}
    {t : X × Y × M} :
    t ∈ setTBraverman p I Mval K ↔
      (p t).toReal / (margXY p (t.1, t.2.1)).toReal ≤
        (2 : ℝ) ^ (6 * (Mval + K * I)) *
          min ((margXM p (t.1, t.2.2)).toReal / (margX p t.1).toReal)
              ((margYM p (t.2.1, t.2.2)).toReal / (margY p t.2.1).toReal) := Iff.rfl

omit [Fintype X] [Fintype Y] in
/-- **Proposition (`eq:S-ub-lb`, `consequences.tex:15-29`)**:
For `(x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support` where `q/p = g₁ * g₂`,
`-3*(Mval + K*I)/I - 1 ≤ log₂(q(xym)/p(xym)) ≤ 3*(Mval + K*I)/I`. -/
theorem prop_S_ub_lb {M : Type*} {p q : PMF (X × Y × M)}
    {g₁ : X → M → ℝ} {g₂ : Y → M → ℝ} {I Mval K : ℝ} {x : X} {y : Y} {m : M}
    (hg : 0 < g₁ x m ∧ 0 < g₂ y m ∧
      (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    (hS : (x, y, m) ∈ setS g₁ g₂ I Mval K) :
    -(3 * (Mval + K * I) / I) - 1 ≤ Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ∧
    Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ≤ 3 * (Mval + K * I) / I := by
  rw [hg.2.2, Real.logb_mul hg.1.ne' hg.2.1.ne']
  have hceil1 : Real.logb 2 (g₁ x m) ≤ (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) := Int.le_ceil _
  have hceil2 : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) - 1 < Real.logb 2 (g₁ x m) :=
    int_sub_one_lt_ceil _
  unfold setS at hS
  simp only [Set.mem_ofPred_eq] at hS
  have habs := abs_le.mp hS
  exact ⟨by linarith, by linarith⟩

/-! ### Helper for bounding `q(G^c)` from density-ratio lower bounds -/

theorem q_measure_lt_of_ratio {α : Type*} [Fintype α]
    (q : PMF α) (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) :
    (q.toOuterMeasure { a | (q a).toReal < c * w a }).toReal ≤ c := by
  rw [PMF.toOuterMeasure_apply_toReal]
  calc
    (∑ a : α, if a ∈ { a | (q a).toReal < c * w a } then (q a).toReal else 0) ≤
        ∑ a : α, c * w a := by
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs with h
      · exact le_of_lt h
      · exact mul_nonneg hc (hw_nn a)
    _ = c * ∑ a : α, w a := by rw [← Finset.mul_sum]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hw_sum hc
    _ = c := mul_one c


end MarginalInfoBounds

end Papers.arxiv_2312_03076
