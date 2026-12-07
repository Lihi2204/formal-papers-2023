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
# Bounded-Round Per-Message Density Ratio Bound (`claim:R-dense-in-S`)

Formalizes Claim `claim:R-dense-in-S` (`consequences.tex:153-235`): for an $r$-round protocol
distribution $p$ and rectangular $q$ realizing $\mathsf{M}_I(q, p, f) \le \mathsf{M}$,
$$q(T_K^c \mid S_K) \le 22 \cdot 2^{-(\mathsf{M} + K I) / I}$$
for $K \ge 3$ and $I \ge 1$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section ConsequencesRounds

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Helper: union bound over `i : Fin (r + 1)` of a per-round density ratio failure event.
If `q(E_i) ≤ c / (r + 1)` for every `i : Fin (r + 1)`, then `q(⋃ i, E_i) ≤ c`. -/
private theorem q_measure_iUnion_fin_le {α : Type*} [Finite α] {r : ℕ}
    (q : PMF α) (E : Fin (r + 1) → Set α) {c : ℝ}
    (hE : ∀ i : Fin (r + 1), (q.toOuterMeasure (E i)).toReal ≤ c / ((r : ℝ) + 1)) :
    (q.toOuterMeasure (⋃ i : Fin (r + 1), E i)).toReal ≤ c := by
  classical
  have := Fintype.ofFinite α
  have hunion : (q.toOuterMeasure (⋃ i : Fin (r + 1), E i)).toReal ≤
      ∑ i : Fin (r + 1), (q.toOuterMeasure (E i)).toReal := by
    simp_rw [PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ ⋃ i : Fin (r + 1), E i
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp ha
      simp only [ha, ↓reduceIte]
      exact (Finset.single_le_sum (f := fun i : Fin (r + 1) => if a ∈ E i then (q a).toReal else 0)
        (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (Finset.mem_univ i₀)).trans' (by simp [hi₀])
    · simp only [ha, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  calc
    (q.toOuterMeasure (⋃ i : Fin (r + 1), E i)).toReal ≤
        ∑ i : Fin (r + 1), (c / ((r : ℝ) + 1)) := hunion.trans (Finset.sum_le_sum fun i _ => hE i)
    _ = c := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      push_cast
      field_simp

/-- Helper: under `marginalInfoDist I q p f ≤ Mval` with `I ≥ 1` and `K ≥ 3`,
`q(S_K) ≥ 5/8`. -/
private theorem claim_q_S_ge_five_eighths {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p q : PMF (X × Y × Transcript M)}
    {g₁ : X → Transcript M → ℝ} {g₂ : Y → Transcript M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 3 ≤ K)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (5 / 8 : ℝ) ≤ (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal := by
  classical
  have := fun j => Fintype.ofFinite (M j)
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
  have hqSc : (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal ≤ 3 * (2 : ℝ) ^ (-t) := by
    let G0 : Set (X × Y × Transcript M) :=
      { u | (2 : ℝ) ^ (-3 * t) * (p u).toReal ≤ (q u).toReal }
    have hG0c : (q.toOuterMeasure G0ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
      have hsub : G0ᶜ ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-3 * t) * (p u).toReal } := by
        intro u hu; simp only [G0, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hu ⊢; exact hu
      refine ((ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (q.toOuterMeasure.mono hsub)).trans
        (q_measure_lt_of_ratio q (fun u => (p u).toReal) (fun _ => ENNReal.toReal_nonneg)
          (le_of_eq (PMF.sum_toReal p)) (by positivity))).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    let A1 : Set (X × Y × Transcript M) :=
      { u | (2 : ℝ) ^ (-t) * condXGivenY (margXY p) u.1 u.2.1 ≤ condXGivenYM q u.1 u.2.1 u.2.2 }
    let A2 : Set (X × Y × Transcript M) :=
      { u | (2 : ℝ) ^ (-t) * condYGivenX (margXY p) u.1 u.2.1 ≤ condYGivenXM q u.1 u.2.1 u.2.2 }
    have hA1c : (q.toOuterMeasure A1ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
      have hsame : (q.toOuterMeasure A1ᶜ).toReal =
        (q.toOuterMeasure (A1ᶜ ∩ q.support)).toReal := by
        congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
      rw [hsame]
      have hsub : A1ᶜ ∩ q.support ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-t) *
          ((margYM q (u.2.1, u.2.2)).toReal * condXGivenY (margXY p) u.1 u.2.1) } := by
        intro ⟨x, y, m⟩ ⟨hmem, huq⟩
        simp only [A1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
        have hym_pos := (marg_pos_of_mem_support huq).2.2.2.2.2.2
        simp_rw [condXGivenYM_eq_div] at hmem; linarith [(div_lt_iff₀ hym_pos).mp hmem]
      refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (q.toOuterMeasure.mono hsub)).trans
        (q_measure_lt_of_ratio q _ (fun _ => mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_ (by positivity))
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      calc
        (∑ x : X, ∑ y : Y, ∑ m : Transcript M, (margYM q (y,
          m)).toReal * condXGivenY (margXY p) x y) =
            ∑ y : Y, ∑ m : Transcript M, (margYM q (y, m)).toReal * ∑ x : X,
              condXGivenY (margXY p) x y := by
          calc
            _ = ∑ x : X, ∑ m : Transcript M, ∑ y : Y, _ :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ m : Transcript M, ∑ x : X, ∑ y : Y, _ := Finset.sum_comm
            _ = ∑ m : Transcript M, ∑ y : Y, ∑ x : X, _ :=
              Finset.sum_congr rfl fun m _ => Finset.sum_comm
            _ = ∑ y : Y, ∑ m : Transcript M, ∑ x : X, _ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
        _ ≤ ∑ y : Y, ∑ m : Transcript M, (margYM q (y, m)).toReal := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ =>
            mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
          by_cases hy : ((margXY p).map Prod.snd y).toReal = 0
          · simp only [condXGivenY_eq_div, hy, div_zero, Finset.sum_const_zero, zero_le_one]
          · simp_rw [condXGivenY_eq_div]; rw [← Finset.sum_div,
            div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy))]
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
            · exact le_of_eq (Finset.sum_congr rfl fun x _ => by simp)
            · intro y' _ hy'; exact Finset.sum_eq_zero fun x _ => by simp [hy'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
    have hA2c : (q.toOuterMeasure A2ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
      have hsame : (q.toOuterMeasure A2ᶜ).toReal =
        (q.toOuterMeasure (A2ᶜ ∩ q.support)).toReal := by
        congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
      rw [hsame]
      have hsub : A2ᶜ ∩ q.support ⊆ { u | (q u).toReal < (2 : ℝ) ^ (-t) *
          ((margXM q (u.1, u.2.2)).toReal * condYGivenX (margXY p) u.1 u.2.1) } := by
        intro ⟨x, y, m⟩ ⟨hmem, huq⟩
        simp only [A2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem ⊢
        have hxm_pos := (marg_pos_of_mem_support huq).2.2.2.2.2.1
        simp_rw [condYGivenXM_eq_div] at hmem; linarith [(div_lt_iff₀ hxm_pos).mp hmem]
      refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (q.toOuterMeasure.mono hsub)).trans
        (q_measure_lt_of_ratio q _ (fun _ => mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_ (by positivity))
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      calc
        (∑ x : X, ∑ y : Y, ∑ m : Transcript M, (margXM q (x,
          m)).toReal * condYGivenX (margXY p) x y) =
            ∑ x : X, ∑ m : Transcript M, (margXM q (x, m)).toReal * ∑ y : Y,
              condYGivenX (margXY p) x y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
        _ ≤ ∑ x : X, ∑ m : Transcript M, (margXM q (x, m)).toReal := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ =>
            mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
          by_cases hx : ((margXY p).map Prod.fst x).toReal = 0
          · simp only [condYGivenX_eq_div, hx, div_zero, Finset.sum_const_zero, zero_le_one]
          · simp_rw [condYGivenX_eq_div]; rw [← Finset.sum_div,
            div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx))]
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · exact le_of_eq (Finset.sum_congr rfl fun y _ => by simp)
            · intro x' _ hx'; exact Finset.sum_eq_zero fun y _ => by simp [hx'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
    have hS_sub : A1 ∩ A2 ∩ G0 ∩ q.support ⊆ setS g₁ g₂ I Mval K := by
      intro ⟨x, y, m⟩ ⟨⟨⟨h1, h2⟩, h0⟩, hmem⟩
      obtain ⟨_, ha0, hlog⟩ := hpt x y m hmem
      have hpos := marg_pos_of_mem_support hmem; have hpm := marg_pos_of_mem_support (hsupp hmem)
      obtain ⟨hg1, hg2, hqp⟩ := hg x y m hmem
      have hmy : ((margXY p).map Prod.snd y).toReal = (margY p y).toReal := by
        simp [margXY_eq_map, margY_eq_map, PMF.map_comp, Function.comp_def]
      have hmx : ((margXY p).map Prod.fst x).toReal = (margX p x).toReal := by
        simp [margXY_eq_map, margX_eq_map, PMF.map_comp, Function.comp_def]
      have hcxy : 0 < condXGivenY (margXY p) x y := by
        simp_rw [condXGivenY_eq_div]; rw [hmy]; exact div_pos hpm.2.1 hpm.2.2.2.1
      have hcyx : 0 < condYGivenX (margXY p) x y := by
        simp_rw [condYGivenX_eq_div]; rw [hmx]; exact div_pos hpm.2.1 hpm.2.2.1
      have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y :=
        div_pos (div_pos hpos.1 hpos.2.2.2.2.2.2) hcxy
      have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
        div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) hcyx
      have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
      have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
      have hc3r : 0 < ((q (x, y, m)).toReal / (p (x, y, m)).toReal) ^ I :=
        Real.rpow_pos_of_pos hc3 _
      have hc4r : 0 < |condAdv q f m| ^ (-12 * I / deltaConst) := Real.rpow_pos_of_pos hc4 _
      have hsplit : Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) +
          Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) +
          I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) +
          (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| ≤ Mval := by
        rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
          ← Real.logb_mul hc1.ne' hc2.ne',
          ← Real.logb_mul (mul_pos hc1 hc2).ne' hc3r.ne',
          ← Real.logb_mul (mul_pos (mul_pos hc1 hc2) hc3r).ne' hc4r.ne']
        exact hlog
      have hlog1 : -t ≤ Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hc1, le_div_iff₀ hcxy]; exact h1
      have hlog2 : -t ≤ Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hc2, le_div_iff₀ hcyx]; exact h2
      have hlog3 : -3 * t ≤ Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hc3, le_div_iff₀ hpm.1]; exact h0
      have hlog4 : 0 ≤ (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| :=
        mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
          (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m))
      have hlog_qp : Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) =
          Real.logb 2 (g₁ x m) + Real.logb 2 (g₂ y m) := by
            rw [hqp, Real.logb_mul hg1.ne' hg2.ne']
      have hceil_lt := int_sub_one_lt_ceil (Real.logb 2 (g₁ x m))
      have hceil_ge := Int.le_ceil (Real.logb 2 (g₁ x m))
      have hupper : (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) ≤ 3 * t := by
        have hI_qp : I * ((Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1) ≤
          Mval + 2 * t := by
          have := mul_le_mul_of_nonneg_left (show (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) +
            Real.logb 2 (g₂ y m) - 1 ≤
            Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) by linarith) hI_pos.le
          linarith
        have hdiv := (le_div_iff₀ hI_pos).mpr (by linarith :
          ((Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m) - 1) * I ≤ Mval + 2 * t)
        have hIt : (Mval + 2 * t) / I + 1 ≤ 3 * t := by
          rw [div_add_one hI_pos.ne', div_le_iff₀ hI_pos]
          have hMt : Mval + K * I = I * t := by dsimp [t]; field_simp
          nlinarith
        linarith
      have ht_eq : 3 * t = 3 * (Mval + K * I) / I := by dsimp [t]; ring
      change |(Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m)| ≤
        3 * (Mval + K * I) / I
      rw [← ht_eq]
      exact abs_le.mpr ⟨by linarith only [hlog3, hlog_qp, hceil_ge], by linarith only [hupper]⟩
    have hsub : (setS g₁ g₂ I Mval K)ᶜ ∩ q.support ⊆ A1ᶜ ∪ A2ᶜ ∪ G0ᶜ := by
      intro u ⟨huS, huq⟩; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact huS (hS_sub ⟨⟨hnot.1, hnot.2⟩, huq⟩)
    have hsame : (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal =
        (q.toOuterMeasure ((setS g₁ g₂ I Mval K)ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (q.toOuterMeasure.mono hsub)).trans ?_
    have hunion : (q.toOuterMeasure (A1ᶜ ∪ A2ᶜ ∪ G0ᶜ)).toReal ≤
        (q.toOuterMeasure A1ᶜ).toReal + (q.toOuterMeasure A2ᶜ).toReal +
          (q.toOuterMeasure G0ᶜ).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h1 : u ∈ A1ᶜ <;> by_cases h2 : u ∈ A2ᶜ <;> by_cases h3 : u ∈ G0ᶜ <;>
        simp [h1, h2, h3, Set.mem_union]
    linarith only [hunion, hA1c, hA2c, hG0c]
  have hcompl : (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal +
      (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal = 1 := by
    rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib]
    have : ∀ u, (if u ∈ setS g₁ g₂ I Mval K then (q u).toReal else 0) +
        (if u ∈ (setS g₁ g₂ I Mval K)ᶜ then (q u).toReal else 0) = (q u).toReal := fun u => by
      by_cases h : u ∈ setS g₁ g₂ I Mval K <;> simp [h]
    convert (Finset.sum_congr rfl fun u _ => this u).trans (PMF.sum_toReal q)
  linarith only [hcompl, hqSc, h2t_le]

private theorem claim_R_dense_in_S_pointwise {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {g₁ : X → Transcript M → ℝ} {g₂ : Y → Transcript M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 3 ≤ K)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal))
    {x : X} {y : Y} {m : Transcript M}
    (hG1 : ∀ i : Fin (r + 1),
      ((2 : ℝ) ^ (-((Mval + K * I) / I)) / ((r : ℝ) + 1)) *
        (margXPrefixLE p i (x, prefixLE m i)).toReal ≤
        (margXPrefixLE q i (x, prefixLE m i)).toReal)
    (hG1' : ∀ i : Fin (r + 1),
      ((2 : ℝ) ^ (-((Mval + K * I) / I)) / ((r : ℝ) + 1)) *
        (margYPrefixLE p i (y, prefixLE m i)).toReal ≤
        (margYPrefixLE q i (y, prefixLE m i)).toReal)
    (hG2 : ∀ i : Fin (r + 1),
      ((2 : ℝ) ^ (-((Mval + K * I) / I)) / ((r : ℝ) + 1)) * condXGivenY (margXY p) x y ≤
        (margXYPrefixLE q i (x, y, prefixLE m i)).toReal /
          (margYPrefixLE q i (y, prefixLE m i)).toReal)
    (hG2' : ∀ i : Fin (r + 1),
      ((2 : ℝ) ^ (-((Mval + K * I) / I)) / ((r : ℝ) + 1)) * condYGivenX (margXY p) x y ≤
        (margXYPrefixLE q i (x, y, prefixLE m i)).toReal /
          (margXPrefixLE q i (x, prefixLE m i)).toReal)
    (hG3 : ∀ i : Fin (r + 1),
      ((2 : ℝ) ^ (-((Mval + K * I) / I)) / ((r : ℝ) + 1)) *
        ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal /
          (margYPrefixLE p i (y, prefixLE m i)).toReal) ≤ condXGivenYM q x y m)
    (hG3' : ∀ i : Fin (r + 1),
      ((2 : ℝ) ^ (-((Mval + K * I) / I)) / ((r : ℝ) + 1)) *
        ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal /
          (margXPrefixLE p i (x, prefixLE m i)).toReal) ≤ condYGivenXM q x y m)
    (hG4 : ∀ i : Fin (r + 1),
      ((2 : ℝ) ^ (-((Mval + K * I) / I)) / ((r : ℝ) + 1)) *
        ((p (x, y, m)).toReal / (margXYPrefixLE p i (x, y, prefixLE m i)).toReal) ≤
        (q (x, y, m)).toReal / (margXYPrefixLE q i (x, y, prefixLE m i)).toReal)
    (hS : (x, y, m) ∈ setS g₁ g₂ I Mval K) (hmem : (x, y, m) ∈ q.support) :
    (x, y, m) ∈ setTRounds p I Mval K := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  have hM_nn : 0 ≤ Mval := marginalInfoDist_nonneg (by linarith) hM
  have hI_pos : 0 < I := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨a, b, c⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt a b c h).1))
  let t : ℝ := (Mval + K * I) / I
  let c : ℝ := (2 : ℝ) ^ (-t) / ((r : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  obtain ⟨_, ha0, hlog⟩ := hpt x y m hmem
  have hpos := marg_pos_of_mem_support hmem
  have hpm := marg_pos_of_mem_support (hsupp hmem)
  have hS_bounds := prop_S_ub_lb (hg x y m hmem) hS
  -- Positivity of prefix marginals for `q` and `p` at any `j : Fin (r + 1)`.
  have hpre_pos : ∀ j : Fin (r + 1),
      0 < (margXYPrefixLE q j (x, y, prefixLE m j)).toReal ∧
      0 < (margXPrefixLE q j (x, prefixLE m j)).toReal ∧
      0 < (margYPrefixLE q j (y, prefixLE m j)).toReal ∧
      0 < (margXYPrefixLE p j (x, y, prefixLE m j)).toReal ∧
      0 < (margXPrefixLE p j (x, prefixLE m j)).toReal ∧
      0 < (margYPrefixLE p j (y, prefixLE m j)).toReal := fun j =>
    ⟨lt_of_lt_of_le hpos.1 (by
      rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
      exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ (x, y, m))).trans' (by simp)),
     lt_of_lt_of_le hpos.1 (by
      rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
      exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ (x, y, m))).trans' (by simp)),
     lt_of_lt_of_le hpos.1 (by
      rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
      exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ (x, y, m))).trans' (by simp)),
     lt_of_lt_of_le hpm.1 (by
      rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
      exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ (x, y, m))).trans' (by simp)),
     lt_of_lt_of_le hpm.1 (by
      rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
      exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ (x, y, m))).trans' (by simp)),
     lt_of_lt_of_le hpm.1 (by
      rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
      exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
        (Finset.mem_univ (x, y, m))).trans' (by simp))⟩
  have hmy : ((margXY p).map Prod.snd y).toReal = (margY p y).toReal := by
    simp [margXY_eq_map, margY_eq_map, PMF.map_comp, Function.comp_def]
  have hmx : ((margXY p).map Prod.fst x).toReal = (margX p x).toReal := by
    simp [margXY_eq_map, margX_eq_map, PMF.map_comp, Function.comp_def]
  have hcxy : 0 < condXGivenY (margXY p) x y := by
    simp_rw [condXGivenY_eq_div]; rw [hmy]; exact div_pos hpm.2.1 hpm.2.2.2.1
  have hcyx : 0 < condYGivenX (margXY p) x y := by
    simp_rw [condYGivenX_eq_div]; rw [hmx]; exact div_pos hpm.2.1 hpm.2.2.1
  -- From `hlog`, `hG2 (r)`, `hG2' (r)`, and `hS_bounds`: `q(x|ym)/p(x|y)` and `q(y|xm)/p(y|x)` ≤
  -- `2^(5(M+KI))*(r+1)`!
  have hinfo_ub : condXGivenYM q x y m / condXGivenY (margXY p) x y ≤
      (2 : ℝ) ^ (5 * (Mval + K * I)) * ((r : ℝ) + 1) ∧
      condYGivenXM q x y m / condYGivenX (margXY p) x y ≤
      (2 : ℝ) ^ (5 * (Mval + K * I)) * ((r : ℝ) + 1) := by
    have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y :=
      div_pos (div_pos hpos.1 hpos.2.2.2.2.2.2) hcxy
    have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
      div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) hcyx
    have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
    have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
    have hsplit : Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) +
        Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) +
        I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) +
        (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| ≤ Mval := by
      rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
        ← Real.logb_mul (by positivity) (by positivity),
        ← Real.logb_mul (by positivity) (by positivity),
        ← Real.logb_mul (by positivity) (by positivity)]
      exact hlog
    have hlog4 : 0 ≤ (-12 * I / deltaConst) * Real.logb 2 |condAdv q f m| :=
      mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
        (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m))
    have hlogI : -3 * (Mval + K * I) - I ≤
      I * Real.logb 2 ((q (x, y, m)).toReal / (p (x, y, m)).toReal) := by
      have := mul_le_mul_of_nonneg_left hS_bounds.1 hI_pos.le
      have hIt : I * (-(3 * (Mval + K * I) / I) - 1) = -3 * (Mval + K * I) - I := by field_simp
      linarith
    -- At `i = ⟨r, _⟩`, `G2` says `c ≤ q(x|ym)/p(x|y)` and `G2'` says `c ≤ q(y|xm)/p(y|x)`!
    have hr_q_xy : (margXYPrefixLE q ⟨r, Nat.lt_succ_self r⟩ (x, y, prefixLE m ⟨r,
      Nat.lt_succ_self r⟩)).toReal = (q (x, y, m)).toReal := by
      rw [margXYPrefixLE_eq_map, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y, m)]
      · simp
      · intro u _ hu
        have hne : (x, y, prefixLE m ⟨r, Nat.lt_succ_self r⟩) ≠
          (u.1, u.2.1, prefixLE u.2.2 ⟨r, Nat.lt_succ_self r⟩) := by
          intro h; apply hu; rcases u with ⟨x', y', m'⟩; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, hm'⟩
          exact Prod.ext rfl (Prod.ext rfl (funext fun k => (congrFun hm' ⟨k,
            Nat.le_of_lt_succ k.isLt⟩).symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hr_q_ym : (margYPrefixLE q ⟨r, Nat.lt_succ_self r⟩ (y, prefixLE m ⟨r,
      Nat.lt_succ_self r⟩)).toReal = (margYM q (y, m)).toReal := by
      rw [margYPrefixLE_eq_map, margYM_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
        tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((y, prefixLE m ⟨r, Nat.lt_succ_self r⟩) =
        (u.2.1, prefixLE u.2.2 ⟨r, Nat.lt_succ_self r⟩)) ↔ ((y, m) = (u.2.1, u.2.2)) := by
        simp only [Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, funext fun k => congrFun h2 ⟨k,
          Nat.le_of_lt_succ k.isLt⟩⟩,
          fun ⟨h1, h2⟩ => ⟨h1, funext fun k => by simp [prefixLE_apply, h2]⟩⟩
      by_cases h : (y, m) = (u.2.1, u.2.2) <;> simp [h, hiff]
    have hr_q_xm : (margXPrefixLE q ⟨r, Nat.lt_succ_self r⟩ (x, prefixLE m ⟨r,
      Nat.lt_succ_self r⟩)).toReal = (margXM q (x, m)).toReal := by
      rw [margXPrefixLE_eq_map, margXM_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
        tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((x, prefixLE m ⟨r, Nat.lt_succ_self r⟩) =
        (u.1, prefixLE u.2.2 ⟨r, Nat.lt_succ_self r⟩)) ↔ ((x, m) = (u.1, u.2.2)) := by
        simp only [Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, funext fun k => congrFun h2 ⟨k,
          Nat.le_of_lt_succ k.isLt⟩⟩,
          fun ⟨h1, h2⟩ => ⟨h1, funext fun k => by simp [prefixLE_apply, h2]⟩⟩
      by_cases h : (x, m) = (u.1, u.2.2) <;> simp [h, hiff]
    have hlb1 : -t - Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by
      have h := hG2 ⟨r, Nat.lt_succ_self r⟩
      rw [hr_q_xy, hr_q_ym] at h
      have h1 : c ≤ condXGivenYM q x y m / condXGivenY (margXY p) x y :=
        (le_div_iff₀ hcxy).mpr h
      have hlogc : Real.logb 2 c = -t - Real.logb 2 ((r : ℝ) + 1) := by
        dsimp [c]; rw [Real.logb_div (by positivity) hr1_pos.ne',
          Real.logb_rpow (by norm_num) (by norm_num)]
      rw [← hlogc]
      exact Real.logb_le_logb_of_le (by norm_num) hc_pos h1
    have hlb2 : -t - Real.logb 2 ((r : ℝ) + 1) ≤
      Real.logb 2 (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by
      have h := hG2' ⟨r, Nat.lt_succ_self r⟩
      rw [hr_q_xy, hr_q_xm] at h
      have h1 : c ≤ condYGivenXM q x y m / condYGivenX (margXY p) x y :=
        (le_div_iff₀ hcyx).mpr h
      have hlogc : Real.logb 2 c = -t - Real.logb 2 ((r : ℝ) + 1) := by
        dsimp [c]; rw [Real.logb_div (by positivity) hr1_pos.ne',
          Real.logb_rpow (by norm_num) (by norm_num)]
      rw [← hlogc]
      exact Real.logb_le_logb_of_le (by norm_num) hc_pos h1
    have harith : Mval + t + 3 * (Mval + K * I) + I ≤ 5 * (Mval + K * I) := by
      have hIt : I * t = Mval + K * I := by dsimp [t]; field_simp
      have ht_nn : 0 ≤ t := div_nonneg (by nlinarith only [hM_nn, hK, hI_pos]) hI_pos.le
      have ht_le : t ≤ Mval + K * I := by nlinarith only [hIt, hI, ht_nn]
      have hI_le : I ≤ K * I := by nlinarith only [hK, hI_pos]
      linarith only [ht_le, hI_le]
    constructor
    · have hmul_log : Real.logb 2 ((2 : ℝ) ^ (5 * (Mval + K * I)) * ((r : ℝ) + 1)) =
          5 * (Mval + K * I) + Real.logb 2 ((r : ℝ) + 1) := by
        rw [Real.logb_mul (by positivity) hr1_pos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
      have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (5 * (Mval + K * I)) * ((r : ℝ) + 1) := by positivity
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hc1,
        ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos_r]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [hmul_log]; linarith only [hsplit, hlb2, hlog4, hlogI, harith])
    · have hmul_log : Real.logb 2 ((2 : ℝ) ^ (5 * (Mval + K * I)) * ((r : ℝ) + 1)) =
          5 * (Mval + K * I) + Real.logb 2 ((r : ℝ) + 1) := by
        rw [Real.logb_mul (by positivity) hr1_pos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
      have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (5 * (Mval + K * I)) * ((r : ℝ) + 1) := by positivity
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hc2,
        ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos_r]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [hmul_log]; linarith only [hsplit, hlb1, hlog4, hlogI, harith])
  -- Now prove both ratio bounds in `setTRounds` for every `i : Fin (r + 1)`!
  intro i
  -- For `i = 0`, `m_0` is independent of `(x, y)` so `p(m_0 | xy) = p(m_0 | y) = p(m_0 | x)`!
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have h0_xy : condMsgGivenXY p 0 x y m = (margM0 p (m 0)).toReal := by
      simp_rw [condMsgGivenXY_eq_div]
      rw [hp.margXYPrefixLE_zero_eq x y m]
      have hlt0 : (margXYPrefixLT p 0 (x, y, prefixLT m 0)).toReal =
        (margXY p (x, y)).toReal := by
        rw [margXYPrefixLT_eq_map, margXY_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
          tsum_fintype]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x, y, prefixLT m 0) = (u.1, u.2.1, prefixLT u.2.2 0)) ↔
          ((x, y) = (u.1, u.2.1)) := by
          simp only [Prod.mk.injEq]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
            funext fun k => by have := k.2; simp at this⟩⟩
        by_cases h : (x, y) = (u.1, u.2.1) <;> simp [h, hiff]
      rw [hlt0, mul_div_cancel_left₀ _ hpm.2.1.ne']
    have h0_y : condMsgGivenY p 0 y m = (margM0 p (m 0)).toReal := by
      simp_rw [condMsgGivenY_eq_div]
      have hle0 : (margYPrefixLE p 0 (y, prefixLE m 0)).toReal =
        (margY p y).toReal * (margM0 p (m 0)).toReal := by
        have hs : (∑ x' : X, (margXYPrefixLE p 0 (x', y, prefixLE m 0)).toReal) =
            (margYPrefixLE p 0 (y, prefixLE m 0)).toReal := by
          have hm0 : ∀ x', (margXYPrefixLE p 0 (x', y, prefixLE m 0)).toReal =
              ∑ u : X × Y × Transcript M, if (x', y, prefixLE m 0) =
                (u.1, u.2.1, prefixLE u.2.2 0) then (p u).toReal else 0 := fun x' => by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          simp_rw [hm0]; rw [Finset.sum_comm, margYPrefixLE_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (y, prefixLE m 0) = (u.2.1, prefixLE u.2.2 0)
          · rw [Finset.sum_eq_single u.1]
            · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
            · intro x' _ hx'; simp [hx']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hu, ↓reduceIte]
            exact Finset.sum_eq_zero fun x' _ => by
              have : (x', y, prefixLE m 0) ≠ (u.1, u.2.1, prefixLE u.2.2 0) :=
                fun h => hu (by simp only [Prod.mk.injEq] at h ⊢; exact h.2)
              simp [this]
        rw [← hs]
        simp_rw [hp.margXYPrefixLE_zero_eq, ← Finset.sum_mul]
        congr 1
        rw [margY_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun x' _ => ?_
          rw [margXY_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x']
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
            · simp
            · intro y' _ hy'; exact Finset.sum_eq_zero fun m' _ => by simp [hy'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x'' _ hx''; exact Finset.sum_eq_zero fun ym _ => by simp [hx''.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y' _ hy'; exact Finset.sum_eq_zero fun x' _ =>
            Finset.sum_eq_zero fun m' _ => by simp [hy'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlt0 : (margYPrefixLT p 0 (y, prefixLT m 0)).toReal = (margY p y).toReal := by
        rw [margYPrefixLT_eq_map, margY_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
          tsum_fintype]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((y, prefixLT m 0) = (u.2.1, prefixLT u.2.2 0)) ↔ (y = u.2.1) := by
          simp only [Prod.mk.injEq]
          exact ⟨fun h => h.1, fun h => ⟨h, funext fun k =>
            absurd (lt_of_lt_of_eq k.2 (Fin.val_zero (r + 1))) (Nat.not_lt_zero _)⟩⟩
        by_cases h : y = u.2.1
        · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]
      rw [hle0, hlt0, mul_div_cancel_left₀ _ hpm.2.2.2.1.ne']
    have h0_x : condMsgGivenX p 0 x m = (margM0 p (m 0)).toReal := by
      simp_rw [condMsgGivenX_eq_div]
      have hle0 : (margXPrefixLE p 0 (x, prefixLE m 0)).toReal =
        (margX p x).toReal * (margM0 p (m 0)).toReal := by
        have hs : (∑ y' : Y, (margXYPrefixLE p 0 (x, y', prefixLE m 0)).toReal) =
            (margXPrefixLE p 0 (x, prefixLE m 0)).toReal := by
          have hm0 : ∀ y', (margXYPrefixLE p 0 (x, y', prefixLE m 0)).toReal =
              ∑ u : X × Y × Transcript M, if (x, y', prefixLE m 0) =
                (u.1, u.2.1, prefixLE u.2.2 0) then (p u).toReal else 0 := fun y' => by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          simp_rw [hm0]; rw [Finset.sum_comm, margXPrefixLE_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (x, prefixLE m 0) = (u.1, prefixLE u.2.2 0)
          · rw [Finset.sum_eq_single u.2.1]
            · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
            · intro y' _ hy'; simp [hy']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hu, ↓reduceIte]
            exact Finset.sum_eq_zero fun y' _ => by
              have : (x, y', prefixLE m 0) ≠ (u.1, u.2.1, prefixLE u.2.2 0) :=
                fun h => hu (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)
              simp [this]
        rw [← hs]; simp_rw [hp.margXYPrefixLE_zero_eq, ← Finset.sum_mul]; congr 1
        rw [margX_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [margXY_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single y']; · simp
            · intro y'' _ hy''; exact Finset.sum_eq_zero fun m' _ => by simp [hy''.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hx'; exact Finset.sum_eq_zero fun ym _ => by simp [hx'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'; exact Finset.sum_eq_zero fun ym _ => by simp [hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlt0 : (margXPrefixLT p 0 (x, prefixLT m 0)).toReal = (margX p x).toReal := by
        rw [margXPrefixLT_eq_map, margX_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
          tsum_fintype]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x, prefixLT m 0) = (u.1, prefixLT u.2.2 0)) ↔ (x = u.1) := by
          simp only [Prod.mk.injEq]
          exact ⟨fun h => h.1, fun h => ⟨h, funext fun k =>
            absurd (lt_of_lt_of_eq k.2 (Fin.val_zero (r + 1))) (Nat.not_lt_zero _)⟩⟩
        by_cases h : x = u.1
        · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]
      rw [hle0, hlt0, mul_div_cancel_left₀ _ hpm.2.2.1.ne']
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (14 * (Mval + K * I)) * ((r : ℝ) + 1) ^ 5 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (14 * (Mval + K * I)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (r : ℝ) + 1)
      exact one_le_mul_of_one_le_of_one_le h1 h2
    rw [h0_xy, h0_y, h0_x]
    exact ⟨le_mul_of_one_le_left ENNReal.toReal_nonneg hge1,
      le_mul_of_one_le_left ENNReal.toReal_nonneg hge1⟩
  -- Case `i.val > 0`: combine upper bound on `p(m_{\le i}|xy)/p(m_{\le i}|y)` and lower bound on
  -- `p(m_{<i}|xy)/p(m_{<i}|y)`!
  · let im1 : Fin (r + 1) := ⟨i.val - 1, by omega⟩
    have hshift_xy : (margXYPrefixLT p i (x, y, prefixLT m i)).toReal =
        (margXYPrefixLE p im1 (x, y, prefixLE m im1)).toReal := by
      rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
        tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((x, y, prefixLT m i) = (u.1, u.2.1, prefixLT u.2.2 i)) ↔
          ((x, y, prefixLE m im1) = (u.1, u.2.1, prefixLE u.2.2 im1)) := by
        simp only [Prod.mk.injEq]; constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp [im1] at hk; omega⟩⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp [im1]; omega⟩⟩
      by_cases h : (x, y, prefixLT m i) = (u.1, u.2.1, prefixLT u.2.2 i)
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    have hshift_y : (margYPrefixLT p i (y, prefixLT m i)).toReal =
        (margYPrefixLE p im1 (y, prefixLE m im1)).toReal := by
      rw [margYPrefixLT_eq_map, margYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
        tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((y, prefixLT m i) = (u.2.1, prefixLT u.2.2 i)) ↔
          ((y, prefixLE m im1) = (u.2.1, prefixLE u.2.2 im1)) := by
        simp only [Prod.mk.injEq]; constructor
        · rintro ⟨h2, h3⟩
          exact ⟨h2, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp [im1] at hk; omega⟩⟩
        · rintro ⟨h2, h3⟩
          exact ⟨h2, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp [im1]; omega⟩⟩
      by_cases h : (y, prefixLT m i) = (u.2.1, prefixLT u.2.2 i)
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    have hshift_x : (margXPrefixLT p i (x, prefixLT m i)).toReal =
        (margXPrefixLE p im1 (x, prefixLE m im1)).toReal := by
      rw [margXPrefixLT_eq_map, margXPrefixLE_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
        tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((x, prefixLT m i) = (u.1, prefixLT u.2.2 i)) ↔
          ((x, prefixLE m im1) = (u.1, prefixLE u.2.2 im1)) := by
        simp only [Prod.mk.injEq]; constructor
        · rintro ⟨h1, h3⟩
          exact ⟨h1, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp [im1] at hk; omega⟩⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp [im1]; omega⟩⟩
      by_cases h : (x, prefixLT m i) = (u.1, prefixLT u.2.2 i)
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    -- Upper bound at any `j`: `((p(xy m_{\le j})/p(y m_{\le j})) / p(x|y)) ≤ c⁻¹ *
    -- 2^(5(M+KI))*(r+1)` (from `G3` + `hinfo_ub`).
    have hub_y : ∀ j : Fin (r + 1),
        ((margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margYPrefixLE p j (y,
          prefixLE m j)).toReal) /
          condXGivenY (margXY p) x y ≤
          (2 : ℝ) ^ (t + 5 * (Mval + K * I)) * ((r : ℝ) + 1) ^ 2 := fun j => by
      have hg3 := hG3 j
      have h1 : (margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margYPrefixLE p j (y,
        prefixLE m j)).toReal ≤
          c⁻¹ * condXGivenYM q x y m := by
        have := mul_le_mul_of_nonneg_left hg3 (inv_nonneg.mpr hc_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at this
      have h2 := div_le_div_of_nonneg_right h1 hcxy.le
      have h3 : (c⁻¹ * condXGivenYM q x y m) / condXGivenY (margXY p) x y =
          c⁻¹ * (condXGivenYM q x y m / condXGivenY (margXY p) x y) := by ring
      rw [h3] at h2
      refine h2.trans
        ((mul_le_mul_of_nonneg_left hinfo_ub.1 (inv_nonneg.mpr hc_pos.le)).trans_eq ?_)
      dsimp [c]
      rw [inv_div, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), div_inv_eq_mul]
      ring
    -- Lower bound at any `j`: `c^3 * 2^(-3t - 1) ≤ ((p(xy m_{\le j})/p(y m_{\le j})) / p(x|y))`
    -- (from `G1', G2, G4, S_K`).
    have hlb_y : ∀ j : Fin (r + 1),
        (2 : ℝ) ^ (-6 * t - 1) / ((r : ℝ) + 1) ^ 3 ≤
        ((margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margYPrefixLE p j (y,
          prefixLE m j)).toReal) /
          condXGivenY (margXY p) x y := fun j => by
      have hjp := hpre_pos j
      have hfac : ((margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margYPrefixLE p j (y,
        prefixLE m j)).toReal) /
          condXGivenY (margXY p) x y =
          ((p (x, y, m)).toReal / (q (x, y, m)).toReal) *
          (((q (x, y, m)).toReal / (margXYPrefixLE q j (x, y, prefixLE m j)).toReal) /
            ((p (x, y, m)).toReal / (margXYPrefixLE p j (x, y, prefixLE m j)).toReal)) *
          ((margYPrefixLE q j (y, prefixLE m j)).toReal / (margYPrefixLE p j (y,
            prefixLE m j)).toReal) *
          (((margXYPrefixLE q j (x, y, prefixLE m j)).toReal / (margYPrefixLE q j (y,
            prefixLE m j)).toReal) /
            condXGivenY (margXY p) x y) := by
        have h1' := hpos.1.ne'; have h2' := hpm.1.ne'; have h3' := hjp.1.ne'
        have h4' := hjp.2.2.1.ne'; have h5' := hjp.2.2.2.1.ne'; have h6' := hjp.2.2.2.2.2.ne'
        have h7' := hcxy.ne'
        field_simp
      rw [hfac]
      have hf1 : (2 : ℝ) ^ (-3 * t) ≤ (p (x, y, m)).toReal / (q (x, y, m)).toReal := by
        have hqp_le : (q (x, y, m)).toReal / (p (x, y, m)).toReal ≤ (2 : ℝ) ^ (3 * t) :=
          (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hpos.1 hpm.1)).mp
            (hS_bounds.2.trans_eq (by dsimp [t]; ring))
        rw [show (-3 : ℝ) * t = -(3 * t) by ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div,
          div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) hpos.1, one_mul, mul_comm]
        exact (div_le_iff₀ hpm.1).mp hqp_le
      have hf2 : c ≤ ((q (x, y, m)).toReal / (margXYPrefixLE q j (x, y, prefixLE m j)).toReal) /
          ((p (x, y, m)).toReal / (margXYPrefixLE p j (x, y, prefixLE m j)).toReal) :=
        (le_div_iff₀ (div_pos hpm.1 hjp.2.2.2.1)).mpr (hG4 j)
      have hf3 : c ≤
        (margYPrefixLE q j (y, prefixLE m j)).toReal / (margYPrefixLE p j (y,
          prefixLE m j)).toReal :=
        (le_div_iff₀ hjp.2.2.2.2.2).mpr (hG1' j)
      have hf4 : c ≤
        ((margXYPrefixLE q j (x, y, prefixLE m j)).toReal / (margYPrefixLE q j (y,
          prefixLE m j)).toReal) /
          condXGivenY (margXY p) x y :=
        (le_div_iff₀ hcxy).mpr (hG2 j)
      have hmul12 := mul_le_mul hf1 hf2 hc_pos.le (by positivity)
      have hmul123 := mul_le_mul hmul12 hf3 hc_pos.le (by positivity)
      have hmul1234 := mul_le_mul hmul123 hf4 hc_pos.le (by positivity)
      refine (le_trans ?_ hmul1234)
      dsimp [c]
      have hpow : (2 : ℝ) ^ (-3 * t) * (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (-t) =
        (2 : ℝ) ^ (-6 * t) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hle_exp : (2 : ℝ) ^ (-6 * t - 1) ≤ (2 : ℝ) ^ (-6 * t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have heq_c3 : (2 : ℝ) ^ (-3 * t) * ((2 : ℝ) ^ (-t) / ((r : ℝ) + 1)) *
          ((2 : ℝ) ^ (-t) / ((r : ℝ) + 1)) * ((2 : ℝ) ^ (-t) / ((r : ℝ) + 1)) =
          (2 : ℝ) ^ (-6 * t) / ((r : ℝ) + 1) ^ 3 := by
        rw [← hpow]; have hr1_ne := hr1_pos.ne'; field_simp
      rw [heq_c3]
      exact div_le_div_of_nonneg_right hle_exp (by positivity)
    -- Same upper and lower bounds for `X`!
    have hub_x : ∀ j : Fin (r + 1),
        ((margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margXPrefixLE p j (x,
          prefixLE m j)).toReal) /
          condYGivenX (margXY p) x y ≤
          (2 : ℝ) ^ (t + 5 * (Mval + K * I)) * ((r : ℝ) + 1) ^ 2 := fun j => by
      have hg3' := hG3' j
      have h1 : (margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margXPrefixLE p j (x,
        prefixLE m j)).toReal ≤
          c⁻¹ * condYGivenXM q x y m := by
        have := mul_le_mul_of_nonneg_left hg3' (inv_nonneg.mpr hc_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at this
      have h2 := div_le_div_of_nonneg_right h1 hcyx.le
      have h3 : (c⁻¹ * condYGivenXM q x y m) / condYGivenX (margXY p) x y =
          c⁻¹ * (condYGivenXM q x y m / condYGivenX (margXY p) x y) := by ring
      rw [h3] at h2
      refine h2.trans
        ((mul_le_mul_of_nonneg_left hinfo_ub.2 (inv_nonneg.mpr hc_pos.le)).trans_eq ?_)
      dsimp [c]
      rw [inv_div, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), div_inv_eq_mul]
      ring
    have hlb_x : ∀ j : Fin (r + 1),
        (2 : ℝ) ^ (-6 * t - 1) / ((r : ℝ) + 1) ^ 3 ≤
        ((margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margXPrefixLE p j (x,
          prefixLE m j)).toReal) /
          condYGivenX (margXY p) x y := fun j => by
      have hjp := hpre_pos j
      have hfac : ((margXYPrefixLE p j (x, y, prefixLE m j)).toReal / (margXPrefixLE p j (x,
        prefixLE m j)).toReal) /
          condYGivenX (margXY p) x y =
          ((p (x, y, m)).toReal / (q (x, y, m)).toReal) *
          (((q (x, y, m)).toReal / (margXYPrefixLE q j (x, y, prefixLE m j)).toReal) /
            ((p (x, y, m)).toReal / (margXYPrefixLE p j (x, y, prefixLE m j)).toReal)) *
          ((margXPrefixLE q j (x, prefixLE m j)).toReal / (margXPrefixLE p j (x,
            prefixLE m j)).toReal) *
          (((margXYPrefixLE q j (x, y, prefixLE m j)).toReal / (margXPrefixLE q j (x,
            prefixLE m j)).toReal) /
            condYGivenX (margXY p) x y) := by
        have h1' := hpos.1.ne'; have h2' := hpm.1.ne'; have h3' := hjp.1.ne'
        have h4' := hjp.2.1.ne'; have h5' := hjp.2.2.2.1.ne'; have h6' := hjp.2.2.2.2.1.ne'
        have h7' := hcyx.ne'
        field_simp
      rw [hfac]
      have hf1 : (2 : ℝ) ^ (-3 * t) ≤ (p (x, y, m)).toReal / (q (x, y, m)).toReal := by
        have hqp_le : (q (x, y, m)).toReal / (p (x, y, m)).toReal ≤ (2 : ℝ) ^ (3 * t) :=
          (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hpos.1 hpm.1)).mp
            (hS_bounds.2.trans_eq (by dsimp [t]; ring))
        rw [show (-3 : ℝ) * t = -(3 * t) by ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div,
          div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) hpos.1, one_mul, mul_comm]
        exact (div_le_iff₀ hpm.1).mp hqp_le
      have hf2 := (le_div_iff₀ (div_pos hpm.1 hjp.2.2.2.1)).mpr (hG4 j)
      have hf3 := (le_div_iff₀ hjp.2.2.2.2.1).mpr (hG1 j)
      have hf4 := (le_div_iff₀ hcyx).mpr (hG2' j)
      have hmul1234 := mul_le_mul (mul_le_mul (mul_le_mul hf1 hf2 hc_pos.le (by positivity))
        hf3 hc_pos.le (by positivity)) hf4 hc_pos.le (by positivity)
      refine le_trans ?_ hmul1234
      have hpow : (2 : ℝ) ^ (-3 * t) * (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (-t) =
        (2 : ℝ) ^ (-6 * t) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hle_exp : (2 : ℝ) ^ (-6 * t - 1) ≤ (2 : ℝ) ^ (-6 * t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have heq_c3 : (2 : ℝ) ^ (-3 * t) * ((2 : ℝ) ^ (-t) / ((r : ℝ) + 1)) *
          ((2 : ℝ) ^ (-t) / ((r : ℝ) + 1)) * ((2 : ℝ) ^ (-t) / ((r : ℝ) + 1)) =
          (2 : ℝ) ^ (-6 * t) / ((r : ℝ) + 1) ^ 3 := by
        rw [← hpow]; have hr1_ne := hr1_pos.ne'; field_simp
      rw [heq_c3]
      exact div_le_div_of_nonneg_right hle_exp (by positivity)
    -- Divide `hub` at `i` by `hlb` at `im1`!
    have hexp_le : (t + 5 * (Mval + K * I)) - (-6 * t - 1) ≤ 14 * (Mval + K * I) := by
      have hIt : I * t = Mval + K * I := by dsimp [t]; field_simp
      have ht_nn : 0 ≤ t := div_nonneg (by nlinarith only [hM_nn, hK, hI_pos]) hI_pos.le
      have ht_le : t ≤ Mval + K * I := by nlinarith only [hIt, hI, ht_nn]
      have h1_le : (1 : ℝ) ≤ Mval + K * I := by nlinarith only [hM_nn, hK, hI]
      linarith only [ht_le, h1_le]
    have hpow_le : (2 : ℝ) ^ (t + 5 * (Mval + K * I)) / (2 : ℝ) ^ (-6 * t - 1) ≤
        (2 : ℝ) ^ (14 * (Mval + K * I)) := by
      rw [← Real.rpow_sub (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hip := hpre_pos i; have him := hpre_pos im1
    constructor
    · have hdiv_eq : condMsgGivenXY p i x y m / condMsgGivenY p i y m =
          (((margXYPrefixLE p i (x, y, prefixLE m i)).toReal / (margYPrefixLE p i (y,
            prefixLE m i)).toReal) /
            condXGivenY (margXY p) x y) /
          (((margXYPrefixLE p im1 (x, y, prefixLE m im1)).toReal / (margYPrefixLE p im1 (y,
            prefixLE m im1)).toReal) /
            condXGivenY (margXY p) x y) := by
        simp_rw [condMsgGivenXY_eq_div, condMsgGivenY_eq_div]
        rw [hshift_xy, hshift_y]
        have h1' := hip.2.2.2.1.ne'; have h2' := hip.2.2.2.2.2.ne'
        have h3' := him.2.2.2.1.ne'; have h4' := him.2.2.2.2.2.ne'
        have h5' := hcxy.ne'
        field_simp
      have hpy_pos : 0 < condMsgGivenY p i y m := by
        simp_rw [condMsgGivenY_eq_div]; rw [hshift_y]; exact div_pos hip.2.2.2.2.2 him.2.2.2.2.2
      rw [← div_le_iff₀ hpy_pos, hdiv_eq]
      refine (div_le_div₀ (by positivity) (hub_y i) (by positivity) (hlb_y im1)).trans ?_
      have hsimp : (2 : ℝ) ^ (t + 5 * (Mval + K * I)) * ((r : ℝ) + 1) ^ 2 /
          ((2 : ℝ) ^ (-6 * t - 1) / ((r : ℝ) + 1) ^ 3) =
          ((2 : ℝ) ^ (t + 5 * (Mval + K * I)) / (2 : ℝ) ^ (-6 * t - 1)) * ((r : ℝ) + 1) ^ 5 := by
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]; congr 1; ring
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    · have hdiv_eq : condMsgGivenXY p i x y m / condMsgGivenX p i x m =
          (((margXYPrefixLE p i (x, y, prefixLE m i)).toReal / (margXPrefixLE p i (x,
            prefixLE m i)).toReal) /
            condYGivenX (margXY p) x y) /
          (((margXYPrefixLE p im1 (x, y, prefixLE m im1)).toReal / (margXPrefixLE p im1 (x,
            prefixLE m im1)).toReal) /
            condYGivenX (margXY p) x y) := by
        simp_rw [condMsgGivenXY_eq_div, condMsgGivenX_eq_div]
        rw [hshift_xy, hshift_x]
        have h1' := hip.2.2.2.1.ne'; have h2' := hip.2.2.2.2.1.ne'
        have h3' := him.2.2.2.1.ne'; have h4' := him.2.2.2.2.1.ne'
        have h5' := hcyx.ne'
        field_simp
      have hpx_pos : 0 < condMsgGivenX p i x m := by
        simp_rw [condMsgGivenX_eq_div]; rw [hshift_x]; exact div_pos hip.2.2.2.2.1 him.2.2.2.2.1
      rw [← div_le_iff₀ hpx_pos, hdiv_eq]
      refine (div_le_div₀ (by positivity) (hub_x i) (by positivity) (hlb_x im1)).trans ?_
      have hsimp : (2 : ℝ) ^ (t + 5 * (Mval + K * I)) * ((r : ℝ) + 1) ^ 2 /
          ((2 : ℝ) ^ (-6 * t - 1) / ((r : ℝ) + 1) ^ 3) =
          ((2 : ℝ) ^ (t + 5 * (Mval + K * I)) / (2 : ℝ) ^ (-6 * t - 1)) * ((r : ℝ) + 1) ^ 5 := by
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]; congr 1; ring
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)

/-- **Claim (`claim:R-dense-in-S`, `consequences.tex:153-235`)**:
For any `r`-round protocol distribution `p`, `I ≥ 1`, `K ≥ 3`, and `marginalInfoDist I q p f ≤ Mval`
(with `q/p = g₁ * g₂`), we have
`q(T_K^c | S_K) ≤ 22 * 2^(-(Mval + K*I)/I)`. -/
theorem claim_R_dense_in_S {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {g₁ : X → Transcript M → ℝ} {g₂ : Y → Transcript M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 3 ≤ K)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (q.toOuterMeasure ((setTRounds p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal /
      (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal ≤
        22 * (2 : ℝ) ^ (-(Mval + K * I) / I) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  have hM_nn : 0 ≤ Mval := marginalInfoDist_nonneg (by linarith) hM
  have hI_pos : 0 < I := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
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
  let c : ℝ := (2 : ℝ) ^ (-t) / ((r : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  -- Define the 7 good sets `G1, G1', G2, G2', G3, G3', G4` (following `consequences.tex:169-175`,
  -- with `p(ym_{\le i})` in `G1'`).
  let G1 : Set (X × Y × Transcript M) := { u | ∀ i : Fin (r + 1),
    c * (margXPrefixLE p i (u.1, prefixLE u.2.2 i)).toReal ≤
      (margXPrefixLE q i (u.1, prefixLE u.2.2 i)).toReal }
  let G1' : Set (X × Y × Transcript M) := { u | ∀ i : Fin (r + 1),
    c * (margYPrefixLE p i (u.2.1, prefixLE u.2.2 i)).toReal ≤
      (margYPrefixLE q i (u.2.1, prefixLE u.2.2 i)).toReal }
  let G2 : Set (X × Y × Transcript M) := { u | ∀ i : Fin (r + 1),
    c * condXGivenY (margXY p) u.1 u.2.1 ≤
      (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
        (margYPrefixLE q i (u.2.1, prefixLE u.2.2 i)).toReal }
  let G2' : Set (X × Y × Transcript M) := { u | ∀ i : Fin (r + 1),
    c * condYGivenX (margXY p) u.1 u.2.1 ≤
      (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
        (margXPrefixLE q i (u.1, prefixLE u.2.2 i)).toReal }
  let G3 : Set (X × Y × Transcript M) := { u | ∀ i : Fin (r + 1),
    c * ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
        (margYPrefixLE p i (u.2.1, prefixLE u.2.2 i)).toReal) ≤
      condXGivenYM q u.1 u.2.1 u.2.2 }
  let G3' : Set (X × Y × Transcript M) := { u | ∀ i : Fin (r + 1),
    c * ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
        (margXPrefixLE p i (u.1, prefixLE u.2.2 i)).toReal) ≤
      condYGivenXM q u.1 u.2.1 u.2.2 }
  -- Note: `q(m_{>i} | xy m_{\le i}) = q(xym) / q(xy m_{\le i})`, and `G4` bounds `q(m_{\ge i} | xy
  -- m_{<i})`.
  -- For `q(m_{>i} | xy m_{\le i}) / p(m_{>i} | xy m_{\le i})`: that's `G4` at `i+1` (or `1` when `i
  -- = r`)!
  let G4 : Set (X × Y × Transcript M) := { u | ∀ i : Fin (r + 1),
    c * ((p u).toReal / (margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal) ≤
      (q u).toReal / (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal }
  -- Wait: check `G1^c, G1'^c, G2^c, G2'^c, G3^c, G3'^c, G4^c` all have `q`-measure `≤ 2^(-t)`!
  -- Because each is a union over `i : Fin (r + 1)` of a set of `q`-measure `≤ c = 2^(-t) / (r +
  -- 1)`!
  have hG1c : (q.toOuterMeasure G1ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G1ᶜ ⊆ ⋃ i : Fin (r + 1), { u | (margXPrefixLE q i (u.1, prefixLE u.2.2 i)).toReal <
        c * (margXPrefixLE p i (u.1, prefixLE u.2.2 i)).toReal } := by
      intro u hu; simp only [G1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hu
      obtain ⟨i, hi⟩ := hu; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
      (q_measure_iUnion_fin_le q _ fun i => ?_)
    -- Measure under `q` equals measure under `margXPrefixLE q i`!
    let E : Set (X × PrefixLE M i) :=
      { a | (margXPrefixLE q i a).toReal < c * (margXPrefixLE p i a).toReal }
    have hmap : (q.toOuterMeasure { u | (margXPrefixLE q i (u.1, prefixLE u.2.2 i)).toReal <
        c * (margXPrefixLE p i (u.1, prefixLE u.2.2 i)).toReal }).toReal =
        ((margXPrefixLE q i).toOuterMeasure E).toReal := by
      rw [margXPrefixLE_eq_map, PMF.toOuterMeasure_map_apply]; rfl
    rw [hmap]
    exact q_measure_lt_of_ratio (margXPrefixLE q i) (fun a => (margXPrefixLE p i a).toReal)
      (fun _ => ENNReal.toReal_nonneg) (le_of_eq (PMF.sum_toReal _)) hc_pos.le
  have hG1'c : (q.toOuterMeasure G1'ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsub : G1'ᶜ ⊆ ⋃ i : Fin (r +
      1), { u | (margYPrefixLE q i (u.2.1, prefixLE u.2.2 i)).toReal <
        c * (margYPrefixLE p i (u.2.1, prefixLE u.2.2 i)).toReal } := by
      intro u hu; simp only [G1', Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hu
      obtain ⟨i, hi⟩ := hu; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
      (q_measure_iUnion_fin_le q _ fun i => ?_)
    let E : Set (Y × PrefixLE M i) :=
      { a | (margYPrefixLE q i a).toReal < c * (margYPrefixLE p i a).toReal }
    have hmap : (q.toOuterMeasure { u | (margYPrefixLE q i (u.2.1, prefixLE u.2.2 i)).toReal <
        c * (margYPrefixLE p i (u.2.1, prefixLE u.2.2 i)).toReal }).toReal =
        ((margYPrefixLE q i).toOuterMeasure E).toReal := by
      rw [margYPrefixLE_eq_map, PMF.toOuterMeasure_map_apply]; rfl
    rw [hmap]
    exact q_measure_lt_of_ratio (margYPrefixLE q i) (fun a => (margYPrefixLE p i a).toReal)
      (fun _ => ENNReal.toReal_nonneg) (le_of_eq (PMF.sum_toReal _)) hc_pos.le
  have hG2c : (q.toOuterMeasure G2ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsame : (q.toOuterMeasure G2ᶜ).toReal = (q.toOuterMeasure (G2ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hsub : G2ᶜ ∩ q.support ⊆ ⋃ i : Fin (r + 1), ({ u |
        (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margYPrefixLE q i (u.2.1, prefixLE u.2.2 i)).toReal <
        c * condXGivenY (margXY p) u.1 u.2.1 } ∩ q.support) := by
      rw [← Set.iUnion_inter]
      intro u ⟨hu, huq⟩; simp only [G2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_le] at hu
      obtain ⟨i, hi⟩ := hu; exact ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, huq⟩
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
      (q_measure_iUnion_fin_le q _ fun i => ?_)
    let E : Set (X × Y × PrefixLE M i) := { a | (margXYPrefixLE q i a).toReal <
      c * ((margYPrefixLE q i (a.2.1, a.2.2)).toReal * condXGivenY (margXY p) a.1 a.2.1) }
    have hsub_i : { u : X × Y × Transcript M |
        (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margYPrefixLE q i (u.2.1, prefixLE u.2.2 i)).toReal <
        c * condXGivenY (margXY p) u.1 u.2.1 } ∩ q.support ⊆ (fun u => (u.1, u.2.1,
          prefixLE u.2.2 i)) ⁻¹' E := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hmem ⊢
      have hpos : 0 < (margYPrefixLE q i (y, prefixLE m i)).toReal := by
        have hle : (q (x, y, m)).toReal ≤ (margYPrefixLE q i (y, prefixLE m i)).toReal := by
          rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)
        exact lt_of_lt_of_le ((pmf_toReal_pos_iff q _).mpr huq) hle
      have := (div_lt_iff₀ hpos).mp hmem; linarith
    have hmap : (q.toOuterMeasure ((fun u => (u.1, u.2.1, prefixLE u.2.2 i)) ⁻¹' E)).toReal =
        ((margXYPrefixLE q i).toOuterMeasure E).toReal := by
      rw [margXYPrefixLE_eq_map, PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (q.toOuterMeasure.mono hsub_i)).trans ?_
    rw [hmap]
    refine q_measure_lt_of_ratio (margXYPrefixLE q i) _ (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ?_ hc_pos.le
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_x : ∀ y pre, (∑ x : X, (margYPrefixLE q i (y,
      pre)).toReal * condXGivenY (margXY p) x y) ≤
        (margYPrefixLE q i (y, pre)).toReal := by
      intro y pre; rw [← Finset.mul_sum]; refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hy : ((margXY p).map Prod.snd y).toReal = 0
      · simp only [condXGivenY_eq_div, hy, div_zero, Finset.sum_const_zero, zero_le_one]
      · simp_rw [condXGivenY_eq_div]
        rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy))]
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
        · exact le_of_eq (Finset.sum_congr rfl fun x _ => by simp)
        · intro y' _ hy'; exact Finset.sum_eq_zero fun x _ => by simp [hy'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    calc
      (∑ x : X, ∑ y : Y, ∑ pre : PrefixLE M i, (margYPrefixLE q i (y,
        pre)).toReal * condXGivenY (margXY p) x y) =
          ∑ y : Y, ∑ pre : PrefixLE M i, ∑ x : X, (margYPrefixLE q i (y,
            pre)).toReal * condXGivenY (margXY p) x y := by
        calc
          _ = ∑ x : X, ∑ pre : PrefixLE M i, ∑ y : Y, (margYPrefixLE q i (y,
            pre)).toReal * condXGivenY (margXY p) x y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ pre : PrefixLE M i, ∑ x : X, ∑ y : Y, (margYPrefixLE q i (y,
            pre)).toReal * condXGivenY (margXY p) x y :=
            Finset.sum_comm
          _ = ∑ pre : PrefixLE M i, ∑ y : Y, ∑ x : X, (margYPrefixLE q i (y,
            pre)).toReal * condXGivenY (margXY p) x y :=
            Finset.sum_congr rfl fun pre _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ y : Y, ∑ pre : PrefixLE M i, (margYPrefixLE q i (y, pre)).toReal :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun pre _ => hsum_x y pre
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  have hG2'c : (q.toOuterMeasure G2'ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsame : (q.toOuterMeasure G2'ᶜ).toReal = (q.toOuterMeasure (G2'ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hsub : G2'ᶜ ∩ q.support ⊆ ⋃ i : Fin (r + 1), ({ u |
        (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margXPrefixLE q i (u.1, prefixLE u.2.2 i)).toReal <
        c * condYGivenX (margXY p) u.1 u.2.1 } ∩ q.support) := by
      rw [← Set.iUnion_inter]
      intro u ⟨hu, huq⟩; simp only [G2', Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_le] at hu
      obtain ⟨i, hi⟩ := hu; exact ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, huq⟩
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
      (q_measure_iUnion_fin_le q _ fun i => ?_)
    let E : Set (X × Y × PrefixLE M i) := { a | (margXYPrefixLE q i a).toReal <
      c * ((margXPrefixLE q i (a.1, a.2.2)).toReal * condYGivenX (margXY p) a.1 a.2.1) }
    have hsub_i : { u : X × Y × Transcript M |
        (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margXPrefixLE q i (u.1, prefixLE u.2.2 i)).toReal <
        c * condYGivenX (margXY p) u.1 u.2.1 } ∩ q.support ⊆ (fun u => (u.1, u.2.1,
          prefixLE u.2.2 i)) ⁻¹' E := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hmem ⊢
      have hpos : 0 < (margXPrefixLE q i (x, prefixLE m i)).toReal := by
        have hle : (q (x, y, m)).toReal ≤ (margXPrefixLE q i (x, prefixLE m i)).toReal := by
          rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)
        exact lt_of_lt_of_le ((pmf_toReal_pos_iff q _).mpr huq) hle
      have := (div_lt_iff₀ hpos).mp hmem; linarith
    have hmap : (q.toOuterMeasure ((fun u => (u.1, u.2.1, prefixLE u.2.2 i)) ⁻¹' E)).toReal =
        ((margXYPrefixLE q i).toOuterMeasure E).toReal := by
      rw [margXYPrefixLE_eq_map, PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (q.toOuterMeasure.mono hsub_i)).trans ?_
    rw [hmap]
    refine q_measure_lt_of_ratio (margXYPrefixLE q i) _ (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      ?_ hc_pos.le
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_y : ∀ x pre, (∑ y : Y, (margXPrefixLE q i (x,
      pre)).toReal * condYGivenX (margXY p) x y) ≤
        (margXPrefixLE q i (x, pre)).toReal := by
      intro x pre; rw [← Finset.mul_sum]; refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hx : ((margXY p).map Prod.fst x).toReal = 0
      · simp only [condYGivenX_eq_div, hx, div_zero, Finset.sum_const_zero, zero_le_one]
      · simp_rw [condYGivenX_eq_div]
        rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx))]
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · exact le_of_eq (Finset.sum_congr rfl fun y _ => by simp)
        · intro x' _ hx'; exact Finset.sum_eq_zero fun y _ => by simp [hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    calc
      (∑ x : X, ∑ y : Y, ∑ pre : PrefixLE M i, (margXPrefixLE q i (x,
        pre)).toReal * condYGivenX (margXY p) x y) =
          ∑ x : X, ∑ pre : PrefixLE M i, ∑ y : Y, (margXPrefixLE q i (x,
            pre)).toReal * condYGivenX (margXY p) x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ∑ x : X, ∑ pre : PrefixLE M i, (margXPrefixLE q i (x, pre)).toReal :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun pre _ => hsum_y x pre
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  have hG3c : (q.toOuterMeasure G3ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsame : (q.toOuterMeasure G3ᶜ).toReal = (q.toOuterMeasure (G3ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hsub : G3ᶜ ∩ q.support ⊆ ⋃ i : Fin (r + 1), ({ u | condXGivenYM q u.1 u.2.1 u.2.2 <
        c * ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margYPrefixLE p i (u.2.1, prefixLE u.2.2 i)).toReal) } ∩ q.support) := by
      rw [← Set.iUnion_inter]
      intro u ⟨hu, huq⟩; simp only [G3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_le] at hu
      obtain ⟨i, hi⟩ := hu; exact ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, huq⟩
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
      (q_measure_iUnion_fin_le q _ fun i => ?_)
    have hsub_i : { u : X × Y × Transcript M | condXGivenYM q u.1 u.2.1 u.2.2 <
        c * ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margYPrefixLE p i (u.2.1, prefixLE u.2.2 i)).toReal) } ∩ q.support ⊆
        { u | (q u).toReal < c * ((margYM q (u.2.1, u.2.2)).toReal *
          ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
            (margYPrefixLE p i (u.2.1, prefixLE u.2.2 i)).toReal)) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩; simp only [Set.mem_ofPred_eq] at hmem ⊢
      have hpos : 0 < (margYM q (y, m)).toReal := (marg_pos_of_mem_support huq).2.2.2.2.2.2
      simp_rw [condXGivenYM_eq_div] at hmem; have := (div_lt_iff₀ hpos).mp hmem; linarith
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (q.toOuterMeasure.mono hsub_i)).trans
      (q_measure_lt_of_ratio q _ (fun _ =>
        mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        ?_ hc_pos.le)
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_x : ∀ y m, (∑ x : X, (margYM q (y, m)).toReal *
        ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal /
          (margYPrefixLE p i (y, prefixLE m i)).toReal)) ≤ (margYM q (y, m)).toReal := by
      intro y m; rw [← Finset.mul_sum]; refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hden : (margYPrefixLE p i (y, prefixLE m i)).toReal = 0
      · simp [hden]
      · rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden))]
        rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
        have hr : ∀ x, (margXYPrefixLE p i (x, y, prefixLE m i)).toReal =
            ∑ u : X × Y × Transcript M, if (x, y, prefixLE m i) =
              (u.1, u.2.1, prefixLE u.2.2 i) then (p u).toReal else 0 :=
          fun x => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hr]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : (y, prefixLE m i) = (u.2.1, prefixLE u.2.2 i)
        · rw [Finset.sum_eq_single u.1]
          · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
          have hne : (x, y, prefixLE m i) ≠ (u.1, u.2.1, prefixLE u.2.2 i) := by
            intro h; exact hu (by simp only [Prod.mk.injEq] at h ⊢; exact h.2)
          simp [hne]
    calc
      (∑ x : X, ∑ y : Y, ∑ m : Transcript M, (margYM q (y, m)).toReal *
          ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal / (margYPrefixLE p i (y,
            prefixLE m i)).toReal)) =
          ∑ y : Y, ∑ m : Transcript M, ∑ x : X, (margYM q (y, m)).toReal *
            ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal / (margYPrefixLE p i (y,
              prefixLE m i)).toReal) := by
        calc
          _ = ∑ x : X, ∑ m : Transcript M, ∑ y : Y, _ :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ m : Transcript M, ∑ x : X, ∑ y : Y, _ := Finset.sum_comm
          _ = ∑ m : Transcript M, ∑ y : Y, ∑ x : X, _ :=
            Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ ≤ ∑ y : Y, ∑ m : Transcript M, (margYM q (y, m)).toReal :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => hsum_x y m
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  have hG3'c : (q.toOuterMeasure G3'ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsame : (q.toOuterMeasure G3'ᶜ).toReal = (q.toOuterMeasure (G3'ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hsub : G3'ᶜ ∩ q.support ⊆ ⋃ i : Fin (r + 1), ({ u | condYGivenXM q u.1 u.2.1 u.2.2 <
        c * ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margXPrefixLE p i (u.1, prefixLE u.2.2 i)).toReal) } ∩ q.support) := by
      rw [← Set.iUnion_inter]
      intro u ⟨hu, huq⟩; simp only [G3', Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_le] at hu
      obtain ⟨i, hi⟩ := hu; exact ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, huq⟩
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
      (q_measure_iUnion_fin_le q _ fun i => ?_)
    have hsub_i : { u : X × Y × Transcript M | condYGivenXM q u.1 u.2.1 u.2.2 <
        c * ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
          (margXPrefixLE p i (u.1, prefixLE u.2.2 i)).toReal) } ∩ q.support ⊆
        { u | (q u).toReal < c * ((margXM q (u.1, u.2.2)).toReal *
          ((margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal /
            (margXPrefixLE p i (u.1, prefixLE u.2.2 i)).toReal)) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩; simp only [Set.mem_ofPred_eq] at hmem ⊢
      have hpos : 0 < (margXM q (x, m)).toReal := (marg_pos_of_mem_support huq).2.2.2.2.2.1
      simp_rw [condYGivenXM_eq_div] at hmem; have := (div_lt_iff₀ hpos).mp hmem; linarith
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (q.toOuterMeasure.mono hsub_i)).trans
      (q_measure_lt_of_ratio q _ (fun _ =>
        mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        ?_ hc_pos.le)
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum_y : ∀ x m, (∑ y : Y, (margXM q (x, m)).toReal *
        ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal /
          (margXPrefixLE p i (x, prefixLE m i)).toReal)) ≤ (margXM q (x, m)).toReal := by
      intro x m; rw [← Finset.mul_sum]; refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      by_cases hden : (margXPrefixLE p i (x, prefixLE m i)).toReal = 0
      · simp [hden]
      · rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden))]
        rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
        have hr : ∀ y, (margXYPrefixLE p i (x, y, prefixLE m i)).toReal =
            ∑ u : X × Y × Transcript M, if (x, y, prefixLE m i) =
              (u.1, u.2.1, prefixLE u.2.2 i) then (p u).toReal else 0 :=
          fun y => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hr]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : (x, prefixLE m i) = (u.1, prefixLE u.2.2 i)
        · rw [Finset.sum_eq_single u.2.1]
          · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
          have hne : (x, y, prefixLE m i) ≠ (u.1, u.2.1, prefixLE u.2.2 i) := by
            intro h; exact hu (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)
          simp [hne]
    calc
      (∑ x : X, ∑ y : Y, ∑ m : Transcript M, (margXM q (x, m)).toReal *
          ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal / (margXPrefixLE p i (x,
            prefixLE m i)).toReal)) =
          ∑ x : X, ∑ m : Transcript M, ∑ y : Y, (margXM q (x, m)).toReal *
            ((margXYPrefixLE p i (x, y, prefixLE m i)).toReal / (margXPrefixLE p i (x,
              prefixLE m i)).toReal) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ∑ x : X, ∑ m : Transcript M, (margXM q (x, m)).toReal :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ => hsum_y x m
      _ = 1 := (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _)
  have hG4c : (q.toOuterMeasure G4ᶜ).toReal ≤ (2 : ℝ) ^ (-t) := by
    have hsame : (q.toOuterMeasure G4ᶜ).toReal = (q.toOuterMeasure (G4ᶜ ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    have hsub : G4ᶜ ∩ q.support ⊆ ⋃ i : Fin (r + 1), ({ u |
        (q u).toReal / (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal <
        c * ((p u).toReal / (margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal) } ∩
        q.support) := by
      rw [← Set.iUnion_inter]
      intro u ⟨hu, huq⟩; simp only [G4, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
        not_le] at hu
      obtain ⟨i, hi⟩ := hu; exact ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, huq⟩
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub)).trans
      (q_measure_iUnion_fin_le q _ fun i => ?_)
    have hsub_i : { u : X × Y × Transcript M |
        (q u).toReal / (margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal <
        c * ((p u).toReal / (margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal) } ∩
        q.support ⊆
        { u | (q u).toReal < c * ((margXYPrefixLE q i (u.1, u.2.1, prefixLE u.2.2 i)).toReal *
          ((p u).toReal / (margXYPrefixLE p i (u.1, u.2.1, prefixLE u.2.2 i)).toReal)) } := by
      intro ⟨x, y, m⟩ ⟨hmem, huq⟩; simp only [Set.mem_ofPred_eq] at hmem ⊢
      have hpos : 0 < (margXYPrefixLE q i (x, y, prefixLE m i)).toReal := by
        have hle : (q (x, y, m)).toReal ≤ (margXYPrefixLE q i (x, y, prefixLE m i)).toReal := by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)
        exact lt_of_lt_of_le ((pmf_toReal_pos_iff q _).mpr huq) hle
      have := (div_lt_iff₀ hpos).mp hmem; linarith
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (q.toOuterMeasure.mono hsub_i)).trans
      (q_measure_lt_of_ratio q _ (fun _ =>
        mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        ?_ hc_pos.le)
    -- Sum over `u` by grouping into fibers of `proj u = (u.1, u.2.1, prefixLE u.2.2 i)`!
    let proj : X × Y × Transcript M → X × Y × PrefixLE M i :=
      fun u => (u.1, u.2.1, prefixLE u.2.2 i)
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t :=
      Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc
      (∑ a : X × Y × PrefixLE M i, ∑ u ∈ Finset.univ.filter (fun u => proj u = a),
          (margXYPrefixLE q i (proj u)).toReal *
            ((p u).toReal / (margXYPrefixLE p i (proj u)).toReal)) ≤
          ∑ a : X × Y × PrefixLE M i, (margXYPrefixLE q i a).toReal := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hcongr : (∑ u ∈ Finset.univ.filter (fun u => proj u = a),
            (margXYPrefixLE q i (proj u)).toReal *
              ((p u).toReal / (margXYPrefixLE p i (proj u)).toReal)) =
            (margXYPrefixLE q i a).toReal *
              (∑ u ∈ Finset.univ.filter (fun u => proj u = a),
                (p u).toReal / (margXYPrefixLE p i a).toReal) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        rw [hcongr]
        refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
        by_cases hden : (margXYPrefixLE p i a).toReal = 0
        · simp [hden]
        · rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden))]
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
          exact le_of_eq (Finset.sum_congr rfl fun u _ => by
            by_cases h : proj u = a
            · simp [proj, h]
            · have hne : a ≠ proj u := fun hc => h hc.symm
              simp [proj, h, hne])
      _ = 1 := PMF.sum_toReal _
  have hT_sub : G1 ∩ G1' ∩ G2 ∩ G2' ∩ G3 ∩ G3' ∩ G4 ∩ setS g₁ g₂ I Mval K ∩ q.support ⊆
      setTRounds p I Mval K :=
    fun ⟨_, _, _⟩ ⟨⟨⟨⟨⟨⟨⟨⟨hG1, hG1'⟩, hG2⟩, hG2'⟩, hG3⟩, hG3'⟩, hG4⟩, hS⟩, hmem⟩ =>
      claim_R_dense_in_S_pointwise hp hg hI hK hM hG1 hG1' hG2 hG2' hG3 hG3' hG4 hS hmem
  have hqS_ge : (5 / 8 : ℝ) ≤ (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal :=
    claim_q_S_ge_five_eighths hg hI hK hM
  have hnum : (q.toOuterMeasure ((setTRounds p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
      7 * (2 : ℝ) ^ (-t) := by
    have hsub : (setTRounds p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K ∩ q.support ⊆
        G1ᶜ ∪ G1'ᶜ ∪ G2ᶜ ∪ G2'ᶜ ∪ G3ᶜ ∪ G3'ᶜ ∪ G4ᶜ := by
      intro u ⟨⟨huT, huS⟩, huq⟩; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact huT (hT_sub ⟨⟨⟨⟨⟨⟨⟨⟨hnot.1.1.1.1.1.1, hnot.1.1.1.1.1.2⟩, hnot.1.1.1.1.2⟩,
        hnot.1.1.1.2⟩, hnot.1.1.2⟩, hnot.1.2⟩, hnot.2⟩, huS⟩, huq⟩)
    have hsame : (q.toOuterMeasure ((setTRounds p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal =
        (q.toOuterMeasure
          ((setTRounds p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K ∩ q.support)).toReal := by
      congr 1; exact q.toOuterMeasure_apply_eq_of_inter_support_eq (by ext u; simp)
    rw [hsame]
    refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (q.toOuterMeasure.mono hsub)).trans ?_
    have hu7 : ∀ (A B : Set (X × Y × Transcript M)),
        (q.toOuterMeasure (A ∪ B)).toReal ≤
          (q.toOuterMeasure A).toReal + (q.toOuterMeasure B).toReal := by
      intro A B
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h1 : u ∈ A <;> by_cases h2 : u ∈ B <;>
        simp [h1, h2, Set.mem_union]
    have h1 := hu7 (G1ᶜ ∪ G1'ᶜ ∪ G2ᶜ ∪ G2'ᶜ ∪ G3ᶜ ∪ G3'ᶜ) G4ᶜ
    have h2 := hu7 (G1ᶜ ∪ G1'ᶜ ∪ G2ᶜ ∪ G2'ᶜ ∪ G3ᶜ) G3'ᶜ
    have h3 := hu7 (G1ᶜ ∪ G1'ᶜ ∪ G2ᶜ ∪ G2'ᶜ) G3ᶜ
    have h4 := hu7 (G1ᶜ ∪ G1'ᶜ ∪ G2ᶜ) G2'ᶜ
    have h5 := hu7 (G1ᶜ ∪ G1'ᶜ) G2ᶜ
    have h6 := hu7 G1ᶜ G1'ᶜ
    linarith only [h1, h2, h3, h4, h5, h6, hG1c, hG1'c, hG2c, hG2'c, hG3c, hG3'c, hG4c]
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) (-t)
  have hdiv := div_le_div₀ (by linarith only [h2t_pos]) hnum (by norm_num) hqS_ge
  have hneg : -(Mval + K * I) / I = -t := by dsimp [t]; ring
  rw [hneg]
  linarith only [hdiv, h2t_pos]

end ConsequencesRounds

end Papers.arxiv_2312_03076
