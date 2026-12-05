module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio Arizmendi, Daniel Perales, "A
   Berry-Essen Type Theorem for Finite Free Convolution", arXiv:2310.15485v1,
   https://arxiv.org/abs/2310.15485. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15485.BerryEsseenUpper

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Asymptotic Real-Rootedness, Berry--Esseen Lower Bound, and Concrete Witnesses

This module formalizes Propositions 3.4 and 3.5, Remark 3.6, and explicit non-vacuity and
errata-counterexample witnesses for Octavio Arizmendi and Daniel Perales,
*A Berry-Esseen Type Theorem for Finite Free Convolution* (`arXiv:2310.15485`):

1. **Asymptotic simple real-rootedness of fractional convolution powers (Proposition 3.4)**:
   for every degree $d \ge 2$ and every monic degree-$d$ polynomial $p$
   with $\kappa_2(p) > 0$ (in particular, every monic real-rooted degree-$d$ polynomial not
   concentrated at a single point $(X - c)^d$, as well as $d = 1$ with $p \ne X$), there exists
   $T > 0$ such that for every real $t > T$, $p^{\boxplus_d t}$ splits completely over $\mathbb{R}$
   into $d$ distinct simple real roots.
2. **Sharp $n^{-1/2}$ Berry--Esseen lower bound (Proposition 3.5)**: when $\kappa_1(p) = 0$,
   $\kappa_2(p) = 1$, and $\alpha = |m_3(p)| \ne 0$,
   $$L\bigl(D_{1/\sqrt{n}}(p^{\boxplus_d n}), D_{1/\sqrt{d}}(H_d)\bigr) \ge
     \frac{\alpha}{3 d \sqrt{n}}$$
   in the sub-atomic regime $\alpha < 3\sqrt{n}$ (including all $n \ge 1$ when $d = 3$, and all
   $n > d / 9$ for every $d \ge 2$), with unconditional lower bound
   $\min\bigl(\frac{1}{d}, \frac{\alpha}{3 d \sqrt{n}}\bigr)$ for all $n \ge 1$.
3. **Joint intended-domain non-vacuity witness & Theorem 1.1 errata counterexample**:
   * $p_0(X) = X^3 - X - \frac{1}{6}$ ($d = 3$) is monic, splits into $3$ distinct real roots,
     satisfies $\kappa_1(p_0) = 0$, $\kappa_2(p_0) = 1$, and $m_3(p_0) = \frac{1}{2} \ne 0$, and
     simultaneously verifies both the upper and lower Berry--Esseen bounds for all $n \ge 1$.
   * $p_1(X) = X^2 - 1$ ($d = 2$) is monic real-rooted with $m_1(p_1) = 0$ and $m_2(p_1) = 1$, yet
     $L(D_{1/\sqrt{n}}(p_1^{\boxplus_2 n}), D_{1/\sqrt{2}}(H_2)) = 1 - \frac{1}{\sqrt{2}} > 0$ for
     all $n \ge 1$, demonstrating why Theorem 1.1 requires $\kappa_2(p) = 1$ ($m_2(p) = (d-1)/d$).

## Main declarations

* `Papers.arxiv_2310_15485.exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos`
  and `Papers.arxiv_2310_15485.exists_threshold_simple_real_roots_of_ne_X_sub_C_pow`:
  Proposition 3.4.
* `Papers.arxiv_2310_15485.berryEsseen_lower_bound_subatomic`,
  `Papers.arxiv_2310_15485.berryEsseen_lower_bound_deg_three`, and
  `Papers.arxiv_2310_15485.berryEsseen_lower_bound_all_nat`: Proposition 3.5.
* `Papers.arxiv_2310_15485.standardizedCubicWitness` and
  `Papers.arxiv_2310_15485.berryEsseen_joint_witness`: concrete non-vacuity witness.
* `Papers.arxiv_2310_15485.theorem_one_one_unit_second_moment_counterexample`: errata witness
  for Theorem 1.1.

## Source correspondence

In `Berry_Esseen_Finite_Freeness.tex` (`arXiv:2310.15485`):

* Section 3, Proposition 3.4 (L270--272):
  `exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos`,
  `exists_threshold_simple_real_roots_of_ne_X_sub_C_pow`,
  `exists_nat_threshold_simple_real_roots_finiteFreeAddConvPow`.
* Section 3, Proposition 3.5 (L277--296): `berryEsseen_lower_bound_subatomic`,
  `berryEsseen_lower_bound_deg_three`, `berryEsseen_lower_bound_all_nat`.
* Section 3, Remark 3.6 (L298--299): `standardizedCubicWitness`, `berryEsseen_joint_witness`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2310_15485

/-! ### 1. Proposition 3.4: asymptotic simple real-rootedness -/

private lemma two_mul_card_parts_add_le_of_exists_ge {j m : ℕ}
    (π : Finpartition (univ : Finset (Fin j)))
    (hge2 : ∀ B ∈ π.parts, 2 ≤ #B)
    {B₀ : Finset (Fin j)} (hB₀ : B₀ ∈ π.parts) (hm : m ≤ #B₀) :
    m + 2 * (#π.parts - 1) ≤ j := by
  have hsum : ∑ B ∈ π.parts, #B = j := by
    simpa [card_univ, Fintype.card_fin] using π.sum_card_parts
  have hsplit := Finset.add_sum_erase π.parts (fun B ↦ #B) hB₀
  have herase : 2 * (#π.parts - 1) ≤ ∑ B ∈ π.parts.erase B₀, #B := by
    calc
      2 * (#π.parts - 1) = ∑ _B ∈ π.parts.erase B₀, 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hB₀, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ π.parts.erase B₀, #B :=
        Finset.sum_le_sum fun B hB ↦ hge2 B (Finset.mem_of_mem_erase hB)
  omega

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (e : ι → ℝ) :
    ∏ i ∈ s, x ^ (e i) = x ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx]

private lemma eq_of_finiteFreeCumulant_eq {d : ℕ} {p q : ℝ[X]} (hp : p.Monic)
    (hpd : p.natDegree = d) (hq : q.Monic) (hqd : q.natDegree = d)
    (hk : ∀ k, 1 ≤ k → k ≤ d → finiteFreeCumulant d p k = finiteFreeCumulant d q k) :
    p = q := by
  rw [eq_sum_signedCoeff hpd.le, eq_sum_signedCoeff hqd.le]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  refine congrArg (fun x : ℝ ↦ C ((-1 : ℝ) ^ n * x) * X ^ (d - n)) ?_
  rw [signedCoeff_eq_sum_finpartition_cumulant hp hpd hnd,
    signedCoeff_eq_sum_finpartition_cumulant hq hqd hnd]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  congr 1
  refine Finpartition.prodCard_congr π fun B hB ↦ ?_
  have hB1 : 1 ≤ #B := (π.nonempty_of_mem_parts hB).card_pos
  have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ n).trans hnd
  exact hk (#B) hB1 hBd

private lemma splits_nodup_comp_X_sub_C {p : ℝ[X]} (hp_splits : p.Splits)
    (hp_nodup : p.roots.Nodup) (c : ℝ) :
    (p.comp (X - C c)).Splits ∧ (p.comp (X - C c)).roots.card = p.roots.card ∧
      (p.comp (X - C c)).roots.Nodup := by
  by_cases hp0 : p = 0
  · subst hp0; simp [Splits.zero]
  have hprod := hp_splits.eq_prod_roots
  have hcomp_eq : p.comp (X - C c) =
      C p.leadingCoeff * ((p.roots.map (· + c)).map fun r ↦ X - C r).prod := by
    conv_lhs => rw [hprod]
    rw [mul_comp, C_comp, Polynomial.multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp, map_add]
    ring
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hsplits' : (p.comp (X - C c)).Splits := by
    rw [hcomp_eq]
    refine Splits.mul (Splits.C _) ?_
    induction (p.roots.map (· + c)) using Multiset.induction_on with
    | empty => simp [Splits.one]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact Splits.mul (Splits.X_sub_C a) ih
  have hroots' : (p.comp (X - C c)).roots = p.roots.map (· + c) := by
    rw [hcomp_eq, roots_C_mul _ hlc, roots_multiset_prod_X_sub_C]
  exact ⟨hsplits', by rw [hroots', Multiset.card_map],
    hroots' ▸ Multiset.Nodup.map (add_left_injective c) hp_nodup⟩

private lemma splits_nodup_dilate_of_pos {d : ℕ} {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hp_card : p.roots.card = d) (hp_nodup : p.roots.Nodup)
    {a : ℝ} (ha : 0 < a) :
    (dilate d a p).Splits ∧ (dilate d a p).roots.card = d ∧ (dilate d a p).roots.Nodup := by
  have hroots : (dilate d a p).roots = p.roots.map (a * ·) := roots_dilate hp hd hp_card a
  have hcard : (dilate d a p).roots.card = d := by rw [hroots, Multiset.card_map, hp_card]
  have hsplits : (dilate d a p).Splits := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (dilate_monic hp hd a)
      (hcard.trans (natDegree_dilate hp hd a).symm)]
    induction (dilate d a p).roots using Multiset.induction_on with
    | empty => simp [Splits.one]
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact Splits.mul (Splits.X_sub_C r) ih
  exact ⟨hsplits, hcard, hroots ▸ Multiset.Nodup.map (mul_right_injective₀ ha.ne') hp_nodup⟩

/-- **Proposition 3.4**: for every `2 ≤ d` and every monic polynomial
`p : ℝ[X]` of degree `d` with `0 < finiteFreeCumulant d p 2`, there exists `T > 0` such that for all
real `t > T`, the fractional convolution power `p.finiteFreeConvRealPow d t` splits completely over
`ℝ` into `d` distinct simple real roots. -/
theorem exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos {d : ℕ} (hd2 : 2 ≤ d)
    {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hk2_pos : 0 < finiteFreeCumulant d p 2) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < t →
      (p.finiteFreeConvRealPow d t).Splits ∧
        (p.finiteFreeConvRealPow d t).roots.card = d ∧
        (p.finiteFreeConvRealPow d t).roots.Nodup := by
  classical
  set μ : ℝ := finiteFreeCumulant d p 1
  set σ : ℝ := Real.sqrt (finiteFreeCumulant d p 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hk2_pos
  have hσ_sq : σ ^ 2 = finiteFreeCumulant d p 2 := Real.sq_sqrt hk2_pos.le
  let p_shift : ℝ[X] := p.comp (X - C (-μ))
  have hp_shift_monic : p_shift.Monic :=
    hp.comp (monic_X_sub_C (-μ)) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  have hp_shift_deg : p_shift.natDegree = d := by
    dsimp only [p_shift]; rw [natDegree_comp, natDegree_X_sub_C, mul_one, hd]
  let p₀ : ℝ[X] := dilate d (1 / σ) p_shift
  have hp₀_monic : p₀.Monic := dilate_monic hp_shift_monic hp_shift_deg _
  have hp₀_deg : p₀.natDegree = d := natDegree_dilate hp_shift_monic hp_shift_deg _
  have hk1_p₀ : finiteFreeCumulant d p₀ 1 = 0 := by
    dsimp only [p₀, p_shift]
    rw [finiteFreeCumulant_dilate hp_shift_monic hp_shift_deg,
      finiteFreeCumulant_comp_X_sub_C_one (by omega) hp hd (-μ)]
    dsimp only [μ]; ring
  have hk2_p₀ : finiteFreeCumulant d p₀ 2 = 1 := by
    dsimp only [p₀, p_shift]
    rw [finiteFreeCumulant_dilate hp_shift_monic hp_shift_deg,
      finiteFreeCumulant_comp_X_sub_C_of_two_le le_rfl hd2 hp hd (-μ),
      div_pow, one_pow, hσ_sq]
    field_simp [hk2_pos.ne']
  let C₀ : ℝ :=
    ((Finset.Icc 1 d).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ d)⟩⟩ fun s ↦
      |finiteFreeCumulant d p₀ s|) + 1
  have hC₀_ge_one : 1 ≤ C₀ := by
    have h0 :
        |finiteFreeCumulant d p₀ 1| ≤
          (Finset.Icc 1 d).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ d)⟩⟩
            (fun s ↦ |finiteFreeCumulant d p₀ s|) :=
      Finset.le_sup' (fun s ↦ |finiteFreeCumulant d p₀ s|)
        (Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ d)⟩)
    have hnonneg :
        0 ≤ (Finset.Icc 1 d).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (by omega : 1 ≤ d)⟩⟩
          fun s ↦ |finiteFreeCumulant d p₀ s| :=
      le_trans (abs_nonneg _) h0
    dsimp only [C₀]; linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hk_bound : ∀ s, 1 ≤ s → s ≤ d → |finiteFreeCumulant d p₀ s| ≤ C₀ := by
    intro s hs1 hsd
    have hle := Finset.le_sup' (fun k ↦ |finiteFreeCumulant d p₀ k|)
      (Finset.mem_Icc.mpr ⟨hs1, hsd⟩)
    dsimp only [C₀]; linarith
  have hgap_pos : 0 < hermiteRootGap d := hermiteRootGap_pos hd2
  set ε : ℝ := hermiteRootGap d / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hεδ : ε < hermiteRootGap d := by dsimp only [ε]; linarith
  let M : ℝ := ∑ j ∈ Finset.Icc 1 d, (2 + hermiteRootGap d) ^ (d - j)
  have hM_pos : 0 < M :=
    Finset.sum_pos (fun _ _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_of_lt hd2⟩⟩
  let R : ℝ :=
    (C₀ ^ d * coeffErrorFactor d * M) / (ε * (hermiteRootGap d) ^ (d - 1)) + 1
  have hR_pos : 0 < R := by
    have hC₀' : 0 < C₀ := hC₀_pos
    have hk' : 0 < coeffErrorFactor d := coeffErrorFactor_pos d
    have hM' : 0 < M := hM_pos
    have hε' : 0 < ε := hε_pos
    dsimp only [R]; positivity
  refine ⟨max 1 (R ^ 2), by positivity, fun t ht ↦ ?_⟩
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htR2 : R ^ 2 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht_pos : 0 < t := by linarith
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hR_lt_sqrt : R < Real.sqrt t := by
    rw [← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg R) htR2
  let q_t : ℝ[X] := dilate d (1 / Real.sqrt t) (p₀.finiteFreeConvRealPow d t)
  have hqt_monic : q_t.Monic :=
    dilate_monic (finiteFreeConvRealPow_monic hp₀_monic hp₀_deg t)
      (natDegree_finiteFreeConvRealPow hp₀_monic hp₀_deg t) _
  have hqt_deg : q_t.natDegree = d :=
    natDegree_dilate (finiteFreeConvRealPow_monic hp₀_monic hp₀_deg t)
      (natDegree_finiteFreeConvRealPow hp₀_monic hp₀_deg t) _
  have hk_qt : ∀ s, 1 ≤ s → s ≤ d →
      finiteFreeCumulant d q_t s =
        t ^ (1 - (s : ℝ) / 2) * finiteFreeCumulant d p₀ s := by
    intro s hs1 hsd
    dsimp only [q_t]
    rw [finiteFreeCumulant_dilate (finiteFreeConvRealPow_monic hp₀_monic hp₀_deg t)
        (natDegree_finiteFreeConvRealPow hp₀_monic hp₀_deg t),
      finiteFreeCumulant_finiteFreeConvRealPow hp₀_monic hp₀_deg t hs1 hsd,
      ← mul_assoc]
    congr 1
    have hsqrt_rpow : (1 / Real.sqrt t) ^ s = t ^ (-((s : ℝ) / 2)) := by
      rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_neg ht_pos.le]
      congr 1; ring
    rw [hsqrt_rpow, mul_comm]
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
  have hk1_qt : finiteFreeCumulant d q_t 1 = 0 := by
    rw [hk_qt 1 le_rfl (by omega), hk1_p₀, mul_zero]
  have hk2_qt : finiteFreeCumulant d q_t 2 = 1 := by
    rw [hk_qt 2 (by omega) hd2, hk2_p₀, mul_one]
    have : (1 : ℝ) - ((2 : ℕ) : ℝ) / 2 = 0 := by norm_num
    rw [this, Real.rpow_zero]
  have hcoeff_qt : ∀ j, 1 ≤ j → j ≤ d →
      |signedCoeff d q_t j - signedCoeff d (rescaledHermitePoly d) j| ≤
        C₀ ^ d * coeffErrorFactor d / Real.sqrt t := by
    intro j hj1 hjd
    have hdesc_pos : 0 < d.descFactorial j := Nat.descFactorial_pos.mpr hjd
    rw [signedCoeff_eq_sum_finpartition_cumulant hqt_monic hqt_deg hjd,
      signedCoeff_eq_sum_finpartition_cumulant (monic_rescaledHermitePoly d)
        (natDegree_rescaledHermitePoly d) hjd,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity :
        0 < (d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ)))]
    have hsum :
        |∑ π : Finpartition (univ : Finset (Fin j)),
            ((d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
                π.prodCard (finiteFreeCumulant d q_t) -
              (d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
                π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)))| ≤
          (∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
            (C₀ ^ d / Real.sqrt t) := by
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ ↦ ?_)
      by_cases hblock3 : ∃ B ∈ π.parts, 3 ≤ #B
      · have hher : π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)) = 0 := by
          obtain ⟨B, hB, hB3⟩ := hblock3
          have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ j).trans hjd
          rw [Finpartition.prodCard_def, Finset.prod_eq_zero hB
            (finiteFreeCumulant_rescaledHermitePoly_of_three_le hB3 hBd)]
        rw [hher, mul_zero, sub_zero, abs_mul, abs_mul, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < d)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases h1 : ∃ B ∈ π.parts, #B = 1
        · obtain ⟨B, hB, hB1⟩ := h1
          rw [Finpartition.prodCard_def, Finset.prod_eq_zero hB (by rw [hB1, hk1_qt]), abs_zero]
          positivity
        · push Not at h1
          have hge2 : ∀ B ∈ π.parts, 2 ≤ #B := fun B hB ↦ by
            have hpos := (π.nonempty_of_mem_parts hB).card_pos
            have hne1 := h1 B hB
            omega
          obtain ⟨B₀, hB₀, hB₀3⟩ := hblock3
          have hcard_j := two_mul_card_parts_add_le_of_exists_ge π hge2 hB₀ hB₀3
          have hparts1 : 1 ≤ #π.parts := Finset.card_pos.mpr ⟨B₀, hB₀⟩
          have hexp : (#π.parts : ℝ) - (j : ℝ) / 2 ≤ -(1 / 2 : ℝ) := by
            have hcast : (3 : ℝ) + 2 * ((#π.parts : ℝ) - 1) ≤ (j : ℝ) := by
              have := (Nat.cast_le (α := ℝ)).mpr hcard_j
              push_cast [Nat.cast_sub hparts1] at this
              linarith
            linarith
          rw [Finpartition.prodCard_def, abs_prod]
          have hterm : ∀ B ∈ π.parts,
              |finiteFreeCumulant d q_t (#B)| ≤ t ^ (1 - (#B : ℝ) / 2) * C₀ := fun B hB ↦ by
            have hB1 : 1 ≤ #B := (π.nonempty_of_mem_parts hB).card_pos
            have hBd : #B ≤ d := (by simpa using card_le_card (subset_univ B) : #B ≤ j).trans hjd
            rw [hk_qt (#B) hB1 hBd, abs_mul,
              abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
            exact mul_le_mul_of_nonneg_left (hk_bound (#B) hB1 hBd) (by positivity)
          have hprod :
              ∏ B ∈ π.parts, |finiteFreeCumulant d q_t (#B)| ≤
                ∏ B ∈ π.parts, (t ^ (1 - (#B : ℝ) / 2) * C₀) := by
            revert hterm
            refine Finset.induction_on π.parts (fun _ ↦ by simp) fun B S hBS ih hterm ↦ ?_
            simp only [Finset.prod_insert hBS]
            exact mul_le_mul (hterm B (Finset.mem_insert_self B S))
              (ih fun B' hB' ↦ hterm B' (Finset.mem_insert_of_mem hB'))
              (Finset.prod_nonneg fun B' _ ↦ abs_nonneg _) (by positivity)
          rw [Finset.prod_mul_distrib, prod_rpow_eq_rpow_sum π.parts ht_pos,
            Finset.prod_const] at hprod
          have hsum_exp : ∑ B ∈ π.parts, (1 - (#B : ℝ) / 2) = (#π.parts : ℝ) - (j : ℝ) / 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
            have hcs : ∑ B ∈ π.parts, (#B : ℝ) = (j : ℝ) := by
              have h := π.sum_card_parts; simp only [card_univ, Fintype.card_fin] at h
              exact_mod_cast h
            rw [hcs]
          have hparts_le_j : #π.parts ≤ j := by
            have h1' : #π.parts ≤ ∑ B ∈ π.parts, #B := by
              calc
                #π.parts = ∑ _B ∈ π.parts, 1 := by simp
                _ ≤ ∑ B ∈ π.parts, #B :=
                  Finset.sum_le_sum fun B hB ↦ (π.nonempty_of_mem_parts hB).card_pos
            have h2' := π.sum_card_parts; simp only [card_univ, Fintype.card_fin] at h2'; omega
          have hC₀_pow : C₀ ^ (#π.parts) ≤ C₀ ^ d :=
            pow_le_pow_right₀ hC₀_ge_one (hparts_le_j.trans hjd)
          have ht_rpow : t ^ (∑ B ∈ π.parts, (1 - (#B : ℝ) / 2)) ≤ 1 / Real.sqrt t := by
            rw [hsum_exp, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg ht_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le ht1.le hexp
          calc
            ∏ B ∈ π.parts, |finiteFreeCumulant d q_t (#B)|
              ≤ t ^ (∑ B ∈ π.parts, (1 - (#B : ℝ) / 2)) * C₀ ^ (#π.parts) := hprod
            _ ≤ (1 / Real.sqrt t) * C₀ ^ d :=
                mul_le_mul ht_rpow hC₀_pow (by positivity) (by positivity)
            _ = C₀ ^ d / Real.sqrt t := by ring
      · push Not at hblock3
        have heq_prod :
            π.prodCard (finiteFreeCumulant d q_t) =
              π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)) := by
          refine Finpartition.prodCard_congr π fun B hB ↦ ?_
          have hB1 : 1 ≤ #B := (π.nonempty_of_mem_parts hB).card_pos
          have hB2 : #B ≤ 2 := Nat.lt_succ_iff.mp (hblock3 B hB)
          interval_cases #B
          · rw [hk1_qt, finiteFreeCumulant_rescaledHermitePoly_one (by omega)]
          · rw [hk2_qt, finiteFreeCumulant_rescaledHermitePoly_two hd2]
        rw [heq_prod, sub_self, abs_zero]
        positivity
    have hsup :
        ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          ∑ π : Finpartition (univ : Finset (Fin j)),
            (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π| ≤
          coeffErrorFactor d := by
      rw [coeffErrorFactor_def]
      have hle := Finset.le_sup' (fun k ↦ ((d.descFactorial k : ℝ) / ((d : ℝ) ^ k * (k ! : ℝ))) *
        ∑ π : Finpartition (univ : Finset (Fin k)),
          (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjd⟩)
      linarith
    have hfac_nonneg : 0 ≤ C₀ ^ d / Real.sqrt t :=
      div_nonneg (pow_nonneg hC₀_pos.le d) hsqrt_t_pos.le
    calc
      ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
          |∑ π : Finpartition (univ : Finset (Fin j)),
              ((d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
                  π.prodCard (finiteFreeCumulant d q_t) -
                (d : ℝ) ^ (#π.parts) * IncidenceAlgebra.mu ℝ ⊥ π *
                  π.prodCard (finiteFreeCumulant d (rescaledHermitePoly d)))|
        ≤ ((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
            ((∑ π : Finpartition (univ : Finset (Fin j)),
              (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) * (C₀ ^ d / Real.sqrt t)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (((d.descFactorial j : ℝ) / ((d : ℝ) ^ j * (j ! : ℝ))) *
            ∑ π : Finpartition (univ : Finset (Fin j)),
              (d : ℝ) ^ (#π.parts) * |IncidenceAlgebra.mu ℝ ⊥ π|) *
            (C₀ ^ d / Real.sqrt t) := by ring
      _ ≤ coeffErrorFactor d * (C₀ ^ d / Real.sqrt t) :=
          mul_le_mul_of_nonneg_right hsup hfac_nonneg
      _ = C₀ ^ d * coeffErrorFactor d / Real.sqrt t := by ring
  set B : ℝ := C₀ ^ d * coeffErrorFactor d / Real.sqrt t
  have hB_nonneg : 0 ≤ B :=
    div_nonneg (mul_nonneg (pow_nonneg hC₀_pos.le d) (coeffErrorFactor_pos d).le) hsqrt_t_pos.le
  have hbound : B * M < ε * (hermiteRootGap d) ^ (d - 1) := by
    have hdenom_pos : 0 < ε * (hermiteRootGap d) ^ (d - 1) := by positivity
    have h1 : C₀ ^ d * coeffErrorFactor d * M < R * (ε * (hermiteRootGap d) ^ (d - 1)) := by
      dsimp only [R]; rw [add_mul, one_mul, div_mul_cancel₀ _ hdenom_pos.ne']; linarith
    have h2 : R * (ε * (hermiteRootGap d) ^ (d - 1)) <
        Real.sqrt t * (ε * (hermiteRootGap d) ^ (d - 1)) :=
      mul_lt_mul_of_pos_right hR_lt_sqrt hdenom_pos
    dsimp only [B]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsqrt_t_pos]
    linarith [mul_comm (Real.sqrt t) (ε * (hermiteRootGap d) ^ (d - 1))]
  have hz_mono : StrictMono (fun i : Fin d ↦ hermiteRoot d i / Real.sqrt (d : ℝ)) :=
    fun _ _ hij ↦ div_lt_div_of_pos_right (strictMono_hermiteRoot d hij)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hbound' :
      B * ∑ j ∈ Finset.Icc 1 d, (2 + ε) ^ (d - j) < ε * (hermiteRootGap d) ^ (d - 1) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
      hB_nonneg) hbound
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  obtain ⟨hqt_splits, hqt_card, hqt_nodup, _, _⟩ :=
    PaperLib.Polynomial.splits_and_nodup_and_polyLevyDist_lt_of_signedCoeff_sub_le
      (by omega : 1 ≤ d) (monic_rescaledHermitePoly d) (natDegree_rescaledHermitePoly d)
      hqt_monic hqt_deg hz_mono (roots_rescaledHermitePoly d) hgap_pos
      (fun _ _ hij ↦ two_mul_hermiteRootGap_le_abs_sub hd2 hij)
      hε_pos hεδ.le hB_nonneg hcoeff_qt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity)
          (by linarith [abs_hermiteRoot_div_sqrt_lt_two (by omega : 1 ≤ d) i]) _)
        hB_nonneg) hbound')
  -- Reconstruct `p^{⊞_d t}` by dilating `q_t` by `σ * √t` and translating by `t * μ`
  let q_dil : ℝ[X] := dilate d (σ * Real.sqrt t) q_t
  have hqdil_monic : q_dil.Monic := dilate_monic hqt_monic hqt_deg _
  have hqdil_deg : q_dil.natDegree = d := natDegree_dilate hqt_monic hqt_deg _
  let q_full : ℝ[X] := q_dil.comp (X - C (t * μ))
  have hqfull_monic : q_full.Monic :=
    hqdil_monic.comp (monic_X_sub_C (t * μ)) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  have hqfull_deg : q_full.natDegree = d := by
    dsimp only [q_full]; rw [natDegree_comp, natDegree_X_sub_C, mul_one, hqdil_deg]
  have hpow_eq : p.finiteFreeConvRealPow d t = q_full := by
    refine eq_of_finiteFreeCumulant_eq (finiteFreeConvRealPow_monic hp hd t)
      (natDegree_finiteFreeConvRealPow hp hd t) hqfull_monic hqfull_deg fun k hk1 hkd ↦ ?_
    rw [finiteFreeCumulant_finiteFreeConvRealPow hp hd t hk1 hkd]
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · dsimp only [q_full, q_dil]
      rw [finiteFreeCumulant_comp_X_sub_C_one (by omega) hqdil_monic hqdil_deg (t * μ),
        finiteFreeCumulant_dilate hqt_monic hqt_deg, hk1_qt, mul_zero, zero_add]
    · dsimp only [q_full, q_dil]
      rw [finiteFreeCumulant_comp_X_sub_C_of_two_le hk2 hkd hqdil_monic hqdil_deg (t * μ),
        finiteFreeCumulant_dilate hqt_monic hqt_deg, hk_qt k hk1 hkd]
      have hkp : finiteFreeCumulant d p₀ k = (1 / σ) ^ k * finiteFreeCumulant d p k := by
        dsimp only [p₀, p_shift]
        rw [finiteFreeCumulant_dilate hp_shift_monic hp_shift_deg,
          finiteFreeCumulant_comp_X_sub_C_of_two_le hk2 hkd hp hd (-μ)]
      rw [hkp]
      have hσ_cancel : (σ * Real.sqrt t) ^ k * (t ^ (1 - (k : ℝ) / 2) * (1 / σ) ^ k) = t := by
        rw [mul_pow, one_div, inv_pow]
        have hσ_ne : σ ^ k ≠ 0 := pow_ne_zero k hσ_pos.ne'
        have hsqrt_rpow : (Real.sqrt t) ^ k = t ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
        rw [hsqrt_rpow]
        calc
          σ ^ k * t ^ ((k : ℝ) / 2) * (t ^ (1 - (k : ℝ) / 2) * (σ ^ k)⁻¹)
            = (σ ^ k * (σ ^ k)⁻¹) * (t ^ ((k : ℝ) / 2) * t ^ (1 - (k : ℝ) / 2)) := by ring
          _ = 1 * t ^ ((k : ℝ) / 2 + (1 - (k : ℝ) / 2)) := by
              rw [mul_inv_cancel₀ hσ_ne, ← Real.rpow_add ht_pos]
          _ = t := by
              have : (k : ℝ) / 2 + (1 - (k : ℝ) / 2) = 1 := by ring
              rw [one_mul, this, Real.rpow_one]
      have hassoc :
          (σ * Real.sqrt t) ^ k *
              (t ^ (1 - (k : ℝ) / 2) * ((1 / σ) ^ k * finiteFreeCumulant d p k)) =
            ((σ * Real.sqrt t) ^ k * (t ^ (1 - (k : ℝ) / 2) * (1 / σ) ^ k)) *
              finiteFreeCumulant d p k := by ring
      rw [hassoc, hσ_cancel]
  rw [hpow_eq]
  obtain ⟨hdil_splits, hdil_card, hdil_nodup⟩ :=
    splits_nodup_dilate_of_pos hqt_monic hqt_deg hqt_card hqt_nodup
      (mul_pos hσ_pos hsqrt_t_pos)
  obtain ⟨hfull_splits, hfull_card, hfull_nodup⟩ :=
    splits_nodup_comp_X_sub_C hdil_splits hdil_nodup (t * μ)
  exact ⟨hfull_splits, hfull_card.trans hdil_card, hfull_nodup⟩

/-- **Proposition 3.4 for non-Dirac real-rooted polynomials**: if `2 ≤ d` and `p : ℝ[X]` is monic
real-rooted of degree `d` with `∀ c : ℝ, p ≠ (X - C c) ^ d`, then `0 < finiteFreeCumulant d p 2`
and `p.finiteFreeConvRealPow d t` splits into `d` distinct simple real roots for all `t > T`. -/
theorem exists_threshold_simple_real_roots_of_ne_X_sub_C_pow {d : ℕ} (hd2 : 2 ≤ d)
    {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hne : ∀ c : ℝ, p ≠ (X - C c) ^ d) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < t →
      (p.finiteFreeConvRealPow d t).Splits ∧
        (p.finiteFreeConvRealPow d t).roots.card = d ∧
        (p.finiteFreeConvRealPow d t).roots.Nodup := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_sub1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  let l := p.roots.toList
  have hl : l.length = d := by simp [l, hcard]
  let r : Fin d → ℝ := fun i ↦ l.get (i.cast hl.symm)
  have hr : (Finset.univ : Finset (Fin d)).val.map r = p.roots := by
    have h1 : (Finset.univ : Finset (Fin d)).val = (List.finRange d : Multiset (Fin d)) := rfl
    rw [h1, Multiset.map_coe]
    have hlist : (List.finRange d).map (fun i ↦ l.get (i.cast hl.symm)) = l := by
      refine List.ext_get (by simp [hl]) fun n _ _ ↦ ?_
      simp [List.getElem_finRange]
    rw [hlist, Multiset.coe_toList]
  let m₁ := p.rootMoment 1
  have hsum_shift : ∑ i : Fin d, (r i - m₁) = 0 := by
    have hm1 := rootMoment_eq_avg_sum hd hr 1
    simp only [pow_one] at hm1
    have hsum1 : ∑ i : Fin d, r i = (d : ℝ) * m₁ := by
      dsimp only [m₁]
      rw [hm1, ← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hsum1, sub_self]
  have hsum_sq_pos : 0 < ∑ i : Fin d, (r i - m₁) ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : ∑ i : Fin d, (r i - m₁) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall : ∀ i : Fin d, r i = m₁ := fun i ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero i (mem_univ i)))
    have hroots_eq : p.roots = Multiset.replicate d m₁ := by
      have hucard : (Finset.univ : Finset (Fin d)).val.card = d := Fintype.card_fin d
      rw [← hr, Multiset.map_congr rfl (fun i _ ↦ hall i), Multiset.map_const', hucard]
    have hp_eq : p = (X - C m₁) ^ d := by
      have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hcard.trans hd.symm)
      rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate] at hprod
      exact hprod.symm
    exact hne m₁ hp_eq
  have hvar : p.rootMoment 2 - p.rootMoment 1 ^ 2 =
      (1 / (d : ℝ)) * ∑ i : Fin d, (r i - m₁) ^ 2 := by
    have hm1 := rootMoment_eq_avg_sum hd hr 1
    have hm2 := rootMoment_eq_avg_sum hd hr 2
    simp only [pow_one] at hm1
    have hsum1 : ∑ i : Fin d, r i = (d : ℝ) * m₁ := by
      dsimp only [m₁]
      rw [hm1, ← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul]
    have hexp : ∑ i : Fin d, (r i - m₁) ^ 2 = (∑ i : Fin d, (r i) ^ 2) - (d : ℝ) * m₁ ^ 2 := by
      calc
        ∑ i : Fin d, (r i - m₁) ^ 2
          = ∑ i : Fin d, ((r i) ^ 2 - 2 * m₁ * r i + m₁ ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : Fin d, (r i) ^ 2) - 2 * m₁ * (∑ i : Fin d, r i) +
              (d : ℝ) * m₁ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ i : Fin d, (r i) ^ 2) - (d : ℝ) * m₁ ^ 2 := by rw [hsum1]; ring
    rw [hm2, hexp]
    dsimp only [m₁]
    field_simp [hd_pos.ne']
  have hk2_pos : 0 < finiteFreeCumulant d p 2 := by
    rw [finiteFreeCumulant_two_eq_rootMoment hd2 hp hd hcard, hvar]
    positivity
  exact exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos hd2 hp hd hk2_pos

/-- Discrete-time corollary of Proposition 3.4: for `2 ≤ d` and monic degree-`d` `p` with
`0 < finiteFreeCumulant d p 2`, `p.finiteFreeAddConvPow d n` splits into `d` distinct simple real
roots for all sufficiently large `n : ℕ`. -/
theorem exists_nat_threshold_simple_real_roots_finiteFreeAddConvPow {d : ℕ} (hd2 : 2 ≤ d)
    {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (hk2_pos : 0 < finiteFreeCumulant d p 2) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n →
      (p.finiteFreeAddConvPow d n).Splits ∧
        (p.finiteFreeAddConvPow d n).roots.card = d ∧
        (p.finiteFreeAddConvPow d n).roots.Nodup := by
  obtain ⟨T, _, hT⟩ :=
    exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos hd2 hp hd hk2_pos
  refine ⟨⌊T⌋₊ + 1, fun n hn ↦ ?_⟩
  rw [← finiteFreeConvRealPow_natCast hp hd n]
  refine hT (n : ℝ) ?_
  have hlt : (⌊T⌋₊ : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn
  linarith [Nat.lt_floor_add_one T]

/-! ### 2. Proposition 3.5: sharp `n^{-1/2}` Berry--Esseen lower bound -/

private lemma exists_sorted_roots {d : ℕ} {p : ℝ[X]} (hcard : p.roots.card = d) :
    ∃ r : Fin d → ℝ, Monotone r ∧ (Finset.univ : Finset (Fin d)).val.map r = p.roots := by
  let l : List ℝ := p.roots.sort (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := p.roots.pairwise_sort (· ≤ ·)
  have hl_len : l.length = d := by simp [l, hcard]
  refine ⟨fun i ↦ l.get (i.cast hl_len.symm), fun i j hij ↦ ?_, ?_⟩
  · exact hl_sorted.rel_get_of_le (Fin.le_def.mp hij)
  · have h1 : (Finset.univ : Finset (Fin d)).val = (List.finRange d : Multiset (Fin d)) := rfl
    rw [h1, Multiset.map_coe]
    have hlist : (List.finRange d).map (fun i ↦ l.get (i.cast hl_len.symm)) = l := by
      refine List.ext_get (by simp [hl_len]) fun n _ _ ↦ ?_
      simp [List.getElem_finRange]
    rw [hlist, Multiset.sort_eq]

private lemma abs_rescaledHermiteRoot_lt_sqrt {d : ℕ} (hd2 : 2 ≤ d) (i : Fin d) :
    |hermiteRoot d i / Real.sqrt (d : ℝ)| < Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  rw [abs_div, abs_of_pos hsqrt_pos, div_lt_iff₀ hsqrt_pos, Real.mul_self_sqrt hd_pos.le]
  have h1 := abs_hermiteRoot_lt_two_sqrt hd2 i
  have h2 : 2 * Real.sqrt ((d : ℝ) - 1) ≤ (d : ℝ) := by
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hsq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
  linarith

private lemma lt_of_polyLevyDist_lt_of_mul_lt {d n : ℕ} (hd2 : 2 ≤ d) (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    {η : ℝ} (hlevy : polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) < η)
    (hmul : (d : ℝ) * η < 1) :
    |p.rootMoment 3| / Real.sqrt (n : ℝ) < 3 * (d : ℝ) * η := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set q_n : ℝ[X] := standardizedConvolution d p n
  set h_d : ℝ[X] := rescaledHermitePoly d
  have hq_monic : q_n.Monic := monic_standardizedConvolution hp hd n
  have hq_deg : q_n.natDegree = d := natDegree_standardizedConvolution hp hd n
  have hq_card : q_n.roots.card = d := card_roots_standardizedConvolution hp hd hcard n
  obtain ⟨hk1q, hk2q⟩ := finiteFreeCumulant_standardizedConvolution_one_two hd2 hp hd hk1 hk2 hn
  obtain ⟨a, ha_mono, ha_roots⟩ := exists_sorted_roots hq_card
  let b : Fin d → ℝ := fun i ↦ hermiteRoot d i / Real.sqrt (d : ℝ)
  have hb_mono : Monotone b := fun _ _ hij ↦
    div_le_div_of_nonneg_right ((strictMono_hermiteRoot d).monotone hij)
      (Real.sqrt_nonneg _)
  have hb_roots : (Finset.univ : Finset (Fin d)).val.map b = h_d.roots :=
    roots_rescaledHermitePoly d
  have hlevy_emp :
      ProbabilityTheory.levyDist (ProbabilityTheory.empiricalRootMeasure a)
        (ProbabilityTheory.empiricalRootMeasure b) < η := by
    rwa [polyLevyDist_def, rootDistribution_eq_empiricalRootMeasure hq_deg ha_roots,
      rootDistribution_eq_empiricalRootMeasure (natDegree_rescaledHermitePoly d) hb_roots] at hlevy
  have hroot_diff : ∀ i : Fin d, |a i - b i| < η := fun i ↦
    ProbabilityTheory.abs_sub_lt_of_levyDist_empiricalRootMeasure_lt_inv (by omega : 0 < d)
      ha_mono hb_mono hlevy_emp hmul i
  have ha_bound : ∀ i : Fin d, |a i| < Real.sqrt (d : ℝ) := fun i ↦ by
    have hmem : a i ∈ q_n.roots := ha_roots ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hlt := abs_root_lt_sqrt_sub_one hd2 hq_monic hq_deg hq_card hk1q hk2q hmem
    have hle : Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hb_bound : ∀ i : Fin d, |b i| < Real.sqrt (d : ℝ) := abs_rescaledHermiteRoot_lt_sqrt hd2
  have hquad_bound : ∀ i : Fin d, |(a i) ^ 2 + a i * b i + (b i) ^ 2| ≤ 3 * (d : ℝ) := by
    intro i
    have ha2 : |a i| ^ 2 ≤ (d : ℝ) := by
      nlinarith [ha_bound i, abs_nonneg (a i), Real.sq_sqrt hd_pos.le]
    have hb2 : |b i| ^ 2 ≤ (d : ℝ) := by
      nlinarith [hb_bound i, abs_nonneg (b i), Real.sq_sqrt hd_pos.le]
    have hab : |a i| * |b i| ≤ (d : ℝ) := by
      have h := mul_le_mul (ha_bound i).le (hb_bound i).le (abs_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hd_pos.le] at h
    calc
      |(a i) ^ 2 + a i * b i + (b i) ^ 2|
        ≤ |(a i) ^ 2 + a i * b i| + |(b i) ^ 2| := abs_add_le _ _
      _ ≤ |(a i) ^ 2| + |a i * b i| + |(b i) ^ 2| := by
        linarith [abs_add_le ((a i) ^ 2) (a i * b i)]
      _ = |a i| ^ 2 + |a i| * |b i| + |b i| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
      _ ≤ 3 * (d : ℝ) := by linarith
  have hm3_qn : q_n.rootMoment 3 = p.rootMoment 3 / Real.sqrt (n : ℝ) := by
    have hk1q' : finiteFreeCumulant d q_n 1 = 0 := hk1q
    rcases lt_or_ge d 3 with hdlt | hd3
    · interval_cases d
      rw [rootMoment_three_eq_finiteFreeCumulant (by omega) hq_monic hq_deg hq_card, hk1q',
        rootMoment_three_eq_finiteFreeCumulant (by omega) hp hd hcard, hk1]
      norm_num
    · rw [rootMoment_three_eq_finiteFreeCumulant (by omega) hq_monic hq_deg hq_card, hk1q',
        finiteFreeCumulant_standardizedConvolution hp hd n (by omega) hd3]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have hpow3 : (1 / Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
        rw [div_pow, one_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one,
          Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne', hsqrt_pos.ne']
      have hm3_eq :
          (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) * finiteFreeCumulant d p 3 =
            p.rootMoment 3 := by
        rw [rootMoment_three_eq_finiteFreeCumulant (by omega) hp hd hcard, hk1]
        ring
      calc
        (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) *
            ((1 / Real.sqrt (n : ℝ)) ^ 3 * ((n : ℝ) * finiteFreeCumulant d p 3))
          = ((((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) * finiteFreeCumulant d p 3) *
              ((1 / Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ)) := by ring
        _ = p.rootMoment 3 / Real.sqrt (n : ℝ) := by rw [hm3_eq, hpow3]; ring
  have hm3_hd : h_d.rootMoment 3 = 0 := (rootMoments_rescaledHermitePoly hd2).2.2
  have hdiff_m3 :
      q_n.rootMoment 3 = (1 / (d : ℝ)) * ∑ i : Fin d, ((a i) ^ 3 - (b i) ^ 3) := by
    rw [← sub_zero (q_n.rootMoment 3), ← hm3_hd,
      rootMoment_eq_avg_sum hq_deg ha_roots 3,
      rootMoment_eq_avg_sum (natDegree_rescaledHermitePoly d) hb_roots 3,
      ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum_strict :
      |∑ i : Fin d, ((a i) ^ 3 - (b i) ^ 3)| < (d : ℝ) * (η * (3 * (d : ℝ))) := by
    have hnonempty : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc
      |∑ i : Fin d, ((a i) ^ 3 - (b i) ^ 3)|
        ≤ ∑ i : Fin d, |(a i) ^ 3 - (b i) ^ 3| := abs_sum_le_sum_abs _ _
      _ < ∑ _i : Fin d, (η * (3 * (d : ℝ))) := by
          refine Finset.sum_lt_sum_of_nonempty hnonempty fun i _ ↦ ?_
          have hfac :
              (a i) ^ 3 - (b i) ^ 3 = (a i - b i) * ((a i) ^ 2 + a i * b i + (b i) ^ 2) := by
            ring
          rw [hfac, abs_mul]
          exact mul_lt_mul_of_nonneg_of_pos (hroot_diff i) (hquad_bound i)
            (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * (η * (3 * (d : ℝ))) := by simp
  rw [← abs_of_pos hsqrt_pos, ← abs_div, ← hm3_qn, hdiff_m3, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (d : ℝ))]
  calc
    1 / (d : ℝ) * |∑ i : Fin d, ((a i) ^ 3 - (b i) ^ 3)|
      < 1 / (d : ℝ) * ((d : ℝ) * (η * (3 * (d : ℝ)))) :=
        mul_lt_mul_of_pos_left hsum_strict (by positivity)
    _ = 3 * (d : ℝ) * η := by field_simp [hd_pos.ne']

/-- **Proposition 3.5 (Sub-atomic regime `|m_3(p)| < 3 √n`)**: for `2 ≤ d`, monic real-rooted
`p : ℝ[X]` of degree `d` with `κ_1(p) = 0`, `κ_2(p) = 1`, `α = |p.rootMoment 3|`, `α ≠ 0`, and
`1 ≤ n` satisfying `α < 3 * √n`,
`L(D_{1/√n}(p^{⊞_d n}), D_{1/√d}(H_d)) ≥ α / (3 * d * √n)`. -/
theorem berryEsseen_lower_bound_subatomic {d n : ℕ} (hd2 : 2 ≤ d) (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1)
    (hsub : |p.rootMoment 3| < 3 * Real.sqrt (n : ℝ)) :
    |p.rootMoment 3| / (3 * (d : ℝ) * Real.sqrt (n : ℝ)) ≤
      polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) := by
  by_contra hlt
  push Not at hlt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set η : ℝ := |p.rootMoment 3| / (3 * (d : ℝ) * Real.sqrt (n : ℝ))
  have hmul : (d : ℝ) * η < 1 := by
    dsimp only [η]
    have h1 : (d : ℝ) * (|p.rootMoment 3| / (3 * (d : ℝ) * Real.sqrt (n : ℝ))) =
        |p.rootMoment 3| / (3 * Real.sqrt (n : ℝ)) := by field_simp [hd_pos.ne']
    rw [h1, div_lt_one (by positivity)]
    exact hsub
  have hcontra := lt_of_polyLevyDist_lt_of_mul_lt hd2 hn hp hd hcard hk1 hk2 hlt hmul
  have h3d : 3 * (d : ℝ) * η = |p.rootMoment 3| / Real.sqrt (n : ℝ) := by
    dsimp only [η]; field_simp [hd_pos.ne']
  linarith

/-- **Proposition 3.5 for degree `d = 3` (all `n ≥ 1`)**: when `d = 3`,
`|m_3(p)| ≤ 2√2 < 3 ≤ 3√n` holds automatically for every `n ≥ 1`, so
`L(D_{1/√n}(p^{⊞_3 n}), D_{1/√3}(H_3)) ≥ |m_3(p)| / (9 √n)` for all `1 ≤ n`. -/
theorem berryEsseen_lower_bound_deg_three {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = 3) (hcard : p.roots.card = 3)
    (hk1 : finiteFreeCumulant 3 p 1 = 0) (hk2 : finiteFreeCumulant 3 p 2 = 1) :
    |p.rootMoment 3| / (3 * (3 : ℝ) * Real.sqrt (n : ℝ)) ≤
      polyLevyDist (standardizedConvolution 3 p n) (rescaledHermitePoly 3) := by
  refine berryEsseen_lower_bound_subatomic (by omega : 2 ≤ 3) hn hp hd hcard hk1 hk2 ?_
  have hm3 := abs_rootMoment_le_sqrt_sub_one_pow (by omega : 2 ≤ 3) hp hd hcard hk1 hk2 3
  norm_num at hm3
  have hsqrt2 : (Real.sqrt 2) ^ 3 < 3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt (by norm_num)]
    have hlt2 : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  linarith

/-- **Proposition 3.5 (Unconditional lower bound for all `d ≥ 2` and all `n ≥ 1`)**:
`min (1 / d) (|m_3(p)| / (3 * d * √n)) ≤ L(D_{1/√n}(p^{⊞_d n}), D_{1/√d}(H_d))`. -/
theorem berryEsseen_lower_bound_all_nat {d n : ℕ} (hd2 : 2 ≤ d) (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.Monic) (hd : p.natDegree = d) (hcard : p.roots.card = d)
    (hk1 : finiteFreeCumulant d p 1 = 0) (hk2 : finiteFreeCumulant d p 2 = 1) :
    min (1 / (d : ℝ)) (|p.rootMoment 3| / (3 * (d : ℝ) * Real.sqrt (n : ℝ))) ≤
      polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) := by
  by_cases hsub : |p.rootMoment 3| < 3 * Real.sqrt (n : ℝ)
  · exact (min_le_right _ _).trans
      (berryEsseen_lower_bound_subatomic hd2 hn hp hd hcard hk1 hk2 hsub)
  · push Not at hsub
    refine (min_le_left _ _).trans ?_
    by_contra hlt
    push Not at hlt
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    set η : ℝ :=
      (polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) + 1 / (d : ℝ)) / 2
    have hLη : polyLevyDist (standardizedConvolution d p n) (rescaledHermitePoly d) < η := by
      dsimp only [η]; linarith
    have hη_lt : η < 1 / (d : ℝ) := by dsimp only [η]; linarith
    have hmul : (d : ℝ) * η < 1 := by
      have h := mul_lt_mul_of_pos_left hη_lt hd_pos
      rwa [mul_one_div_cancel hd_pos.ne'] at h
    have hcontra := lt_of_polyLevyDist_lt_of_mul_lt hd2 hn hp hd hcard hk1 hk2 hLη hmul
    have h1 : 3 * (d : ℝ) * η < 3 := by linarith
    have h2 : 3 ≤ |p.rootMoment 3| / Real.sqrt (n : ℝ) := by
      rwa [le_div_iff₀ hsqrt_pos]
    linarith

/-! ### 3. Joint non-vacuity witness (Remark 3.6) and Theorem 1.1 errata counterexample -/

/-- Concrete standardized real-rooted cubic polynomial `p_0(X) = X^3 - X - 1/6`, modeling a
standardized finite free Poisson / modified Laguerre law with `κ_1 = 0`, `κ_2 = 1`, and
`m_3 = 1/6 ≠ 0`. -/
def standardizedCubicWitness : ℝ[X] :=
  X ^ 3 - X - C (1 / 6 : ℝ)

/-- Definitional unfolding of `standardizedCubicWitness`. -/
theorem standardizedCubicWitness_def :
    standardizedCubicWitness = X ^ 3 - X - C (1 / 6 : ℝ) := rfl

/-- **Joint intended-domain non-vacuity witness**: `standardizedCubicWitness` is monic of degree
`3`, splits into `3` distinct simple real roots, satisfies `κ_1 = 0`, `κ_2 = 1`, and
`m_3 = 1/6 ≠ 0`, and simultaneously satisfies both the upper and lower Berry--Esseen bounds for
every `1 ≤ n`. -/
theorem berryEsseen_joint_witness :
    standardizedCubicWitness.Monic ∧
      standardizedCubicWitness.natDegree = 3 ∧
      standardizedCubicWitness.Splits ∧
      standardizedCubicWitness.roots.card = 3 ∧
      standardizedCubicWitness.roots.Nodup ∧
      finiteFreeCumulant 3 standardizedCubicWitness 1 = 0 ∧
      finiteFreeCumulant 3 standardizedCubicWitness 2 = 1 ∧
      standardizedCubicWitness.rootMoment 3 = 1 / 6 ∧
      ∀ n : ℕ, 1 ≤ n →
        (1 / 6 : ℝ) / (9 * Real.sqrt (n : ℝ)) ≤
            polyLevyDist (standardizedConvolution 3 standardizedCubicWitness n)
              (rescaledHermitePoly 3) ∧
          polyLevyDist (standardizedConvolution 3 standardizedCubicWitness n)
              (rescaledHermitePoly 3) <
            berryEsseenConst 3 / Real.sqrt (n : ℝ) := by
  have hp_deg : standardizedCubicWitness.natDegree = 3 := by
    rw [standardizedCubicWitness_def]; compute_degree!
  have hp_monic : standardizedCubicWitness.Monic := by
    rw [Monic, leadingCoeff, hp_deg, standardizedCubicWitness_def]
    simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  -- Isolate 3 distinct real roots in `(-1, -1/2)`, `(-1/2, 0)`, and `(0, 2)` via IVT
  have hev_neg1 : standardizedCubicWitness.eval (-1) < 0 := by
    rw [standardizedCubicWitness_def]; simp; norm_num
  have hev_half : 0 < standardizedCubicWitness.eval (-(1 / 2 : ℝ)) := by
    rw [standardizedCubicWitness_def]; simp; norm_num
  have hev_zero : standardizedCubicWitness.eval 0 < 0 := by
    rw [standardizedCubicWitness_def]; simp
  have hev_two : 0 < standardizedCubicWitness.eval 2 := by
    rw [standardizedCubicWitness_def]; simp; norm_num
  obtain ⟨r₁, hr₁_mem, hr₁_zero⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    standardizedCubicWitness.continuous.continuousOn ⟨hev_neg1, hev_half⟩
  obtain ⟨r₂, hr₂_mem, hr₂_zero⟩ := intermediate_value_Ioo' (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    standardizedCubicWitness.continuous.continuousOn ⟨hev_zero, hev_half⟩
  obtain ⟨r₃, hr₃_mem, hr₃_zero⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2)
    standardizedCubicWitness.continuous.continuousOn ⟨hev_zero, hev_two⟩
  have hr₁₂ : r₁ < r₂ := lt_trans hr₁_mem.2 hr₂_mem.1
  have hr₂₃ : r₂ < r₃ := lt_trans hr₂_mem.2 hr₃_mem.1
  let s : Multiset ℝ := {r₁, r₂, r₃}
  have hs_nodup : s.Nodup := by
    dsimp only [s]; simp [hr₁₂.ne, (hr₁₂.trans hr₂₃).ne, hr₂₃.ne]
  have hs_sub : s ≤ standardizedCubicWitness.roots := by
    rw [Multiset.le_iff_subset hs_nodup]
    intro x hx
    dsimp only [s] at hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [mem_roots hp_monic.ne_zero]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hs_card : s.card = 3 := by simp [s]
  have hs_eq : s = standardizedCubicWitness.roots :=
    Multiset.eq_of_le_of_card_le hs_sub ((card_roots' _).trans_eq (hp_deg.trans hs_card.symm))
  have hp_card : standardizedCubicWitness.roots.card = 3 := hs_eq ▸ hs_card
  have hp_nodup : standardizedCubicWitness.roots.Nodup := hs_eq ▸ hs_nodup
  have hp_splits : standardizedCubicWitness.Splits := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic (hp_card.trans hp_deg.symm)]
    induction standardizedCubicWitness.roots using Multiset.induction_on with
    | empty => simp [Splits.one]
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact Splits.mul (Splits.X_sub_C a) ih
  have ha1 : signedCoeff 3 standardizedCubicWitness 1 = 0 := by
    rw [signedCoeff_def, standardizedCubicWitness_def]
    simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have ha2 : signedCoeff 3 standardizedCubicWitness 2 = -1 := by
    rw [signedCoeff_def, standardizedCubicWitness_def]
    simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have ha3 : signedCoeff 3 standardizedCubicWitness 3 = 1 / 6 := by
    rw [signedCoeff_def, standardizedCubicWitness_def]
    simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hk1 : finiteFreeCumulant 3 standardizedCubicWitness 1 = 0 := by
    rw [finiteFreeCumulant_one (by omega) hp_monic hp_deg, ha1]; norm_num
  have hk2 : finiteFreeCumulant 3 standardizedCubicWitness 2 = 1 := by
    rw [finiteFreeCumulant_two (by omega) hp_monic hp_deg, ha1, ha2]; norm_num
  have hk3 : finiteFreeCumulant 3 standardizedCubicWitness 3 = 3 / 4 := by
    rw [finiteFreeCumulant_three (le_rfl : 3 ≤ 3) hp_monic hp_deg, ha1, ha2, ha3]; norm_num
  have hm3 : standardizedCubicWitness.rootMoment 3 = 1 / 6 := by
    rw [rootMoment_three_eq_finiteFreeCumulant (by omega) hp_monic hp_deg hp_card, hk1, hk2, hk3]
    norm_num
  refine ⟨hp_monic, hp_deg, hp_splits, hp_card, hp_nodup, hk1, hk2, hm3, fun n hn ↦ ?_⟩
  have hlo := berryEsseen_lower_bound_deg_three hn hp_monic hp_deg hp_card hk1 hk2
  have hhi := berryEsseen_upper_bound (by omega) hp_monic hp_deg hp_card hk1 hk2 hn
  rw [hm3, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at hlo
  refine ⟨?_, hhi⟩
  linarith [show (3 : ℝ) * (3 : ℝ) * Real.sqrt (n : ℝ) = 9 * Real.sqrt (n : ℝ) by ring]

/-- **Errata counterexample for Theorem 1.1 (`m_2 = 1` vs. `κ_2 = 1`)**: at `d = 2`, the monic
real-rooted polynomial `p(X) = X^2 - 1` has `m_1(p) = 0` and `m_2(p) = 1` (hence `κ_2(p) = 2 ≠ 1`),
and satisfies `D_{1/√n}(p^{⊞_2 n}) = X^2 - 1` for every `1 ≤ n`. Consequently,
`L(D_{1/√n}(p^{⊞_2 n}), D_{1/√2}(H_2)) = L(X^2 - 1, X^2 - 1/2) > 0` is independent of `n`, so no
constant `C_2` can bound it by `C_2 / √n` for all `1 ≤ n`. -/
theorem theorem_one_one_unit_second_moment_counterexample :
    let p : ℝ[X] := X ^ 2 - 1
    p.Monic ∧ p.natDegree = 2 ∧ p.Splits ∧ p.roots.card = 2 ∧
      p.rootMoment 1 = 0 ∧ p.rootMoment 2 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → standardizedConvolution 2 p n = p) ∧
      0 < polyLevyDist p (rescaledHermitePoly 2) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        polyLevyDist (standardizedConvolution 2 p n) (rescaledHermitePoly 2) <
          C / Real.sqrt (n : ℝ) := by
  intro p
  have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have hp_monic : p.Monic := by
    rw [Monic, leadingCoeff, hp_deg]; dsimp only [p]
    simp only [coeff_sub, coeff_X_pow, coeff_one]; norm_num
  have hp_fac : p = (X - C (-1 : ℝ)) * (X - C 1) := by
    dsimp only [p]; simp only [C_neg, C_1]; ring
  have hp_roots : p.roots = {-1, 1} := by
    rw [hp_fac, show (X - C (-1 : ℝ)) * (X - C 1) =
      (({(-1 : ℝ), 1} : Multiset ℝ).map fun r ↦ X - C r).prod by simp,
      roots_multiset_prod_X_sub_C]
  have hp_card : p.roots.card = 2 := by rw [hp_roots]; simp
  have hp_splits : p.Splits := by
    rw [hp_fac]; exact Splits.mul (Splits.X_sub_C _) (Splits.X_sub_C _)
  have hm1 : p.rootMoment 1 = 0 := by
    rw [rootMoment_def, hp_deg, hp_roots]; simp
  have hm2 : p.rootMoment 2 = 1 := by
    rw [rootMoment_def, hp_deg, hp_roots]; simp; norm_num
  have hk1 : finiteFreeCumulant 2 p 1 = 0 := by
    rw [finiteFreeCumulant_one_eq_rootMoment (by omega) hp_monic hp_deg hp_card, hm1]
  have hk2 : finiteFreeCumulant 2 p 2 = 2 := by
    rw [finiteFreeCumulant_two_eq_rootMoment le_rfl hp_monic hp_deg hp_card, hm1, hm2]; norm_num
  have hconv : ∀ n : ℕ, 1 ≤ n → standardizedConvolution 2 p n = p := by
    intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine eq_of_finiteFreeCumulant_eq (monic_standardizedConvolution hp_monic hp_deg n)
      (natDegree_standardizedConvolution hp_monic hp_deg n) hp_monic hp_deg fun k hk1' hk2' ↦ ?_
    interval_cases k
    · rw [finiteFreeCumulant_standardizedConvolution hp_monic hp_deg n le_rfl (by omega), hk1,
        mul_zero, mul_zero]
    · rw [finiteFreeCumulant_standardizedConvolution hp_monic hp_deg n (by omega) le_rfl, hk2,
        div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
      field_simp [hn_ne]
  have hdist_pos : 0 < polyLevyDist p (rescaledHermitePoly 2) := by
    by_contra hle
    push Not at hle
    have hzero : polyLevyDist p (rescaledHermitePoly 2) = 0 :=
      le_antisymm hle (polyLevyDist_nonneg _ _)
    have hmeas_eq : p.rootDistribution = (rescaledHermitePoly 2).rootDistribution := by
      have hp_prob : MeasureTheory.IsProbabilityMeasure p.rootDistribution :=
        isProbabilityMeasure_rootDistribution (p := p) (by rw [hp_deg]; omega)
          (by rw [hp_card, hp_deg])
      have hh_prob : MeasureTheory.IsProbabilityMeasure (rescaledHermitePoly 2).rootDistribution :=
        isProbabilityMeasure_rootDistribution (p := rescaledHermitePoly 2)
          (by rw [natDegree_rescaledHermitePoly]; omega)
          (by rw [card_roots_rescaledHermitePoly, natDegree_rescaledHermitePoly])
      exact (ProbabilityTheory.levyDist_eq_zero_iff).mp hzero
    have hm2_eq : p.rootMoment 2 = (rescaledHermitePoly 2).rootMoment 2 := by
      rw [rootMoment_eq_integral (hp_deg ▸ hp_card),
        rootMoment_eq_integral ((natDegree_rescaledHermitePoly 2).symm ▸
          card_roots_rescaledHermitePoly 2), hmeas_eq]
    rw [hm2, (rootMoments_rescaledHermitePoly le_rfl).2.1] at hm2_eq
    norm_num at hm2_eq
  refine ⟨hp_monic, hp_deg, hp_splits, hp_card, hm1, hm2, hconv, hdist_pos, ?_⟩
  rintro ⟨C, hC⟩
  set δ : ℝ := polyLevyDist p (rescaledHermitePoly 2)
  set N : ℕ := max 1 (Nat.ceil ((max C 1 / δ) ^ 2) + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_gt : (max C 1 / δ) ^ 2 < (N : ℝ) := by
    have h1 : (Nat.ceil ((max C 1 / δ) ^ 2) + 1 : ℕ) ≤ N := le_max_right _ _
    have h2 : ((Nat.ceil ((max C 1 / δ) ^ 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2
    linarith [Nat.le_ceil ((max C 1 / δ) ^ 2)]
  have hsqrt_gt : max C 1 / δ < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ max C 1 / δ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
  have hbound := hC N hN1
  rw [hconv N hN1] at hbound
  have h1 : C / Real.sqrt (N : ℝ) ≤ max C 1 / Real.sqrt (N : ℝ) :=
    div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have h2 : max C 1 / Real.sqrt (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))), mul_comm]
    rw [div_lt_iff₀ hdist_pos] at hsqrt_gt
    exact hsqrt_gt
  linarith

end Papers.arxiv_2310_15485

end
