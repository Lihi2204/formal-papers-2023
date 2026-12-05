module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wu, Xuejun Wang, "The von Bahr-Esseen
   type inequality under sub-linear expectations and applications", arXiv:2312.08781v1,
   https://arxiv.org/abs/2312.08781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.ChoquetEND
public import Mathlib.Data.PNat.Interval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The von Bahr–Esseen Type Inequality under Sublinear Expectations

This module formalizes the bounded and unbounded von Bahr–Esseen type tail inequalities for
extended negatively dependent (END) random variables under sublinear expectations from Section 2
and Section 4 of Wu and Wang ("The von Bahr-Esseen type inequality under sub-linear expectations
and applications", `arXiv:2312.08781v1`) under standard Lean axioms, together with intended-domain
non-vacuity witnesses exhibiting strict Knightian ambiguity.

## Main declarations

* `Papers.arxiv_2312_08781.thm2_1_upper`, `Papers.arxiv_2312_08781.thm2_1`: von Bahr–Esseen
  type tail inequalities for bounded upper-END and two-sided END sequences (`1 < p ≤ 2`).
* `Papers.arxiv_2312_08781.thm2_2_upper`, `Papers.arxiv_2312_08781.thm2_2_upper_toReal`,
  `Papers.arxiv_2312_08781.thm2_2`, `Papers.arxiv_2312_08781.thm2_2_toReal`: von Bahr–Esseen
  type tail inequalities for unbounded upper-END and two-sided END sequences (`1 < p ≤ 2`), in
  unconditional `EReal` form and finite-moment `ℝ` form.
* `Papers.arxiv_2312_08781.exists_thm2_1_witness`,
  `Papers.arxiv_2312_08781.exists_thm2_2_witness`: non-degenerate intended-domain witnesses on
  `infinitePiSymmetricCredal` with strict second-moment Knightian ambiguity `1 < 4`.

## Source correspondence

Corresponds to the bounded and unbounded von Bahr–Esseen type inequalities in Section 2 and their
proofs in Section 4 of `main.tex`:
- Bounded upper-END and two-sided END von Bahr–Esseen inequalities (`Theorem 2.1`, `(M1)`--`(M2)`,
  proof steps `(P1)`--`(P3)`): `thm2_1_upper`, `thm2_1`.
- Unbounded upper-END and two-sided END von Bahr–Esseen inequalities (`Theorem 2.2`,
  `(M3)`--`(M4)`, proof steps `(P4)`--`(P6)`): `thm2_2_upper`, `thm2_2_upper_toReal`, `thm2_2`,
  `thm2_2_toReal`.
- Intended-domain witnesses: `exists_thm2_1_witness`, `exists_thm2_2_witness`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Papers.arxiv_2312_08781

/-! ### 0. Hyperbolic cosine and `EReal` auxiliary inequalities -/

section AuxInequalities

private lemma one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  rw [show Real.cosh = fun t : ℝ ↦ (Real.exp t + Real.exp (-t)) / 2 from funext Real.cosh_eq,
    Real.sinh_eq]
  have hd := ((Real.hasDerivAt_exp x).add
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  simpa [mul_neg, mul_one, sub_eq_add_neg] using hd

private lemma hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  rw [show Real.sinh = fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2 from funext Real.sinh_eq,
    Real.cosh_eq]
  have hd := ((Real.hasDerivAt_exp x).sub
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  simpa [mul_neg, mul_one, sub_neg_eq_add] using hd

private lemma exp_sub_one_sub_le_two_mul_cosh_sub_one (x : ℝ) :
    Real.exp x - 1 - x ≤ 2 * (Real.cosh x - 1) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  rw [Real.cosh_eq]; linarith

private noncomputable def coshRatio (p x : ℝ) : ℝ :=
  if x = 0 then (if p = 2 then 1 / 2 else 0) else (Real.cosh x - 1) / |x| ^ p

private lemma coshRatio_neg (p x : ℝ) : coshRatio p (-x) = coshRatio p x := by
  simp only [coshRatio, neg_eq_zero, Real.cosh_neg, abs_neg]

private lemma cosh_sub_one_sub_half_sq_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.cosh t - 1 - t ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x ↦ Real.sinh x - x
  have hh_d : ∀ x : ℝ, HasDerivAt h (Real.cosh x - 1) x := fun x ↦
    (hasDerivAt_sinh x).fun_sub (hasDerivAt_id x)
  have hh_m : Monotone h := monotone_of_deriv_nonneg (fun x ↦ (hh_d x).differentiableAt)
    fun x ↦ by rw [(hh_d x).deriv]; exact sub_nonneg.mpr (one_le_cosh x)
  let g : ℝ → ℝ := fun x ↦ Real.cosh x - 1 - x ^ 2 / 2
  have hg_d : ∀ x : ℝ, HasDerivAt g (h x) x := fun x ↦
    (((hasDerivAt_cosh x).sub_const 1).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by simp [h])
  have hg_m : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_cosh.sub continuous_const).sub
        ((continuous_pow 2).div_const 2)).continuousOn
      (fun x _ ↦ (hg_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hg_d x).deriv]; simpa [h] using hh_m hx.le
  simpa [g] using hg_m (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

private lemma mul_sinh_sub_two_cosh_sub_one_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t * Real.sinh t - 2 * (Real.cosh t - 1) := by
  let ψ : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hψ_d : ∀ x : ℝ, HasDerivAt ψ (x * Real.sinh x) x := fun x ↦
    (((hasDerivAt_id x).fun_mul (hasDerivAt_cosh x)).fun_sub (hasDerivAt_sinh x)).congr_deriv
      (by simp)
  have hψ_m : MonotoneOn ψ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      (fun x _ ↦ (hψ_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hψ_d x).deriv]; exact mul_nonneg hx.le (sinh_nonneg hx.le)
  let φ : ℝ → ℝ := fun x ↦ x * Real.sinh x - 2 * (Real.cosh x - 1)
  have hφ_d : ∀ x : ℝ, HasDerivAt φ (ψ x) x := fun x ↦
    (((hasDerivAt_id x).fun_mul (hasDerivAt_sinh x)).fun_sub
      (((hasDerivAt_cosh x).sub_const 1).const_mul 2)).congr_deriv (by simp [ψ]; ring)
  have hφ_m : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_id.mul Real.continuous_sinh).sub
        ((Real.continuous_cosh.sub continuous_const).const_mul 2)).continuousOn
      (fun x _ ↦ (hφ_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hφ_d x).deriv]
        simpa [ψ] using hψ_m (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le
  simpa [φ] using hφ_m (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

private lemma coshRatio_monoOn {p : ℝ} (hp2 : p ≤ 2) :
    MonotoneOn (coshRatio p) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt; · exact le_rfl
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
  · rw [show coshRatio p b = (Real.cosh b - 1) / b ^ p by
      dsimp only [coshRatio]; rw [ite_eq_right hab_lt.ne', abs_of_pos hab_lt]]
    by_cases hp_eq : p = 2
    · subst hp_eq; dsimp only [coshRatio]
      rw [ite_eq_left (rfl : (0 : ℝ) = 0), ite_eq_left (rfl : (2 : ℝ) = 2), Real.rpow_two,
        le_div_iff₀ (sq_pos_of_pos hab_lt)]
      linarith [cosh_sub_one_sub_half_sq_nonneg hab_lt.le]
    · dsimp only [coshRatio]; rw [ite_eq_left (rfl : (0 : ℝ) = 0), ite_eq_right hp_eq]
      exact div_nonneg (sub_nonneg.mpr (one_le_cosh b)) (Real.rpow_pos_of_pos hab_lt p).le
  · have hb_pos : 0 < b := ha_pos.trans hab_lt
    let f : ℝ → ℝ := fun t ↦ (Real.cosh t - 1) * t ^ (-p)
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt f (t ^ (-p - 1) * (t * Real.sinh t - p * (Real.cosh t - 1))) t :=
      fun t ht ↦ by
      have ht_pos : 0 < t := ht
      have hrpow : t ^ (-p) = t * t ^ (-p - 1) := by
        conv_lhs => rw [show (-p : ℝ) = 1 + (-p - 1) by ring]
        rw [Real.rpow_add ht_pos, Real.rpow_one]
      exact (((hasDerivAt_cosh t).sub_const 1).fun_mul
        (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht_pos.ne'))).congr_deriv
        (by rw [hrpow]; ring)
    have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) :=
      fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff.continuousOn
      (by rw [interior_Ioi]; exact hdiff) fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]
        have h1 : 0 ≤ Real.cosh t - 1 := sub_nonneg.mpr (one_le_cosh t)
        exact mul_nonneg (Real.rpow_nonneg ht.le _)
          ((mul_sinh_sub_two_cosh_sub_one_nonneg ht.le).trans (by nlinarith))
    have hpt : ∀ x : ℝ, 0 < x → coshRatio p x = f x := fun x hx ↦ by
      dsimp only [coshRatio, f]
      rw [ite_eq_right hx.ne', abs_of_pos hx, div_eq_mul_inv, Real.rpow_neg hx.le]
    rw [hpt a ha_pos, hpt b hb_pos]; exact hmono ha_pos hb_pos hab_lt.le

private lemma exp_mul_le_of_abs_le {p t ε x : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (ht : 0 < t) (hε : 0 < ε) (hx : |x| ≤ ε) :
    Real.exp (t * x) ≤ 1 + t * x + 2 * (Real.cosh (t * ε) - 1) / ε ^ p * |x| ^ p := by
  by_cases hx0 : x = 0
  · subst hx0; simp [Real.zero_rpow hp0.ne']
  · have htx0 : t * x ≠ 0 := mul_ne_zero ht.ne' hx0
    have h1 := exp_sub_one_sub_le_two_mul_cosh_sub_one (t * x)
    have hratio_eq : coshRatio p (t * x) = coshRatio p |t * x| := by
      rcases le_total 0 (t * x) with hp | hn; · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn, coshRatio_neg]
    have hle_ratio : coshRatio p |t * x| ≤ coshRatio p (t * ε) :=
      coshRatio_monoOn hp2 (abs_nonneg _) (mul_pos ht hε).le
        (by rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hx ht.le)
    have hcr : (Real.cosh (t * x) - 1) / |t * x| ^ p ≤ (Real.cosh (t * ε) - 1) / (t * ε) ^ p := by
      have htε : 0 < t * ε := mul_pos ht hε
      rw [show (Real.cosh (t * x) - 1) / |t * x| ^ p = coshRatio p (t * x) by
          dsimp only [coshRatio]; rw [ite_eq_right htx0],
        show (Real.cosh (t * ε) - 1) / (t * ε) ^ p = coshRatio p (t * ε) by
          dsimp only [coshRatio]; rw [ite_eq_right htε.ne', abs_of_pos htε], hratio_eq]
      exact hle_ratio
    have hcosh_le := (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr htx0) p)).mp hcr
    rw [show (Real.cosh (t * ε) - 1) / (t * ε) ^ p * |t * x| ^ p =
        (Real.cosh (t * ε) - 1) / ε ^ p * |x| ^ p by
      rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le hε.le, Real.mul_rpow ht.le (abs_nonneg x)]
      field_simp [(Real.rpow_pos_of_pos ht p).ne', (Real.rpow_pos_of_pos hε p).ne']] at hcosh_le
    calc Real.exp (t * x) ≤ 1 + t * x + 2 * (Real.cosh (t * x) - 1) := by linarith
      _ ≤ 1 + t * x + 2 * ((Real.cosh (t * ε) - 1) / ε ^ p * |x| ^ p) := by gcongr
      _ = 1 + t * x + 2 * (Real.cosh (t * ε) - 1) / ε ^ p * |x| ^ p := by ring

private lemma ereal_prod_nonneg (s : Finset ℕ+) {a : ℕ+ → EReal}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ ∏ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact EReal.mul_nonneg (ha i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

private lemma ereal_prod_le_prod (s : Finset ℕ+) {a b : ℕ+ → EReal}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mul_le_mul_of_nonneg_right (hab i (Finset.mem_insert_self i t))
      (ereal_prod_nonneg t fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))).trans
      (mul_le_mul_of_nonneg_left (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)))
        ((ha i (Finset.mem_insert_self i t)).trans (hab i (Finset.mem_insert_self i t))))

private lemma ereal_sum_nonneg (s : Finset ℕ+) {a : ℕ+ → EReal}
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add_nonneg (ha i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

private lemma ereal_ne_top_of_sum_ne_top {s : Finset ℕ+} {a : ℕ+ → EReal}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i ≠ ⊤) : ∀ i ∈ s, a i ≠ ⊤ := by
  induction s using Finset.induction_on with
  | empty => intro i hi; simp at hi
  | insert i t hi ih =>
    rw [Finset.sum_insert hi] at hsum
    have ha_t := ereal_sum_nonneg t fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hi_top : a i ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot ((EReal.bot_lt_coe 0).trans_le ha_t).ne'] at hsum
      exact hsum rfl
    have ht_top : ∑ j ∈ t, a j ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot
        ((EReal.bot_lt_coe 0).trans_le (ha i (Finset.mem_insert_self i t))).ne'] at hsum
      exact hsum rfl
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj_t
    · exact hi_top
    · exact ih (fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)) ht_top j hj_t

private lemma ereal_sum_coe_toReal (s : Finset ℕ+) {a : ℕ+ → EReal}
    (ha_nn : ∀ i ∈ s, 0 ≤ a i) (ha_top : ∀ i ∈ s, a i ≠ ⊤) :
    ∑ i ∈ s, a i = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add,
      ih (fun j hj ↦ ha_nn j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha_top j (Finset.mem_insert_of_mem hj)),
      EReal.coe_toReal (ha_top i (Finset.mem_insert_self i t))
        ((EReal.bot_lt_coe 0).trans_le (ha_nn i (Finset.mem_insert_self i t))).ne']

private lemma ereal_coe_prod (s : Finset ℕ+) (r : ℕ+ → ℝ) :
    ∏ i ∈ s, (r i : EReal) = ((∏ i ∈ s, r i : ℝ) : EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, EReal.coe_mul]


private lemma ereal_mul_self_add {a : ℝ} (ha : 0 ≤ a) {z : EReal} (hz : 0 ≤ z) :
    (a : EReal) * z + (a : EReal) * z = ((2 * a : ℝ) : EReal) * z := by
  induction z with
  | bot => exact absurd hz (by simp)
  | top =>
    rcases ha.eq_or_lt with rfl | ha_pos; · simp
    · rw [EReal.coe_mul_top_of_pos ha_pos, EReal.coe_mul_top_of_pos (by linarith),
        EReal.top_add_top]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul]; congr 1; ring


private lemma ereal_neg_eq_zero {a : EReal} (h : -a = 0) : a = 0 := by
  simpa using congrArg Neg.neg h

private lemma clamp_abs_le {c x : ℝ} (hc : 0 ≤ c) : |max (-c) (min x c)| ≤ |x| := by
  rcases le_total x (-c) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, abs_neg, abs_of_nonneg hc,
      abs_of_nonpos (h1.trans (neg_nonpos.mpr hc))]; linarith
  · rcases le_total x c with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1]
    · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg hc,
        abs_of_nonneg (hc.trans h2)]; exact h2

private lemma abs_sub_clamp_eq_max {c x : ℝ} (hc : 0 ≤ c) :
    |x - max (-c) (min x c)| = max (|x| - c) 0 := by
  rcases le_total x (-c) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1),
      abs_of_nonpos (h1.trans (neg_nonpos.mpr hc)), max_eq_left (by linarith)]; ring
  · rcases le_total x c with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩))]
    · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h2),
        abs_of_nonneg (hc.trans h2), max_eq_left (by linarith)]

private lemma clamp_centered_props {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh) {K c : ℝ} (hc : 0 ≤ c)
    {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗) (hEND : IsUpperENDWith Eh X K) :
    let X₁ : ℕ+ → Ω → ℝ := fun i ω ↦ max (-c) (min (X i ω) c)
    let Z : ℕ+ → Ω → ℝ := fun i ω ↦ X₁ i ω - (Eh (X₁ i)).toReal
    (∀ i, X₁ i ∈ 𝓗) ∧ (∀ i ω, |X₁ i ω| ≤ c) ∧
      (∀ i, ((Eh (X₁ i)).toReal : EReal) = Eh (X₁ i) ∧ |(Eh (X₁ i)).toReal| ≤ c) ∧
      (∀ i, Z i ∈ 𝓗) ∧ IsUpperENDWith Eh Z K ∧ (∀ i, Eh (Z i) ≤ 0) ∧
      (∀ i ω, |Z i ω| ≤ 2 * c) := by
  intro X₁ Z
  have hX₁_mem : ∀ i, X₁ i ∈ 𝓗 := fun i ↦
    hEh.isPengObservableSpace.comp_one (hX_mem i) (isPengBoundedLip_clamp c).isPengLocalLip
  have hX₁_bdd : ∀ i ω, |X₁ i ω| ≤ c := fun i ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hX₁_fin := fun i ↦ hEh.eq_coe_toReal_of_abs_le_const (hX₁_mem i) (hX₁_bdd i)
  refine ⟨hX₁_mem, hX₁_bdd, hX₁_fin,
    fun i ↦ hEh.isPengObservableSpace.sub_mem (hX₁_mem i) (hEh.isPengObservableSpace.const_mem _),
    (hEND.clamp (fun _ ↦ c)).sub_const (fun i ↦ (Eh (X₁ i)).toReal), fun i ↦ ?_, fun i ω ↦ ?_⟩
  · dsimp only [Z]; rw [hEh.map_sub_const (hX₁_mem i), ← (hX₁_fin i).1, EReal.toReal_coe,
      ← EReal.coe_sub, sub_self, EReal.coe_zero]
  · have htri : |X₁ i ω - (Eh (X₁ i)).toReal| ≤ |X₁ i ω| + |(Eh (X₁ i)).toReal| := by
      simpa [sub_eq_add_neg] using abs_add_le (X₁ i ω) (-(Eh (X₁ i)).toReal)
    linarith [hX₁_bdd i ω, (hX₁_fin i).2]


end AuxInequalities

/-! ### 1. Bounded von Bahr–Esseen type inequality -/

section BoundedVonBahrEsseen

private lemma thm2_1_upper_exp_bound {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p ε K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε)
    {Z : ℕ+ → Ω → ℝ} (hZ_mem : ∀ n, Z n ∈ 𝓗)
    (hEND : IsUpperENDWith Eh Z K) (hmean : ∀ n, Eh (Z n) ≤ 0)
    (hbdd : ∀ n ω, |Z n ω| ≤ ε) (n : ℕ+) {t : ℝ} (ht : 0 < t) :
    pengUpperCapacity 𝓗 Eh {ω | ε < ∑ i ∈ Finset.Icc 1 n, Z i ω} ≤
      K * Real.exp (-t * ε + 2 * (Real.cosh (t * ε) - 1) / ε ^ p *
        ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |Z i ω| ^ p)).toReal) := by
  let s : Finset ℕ+ := Finset.Icc (1 : ℕ+) n
  let f : ℝ → ℝ := fun x ↦ Real.exp (t * max (-ε) (min x ε))
  let c : ℝ := 2 * (Real.cosh (t * ε) - 1) / ε ^ p
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (one_le_cosh _)))
    (Real.rpow_pos_of_pos hε p).le
  have hf_lip : IsPengBoundedLip f := isPengBoundedLip_exp_mul_clamp t ε
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (Real.exp_pos _).le
  have hf_mono : Monotone f := fun x y hxy ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min hxy le_rfl)) ht.le)
  have hf_Z : ∀ i ω, f (Z i ω) = Real.exp (t * Z i ω) := fun i ω ↦ by
    have h := abs_le.mp (hbdd i ω); dsimp only [f]; rw [min_eq_left h.2, max_eq_right h.1]
  have hfZ_mem : ∀ i, (fun ω ↦ f (Z i ω)) ∈ 𝓗 := fun i ↦
    hEh.isPengObservableSpace.comp_one (hZ_mem i) hf_lip.isPengLocalLip
  have hprod_mem := hEh.isPengObservableSpace.prod_mem s fun i _ ↦ hfZ_mem i
  have hdom : ∀ ω, ({ω | ε < ∑ i ∈ s, Z i ω} : Set Ω).indicator (1 : Ω → ℝ) ω ≤
      Real.exp (-t * ε) * ∏ i ∈ s, f (Z i ω) := fun ω ↦ by
    rw [show ∏ i ∈ s, f (Z i ω) = Real.exp (t * ∑ i ∈ s, Z i ω) by
      simp_rw [hf_Z, ← Real.exp_sum, ← Finset.mul_sum], ← Real.exp_add]
    by_cases hω : ω ∈ {ω | ε < ∑ i ∈ s, Z i ω}
    · rw [Set.indicator_of_mem hω, Pi.one_apply, Real.one_le_exp_iff]
      have hmem : ε < ∑ i ∈ s, Z i ω := hω; nlinarith
    · rw [Set.indicator_of_notMem hω]; exact (Real.exp_pos _).le
  have hcap_le : (pengUpperCapacity 𝓗 Eh {ω | ε < ∑ i ∈ s, Z i ω} : EReal) ≤
      (Real.exp (-t * ε) : EReal) * (K : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f (Z i ω)) := by
    have h1 := hEh.pengUpperCapacity_le_of_indicator_le
      (hEh.isPengObservableSpace.smul_mem (Real.exp (-t * ε)) hprod_mem) hdom
    rw [hEh.map_smul_of_nonneg (Real.exp_pos _).le hprod_mem] at h1
    have h2 := (isUpperENDWith_iff.mp hEND).2 s (fun _ ↦ f) fun _ _ ↦ ⟨hf_lip, hf_nn, hf_mono⟩
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.mpr (Real.exp_pos _).le)
  have hfactor : ∀ i ∈ s,
      Eh (fun ω ↦ f (Z i ω)) ≤ ((Real.exp (c * (Eh (fun ω ↦ |Z i ω| ^ p)).toReal) : ℝ) : EReal) :=
    fun i _ ↦ by
    have hZp_mem := hEh.isPengObservableSpace.abs_rpow_mem (hZ_mem i) hp1.le
    have hZ_fin := hEh.eq_coe_toReal_of_abs_le_const (hZ_mem i) (hbdd i)
    have hZp_fin := hEh.eq_coe_toReal_of_abs_le_const hZp_mem fun ω ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hbdd i ω) (zero_le_one.trans hp1.le)
    let g := fun ω ↦ t * Z i ω + c * |Z i ω| ^ p
    have hg_mem : g ∈ 𝓗 := hEh.isPengObservableSpace.add_mem
      (hEh.isPengObservableSpace.smul_mem t (hZ_mem i))
      (hEh.isPengObservableSpace.smul_mem c hZp_mem)
    have hm := hEh.mono (hfZ_mem i) (hEh.isPengObservableSpace.add_mem hg_mem
      (hEh.isPengObservableSpace.const_mem 1)) fun ω ↦ by
      change f (Z i ω) ≤ g ω + 1; rw [hf_Z]
      linarith [exp_mul_le_of_abs_le (zero_lt_one.trans hp1) hp2 ht hε (hbdd i ω)]
    change Eh (fun ω ↦ f (Z i ω)) ≤ Eh (fun ω ↦ g ω + 1) at hm
    rw [hEh.map_add_const hg_mem 1] at hm
    have hadd := hEh.map_add_le (hEh.isPengObservableSpace.smul_mem t (hZ_mem i))
      (hEh.isPengObservableSpace.smul_mem c hZp_mem)
      (fun h ↦ by
        have ht_le : (t : EReal) * Eh (Z i) ≤ 0 := by
          rw [← hZ_fin.1, ← EReal.coe_mul, EReal.coe_nonpos]
          exact mul_nonpos_of_nonneg_of_nonpos ht.le (EReal.toReal_nonpos (hmean i))
        rw [hEh.map_smul_of_nonneg ht.le (hZ_mem i)] at h; exact absurd (h.1 ▸ ht_le) (by simp))
      (fun h ↦ by
        rw [hEh.map_smul_of_nonneg hc_nn hZp_mem, ← hZp_fin.1, ← EReal.coe_mul] at h
        exact EReal.coe_ne_top _ h.2)
    rw [hEh.map_smul_of_nonneg ht.le (hZ_mem i), hEh.map_smul_of_nonneg hc_nn hZp_mem,
      ← hZ_fin.1, ← hZp_fin.1, ← EReal.coe_mul, ← EReal.coe_mul] at hadd
    have hEZ_le : t * (Eh (Z i)).toReal ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht.le (EReal.toReal_nonpos (hmean i))
    have hbound : Eh (fun ω ↦ f (Z i ω)) ≤
        ((1 + c * (Eh (fun ω ↦ |Z i ω| ^ p)).toReal : ℝ) : EReal) :=
      calc Eh (fun ω ↦ f (Z i ω)) ≤ Eh g + ((1 : ℝ) : EReal) := hm
        _ ≤ ((t * (Eh (Z i)).toReal : ℝ) : EReal) +
              ((c * (Eh (fun ω ↦ |Z i ω| ^ p)).toReal : ℝ) : EReal) + ((1 : ℝ) : EReal) :=
            add_le_add hadd le_rfl
        _ = ((t * (Eh (Z i)).toReal + c * (Eh (fun ω ↦ |Z i ω| ^ p)).toReal + 1 : ℝ) : EReal) := by
            rw [← EReal.coe_add, ← EReal.coe_add]
        _ ≤ ((1 + c * (Eh (fun ω ↦ |Z i ω| ^ p)).toReal : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.mpr (by linarith)
    exact hbound.trans (EReal.coe_le_coe_iff.mpr (by
      linarith [Real.add_one_le_exp (c * (Eh (fun ω ↦ |Z i ω| ^ p)).toReal)]))
  have hprod_le := ereal_prod_le_prod s
    (fun i _ ↦ hEh.nonneg_of_nonneg (hfZ_mem i) fun _ ↦ hf_nn _) hfactor
  have hprod_rhs : ∏ i ∈ s, ((Real.exp (c * (Eh (fun ω ↦ |Z i ω| ^ p)).toReal) : ℝ) : EReal) =
      ((Real.exp (c * ∑ i ∈ s, (Eh (fun ω ↦ |Z i ω| ^ p)).toReal) : ℝ) : EReal) := by
    rw [ereal_coe_prod]; congr 1; rw [← Real.exp_sum, Finset.mul_sum]
  have htot := hcap_le.trans (mul_le_mul_of_nonneg_left (hprod_le.trans_eq hprod_rhs)
    (mul_nonneg (EReal.coe_nonneg.mpr (Real.exp_pos _).le)
      (EReal.coe_nonneg.mpr (zero_le_one.trans hEND.one_le))))
  rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff] at htot
  refine htot.trans_eq ?_
  rw [mul_comm (Real.exp (-t * ε)) K, mul_assoc K, ← Real.exp_add]

/-- **Bounded upper-END von Bahr–Esseen type inequality**: for `1 < p ≤ 2`, `0 < ε`, and a
sequence `Z` of upper END observables with `Eh (Z n) ≤ 0` and `|Z n ω| ≤ ε`, the upper capacity
`V(∑_{i=1}^n Z_i > ε)` is bounded by `K * exp 1 * ε ^ (-p) * ∑_{i=1}^n (Eh |Z_i|^p).toReal`. -/
theorem thm2_1_upper {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p ε K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε)
    {Z : ℕ+ → Ω → ℝ} (hZ_mem : ∀ n, Z n ∈ 𝓗)
    (hEND : IsUpperENDWith Eh Z K) (hmean : ∀ n, Eh (Z n) ≤ 0)
    (hbdd : ∀ n ω, |Z n ω| ≤ ε) (n : ℕ+) :
    pengUpperCapacity 𝓗 Eh {ω | ε < ∑ i ∈ Finset.Icc 1 n, Z i ω} ≤
      K * Real.exp 1 * ε ^ (-p) * ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |Z i ω| ^ p)).toReal := by
  let s : Finset ℕ+ := Finset.Icc (1 : ℕ+) n
  let S : ℝ := ∑ i ∈ s, (Eh (fun ω ↦ |Z i ω| ^ p)).toReal
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ EReal.toReal_nonneg (hEh.nonneg_of_nonneg
    (hEh.isPengObservableSpace.abs_rpow_mem (hZ_mem i) hp1.le) fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) p)
  have hK1 : 1 ≤ K := hEND.one_le
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hV0 : pengUpperCapacity 𝓗 Eh {ω | ε < ∑ i ∈ s, Z i ω} ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
      let u : ℝ := max 2 ((K + 1) / δ)
      have hu1 : 1 < u := by have : 2 ≤ u := le_max_left _ _; linarith
      let t : ℝ := ε⁻¹ * Real.log u
      have hbound := thm2_1_upper_exp_bound hEh hp1 hp2 hε hZ_mem hEND hmean hbdd n
        (mul_pos (inv_pos.mpr hε) (Real.log_pos hu1))
      rw [show -t * ε + 2 * (Real.cosh (t * ε) - 1) / ε ^ p * S = -Real.log u by
          rw [← hS0, mul_zero, add_zero]; simp only [t]; field_simp [hε.ne'],
        Real.exp_neg, Real.exp_log (zero_lt_one.trans hu1)] at hbound
      have h2 : u⁻¹ ≤ δ / (K + 1) := by
        rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans hu1),
          show δ / (K + 1) * u = u * δ / (K + 1) by ring]
        exact (one_le_div (by linarith : 0 < K + 1)).mpr ((div_le_iff₀ hδ).mp (le_max_right _ _))
      calc pengUpperCapacity 𝓗 Eh {ω | ε < ∑ i ∈ s, Z i ω} ≤ K * u⁻¹ := hbound
        _ ≤ K * (δ / (K + 1)) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ ≤ (K + 1) * (δ / (K + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le (by linarith))
        _ = δ := by field_simp [show K + 1 ≠ 0 by linarith]
    calc pengUpperCapacity 𝓗 Eh {ω | ε < ∑ i ∈ s, Z i ω} ≤ 0 := hV0
      _ = K * Real.exp 1 * ε ^ (-p) * S := by rw [← hS0, mul_zero]
  · have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
    let u : ℝ := 1 + ε ^ p / S
    have hu_gt1 : 1 < u := lt_add_of_pos_right 1 (div_pos hεp_pos hS_pos)
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
    let t : ℝ := ε⁻¹ * Real.log u
    have hbound := thm2_1_upper_exp_bound hEh hp1 hp2 hε hZ_mem hEND hmean hbdd n
      (mul_pos (inv_pos.mpr hε) (Real.log_pos hu_gt1))
    have htε : t * ε = Real.log u := by simp only [t]; field_simp [hε.ne']
    have hcosh_eq : 2 * (Real.cosh (t * ε) - 1) / ε ^ p * S = ε ^ p / (ε ^ p + S) := by
      rw [htε, Real.cosh_eq, Real.exp_log hu_pos, Real.exp_neg, Real.exp_log hu_pos,
        show u = (ε ^ p + S) / S by dsimp only [u]; field_simp [hS_pos.ne']; ring]
      field_simp [hεp_pos.ne', hS_pos.ne', (add_pos hεp_pos hS_pos).ne']; ring
    have hexp_le : Real.exp (-t * ε + 2 * (Real.cosh (t * ε) - 1) / ε ^ p * S) ≤
        Real.exp 1 * ε ^ (-p) * S := by
      rw [show -t * ε + 2 * (Real.cosh (t * ε) - 1) / ε ^ p * S =
        -(t * ε) + 2 * (Real.cosh (t * ε) - 1) / ε ^ p * S by ring,
        hcosh_eq, htε, Real.exp_add, Real.exp_neg, Real.exp_log hu_pos,
        show u⁻¹ = S / (ε ^ p + S) by
          dsimp only [u]; field_simp [hS_pos.ne', (add_pos hεp_pos hS_pos).ne']; ring]
      have hfrac2 : S / (ε ^ p + S) ≤ ε ^ (-p) * S := by
        rw [Real.rpow_neg hε.le, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hS_pos.le hεp_pos (le_add_of_nonneg_right hS_pos.le)
      calc (S / (ε ^ p + S)) * Real.exp (ε ^ p / (ε ^ p + S))
          ≤ (S / (ε ^ p + S)) * Real.exp 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ((div_le_one (add_pos hεp_pos hS_pos)).mpr
              (le_add_of_nonneg_right hS_pos.le))) (by positivity)
        _ ≤ (ε ^ (-p) * S) * Real.exp 1 := mul_le_mul_of_nonneg_right hfrac2 (Real.exp_pos 1).le
        _ = Real.exp 1 * ε ^ (-p) * S := by ring
    exact (hbound.trans (mul_le_mul_of_nonneg_left hexp_le (zero_le_one.trans hK1))).trans_eq
      (by ring)

/-- **Bounded two-sided END von Bahr–Esseen type inequality**: for `1 < p ≤ 2`, `0 < ε`, and a
sequence `Z` of END observables with `Eh (Z n) = 0 = pengLowerExpectation Eh (Z n)` and
`|Z n ω| ≤ ε`, `V(|∑_{i=1}^n Z_i| > ε)` is bounded by
`2 * K * exp 1 * ε ^ (-p) * ∑_{i=1}^n (Eh |Z_i|^p).toReal`. -/
theorem thm2_1 {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p ε K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε)
    {Z : ℕ+ → Ω → ℝ} (hZ_mem : ∀ n, Z n ∈ 𝓗)
    (hEND : IsENDWith Eh Z K)
    (hmean : ∀ n, Eh (Z n) = 0 ∧ pengLowerExpectation Eh (Z n) = 0)
    (hbdd : ∀ n ω, |Z n ω| ≤ ε) (n : ℕ+) :
    pengUpperCapacity 𝓗 Eh {ω | ε < |∑ i ∈ Finset.Icc 1 n, Z i ω|} ≤
      2 * K * Real.exp 1 * ε ^ (-p) *
        ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |Z i ω| ^ p)).toReal := by
  have hsub : {ω | ε < |∑ i ∈ Finset.Icc 1 n, Z i ω|} ⊆
      {ω | ε < ∑ i ∈ Finset.Icc 1 n, Z i ω} ∪
        {ω | ε < ∑ i ∈ Finset.Icc 1 n, (-Z i) ω} := fun ω hω ↦ by
    have hω' : ε < |∑ i ∈ Finset.Icc 1 n, Z i ω| := hω
    rcases lt_abs.mp hω' with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using hneg)
  have hcap_union := (hEh.pengUpperCapacity_mono hsub).trans (hEh.pengUpperCapacity_union_le _ _)
  have hpos_bound := thm2_1_upper hEh hp1 hp2 hε hZ_mem hEND.isUpperENDWith
    (fun m ↦ (hmean m).1.le) hbdd n
  have hneg_bound := thm2_1_upper hEh hp1 hp2 hε
    (fun m ↦ hEh.isPengObservableSpace.neg_mem (hZ_mem m)) hEND.neg.isUpperENDWith
    (fun m ↦ by
      have hl := (hmean m).2; rw [pengLowerExpectation_apply] at hl
      exact (ereal_neg_eq_zero hl).le) (fun m ω ↦ by simpa [abs_neg] using hbdd m ω) n
  rw [show ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |(-Z i) ω| ^ p)).toReal =
    ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |Z i ω| ^ p)).toReal from
      Finset.sum_congr rfl fun i _ ↦ by simp [abs_neg]] at hneg_bound
  linarith

end BoundedVonBahrEsseen

/-! ### 2. Unbounded von Bahr–Esseen type inequality -/

section UnboundedVonBahrEsseen

/-- **Unbounded upper-END von Bahr–Esseen type inequality (`EReal` form)**: for `1 < p ≤ 2`,
upper END observables `X` with `Eh (X n) ≤ 0`, and any `x > 0`,
`V(∑_{i=1}^n X_i > x) ≤ 4 ^ p * (1 + K * exp 1) * x ^ (-p) * ∑_{i=1}^n Eh |X_i|^p`. -/
theorem thm2_2_upper {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗)
    (hEND : IsUpperENDWith Eh X K) (hmean : ∀ n, Eh (X n) ≤ 0)
    {x : ℝ} (hx : 0 < x) (n : ℕ+) :
    (pengUpperCapacity 𝓗 Eh {ω | x < ∑ i ∈ Finset.Icc 1 n, X i ω} : EReal) ≤
      (((4 : ℝ) ^ p * (1 + K * Real.exp 1) * x ^ (-p) : ℝ) : EReal) *
        ∑ i ∈ Finset.Icc 1 n, Eh (fun ω ↦ |X i ω| ^ p) := by
  let s : Finset ℕ+ := Finset.Icc (1 : ℕ+) n
  let C : ℝ := (4 : ℝ) ^ p * (1 + K * Real.exp 1) * x ^ (-p)
  let sumE : EReal := ∑ i ∈ s, Eh (fun ω ↦ |X i ω| ^ p)
  have hK1 : 1 ≤ K := hEND.one_le
  have hC_pos : 0 < C := by positivity
  have hterm_nn : ∀ i ∈ s, 0 ≤ Eh (fun ω ↦ |X i ω| ^ p) := fun i _ ↦
    hEh.nonneg_of_nonneg (hEh.isPengObservableSpace.abs_rpow_mem (hX_mem i) hp1.le)
      fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rcases le_or_gt (1 : EReal) ((C : EReal) * sumE) with hlarge | hsmall
  · exact (EReal.coe_le_coe_iff.mpr (hEh.pengUpperCapacity_le_one _)).trans
      (by simpa [C, sumE, EReal.coe_one] using hlarge)
  · have hsumE_top : sumE ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.coe_mul_top_of_pos hC_pos] at hsmall
      exact (lt_irrefl ⊤ (hsmall.trans (EReal.coe_lt_top 1))).elim
    have hterm_top := ereal_ne_top_of_sum_ne_top hterm_nn hsumE_top
    have hsumE_eq := ereal_sum_coe_toReal s hterm_nn hterm_top
    let S : ℝ := ∑ i ∈ s, (Eh (fun ω ↦ |X i ω| ^ p)).toReal
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ EReal.toReal_nonneg (hterm_nn i hi)
    have hCS_lt1 : C * S < 1 := by
      dsimp only [sumE] at hsmall
      rwa [hsumE_eq, ← EReal.coe_mul, ← EReal.coe_one, EReal.coe_lt_coe_iff] at hsmall
    let a : ℝ := x / 4
    have ha_pos : 0 < a := div_pos hx zero_lt_four
    let X₁ : ℕ+ → Ω → ℝ := fun i ω ↦ max (-a) (min (X i ω) a)
    let X₂ : ℕ+ → Ω → ℝ := fun i ω ↦ X i ω - X₁ i ω
    let Z : ℕ+ → Ω → ℝ := fun i ω ↦ X₁ i ω - (Eh (X₁ i)).toReal
    obtain ⟨hX₁_mem, hX₁_bdd, hX₁_fin, hZ_mem, hZ_END, hZ_mean, hZ_bdd_a⟩ :=
      clamp_centered_props hEh ha_pos.le hX_mem hEND
    have hZ_bdd : ∀ i ω, |Z i ω| ≤ x / 2 := fun i ω ↦
      (hZ_bdd_a i ω).trans_eq (by dsimp only [a]; ring)
    have hZ_cap := thm2_1_upper hEh hp1 hp2 (half_pos hx) hZ_mem hZ_END hZ_mean hZ_bdd n
    have hZp_le : ∀ i ∈ s,
        (Eh (fun ω ↦ |Z i ω| ^ p)).toReal ≤ (2 : ℝ) ^ p * (Eh (fun ω ↦ |X i ω| ^ p)).toReal :=
      fun i hi ↦ by
      have hXp_mem := hEh.isPengObservableSpace.abs_rpow_mem (hX_mem i) hp1.le
      have hX₁p_mem := hEh.isPengObservableSpace.abs_rpow_mem (hX₁_mem i) hp1.le
      have hX₁p_top := (hEh.ne_top_of_bounded hX₁p_mem fun ω ↦
        Real.rpow_le_rpow (abs_nonneg _) (hX₁_bdd i ω) (zero_le_one.trans hp1.le)).2
      have hX₁_jensen := hEh.jensen_abs_rpow_le (hX₁_mem i) hp1.le hX₁p_top
      have hleE : Eh (fun ω ↦ |X₁ i ω| ^ p) ≤ Eh (fun ω ↦ |X i ω| ^ p) :=
        hEh.mono hX₁p_mem hXp_mem fun ω ↦
          Real.rpow_le_rpow (abs_nonneg _) (clamp_abs_le ha_pos.le) (zero_le_one.trans hp1.le)
      have hX₁p_le_Xp := EReal.toReal_le_toReal hleE ((EReal.bot_lt_coe 0).trans_le
        (hEh.nonneg_of_nonneg hX₁p_mem fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
        (hterm_top i hi)
      have hcr := hEh.map_abs_add_rpow_le (hX₁_mem i)
        (hEh.isPengObservableSpace.const_mem (-(Eh (X₁ i)).toReal)) hp1.le
      rw [show (fun ω ↦ |X₁ i ω + -(Eh (X₁ i)).toReal| ^ p) = fun ω ↦ |Z i ω| ^ p by
        ext ω; simp [Z, sub_eq_add_neg], hEh.map_const] at hcr
      have hcr_le : Eh (fun ω ↦ |Z i ω| ^ p) ≤
          (((2 : ℝ) ^ (p - 1) * (2 * (Eh (fun ω ↦ |X i ω| ^ p)).toReal) : ℝ) : EReal) := by
        refine hcr.trans ?_; rw [EReal.coe_mul, two_mul, EReal.coe_add]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (EReal.coe_nonneg.mpr (by positivity))
        · rwa [EReal.coe_toReal (hterm_top i hi)
            ((EReal.bot_lt_coe 0).trans_le (hterm_nn i hi)).ne']
        · rw [abs_neg, EReal.coe_le_coe_iff]
          exact (hX₁_jensen.1.trans hX₁_jensen.2).trans hX₁p_le_Xp
      have hbot : Eh (fun ω ↦ |Z i ω| ^ p) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
        (hEh.nonneg_of_nonneg (hEh.isPengObservableSpace.abs_rpow_mem (hZ_mem i) hp1.le)
          fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).ne'
      have hcr_r : (Eh (fun ω ↦ |Z i ω| ^ p)).toReal ≤
          (2 : ℝ) ^ (p - 1) * (2 * (Eh (fun ω ↦ |X i ω| ^ p)).toReal) := by
        rw [← EReal.coe_le_coe_iff,
          EReal.coe_toReal (hcr_le.trans_lt (EReal.coe_lt_top _)).ne hbot]; exact hcr_le
      have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
      calc (Eh (fun ω ↦ |Z i ω| ^ p)).toReal
          ≤ (2 : ℝ) ^ (p - 1) * (2 * (Eh (fun ω ↦ |X i ω| ^ p)).toReal) := hcr_r
        _ = (2 : ℝ) ^ p * (Eh (fun ω ↦ |X i ω| ^ p)).toReal := by rw [← mul_assoc, h2p]
    have hZ_final : pengUpperCapacity 𝓗 Eh {ω | x / 2 < ∑ i ∈ s, Z i ω} ≤
        (4 : ℝ) ^ p * K * Real.exp 1 * x ^ (-p) * S := by
      have hsumZ : ∑ i ∈ s, (Eh (fun ω ↦ |Z i ω| ^ p)).toReal ≤ (2 : ℝ) ^ p * S := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hZp_le
      have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hpow_id : (x / 2) ^ (-p) * (2 : ℝ) ^ p = (4 : ℝ) ^ p * x ^ (-p) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2⁻¹), Real.inv_rpow (by norm_num), inv_inv]
        calc x ^ (-p) * (2 : ℝ) ^ p * (2 : ℝ) ^ p = ((2 : ℝ) ^ p * (2 : ℝ) ^ p) * x ^ (-p) := by
              ring
          _ = (4 : ℝ) ^ p * x ^ (-p) := by rw [h4]
      calc pengUpperCapacity 𝓗 Eh {ω | x / 2 < ∑ i ∈ s, Z i ω}
          ≤ K * Real.exp 1 * (x / 2) ^ (-p) * ((2 : ℝ) ^ p * S) :=
            hZ_cap.trans (mul_le_mul_of_nonneg_left hsumZ (by positivity))
        _ = (4 : ℝ) ^ p * K * Real.exp 1 * x ^ (-p) * S := by
            rw [mul_assoc (K * Real.exp 1) _ _, ← mul_assoc ((x / 2) ^ (-p)) _ S, hpow_id]; ring
    have hX₂_sub : {ω | x / 4 < ∑ i ∈ s, X₂ i ω} ⊆ ⋃ i ∈ s, {ω | x / 4 < |X i ω|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      have h0 : ∑ i ∈ s, X₂ i ω = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hle := abs_le.mp (hnot i hi)
        dsimp only [X₂, X₁, a]; rw [min_eq_left hle.2, max_eq_right hle.1, sub_self]
      have hω' : x / 4 < ∑ i ∈ s, X₂ i ω := hω; linarith
    have hX₂_cap : pengUpperCapacity 𝓗 Eh {ω | x / 4 < ∑ i ∈ s, X₂ i ω} ≤
        (4 : ℝ) ^ p * x ^ (-p) * S := by
      have h1 := ((hEh.pengUpperCapacity_mono hX₂_sub).trans
        (hEh.pengUpperCapacity_biUnion_finset_le s fun i ↦ {ω | x / 4 < |X i ω|})).trans
        (Finset.sum_le_sum fun i hi ↦
          hEh.pengUpperCapacity_abs_rpow_markov_gt (hX_mem i) hp1.le ha_pos (hterm_top i hi))
      refine h1.trans_eq ?_
      rw [← Finset.sum_div, div_eq_mul_inv, show ((x / 4) ^ p)⁻¹ = (4 : ℝ) ^ p * x ^ (-p) by
        rw [div_eq_mul_inv, Real.mul_rpow hx.le (by norm_num : (0 : ℝ) ≤ 4⁻¹), mul_inv,
          Real.inv_rpow (by norm_num), inv_inv, ← Real.rpow_neg hx.le]; ring]
      ring
    have hgap : ∑ i ∈ s, ((Eh (X₁ i)).toReal - (Eh (X i)).toReal) ≤ x / 4 := by
      have hterm_gap : ∀ i ∈ s, (Eh (X₁ i)).toReal - (Eh (X i)).toReal ≤
          (4 / x) ^ (p - 1) * (Eh (fun ω ↦ |X i ω| ^ p)).toReal := fun i hi ↦ by
        have hXp_mem := hEh.isPengObservableSpace.abs_rpow_mem (hX_mem i) hp1.le
        have habs_le1 := hEh.abs_expectation_le_one_add_abs_rpow (hX_mem i) hp1.le
        have habs_top : Eh (fun ω ↦ |X i ω|) ≠ ⊤ := fun htop ↦ by
          rw [htop] at habs_le1
          have h1 : (1 : EReal) + Eh (fun ω ↦ |X i ω| ^ p) = ⊤ := top_le_iff.mp habs_le1
          rw [EReal.add_eq_top_iff] at h1
          exact h1.elim (fun hc ↦ EReal.coe_ne_top 1 (EReal.coe_one.symm ▸ hc.1))
            (fun hc ↦ hterm_top i hi hc.2)
        have hX_fin := (hEh.finite_of_abs_expectation_ne_top (hX_mem i) habs_top).1
        have hsub := hEh.sub_le_map_abs_sub (hX₁_mem i) (hX_mem i) hX_fin.1 hX_fin.2
        have hpt : (fun ω ↦ |X₁ i ω - X i ω|) ≤ fun ω ↦ (4 / x) ^ (p - 1) * |X i ω| ^ p :=
          fun ω ↦ by
          change |X₁ i ω - X i ω| ≤ (4 / x) ^ (p - 1) * |X i ω| ^ p
          rw [abs_sub_comm, abs_sub_clamp_eq_max ha_pos.le]
          rcases le_or_gt (|X i ω|) a with hle | hlt
          · rw [max_eq_right (sub_nonpos.mpr hle)]
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) p)
          · rw [max_eq_left (sub_nonneg.mpr hlt.le)]
            have h1 : 1 ≤ (4 / x) ^ (p - 1) * |X i ω| ^ (p - 1) := by
              rw [show (4 / x) = a⁻¹ by dsimp only [a]; field_simp [hx.ne'],
                ← Real.mul_rpow (inv_nonneg.mpr ha_pos.le) (abs_nonneg _), inv_mul_eq_div]
              exact Real.one_le_rpow ((one_le_div ha_pos).mpr hlt.le) (sub_nonneg.mpr hp1.le)
            calc |X i ω| - a ≤ |X i ω| := sub_le_self _ ha_pos.le
              _ = 1 * |X i ω| := (one_mul _).symm
              _ ≤ ((4 / x) ^ (p - 1) * |X i ω| ^ (p - 1)) * |X i ω| :=
                  mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
              _ = (4 / x) ^ (p - 1) * |X i ω| ^ p := by
                  rw [mul_assoc, ← Real.rpow_add_one (ha_pos.trans hlt).ne']; ring_nf
        have hm := hsub.trans (hEh.mono (hEh.isPengObservableSpace.abs_mem
          (hEh.isPengObservableSpace.sub_mem (hX₁_mem i) (hX_mem i)))
          (hEh.isPengObservableSpace.smul_mem ((4 / x) ^ (p - 1)) hXp_mem) hpt)
        rwa [hEh.map_smul_of_nonneg (by positivity) hXp_mem, ← (hX₁_fin i).1,
          ← EReal.coe_toReal hX_fin.1 hX_fin.2, ← EReal.coe_toReal (hterm_top i hi)
            ((EReal.bot_lt_coe 0).trans_le (hterm_nn i hi)).ne',
          ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hm
      have hpow_split : (4 / x) ^ (p - 1) * S = ((4 : ℝ) ^ p * x ^ (-p) * S) * (x / 4) := by
        rw [show (4 / x) ^ (p - 1) = (4 : ℝ) ^ p * x ^ (-p) * (x / 4) by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hx.le),
            Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Real.rpow_sub zero_lt_four, Real.rpow_one,
            show x ^ (-(p - 1)) = x ^ (-p) * x by
              rw [show -(p - 1) = -p + 1 by ring, Real.rpow_add hx, Real.rpow_one]]; ring]; ring
      have hsmall_C : (4 : ℝ) ^ p * x ^ (-p) * S ≤ 1 := by
        have h1K : 1 ≤ 1 + K * Real.exp 1 := by
          linarith [mul_nonneg (zero_le_one.trans hK1) (Real.exp_pos 1).le]
        have hnn := mul_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ p * x ^ (-p)) hS_nn
        exact (show (4 : ℝ) ^ p * x ^ (-p) * S ≤ C * S by dsimp only [C]; nlinarith).trans
          hCS_lt1.le
      calc ∑ i ∈ s, ((Eh (X₁ i)).toReal - (Eh (X i)).toReal)
          ≤ (4 / x) ^ (p - 1) * S := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_gap
        _ = ((4 : ℝ) ^ p * x ^ (-p) * S) * (x / 4) := hpow_split
        _ ≤ 1 * (x / 4) := mul_le_mul_of_nonneg_right hsmall_C ha_pos.le
        _ = x / 4 := one_mul _
    have hsplit_set : {ω | x < ∑ i ∈ s, X i ω} ⊆
        {ω | x / 2 < ∑ i ∈ s, Z i ω} ∪ {ω | x / 4 < ∑ i ∈ s, X₂ i ω} := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hsum_decomp : ∑ i ∈ s, X i ω = (∑ i ∈ s, Z i ω) +
          (∑ i ∈ s, ((Eh (X₁ i)).toReal - (Eh (X i)).toReal)) + (∑ i ∈ s, X₂ i ω) +
          (∑ i ∈ s, (Eh (X i)).toReal) := by
        simp only [Z, X₂]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hmean_sum : ∑ i ∈ s, (Eh (X i)).toReal ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ EReal.toReal_nonpos (hmean i)
      have hω' : x < ∑ i ∈ s, X i ω := hω; linarith [hnot.1, hnot.2, hgap]
    have htot := (hEh.pengUpperCapacity_mono hsplit_set).trans
      ((hEh.pengUpperCapacity_union_le _ _).trans (add_le_add hZ_final hX₂_cap))
    change (pengUpperCapacity 𝓗 Eh {ω | x < ∑ i ∈ s, X i ω} : EReal) ≤ (C : EReal) * sumE
    dsimp only [sumE]; rw [hsumE_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact htot.trans_eq (by dsimp only [C]; ring)

/-- **Unbounded upper-END von Bahr–Esseen type inequality (`ℝ` form)**: real-valued form of
`thm2_2_upper` when all `p`-th absolute moments on `Finset.Icc 1 n` are finite. -/
theorem thm2_2_upper_toReal {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗)
    (hEND : IsUpperENDWith Eh X K) (hmean : ∀ n, Eh (X n) ≤ 0)
    {x : ℝ} (hx : 0 < x) (n : ℕ+)
    (hfin : ∀ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ |X i ω| ^ p) ≠ ⊤) :
    pengUpperCapacity 𝓗 Eh {ω | x < ∑ i ∈ Finset.Icc 1 n, X i ω} ≤
      (4 : ℝ) ^ p * (1 + K * Real.exp 1) * x ^ (-p) *
        ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |X i ω| ^ p)).toReal := by
  have h := thm2_2_upper hEh hp1 hp2 hX_mem hEND hmean hx n
  have hnn : ∀ i ∈ Finset.Icc (1 : ℕ+) n, 0 ≤ Eh (fun ω ↦ |X i ω| ^ p) := fun i _ ↦
    hEh.nonneg_of_nonneg (hEh.isPengObservableSpace.abs_rpow_mem (hX_mem i) hp1.le)
      fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [ereal_sum_coe_toReal (Finset.Icc 1 n) hnn hfin, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  exact h

/-- **Unbounded two-sided END von Bahr–Esseen type inequality (`EReal` form)**: for `1 < p ≤ 2`,
END observables `X` with `Eh (X n) = 0 = pengLowerExpectation Eh (X n)`, and any `x > 0`,
`V(|∑_{i=1}^n X_i| > x) ≤ 2 ^ (2 * p + 1) * (1 + K * exp 1) * x ^ (-p) * ∑_{i=1}^n Eh |X_i|^p`. -/
theorem thm2_2 {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗)
    (hEND : IsENDWith Eh X K)
    (hmean : ∀ n, Eh (X n) = 0 ∧ pengLowerExpectation Eh (X n) = 0)
    {x : ℝ} (hx : 0 < x) (n : ℕ+) :
    (pengUpperCapacity 𝓗 Eh {ω | x < |∑ i ∈ Finset.Icc 1 n, X i ω|} : EReal) ≤
      (((2 : ℝ) ^ (2 * p + 1) * (1 + K * Real.exp 1) * x ^ (-p) : ℝ) : EReal) *
        ∑ i ∈ Finset.Icc 1 n, Eh (fun ω ↦ |X i ω| ^ p) := by
  let s : Finset ℕ+ := Finset.Icc (1 : ℕ+) n
  let X' : ℕ+ → Ω → ℝ := fun i ω ↦ -X i ω
  have hsub : {ω | x < |∑ i ∈ s, X i ω|} ⊆
      {ω | x < ∑ i ∈ s, X i ω} ∪ {ω | x < ∑ i ∈ s, X' i ω} := fun ω hω ↦ by
    have hω' : x < |∑ i ∈ s, X i ω| := hω
    rcases lt_abs.mp hω' with hp | hn
    · exact Or.inl hp
    · exact Or.inr (by simpa [X', Finset.sum_neg_distrib] using hn)
  have hcap_union : (pengUpperCapacity 𝓗 Eh {ω | x < |∑ i ∈ s, X i ω|} : EReal) ≤
      (pengUpperCapacity 𝓗 Eh {ω | x < ∑ i ∈ s, X i ω} : EReal) +
        (pengUpperCapacity 𝓗 Eh {ω | x < ∑ i ∈ s, X' i ω} : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact (hEh.pengUpperCapacity_mono hsub).trans (hEh.pengUpperCapacity_union_le _ _)
  have hpos_bound := thm2_2_upper hEh hp1 hp2 hX_mem hEND.isUpperENDWith
    (fun m ↦ (hmean m).1.le) hx n
  have hneg_bound := thm2_2_upper hEh hp1 hp2
    (fun m ↦ hEh.isPengObservableSpace.neg_mem (hX_mem m)) hEND.neg.isUpperENDWith
    (fun m ↦ by
      have hl := (hmean m).2; rw [pengLowerExpectation_apply] at hl
      exact (ereal_neg_eq_zero hl).le) hx n
  rw [show ∑ i ∈ s, Eh (fun ω ↦ |(-X i) ω| ^ p) = ∑ i ∈ s, Eh (fun ω ↦ |X i ω| ^ p) from
    Finset.sum_congr rfl fun i _ ↦ by simp [abs_neg]] at hneg_bound
  let c : ℝ := (4 : ℝ) ^ p * (1 + K * Real.exp 1) * x ^ (-p)
  have hc_nn : 0 ≤ c := by have : 0 ≤ K := zero_le_one.trans hEND.one_le; positivity
  have hsum_nn := ereal_sum_nonneg s fun i _ ↦ hEh.nonneg_of_nonneg
    (hEh.isPengObservableSpace.abs_rpow_mem (hX_mem i) hp1.le)
    fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hconst_eq : 2 * c = (2 : ℝ) ^ (2 * p + 1) * (1 + K * Real.exp 1) * x ^ (-p) := by
    have hpow : 2 * (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p + 1) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_mul zero_le_two]; norm_num; ring
    dsimp only [c]; rw [← mul_assoc, ← mul_assoc, hpow]
  refine hcap_union.trans ((add_le_add hpos_bound hneg_bound).trans_eq ?_)
  rw [ereal_mul_self_add hc_nn hsum_nn, hconst_eq]

/-- **Unbounded two-sided END von Bahr–Esseen type inequality (`ℝ` form)**: real-valued form of
`thm2_2` when all `p`-th absolute moments on `Finset.Icc 1 n` are finite. -/
theorem thm2_2_toReal {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p K : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗)
    (hEND : IsENDWith Eh X K)
    (hmean : ∀ n, Eh (X n) = 0 ∧ pengLowerExpectation Eh (X n) = 0)
    {x : ℝ} (hx : 0 < x) (n : ℕ+)
    (hfin : ∀ i ∈ Finset.Icc (1 : ℕ+) n, Eh (fun ω ↦ |X i ω| ^ p) ≠ ⊤) :
    pengUpperCapacity 𝓗 Eh {ω | x < |∑ i ∈ Finset.Icc 1 n, X i ω|} ≤
      (2 : ℝ) ^ (2 * p + 1) * (1 + K * Real.exp 1) * x ^ (-p) *
        ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |X i ω| ^ p)).toReal := by
  have h := thm2_2 hEh hp1 hp2 hX_mem hEND hmean hx n
  have hnn : ∀ i ∈ Finset.Icc (1 : ℕ+) n, 0 ≤ Eh (fun ω ↦ |X i ω| ^ p) := fun i _ ↦
    hEh.nonneg_of_nonneg (hEh.isPengObservableSpace.abs_rpow_mem (hX_mem i) hp1.le)
      fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [ereal_sum_coe_toReal (Finset.Icc 1 n) hnn hfin, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  exact h

end UnboundedVonBahrEsseen


/-! ### 4. Non-vacuity intended-domain witnesses -/

section NonVacuityWitnesses

private lemma infinitePiSymmetricCredal_eval_bounded (n : ℕ+) {g : ℝ → ℝ}
    (hg : Measurable g) {M : ℝ} (hbdd : ∀ x, |g x| ≤ M) :
    credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ g (pnatCoord n ω)) =
      ((max ((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1)
        ((1 / 2 : ℝ) * g (-2) + (1 / 2 : ℝ) * g 2) : ℝ) : EReal) := by
  have hmem : (fun ω ↦ g (pnatCoord n ω)) ∈ boundedMeasurablePengDomain (ℕ+ → ℝ) :=
    mem_boundedMeasurablePengDomain_iff.mpr
      ⟨by rw [pnatCoord_def]; exact hg.comp (measurable_pi_apply n), M, fun ω ↦ hbdd _⟩
  rw [credalPengUpperExpectation_eq_upperExpectation_of_bounded nonempty_infinitePiSymmetricCredal
    (fun _ hP ↦ isProbabilityMeasure_of_mem_infinitePiSymmetricCredal hP) hmem,
    EReal.coe_eq_coe_iff, upperExpectation_apply]
  have hQ : ∀ a : ℝ,
      ∫ ω : ℕ+ → ℝ, g (pnatCoord n ω) ∂(Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)) =
        (1 / 2 : ℝ) * g (-a) + (1 / 2 : ℝ) * g a := fun a ↦ by
    rw [pnatCoord_def, ← integral_map (measurable_pi_apply n).aemeasurable hg.aestronglyMeasurable,
      Measure.infinitePi_map_eval, integral_twoPointSymmMeasure]
  have hQ_le : ∀ P ∈ infinitePiSymmetricCredal, ∫ ω, g (pnatCoord n ω) ∂P ≤
      max ((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1)
        ((1 / 2 : ℝ) * g (-2) + (1 / 2 : ℝ) * g 2) := fun P hP ↦ by
    rcases mem_infinitePiSymmetricCredal_iff.mp hP with rfl | rfl <;>
      [rw [hQ 1]; rw [hQ 2]] <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hbdd_sup : BddAbove ((fun P : Measure (ℕ+ → ℝ) ↦ ∫ ω, g (pnatCoord n ω) ∂P) ''
      infinitePiSymmetricCredal) :=
    ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact hQ_le P hP⟩
  exact le_antisymm (csSup_le (nonempty_infinitePiSymmetricCredal.image _)
    (by rintro _ ⟨P, hP, rfl⟩; exact hQ_le P hP)) (max_le
      (hQ 1 ▸ le_csSup hbdd_sup ⟨_, mem_infinitePiSymmetricCredal_iff.mpr (Or.inl rfl), rfl⟩)
      (hQ 2 ▸ le_csSup hbdd_sup ⟨_, mem_infinitePiSymmetricCredal_iff.mpr (Or.inr rfl), rfl⟩))

/-- **Non-vacuity witness for the bounded von Bahr–Esseen inequality**: on `ℕ+ → ℝ` with
`infinitePiSymmetricCredal`, clamping `pnatCoord` to `[-2, 2]` yields a Peng sublinear
expectation space with `IsENDWith Eh Z 1`, zero upper and lower means, uniform bound `|Z n| ≤ 2`,
strict second-moment Knightian ambiguity `1 < 4`, and the bounded von Bahr–Esseen bound at
`p = 3 / 2`, `ε = 2`. -/
theorem exists_thm2_1_witness :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal) (Z : ℕ+ → (ℕ+ → ℝ) → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, Z n ∈ 𝓗) ∧ IsENDWith Eh Z 1 ∧
        (∀ n, Eh (Z n) = 0 ∧ pengLowerExpectation Eh (Z n) = 0) ∧
        (∀ n ω, |Z n ω| ≤ 2) ∧
        (∀ n, pengLowerExpectation Eh (fun ω ↦ Z n ω ^ 2) = 1 ∧
          Eh (fun ω ↦ Z n ω ^ 2) = 4) ∧
        ∀ n : ℕ+, pengUpperCapacity 𝓗 Eh {ω | (2 : ℝ) < |∑ i ∈ Finset.Icc 1 n, Z i ω|} ≤
          2 * 1 * Real.exp 1 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) *
            ∑ i ∈ Finset.Icc 1 n, (Eh (fun ω ↦ |Z i ω| ^ (3 / 2 : ℝ))).toReal := by
  let 𝓗 := credalMomentPengDomain infinitePiSymmetricCredal
  let Eh := credalPengUpperExpectation infinitePiSymmetricCredal
  let c2 : ℝ → ℝ := fun x ↦ max (-2) (min x 2)
  let Z : ℕ+ → (ℕ+ → ℝ) → ℝ := fun n ω ↦ c2 (pnatCoord n ω)
  have hS := isPengSublinearExpectation_infinitePiSymmetricCredal
  have hc2_lip : IsPengBoundedLip c2 := isPengBoundedLip_clamp 2
  have hc2_bdd : ∀ x, |c2 x| ≤ 2 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hZ_mem : ∀ n, Z n ∈ 𝓗 := fun n ↦ hS.isPengObservableSpace.comp_one
    (pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal n) hc2_lip.isPengLocalLip
  have hEND : IsENDWith Eh Z 1 := isENDWith_pnatCoord_infinitePiSymmetricCredal.clamp (fun _ ↦ 2)
  have hc2_vals : c2 (-1) = -1 ∧ c2 1 = 1 ∧ c2 (-2) = -2 ∧ c2 2 = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c2] <;> norm_num
  have hmean : ∀ n, Eh (Z n) = 0 ∧ pengLowerExpectation Eh (Z n) = 0 := fun n ↦ by
    refine ⟨(infinitePiSymmetricCredal_eval_bounded n hc2_lip.measurable hc2_bdd).trans
      (by rw [hc2_vals.1, hc2_vals.2.1, hc2_vals.2.2.1, hc2_vals.2.2.2]; norm_num), ?_⟩
    rw [pengLowerExpectation_apply, show -(Z n) = fun ω ↦ (fun x ↦ -c2 x) (pnatCoord n ω) from rfl]
    have hev : credalPengUpperExpectation infinitePiSymmetricCredal
        (fun ω ↦ (fun x ↦ -c2 x) (pnatCoord n ω)) = 0 :=
      (infinitePiSymmetricCredal_eval_bounded n (g := fun x ↦ -c2 x) hc2_lip.measurable.neg
        fun x ↦ by simpa [abs_neg] using hc2_bdd x).trans
        (by rw [hc2_vals.1, hc2_vals.2.1, hc2_vals.2.2.1, hc2_vals.2.2.2]; norm_num)
    change -(credalPengUpperExpectation infinitePiSymmetricCredal
      (fun ω ↦ (fun x ↦ -c2 x) (pnatCoord n ω))) = 0; rw [hev, neg_zero]
  have hvar : ∀ n, pengLowerExpectation Eh (fun ω ↦ Z n ω ^ 2) = 1 ∧
      Eh (fun ω ↦ Z n ω ^ 2) = 4 := fun n ↦ by
    have hg_meas : Measurable (fun x : ℝ ↦ c2 x ^ 2) := hc2_lip.measurable.pow_const 2
    have hg_bdd : ∀ x, |c2 x ^ 2| ≤ 4 := fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; have h := abs_le.mp (hc2_bdd x); nlinarith
    refine ⟨?_, (infinitePiSymmetricCredal_eval_bounded n hg_meas hg_bdd).trans
      (by rw [hc2_vals.1, hc2_vals.2.1, hc2_vals.2.2.1, hc2_vals.2.2.2]; norm_num; rfl)⟩
    rw [pengLowerExpectation_apply,
      show -(fun ω ↦ Z n ω ^ 2) = fun ω ↦ (fun x ↦ -(c2 x ^ 2)) (pnatCoord n ω) from rfl]
    have hev : credalPengUpperExpectation infinitePiSymmetricCredal
        (fun ω ↦ (fun x ↦ -(c2 x ^ 2)) (pnatCoord n ω)) = (-1 : EReal) :=
      (infinitePiSymmetricCredal_eval_bounded n (g := fun x ↦ -(c2 x ^ 2)) hg_meas.neg
        fun x ↦ by simpa [abs_neg] using hg_bdd x).trans
        (by rw [hc2_vals.1, hc2_vals.2.1, hc2_vals.2.2.1, hc2_vals.2.2.2]; norm_num)
    change -(credalPengUpperExpectation infinitePiSymmetricCredal
      (fun ω ↦ (fun x ↦ -(c2 x ^ 2)) (pnatCoord n ω))) = 1; rw [hev]; norm_num
  exact ⟨𝓗, Eh, Z, hS, hZ_mem, hEND, hmean, fun n ω ↦ hc2_bdd (pnatCoord n ω), hvar,
    fun n ↦ thm2_1 hS (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 2) hZ_mem hEND hmean (fun m ω ↦ hc2_bdd (pnatCoord m ω)) n⟩

/-- **Non-vacuity witness for the unbounded von Bahr–Esseen inequality**: derived directly from
`exists_isENDWith_infinitePi_credal`, witnessing `IsENDWith Eh X 1`, zero upper and lower means,
strict second-moment Knightian ambiguity `1 < 4`, and the unbounded von Bahr–Esseen bound at
`p = 3 / 2`, `x = 2`. -/
theorem exists_thm2_2_witness :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal) (X : ℕ+ → (ℕ+ → ℝ) → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, X n ∈ 𝓗) ∧ IsENDWith Eh X 1 ∧
        (∀ n, Eh (X n) = 0 ∧ pengLowerExpectation Eh (X n) = 0) ∧
        (∀ n, pengLowerExpectation Eh (fun ω ↦ X n ω ^ 2) = 1 ∧
          Eh (fun ω ↦ X n ω ^ 2) = 4) ∧
        ∀ n : ℕ+, (pengUpperCapacity 𝓗 Eh {ω | (2 : ℝ) < |∑ i ∈ Finset.Icc 1 n, X i ω|} : EReal) ≤
          (((2 : ℝ) ^ (2 * (3 / 2 : ℝ) + 1) * (1 + 1 * Real.exp 1) *
            (2 : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : EReal) *
            ∑ i ∈ Finset.Icc 1 n, Eh (fun ω ↦ |X i ω| ^ (3 / 2 : ℝ)) := by
  obtain ⟨𝓗, Eh, X, hS, hX_mem, hEND, _, hmean, hvar⟩ := exists_isENDWith_infinitePi_credal
  exact ⟨𝓗, Eh, X, hS, hX_mem, hEND, hmean, hvar,
    fun n ↦ thm2_2 hS (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)
      hX_mem hEND hmean (by norm_num : (0 : ℝ) < 2) n⟩


end NonVacuityWitnesses

end Papers.arxiv_2312_08781
