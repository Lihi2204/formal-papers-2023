module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_12687.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Interval.Finset.Nat

/-!
# Continuous-Relaxation Calculus and Global Optimality

Continuous-relaxation calculus of Section 4.1–4.2 and Appendix B of Pai, Karamchandani, and Nair
(`arXiv:2309.12687v1`), proved under standard Lean axioms: monotonicity and limits of `g1Fun` and
`paperG1`, uniqueness of `gammaZero` and `paperGammaZero`, and global optimality of `dOpt` and
`dUnconstrained` for `paperFt` over `{d' | ∀ j, S j ≤ d' j}`.

## Main declarations

- `obsSet`, `obsCard`, `lemma_diff`, `lemma_diff_le`.
- `rFun`, `g1Fun`, `paperG1`, `lemma_g_gamma`, `gammaZero`, `paperGammaZero`,
  `paperGammaZero_spec_of_top_two`.
- `dOpt`, `dUnconstrained`, `paperFt`, `sup_pf_ST_Yabt_wi_of_all_observed`,
  `sup_pf_ST_Yabt_wi_unconstrained`.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`): `\label{eq:g_gamma}`,
`\label{lemma:sup_pf_ST_Yabt_wi}`, `\label{lemma_diff}`, `\label{lemma_g_gamma}`,
`\label{eq:g_1_gamma_as_gamma_to_1}` (bordered Hessian minors `\label{lemma_prin_minor}` are in
`BorderedHessian.lean`).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2309_12687

section ObservedAndDiff

/-- Set of communities `\K^{(t)} = {j : Fin K | 0 < S j}` observed at least once. -/
def obsSet {K : ℕ} (S : Fin K → ℕ) : Finset (Fin K) := Finset.univ.filter fun j ↦ 0 < S j

theorem obsSet_def {K : ℕ} (S : Fin K → ℕ) :
    obsSet S = Finset.univ.filter fun j ↦ 0 < S j := rfl

@[simp] theorem mem_obsSet {K : ℕ} (S : Fin K → ℕ) (j : Fin K) :
    j ∈ obsSet S ↔ 0 < S j := by simp [obsSet_def]

theorem obsSet_eq_univ_of_pos {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 0 < S j) :
    obsSet S = Finset.univ := by ext j; simp [hS j]

/-- Number `K^{(t)}` of communities observed at least once. -/
def obsCard {K : ℕ} (S : Fin K → ℕ) : ℕ := (obsSet S).card

theorem obsCard_def {K : ℕ} (S : Fin K → ℕ) : obsCard S = (obsSet S).card := rfl

theorem obsCard_eq_of_pos {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 0 < S j) : obsCard S = K := by
  rw [obsCard_def, obsSet_eq_univ_of_pos hS, Finset.card_univ, Fintype.card_fin]

private lemma log_one_div_eq (x : ℝ) : Real.log (1 / x) = -Real.log x := by simp

private lemma erase_pair_card {K : ℕ} {a b : Fin K} (hab : a ≠ b) :
    (((Finset.univ.erase a).erase b).card : ℝ) = (K : ℝ) - 2 := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h2 : 2 ≤ K := by
    rw [← Fintype.card_fin K]; exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩)
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub, Nat.cast_sub h2, Nat.cast_ofNat]

private lemma erase_pair_sum {K : ℕ} {a b : Fin K} (hab : a ≠ b) (f : Fin K → ℝ) :
    f a + f b + ∑ j ∈ (Finset.univ.erase a).erase b, f j = ∑ j : Fin K, f j := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase a) f hb,
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]

private lemma card_le_sum_of_pos {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    (U : Finset (Fin K)) : (U.card : ℝ) ≤ ∑ j ∈ U, (S j : ℝ) := by
  simpa using Finset.sum_le_sum (s := U) fun j _ ↦ (Nat.one_le_cast.mpr (hS j) : (1 : ℝ) ≤ S j)

/-- **Log-ratio bound (`lemma_diff`).** For `γ ∈ (0, 1)`, `2 γ log(1 / γ) / (1 - γ²) < 1`. -/
theorem lemma_diff {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    2 * γ * Real.log (1 / γ) / (1 - γ ^ 2) < 1 := by
  let h₀ : ℝ → ℝ := fun x ↦ 1 - x ^ 2 + 2 * x * Real.log x
  have hderiv : ∀ x ∈ Set.Ioo γ 1, HasDerivAt h₀ (2 * (Real.log x - (x - 1))) x := fun x hx ↦ by
    have hx0 := (lt_trans hγ.1 hx.1).ne'
    have d1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    have d2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t) (2 * Real.log x + 2) x :=
      (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_log hx0)).congr_deriv
        (by dsimp only [id_eq]; field_simp [hx0])
    exact (d1.add d2).congr_deriv (by ring)
  have hcont : ContinuousOn h₀ (Set.Icc γ 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn.add
      ((continuous_const.mul continuous_id).continuousOn.mul
        (Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le hγ.1 hx.1).ne'))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h₀ _ hγ.2 hcont hderiv
  have hneg : (h₀ 1 - h₀ γ) / (1 - γ) < 0 :=
    hslope ▸ by linarith [Real.log_lt_sub_one_of_pos (lt_trans hγ.1 hc.1) hc.2.ne]
  rw [div_lt_iff₀ (sub_pos.mpr hγ.2), zero_mul] at hneg
  have hh0 : h₀ γ = 1 - γ ^ 2 - 2 * γ * Real.log (1 / γ) := by simp [h₀]
  have hh1 : h₀ 1 = 0 := by simp [h₀]
  rw [div_lt_one (by nlinarith [hγ.1, hγ.2])]; linarith

theorem lemma_diff_le {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    2 * γ * Real.log (1 / γ) / (1 - γ ^ 2) ≤ 1 := (lemma_diff hγ).le

end ObservedAndDiff

section RelaxationDefs

/-- Radical `r(γ) = √((sa - sb)² + 4γ²(1 + sa + sb + sa*sb))` appearing in `dOpt` and `g1Fun`. -/
noncomputable def rFun (sa sb γ : ℝ) : ℝ :=
  Real.sqrt ((sa - sb) ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb))

theorem rFun_def (sa sb γ : ℝ) :
    rFun sa sb γ = Real.sqrt ((sa - sb) ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb)) := rfl

theorem rFun_comm (sa sb γ : ℝ) : rFun sa sb γ = rFun sb sa γ := by
  simp only [rFun_def]; congr 1; ring

theorem rFun_pos {sa sb γ : ℝ} (hsa : 0 ≤ sa) (hsb : 0 ≤ sb) (hγ : γ ≠ 0) :
    0 < rFun sa sb γ := by
  have h1 : 0 < 1 + sa + sb + sa * sb := by nlinarith
  rw [rFun_def]; exact Real.sqrt_pos.mpr (by positivity)

theorem rFun_ge_mul {sa sb γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ * (sa + sb + 2) ≤ rFun sa sb γ := by
  rw [rFun_def]; refine Real.le_sqrt_of_sq_le ?_
  have hsq : γ ^ 2 * (sa + sb + 2) ^ 2 =
      (sa - sb) ^ 2 * γ ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb) := by ring
  rw [mul_pow, hsq]; nlinarith [sq_nonneg (sa - sb), show γ ^ 2 ≤ 1 by nlinarith]

/-- Corrected relaxation function `g₁(γ)` using exact `(obsSet S \ {a, b}).card`. -/
noncomputable def g1Fun {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) : ℝ :=
  let U := (obsSet S).erase a |>.erase b
  Real.log (1 / γ) * (((∑ j ∈ U, (S j : ℝ)) + γ * (U.card : ℝ)) / (1 - γ) +
    ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2))

theorem g1Fun_def {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) :
    g1Fun S a b γ = Real.log (1 / γ) *
      (((∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ)) +
          γ * (((obsSet S).erase a |>.erase b).card : ℝ)) / (1 - γ) +
        ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2)) := rfl

/-- Literal paper formula `(K^{(t)} - 2)` from `revised_identity.tex`. -/
noncomputable def paperG1 {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) : ℝ :=
  let U := (obsSet S).erase a |>.erase b
  Real.log (1 / γ) * (((∑ j ∈ U, (S j : ℝ)) + γ * ((obsCard S : ℝ) - 2)) / (1 - γ) +
    ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2))

theorem paperG1_def {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) :
    paperG1 S a b γ = Real.log (1 / γ) *
      (((∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ)) + γ * ((obsCard S : ℝ) - 2)) / (1 - γ) +
        ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2)) := rfl

theorem paperG1_eq_g1Fun_of_all_pos {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 0 < S j)
    {a b : Fin K} (hab : a ≠ b) (γ : ℝ) : paperG1 S a b γ = g1Fun S a b γ := by
  rw [paperG1_def, g1Fun_def, obsCard_eq_of_pos hS, obsSet_eq_univ_of_pos hS, erase_pair_card hab]

/-- Defining equation `g(γ) = g₁(γ) - t` whose unique zero on `(0, 1)` is `gammaZero`. -/
noncomputable def gFun {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) (γ : ℝ) : ℝ :=
  g1Fun S a b γ - (t : ℝ)

theorem gFun_def {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) (γ : ℝ) :
    gFun S a b t γ = g1Fun S a b γ - (t : ℝ) := rfl

private lemma hasDerivAt_log_one_div (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun γ : ℝ ↦ Real.log (1 / γ)) (-x⁻¹) x :=
  ((Real.hasDerivAt_log hx).neg).congr_of_eventuallyEq (Eventually.of_forall log_one_div_eq)

private lemma hasDerivAt_log_mul_linear_div {A C x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hC : 0 ≤ C) (hCA : C ≤ A) :
    ∃ d : ℝ, HasDerivAt (fun γ ↦ Real.log (1 / γ) * ((A + C * γ) / (1 - γ))) d x ∧
      (0 < A → d < 0) ∧ d ≤ 0 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have dlin : HasDerivAt (fun γ : ℝ ↦ (A + C * γ) / (1 - γ)) ((A + C) / (1 - x) ^ 2) x :=
    ((((hasDerivAt_id x).const_mul C).const_add A).div ((hasDerivAt_id x).const_sub 1)
      h1x.ne').congr_deriv (by dsimp only [id_eq]; field_simp [h1x.ne']; ring)
  let d := (-x⁻¹) * ((A + C * x) / (1 - x)) + Real.log (1 / x) * ((A + C) / (1 - x) ^ 2)
  have hlog_gt : 1 < Real.log (1 / x) / (1 - x) := by
    rw [one_lt_div h1x, log_one_div_eq]; linarith [Real.log_lt_sub_one_of_pos hx.1 hx.2.ne]
  have h1 := mul_le_mul_of_nonneg_right hCA (sub_nonneg.mpr hlog_gt.le)
  have hbd : d * (1 - x) ≤ A * (((1 + x) / x) * (2 * x * Real.log (1 / x) / (1 - x ^ 2) - 1)) := by
    have h1' : d * (1 - x) =
        A * (Real.log (1 / x) / (1 - x) - 1 / x) + C * (Real.log (1 / x) / (1 - x) - 1) := by
      dsimp only [d]; field_simp [hx.1.ne', h1x.ne']; ring
    have h2' : A * (Real.log (1 / x) / (1 - x) - 1 / x) + A * (Real.log (1 / x) / (1 - x) - 1) =
        A * (((1 + x) / x) * (2 * x * Real.log (1 / x) / (1 - x ^ 2) - 1)) := by
      field_simp [hx.1.ne', h1x.ne', h1x2.ne']; ring
    linarith
  have hneg : ((1 + x) / x) * (2 * x * Real.log (1 / x) / (1 - x ^ 2) - 1) < 0 :=
    mul_neg_of_pos_of_neg (div_pos (by linarith [hx.1]) hx.1) (sub_neg.mpr (lemma_diff hx))
  refine ⟨d, (hasDerivAt_log_one_div x hx.1.ne').mul dlin, fun hA ↦ ?_, ?_⟩
  · have := hbd.trans_lt (mul_neg_of_pos_of_neg hA hneg)
    by_contra hd; push Not at hd; linarith [mul_nonneg hd h1x.le]
  · have := hbd.trans (mul_nonpos_of_nonneg_of_nonpos (le_trans hC hCA) hneg.le)
    by_contra hd; push Not at hd; linarith [mul_pos hd h1x]

private lemma hasDerivAt_rFun {sa sb γ : ℝ} (hsa : 0 ≤ sa) (hsb : 0 ≤ sb) (hγ : 0 < γ) :
    HasDerivAt (rFun sa sb) (4 * γ * (1 + sa + sb + sa * sb) / rFun sa sb γ) γ := by
  let p : ℝ → ℝ := fun x ↦ (sa - sb) ^ 2 + 4 * x ^ 2 * (1 + sa + sb + sa * sb)
  have h1 : 0 < 1 + sa + sb + sa * sb := by nlinarith
  have hp_pos : 0 < p γ := by dsimp only [p]; positivity
  have hp_d : HasDerivAt p (8 * γ * (1 + sa + sb + sa * sb)) γ :=
    ((((hasDerivAt_pow 2 γ).const_mul (4 : ℝ)).mul_const (1 + sa + sb + sa * sb)).const_add
      ((sa - sb) ^ 2)).congr_deriv (by ring)
  refine ((Real.hasDerivAt_sqrt hp_pos.ne').comp γ hp_d).congr_deriv ?_
  rw [rFun_def]; dsimp only [p]; field_simp [hp_pos.ne']; ring

private lemma hasDerivAt_h2 {sa sb x : ℝ} (hsa : 1 ≤ sa) (hsb : 1 ≤ sb)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, HasDerivAt
      (fun γ ↦ Real.log (1 / γ) * ((sa + sb + 2 * γ ^ 2 + rFun sa sb γ) / (1 - γ ^ 2))) d x ∧
      d < 0 := by
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hlog : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx.1).mpr hx.2)
  let r' := 4 * x * (1 + sa + sb + sa * sb) / rFun sa sb x
  let N2 := sa + sb + 2 * x ^ 2 + rFun sa sb x
  have dnum : HasDerivAt (fun γ ↦ sa + sb + 2 * γ ^ 2 + rFun sa sb γ) (4 * x + r') x :=
    ((((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).const_add (sa + sb)).congr_deriv (by ring)).add
      (hasDerivAt_rFun (by linarith) (by linarith) hx.1)
  have dden : HasDerivAt (fun γ : ℝ ↦ 1 - γ ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by ring)
  let d := (-x⁻¹) * (N2 / (1 - x ^ 2)) +
    Real.log (1 / x) * (((4 * x + r') * (1 - x ^ 2) - N2 * (-2 * x)) / (1 - x ^ 2) ^ 2)
  have hprod : HasDerivAt
      (fun γ ↦ Real.log (1 / γ) * ((sa + sb + 2 * γ ^ 2 + rFun sa sb γ) / (1 - γ ^ 2))) d x :=
    ((hasDerivAt_log_one_div x hx.1.ne').mul (dnum.div dden h1x2.ne')).congr_deriv
      (by simp only [Pi.div_apply, d, N2])
  have hr'_ub : r' ≤ 2 * (sa + sb) := by
    rw [div_le_iff₀ (rFun_pos (by linarith) (by linarith) hx.1.ne')]
    have h1 : 4 * x ^ 2 * (1 + sa + sb + sa * sb) ≤ rFun sa sb x ^ 2 := by
      rw [rFun_def, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (sa - sb)]
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    calc (4 * x * (1 + sa + sb + sa * sb)) ^ 2
        = 4 * (1 + sa + sb + sa * sb) * (4 * x ^ 2 * (1 + sa + sb + sa * sb)) := by ring
      _ ≤ 4 * (sa + sb) ^ 2 * rFun sa sb x ^ 2 :=
          mul_le_mul (by nlinarith) h1 (by positivity) (by positivity)
      _ = (2 * (sa + sb) * rFun sa sb x) ^ 2 := by ring
  have hcoef : 2 * x * Real.log (1 / x) / (1 - x ^ 2) - 1 / x < 0 := by
    have : 1 ≤ 1 / x := (one_le_div hx.1).mpr hx.2.le; linarith [lemma_diff hx]
  have hd_eq : d * (1 - x ^ 2) = (4 * x * Real.log (1 / x) / (1 - x ^ 2) - 2 * x) +
      (2 * x * Real.log (1 / x) / (1 - x ^ 2) - 1 / x) * (sa + sb + rFun sa sb x) +
      Real.log (1 / x) * r' := by dsimp only [d, N2]; field_simp [hx.1.ne', h1x2.ne']; ring
  have hbd1 := mul_le_mul_of_nonpos_left
    (rFun_ge_mul (sa := sa) (sb := sb) hx.1.le hx.2.le) hcoef.le
  have hbd2 := mul_le_mul_of_nonneg_left hr'_ub hlog.le
  have halg : (4 * x * Real.log (1 / x) / (1 - x ^ 2) - 2 * x) +
        (2 * x * Real.log (1 / x) / (1 - x ^ 2) - 1 / x) * (sa + sb + x * (sa + sb + 2)) +
        Real.log (1 / x) * (2 * (sa + sb)) =
      (2 * (1 + x) + (sa + sb) * ((1 + x) / x)) * (2 * x * Real.log (1 / x) / (1 - x ^ 2) - 1) := by
    field_simp [hx.1.ne', h1x2.ne']; ring
  have hx0 : 0 < x := hx.1
  have hrhs := mul_neg_of_pos_of_neg
    (by positivity : 0 < 2 * (1 + x) + (sa + sb) * ((1 + x) / x)) (sub_neg.mpr (lemma_diff hx))
  refine ⟨d, hprod, by by_contra hd; push Not at hd; linarith [mul_nonneg hd h1x2.le]⟩

private lemma strictAntiOn_of_hasDerivAt_neg {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, ∃ d, HasDerivAt f d x ∧ d < 0) : StrictAntiOn f s := by
  classical
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ s := hs.ordConnected.out hx hy
  let f' : ℝ → ℝ := fun z ↦ if hz : z ∈ s then (hf z hz).choose else 0
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (fun z hz ↦ (hf z (hsub hz)).choose_spec.1.continuousAt.continuousWithinAt)
    fun z hz ↦ by
      have hzs : z ∈ s := hsub ⟨hz.1.le, hz.2.le⟩
      simpa only [f', hzs, ↓reduceDIte] using (hf z hzs).choose_spec.1
  have hnum : (f y - f x) / (y - x) < 0 := hslope ▸ by
    have hcs : c ∈ s := hsub ⟨hc.1.le, hc.2.le⟩
    simpa only [f', hcs, ↓reduceDIte] using (hf c hcs).choose_spec.2
  rw [div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hnum; linarith

/-- **Strict monotonicity of `g₁` (`lemma_g_gamma`).** When `∀ j, 1 ≤ S j`, `g1Fun S a b` is
strictly decreasing on `(0, 1)`. -/
theorem lemma_g_gamma {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j) (a b : Fin K) :
    StrictAntiOn (g1Fun S a b) (Set.Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_hasDerivAt_neg (convex_Ioo 0 1) fun x hx ↦ ?_
  let U := (obsSet S).erase a |>.erase b
  obtain ⟨d₁, hd₁, _, _⟩ :=
    hasDerivAt_log_mul_linear_div hx (Nat.cast_nonneg _) (card_le_sum_of_pos hS U)
  obtain ⟨d₂, hd₂, _⟩ := hasDerivAt_h2 (Nat.one_le_cast.mpr (hS a))
    (Nat.one_le_cast.mpr (hS b)) hx
  have hfun : g1Fun S a b = fun γ ↦
      Real.log (1 / γ) * ((∑ j ∈ U, (S j : ℝ) + (U.card : ℝ) * γ) / (1 - γ)) +
      Real.log (1 / γ) * (((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) /
        (1 - γ ^ 2)) := by ext γ; simp only [g1Fun_def, U]; ring
  exact ⟨d₁ + d₂, hfun ▸ hd₁.add hd₂, by linarith⟩

private lemma tendsto_log_one_div_div_one_sub :
    Tendsto (fun γ : ℝ ↦ Real.log (1 / γ) / (1 - γ)) (𝓝[<] 1) (𝓝 1) := by
  have h1 : Tendsto (slope Real.log 1) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    simpa using (hasDerivAt_iff_tendsto_slope_left_right.mp (Real.hasDerivAt_log one_ne_zero)).1
  refine h1.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun γ hγ ↦ ?_)
  dsimp only; rw [slope_def_field, Real.log_one, sub_zero, log_one_div_eq]
  field_simp [(sub_pos.mpr hγ.2).ne', (sub_neg.mpr hγ.2).ne]; ring

/-- Right-hand limit at `0`: `g1Fun S a b γ → +∞` as `γ → 0⁺`. -/
theorem tendsto_g1Fun_nhdsWithin_zero {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j) (a b : Fin K) :
    Tendsto (g1Fun S a b) (𝓝[>] (0 : ℝ)) atTop := by
  have hlog : Tendsto (fun γ : ℝ ↦ 2 * Real.log (1 / γ)) (𝓝[>] 0) atTop :=
    ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)).congr fun γ ↦ by simp
  refine tendsto_atTop_mono' _ (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun γ hγ ↦ ?_) hlog
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hlog_nn : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ((one_le_div hγ.1).mpr hγ.2.le)
  have ht1 : 0 ≤ ((∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ)) +
      γ * (((obsSet S).erase a |>.erase b).card : ℝ)) / (1 - γ) :=
    div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (mul_nonneg hγ.1.le (Nat.cast_nonneg _))) (sub_pos.mpr hγ.2).le
  have h2_ge : (2 : ℝ) ≤ ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) /
      (1 - γ ^ 2) := by
    rw [le_div_iff₀ h1γ2]
    have ha1 : (1 : ℝ) ≤ (S a : ℝ) := Nat.one_le_cast.mpr (hS a)
    have hb1 : (1 : ℝ) ≤ (S b : ℝ) := Nat.one_le_cast.mpr (hS b)
    nlinarith [Real.sqrt_nonneg ((S a - S b : ℝ) ^ 2 +
      4 * γ ^ 2 * (1 + S a + S b + (S a : ℝ) * S b)), rFun_def (S a) (S b) γ]
  rw [g1Fun_def]; nlinarith

/-- Left-hand limit at `1`: `g1Fun S a b γ → ∑ j, S j + K` as `γ → 1⁻`
(`\label{eq:g_1_gamma_as_gamma_to_1}`). -/
theorem tendsto_g1Fun_nhdsWithin_one {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b : Fin K} (hab : a ≠ b) :
    Tendsto (g1Fun S a b) (𝓝[<] (1 : ℝ)) (𝓝 (∑ j : Fin K, (S j : ℝ) + (K : ℝ))) := by
  let U := (obsSet S).erase a |>.erase b
  let M : ℝ → ℝ := fun γ ↦ (∑ j ∈ U, (S j : ℝ)) + γ * (U.card : ℝ) +
    ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 + γ)
  have hr_cont : Continuous (rFun (S a) (S b)) := by
    change Continuous fun γ ↦ Real.sqrt _; exact Real.continuous_sqrt.comp (by continuity)
  have hM_cont : ContinuousAt M 1 :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
      (((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
        hr_cont.continuousAt).div (continuousAt_const.add continuousAt_id) (by norm_num))
  have hM_val : M 1 = ∑ j : Fin K, (S j : ℝ) + (K : ℝ) := by
    have hr1 : rFun (S a) (S b) 1 = (S a : ℝ) + (S b : ℝ) + 2 := by
      rw [rFun_def, show ((S a : ℝ) - (S b : ℝ)) ^ 2 +
        4 * 1 ^ 2 * (1 + (S a : ℝ) + (S b : ℝ) + (S a : ℝ) * (S b : ℝ)) =
        ((S a : ℝ) + (S b : ℝ) + 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
    dsimp only [M, U]
    rw [hr1, hobs, erase_pair_card hab, ← erase_pair_sum hab fun j ↦ (S j : ℝ)]
    have : 2 ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hprod := tendsto_log_one_div_div_one_sub.mul
    (hM_val ▸ hM_cont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [one_mul] at hprod
  refine hprod.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun γ hγ ↦ ?_)
  dsimp only [M, g1Fun, U]; rw [show 1 - γ ^ 2 = (1 - γ) * (1 + γ) by ring]
  field_simp [(sub_pos.mpr hγ.2).ne', (by linarith [hγ.1] : 1 + γ ≠ 0)]

private lemma exists_root_Ioo_of_tendsto {f : ℝ → ℝ} {L t : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo 0 1)) (hf0 : Tendsto f (𝓝[>] 0) atTop)
    (hf1 : Tendsto f (𝓝[<] 1) (𝓝 L)) (hLt : L < t) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, f γ = t := by
  obtain ⟨γ₁, hγ₁, hγ₁_mem⟩ := ((hf0.eventually (eventually_gt_atTop t)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨γ₂, hγ₂, hγ₂_mem⟩ := ((hf1.eventually (gt_mem_nhds hLt)).and
    (Ioo_mem_nhdsLT (lt_trans hγ₁_mem.2 (by norm_num)))).exists
  have hsub : Set.Icc γ₁ γ₂ ⊆ Set.Ioo 0 1 := fun x hx ↦
    ⟨lt_of_lt_of_le hγ₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hγ₂_mem.2⟩
  obtain ⟨γ, hγ_icc, hγ_eq⟩ := intermediate_value_Icc' hγ₂_mem.1.le (hf_cont.mono hsub)
    ⟨hγ₂.le, hγ₁.le⟩
  exact ⟨γ, hsub hγ_icc, hγ_eq⟩

/-- Unique zero `γ₀ ∈ (0, 1)` of `g(γ) = g₁(γ) - t`. -/
noncomputable def gammaZero {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) : ℝ := by
  classical
  exact if h : ∃ γ ∈ Set.Ioo (0 : ℝ) 1, g1Fun S a b γ = (t : ℝ) then h.choose else 1 / 2

theorem gammaZero_spec_or_half {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) :
    (gammaZero S a b t ∈ Set.Ioo (0 : ℝ) 1 ∧ g1Fun S a b (gammaZero S a b t) = (t : ℝ)) ∨
      gammaZero S a b t = 1 / 2 := by
  classical
  by_cases hex : ∃ γ ∈ Set.Ioo (0 : ℝ) 1, g1Fun S a b γ = (t : ℝ)
  · left
    simp only [gammaZero, hex, ↓reduceDIte]
    exact hex.choose_spec
  · right
    simp only [gammaZero, hex, ↓reduceDIte]

theorem gammaZero_spec {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b : Fin K} (hab : a ≠ b) {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    gammaZero S a b t ∈ Set.Ioo (0 : ℝ) 1 ∧ g1Fun S a b (gammaZero S a b t) = (t : ℝ) := by
  classical
  have hr_cont : Continuous (rFun (S a) (S b)) := by
    change Continuous fun γ ↦ Real.sqrt _; exact Real.continuous_sqrt.comp (by continuity)
  have hcont : ContinuousOn (g1Fun S a b) (Set.Ioo 0 1) := fun γ hγ ↦ by
    have hlog := (Real.continuousAt_log (one_div_ne_zero hγ.1.ne')).comp
      (continuousAt_const.div continuousAt_id hγ.1.ne')
    have hf1 : ContinuousAt (fun x : ℝ ↦ ((∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ)) +
        x * (((obsSet S).erase a |>.erase b).card : ℝ)) / (1 - x)) γ :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hγ.2).ne'
    have hf2 : ContinuousAt (fun x : ℝ ↦
        ((S a : ℝ) + (S b : ℝ) + 2 * x ^ 2 + rFun (S a) (S b) x) / (1 - x ^ 2)) γ :=
      ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
        hr_cont.continuousAt).div (continuousAt_const.sub (continuousAt_id.pow 2))
        (by nlinarith [hγ.1, hγ.2])
    exact (hlog.mul (hf1.add hf2)).continuousWithinAt
  have hlt : ∑ j : Fin K, (S j : ℝ) + (K : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hex := exists_root_Ioo_of_tendsto hcont (tendsto_g1Fun_nhdsWithin_zero hS a b)
    (tendsto_g1Fun_nhdsWithin_one hK hS hab) hlt
  simp only [gammaZero, hex, ↓reduceDIte]; exact hex.choose_spec

theorem gammaZero_unique {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    (a b : Fin K) {t : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hg : g1Fun S a b γ = (t : ℝ)) : γ = gammaZero S a b t := by
  classical
  have hex : ∃ x ∈ Set.Ioo (0 : ℝ) 1, g1Fun S a b x = (t : ℝ) := ⟨γ, hγ, hg⟩
  rw [show gammaZero S a b t = hex.choose by simp only [gammaZero, hex, ↓reduceDIte]]
  exact (lemma_g_gamma hS a b).injOn hγ hex.choose_spec.1 (hg.trans hex.choose_spec.2.symm)

theorem paperG1_eq_g1Fun_of_pos_pair {K : ℕ} {S : Fin K → ℕ} {a b : Fin K} (hab : a ≠ b)
    (ha : 1 ≤ S a) (hb : 1 ≤ S b) (γ : ℝ) : paperG1 S a b γ = g1Fun S a b γ := by
  have ha_mem : a ∈ obsSet S := (mem_obsSet S a).mpr ha
  have hb_mem : b ∈ (obsSet S).erase a := Finset.mem_erase.mpr ⟨hab.symm, (mem_obsSet S b).mpr hb⟩
  have h2 : 2 ≤ obsCard S := by
    rw [obsCard_def]
    have hsub : ({a, b} : Finset (Fin K)) ⊆ obsSet S := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hka | hkb
      · exact hka ▸ ha_mem
      · exact hkb ▸ (mem_obsSet S b).mpr hb
    have hcard : ({a, b} : Finset (Fin K)).card = 2 := Finset.card_pair hab
    exact hcard ▸ Finset.card_le_card hsub
  have hU_card : ((((obsSet S).erase a).erase b).card : ℝ) = (obsCard S : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem, ← obsCard_def,
      Nat.sub_sub, Nat.cast_sub h2, Nat.cast_ofNat]
  rw [paperG1_def, g1Fun_def, hU_card]

/-- Literal paper root `γ₀ ∈ (0, 1)` solving `paperG1 S a b γ = t` (`\label{eq:g_gamma}`). -/
noncomputable def paperGammaZero {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) : ℝ := by
  classical
  exact if h : ∃ γ ∈ Set.Ioo (0 : ℝ) 1, paperG1 S a b γ = (t : ℝ) then h.choose else 1 / 2

theorem paperGammaZero_eq_gammaZero_of_pos_pair {K : ℕ} {S : Fin K → ℕ} {a b : Fin K}
    (hab : a ≠ b) (ha : 1 ≤ S a) (hb : 1 ≤ S b) (t : ℕ) :
    paperGammaZero S a b t = gammaZero S a b t := by
  classical
  have hfun : ∀ γ, paperG1 S a b γ = g1Fun S a b γ := paperG1_eq_g1Fun_of_pos_pair hab ha hb
  simp only [paperGammaZero, gammaZero, hfun]

theorem paperGammaZero_eq_gammaZero {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b : Fin K} (hab : a ≠ b) (t : ℕ) :
    paperGammaZero S a b t = gammaZero S a b t :=
  paperGammaZero_eq_gammaZero_of_pos_pair hab (hS a) (hS b) t

private lemma hasDerivAt_paperG1_obsOne {s x : ℝ} (hs : 1 ≤ s) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, HasDerivAt (fun γ ↦ Real.log (1 / γ) *
      ((-γ) / (1 - γ) + (s + 2 * γ ^ 2 + rFun s 0 γ) / (1 - γ ^ 2))) d x ∧ d < 0 := by
  have hx0 : 0 < x := hx.1
  have h2x : 0 < 2 * x := by linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hlog : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx.1).mpr hx.2)
  let N : ℝ → ℝ := fun γ ↦ s - γ + γ ^ 2 + rFun s 0 γ
  have hEq : ∀ᶠ γ in 𝓝 x, Real.log (1 / γ) *
      ((-γ) / (1 - γ) + (s + 2 * γ ^ 2 + rFun s 0 γ) / (1 - γ ^ 2)) =
      Real.log (1 / γ) * (N γ / (1 - γ ^ 2)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with γ hγ
    dsimp only [N]
    have h1 : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
    have h2 : 1 - γ ^ 2 ≠ 0 := by nlinarith [hγ.1, hγ.2]
    congr 1; field_simp [h1, h2]; ring
  let r' := 4 * x * (1 + s) / rFun s 0 x
  let N' := -1 + 2 * x + r'
  have hr_pos : 0 < rFun s 0 x := rFun_pos (by linarith) le_rfl hx.1.ne'
  have hdN : HasDerivAt N N' x := by
    have hr := hasDerivAt_rFun (by linarith : (0 : ℝ) ≤ s) le_rfl hx.1
    have hr' : HasDerivAt (rFun s 0) r' x := by
      simpa only [r', add_zero, mul_zero] using hr
    have dp : HasDerivAt (fun γ : ℝ ↦ s - γ + γ ^ 2) (-1 + 2 * x) x := by
      have d1 : HasDerivAt (fun γ : ℝ ↦ s - γ) (-1) x := (hasDerivAt_id x).const_sub s
      have d2 : HasDerivAt (fun γ : ℝ ↦ γ ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact d1.add d2
    exact dp.add hr'
  have dden : HasDerivAt (fun γ : ℝ ↦ 1 - γ ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by ring)
  let d := (-x⁻¹) * (N x / (1 - x ^ 2)) +
    Real.log (1 / x) * ((N' * (1 - x ^ 2) - N x * (-2 * x)) / (1 - x ^ 2) ^ 2)
  have hd : HasDerivAt (fun γ ↦ Real.log (1 / γ) * (N γ / (1 - γ ^ 2))) d x :=
    ((hasDerivAt_log_one_div x hx.1.ne').mul (hdN.div dden h1x2.ne')).congr_deriv
      (by simp only [Pi.div_apply, d])
  have hN_pos : 0 < N x := by
    dsimp only [N]; nlinarith [hx.1, hx.2, hr_pos]
  have hd_eq : d * (1 - x ^ 2) =
      (-1 / x) * N x + Real.log (1 / x) * (N' + 2 * x * N x / (1 - x ^ 2)) := by
    dsimp only [d]; field_simp [hx.1.ne', h1x2.ne']; ring
  have hd_neg : d * (1 - x ^ 2) < 0 := by
    by_cases hcoeff : N' + 2 * x * N x / (1 - x ^ 2) ≤ 0
    · have h1 : (-1 / x) * N x < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hx0) hN_pos
      have h2 : Real.log (1 / x) * (N' + 2 * x * N x / (1 - x ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlog.le hcoeff
      linarith
    · push Not at hcoeff
      have hlog_lt : Real.log (1 / x) < (1 - x ^ 2) / (2 * x) := by
        have h := lemma_diff hx
        rw [div_lt_iff₀ h1x2, one_mul] at h
        rw [lt_div_iff₀ h2x]
        linarith
      have hstep : Real.log (1 / x) * (N' + 2 * x * N x / (1 - x ^ 2)) <
          ((1 - x ^ 2) / (2 * x)) * (N' + 2 * x * N x / (1 - x ^ 2)) :=
        mul_lt_mul_of_pos_right hlog_lt hcoeff
      have hr_ge_s : s ≤ rFun s 0 x := by
        rw [rFun_def]; exact Real.le_sqrt_of_sq_le (by nlinarith [hx.1])
      have hr_sq : rFun s 0 x ^ 2 = s ^ 2 + 4 * x ^ 2 * (1 + s) := by
        have hnn : 0 ≤ (s - 0) ^ 2 + 4 * x ^ 2 * (1 + s + 0 + s * 0) := by nlinarith [hs]
        rw [rFun_def, Real.sq_sqrt hnn]; ring
      have hpoly_neg : ((1 + x) * N' - 2 * N x) * rFun s 0 x < 0 := by
        have hexp : ((1 + x) * N' - 2 * N x) * rFun s 0 x =
            (-1 - 2 * s + 3 * x) * rFun s 0 x + 4 * x * (1 - x) * (1 + s) - 2 * s ^ 2 := by
          dsimp only [N', N, r']
          field_simp [hr_pos.ne']
          linear_combination -2 * hr_sq
        have hlead : -1 - 2 * s + 3 * x < 0 := by linarith [hx.2]
        have h1 : (-1 - 2 * s + 3 * x) * rFun s 0 x ≤ (-1 - 2 * s + 3 * x) * s :=
          mul_le_mul_of_nonpos_left hr_ge_s hlead.le
        have h2 : (-1 - 2 * s + 3 * x) * s + 4 * x * (1 - x) * (1 + s) - 2 * s ^ 2 < 0 := by
          nlinarith [sq_nonneg (s - 1), sq_nonneg (x - 1 / 2), hx.1, hx.2]
        linarith
      have hfactor_neg : (1 + x) * N' - 2 * N x < 0 := by
        by_contra hge; push Not at hge; linarith [mul_nonneg hge hr_pos.le]
      have halg : (-1 / x) * N x + ((1 - x ^ 2) / (2 * x)) * (N' + 2 * x * N x / (1 - x ^ 2)) =
          ((1 - x) / (2 * x)) * ((1 + x) * N' - 2 * N x) := by
        field_simp [hx.1.ne', h1x2.ne']; ring
      have hneg2 : ((1 - x) / (2 * x)) * ((1 + x) * N' - 2 * N x) < 0 :=
        mul_neg_of_pos_of_neg (div_pos h1x h2x) hfactor_neg
      linarith
  exact ⟨d, hd.congr_of_eventuallyEq hEq,
    by by_contra h; push Not at h; linarith [mul_nonneg h h1x2.le]⟩

/-- Strict monotonicity and unique-root existence of literal `paperG1 S a b` (`\label{eq:g_gamma}`)
on every realized trajectory where `1 ≤ obsCard S`, `a` maximizes `S`, `b` maximizes `S` away from
`a`, and `∑ j, S j + obsCard S < t` (covering both `obsCard S = 1` and `obsCard S ≥ 2`). -/
theorem paperGammaZero_spec_of_top_two {K : ℕ} {S : Fin K → ℕ} {a b : Fin K} (hab : a ≠ b)
    (ha_max : ∀ j, S j ≤ S a) (hb_max : ∀ j, j ≠ a → S j ≤ S b)
    (hobs : 1 ≤ obsCard S) {t : ℕ} (ht : ∑ j : Fin K, S j + obsCard S < t) :
    StrictAntiOn (paperG1 S a b) (Set.Ioo (0 : ℝ) 1) ∧
      paperGammaZero S a b t ∈ Set.Ioo (0 : ℝ) 1 ∧
      paperG1 S a b (paperGammaZero S a b t) = (t : ℝ) := by
  classical
  have ha_pos : 1 ≤ S a := by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hobs
    exact ((mem_obsSet S j₀).mp hj₀).trans_le (ha_max j₀)
  have ha_mem : a ∈ obsSet S := (mem_obsSet S a).mpr ha_pos
  have hsum_obs : ∑ j : Fin K, (S j : ℝ) = ∑ j ∈ obsSet S, (S j : ℝ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have : S j = 0 := by
      have : ¬ 0 < S j := fun h ↦ hj ((mem_obsSet S j).mpr h); omega
    simp [this]
  have hlt : ∑ j : Fin K, (S j : ℝ) + (obsCard S : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hanti : StrictAntiOn (paperG1 S a b) (Set.Ioo (0 : ℝ) 1) := by
    by_cases hb_pos : 1 ≤ S b
    · have hS_U : ∀ j ∈ (obsSet S).erase a |>.erase b, 1 ≤ S j := fun j hj ↦
        (mem_obsSet S j).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
      have heq := paperG1_eq_g1Fun_of_pos_pair hab ha_pos hb_pos
      refine strictAntiOn_of_hasDerivAt_neg (convex_Ioo 0 1) fun x hx ↦ ?_
      let U := (obsSet S).erase a |>.erase b
      have hcard_le : (U.card : ℝ) ≤ ∑ j ∈ U, (S j : ℝ) := by
        simpa using Finset.sum_le_sum (s := U) fun j hj ↦
          (Nat.one_le_cast.mpr (hS_U j hj) : (1 : ℝ) ≤ S j)
      obtain ⟨d₁, hd₁, _, _⟩ := hasDerivAt_log_mul_linear_div hx (Nat.cast_nonneg _) hcard_le
      obtain ⟨d₂, hd₂, _⟩ := hasDerivAt_h2 (Nat.one_le_cast.mpr ha_pos)
        (Nat.one_le_cast.mpr hb_pos) hx
      have hfun : paperG1 S a b = fun γ ↦
          Real.log (1 / γ) * ((∑ j ∈ U, (S j : ℝ) + (U.card : ℝ) * γ) / (1 - γ)) +
          Real.log (1 / γ) * (((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) /
            (1 - γ ^ 2)) := by ext γ; rw [heq γ, g1Fun_def]; ring
      exact ⟨d₁ + d₂, hfun ▸ hd₁.add hd₂, by linarith⟩
    · have hb0 : S b = 0 := by omega
      have hobs_eq : obsSet S = {a} := by
        ext j; simp only [mem_obsSet, Finset.mem_singleton]
        refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ ha_pos⟩
        by_contra hja; have := hb_max j hja; omega
      have hcard1 : obsCard S = 1 := by rw [obsCard_def, hobs_eq, Finset.card_singleton]
      have hU_empty : ((obsSet S).erase a).erase b = ∅ := by rw [hobs_eq]; simp
      have hfun : paperG1 S a b = fun γ ↦ Real.log (1 / γ) *
          ((-γ) / (1 - γ) + ((S a : ℝ) + 2 * γ ^ 2 + rFun (S a) 0 γ) / (1 - γ ^ 2)) := by
        ext γ
        rw [paperG1_def, hU_empty, hcard1, hb0]
        simp only [Finset.sum_empty, Nat.cast_one, Nat.cast_zero, zero_add, add_zero]
        congr 1; congr 1; ring
      refine strictAntiOn_of_hasDerivAt_neg (convex_Ioo 0 1) fun x hx ↦ ?_
      simpa only [hfun] using hasDerivAt_paperG1_obsOne (Nat.one_le_cast.mpr ha_pos) hx
  have hr_cont : Continuous (rFun (S a) (S b)) := by
    change Continuous fun γ ↦ Real.sqrt _; exact Real.continuous_sqrt.comp (by continuity)
  have hcont : ContinuousOn (paperG1 S a b) (Set.Ioo 0 1) := fun γ hγ ↦ by
    have hlog := (Real.continuousAt_log (one_div_ne_zero hγ.1.ne')).comp
      (continuousAt_const.div continuousAt_id hγ.1.ne')
    have hf1 : ContinuousAt (fun x : ℝ ↦ ((∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ)) +
        x * ((obsCard S : ℝ) - 2)) / (1 - x)) γ :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hγ.2).ne'
    have hf2 : ContinuousAt (fun x : ℝ ↦
        ((S a : ℝ) + (S b : ℝ) + 2 * x ^ 2 + rFun (S a) (S b) x) / (1 - x ^ 2)) γ :=
      ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
        hr_cont.continuousAt).div (continuousAt_const.sub (continuousAt_id.pow 2))
        (by nlinarith [hγ.1, hγ.2])
    exact (hlog.mul (hf1.add hf2)).continuousWithinAt
  have htend0 : Tendsto (paperG1 S a b) (𝓝[>] (0 : ℝ)) atTop := by
    have hlog : Tendsto (fun γ : ℝ ↦ Real.log (1 / γ)) (𝓝[>] 0) atTop :=
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun γ ↦ by simp
    refine tendsto_atTop_mono' _ (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      fun γ hγ ↦ ?_) hlog
    have h1γ : 0 < 1 - γ := by linarith [hγ.2]
    have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
    have hlog_nn : 0 ≤ Real.log (1 / γ) :=
      Real.log_nonneg ((one_le_div hγ.1).mpr (by linarith [hγ.2]))
    have ha1 : (1 : ℝ) ≤ (S a : ℝ) := Nat.one_le_cast.mpr ha_pos
    have hobs1 : (1 : ℝ) ≤ (obsCard S : ℝ) := Nat.one_le_cast.mpr hobs
    have hr_ge : (S a : ℝ) - (S b : ℝ) ≤ rFun (S a) (S b) γ := by
      have hnn : 0 ≤ 4 * γ ^ 2 * (1 + (S a : ℝ) + (S b : ℝ) + (S a : ℝ) * (S b : ℝ)) := by
        positivity
      rw [rFun_def]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hU_nn : 0 ≤ ∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hbr_ge : (1 : ℝ) ≤ ((∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ)) +
          γ * ((obsCard S : ℝ) - 2)) / (1 - γ) +
        ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2) := by
      have h1 : (-γ) / (1 - γ) ≤ ((∑ j ∈ (obsSet S).erase a |>.erase b, (S j : ℝ)) +
          γ * ((obsCard S : ℝ) - 2)) / (1 - γ) :=
        div_le_div_of_nonneg_right (by nlinarith [hγ.1, hobs1, hU_nn]) h1γ.le
      have h2 : (2 : ℝ) ≤
          ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2) := by
        rw [le_div_iff₀ h1γ2]; nlinarith [hγ.1, hγ.2, ha1, hr_ge]
      have h3 : (-1 : ℝ) ≤ (-γ) / (1 - γ) := by rw [le_div_iff₀ h1γ]; linarith [hγ.2]
      linarith
    rw [paperG1_def]
    nlinarith [hlog_nn, hbr_ge]
  have htend1 : Tendsto (paperG1 S a b) (𝓝[<] (1 : ℝ))
      (𝓝 (∑ j : Fin K, (S j : ℝ) + (obsCard S : ℝ))) := by
    let U := (obsSet S).erase a |>.erase b
    let M : ℝ → ℝ := fun γ ↦ (∑ j ∈ U, (S j : ℝ)) + γ * ((obsCard S : ℝ) - 2) +
      ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 + γ)
    have hM_cont : ContinuousAt M 1 :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
        (((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
          hr_cont.continuousAt).div (continuousAt_const.add continuousAt_id) (by norm_num))
    have hM_val : M 1 = ∑ j : Fin K, (S j : ℝ) + (obsCard S : ℝ) := by
      have hr1 : rFun (S a) (S b) 1 = (S a : ℝ) + (S b : ℝ) + 2 := by
        rw [rFun_def, show ((S a : ℝ) - (S b : ℝ)) ^ 2 +
          4 * 1 ^ 2 * (1 + (S a : ℝ) + (S b : ℝ) + (S a : ℝ) * (S b : ℝ)) =
          ((S a : ℝ) + (S b : ℝ) + 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hsumU : (∑ j ∈ U, (S j : ℝ)) + (S a : ℝ) + (S b : ℝ) = ∑ j : Fin K, (S j : ℝ) := by
        dsimp only [U]
        rw [hsum_obs]
        by_cases hb_mem : b ∈ (obsSet S).erase a
        · rw [add_assoc, add_comm (S a : ℝ) (S b : ℝ), ← add_assoc,
            Finset.sum_erase_add ((obsSet S).erase a) (fun j ↦ (S j : ℝ)) hb_mem,
            Finset.sum_erase_add (obsSet S) (fun j ↦ (S j : ℝ)) ha_mem]
        · have hb0 : S b = 0 := by
            by_contra hne
            exact hb_mem
              (Finset.mem_erase.mpr ⟨hab.symm, (mem_obsSet S b).mpr (Nat.pos_of_ne_zero hne)⟩)
          rw [Finset.erase_eq_of_notMem hb_mem, hb0, Nat.cast_zero, add_zero,
            Finset.sum_erase_add (obsSet S) (fun j ↦ (S j : ℝ)) ha_mem]
      dsimp only [M, U]
      rw [hr1]; linarith
    have hprod := tendsto_log_one_div_div_one_sub.mul
      (hM_val ▸ hM_cont.tendsto.mono_left nhdsWithin_le_nhds)
    rw [one_mul] at hprod
    refine hprod.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun γ hγ ↦ ?_)
    dsimp only [M, paperG1, U]; rw [show 1 - γ ^ 2 = (1 - γ) * (1 + γ) by ring]
    field_simp [(sub_pos.mpr hγ.2).ne', (by linarith [hγ.1] : 1 + γ ≠ 0)]
  have hex := exists_root_Ioo_of_tendsto hcont htend0 htend1 hlt
  exact ⟨hanti, by simp only [paperGammaZero, hex, ↓reduceDIte]; exact hex.choose_spec⟩

/-- Optimal dual-parameterized community sizes `d^{a,b}_j(γ)`. -/
noncomputable def dOpt {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) (j : Fin K) : ℝ :=
  if j = a ∨ j = b then
    ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (2 * (1 - γ ^ 2))
  else ((S j : ℝ) + γ) / (1 - γ)

theorem dOpt_def {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) (j : Fin K) :
    dOpt S a b γ j = if j = a ∨ j = b then
      ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (2 * (1 - γ ^ 2))
    else ((S j : ℝ) + γ) / (1 - γ) := rfl

theorem dOpt_eq_of_eq {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) {j : Fin K}
    (hj : j = a ∨ j = b) : dOpt S a b γ j =
      ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (2 * (1 - γ ^ 2)) := by
  simp [dOpt_def, hj]

theorem dOpt_eq_of_ne {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) {j : Fin K}
    (hja : j ≠ a) (hjb : j ≠ b) : dOpt S a b γ j = ((S j : ℝ) + γ) / (1 - γ) := by
  simp [dOpt_def, hja, hjb]

theorem dOpt_eq_comm {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (γ : ℝ) :
    dOpt S a b γ a = dOpt S a b γ b := by simp [dOpt_def]

private lemma dOpt_pair_gt {sa sb γ : ℝ} (hsa : 0 ≤ sa) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    sa < (sa + sb + 2 * γ ^ 2 + rFun sa sb γ) / (2 * (1 - γ ^ 2)) := by
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  rw [lt_div_iff₀ (by positivity)]
  have hid : ((sa - sb) ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb)) -
      (2 * (1 - γ ^ 2) * sa - (sa + sb + 2 * γ ^ 2)) ^ 2 =
      4 * γ ^ 2 * (1 + sa) ^ 2 * (1 - γ ^ 2) := by ring
  have hγ0 := hγ.1; have h1sa : 0 < 1 + sa := by linarith
  have hpos : 0 < 4 * γ ^ 2 * (1 + sa) ^ 2 * (1 - γ ^ 2) := by positivity
  have hlt := Real.lt_sqrt_of_sq_lt (by linarith : (2 * (1 - γ ^ 2) * sa -
    (sa + sb + 2 * γ ^ 2)) ^ 2 < (sa - sb) ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb))
  rw [← rFun_def] at hlt; linarith

/-- Strict lower bound `S j < dOpt S a b γ j` for every `γ ∈ (0, 1)` and `j : Fin K`. -/
theorem dOpt_gt_S {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (j : Fin K) : (S j : ℝ) < dOpt S a b γ j := by
  by_cases hj : j = a ∨ j = b
  · rw [dOpt_eq_of_eq S a b γ hj]
    rcases hj with hja | hjb
    · rw [hja]; exact dOpt_pair_gt (Nat.cast_nonneg _) hγ
    · rw [hjb, add_comm (S a : ℝ) (S b : ℝ), rFun_comm]; exact dOpt_pair_gt (Nat.cast_nonneg _) hγ
  · push Not at hj
    rw [dOpt_eq_of_ne S a b γ hj.1 hj.2, lt_div_iff₀ (sub_pos.mpr hγ.2)]
    nlinarith [hγ.1, Nat.cast_nonneg (α := ℝ) (S j)]

/-- Quadratic identity `(γ * (d + 1))^2 = (d - sa) * (d - sb)` for the tied pair coordinate of
`dOpt`. -/
theorem dOpt_pair_sq_eq {sa sb γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    let d := (sa + sb + 2 * γ ^ 2 + rFun sa sb γ) / (2 * (1 - γ ^ 2))
    γ ^ 2 * (d + 1) ^ 2 = (d - sa) * (d - sb) := by
  intro d
  have h1γ2 : 1 - γ ^ 2 ≠ 0 := by nlinarith [hγ.1, hγ.2]
  have hd_eq : 2 * (1 - γ ^ 2) * d - (sa + sb + 2 * γ ^ 2) = rFun sa sb γ := by
    dsimp only [d]; field_simp [h1γ2]; ring
  have hr_nn : 0 ≤ (sa - sb) ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb) := by
    rw [show (sa - sb) ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb) =
        (1 - γ ^ 2) * (sa - sb) ^ 2 + γ ^ 2 * (sa + sb + 2) ^ 2 by ring]
    nlinarith [sq_nonneg (sa - sb), sq_nonneg (sa + sb + 2),
      show 0 ≤ 1 - γ ^ 2 by nlinarith [hγ.1, hγ.2], sq_nonneg γ]
  have hzero : 4 * (1 - γ ^ 2) * ((d - sa) * (d - sb) - γ ^ 2 * (d + 1) ^ 2) = 0 := by
    have hpoly : (2 * (1 - γ ^ 2) * d - (sa + sb + 2 * γ ^ 2)) ^ 2 -
        ((sa - sb) ^ 2 + 4 * γ ^ 2 * (1 + sa + sb + sa * sb)) =
        4 * (1 - γ ^ 2) * ((d - sa) * (d - sb) - γ ^ 2 * (d + 1) ^ 2) := by ring
    rw [← hpoly, hd_eq, rFun_def, Real.sq_sqrt hr_nn, sub_self]
  linarith [(mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) h1γ2)]

private lemma linear_ratio_eq_one_div (s : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s + 1 ≠ 0) : (((s + γ) / (1 - γ)) + 1) / (((s + γ) / (1 - γ)) - s) = 1 / γ := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
  rw [show (s + γ) / (1 - γ) + 1 = (s + 1) / (1 - γ) by field_simp [h1γ]; ring,
    show (s + γ) / (1 - γ) - s = γ * (s + 1) / (1 - γ) by field_simp [h1γ]; ring]
  field_simp [h1γ, hs, hγ.1.ne']

/-- Total community size formula for `∑ j, dOpt S a b γ j`. -/
theorem sum_dOpt_eq {K : ℕ} (S : Fin K → ℕ) {a b : Fin K} (hab : a ≠ b)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    let U := (Finset.univ.erase a).erase b
    ∑ j : Fin K, dOpt S a b γ j = ((∑ j ∈ U, (S j : ℝ)) + γ * (U.card : ℝ)) / (1 - γ) +
      ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2) := by
  intro U
  have h1γ2 : 1 - γ ^ 2 ≠ 0 := by nlinarith [hγ.1, hγ.2]
  have hpair : dOpt S a b γ a + dOpt S a b γ b =
      ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2) := by
    rw [dOpt_eq_of_eq S a b γ (Or.inl rfl), dOpt_eq_of_eq S a b γ (Or.inr rfl)]
    field_simp [h1γ2]; ring
  have hrest : ∑ j ∈ U, dOpt S a b γ j = ((∑ j ∈ U, (S j : ℝ)) + γ * (U.card : ℝ)) / (1 - γ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ dOpt_eq_of_ne S a b γ
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ γ]
  rw [← erase_pair_sum hab, hpair, hrest, add_comm]

theorem sum_dOpt_mul_log_eq_g1Fun {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b : Fin K} (hab : a ≠ b) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (1 / γ) * ∑ j : Fin K, dOpt S a b γ j = g1Fun S a b γ := by
  rw [sum_dOpt_eq S hab ⟨hγ.1.le, hγ.2⟩, g1Fun_def, obsSet_eq_univ_of_pos fun j ↦ hS j]

end RelaxationDefs

section GlobalOptimality

/-- Continuous relaxation objective `f_t(d')` from `revised_identity.tex`. -/
noncomputable def paperFt {K : ℕ} (S : Fin K → ℕ) (t : ℕ) (d' : Fin K → ℝ) : ℝ :=
  (∑ j ∈ obsSet S, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v)) -
    (t : ℝ) * Real.log (∑ i : Fin K, d' i)

theorem paperFt_def {K : ℕ} (S : Fin K → ℕ) (t : ℕ) (d' : Fin K → ℝ) :
    paperFt S t d' = (∑ j ∈ obsSet S, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v)) -
      (t : ℝ) * Real.log (∑ i : Fin K, d' i) := rfl

private lemma integral_log_sub_interval (a b d' : ℝ) :
    ∫ v in a..b, Real.log (d' - v) =
      (d' - a) * Real.log (d' - a) - (d' - b) * Real.log (d' - b) - (b - a) := by
  rw [intervalIntegral.integral_comp_sub_left Real.log d', integral_log]; ring

/-- Derivative of `y ↦ ∫ v in (-1 : ℝ)..s, log (y - v)` at `x > s` when `-1 ≤ s`. -/
theorem hasDerivAt_integral_log_sub {s x : ℝ} (hs : -1 ≤ s) (hx : s < x) :
    HasDerivAt (fun y ↦ ∫ v in (-1 : ℝ)..s, Real.log (y - v))
      (Real.log ((x + 1) / (x - s))) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hxs : 0 < x - s := sub_pos.mpr hx
  have d1 : HasDerivAt (fun y : ℝ ↦ (y + 1) * Real.log (y + 1)) (Real.log (x + 1) + 1) x := by
    have dy : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id' x).add_const 1
    simpa [Function.comp_def] using
      (dy.fun_mul ((Real.hasDerivAt_log hx1.ne').comp x dy)).congr_deriv
        (by dsimp [Function.comp_def]; field_simp [hx1.ne'])
  have d2 : HasDerivAt (fun y : ℝ ↦ (y - s) * Real.log (y - s)) (Real.log (x - s) + 1) x := by
    have dy : HasDerivAt (fun y : ℝ ↦ y - s) 1 x := (hasDerivAt_id' x).sub_const s
    simpa [Function.comp_def] using
      (dy.fun_mul ((Real.hasDerivAt_log hxs.ne').comp x dy)).congr_deriv
        (by dsimp [Function.comp_def]; field_simp [hxs.ne'])
  have dg : HasDerivAt (fun y ↦ (y + 1) * Real.log (y + 1) - (y - s) * Real.log (y - s) -
      (s + 1)) (Real.log ((x + 1) / (x - s))) x :=
    (show Real.log (x + 1) + 1 - (Real.log (x - s) + 1) = Real.log ((x + 1) / (x - s)) by
      rw [Real.log_div hx1.ne' hxs.ne']; ring) ▸ ((d1.sub d2).sub_const (s + 1))
  exact dg.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) fun y _ ↦ by
    simpa [sub_neg_eq_add] using integral_log_sub_interval (-1) s y)

private lemma integral_log_sub_concave_lt {s x y : ℝ} (hs : -1 < s) (hx : s < x) (hy : s < y)
    (hne : y ≠ x) :
    (∫ v in (-1 : ℝ)..s, Real.log (y - v)) - (∫ v in (-1 : ℝ)..s, Real.log (x - v)) <
      Real.log ((x + 1) / (x - s)) * (y - x) := by
  let φ : ℝ → ℝ := fun z ↦ ∫ v in (-1 : ℝ)..s, Real.log (z - v)
  let φ' : ℝ → ℝ := fun z ↦ Real.log ((z + 1) / (z - s))
  have hanti : StrictAntiOn φ' (Set.Ioi s) := fun u hu v hv huv ↦ by
    have hus : s < u := hu; have hvs : s < v := hv
    refine Real.log_lt_log (div_pos (by linarith) (sub_pos.mpr hvs)) ?_
    rw [div_lt_div_iff₀ (sub_pos.mpr hvs) (sub_pos.mpr hus)]
    nlinarith [mul_pos (by linarith : 0 < s + 1) (sub_pos.mpr huv),
      show (u + 1) * (v - s) - (v + 1) * (u - s) = (s + 1) * (v - u) by ring]
  have hcont : ∀ a b, s < a → a ≤ b → ContinuousOn φ (Set.Icc a b) := fun a b ha _ z hz ↦
    (hasDerivAt_integral_log_sub hs.le (lt_of_lt_of_le ha hz.1)).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hcont y x hy hlt.le)
      fun z hz ↦ hasDerivAt_integral_log_sub hs.le (lt_trans hy hz.1)
    have h1 : φ' x < (φ x - φ y) / (x - y) := hslope ▸ hanti (lt_trans hy hc.1) hx hc.2
    rw [lt_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt (hcont x y hx hgt.le)
      fun z hz ↦ hasDerivAt_integral_log_sub hs.le (lt_trans hx hz.1)
    have h1 : (φ y - φ x) / (y - x) < φ' x := hslope ▸ hanti hx (lt_trans hx hc.1) hc.1
    rw [div_lt_iff₀ (sub_pos.mpr hgt)] at h1; linarith

private lemma integral_log_sub_concave {s x y : ℝ} (hs : -1 ≤ s) (hx : s < x) (hy : s < y) :
    (∫ v in (-1 : ℝ)..s, Real.log (y - v)) - (∫ v in (-1 : ℝ)..s, Real.log (x - v)) ≤
      Real.log ((x + 1) / (x - s)) * (y - x) := by
  rcases hs.lt_or_eq with hs_lt | rfl
  · rcases eq_or_ne y x with rfl | hne
    · simp
    · exact (integral_log_sub_concave_lt hs_lt hx hy hne).le
  · simp [div_self (by linarith : x + 1 ≠ 0)]

private lemma paperFt_le_of_concavity {K : ℕ} {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j) {t : ℕ}
    {d d' : Fin K → ℝ} (hd : ∀ j, (S j : ℝ) < d j) (hd' : ∀ j, (S j : ℝ) < d' j)
    (hsum : ∑ j : Fin K, d' j = ∑ j : Fin K, d j)
    (hgrad : ∑ j : Fin K, Real.log ((d j + 1) / (d j - (S j : ℝ))) * (d' j - d j) ≤ 0) :
    paperFt S t d' ≤ paperFt S t d ∧
      ((∃ j₀, d' j₀ ≠ d j₀) → paperFt S t d' < paperFt S t d) := by
  have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
  have hconc : ∀ j : Fin K, (∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v)) -
      (∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d j - v)) ≤
      Real.log ((d j + 1) / (d j - (S j : ℝ))) * (d' j - d j) := fun j ↦
    integral_log_sub_concave (by linarith [Nat.cast_nonneg (α := ℝ) (S j)]) (hd j) (hd' j)
  refine ⟨?_, fun ⟨j₀, hj₀⟩ ↦ ?_⟩
  · have hle := (Finset.sum_le_sum fun j _ ↦ hconc j).trans hgrad
    rw [Finset.sum_sub_distrib] at hle; simp only [paperFt_def, hobs, hsum]; linarith
  · have hlt0 := integral_log_sub_concave_lt
      (by linarith [Nat.cast_nonneg (α := ℝ) (S j₀)]) (hd j₀) (hd' j₀) hj₀
    have hlt := (Finset.sum_lt_sum (fun j _ ↦ hconc j) ⟨j₀, Finset.mem_univ j₀, hlt0⟩).trans_le
      hgrad
    rw [Finset.sum_sub_distrib] at hlt; simp only [paperFt_def, hobs, hsum]; linarith

private lemma envelope_max_of_hasDerivAt {F N g₁ : ℝ → ℝ} {γ₀ t : ℝ}
    (hγ₀ : γ₀ ∈ Set.Ioo (0 : ℝ) 1) (hg₁ : StrictAntiOn g₁ (Set.Ioo (0 : ℝ) 1))
    (hroot : g₁ γ₀ = t)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < N x ∧
      ∃ N' : ℝ, 0 < N' ∧ HasDerivAt F ((g₁ x - t) * (N' / N x)) x)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) : F γ ≤ F γ₀ := by
  classical
  let F' : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Ioo (0 : ℝ) 1 then
    (g₁ x - t) * ((hderiv x hx).2.choose / N x) else 0
  have hF' : ∀ a b, Set.Icc a b ⊆ Set.Ioo 0 1 → ContinuousOn F (Set.Icc a b) := fun a b hsub x hx ↦
    (hderiv x (hsub hx)).2.choose_spec.2.continuousAt.continuousWithinAt
  have hd : ∀ a b, Set.Icc a b ⊆ Set.Ioo 0 1 → ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x :=
    fun a b hsub x hx ↦ by
      have hxm : x ∈ Set.Ioo (0 : ℝ) 1 := hsub ⟨hx.1.le, hx.2.le⟩
      simpa only [F', hxm, ↓reduceDIte] using (hderiv x hxm).2.choose_spec.2
  rcases lt_trichotomy γ γ₀ with hlt | rfl | hgt
  · have hsub : Set.Icc γ γ₀ ⊆ Set.Ioo 0 1 := fun x hx ↦
      ⟨lt_of_lt_of_le hγ.1 hx.1, lt_of_le_of_lt hx.2 hγ₀.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hlt (hF' γ γ₀ hsub) (hd γ γ₀ hsub)
    have hcm := hsub ⟨hc.1.le, hc.2.le⟩
    have hc_pos : 0 < F' c := by
      simp only [F', hcm, ↓reduceDIte]
      exact mul_pos (sub_pos.mpr (hroot ▸ hg₁ hcm hγ₀ hc.2))
        (div_pos (hderiv c hcm).2.choose_spec.1 (hderiv c hcm).1)
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hc_pos; linarith
  · exact le_rfl
  · have hsub : Set.Icc γ₀ γ ⊆ Set.Ioo 0 1 := fun x hx ↦
      ⟨lt_of_lt_of_le hγ₀.1 hx.1, lt_of_le_of_lt hx.2 hγ.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hgt (hF' γ₀ γ hsub) (hd γ₀ γ hsub)
    have hcm := hsub ⟨hc.1.le, hc.2.le⟩
    have hc_neg : F' c < 0 := by
      simp only [F', hcm, ↓reduceDIte]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (hroot ▸ hg₁ hγ₀ hcm hc.1))
        (div_pos (hderiv c hcm).2.choose_spec.1 (hderiv c hcm).1)
    rw [hslope, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at hc_neg; linarith

private lemma hasDerivAt_paperFt_of {K : ℕ} (j₀ : Fin K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {t : ℕ} {d : ℝ → Fin K → ℝ} {d' : Fin K → ℝ} {g₁ : ℝ → ℝ} {x : ℝ}
    (hgt : ∀ j, (S j : ℝ) < d x j) (hd : ∀ j, HasDerivAt (fun z ↦ d z j) (d' j) x)
    (hN'_pos : 0 < ∑ j : Fin K, d' j)
    (hsum_log : ∑ j : Fin K, Real.log ((d x j + 1) / (d x j - (S j : ℝ))) * d' j =
      Real.log (1 / x) * ∑ j : Fin K, d' j)
    (hgN : Real.log (1 / x) * ∑ j : Fin K, d x j = g₁ x) :
    0 < ∑ j : Fin K, d x j ∧ ∃ N' : ℝ, 0 < N' ∧
      HasDerivAt (fun z ↦ paperFt S t (d z)) ((g₁ x - (t : ℝ)) * (N' / ∑ j : Fin K, d x j)) x := by
  have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
  let N : ℝ → ℝ := fun z ↦ ∑ j : Fin K, d z j; let N' : ℝ := ∑ j : Fin K, d' j
  have hN_pos : 0 < N x := Finset.sum_pos
    (fun j _ ↦ lt_of_le_of_lt (Nat.cast_nonneg _) (hgt j)) ⟨j₀, Finset.mem_univ j₀⟩
  have hphi : ∀ j : Fin K, HasDerivAt
      (fun z ↦ ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d z j - v))
      (Real.log ((d x j + 1) / (d x j - (S j : ℝ))) * d' j) x := fun j ↦ by
    change HasDerivAt ((fun y ↦ ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (y - v)) ∘ fun z ↦ d z j)
      _ x
    exact (hasDerivAt_integral_log_sub (by linarith [Nat.cast_nonneg (α := ℝ) (S j)])
      (hgt j)).comp x (hd j)
  have hdsum := (HasDerivAt.fun_sum fun j _ ↦ hphi j).congr_deriv hsum_log
  have hdlog : HasDerivAt (fun z ↦ (t : ℝ) * Real.log (N z)) ((t : ℝ) * (N' / N x)) x :=
    (((Real.hasDerivAt_log hN_pos.ne').comp x
      (HasDerivAt.fun_sum fun j _ ↦ hd j)).const_mul (t : ℝ)).congr_deriv
      (by simp [N', div_eq_mul_inv, mul_comm])
  have hF_eq : (fun z ↦ paperFt S t (d z)) = fun z ↦
      (∑ j : Fin K, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d z j - v)) -
        (t : ℝ) * Real.log (N z) := by ext z; simp [paperFt_def, hobs, N]
  refine ⟨hN_pos, N', hN'_pos, hF_eq ▸ (hdsum.sub hdlog).congr_deriv ?_⟩
  dsimp only [N] at *
  have := congrArg (· * (N' / ∑ j, d x j)) hgN
  field_simp [hN_pos.ne'] at this ⊢; linarith

/-- Unconstrained optimal community sizes `d_j(γ) = (S_j + γ) / (1 - γ)`. -/
noncomputable def dUnconstrained {K : ℕ} (S : Fin K → ℕ) (γ : ℝ) (j : Fin K) : ℝ :=
  ((S j : ℝ) + γ) / (1 - γ)

theorem dUnconstrained_def {K : ℕ} (S : Fin K → ℕ) (γ : ℝ) (j : Fin K) :
    dUnconstrained S γ j = ((S j : ℝ) + γ) / (1 - γ) := rfl

theorem dUnconstrained_gt_S {K : ℕ} (S : Fin K → ℕ) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin K) : (S j : ℝ) < dUnconstrained S γ j := by
  rw [dUnconstrained_def, lt_div_iff₀ (sub_pos.mpr hγ.2)]
  nlinarith [hγ.1, Nat.cast_nonneg (α := ℝ) (S j)]

theorem dUnconstrained_le_of_le {K : ℕ} (S : Fin K → ℕ) {γ : ℝ} (hγ : γ < 1) {a b : Fin K}
    (hSab : S a ≤ S b) : dUnconstrained S γ a ≤ dUnconstrained S γ b :=
  div_le_div_of_nonneg_right (by linarith [show (S a : ℝ) ≤ S b from Nat.cast_le.mpr hSab])
    (sub_pos.mpr hγ).le

theorem dUnconstrained_lt_of_lt {K : ℕ} (S : Fin K → ℕ) {γ : ℝ} (hγ : γ < 1) {a b : Fin K}
    (hSab : S a < S b) : dUnconstrained S γ a < dUnconstrained S γ b :=
  div_lt_div_of_pos_right (by linarith [show (S a : ℝ) < S b from Nat.cast_lt.mpr hSab])
    (sub_pos.mpr hγ)

/-- Unconstrained relaxation function `g₁^u(γ) = log(1/γ) * (∑ S_j + K γ) / (1 - γ)`. -/
noncomputable def g1Unconstrained {K : ℕ} (S : Fin K → ℕ) (γ : ℝ) : ℝ :=
  Real.log (1 / γ) * ((∑ j : Fin K, (S j : ℝ) + (K : ℝ) * γ) / (1 - γ))

theorem g1Unconstrained_def {K : ℕ} (S : Fin K → ℕ) (γ : ℝ) : g1Unconstrained S γ =
    Real.log (1 / γ) * ((∑ j : Fin K, (S j : ℝ) + (K : ℝ) * γ) / (1 - γ)) := rfl

theorem g1Unconstrained_strictAntiOn {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) : StrictAntiOn (g1Unconstrained S) (Set.Ioo (0 : ℝ) 1) := by
  have hCA : (K : ℝ) ≤ ∑ j : Fin K, (S j : ℝ) := by simpa using card_le_sum_of_pos hS Finset.univ
  exact strictAntiOn_of_hasDerivAt_neg (convex_Ioo 0 1) fun x hx ↦ by
    obtain ⟨d, hd, hneg, _⟩ := hasDerivAt_log_mul_linear_div hx (Nat.cast_nonneg K) hCA
    exact ⟨d, hd, hneg (lt_of_lt_of_le (by exact_mod_cast hK) hCA)⟩

theorem tendsto_g1Unconstrained_nhdsWithin_zero {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) : Tendsto (g1Unconstrained S) (𝓝[>] (0 : ℝ)) atTop := by
  have hS_ge : (1 : ℝ) ≤ ∑ j : Fin K, (S j : ℝ) :=
    (show (1 : ℝ) ≤ K by exact_mod_cast hK).trans (by simpa using card_le_sum_of_pos hS Finset.univ)
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (1 / γ)) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun γ ↦ by simp
  refine tendsto_atTop_mono' _ (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun γ hγ ↦ ?_) hlog
  have hlog_nn : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ((one_le_div hγ.1).mpr hγ.2.le)
  have hfrac : 1 ≤ (∑ j : Fin K, (S j : ℝ) + (K : ℝ) * γ) / (1 - γ) := by
    rw [one_le_div (sub_pos.mpr hγ.2)]; nlinarith [hγ.1, hγ.2, Nat.cast_nonneg (α := ℝ) K]
  rw [g1Unconstrained_def]; nlinarith

theorem tendsto_g1Unconstrained_nhdsWithin_one {K : ℕ} (S : Fin K → ℕ) :
    Tendsto (g1Unconstrained S) (𝓝[<] (1 : ℝ)) (𝓝 (∑ j : Fin K, (S j : ℝ) + (K : ℝ))) := by
  have hcont : ContinuousAt (fun γ : ℝ ↦ ∑ j : Fin K, (S j : ℝ) + (K : ℝ) * γ) 1 := by fun_prop
  have hprod := tendsto_log_one_div_div_one_sub.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [one_mul, mul_one] at hprod
  exact hprod.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun γ _ ↦ by
    rw [g1Unconstrained_def]; ring)

/-- Unique zero `γ_u ∈ (0, 1)` of `g1Unconstrained S γ - t`. -/
noncomputable def gammaUnconstrained {K : ℕ} (S : Fin K → ℕ) (t : ℕ) : ℝ := by
  classical
  exact if h : ∃ γ ∈ Set.Ioo (0 : ℝ) 1, g1Unconstrained S γ = (t : ℝ) then h.choose else 1 / 2

theorem gammaUnconstrained_spec {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    gammaUnconstrained S t ∈ Set.Ioo (0 : ℝ) 1 ∧
      g1Unconstrained S (gammaUnconstrained S t) = (t : ℝ) := by
  classical
  have hcont : ContinuousOn (g1Unconstrained S) (Set.Ioo 0 1) := fun γ hγ ↦
    (((Real.continuousAt_log (one_div_ne_zero hγ.1.ne')).comp
      (continuousAt_const.div continuousAt_id hγ.1.ne')).mul
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hγ.2).ne')).continuousWithinAt
  have hlt : ∑ j : Fin K, (S j : ℝ) + (K : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hex := exists_root_Ioo_of_tendsto hcont (tendsto_g1Unconstrained_nhdsWithin_zero hK hS)
    (tendsto_g1Unconstrained_nhdsWithin_one S) hlt
  simp only [gammaUnconstrained, hex, ↓reduceDIte]; exact hex.choose_spec

theorem gammaUnconstrained_unique {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {t : ℕ} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hg : g1Unconstrained S γ = (t : ℝ)) :
    γ = gammaUnconstrained S t := by
  classical
  have hex : ∃ x ∈ Set.Ioo (0 : ℝ) 1, g1Unconstrained S x = (t : ℝ) := ⟨γ, hγ, hg⟩
  rw [show gammaUnconstrained S t = hex.choose by simp only [gammaUnconstrained, hex, ↓reduceDIte]]
  exact (g1Unconstrained_strictAntiOn hK hS).injOn hγ hex.choose_spec.1
    (hg.trans hex.choose_spec.2.symm)

theorem dOpt_eq_dUnconstrained_of_eq {K : ℕ} {S : Fin K → ℕ} {a b : Fin K} (hSab : S a = S b)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (j : Fin K) :
    dOpt S a b γ j = dUnconstrained S γ j := by
  by_cases hj : j = a ∨ j = b
  · have hnonneg : 0 ≤ 2 * γ * (1 + (S a : ℝ)) := by
      linarith [hγ.1, Nat.cast_nonneg (α := ℝ) (S a),
        mul_nonneg hγ.1.le (Nat.cast_nonneg (α := ℝ) (S a))]
    have hr : rFun (S a) (S b) γ = 2 * γ * (1 + (S a : ℝ)) := by
      rw [rFun_def, hSab, show ((S b : ℝ) - (S b : ℝ)) ^ 2 +
        4 * γ ^ 2 * (1 + (S b : ℝ) + (S b : ℝ) + (S b : ℝ) * (S b : ℝ)) =
        (2 * γ * (1 + (S b : ℝ))) ^ 2 by ring, Real.sqrt_sq (by rw [← hSab]; exact hnonneg)]
    have hSj : (S j : ℝ) = (S a : ℝ) := by rcases hj with rfl | rfl <;> simp [hSab]
    rw [dOpt_eq_of_eq S a b γ hj, dUnconstrained_def, hr, hSj, hSab]
    field_simp [(sub_pos.mpr hγ.2).ne', (by nlinarith [hγ.1, hγ.2] : 1 - γ ^ 2 ≠ 0)]; ring
  · push Not at hj; rw [dOpt_eq_of_ne S a b γ hj.1 hj.2, dUnconstrained_def]

private lemma unconstrained_step_lt_of_ne {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {t : ℕ} {d' : Fin K → ℝ} (hd' : ∀ j, (S j : ℝ) < d' j) :
    let γ := ((∑ j : Fin K, d' j) - ∑ j : Fin K, (S j : ℝ)) / ((∑ j : Fin K, d' j) + (K : ℝ))
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ j, (S j : ℝ) < dUnconstrained S γ j) ∧
      paperFt S t d' ≤ paperFt S t (dUnconstrained S γ) ∧
      ((∃ j₀, d' j₀ ≠ dUnconstrained S γ j₀) →
        paperFt S t d' < paperFt S t (dUnconstrained S γ)) := by
  let A : ℝ := ∑ j : Fin K, (S j : ℝ); let T : ℝ := ∑ j : Fin K, d' j
  let γ : ℝ := (T - A) / (T + (K : ℝ))
  have hAT : A < T :=
    Finset.sum_lt_sum (fun j _ ↦ (hd' j).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hd' _⟩
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hTK : 0 < T + K := by linarith
  have hAK : 0 < A + K := by linarith
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hAT) hTK, (div_lt_one hTK).mpr (by linarith)⟩
  have hsum_eq : ∑ j : Fin K, dUnconstrained S γ j = T := by
    simp only [dUnconstrained_def, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (A + (K : ℝ) * ((T - A) / (T + (K : ℝ)))) / (1 - (T - A) / (T + (K : ℝ))) = T
    rw [show 1 - (T - A) / (T + (K : ℝ)) = (A + (K : ℝ)) / (T + (K : ℝ)) by
      field_simp [hTK.ne']; ring]
    field_simp [hTK.ne', hAK.ne']; ring
  have hgrad : ∑ j : Fin K, Real.log ((dUnconstrained S γ j + 1) /
      (dUnconstrained S γ j - (S j : ℝ))) * (d' j - dUnconstrained S γ j) ≤ 0 := by
    have hr : ∀ j : Fin K, Real.log ((dUnconstrained S γ j + 1) /
        (dUnconstrained S γ j - (S j : ℝ))) = Real.log (1 / γ) := fun j ↦ by
      rw [dUnconstrained_def, linear_ratio_eq_one_div (S j : ℝ) hγ (by positivity)]
    simp_rw [hr, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_eq]
    change Real.log (1 / γ) * (T - T) ≤ 0; rw [sub_self, mul_zero]
  exact ⟨hγ, dUnconstrained_gt_S S hγ,
    paperFt_le_of_concavity hS (dUnconstrained_gt_S S hγ) hd' hsum_eq.symm hgrad⟩

private lemma unconstrained_envelope {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    paperFt S t (dUnconstrained S γ) ≤ paperFt S t (dUnconstrained S (gammaUnconstrained S t)) := by
  obtain ⟨hγu, hroot⟩ := gammaUnconstrained_spec hK hS ht
  refine envelope_max_of_hasDerivAt (F := fun z ↦ paperFt S t (dUnconstrained S z))
    (N := fun z ↦ ∑ j : Fin K, dUnconstrained S z j)
    hγu (g1Unconstrained_strictAntiOn hK hS) hroot (fun x hx ↦ ?_) hγ
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hdj : ∀ j : Fin K,
      HasDerivAt (fun z ↦ dUnconstrained S z j) (((S j : ℝ) + 1) / (1 - x) ^ 2) x := fun j ↦
    (((hasDerivAt_id x).const_add (S j : ℝ)).div ((hasDerivAt_id x).const_sub 1)
      h1x.ne').congr_deriv (by dsimp only [id_eq]; field_simp [h1x.ne']; ring)
  refine hasDerivAt_paperFt_of ⟨0, by omega⟩ hS (dUnconstrained_gt_S S hx) hdj
    (Finset.sum_pos (fun j _ ↦ by positivity) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) ?_ ?_
  · have hr : ∀ j : Fin K, Real.log ((dUnconstrained S x j + 1) /
        (dUnconstrained S x j - (S j : ℝ))) = Real.log (1 / x) := fun j ↦ by
      rw [dUnconstrained_def, linear_ratio_eq_one_div (S j : ℝ) hx (by positivity)]
    simp_rw [hr, ← Finset.mul_sum]
  · simp only [dUnconstrained_def, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g1Unconstrained_def]

private lemma paperFt_continuousAt_of_le {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) (t : ℕ) {d' : Fin K → ℝ} (hd' : ∀ j, (S j : ℝ) ≤ d' j) :
    Tendsto (fun ε : ℝ ↦ paperFt S t (fun j ↦ d' j + ε)) (𝓝[>] 0) (𝓝 (paperFt S t d')) := by
  have hsum_pos : 0 < ∑ i : Fin K, d' i := by
    refine Finset.sum_pos (fun j _ ↦ lt_of_lt_of_le (Nat.cast_pos.mpr (hS j)) (hd' j))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hterm : ∀ j ∈ obsSet S, Tendsto
      (fun ε : ℝ ↦ ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log ((d' j + ε) - v))
      (𝓝[>] 0) (𝓝 (∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v))) := fun j _ ↦ by
    have hformula : ∀ z : ℝ, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (z - v) =
        (z + 1) * Real.log (z + 1) - (z - (S j : ℝ)) * Real.log (z - (S j : ℝ)) -
          ((S j : ℝ) + 1) := fun z ↦ by
      simpa [sub_neg_eq_add] using integral_log_sub_interval (-1) (S j : ℝ) z
    simp_rw [hformula]
    have hc1 : ContinuousAt (fun ε : ℝ ↦ (d' j + ε + 1) * Real.log (d' j + ε + 1)) 0 :=
      (continuousAt_const.add continuousAt_id |>.add continuousAt_const).mul
        ((Real.continuousAt_log (by linarith [hd' j, Nat.cast_nonneg (α := ℝ) (S j)])).comp
          (continuousAt_const.add continuousAt_id |>.add continuousAt_const))
    have hc2 : ContinuousAt (fun ε : ℝ ↦ (d' j + ε - (S j : ℝ)) * Real.log (d' j + ε - (S j : ℝ)))
        0 := Real.continuous_mul_log.continuousAt.comp
      ((continuousAt_const.add continuousAt_id).sub continuousAt_const)
    have hc : ContinuousAt (fun ε : ℝ ↦ (d' j + ε + 1) * Real.log (d' j + ε + 1) -
        (d' j + ε - (S j : ℝ)) * Real.log (d' j + ε - (S j : ℝ)) - ((S j : ℝ) + 1)) 0 :=
      (hc1.sub hc2).sub (continuousAt_const (y := (S j : ℝ) + 1))
    simpa [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim : Tendsto (fun ε : ℝ ↦ (t : ℝ) * Real.log (∑ i : Fin K, (d' i + ε)))
      (𝓝[>] 0) (𝓝 ((t : ℝ) * Real.log (∑ i : Fin K, d' i))) := by
    have hs : Continuous (fun ε : ℝ ↦ ∑ i : Fin K, (d' i + ε)) := by
      have hfun : (fun ε : ℝ ↦ ∑ i : Fin K, (d' i + ε)) =
          fun ε : ℝ ↦ (∑ i : Fin K, d' i) + (K : ℝ) * ε := by
        ext ε; simp [Finset.sum_add_distrib]
      rw [hfun]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hc : ContinuousAt (fun ε : ℝ ↦ (t : ℝ) * Real.log (∑ i : Fin K, (d' i + ε))) 0 :=
      continuousAt_const.mul ((Real.continuousAt_log (by simpa using hsum_pos.ne')).comp
        hs.continuousAt)
    simpa [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfin_sum : ∀ s : Finset (Fin K), (∀ j ∈ s, Tendsto
        (fun ε : ℝ ↦ ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log ((d' j + ε) - v))
        (𝓝[>] 0) (𝓝 (∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v)))) →
      Tendsto (fun ε : ℝ ↦ ∑ j ∈ s, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log ((d' j + ε) - v))
        (𝓝[>] 0) (𝓝 (∑ j ∈ s, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      simp_rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  simp_rw [paperFt_def]
  exact (hfin_sum (obsSet S) hterm).sub hsum_lim

/-- Unconstrained global optimality of `dUnconstrained S (gammaUnconstrained S t)` over
`{d' | ∀ j, S j ≤ d' j}`. -/
theorem sup_pf_ST_Yabt_wi_unconstrained {K : ℕ} (hK : 1 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) {d' : Fin K → ℝ}
    (hd' : ∀ j, (S j : ℝ) ≤ d' j) :
    paperFt S t d' ≤ paperFt S t (dUnconstrained S (gammaUnconstrained S t)) := by
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      paperFt S t (fun j ↦ d' j + ε) ≤ paperFt S t (dUnconstrained S (gammaUnconstrained S t)) :=
    Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      have hdε : ∀ j, (S j : ℝ) < d' j + ε := fun j ↦ by linarith [hd' j]
      obtain ⟨hγ, _, hstep1, _⟩ := unconstrained_step_lt_of_ne hK hS (t := t) hdε
      exact hstep1.trans (unconstrained_envelope hK hS ht hγ)
  exact le_of_tendsto (paperFt_continuousAt_of_le hK hS t hd') hle

theorem paperFt_dOpt_lt_paperFt_dUnconstrained_of_lt {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a b : Fin K} (hab : a ≠ b) (hSab : S b < S a)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    paperFt S t (dOpt S a b (gammaZero S a b t)) <
      paperFt S t (dUnconstrained S (gammaUnconstrained S t)) := by
  obtain ⟨hγ₀, _⟩ := gammaZero_spec hK hS hab ht
  set γ := (∑ j : Fin K, dOpt S a b (gammaZero S a b t) j - ∑ j : Fin K, (S j : ℝ)) /
    (∑ j : Fin K, dOpt S a b (gammaZero S a b t) j + (K : ℝ))
  obtain ⟨hγ, _, _, hstrict⟩ :=
    unconstrained_step_lt_of_ne (by omega : 1 ≤ K) hS (t := t) (dOpt_gt_S S a b hγ₀)
  have hne : ∃ j₀, dOpt S a b (gammaZero S a b t) j₀ ≠ dUnconstrained S γ j₀ := by
    by_contra h; push Not at h
    have hlt := dUnconstrained_lt_of_lt S hγ.2 hSab
    rw [← h b, ← h a, dOpt_eq_comm] at hlt; exact lt_irrefl _ hlt
  exact (hstrict hne).trans_le (unconstrained_envelope (by omega : 1 ≤ K) hS ht hγ)

private lemma exists_sum_dOpt_eq {K : ℕ} (S : Fin K → ℕ) (hS : ∀ j, 1 ≤ S j)
    {a b : Fin K} (hab : a ≠ b) (hSab : S b ≤ S a) {d' : Fin K → ℝ}
    (hd' : ∀ j, (S j : ℝ) < d' j) (hd'ab : d' a ≤ d' b) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∑ j : Fin K, dOpt S a b γ j = ∑ j : Fin K, d' j := by
  let U := (Finset.univ.erase a).erase b
  let N : ℝ → ℝ := fun γ ↦ ((∑ j ∈ U, (S j : ℝ)) + γ * (U.card : ℝ)) / (1 - γ) +
    ((S a : ℝ) + (S b : ℝ) + 2 * γ ^ 2 + rFun (S a) (S b) γ) / (1 - γ ^ 2)
  let T : ℝ := ∑ j : Fin K, d' j
  have hT_pos : 0 < T := Finset.sum_pos
    (fun j _ ↦ lt_of_le_of_lt (Nat.cast_nonneg _) (hd' j)) ⟨a, Finset.mem_univ a⟩
  have hN0_lt : N 0 < T := by
    have hr0 : rFun (S a) (S b) 0 = (S a : ℝ) - (S b : ℝ) := by
      rw [rFun_def]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul, add_zero]; exact Real.sqrt_sq (sub_nonneg.mpr (Nat.cast_le.mpr hSab))
    have hN0 : N 0 = (∑ j ∈ U, (S j : ℝ)) + 2 * (S a : ℝ) := by
      dsimp only [N]; rw [hr0]; norm_num; ring
    have hT_eq : T = d' a + d' b + ∑ j ∈ U, d' j := (erase_pair_sum hab d').symm
    linarith [Finset.sum_le_sum fun j (_ : j ∈ U) ↦ (hd' j).le, hd' a, hd'ab]
  let γ₂ : ℝ := 1 - 1 / (2 * (T + 2))
  have hγ₂_pos : 0 < γ₂ := by
    dsimp only [γ₂]; linarith [(div_lt_one (by linarith)).mpr (by linarith : (1 : ℝ) < 2 * (T + 2))]
  have hγ₂_lt : γ₂ < 1 := by
    dsimp only [γ₂]; linarith [one_div_pos.mpr (by linarith : 0 < 2 * (T + 2))]
  have hN2 : T < N γ₂ := by
    have ht1 : 0 ≤ ((∑ j ∈ U, (S j : ℝ)) + γ₂ * (U.card : ℝ)) / (1 - γ₂) :=
      div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (mul_nonneg hγ₂_pos.le (Nat.cast_nonneg _))) (sub_pos.mpr hγ₂_lt).le
    have ha1 : (1 : ℝ) ≤ (S a : ℝ) := Nat.one_le_cast.mpr (hS a)
    have hb1 : (1 : ℝ) ≤ (S b : ℝ) := Nat.one_le_cast.mpr (hS b)
    have hr0 : 0 ≤ rFun (S a) (S b) γ₂ := Real.sqrt_nonneg _
    have hden : 0 < 1 - γ₂ ^ 2 := by nlinarith
    have h1 : T + 2 = 1 / (2 * (1 - γ₂)) := by
      rw [show 1 - γ₂ = 1 / (2 * (T + 2)) by dsimp only [γ₂]; ring]
      field_simp [(by linarith : T + 2 ≠ 0)]
    have h2 : 1 / (2 * (1 - γ₂)) ≤ 2 / (1 - γ₂ ^ 2) :=
      (div_le_div_of_nonneg_right (by norm_num) (by linarith [sub_pos.mpr hγ₂_lt])).trans
        (div_le_div_of_nonneg_left (by norm_num) hden (by nlinarith))
    have h3 : 2 / (1 - γ₂ ^ 2) ≤
        ((S a : ℝ) + (S b : ℝ) + 2 * γ₂ ^ 2 + rFun (S a) (S b) γ₂) / (1 - γ₂ ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) hden.le
    dsimp only [N]; linarith
  have hr_cont : Continuous (rFun (S a) (S b)) := by
    change Continuous fun γ ↦ Real.sqrt _; exact Real.continuous_sqrt.comp (by continuity)
  have hcont : ContinuousOn N (Set.Icc 0 γ₂) := fun γ hγ ↦
    (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
      (continuousAt_const.sub continuousAt_id) (by change 1 - γ ≠ 0; linarith [hγ.2, hγ₂_lt])).add
      (((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
        hr_cont.continuousAt).div (continuousAt_const.sub (continuousAt_id.pow 2))
        (by change 1 - γ ^ 2 ≠ 0; nlinarith [hγ.1, hγ.2, hγ₂_lt]))).continuousWithinAt
  obtain ⟨γ, hγ_icc, hγ_eq⟩ := intermediate_value_Icc hγ₂_pos.le hcont ⟨hN0_lt.le, hN2.le⟩
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_icc.1 (by rintro rfl; linarith [hN0_lt, hγ_eq])
  exact ⟨γ, ⟨hγ_pos, lt_of_le_of_lt hγ_icc.2 hγ₂_lt⟩,
    (sum_dOpt_eq S hab ⟨hγ_pos.le, lt_of_le_of_lt hγ_icc.2 hγ₂_lt⟩).trans hγ_eq⟩

private lemma hasDerivAt_dOpt_pair {sa sb x : ℝ} (hsa : 0 ≤ sa) (hsb : 0 ≤ sb)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ da' : ℝ, 0 < da' ∧ HasDerivAt
      (fun z ↦ (sa + sb + 2 * z ^ 2 + rFun sa sb z) / (2 * (1 - z ^ 2))) da' x := by
  let d : ℝ → ℝ := fun z ↦ (sa + sb + 2 * z ^ 2 + rFun sa sb z) / (2 * (1 - z ^ 2))
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have dnum : HasDerivAt (fun z ↦ sa + sb + 2 * z ^ 2 + rFun sa sb z)
      (4 * x + 4 * x * (1 + sa + sb + sa * sb) / rFun sa sb x) x :=
    ((((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).const_add (sa + sb)).congr_deriv (by ring)).add
      (hasDerivAt_rFun hsa hsb hx.1)
  have dden : HasDerivAt (fun z ↦ 2 * (1 - z ^ 2)) (-4 * x) x :=
    (((hasDerivAt_pow 2 x).const_sub 1).const_mul (2 : ℝ)).congr_deriv (by ring)
  let da' := ((4 * x + 4 * x * (1 + sa + sb + sa * sb) / rFun sa sb x) * (2 * (1 - x ^ 2)) -
    (sa + sb + 2 * x ^ 2 + rFun sa sb x) * (-4 * x)) / (2 * (1 - x ^ 2)) ^ 2
  have hda' : HasDerivAt d da' x := dnum.div dden (by positivity)
  have hdiff_id : (fun z ↦ z ^ 2 * (d z + 1) ^ 2) =ᶠ[𝓝 x] (fun z ↦ (d z - sa) * (d z - sb)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz; exact dOpt_pair_sq_eq hz
  have hpow1 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hpow2 : HasDerivAt (fun z : ℝ ↦ (d z + 1) ^ 2) (2 * (d x + 1) * da') x := by
    convert (hda'.add_const 1).pow 2 using 1; ring
  have hd_lhs : HasDerivAt (fun z ↦ z ^ 2 * (d z + 1) ^ 2)
      (2 * x * (d x + 1) ^ 2 + x ^ 2 * (2 * (d x + 1) * da')) x :=
    (hpow1.mul hpow2).congr_deriv (by ring)
  have hmul_d : HasDerivAt (fun z ↦ (d z - sa) * (d z - sb))
      (da' * (d x - sb) + (d x - sa) * da') x := (hda'.sub_const sa).mul (hda'.sub_const sb)
  have heq_deriv := hd_lhs.unique (hmul_d.congr_of_eventuallyEq hdiff_id)
  have hr_eq : (d x - sa) + (d x - sb) - 2 * x ^ 2 * (d x + 1) = rFun sa sb x := by
    dsimp only [d]; field_simp [h1x2.ne']; ring
  have hmul : rFun sa sb x * da' = 2 * x * (d x + 1) ^ 2 := by
    calc rFun sa sb x * da'
        = ((d x - sa) + (d x - sb) - 2 * x ^ 2 * (d x + 1)) * da' := by rw [hr_eq]
      _ = 2 * x * (d x + 1) ^ 2 := by linarith [heq_deriv]
  have hx0 := hx.1; have hdx_pos : 0 < d x + 1 := by linarith [dOpt_pair_gt (sb := sb) hsa hx]
  exact ⟨da', (mul_pos_iff.mp (hmul ▸ by positivity)).elim (·.2)
    (fun h ↦ absurd (rFun_pos hsa hsb hx.1.ne') h.1.not_gt), hda'⟩

private lemma pair_log_ratio_sum {sa sb d γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hda : sa < d) (hdb : sb < d) (hsa0 : 0 ≤ sa)
    (hsq : γ ^ 2 * (d + 1) ^ 2 = (d - sa) * (d - sb)) :
    Real.log ((d + 1) / (d - sa)) + Real.log ((d + 1) / (d - sb)) = 2 * Real.log (1 / γ) := by
  have hd1 : 0 < d + 1 := by linarith
  have hsa : 0 < d - sa := sub_pos.mpr hda; have hsb : 0 < d - sb := sub_pos.mpr hdb
  have hprod : ((d + 1) / (d - sa)) * ((d + 1) / (d - sb)) = (1 / γ) ^ 2 := by
    field_simp [hsa.ne', hsb.ne', hγ.1.ne']; linarith [hsq]
  rw [← Real.log_mul (div_pos hd1 hsa).ne' (div_pos hd1 hsb).ne', hprod, Real.log_pow]; ring

private lemma sup_pf_ST_Yabt_wi_strict {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a b : Fin K} (hab : a ≠ b) (hSab : S b ≤ S a)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) {d' : Fin K → ℝ}
    (hd' : ∀ j, (S j : ℝ) < d' j) (hd'ab : d' a ≤ d' b) :
    paperFt S t d' ≤ paperFt S t (dOpt S a b (gammaZero S a b t)) := by
  obtain ⟨γ, hγ, hsum_eq⟩ := exists_sum_dOpt_eq S hS hab hSab hd' hd'ab
  set dstar := dOpt S a b γ a
  have hda : dOpt S a b γ a = dstar := rfl
  have hdb : dOpt S a b γ b = dstar := (dOpt_eq_comm S a b γ).symm
  have hda_gt : (S a : ℝ) < dstar := dOpt_gt_S S a b hγ a
  have hdb_gt : (S b : ℝ) < dstar := hdb ▸ dOpt_gt_S S a b hγ b
  have hdstar1 : 0 < dstar + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (S a)]
  have huv_sum : Real.log ((dstar + 1) / (dstar - (S a : ℝ))) +
      Real.log ((dstar + 1) / (dstar - (S b : ℝ))) = 2 * Real.log (1 / γ) :=
    pair_log_ratio_sum hγ hda_gt hdb_gt (Nat.cast_nonneg _)
      (by simpa [dstar, dOpt_eq_of_eq S a b γ (Or.inl rfl)] using
        dOpt_pair_sq_eq (sa := (S a : ℝ)) (sb := (S b : ℝ)) hγ)
  have hv_le_u : Real.log ((dstar + 1) / (dstar - (S b : ℝ))) ≤
      Real.log ((dstar + 1) / (dstar - (S a : ℝ))) := Real.log_le_log
    (div_pos hdstar1 (sub_pos.mpr hdb_gt)) (div_le_div_of_nonneg_left hdstar1.le
      (sub_pos.mpr hda_gt) (by linarith [show (S b : ℝ) ≤ (S a : ℝ) from Nat.cast_le.mpr hSab]))
  have hgrad : ∑ j : Fin K, Real.log ((dOpt S a b γ j + 1) /
      (dOpt S a b γ j - (S j : ℝ))) * (d' j - dOpt S a b γ j) ≤ 0 := by
    rw [← erase_pair_sum hab]
    have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, Real.log ((dOpt S a b γ j + 1) /
          (dOpt S a b γ j - (S j : ℝ))) * (d' j - dOpt S a b γ j) =
        Real.log (1 / γ) * ∑ j ∈ (Finset.univ.erase a).erase b, (d' j - dOpt S a b γ j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [dOpt_eq_of_ne S a b γ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        (Finset.mem_erase.mp hj).1, linear_ratio_eq_one_div (S j : ℝ) hγ (by positivity)]
    have hsum0 : (d' a - dstar) + (d' b - dstar) +
        ∑ j ∈ (Finset.univ.erase a).erase b, (d' j - dOpt S a b γ j) = 0 := by
      nth_rw 1 [← hda]; rw [← hdb, erase_pair_sum hab (fun j ↦ d' j - dOpt S a b γ j),
        Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hlam : ((Real.log ((dstar + 1) / (dstar - (S a : ℝ))) -
        Real.log ((dstar + 1) / (dstar - (S b : ℝ)))) / 2) * (d' a - d' b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hd'ab)
    rw [hrest, hdb]; change Real.log ((dstar + 1) / (dstar - (S a : ℝ))) * (d' a - dstar) +
      Real.log ((dstar + 1) / (dstar - (S b : ℝ))) * (d' b - dstar) + _ ≤ 0
    linear_combination hlam + Real.log (1 / γ) * hsum0 +
      ((d' a - dstar) + (d' b - dstar)) / 2 * huv_sum
  have hstep1 :=
    (paperFt_le_of_concavity (t := t) hS (dOpt_gt_S S a b hγ) hd' hsum_eq.symm hgrad).1
  obtain ⟨hγ₀, hroot⟩ := gammaZero_spec hK hS hab ht
  refine hstep1.trans (envelope_max_of_hasDerivAt
    (F := fun z ↦ paperFt S t (dOpt S a b z)) (N := fun z ↦ ∑ j : Fin K, dOpt S a b z j)
    hγ₀ (lemma_g_gamma hS a b) hroot (fun x hx ↦ ?_) hγ)
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  obtain ⟨da', hda'_pos, hda'_deriv⟩ :=
    hasDerivAt_dOpt_pair (Nat.cast_nonneg (α := ℝ) (S a)) (Nat.cast_nonneg (α := ℝ) (S b)) hx
  let dj' : Fin K → ℝ := fun j ↦ if j = a ∨ j = b then da' else ((S j : ℝ) + 1) / (1 - x) ^ 2
  have hdj : ∀ j, HasDerivAt (fun z ↦ dOpt S a b z j) (dj' j) x := fun j ↦ by
    by_cases hj : j = a ∨ j = b
    · rw [show (fun z ↦ dOpt S a b z j) = _ from funext fun z ↦ dOpt_eq_of_eq S a b z hj]
      simpa only [dj', hj, ↓reduceIte] using hda'_deriv
    · push Not at hj
      rw [show (fun z ↦ dOpt S a b z j) = _ from funext fun z ↦ dOpt_eq_of_ne S a b z hj.1 hj.2]
      simp only [dj', hj, or_self, ↓reduceIte]
      exact (((hasDerivAt_id x).const_add (S j : ℝ)).div ((hasDerivAt_id x).const_sub 1)
        h1x.ne').congr_deriv (by dsimp only [id_eq]; field_simp [h1x.ne']; ring)
  refine hasDerivAt_paperFt_of a hS (dOpt_gt_S S a b hx) hdj
    (Finset.sum_pos (fun j _ ↦ by dsimp only [dj']; split_ifs; exacts [hda'_pos, by positivity])
      ⟨a, Finset.mem_univ a⟩) ?_ (sum_dOpt_mul_log_eq_g1Fun hS hab hx)
  rw [← erase_pair_sum hab, Finset.mul_sum, ← erase_pair_sum hab fun j ↦ Real.log (1 / x) * dj' j]
  have hrest : ∑ j ∈ (Finset.univ.erase a).erase b,
        Real.log ((dOpt S a b x j + 1) / (dOpt S a b x j - (S j : ℝ))) * dj' j =
      ∑ j ∈ (Finset.univ.erase a).erase b, Real.log (1 / x) * dj' j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [dOpt_eq_of_ne S a b x (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        (Finset.mem_erase.mp hj).1, linear_ratio_eq_one_div (S j : ℝ) hx (by positivity)]
  have hdb_val : dOpt S a b x b = dOpt S a b x a := (dOpt_eq_comm S a b x).symm
  have hlog_pair := pair_log_ratio_sum hx (dOpt_gt_S S a b hx a)
    (hdb_val ▸ dOpt_gt_S S a b hx b) (Nat.cast_nonneg _)
    (by simpa [dOpt_eq_of_eq S a b x (Or.inl rfl)] using
      dOpt_pair_sq_eq (sa := (S a : ℝ)) (sb := (S b : ℝ)) hx)
  have hda_eq : dj' a = da' := by simp [dj']
  have hdb_eq : dj' b = da' := by simp [dj']
  rw [hrest, hdb_val, hda_eq, hdb_eq]; linear_combination da' * hlog_pair

/-- **Global constrained optimality (`lemma:sup_pf_ST_Yabt_wi`).** For `2 ≤ K`, `∀ j, 1 ≤ S j`,
`a ≠ b`, `S b ≤ S a`, and `∑ j, S j + K < t`, `paperFt S t` attains its supremum over
`{d' | ∀ j, S j ≤ d' j ∧ d' a ≤ d' b}` at `dOpt S a b (gammaZero S a b t)`. -/
theorem sup_pf_ST_Yabt_wi_of_all_observed {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a b : Fin K} (hab : a ≠ b) (hSab : S b ≤ S a)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) {d' : Fin K → ℝ}
    (hd' : ∀ j, (S j : ℝ) ≤ d' j) (hd'ab : d' a ≤ d' b) :
    paperFt S t d' ≤ paperFt S t (dOpt S a b (gammaZero S a b t)) := by
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      paperFt S t (fun j ↦ d' j + ε) ≤ paperFt S t (dOpt S a b (gammaZero S a b t)) :=
    Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      sup_pf_ST_Yabt_wi_strict hK hS hab hSab ht (fun j ↦ by linarith [hd' j]) (by linarith)
  exact le_of_tendsto (paperFt_continuousAt_of_le (by omega) hS t hd') hle

end GlobalOptimality

end Papers.arxiv_2309_12687
