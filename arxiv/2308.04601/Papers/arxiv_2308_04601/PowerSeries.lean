module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04601.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Power Series $\tilde{\mathrm{m}}_{\mathfrak{a}}$, Period Integral, and Lemma 3.3

This module formalizes the exterior power-series and period-integral constructions from Sections 3
and 7:
- `seriesCoeff`, `mTilde`, and `periodIntegral`.
- Constant-term identification `integral_evalLaurent_torusParam` and `seriesCoeff_eq_constTerm_pow`,
  establishing radius independence `seriesCoeff_eq_standard` and `mTilde_eq_standard`.
- The integral representation `mTilde_eq_log_add_integral` and real-part identity
  `re_mTilde_eq_generalizedMahlerMeasure` for $|k| > K_{\mathfrak{a}}$.
- Complex differentiability `hasDerivAt_mTilde_eq_periodIntegral` (eq. (8)) and
  **Lemma 3.3** / **$n$-variable eq. (24)**,
  `deriv_mTilde_eq_standard`.

All proofs use standard Lean axioms only.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - §3 (L373–406) & §7 (L941–960): `seriesCoeff`, `mTilde`, `periodIntegral`,
    `seriesCoeff_eq_constTerm_pow`, `re_mTilde_eq_generalizedMahlerMeasure`,
    `hasDerivAt_mTilde_eq_periodIntegral`, `deriv_mTilde_eq_standard`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus Complex

/-- Power-series coefficient
$a_{m, \mathfrak{a}} = \frac{1}{(2\pi i)^n} \int_{\mathbb{T}_{\mathfrak{a}}^n}
P(x)^m \frac{dx_1}{x_1}\cdots\frac{dx_n}{x_n}$. -/
def seriesCoeff {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (m : ℕ) : ℂ :=
  ∫ θ : UnitAddTorus (Fin n), (evalLaurent P (torusParam a θ)) ^ m

/-- Holomorphic primitive
$\tilde{\mathrm{m}}_{\mathfrak{a}}(P_k) = \log k - \sum_{m \ge 1} \frac{a_{m,\mathfrak{a}}}{m}
k^{-m}$ for $|k| > K_{\mathfrak{a}}$. -/
def mTilde {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (k : ℂ) : ℂ :=
  Complex.log k -
    ∑' m : ℕ, (seriesCoeff a P (m + 1) / (m + 1 : ℂ)) * k ^ (-(m + 1 : ℤ))

/-- Period integral
$\mathcal{F}_{\mathfrak{a}}(k) = \frac{1}{(2\pi i)^n} \int_{\mathbb{T}_{\mathfrak{a}}^n}
\frac{1}{k - P(x)} \frac{dx_1}{x_1}\cdots\frac{dx_n}{x_n}$. -/
def periodIntegral {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (k : ℂ) : ℂ :=
  ∫ θ : UnitAddTorus (Fin n), (k - evalLaurent P (torusParam a θ))⁻¹

theorem seriesCoeff_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (m : ℕ) :
    seriesCoeff a P m =
      ∫ θ : UnitAddTorus (Fin n), (evalLaurent P (torusParam a θ)) ^ m := by rfl

theorem mTilde_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (k : ℂ) :
    mTilde a P k = Complex.log k -
      ∑' m : ℕ, (seriesCoeff a P (m + 1) / (m + 1 : ℂ)) * k ^ (-(m + 1 : ℤ)) := by rfl

theorem periodIntegral_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (k : ℂ) :
    periodIntegral a P k =
      ∫ θ : UnitAddTorus (Fin n), (k - evalLaurent P (torusParam a θ))⁻¹ := by rfl

private lemma fourier_zpow_eq (k : ℤ) (x : UnitAddCircle) :
    (fourier k x : ℂ) = (fourier 1 x : ℂ) ^ k := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring

private lemma fourier_one_add (x y : UnitAddCircle) :
    (fourier 1 (x + y) : ℂ) = (fourier 1 x : ℂ) * (fourier 1 y : ℂ) := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    induction y using QuotientAddGroup.induction_on with
    | H s =>
      change (fourier 1 ((t + s : ℝ) : UnitAddCircle) : ℂ) =
        (fourier 1 (t : UnitAddCircle) : ℂ) * (fourier 1 (s : UnitAddCircle) : ℂ)
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring

private lemma integral_finset_sum_torus {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin n) → ℂ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ θ : UnitAddTorus (Fin n), ∑ i ∈ s, f i θ) =
      ∑ i ∈ s, ∫ θ : UnitAddTorus (Fin n), f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    have ha : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Integrable (f i) volume := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) volume) →
        Integrable (fun θ ↦ ∑ i ∈ t, f i θ) volume := by
      intro t
      induction t using Finset.induction with
      | empty => intro _; simp
      | insert b t hbt iht =>
        intro ht
        simp_rw [Finset.sum_insert hbt]
        exact (ht b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert has]
    rw [integral_add ha (hsum_int s hs), ih hs]

private lemma integral_fourier_unitAddCircle (k : ℤ) :
    (∫ t : UnitAddCircle, (fourier k t : ℂ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, fourier_zero]
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  · simp only [hk, ↓reduceIte]
    let δ : UnitAddCircle := ((1 / (2 * (k : ℝ)) : ℝ) : UnitAddCircle)
    let e : UnitAddCircle ≃ᵐ UnitAddCircle := MeasurableEquiv.addRight δ
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.measurePreserving_add_right volume δ
    have hshift : (∫ t : UnitAddCircle, (fourier k (t + δ) : ℂ)) =
        ∫ t : UnitAddCircle, (fourier k t : ℂ) :=
      hmp.integral_comp' (g := fun t : UnitAddCircle ↦ (fourier k t : ℂ))
    have hmul : ∀ t : UnitAddCircle, (fourier k (t + δ) : ℂ) = -(fourier k t : ℂ) := by
      intro t
      rw [fourier_zpow_eq, fourier_one_add, mul_zpow, ← fourier_zpow_eq, ← fourier_zpow_eq]
      have hδ : (fourier k δ : ℂ) = -1 := by
        dsimp only [δ]
        rw [fourier_coe_apply]
        have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hexp : 2 * ↑Real.pi * Complex.I * ↑k * ↑(1 / (2 * (k : ℝ))) =
            ↑Real.pi * Complex.I := by
          push_cast
          field_simp [hkC]
        rw [hexp, Complex.ofReal_one, div_one, Complex.exp_pi_mul_I]
      rw [hδ, mul_neg_one]
    simp_rw [hmul, integral_neg] at hshift
    have h2 : (2 : ℂ) * (∫ t : UnitAddCircle, (fourier k t : ℂ)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma evalLaurent_pow {n : ℕ} (P : LaurentPoly n) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (m : ℕ) : (evalLaurent P z) ^ m = evalLaurent (P ^ m) z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, evalLaurent_mul _ _ hz]

/-- The Haar integral of any Laurent polynomial over $\mathbb{T}_{\mathfrak{a}}^n$ equals its
constant term $[Q]_0$, independently of the radii $\mathfrak{a} \in (\mathbb{R}_{>0})^n$. -/
theorem integral_evalLaurent_torusParam {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (Q : LaurentPoly n) :
    (∫ θ : UnitAddTorus (Fin n), evalLaurent Q (torusParam a θ)) = constTerm Q := by
  classical
  simp_rw [evalLaurent_def, Finsupp.sum]
  rw [integral_finset_sum_torus]
  · have hterm : ∀ m ∈ Q.coeff.support,
        (∫ θ : UnitAddTorus (Fin n), Q.coeff m * ∏ i : Fin n, (torusParam a θ i) ^ (m i)) =
          if m = 0 then Q.coeff m else 0 := by
      intro m _
      have hfact : ∀ θ : UnitAddTorus (Fin n),
          Q.coeff m * ∏ i : Fin n, (torusParam a θ i) ^ (m i) =
            (Q.coeff m * ∏ i : Fin n, (a i : ℂ) ^ (m i)) *
              ∏ i : Fin n, (fourier (m i) (θ i) : ℂ) := by
        intro θ
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [torusParam_apply, mul_zpow, ← fourier_zpow_eq]
      simp_rw [hfact, integral_const_mul]
      have hprod : (∫ θ : UnitAddTorus (Fin n), ∏ i : Fin n, (fourier (m i) (θ i) : ℂ)) =
          ∏ i : Fin n, ∫ t : UnitAddCircle, (fourier (m i) t : ℂ) := by
        change ∫ θ : Fin n → UnitAddCircle, ∏ i : Fin n, (fourier (m i) (θ i) : ℂ)
            ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure UnitAddCircle)) = _
        exact MeasureTheory.integral_fintype_prod_eq_prod
          (fun i t ↦ (fourier (m i) t : ℂ))
      rw [hprod]
      simp_rw [integral_fourier_unitAddCircle]
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [hm, ↓reduceIte]
        have hex : ∃ i : Fin n, m i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hm (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hzero : (∏ i : Fin n, if m i = 0 then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases h0 : (0 : Fin n → ℤ) ∈ Q.coeff.support
    · simp [h0, constTerm_def]
    · simp only [h0, ↓reduceIte, constTerm_def]
      exact (Finsupp.notMem_support_iff.mp h0).symm
  · intro m _
    have hprod_cont : ∀ (T : Finset (Fin n)),
        Continuous (fun θ : UnitAddTorus (Fin n) ↦ ∏ i ∈ T, (torusParam a θ i) ^ (m i)) := by
      intro T
      induction T using Finset.induction with
      | empty => simpa using continuous_const
      | insert i t hit iht =>
        simp_rw [Finset.prod_insert hit]
        have hbase : Continuous (fun θ : UnitAddTorus (Fin n) ↦ torusParam a θ i) := by
          simp_rw [torusParam_apply]
          exact continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))
        exact (hbase.zpow₀ (m i) (fun θ ↦ Or.inl (torusParam_ne_zero ha θ i))).mul iht
    have hcont : Continuous (fun θ : UnitAddTorus (Fin n) ↦
        Q.coeff m * ∏ i : Fin n, (torusParam a θ i) ^ (m i)) :=
      continuous_const.mul (hprod_cont Finset.univ)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Each power-series coefficient $a_{m, \mathfrak{a}}$ equals the constant term $[P^m]_0$, and
is therefore independent of the positive radii $\mathfrak{a}$. -/
theorem seriesCoeff_eq_constTerm_pow {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) (m : ℕ) : seriesCoeff a P m = constTerm (P ^ m) := by
  rw [seriesCoeff_def]
  have heq : (fun θ : UnitAddTorus (Fin n) ↦ (evalLaurent P (torusParam a θ)) ^ m) =
      fun θ ↦ evalLaurent (P ^ m) (torusParam a θ) := by
    ext θ; exact evalLaurent_pow P (torusParam_ne_zero ha θ) m
  rw [heq]
  exact integral_evalLaurent_torusParam ha (P ^ m)

/-- $a_{m, \mathfrak{a}} = a_{m, \mathfrak{1}}$ for all $\mathfrak{a} \in (\mathbb{R}_{>0})^n$
and $m \ge 0$. -/
theorem seriesCoeff_eq_standard {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) (m : ℕ) : seriesCoeff a P m = seriesCoeff (fun _ ↦ 1) P m := by
  rw [seriesCoeff_eq_constTerm_pow ha P m,
    seriesCoeff_eq_constTerm_pow (fun _ ↦ zero_lt_one) P m]

/-- $\tilde{\mathrm{m}}_{\mathfrak{a}}(P_k) = \tilde{\mathrm{m}}_{\mathfrak{1}}(P_k)$ for all
positive radii $\mathfrak{a}$ and $k \in \mathbb{C}$. -/
theorem mTilde_eq_standard {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) (k : ℂ) : mTilde a P k = mTilde (fun _ ↦ 1) P k := by
  simp only [mTilde_def, seriesCoeff_eq_standard ha P]

/-- Integral representation of $\tilde{\mathrm{m}}_{\mathfrak{a}}(P_k)$ for
$|k| > K_{\mathfrak{a}}$. -/
theorem mTilde_eq_log_add_integral {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) {k : ℂ} (hk : torusRadius a P < ‖k‖) :
    mTilde a P k =
      Complex.log k +
        ∫ θ : UnitAddTorus (Fin n), Complex.log (1 - evalLaurent P (torusParam a θ) / k) := by
  have hk_pos : 0 < ‖k‖ := lt_of_le_of_lt (torusRadius_nonneg ha P) hk
  let F : ℕ → UnitAddTorus (Fin n) → ℂ := fun m θ ↦
    ((evalLaurent P (torusParam a θ)) ^ (m + 1) / (m + 1 : ℂ)) * k ^ (-(m + 1 : ℤ))
  have hF_eq : ∀ (m : ℕ) (θ : UnitAddTorus (Fin n)),
      F m θ = (evalLaurent P (torusParam a θ) / k) ^ (m + 1) / (m + 1 : ℂ) := by
    intro m θ
    dsimp only [F]
    have hpow : k ^ (-(m + 1 : ℤ)) = (k ^ (m + 1))⁻¹ := by
      have hz : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [zpow_neg, hz, zpow_natCast]
    rw [div_pow, hpow]
    ring
  have hF_int : ∀ m : ℕ, Integrable (F m) volume := by
    intro m
    have hcont : Continuous (F m) :=
      (((continuous_evalLaurent_torusParam ha P).pow (m + 1)).div_const _).mul continuous_const
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let r : ℝ := torusRadius a P / ‖k‖
  have hr0 : 0 ≤ r := div_nonneg (torusRadius_nonneg ha P) hk_pos.le
  have hr1 : r < 1 := (div_lt_one hk_pos).mpr hk
  have hF_bound : ∀ (m : ℕ) (θ : UnitAddTorus (Fin n)), ‖F m θ‖ ≤ r ^ (m + 1) := by
    intro m θ
    rw [hF_eq, norm_div, norm_pow, norm_div]
    have hmem : evalLaurent P (torusParam a θ) ∈ torusImage a P :=
      (mem_torusImage_iff a P _).mpr ⟨θ, rfl⟩
    have hle : ‖evalLaurent P (torusParam a θ)‖ / ‖k‖ ≤ r :=
      div_le_div_of_nonneg_right (norm_le_torusRadius ha P hmem) hk_pos.le
    have hm1 : (1 : ℝ) ≤ ‖(m + 1 : ℂ)‖ := by
      have : (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    calc (‖evalLaurent P (torusParam a θ)‖ / ‖k‖) ^ (m + 1) / ‖(m + 1 : ℂ)‖
        ≤ (‖evalLaurent P (torusParam a θ)‖ / ‖k‖) ^ (m + 1) / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg (by positivity) _) zero_lt_one hm1
      _ = (‖evalLaurent P (torusParam a θ)‖ / ‖k‖) ^ (m + 1) := div_one _
      _ ≤ r ^ (m + 1) := pow_le_pow_left₀ (by positivity) hle _
  have hsum_norm : Summable fun m : ℕ ↦ ∫ θ : UnitAddTorus (Fin n), ‖F m θ‖ := by
    have hgeom : Summable fun m : ℕ ↦ r ^ (m + 1) :=
      (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hgeom
    calc ∫ θ : UnitAddTorus (Fin n), ‖F m θ‖
        ≤ ∫ _ : UnitAddTorus (Fin n), r ^ (m + 1) :=
          integral_mono (hF_int m).norm (integrable_const _) (hF_bound m)
      _ = r ^ (m + 1) := by simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hpt : ∀ θ : UnitAddTorus (Fin n),
      Complex.log (1 - evalLaurent P (torusParam a θ) / k) = -(∑' m : ℕ, F m θ) := by
    intro θ
    have hmem : evalLaurent P (torusParam a θ) ∈ torusImage a P :=
      (mem_torusImage_iff a P _).mpr ⟨θ, rfl⟩
    have hlt : ‖evalLaurent P (torusParam a θ) / k‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hk_pos).mpr (lt_of_le_of_lt (norm_le_torusRadius ha P hmem) hk)
    have hs := (Complex.hasSum_taylorSeries_neg_log' hlt).tsum_eq
    have hcongr : (∑' m : ℕ, F m θ) =
        ∑' m : ℕ, (evalLaurent P (torusParam a θ) / k) ^ (m + 1) / (m + 1 : ℂ) := by
      congr 1; ext m; exact hF_eq m θ
    rw [hcongr, hs, neg_neg]
  simp_rw [hpt, integral_neg, ← hswap]
  rw [mTilde_def, sub_eq_add_neg]
  congr 1
  congr 1
  congr 1
  ext m
  dsimp only [F]
  rw [integral_mul_const, integral_div, seriesCoeff_def]

/-- For $|k| > K_{\mathfrak{a}}$, the real part of $\tilde{\mathrm{m}}_{\mathfrak{a}}(P_k)$
equals the generalized Mahler measure $\mathrm{m}_{\mathfrak{a}}(P_k)$. -/
theorem re_mTilde_eq_generalizedMahlerMeasure {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) {k : ℂ} (hk : torusRadius a P < ‖k‖) :
    (mTilde a P k).re = generalizedMahlerMeasure a (familyPoly P k) := by
  have hk_pos : 0 < ‖k‖ := lt_of_le_of_lt (torusRadius_nonneg ha P) hk
  have hk_ne : k ≠ 0 := norm_pos_iff.mp hk_pos
  rw [mTilde_eq_log_add_integral ha P hk, Complex.add_re, Complex.log_re]
  have hslit : ∀ θ : UnitAddTorus (Fin n),
      1 - evalLaurent P (torusParam a θ) / k ∈ Complex.slitPlane := by
    intro θ
    rw [Complex.mem_slitPlane_iff]
    left
    have hmem : evalLaurent P (torusParam a θ) ∈ torusImage a P :=
      (mem_torusImage_iff a P _).mpr ⟨θ, rfl⟩
    have hlt : ‖evalLaurent P (torusParam a θ) / k‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hk_pos).mpr (lt_of_le_of_lt (norm_le_torusRadius ha P hmem) hk)
    have hre : (evalLaurent P (torusParam a θ) / k).re ≤ ‖evalLaurent P (torusParam a θ) / k‖ :=
      Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hint : Integrable
      (fun θ : UnitAddTorus (Fin n) ↦ Complex.log (1 - evalLaurent P (torusParam a θ) / k))
      volume := by
    have hcont : Continuous
        (fun θ : UnitAddTorus (Fin n) ↦ Complex.log (1 - evalLaurent P (torusParam a θ) / k)) := by
      have hc_in : Continuous (fun θ : UnitAddTorus (Fin n) ↦
          1 - evalLaurent P (torusParam a θ) / k) :=
        continuous_const.sub ((continuous_evalLaurent_torusParam ha P).div_const k)
      rw [continuous_iff_continuousAt]
      intro θ
      exact ContinuousAt.comp (g := Complex.log)
        (Complex.hasDerivAt_log (hslit θ)).continuousAt (hc_in.continuousAt (x := θ))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_int : (∫ θ : UnitAddTorus (Fin n),
        Complex.log (1 - evalLaurent P (torusParam a θ) / k)).re =
      ∫ θ : UnitAddTorus (Fin n), Real.log ‖1 - evalLaurent P (torusParam a θ) / k‖ := by
    have h := Complex.reCLM.integral_comp_comm hint
    simpa only [Complex.reCLM_apply, Complex.log_re] using h.symm
  have hint_re : Integrable
      (fun θ : UnitAddTorus (Fin n) ↦ Real.log ‖1 - evalLaurent P (torusParam a θ) / k‖)
      volume := by
    refine (Complex.reCLM.integrable_comp hint).congr (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp [Complex.log_re]
  rw [hre_int, generalizedMahlerMeasure_def]
  have hconst : Real.log ‖k‖ = ∫ _ : UnitAddTorus (Fin n), Real.log ‖k‖ := by
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  rw [hconst, ← integral_add (integrable_const _) hint_re]
  congr 1; ext θ
  have h1ne : 1 - evalLaurent P (torusParam a θ) / k ≠ 0 :=
    Complex.slitPlane_ne_zero (hslit θ)
  rw [← Real.log_mul (norm_ne_zero_iff.mpr hk_ne) (norm_ne_zero_iff.mpr h1ne), ← norm_mul,
    evalLaurent_familyPoly]
  congr 2
  field_simp [hk_ne]

/-- **Equation (8)**: for $|k| > K_{\mathfrak{a}}$ with
$k \in \mathbb{C} \setminus (-\infty, 0]$, the complex derivative of
$\tilde{\mathrm{m}}_{\mathfrak{a}}(P_k)$ equals the period integral
$\mathcal{F}_{\mathfrak{a}}(k)$. -/
theorem hasDerivAt_mTilde_eq_periodIntegral {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) {k : ℂ} (hk : torusRadius a P < ‖k‖) (hslit : k ∈ Complex.slitPlane) :
    HasDerivAt (mTilde a P) (periodIntegral a P k) k := by
  let R := torusRadius a P
  have hR0 : 0 ≤ R := torusRadius_nonneg ha P
  let ε : ℝ := (‖k‖ - R) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hball_gt : ∀ z ∈ Metric.ball k ε, R < ‖z‖ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖k‖ - ‖z - k‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le k z
      rw [norm_sub_rev] at this
      linarith
    dsimp only [ε] at hz
    linarith
  have hball_ne : ∀ z ∈ Metric.ball k ε, z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (lt_of_le_of_lt hR0 (hball_gt z hz))
  have hball_dist : ∀ z ∈ Metric.ball k ε, ∀ θ : UnitAddTorus (Fin n),
      ε ≤ ‖z - evalLaurent P (torusParam a θ)‖ := by
    intro z hz θ
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hmem : evalLaurent P (torusParam a θ) ∈ torusImage a P :=
      (mem_torusImage_iff a P _).mpr ⟨θ, rfl⟩
    have hP_le : ‖evalLaurent P (torusParam a θ)‖ ≤ R := norm_le_torusRadius ha P hmem
    have h1 : ‖k‖ - ‖z - k‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le k z; rw [norm_sub_rev] at this; linarith
    have h2 : ‖z‖ - ‖evalLaurent P (torusParam a θ)‖ ≤ ‖z - evalLaurent P (torusParam a θ)‖ :=
      norm_sub_norm_le _ _
    dsimp only [ε] at hz ⊢
    linarith
  have hball_slit : ∀ z ∈ Metric.ball k ε, ∀ θ : UnitAddTorus (Fin n),
      1 - evalLaurent P (torusParam a θ) / z ∈ Complex.slitPlane := by
    intro z hz θ
    rw [Complex.mem_slitPlane_iff]
    left
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR0 (hball_gt z hz)
    have hmem : evalLaurent P (torusParam a θ) ∈ torusImage a P :=
      (mem_torusImage_iff a P _).mpr ⟨θ, rfl⟩
    have hlt : ‖evalLaurent P (torusParam a θ) / z‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hz_pos).mpr (lt_of_le_of_lt (norm_le_torusRadius ha P hmem)
        (hball_gt z hz))
    have hre : (evalLaurent P (torusParam a θ) / z).re ≤ ‖evalLaurent P (torusParam a θ) / z‖ :=
      Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  let F : ℂ → UnitAddTorus (Fin n) → ℂ := fun z θ ↦
    Complex.log (1 - evalLaurent P (torusParam a θ) / z)
  let F' : ℂ → UnitAddTorus (Fin n) → ℂ := fun z θ ↦
    (z - evalLaurent P (torusParam a θ))⁻¹ - z⁻¹
  have hF_cont : ∀ z ∈ Metric.ball k ε, Continuous (F z) := by
    intro z hz
    have hc_in : Continuous (fun θ : UnitAddTorus (Fin n) ↦
        1 - evalLaurent P (torusParam a θ) / z) :=
      continuous_const.sub ((continuous_evalLaurent_torusParam ha P).div_const z)
    rw [continuous_iff_continuousAt]
    intro θ
    exact ContinuousAt.comp (g := Complex.log)
      (Complex.hasDerivAt_log (hball_slit z hz θ)).continuousAt (hc_in.continuousAt (x := θ))
  have hF'_cont : Continuous (F' k) := by
    have hk_in : k ∈ Metric.ball k ε := Metric.mem_ball_self hε
    have hne : ∀ θ : UnitAddTorus (Fin n), k - evalLaurent P (torusParam a θ) ≠ 0 := fun θ ↦
      norm_pos_iff.mp (lt_of_lt_of_le hε (hball_dist k hk_in θ))
    exact ((continuous_const.sub (continuous_evalLaurent_torusParam ha P)).inv₀ hne).sub
      continuous_const
  have hderiv_int : HasDerivAt (fun z ↦ ∫ θ : UnitAddTorus (Fin n), F z θ)
      (∫ θ : UnitAddTorus (Fin n), F' k θ) k := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (s := Metric.ball k ε) (bound := fun _ ↦ ε⁻¹ + ε⁻¹) (Metric.ball_mem_nhds k hε) ?_ ?_ ?_ ?_
      (integrable_const _) ?_).2
    · filter_upwards [Metric.ball_mem_nhds k hε] with z hz
      exact (hF_cont z hz).aestronglyMeasurable
    · exact (hF_cont k (Metric.mem_ball_self hε)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact hF'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ z hz ↦ ?_
      dsimp only [F']
      have h1 : ‖(z - evalLaurent P (torusParam a θ))⁻¹‖ ≤ ε⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ hε (hball_dist z hz θ)
      have h2 : ‖z⁻¹‖ ≤ ε⁻¹ := by
        rw [norm_inv]
        have hz_ge : ε ≤ ‖z‖ := by
          have := hball_gt z hz
          rw [Metric.mem_ball, dist_eq_norm] at hz
          have htri : ‖k‖ - ‖z - k‖ ≤ ‖z‖ := by
            have := norm_sub_norm_le k z; rw [norm_sub_rev] at this; linarith
          dsimp only [ε] at hz ⊢
          linarith
        exact inv_anti₀ hε hz_ge
      calc ‖(z - evalLaurent P (torusParam a θ))⁻¹ - z⁻¹‖
          ≤ ‖(z - evalLaurent P (torusParam a θ))⁻¹‖ + ‖z⁻¹‖ := norm_sub_le _ _
        _ ≤ ε⁻¹ + ε⁻¹ := add_le_add h1 h2
    · refine Filter.Eventually.of_forall fun θ z hz ↦ ?_
      set c := evalLaurent P (torusParam a θ)
      have hz_ne : z ≠ 0 := hball_ne z hz
      have hzc_ne : z - c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε (hball_dist z hz θ))
      have hinner : HasDerivAt (fun w : ℂ ↦ 1 - c / w) (c / z ^ 2) z := by
        have h1 : HasDerivAt (fun w : ℂ ↦ c * w⁻¹) (c * -(z ^ 2)⁻¹) z :=
          (hasDerivAt_inv hz_ne).const_mul c
        have h2 := h1.const_sub (1 : ℂ)
        have hfun : (fun w : ℂ ↦ 1 - c * w⁻¹) = fun w : ℂ ↦ 1 - c / w := by
          ext w; simp [div_eq_mul_inv]
        rw [hfun] at h2
        refine h2.congr_deriv ?_
        field_simp [hz_ne]
      have hcomp := (Complex.hasDerivAt_log (hball_slit z hz θ)).comp z hinner
      refine hcomp.congr_deriv ?_
      change (1 - c / z)⁻¹ * (c / z ^ 2) = (z - c)⁻¹ - z⁻¹
      have h1cz : 1 - c / z ≠ 0 := Complex.slitPlane_ne_zero (hball_slit z hz θ)
      field_simp [hz_ne, hzc_ne, h1cz]
      ring
  have hsum : HasDerivAt
      (fun z ↦ Complex.log z + ∫ θ : UnitAddTorus (Fin n), F z θ)
      (k⁻¹ + ∫ θ : UnitAddTorus (Fin n), F' k θ) k :=
    (Complex.hasDerivAt_log hslit).add hderiv_int
  have hval : k⁻¹ + ∫ θ : UnitAddTorus (Fin n), F' k θ = periodIntegral a P k := by
    have hcont1 : Continuous (fun θ : UnitAddTorus (Fin n) ↦
        (k - evalLaurent P (torusParam a θ))⁻¹) := by
      have hk_in : k ∈ Metric.ball k ε := Metric.mem_ball_self hε
      have hne : ∀ θ, k - evalLaurent P (torusParam a θ) ≠ 0 := fun θ ↦
        norm_pos_iff.mp (lt_of_lt_of_le hε (hball_dist k hk_in θ))
      exact (continuous_const.sub (continuous_evalLaurent_torusParam ha P)).inv₀ hne
    have hint1 : Integrable (fun θ : UnitAddTorus (Fin n) ↦
        (k - evalLaurent P (torusParam a θ))⁻¹) volume :=
      hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [F']
    rw [integral_sub hint1 (integrable_const _), integral_const, probReal_univ, one_smul,
      periodIntegral_def]
    ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds k hε] with z hz
  exact mTilde_eq_log_add_integral ha P (hball_gt z hz)

/-- **Lemma 3.3** and **$n$-variable eq. (24)**: for
$|k| > \max(K_{\mathfrak{a}}, K_{\mathfrak{1}})$ with $k \in \mathbb{C} \setminus (-\infty, 0]$,
$\frac{d\tilde{\mathrm{m}}_{\mathfrak{a}}}{dk} = \frac{d\tilde{\mathrm{m}}_{\mathfrak{1}}}{dk} =
\mathcal{F}_{\mathfrak{a}}(k) = \mathcal{F}_{\mathfrak{1}}(k)$. -/
theorem deriv_mTilde_eq_standard {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) {k : ℂ}
    (hk : max (torusRadius a P) (torusRadius (fun _ ↦ 1) P) < ‖k‖)
    (hslit : k ∈ Complex.slitPlane) :
    deriv (mTilde a P) k = deriv (mTilde (fun _ ↦ 1) P) k ∧
      deriv (mTilde a P) k = periodIntegral a P k ∧
      periodIntegral a P k = periodIntegral (fun _ ↦ 1) P k := by
  have hk_a : torusRadius a P < ‖k‖ := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_1 : torusRadius (fun _ ↦ 1) P < ‖k‖ := lt_of_le_of_lt (le_max_right _ _) hk
  have hda := (hasDerivAt_mTilde_eq_periodIntegral ha P hk_a hslit).deriv
  have hd1 := (hasDerivAt_mTilde_eq_periodIntegral (fun _ ↦ zero_lt_one) P hk_1 hslit).deriv
  have heq : mTilde a P = mTilde (fun _ ↦ 1) P := funext (mTilde_eq_standard ha P)
  have hdd : deriv (mTilde a P) k = deriv (mTilde (fun _ ↦ 1) P) k := by rw [heq]
  exact ⟨hdd, hda, by rw [← hda, hdd, hd1]⟩

end Papers.arxiv_2308_04601
