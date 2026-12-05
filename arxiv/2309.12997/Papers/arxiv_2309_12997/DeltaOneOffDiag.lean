module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12997.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shared `Δ₁` Helpers and Off-Diagonal Gaussian Wasserstein Bounds

This module establishes the shared Gaussian density/CDF bounds, strip-based diagonal lower bound,
and off-diagonal `O(σ)` upper bounds for 1D Gaussian mixture Wasserstein matrices
(`arXiv:2309.12997v1`).

## Main declarations

- `Papers.arxiv_2309_12997.gmmWassersteinMatrix_homog_offDiag_nonneg`,
  `Papers.arxiv_2309_12997.gmmWassersteinMatrix_offDiag_le`,
  `Papers.arxiv_2309_12997.gmmWassersteinMatrix_homog_offDiag_le`,
  `Papers.arxiv_2309_12997.isBigO_gmmWassersteinMatrix_offDiag`,
  `Papers.arxiv_2309_12997.isBigO_gmmWassersteinMatrix_homog_offDiag_div`,
  `Papers.arxiv_2309_12997.isBigO_gmmWassersteinMatrix_offDiag_div_inhomog`: nonnegativity and
  quantitative/asymptotic `O(σ)` off-diagonal bounds for homogeneous and inhomogeneous GMMs.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`):
  - `\label{prop:Delta-1}` (L300–305, L377–415): `gmmWassersteinMatrix_homog_offDiag_nonneg`,
    `gmmWassersteinMatrix_homog_offDiag_le`.
  - `\label{thm:inW-limit}` off-diagonal decay (L517–554): `gmmWassersteinMatrix_offDiag_le`,
    `isBigO_gmmWassersteinMatrix_offDiag`, `isBigO_gmmWassersteinMatrix_offDiag_div_inhomog`.

## Formalization notes

In `arXiv:2309.12997v1` Proposition 1 (`\label{prop:Delta-1}`, L304), L396 writes `σ² M` in place
of `σ M`, propagating `σ²` instead of `σ` into eq. (304). See `## Formalization Notes` in
`Papers/arxiv_2309_12997/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

/-! ### 0. Shared Exponential-Decay and Integral Helpers -/

lemma isBigO_exp_div {f : ℝ → ℝ} {C c : ℝ} (hc : 0 < c) (k m : ℕ)
    (hf : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), |f σ| ≤ C * ((σ⁻¹) ^ k * Real.exp (-c / σ))) :
    f =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  have hu : Tendsto (fun σ : ℝ ↦ c / σ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have hlim : Tendsto (fun σ : ℝ ↦ (c⁻¹) ^ (k + m) * ((c / σ) ^ (k + m) * Real.exp (-(c / σ))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + m)).comp hu).const_mul _
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C|, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    hlim.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one), hf] with
    σ (hσ : 0 < σ) hmem hle
  have hlt := abs_lt.mpr hmem
  have hident : (c⁻¹) ^ (k + m) * ((c / σ) ^ (k + m) * Real.exp (-(c / σ))) =
      ((σ⁻¹) ^ k * Real.exp (-c / σ)) / σ ^ m := by
    rw [div_pow, inv_pow, inv_pow, neg_div]
    field_simp [hc.ne', hσ.ne']; rw [pow_add]
  rw [hident, abs_div, abs_of_pos (pow_pos hσ m), div_lt_iff₀ (pow_pos hσ m), one_mul] at hlt
  simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hσ m)] using
    (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlt.le) (abs_nonneg C))

lemma isBigO_exp_sq {f : ℝ → ℝ} {C c : ℝ} (hc : 0 < c) (k m : ℕ)
    (hf : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), |f σ| ≤ C * ((σ⁻¹) ^ k * Real.exp (-c / σ ^ 2))) :
    f =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  refine isBigO_exp_div hc k m (C := |C|) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hf] with σ ⟨hσ0, hσ1⟩ hle
  have hexp : Real.exp (-c / σ ^ 2) ≤ Real.exp (-c / σ) := by
    rw [neg_div, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hσ0)
      (by nlinarith)))
  exact (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (abs_nonneg C))

lemma integral_split_three {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Integrable f) :
    ∫ x : ℝ, f x =
      (∫ x in Set.Iic a, f x) + (∫ x in Set.Ioc a b, f x) + (∫ x in Set.Ioi b, f x) := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := b),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn, ← Set.Iic_union_Ioc_eq_Iic hab,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hf.integrableOn
      hf.integrableOn]

private lemma setIntegral_Ioc_le_mul_sub {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioc a b)) (hB : ∀ x ∈ Set.Ioc a b, f x ≤ B) :
    (∫ x in Set.Ioc a b, f x) ≤ B * (b - a) :=
  (setIntegral_mono_on hf (integrableOn_const (by simp)) measurableSet_Ioc hB).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm])

lemma abs_sub_le_of_bounds {G I tail ε₁ ε₂ S : ℝ} (hupper : G ≤ I + tail)
    (htail : 0 ≤ tail) (hI : 0 ≤ I) (hS : 0 ≤ S) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hlower : ((1 - ε₂) / (1 + ε₁)) * (I - S) ≤ G) :
    |G - I| ≤ tail + (ε₁ + ε₂) * I + S := by
  have h2 : I - (ε₁ + ε₂) * I - S ≤ ((1 - ε₂) / (1 + ε₁)) * (I - S) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + ε₁)]
    nlinarith [mul_nonneg hε₁ hI, mul_nonneg hε₂ hI, mul_nonneg hε₁ hS, mul_nonneg hε₂ hS]
  have hnn : 0 ≤ (ε₁ + ε₂) * I := mul_nonneg (by linarith) hI
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma univ_sum_eq_pair_add_sdiff {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin n) :
    (∑ k : Fin (n + 1), f k) = (f i.castSucc + f i.succ) +
      ∑ k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1))), f k := by
  have hs := Finset.sum_sdiff (f := f)
    (Finset.subset_univ ({i.castSucc, i.succ} : Finset (Fin (n + 1))))
  rw [Finset.sum_pair i.castSucc_lt_succ.ne] at hs; linarith

lemma mem_sdiff_pair_lt_or_gt {n : ℕ} {i : Fin n} {k : Fin (n + 1)}
    (hk : k ∈ Finset.univ \ ({i.castSucc, i.succ} : Finset (Fin (n + 1)))) :
    k < i.castSucc ∨ i.succ < k := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hk
  rw [Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  have h1 : k.val ≠ i.val := fun h ↦ hk.1 (Fin.ext h)
  have h2 : k.val ≠ i.val + 1 := fun h ↦ hk.2 (Fin.ext h)
  omega

lemma diag_ge_of_strip {F ρ S2 : ℝ → ℝ} {a b δ₁ δ₂ B₁ B₂ M₁ c : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ_sum : δ₁ + δ₂ < b - a) (hM₁ : 0 < M₁) (hc : 0 ≤ c)
    (hρ_pos : ∀ x, 0 < ρ x) (hS2_pos : ∀ x, 0 < S2 x) (hS2_cont : Continuous (fun x ↦ (S2 x)⁻¹))
    (hint : Integrable (fun x ↦ (F x) ^ 2 / ρ x))
    (hB₁ : ∀ x ∈ Set.Icc a (a + δ₁), (S2 x)⁻¹ ≤ B₁)
    (hB₂ : ∀ x ∈ Set.Icc (b - δ₂) b, (S2 x)⁻¹ ≤ B₂)
    (hden : ∀ x ∈ Set.Icc a b, ρ x ≤ M₁ * S2 x)
    (hnum : ∀ x ∈ Set.Icc (a + δ₁) (b - δ₂), c ≤ (F x) ^ 2) :
    (c / M₁) * ((∫ x in a..b, (S2 x)⁻¹) - δ₁ * B₁ - δ₂ * B₂) ≤ ∫ x : ℝ, (F x) ^ 2 / ρ x := by
  have hsplit : (∫ x in a..b, (S2 x)⁻¹) = (∫ x in a..(a + δ₁), (S2 x)⁻¹) +
      (∫ x in (a + δ₁)..(b - δ₂), (S2 x)⁻¹) + (∫ x in (b - δ₂)..b, (S2 x)⁻¹) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := a + δ₁) (c := b)
        (hS2_cont.intervalIntegrable _ _) (hS2_cont.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := a + δ₁) (b := b - δ₂) (c := b)
        (hS2_cont.intervalIntegrable _ _) (hS2_cont.intervalIntegrable _ _), add_assoc]
  have hs1 : (∫ x in a..(a + δ₁), (S2 x)⁻¹) ≤ δ₁ * B₁ :=
    (intervalIntegral.integral_mono_on (by linarith) (hS2_cont.intervalIntegrable _ _)
      intervalIntegrable_const hB₁).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hs2 : (∫ x in (b - δ₂)..b, (S2 x)⁻¹) ≤ δ₂ * B₂ :=
    (intervalIntegral.integral_mono_on (by linarith) (hS2_cont.intervalIntegrable _ _)
      intervalIntegrable_const hB₂).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hab_mid : a + δ₁ ≤ b - δ₂ := by linarith
  calc (c / M₁) * ((∫ x in a..b, (S2 x)⁻¹) - δ₁ * B₁ - δ₂ * B₂)
      ≤ (c / M₁) * ∫ x in (a + δ₁)..(b - δ₂), (S2 x)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc hM₁.le)
    _ = ∫ x in (a + δ₁)..(b - δ₂), (c / M₁) * (S2 x)⁻¹ :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ x in (a + δ₁)..(b - δ₂), (F x) ^ 2 / ρ x := by
        refine intervalIntegral.integral_mono_on hab_mid
          ((hS2_cont.const_mul _).intervalIntegrable _ _) hint.intervalIntegrable fun x hx ↦ ?_
        calc (c / M₁) * (S2 x)⁻¹ = c / (M₁ * S2 x) := by rw [← div_eq_mul_inv, div_div]
          _ ≤ (F x) ^ 2 / (M₁ * S2 x) :=
              div_le_div_of_nonneg_right (hnum x hx) (mul_pos hM₁ (hS2_pos x)).le
          _ ≤ (F x) ^ 2 / ρ x := div_le_div_of_nonneg_left (sq_nonneg _) (hρ_pos x)
              (hden x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    _ = ∫ x in Set.Ioc (a + δ₁) (b - δ₂), (F x) ^ 2 / ρ x := intervalIntegral.integral_of_le hab_mid
    _ ≤ ∫ x : ℝ, (F x) ^ 2 / ρ x :=
        setIntegral_le_integral hint (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (hρ_pos x).le)

lemma homog_offDiag_lt_le_of_tail {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d B : ℝ}
    (F ρ : Fin (n + 1) → ℝ → ℝ) (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    (hB : 0 ≤ B) (hρ_nn : ∀ k x, 0 ≤ ρ k x) (hρ_pos : ∀ k x, 0 < ρ k x)
    (hρ_int : ∀ k, Integrable (ρ k)) (hIic_half : ∀ k, (∫ x in Set.Iic (μ k), ρ k x) = 1 / 2)
    (hIoi_half : ∀ k, (∫ x in Set.Ioi (μ k), ρ k x) = 1 / 2)
    (hF_01 : ∀ (a : Fin n) (x : ℝ), 0 ≤ F a.castSucc x - F a.succ x ∧
      F a.castSucc x - F a.succ x ≤ 1)
    (hF_left : ∀ (a : Fin n) {x : ℝ}, x ≤ μ a.castSucc →
      F a.castSucc x - F a.succ x ≤ B * ρ a.castSucc x)
    (hF_right : ∀ (a : Fin n) {x : ℝ}, μ a.succ ≤ x →
      F a.castSucc x - F a.succ x ≤ B * ρ a.succ x)
    {i j : Fin n} (hij : i < j)
    (hint : Integrable (fun x ↦ (F i.succ x - F i.castSucc x) *
      (F j.succ x - F j.castSucc x) / mixturePDF p ρ x)) :
    (∫ x : ℝ, (F i.succ x - F i.castSucc x) * (F j.succ x - F j.castSucc x) /
        mixturePDF p ρ x) ≤ (B / Finset.univ.inf' Finset.univ_nonempty p) * ((n : ℝ) * d + B) := by
  have hsm := hμ.strictMono hd
  set pmin := Finset.univ.inf' Finset.univ_nonempty p
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hp k
  have hμ_ij : μ i.succ ≤ μ j.castSucc := hsm.monotone hij
  have hμ_ab : μ i.castSucc ≤ μ j.succ :=
    (hsm i.castSucc_lt_succ).le.trans (hμ_ij.trans (hsm j.castSucc_lt_succ).le)
  let g : ℝ → ℝ := fun x ↦
    (F i.succ x - F i.castSucc x) * (F j.succ x - F j.castSucc x) / mixturePDF p ρ x
  have hden_pos : ∀ x, 0 < mixturePDF p ρ x := fun x ↦
    mixturePDF_pos (fun k ↦ (hp k).le) (fun k ↦ hρ_nn k x) ⟨0, hp 0, hρ_pos 0 x⟩
  have hdiv_le : ∀ (k : Fin (n + 1)) (x : ℝ), ρ k x / mixturePDF p ρ x ≤ 1 / pmin := fun k x ↦ by
    rw [div_le_div_iff₀ (hden_pos x) hpmin_pos, one_mul, mixturePDF_apply]
    exact (mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ k)) (hρ_nn k x)).trans
      ((mul_comm _ _).trans_le (Finset.single_le_sum
        (fun m _ ↦ mul_nonneg (hp m).le (hρ_nn m x)) (Finset.mem_univ k)))
  have hg_eq : ∀ x, g x = (F i.castSucc x - F i.succ x) *
      (F j.castSucc x - F j.succ x) / mixturePDF p ρ x := fun x ↦ by dsimp only [g]; ring
  have hIic : (∫ x in Set.Iic (μ i.castSucc), g x) ≤ (B ^ 2 / pmin) * (1 / 2) := by
    have hm := setIntegral_mono_on hint.integrableOn
      (((hρ_int i.castSucc).const_mul (B ^ 2 / pmin)).integrableOn) measurableSet_Iic
      fun x hx ↦ by
        change g x ≤ _
        rw [hg_eq x, mul_div_assoc]
        exact (mul_le_mul (hF_left i hx)
          (div_le_div_of_nonneg_right (hF_left j (hx.trans ((hsm i.castSucc_lt_succ).le.trans
            hμ_ij))) (hden_pos x).le) (div_nonneg (hF_01 j x).1 (hden_pos x).le)
          (mul_nonneg hB (hρ_nn _ x))).trans ((by ring_nf : _ = (B ^ 2 * ρ i.castSucc x) *
            (ρ j.castSucc x / mixturePDF p ρ x)).le.trans ((mul_le_mul_of_nonneg_left
            (hdiv_le j.castSucc x) (mul_nonneg (sq_nonneg B) (hρ_nn _ x))).trans_eq (by ring)))
    rwa [integral_const_mul, hIic_half] at hm
  have hIoi : (∫ x in Set.Ioi (μ j.succ), g x) ≤ (B ^ 2 / pmin) * (1 / 2) := by
    have hm := setIntegral_mono_on hint.integrableOn
      (((hρ_int j.succ).const_mul (B ^ 2 / pmin)).integrableOn) measurableSet_Ioi
      fun x (hx : μ j.succ < x) ↦ by
        change g x ≤ _
        rw [hg_eq x, mul_comm (F i.castSucc x - _), mul_div_assoc]
        exact (mul_le_mul (hF_right j hx.le)
          (div_le_div_of_nonneg_right (hF_right i ((hμ_ij.trans (hsm j.castSucc_lt_succ).le).trans
            hx.le)) (hden_pos x).le) (div_nonneg (hF_01 i x).1 (hden_pos x).le)
          (mul_nonneg hB (hρ_nn _ x))).trans ((by ring_nf : _ = (B ^ 2 * ρ j.succ x) *
            (ρ i.succ x / mixturePDF p ρ x)).le.trans ((mul_le_mul_of_nonneg_left
            (hdiv_le i.succ x) (mul_nonneg (sq_nonneg B) (hρ_nn _ x))).trans_eq (by ring)))
    rwa [integral_const_mul, hIoi_half] at hm
  have hIoc : (∫ x in Set.Ioc (μ i.castSucc) (μ j.succ), g x) ≤ (B / pmin) * ((n : ℝ) * d) := by
    have hpt : ∀ x ∈ Set.Ioc (μ i.castSucc) (μ j.succ), g x ≤ B / pmin := fun x _ ↦ by
      rw [hg_eq x]
      rcases le_total x (μ j.castSucc) with hxj | hxj
      · rw [mul_div_assoc]
        exact (mul_le_mul (hF_01 i x).2 (div_le_div_of_nonneg_right (hF_left j hxj)
            (hden_pos x).le) (div_nonneg (hF_01 j x).1 (hden_pos x).le) zero_le_one).trans
          ((by ring_nf : _ = B * (ρ j.castSucc x / mixturePDF p ρ x)).le.trans
            ((mul_le_mul_of_nonneg_left (hdiv_le j.castSucc x) hB).trans_eq (by ring)))
      · rw [mul_comm (F i.castSucc x - _), mul_div_assoc]
        exact (mul_le_mul (hF_01 j x).2 (div_le_div_of_nonneg_right
            (hF_right i (hμ_ij.trans hxj)) (hden_pos x).le)
          (div_nonneg (hF_01 i x).1 (hden_pos x).le) zero_le_one).trans
          ((by ring_nf : _ = B * (ρ i.succ x / mixturePDF p ρ x)).le.trans
            ((mul_le_mul_of_nonneg_left (hdiv_le i.succ x) hB).trans_eq (by ring)))
    have hspan : μ j.succ - μ i.castSucc ≤ (n : ℝ) * d := by
      rw [hμ.apply_eq j.succ, hμ.apply_eq i.castSucc, Fin.val_succ, Fin.val_castSucc]
      have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr j.isLt
      nlinarith [show (0 : ℝ) ≤ (i.val : ℝ) from Nat.cast_nonneg _]
    exact (setIntegral_Ioc_le_mul_sub hμ_ab hint.integrableOn hpt).trans
      (mul_le_mul_of_nonneg_left hspan (div_nonneg hB hpmin_pos.le))
  rw [integral_split_three hμ_ab hint]
  dsimp only [g] at hIic hIoi hIoc
  exact (add_le_add (add_le_add hIic hIoc) hIoi).trans_eq (by ring)

/-! ### 1. Gaussian Component Helpers and Off-Diagonal Bounds -/

lemma gaussianCompPDF_nonneg (μ₀ σ₀ x : ℝ) : 0 ≤ gaussianCompPDF μ₀ σ₀ x := by
  rw [gaussianCompPDF_apply]; exact gaussianPDFReal_nonneg _ _ _

lemma gaussianCompPDF_pos {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) (x : ℝ) :
    0 < gaussianCompPDF μ₀ σ₀ x := by
  rw [gaussianCompPDF_apply]
  exact gaussianPDFReal_pos _ _ _ (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne'))

lemma integrable_gaussianCompPDF (μ₀ σ₀ : ℝ) : Integrable (gaussianCompPDF μ₀ σ₀) := by
  rw [funext (gaussianCompPDF_apply μ₀ σ₀)]; exact integrable_gaussianPDFReal _ _

lemma integral_gaussianCompPDF {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∫ x : ℝ, gaussianCompPDF μ₀ σ₀ x = 1 := by
  simp_rw [gaussianCompPDF_apply]
  exact integral_gaussianPDFReal_eq_one _ (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne'))

lemma integral_Ioi_gaussianCompPDF {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∫ x in Set.Ioi μ₀, gaussianCompPDF μ₀ σ₀ x = 1 / 2 := by
  let v : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  simp_rw [gaussianCompPDF_apply, show (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ : ℝ≥0) = v from rfl]
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf μ₀ hv μ₀, sub_self, zero_div,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

lemma integral_Iic_gaussianCompPDF {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∫ x in Set.Iic μ₀, gaussianCompPDF μ₀ σ₀ x = 1 / 2 := by
  have hu := setIntegral_union (Set.Iic_disjoint_Ioi (a := μ₀) le_rfl) measurableSet_Ioi
    (integrable_gaussianCompPDF μ₀ σ₀).integrableOn
    (integrable_gaussianCompPDF μ₀ σ₀).integrableOn
  rw [Set.Iic_union_Ioi, setIntegral_univ, integral_gaussianCompPDF hσ,
    integral_Ioi_gaussianCompPDF hσ] at hu
  linarith

lemma gaussianCompPDF_eq {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) (x : ℝ) :
    gaussianCompPDF μ₀ σ₀ x =
      (Real.sqrt (2 * Real.pi) * σ₀)⁻¹ * Real.exp (-(x - μ₀) ^ 2 / (2 * σ₀ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  rw [gaussianCompPDF_apply, show (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ : ℝ≥0) = v from rfl,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ₀ v x,
    show √(v : ℝ) = σ₀ from Real.sqrt_sq hσ.le, TauCeti.Probability.gaussianPDFReal_zero_one,
    show -(((x - μ₀) / σ₀) ^ 2 / 2) = -(x - μ₀) ^ 2 / (2 * σ₀ ^ 2) by ring, mul_inv]; ring

lemma continuous_gaussianCompPDF_of_pos {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) :
    Continuous (gaussianCompPDF μ₀ σ₀) := by rw [funext (gaussianCompPDF_eq hσ)]; fun_prop

lemma gaussianCompCDF_eq_zero_one {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀) (x : ℝ) :
    gaussianCompCDF μ₀ σ₀ x = cdf (gaussianReal 0 1) ((x - μ₀) / σ₀) := by
  let v : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  rw [gaussianCompCDF_apply, show (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ : ℝ≥0) = v from rfl,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₀ hv x,
    show √(v : ℝ) = σ₀ from Real.sqrt_sq hσ.le]

lemma gaussianCompCDF_mem_Icc (μ₀ σ₀ x : ℝ) :
    gaussianCompCDF μ₀ σ₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gaussianCompCDF_apply]; exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

lemma gaussianCompCDF_le_of_le {μ₁ μ₂ σ₀ : ℝ} (hμ : μ₁ ≤ μ₂) (hσ : 0 < σ₀) (x : ℝ) :
    gaussianCompCDF μ₂ σ₀ x ≤ gaussianCompCDF μ₁ σ₀ x := by
  rw [gaussianCompCDF_eq_zero_one hσ, gaussianCompCDF_eq_zero_one hσ]
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    (div_le_div_of_nonneg_right (by linarith) hσ.le)

lemma abs_gmmThetaTangentCDF_le_one {n : ℕ} (μ σ : Fin (n + 1) → ℝ) (a : Fin n) (x : ℝ) :
    |gmmThetaTangentCDF μ σ a x| ≤ 1 := by
  rw [gmmThetaTangentCDF_apply]
  have h1 := gaussianCompCDF_mem_Icc (μ a.succ) (σ a.succ) x
  have h2 := gaussianCompCDF_mem_Icc (μ a.castSucc) (σ a.castSucc) x
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

lemma inv_twoComp_gaussian_le {p₁ p₂ μ₁ μ₂ σ₁ σ₂ x p₀ c : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (h : (p₀ ≤ p₁ ∧ (x - μ₁) ^ 2 / (2 * σ₁ ^ 2) ≤ c) ∨
      (p₀ ≤ p₂ ∧ (x - μ₂) ^ 2 / (2 * σ₂ ^ 2) ≤ c)) :
    (p₁ * gaussianCompPDF μ₁ σ₁ x + p₂ * gaussianCompPDF μ₂ σ₂ x)⁻¹ ≤
      (Real.sqrt (2 * Real.pi) * max σ₁ σ₂ / p₀) * Real.exp c := by
  have hside : ∀ {pa pb μa μb σa σb : ℝ}, 0 < pa → 0 ≤ pb → 0 < σa → σa ≤ max σ₁ σ₂ →
      p₀ ≤ pa → (x - μa) ^ 2 / (2 * σa ^ 2) ≤ c →
      (pa * gaussianCompPDF μa σa x + pb * gaussianCompPDF μb σb x)⁻¹ ≤
        (Real.sqrt (2 * Real.pi) * max σ₁ σ₂ / p₀) * Real.exp c := by
    intro pa pb μa μb σa σb hpa hpb hσa hσm hpa0 hxc
    have hexp : Real.exp (-c) ≤ Real.exp (-(x - μa) ^ 2 / (2 * σa ^ 2)) := by
      rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hxc)
    have hfrac : p₀ / (Real.sqrt (2 * Real.pi) * max σ₁ σ₂) ≤
        pa / (Real.sqrt (2 * Real.pi) * σa) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hpa0 (mul_le_mul_of_nonneg_left hσm (by positivity)) (by positivity) hpa.le
    have hlow : (p₀ / (Real.sqrt (2 * Real.pi) * max σ₁ σ₂)) * Real.exp (-c) ≤
        pa * gaussianCompPDF μa σa x + pb * gaussianCompPDF μb σb x :=
      (mul_le_mul hfrac hexp (Real.exp_pos _).le (by positivity)).trans
        ((by rw [gaussianCompPDF_eq hσa]; ring : _ = pa * gaussianCompPDF μa σa x).le.trans
          (le_add_of_nonneg_right (mul_nonneg hpb (gaussianCompPDF_nonneg _ _ _))))
    exact (inv_anti₀ (by positivity) hlow).trans_eq
      (by rw [mul_inv, inv_div, ← Real.exp_neg, neg_neg])
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hside hp₁ hp₂.le hσ₁ (le_max_left _ _) h1 h2
  · rw [add_comm]; exact hside hp₂ hp₁.le hσ₂ (le_max_right _ _) h1 h2

/-- Nonnegativity of entries of `gmmWassersteinMatrix` on a homogeneous GMM (`prop:Delta-1`). -/
theorem gmmWassersteinMatrix_homog_offDiag_nonneg {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hσ : 0 < σ) (i j : Fin n) :
    0 ≤ gmmWassersteinMatrix p μ (fun _ ↦ σ) i j := by
  have hsm := hμ.strictMono hd
  rw [gmmWassersteinMatrix_apply]
  refine integral_nonneg fun x ↦ div_nonneg (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
    (gmmPDF_nonneg μ (fun _ ↦ σ) (fun k ↦ (hp k).le) x)
  · rw [gmmThetaTangentCDF_apply, sub_nonpos]
    exact gaussianCompCDF_le_of_le (hsm i.castSucc_lt_succ).le hσ x
  · rw [gmmThetaTangentCDF_apply, sub_nonpos]
    exact gaussianCompCDF_le_of_le (hsm j.castSucc_lt_succ).le hσ x

private lemma abs_gmmWassersteinMatrix_lt_le {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) {i j : Fin n} (hij : i < j) :
    |gmmWassersteinMatrix p μ σ i j| ≤
      (2 * Finset.univ.sup' Finset.univ_nonempty σ * gaussianTailDensityConst /
          Finset.univ.inf' Finset.univ_nonempty p) *
        ((μ (Fin.last n) - μ 0) +
          4 * Finset.univ.sup' Finset.univ_nonempty σ * gaussianTailDensityConst) := by
  set σmax := Finset.univ.sup' Finset.univ_nonempty σ
  set pmin := Finset.univ.inf' Finset.univ_nonempty p
  set M := gaussianTailDensityConst
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hp k
  have hσmax_pos : 0 < σmax := (hσ 0).trans_le (Finset.le_sup' σ (Finset.mem_univ 0))
  have hM_pos : 0 < M := gaussianTailDensityConst_pos
  have hμ_ij : μ i.succ ≤ μ j.castSucc := hμ.monotone hij
  have hμ_ab : μ i.castSucc ≤ μ j.succ :=
    (hμ i.castSucc_lt_succ).le.trans (hμ_ij.trans (hμ j.castSucc_lt_succ).le)
  let g : ℝ → ℝ := fun x ↦
    |gmmThetaTangentCDF μ σ i x * gmmThetaTangentCDF μ σ j x / gmmPDF p μ σ x|
  have hg_int : Integrable g := (integrable_gmmWassersteinMatrix_entry hp hσ i j).abs
  have hpdf_div_le : ∀ (k : Fin (n + 1)) (x : ℝ),
      gaussianCompPDF (μ k) (σ k) x / gmmPDF p μ σ x ≤ 1 / pmin := fun k x ↦ by
    rw [div_le_div_iff₀ (gmmPDF_pos hp (fun m ↦ (hσ m).ne') x) hpmin_pos, one_mul]
    exact (mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ k))
      (gaussianCompPDF_nonneg _ _ _)).trans
      ((mul_comm _ _).trans_le (mul_gaussianCompPDF_le_gmmPDF μ σ (fun m ↦ (hp m).le) k x))
  have hcdf_tail : ∀ (a : Fin n) {x : ℝ}, (x ≤ μ a.castSucc ∨ μ a.succ ≤ x) →
      |gmmThetaTangentCDF μ σ a x| ≤ σmax * M * (gaussianCompPDF (μ a.castSucc) (σ a.castSucc) x +
        gaussianCompPDF (μ a.succ) (σ a.succ) x) := fun a {x} hx ↦ by
    have hσ1 : σ a.castSucc ≤ σmax := Finset.le_sup' σ (Finset.mem_univ _)
    have hσ2 : σ a.succ ≤ σmax := Finset.le_sup' σ (Finset.mem_univ _)
    have hc1 := gaussianCompCDF_mem_Icc (μ a.castSucc) (σ a.castSucc) x
    have hc2 := gaussianCompCDF_mem_Icc (μ a.succ) (σ a.succ) x
    rcases hx with hxl | hxr
    · have h1 := (cdf_gaussianReal_le_mul_pdf (hσ a.castSucc) hxl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ1 hM_pos.le)
          (gaussianPDFReal_nonneg _ _ _))
      have h2 := (cdf_gaussianReal_le_mul_pdf (hσ a.succ) (hxl.trans
        (hμ a.castSucc_lt_succ).le)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hσ2 hM_pos.le) (gaussianPDFReal_nonneg _ _ _))
      rw [gmmThetaTangentCDF_apply]
      change |gaussianCompCDF (μ a.succ) (σ a.succ) x -
          gaussianCompCDF (μ a.castSucc) (σ a.castSucc) x| ≤ _
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hc2.1, abs_of_nonneg hc1.1]
        simp only [gaussianCompCDF_apply, gaussianCompPDF_apply] at *; linarith)
    · have h1 := (one_sub_cdf_gaussianReal_le_mul_pdf (hσ a.castSucc)
        ((hμ a.castSucc_lt_succ).le.trans hxr)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hσ1 hM_pos.le) (gaussianPDFReal_nonneg _ _ _))
      have h2 := (one_sub_cdf_gaussianReal_le_mul_pdf (hσ a.succ) hxr).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ2 hM_pos.le)
          (gaussianPDFReal_nonneg _ _ _))
      rw [gmmThetaTangentCDF_apply]
      rw [show gaussianCompCDF (μ a.succ) (σ a.succ) x -
          gaussianCompCDF (μ a.castSucc) (σ a.castSucc) x =
        (1 - gaussianCompCDF (μ a.castSucc) (σ a.castSucc) x) -
          (1 - gaussianCompCDF (μ a.succ) (σ a.succ) x) by ring]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hc1.2), abs_of_nonneg (sub_nonneg.mpr hc2.2)]
        simp only [gaussianCompCDF_apply, gaussianCompPDF_apply] at *; linarith)
  have hratio : ∀ (a : Fin n) {x : ℝ}, (x ≤ μ a.castSucc ∨ μ a.succ ≤ x) →
      |gmmThetaTangentCDF μ σ a x| / gmmPDF p μ σ x ≤ 2 * σmax * M / pmin := fun a {x} hx ↦
    (div_le_div_of_nonneg_right (hcdf_tail a hx) (gmmPDF_pos hp (fun m ↦ (hσ m).ne') x).le).trans
      ((by ring_nf : _ = σmax * M * (gaussianCompPDF (μ a.castSucc) (σ a.castSucc) x /
          gmmPDF p μ σ x + gaussianCompPDF (μ a.succ) (σ a.succ) x / gmmPDF p μ σ x)).le.trans
        ((mul_le_mul_of_nonneg_left
          (add_le_add (hpdf_div_le a.castSucc x) (hpdf_div_le a.succ x))
          (by positivity)).trans_eq (by ring)))
  have htail_int : ∀ (a : Fin n) {s : Set ℝ}, MeasurableSet s →
      (∀ x ∈ s, g x ≤ (2 * σmax ^ 2 * M ^ 2 / pmin) *
        (gaussianCompPDF (μ a.castSucc) (σ a.castSucc) x +
          gaussianCompPDF (μ a.succ) (σ a.succ) x)) →
      (∫ x in s, g x) ≤ 4 * σmax ^ 2 * M ^ 2 / pmin := fun a {s} hs hpt ↦ by
    let dom : ℝ → ℝ := fun x ↦ (2 * σmax ^ 2 * M ^ 2 / pmin) *
      (gaussianCompPDF (μ a.castSucc) (σ a.castSucc) x + gaussianCompPDF (μ a.succ) (σ a.succ) x)
    have hdom_int : Integrable dom :=
      ((integrable_gaussianCompPDF _ _).add (integrable_gaussianCompPDF _ _)).const_mul _
    exact (setIntegral_mono_on hg_int.integrableOn hdom_int.integrableOn hs hpt).trans
      ((setIntegral_le_integral hdom_int (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
        (add_nonneg (gaussianCompPDF_nonneg _ _ _) (gaussianCompPDF_nonneg _ _ _)))).trans_eq
        (by dsimp only [dom]; rw [integral_const_mul,
          integral_add (integrable_gaussianCompPDF _ _) (integrable_gaussianCompPDF _ _),
          integral_gaussianCompPDF (hσ a.castSucc), integral_gaussianCompPDF (hσ a.succ)]; ring))
  have hIic : (∫ x in Set.Iic (μ i.castSucc), g x) ≤ 4 * σmax ^ 2 * M ^ 2 / pmin :=
    htail_int i measurableSet_Iic fun x (hx : x ≤ μ i.castSucc) ↦ by
      have hden_pos : 0 < gmmPDF p μ σ x := gmmPDF_pos hp (fun m ↦ (hσ m).ne') x
      dsimp only [g]; rw [abs_div, abs_mul, abs_of_pos hden_pos, mul_div_assoc]
      exact (mul_le_mul (hcdf_tail i (Or.inl hx))
        (hratio j (Or.inl (hx.trans ((hμ i.castSucc_lt_succ).le.trans hμ_ij))))
        (div_nonneg (abs_nonneg _) hden_pos.le) (mul_nonneg (by positivity) (add_nonneg
          (gaussianCompPDF_nonneg _ _ _) (gaussianCompPDF_nonneg _ _ _)))).trans_eq (by ring)
  have hIoi : (∫ x in Set.Ioi (μ j.succ), g x) ≤ 4 * σmax ^ 2 * M ^ 2 / pmin :=
    htail_int j measurableSet_Ioi fun x (hx : μ j.succ < x) ↦ by
      have hden_pos : 0 < gmmPDF p μ σ x := gmmPDF_pos hp (fun m ↦ (hσ m).ne') x
      dsimp only [g]
      rw [abs_div, abs_mul, abs_of_pos hden_pos, mul_comm |gmmThetaTangentCDF μ σ i x|,
        mul_div_assoc]
      exact (mul_le_mul (hcdf_tail j (Or.inr hx.le))
        (hratio i (Or.inr ((hμ_ij.trans (hμ j.castSucc_lt_succ).le).trans hx.le)))
        (div_nonneg (abs_nonneg _) hden_pos.le) (mul_nonneg (by positivity) (add_nonneg
          (gaussianCompPDF_nonneg _ _ _) (gaussianCompPDF_nonneg _ _ _)))).trans_eq (by ring)
  have hIoc : (∫ x in Set.Ioc (μ i.castSucc) (μ j.succ), g x) ≤
      (2 * σmax * M / pmin) * (μ (Fin.last n) - μ 0) := by
    have hpt : ∀ x ∈ Set.Ioc (μ i.castSucc) (μ j.succ), g x ≤ 2 * σmax * M / pmin := fun x _ ↦ by
      have hden_pos : 0 < gmmPDF p μ σ x := gmmPDF_pos hp (fun m ↦ (hσ m).ne') x
      have h01 := abs_gmmThetaTangentCDF_le_one μ σ
      dsimp only [g]; rw [abs_div, abs_mul, abs_of_pos hden_pos]
      rcases le_total x (μ j.castSucc) with hxj | hxj
      · rw [mul_div_assoc]
        simpa only [one_mul] using mul_le_mul (h01 i x) (hratio j (Or.inl hxj))
          (div_nonneg (abs_nonneg _) hden_pos.le) zero_le_one
      · rw [mul_comm |gmmThetaTangentCDF μ σ i x|, mul_div_assoc]
        simpa only [one_mul] using mul_le_mul (h01 j x) (hratio i (Or.inr (hμ_ij.trans hxj)))
          (div_nonneg (abs_nonneg _) hden_pos.le) zero_le_one
    exact (setIntegral_Ioc_le_mul_sub hμ_ab hg_int.integrableOn hpt).trans
      (mul_le_mul_of_nonneg_left
        (by linarith [hμ.monotone (Fin.zero_le i.castSucc), hμ.monotone (Fin.le_last j.succ)])
        (by positivity))
  calc |gmmWassersteinMatrix p μ σ i j|
      ≤ ∫ x : ℝ, g x := by rw [gmmWassersteinMatrix_apply]; exact abs_integral_le_integral_abs
    _ = (∫ x in Set.Iic (μ i.castSucc), g x) + (∫ x in Set.Ioc (μ i.castSucc) (μ j.succ), g x) +
          (∫ x in Set.Ioi (μ j.succ), g x) := integral_split_three hμ_ab hg_int
    _ ≤ (2 * σmax * M / pmin) * ((μ (Fin.last n) - μ 0) + 4 * σmax * M) :=
        (add_le_add (add_le_add hIic hIoc) hIoi).trans_eq (by ring)

/-- Quantitative off-diagonal bound for a general 1D Gaussian mixture model. -/
theorem gmmWassersteinMatrix_offDiag_le {n : ℕ} {p μ σ : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (hσ : ∀ k, 0 < σ k) {i j : Fin n} (hij : i ≠ j) :
    |gmmWassersteinMatrix p μ σ i j| ≤
      (2 * Finset.univ.sup' Finset.univ_nonempty σ * gaussianTailDensityConst /
          Finset.univ.inf' Finset.univ_nonempty p) *
        ((μ (Fin.last n) - μ 0) +
          4 * Finset.univ.sup' Finset.univ_nonempty σ * gaussianTailDensityConst) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact abs_gmmWassersteinMatrix_lt_le hμ hp hσ hlt
  · have hsymm : gmmWassersteinMatrix p μ σ i j = gmmWassersteinMatrix p μ σ j i := by
      simpa only [Matrix.transpose_apply] using
        congrArg (fun M ↦ M j i) (isSymm_gmmWassersteinMatrix p μ σ)
    rw [hsymm]; exact abs_gmmWassersteinMatrix_lt_le hμ hp hσ hgt

/-- Repaired Proposition 1 (`prop:Delta-1`) quantitative `O(σ)` upper bound on off-diagonal entries
of `gmmWassersteinMatrix` in the homogeneous case. -/
theorem gmmWassersteinMatrix_homog_offDiag_le {n : ℕ} {p μ : Fin (n + 1) → ℝ} {d σ : ℝ}
    (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hσ : 0 < σ)
    {i j : Fin n} (hij : i ≠ j) :
    gmmWassersteinMatrix p μ (fun _ ↦ σ) i j ≤
      (σ * gaussianTailDensityConst / Finset.univ.inf' Finset.univ_nonempty p) *
        ((n : ℝ) * d + σ * gaussianTailDensityConst) := by
  have hF01 : ∀ (m : Fin n) (x : ℝ),
      0 ≤ gaussianCompCDF (μ m.castSucc) σ x - gaussianCompCDF (μ m.succ) σ x ∧
        gaussianCompCDF (μ m.castSucc) σ x - gaussianCompCDF (μ m.succ) σ x ≤ 1 := fun m x ↦ by
    have h1 := gaussianCompCDF_mem_Icc (μ m.succ) σ x
    have h2 := gaussianCompCDF_mem_Icc (μ m.castSucc) σ x
    exact ⟨sub_nonneg.mpr (gaussianCompCDF_le_of_le ((hμ.strictMono hd) m.castSucc_lt_succ).le
      hσ x), by linarith [h1.1, h2.2]⟩
  have hlt_case : ∀ {a b : Fin n}, a < b → gmmWassersteinMatrix p μ (fun _ ↦ σ) a b ≤
      (σ * gaussianTailDensityConst / Finset.univ.inf' Finset.univ_nonempty p) *
        ((n : ℝ) * d + σ * gaussianTailDensityConst) := fun {a b} hab ↦ by
    rw [gmmWassersteinMatrix_apply]; simp_rw [gmmThetaTangentCDF_apply, gmmPDF_def]
    exact homog_offDiag_lt_le_of_tail (fun k x ↦ gaussianCompCDF (μ k) σ x)
      (fun k x ↦ gaussianCompPDF (μ k) σ x) hμ hd hp
      (mul_nonneg hσ.le gaussianTailDensityConst_pos.le)
      (fun k x ↦ gaussianCompPDF_nonneg _ _ _) (fun k x ↦ gaussianCompPDF_pos hσ x)
      (fun _ ↦ integrable_gaussianCompPDF _ _) (fun _ ↦ integral_Iic_gaussianCompPDF hσ)
      (fun _ ↦ integral_Ioi_gaussianCompPDF hσ) hF01
      (fun m {x} hx ↦ by
        simp only [gaussianCompCDF_apply, gaussianCompPDF_apply]
        linarith [cdf_nonneg (gaussianReal (μ m.succ) ⟨σ ^ 2, sq_nonneg σ⟩) x,
          cdf_gaussianReal_le_mul_pdf hσ hx])
      (fun m {x} hx ↦ by
        simp only [gaussianCompCDF_apply, gaussianCompPDF_apply]
        linarith [cdf_le_one (gaussianReal (μ m.castSucc) ⟨σ ^ 2, sq_nonneg σ⟩) x,
          one_sub_cdf_gaussianReal_le_mul_pdf hσ hx]) hab
      (by simpa only [gmmThetaTangentCDF_apply, gmmPDF_def] using
        integrable_gmmWassersteinMatrix_entry hp (fun _ ↦ hσ) a b)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_case hlt
  · have hsymm : gmmWassersteinMatrix p μ (fun _ ↦ σ) i j =
        gmmWassersteinMatrix p μ (fun _ ↦ σ) j i := by
      simpa only [Matrix.transpose_apply] using
        congrArg (fun M ↦ M j i) (isSymm_gmmWassersteinMatrix p μ (fun _ ↦ σ))
    rw [hsymm]; exact hlt_case hgt

/-- Off-diagonal entries of `gmmWassersteinMatrix` with scales `s k * σ` are `O(σ)` as `σ → 0⁺`. -/
theorem isBigO_gmmWassersteinMatrix_offDiag {n : ℕ} {p μ s : Fin (n + 1) → ℝ}
    (hμ : StrictMono μ) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k) {i j : Fin n} (hij : i ≠ j) :
    (fun σ ↦ gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i j) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun σ ↦ σ) := by
  set smax := Finset.univ.sup' Finset.univ_nonempty s
  set pmin := Finset.univ.inf' Finset.univ_nonempty p
  set M := gaussianTailDensityConst
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hp k
  have hsmax_pos : 0 < smax := (hs 0).trans_le (Finset.le_sup' s (Finset.mem_univ 0))
  have hM_pos : 0 < M := gaussianTailDensityConst_pos
  have hspan_nn : 0 ≤ μ (Fin.last n) - μ 0 := sub_nonneg.mpr (hμ.monotone (Fin.zero_le _))
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * smax * M / pmin) * ((μ (Fin.last n) - μ 0) + 4 * smax * M), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ ⟨hσ0, hσ1⟩
  set σsup := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ s k * σ)
  have hσsup_nn : 0 ≤ σsup :=
    (mul_pos (hs 0) hσ0).le.trans (Finset.le_sup' (fun k ↦ s k * σ) (Finset.mem_univ 0))
  have hsup_le : σsup ≤ smax * σ := Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' s (Finset.mem_univ k)) hσ0.le
  have h1 : 2 * σsup * M / pmin ≤ (2 * smax * M / pmin) * σ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsup_le zero_le_two) hM_pos.le) hpmin_pos.le).trans_eq (by ring)
  have h2 : (μ (Fin.last n) - μ 0) + 4 * σsup * M ≤ (μ (Fin.last n) - μ 0) + 4 * smax * M := by
    have : σsup ≤ smax := hsup_le.trans (by nlinarith)
    nlinarith
  have hprod := (gmmWassersteinMatrix_offDiag_le hμ hp (fun k ↦ mul_pos (hs k) hσ0) hij).trans
    (mul_le_mul h1 h2 (add_nonneg hspan_nn (mul_nonneg (mul_nonneg (by positivity) hσsup_nn)
      hM_pos.le)) (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hsmax_pos.le)
      hM_pos.le) hpmin_pos.le) hσ0.le))
  simpa only [Real.norm_eq_abs, abs_of_pos hσ0,
    show (2 * smax * M / pmin) * σ * ((μ (Fin.last n) - μ 0) + 4 * smax * M) =
      (2 * smax * M / pmin) * ((μ (Fin.last n) - μ 0) + 4 * smax * M) * σ by ring] using hprod

private lemma isBigO_offDiag_div_exp_sq {f : ℝ → ℝ} {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hf : f =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ)) (d : ℝ) (hd : 0 < d) (m : ℕ) :
    (fun σ ↦ f σ / (A * (σ ^ 3 / d) * Real.exp (c / σ ^ 2))) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun σ ↦ σ ^ m) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hf
  refine isBigO_exp_sq hc 2 m (C := |C| * d / A) ?_
  filter_upwards [self_mem_nhdsWithin, hC] with σ (hσ : 0 < σ) hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ] at hle
  have hK : 0 < A * (σ ^ 3 / d) * Real.exp (c / σ ^ 2) := by positivity
  rw [abs_div, abs_of_pos hK]
  calc |f σ| / (A * (σ ^ 3 / d) * Real.exp (c / σ ^ 2))
      ≤ (|C| * σ) / (A * (σ ^ 3 / d) * Real.exp (c / σ ^ 2)) := div_le_div_of_nonneg_right
          (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hσ.le)) hK.le
    _ = (|C| * d / A) * ((σ⁻¹) ^ 2 * Real.exp (-c / σ ^ 2)) := by
        rw [neg_div, Real.exp_neg]; field_simp [hA.ne', hd.ne', hσ.ne']

/-- Rescaled off-diagonal entries of `gmmWassersteinMatrix` divided by `homogScalingFactor d σ`
decay as `O(σ ^ m)` for every `m : ℕ`. -/
theorem isBigO_gmmWassersteinMatrix_homog_offDiag_div {n : ℕ} {p μ : Fin (n + 1) → ℝ}
    {d : ℝ} (hμ : IsHomogeneousMeans μ d) (hd : 0 < d) (hp : ∀ k, 0 < p k)
    {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    (fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) i j / homogScalingFactor d σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  have hbig := isBigO_gmmWassersteinMatrix_offDiag (s := fun _ ↦ 1) (hμ.strictMono hd) hp
    (fun _ ↦ zero_lt_one) hij
  simp only [one_mul] at hbig
  simpa only [homogScalingFactor_apply,
    show ∀ σ : ℝ, d ^ 2 / (8 * σ ^ 2) = (d ^ 2 / 8) / σ ^ 2 from fun _ ↦ by ring]
    using isBigO_offDiag_div_exp_sq (by positivity : 0 < Real.sqrt (2 * Real.pi ^ 3))
      (by positivity : 0 < d ^ 2 / 8) hbig d hd m

/-- Rescaled off-diagonal entries of `gmmWassersteinMatrix` divided by `inhomogScalingFactor d σ`
decay as `O(σ ^ m)` for every `m : ℕ`. -/
theorem isBigO_gmmWassersteinMatrix_offDiag_div_inhomog {n : ℕ} {p μ s : Fin (n + 1) → ℝ}
    {d : ℝ} (hμ : StrictMono μ) (hd : 0 < d) (hp : ∀ k, 0 < p k) (hs : ∀ k, 0 < s k)
    {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    (fun σ ↦ gmmWassersteinMatrix p μ (fun k ↦ s k * σ) i j / inhomogScalingFactor d σ)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ m) := by
  simpa only [inhomogScalingFactor_apply,
    show ∀ σ : ℝ, (d / σ) ^ 2 / 2 = (d ^ 2 / 2) / σ ^ 2 from fun _ ↦ by ring] using
    isBigO_offDiag_div_exp_sq (by positivity : 0 < Real.sqrt (2 * Real.pi))
      (by positivity : 0 < d ^ 2 / 2)
      (isBigO_gmmWassersteinMatrix_offDiag hμ hp hs hij) d hd m

end Papers.arxiv_2309_12997

end
