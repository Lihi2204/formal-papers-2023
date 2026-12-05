module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.SolidFixedPoint

/-!
# Counterexamples to Statement Discrepancies in Section 3 (Solid Phase)

Explicit non-degenerate counterexamples on genuine real-analytic and function-space carriers
(`ℝ → ℝ` and `StefanJoule.solidSpace ξ`) satisfying all standing thermal and physical assumptions
for the compiled-source statement and proof discrepancies in Section 3 (solid-phase decay,
auxiliary bounds, and contraction modulus) of Julieta Bollati, Adriana C. Briozzo, Stanislav N.
Kharin, and Targyn A. Nauryz, *Mathematical model of thermal phenomena of closure electrical
contact with Joule heat source and nonlinear thermal coefficients* (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 430–805).
Liquid-phase and interface counterexamples appear in `Papers.arxiv_2311_03165.Errata`.

## Main declarations

* **Printed source formula**: `StefanJoule.epsilon2Printed`, `StefanJoule.epsilon2Printed_def`.
* **Solid-phase counterexamples**: `StefanJoule.eq53_forces_nonpos`, `StefanJoule.eq53_forces_zero`,
  `StefanJoule.eq55_forces_const`, `StefanJoule.proof_line708_counterexample`,
  `StefanJoule.epsilon2_th2_counterexample`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\eqref{53}`, `\eqref{55}`, and line 708 in `\label{lem3}`(2) (lines 435, 442, 708):
  `StefanJoule.eq53_forces_nonpos`, `StefanJoule.eq53_forces_zero`,
  `StefanJoule.eq55_forces_const`, `StefanJoule.proof_line708_counterexample`.
* `\eqref{epsilon2}`, `\eqref{condepsilon2}`, and `\label{th2}` (lines 780–798):
  `StefanJoule.epsilon2Printed`, `StefanJoule.epsilon2_th2_counterexample`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Printed solid-phase modulus -/

/-- Printed solid-phase contraction modulus $\varepsilon_2(\alpha_0, z)$ omitting the Lipschitz
factor `L_M * Ntilde₂ + N_M * Ltilde₂` from the `gaussianRatio` numerator term. -/
def epsilon2Printed (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ) : ℝ :=
  2 * tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ +
    (2 * L_M * (gaussianRatio (a * z * √(N_m / L_M)) * (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) +
      Ltilde₂)) / (L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m)))) *
      (1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2))

/-- Defining formula for `StefanJoule.epsilon2Printed`. -/
theorem epsilon2Printed_def (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ) :
    epsilon2Printed a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z =
      2 * tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ +
        (2 * L_M * (gaussianRatio (a * z * √(N_m / L_M)) * (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) +
          Ltilde₂)) / (L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m)))) *
          (1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2)) := rfl

/-! ### Private solid-space witnesses and integral estimates -/

private lemma max_min_affine_lip {lo hi slope offset : ℝ} (hlo : lo ≤ hi) (hs : 0 ≤ slope) :
    (∀ x, lo ≤ max lo (min hi (1 + slope * (x + offset))) ∧
      max lo (min hi (1 + slope * (x + offset))) ≤ hi) ∧
    (∀ x y, |max lo (min hi (1 + slope * (x + offset))) -
        max lo (min hi (1 + slope * (y + offset)))| ≤ slope * |x - y|) := by
  have hmax : ∀ c a b : ℝ, |max c a - max c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_right hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := fun c a b ↦ by
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]
    · rw [min_eq_right ha, min_eq_right hb]
  refine ⟨fun _ ↦ ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩, fun x y ↦ ?_⟩
  refine (hmax _ _ _).trans ((hmin _ _ _).trans_eq ?_)
  rw [show (1 + slope * (x + offset)) - (1 + slope * (y + offset)) = slope * (x - y) by ring,
    abs_mul, abs_of_nonneg hs]

private noncomputable def bumpSolid (ξ s y : ℝ) (hξs : ξ < s) : solidSpace ξ :=
  let w₀ := solidExt ξ (solidWitness ξ) s
  let bump : ℝ → ℝ := fun η ↦ max 0 (1 - |η - s| / (s - ξ))
  let f : Set.Ici ξ → ℝ := fun η ↦ (solidWitness ξ).1 η + (y - w₀) * bump η.1
  have hgap : 0 < s - ξ := sub_pos.mpr hξs
  have hbump0 : ∀ η, 0 ≤ bump η := fun _ ↦ le_max_left _ _
  have hbump1 : ∀ η, bump η ≤ 1 := fun η ↦
    max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hgap.le))
  have hw_bd : ∀ a b : Set.Ici ξ, dist ((solidWitness ξ).1 a) ((solidWitness ξ).1 b) ≤ 1 :=
    fun a b ↦ by
      change |Real.exp (-(a.1 - ξ)) - 1 - (Real.exp (-(b.1 - ξ)) - 1)| ≤ 1
      have ha0 := Real.exp_pos (-(a.1 - ξ)); have hb0 := Real.exp_pos (-(b.1 - ξ))
      have ha1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr a.2))
      have hb1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr b.2))
      rw [abs_le]; constructor <;> linarith
  have hf_cont : Continuous f := (solidWitness ξ).1.continuous.add (continuous_const.mul
    (continuous_const.max (continuous_const.sub ((continuous_abs.comp
      (continuous_subtype_val.sub continuous_const)).div_const (s - ξ)))))
  have hf_bd : ∀ a b : Set.Ici ξ, dist (f a) (f b) ≤ 1 + 2 * |y - w₀| := fun a b ↦ by
    rw [Real.dist_eq, show f a - f b = ((solidWitness ξ).1 a - (solidWitness ξ).1 b) +
        (y - w₀) * (bump a.1 - bump b.1) by dsimp only [f]; ring]
    have h2 : |(y - w₀) * (bump a.1 - bump b.1)| ≤ 2 * |y - w₀| := by
      rw [abs_mul, mul_comm 2]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith [hbump0 a.1, hbump1 a.1, hbump0 b.1, hbump1 b.1]
    exact (abs_add_le _ _).trans (add_le_add ((hw_bd a b).trans_eq' (Real.dist_eq _ _).symm) h2)
  have hf_0 : f ⟨ξ, le_rfl⟩ = 0 := by
    have hbx : bump ξ = 0 := by
      dsimp only [bump]; rw [abs_of_neg (sub_neg.mpr hξs),
        show -(ξ - s) = s - ξ by ring, div_self hgap.ne', sub_self, max_self]
    dsimp only [f]; rw [(solidWitness ξ).2.1, hbx, mul_zero, add_zero]
  have hf_lim : Filter.Tendsto (fun η : ℝ ↦
      (BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ (1 + 2 * |y - w₀|) hf_bd)
        ⟨max ξ η, le_max_left ξ η⟩) Filter.atTop (𝓝 (-1)) := by
    refine (solidWitness ξ).2.2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * s - ξ)] with η hη
    have hdiv : 1 ≤ |max ξ η - s| / (s - ξ) := by
      rw [max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hgap]; linarith
    have hbz : bump (max ξ η) = 0 := max_eq_left (by linarith)
    simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, f, hbz, mul_zero,
      add_zero]
  ⟨BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ (1 + 2 * |y - w₀|) hf_bd, ⟨hf_0, hf_lim⟩⟩

private lemma solidExt_bumpSolid {ξ s y : ℝ} (hξs : ξ < s) :
    solidExt ξ (bumpSolid ξ s y hξs) s = y := by
  rw [solidExt_of_mem _ hξs.le]; dsimp only [bumpSolid]
  simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, sub_self, abs_zero,
    zero_div, sub_zero, zero_le_one, max_eq_right, mul_one]
  rw [solidExt_of_mem _ hξs.le]; ring

private lemma dist_bumpSolid_le {ξ s y₁ y₂ : ℝ} (hξs : ξ < s) :
    dist (bumpSolid ξ s y₁ hξs) (bumpSolid ξ s y₂ hξs) ≤ |y₁ - y₂| := by
  rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le (abs_nonneg _)]
  intro η; rw [Real.dist_eq]
  have hdiff : (bumpSolid ξ s y₁ hξs).1 η - (bumpSolid ξ s y₂ hξs).1 η =
      (y₁ - y₂) * max 0 (1 - |η.1 - s| / (s - ξ)) := by
    dsimp only [bumpSolid]
    simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]; ring
  rw [hdiff, abs_mul]
  have hbm : |max (0 : ℝ) (1 - |η.1 - s| / (s - ξ))| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (sub_pos.mpr hξs).le))
  exact mul_le_of_le_one_right (abs_nonneg _) hbm

private lemma chi2Inf_sub_chi2_eq {a ξ η : ℝ} {N₂ L₂ : ℝ → ℝ} {w : solidSpace ξ}
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hL2 : ∀ x, 1 ≤ L₂ x) (hN2 : ∀ x, 0 ≤ N₂ x)
    (hcN2 : Continuous N₂) (hcL2 : Continuous L₂) :
    chi2Inf a N₂ L₂ ξ (solidExt ξ w) - chi2 a N₂ L₂ ξ (solidExt ξ w) η =
      ∫ r in Set.Ioi η, integE2 a N₂ L₂ ξ (solidExt ξ w) r / (r ^ 2 * L₂ (solidExt ξ w r)) := by
  have hint : IntegrableOn (fun r ↦ integE2 a N₂ L₂ ξ (solidExt ξ w) r /
      (r ^ 2 * L₂ (solidExt ξ w r))) (Set.Ioi ξ) := by
    by_contra hnot
    have hpos := chi2Inf_pos hξ one_pos hL2 hN2 (continuous_solidExt ξ w).continuousOn hcN2 hcL2
      (a := a)
    rw [chi2Inf_def, integral_undef hnot] at hpos; linarith
  have hadd := intervalIntegral.integral_interval_add_Ioi hint
    (hint.mono_set (Set.Ioi_subset_Ioi hξη))
  rw [chi2Inf_def, chi2_def, ← hadd]; ring

private lemma epsilon2_u_ratio_le {N₂ L₂ : ℝ → ℝ}
    (hξ : 0 < (11 / 10 : ℝ)) (hL2 : ∀ x, 1 ≤ L₂ x) (hL1 : ∀ x, L₂ x = 1)
    (hN2 : ∀ x, 0 ≤ N₂ x) (hN_le : ∀ x, N₂ x ≤ 100) (hcN2 : Continuous N₂) (hcL2 : Continuous L₂)
    (u : solidSpace (11 / 10))
    (hNu_mid : ∀ τ ∈ Set.Icc (6 / 5 : ℝ) 20, N₂ (solidExt (11 / 10) u τ) = 1) :
    chi2 (1 / 40) N₂ L₂ (11 / 10) (solidExt (11 / 10) u) 10 /
      chi2Inf (1 / 40) N₂ L₂ (11 / 10) (solidExt (11 / 10) u) ≤ 1 - 77 / 2000 := by
  let a : ℝ := 1 / 40
  have hcont : Continuous
      (fun τ ↦ τ * (N₂ (solidExt (11 / 10) u τ) / L₂ (solidExt (11 / 10) u τ))) :=
    continuous_id.mul ((hcN2.comp (continuous_solidExt _ u)).div
      (hcL2.comp (continuous_solidExt _ u)) fun _ ↦ (zero_lt_one.trans_le (hL2 _)).ne')
  have hint : IntegrableOn (fun r ↦ integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) r /
      (r ^ 2 * L₂ (solidExt (11 / 10) u r))) (Set.Ioi (11 / 10)) := by
    by_contra hnot
    have hpos := chi2Inf_pos hξ one_pos hL2 hN2 (continuous_solidExt _ u).continuousOn hcN2 hcL2
      (a := a)
    rw [chi2Inf_def, integral_undef hnot] at hpos; linarith
  have hu_chi_le : chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) ≤ 10 / 11 :=
    (chi2Inf_le_inv hξ one_pos hL2 hN2 (continuous_solidExt _ u).continuousOn hcN2 hcL2
      (a := a)).trans_eq (by norm_num)
  have hE_u_lb : ∀ r ∈ Set.Icc (10 : ℝ) 20,
      (7 / 10 : ℝ) ≤ integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) r := fun r hr ↦ by
    rw [integE2_def]
    have h_int : ∫ τ in (11 / 10 : ℝ)..r,
        τ * (N₂ (solidExt (11 / 10) u τ) / L₂ (solidExt (11 / 10) u τ)) ≤
        115 / 10 + (r ^ 2 - (6 / 5) ^ 2) / 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (11 / 10) (6 / 5) (μ := volume))
        (hcont.intervalIntegrable (6 / 5) r (μ := volume))]
      have hseg1 := intervalIntegral.integral_mono_on (by norm_num : (11 / 10 : ℝ) ≤ 6 / 5)
        (hcont.intervalIntegrable (11 / 10) (6 / 5) (μ := volume))
        ((continuous_id.const_mul (100 : ℝ)).intervalIntegrable (11 / 10) (6 / 5)
          (μ := volume)) fun τ hτ ↦ by
          rw [hL1, div_one]
          calc τ * N₂ (solidExt (11 / 10) u τ) ≤ τ * 100 :=
              mul_le_mul_of_nonneg_left (hN_le _) (by linarith [hτ.1])
            _ = 100 * τ := by ring
      dsimp only [id_eq] at hseg1
      rw [intervalIntegral.integral_const_mul, integral_id] at hseg1
      have hseg2 : ∫ τ in (6 / 5 : ℝ)..r,
          τ * (N₂ (solidExt (11 / 10) u τ) / L₂ (solidExt (11 / 10) u τ)) =
          (r ^ 2 - (6 / 5) ^ 2) / 2 := by
        rw [show (∫ τ in (6 / 5 : ℝ)..r,
            τ * (N₂ (solidExt (11 / 10) u τ) / L₂ (solidExt (11 / 10) u τ))) =
            ∫ τ in (6 / 5 : ℝ)..r, τ from intervalIntegral.integral_congr fun τ hτ ↦ by
              rw [Set.uIcc_of_le (by linarith [hr.1])] at hτ
              rw [hNu_mid τ ⟨hτ.1, hτ.2.trans hr.2⟩, hL1]; ring, integral_id]
      linarith
    exact (by linarith [Real.add_one_le_exp (-(3 / 10 : ℝ))] :
      (7 / 10 : ℝ) ≤ Real.exp (-(3 / 10 : ℝ))).trans
      (Real.exp_le_exp.mpr (by dsimp only [a]; nlinarith [hr.1, hr.2]))
  have hu_tail : 7 / 200 ≤ chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) -
      chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) 10 := by
    rw [chi2Inf_sub_chi2_eq (η := 10) hξ (by norm_num) hL2 hN2 hcN2 hcL2]
    have hsub := integral_mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioi_self : Set.Ioc (10 : ℝ) 20 ⊆ Set.Ioi 10) le_rfl)
      (ae_of_all _ fun r ↦ div_nonneg (integE2_pos _ _ _ _ _ _).le
        (mul_nonneg (sq_nonneg r) (zero_le_one.trans (hL2 _))))
      (hint.mono_set (Set.Ioi_subset_Ioi (by norm_num : (11 / 10 : ℝ) ≤ 10)))
    rw [← intervalIntegral.integral_of_le (by norm_num : (10 : ℝ) ≤ 20)] at hsub
    have hi_inv : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume 10 20 :=
      ((continuousOn_pow 2).inv₀ (s := Set.Icc (10 : ℝ) 20)
        fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])).intervalIntegrable_of_Icc (by norm_num)
    have hi_sub := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (10 : ℝ) ≤ 20)).mpr
      (hint.mono_set (Set.Ioc_subset_Ioi_self.trans
        (Set.Ioi_subset_Ioi (by norm_num : (11 / 10 : ℝ) ≤ 10))))
    have hlb := intervalIntegral.integral_mono_on (by norm_num : (10 : ℝ) ≤ 20)
      (hi_inv.const_mul (7 / 10)) hi_sub fun r hr ↦ by
        rw [hL1, mul_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hE_u_lb r hr) (inv_nonneg.mpr (sq_nonneg r))
    rw [intervalIntegral.integral_const_mul, integral_inv_sq (by norm_num) (by norm_num)] at hlb
    linarith
  have hcu_pos := chi2Inf_pos hξ one_pos hL2 hN2 (continuous_solidExt _ u).continuousOn hcN2 hcL2
    (a := a)
  have hnn := sub_nonneg.mpr (chi2_le_chi2Inf (η := 10) hξ (by norm_num) one_pos hL2 hN2
    (continuous_solidExt _ u).continuousOn hcN2 hcL2 (a := a))
  have h1 : 1 - chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) 10 /
      chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) =
      (chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) -
        chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) 10) /
        chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) := by field_simp [hcu_pos.ne']
  have h2 : (77 / 2000 : ℝ) ≤ (chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) -
      chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) 10) /
      chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) u) :=
    (by norm_num : (77 / 2000 : ℝ) = (7 / 200) / (10 / 11)).symm ▸
      div_le_div₀ hnn hu_tail hcu_pos hu_chi_le
  linarith

private lemma epsilon2_v_ratio_ge {N₂ L₂ : ℝ → ℝ}
    (hξ : 0 < (11 / 10 : ℝ)) (hL2 : ∀ x, 1 ≤ L₂ x) (hL1 : ∀ x, L₂ x = 1)
    (hN2 : ∀ x, 0 ≤ N₂ x) (hN_le : ∀ x, N₂ x ≤ 100) (hcN2 : Continuous N₂) (hcL2 : Continuous L₂)
    (v : solidSpace (11 / 10))
    (hNv_mid : ∀ τ ∈ Set.Icc (6 / 5 : ℝ) 20, N₂ (solidExt (11 / 10) v τ) = 100) :
    1 - 1 / 160 ≤ chi2 (1 / 40) N₂ L₂ (11 / 10) (solidExt (11 / 10) v) 10 /
      chi2Inf (1 / 40) N₂ L₂ (11 / 10) (solidExt (11 / 10) v) := by
  let a : ℝ := 1 / 40
  have hcont : Continuous
      (fun τ ↦ τ * (N₂ (solidExt (11 / 10) v τ) / L₂ (solidExt (11 / 10) v τ))) :=
    continuous_id.mul ((hcN2.comp (continuous_solidExt _ v)).div
      (hcL2.comp (continuous_solidExt _ v)) fun _ ↦ (zero_lt_one.trans_le (hL2 _)).ne')
  have hint : IntegrableOn (fun r ↦ integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) r /
      (r ^ 2 * L₂ (solidExt (11 / 10) v r))) (Set.Ioi (11 / 10)) := by
    by_contra hnot
    have hpos := chi2Inf_pos hξ one_pos hL2 hN2 (continuous_solidExt _ v).continuousOn hcN2 hcL2
      (a := a)
    rw [chi2Inf_def, integral_undef hnot] at hpos; linarith
  have hv_chi_ge : 1 / 4 ≤ chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) := by
    have hsub := integral_mono_measure
      (Measure.restrict_mono
        (Set.Ioc_subset_Ioi_self : Set.Ioc (11 / 10 : ℝ) 2 ⊆ Set.Ioi (11 / 10)) le_rfl)
      (ae_of_all _ fun r ↦ div_nonneg (integE2_pos _ _ _ _ _ _).le
        (mul_nonneg (sq_nonneg r) (zero_le_one.trans (hL2 _)))) hint
    rw [← chi2Inf_def, ← intervalIntegral.integral_of_le (by norm_num : (11 / 10 : ℝ) ≤ 2)] at hsub
    have hi_inv : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume (11 / 10) 2 :=
      ((continuousOn_pow 2).inv₀ (s := Set.Icc (11 / 10 : ℝ) 2)
        fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])).intervalIntegrable_of_Icc (by norm_num)
    have hi_sub := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num :
      (11 / 10 : ℝ) ≤ 2)).mpr (hint.mono_set Set.Ioc_subset_Ioi_self)
    have hlb := intervalIntegral.integral_mono_on (by norm_num : (11 / 10 : ℝ) ≤ 2)
      (hi_inv.const_mul (4 / 5)) hi_sub fun r hr ↦ by
        have hEr : (4 / 5 : ℝ) ≤ integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) r := by
          rw [integE2_def]
          have hle := intervalIntegral.integral_mono_on hr.1
            (hcont.intervalIntegrable (11 / 10) r (μ := volume))
            ((continuous_id.const_mul (100 : ℝ)).intervalIntegrable (11 / 10) r (μ := volume))
            fun τ hτ ↦ by
              rw [hL1, div_one]
              calc τ * N₂ (solidExt (11 / 10) v τ) ≤ τ * 100 :=
                  mul_le_mul_of_nonneg_left (hN_le _) (by linarith [hτ.1])
                _ = 100 * τ := by ring
          dsimp only [id_eq] at hle
          rw [intervalIntegral.integral_const_mul, integral_id] at hle
          exact (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] :
            (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ))).trans (Real.exp_le_exp.mpr
            (by dsimp only [a]; nlinarith [hr.1, hr.2]))
        rw [hL1, mul_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hEr (inv_nonneg.mpr (sq_nonneg r))
    rw [intervalIntegral.integral_const_mul, integral_inv_sq hξ (by norm_num)] at hlb; linarith
  have hE_v_ub : ∀ r, 10 ≤ r → integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) r ≤ 1 / 64 :=
    fun r hr ↦ by
      have hE10 : integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) 10 ≤ 1 / 64 := by
        rw [integE2_def]
        have h_int : 4800 ≤ ∫ τ in (11 / 10 : ℝ)..10,
            τ * (N₂ (solidExt (11 / 10) v τ) / L₂ (solidExt (11 / 10) v τ)) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (11 / 10) (6 / 5) (μ := volume))
            (hcont.intervalIntegrable (6 / 5) 10 (μ := volume))]
          have hseg1 : 0 ≤ ∫ τ in (11 / 10 : ℝ)..(6 / 5),
              τ * (N₂ (solidExt (11 / 10) v τ) / L₂ (solidExt (11 / 10) v τ)) :=
            intervalIntegral.integral_nonneg (by norm_num : (11 / 10 : ℝ) ≤ 6 / 5)
              fun τ hτ ↦ mul_nonneg (by linarith [hτ.1])
                (div_nonneg (hN2 _) (zero_le_one.trans (hL2 _)))
          have hseg2 : ∫ τ in (6 / 5 : ℝ)..10,
              τ * (N₂ (solidExt (11 / 10) v τ) / L₂ (solidExt (11 / 10) v τ)) =
              100 * (10 ^ 2 - (6 / 5) ^ 2) / 2 := by
            have hcon : ∫ τ in (6 / 5 : ℝ)..10,
                τ * (N₂ (solidExt (11 / 10) v τ) / L₂ (solidExt (11 / 10) v τ)) =
                ∫ τ in (6 / 5 : ℝ)..10, (100 : ℝ) * τ :=
              intervalIntegral.integral_congr fun τ hτ ↦ by
                rw [Set.uIcc_of_le (by norm_num : (6 / 5 : ℝ) ≤ 10)] at hτ
                rw [hNv_mid τ ⟨hτ.1, hτ.2.trans (by norm_num)⟩, hL1]; ring
            rw [hcon, intervalIntegral.integral_const_mul, integral_id]; ring
          linarith
        have h64_lt : (64 : ℝ) < Real.exp 6 := by
          have h1 := pow_lt_pow_left₀
            (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
            (by norm_num) (by norm_num : 6 ≠ 0)
          rw [← Real.exp_nat_mul] at h1; norm_num at h1; exact h1
        calc Real.exp (-2 * a ^ 2 * ∫ τ in (11 / 10 : ℝ)..10,
              τ * (N₂ (solidExt (11 / 10) v τ) / L₂ (solidExt (11 / 10) v τ)))
            ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by dsimp only [a]; linarith)
          _ = (Real.exp 6)⁻¹ := Real.exp_neg 6
          _ ≤ 1 / 64 := (inv_anti₀ (by norm_num) h64_lt.le).trans_eq (by norm_num)
      have hmono : integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) r ≤
          integE2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) 10 := by
        rw [integE2_def, integE2_def, Real.exp_le_exp]
        have hnon : 0 ≤ ∫ τ in (10 : ℝ)..r,
            τ * (N₂ (solidExt (11 / 10) v τ) / L₂ (solidExt (11 / 10) v τ)) :=
          intervalIntegral.integral_nonneg hr fun τ hτ ↦
            mul_nonneg (by linarith [hτ.1]) (div_nonneg (hN2 _) (zero_le_one.trans (hL2 _)))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (11 / 10) 10 (μ := volume))
          (hcont.intervalIntegrable 10 r (μ := volume))]
        nlinarith [sq_nonneg a]
      exact hmono.trans hE10
  have hv_tail : chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) -
      chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) 10 ≤ 1 / 640 := by
    rw [chi2Inf_sub_chi2_eq (η := 10) hξ (by norm_num) hL2 hN2 hcN2 hcL2]
    have hle := setIntegral_mono_on
      (hint.mono_set (Set.Ioi_subset_Ioi (by norm_num : (11 / 10 : ℝ) ≤ 10)))
      ((integrableOn_inv_sq_Ioi (by norm_num : (0 : ℝ) < 10)).const_mul (1 / 64))
      measurableSet_Ioi fun r (hr : 10 < r) ↦ by
        rw [hL1, mul_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hE_v_ub r hr.le) (inv_nonneg.mpr (sq_nonneg r))
    rw [integral_const_mul, integral_Ioi_inv_sq (by norm_num : (0 : ℝ) < 10)] at hle; linarith
  have hcv_pos := chi2Inf_pos hξ one_pos hL2 hN2 (continuous_solidExt _ v).continuousOn hcN2 hcL2
    (a := a)
  have h1 : 1 - chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) 10 /
      chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) =
      (chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) -
        chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) 10) /
        chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) := by field_simp [hcv_pos.ne']
  have h2 : (chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) -
      chi2 a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) 10) /
      chi2Inf a N₂ L₂ (11 / 10) (solidExt (11 / 10) v) ≤ 1 / 160 :=
    (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1 / 640) hv_tail (by norm_num) hv_chi_ge).trans
      (by norm_num)
  linarith

private noncomputable def plateauSolid (c : ℝ) : solidSpace (11 / 10) :=
  let ramp1 : ℝ → ℝ := fun η ↦ min 1 (max 0 (10 * (η - 11 / 10)))
  let ramp2 : ℝ → ℝ := fun η ↦ min 1 (max 0 (η - 20))
  let plateau : ℝ → ℝ := fun η ↦ min (ramp1 η) (1 - ramp2 η)
  let f : ℝ → ℝ := fun η ↦ -(1 / 2) * ramp1 η - (1 / 2) * ramp2 η + c * plateau η
  have hr1 : ∀ η, 0 ≤ ramp1 η ∧ ramp1 η ≤ 1 := fun _ ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hr2 : ∀ η, 0 ≤ ramp2 η ∧ ramp2 η ≤ 1 := fun _ ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hpl : ∀ η, 0 ≤ plateau η ∧ plateau η ≤ 1 := fun η ↦
    ⟨le_min (hr1 η).1 (by linarith [(hr2 η).2]), (min_le_left _ _).trans (hr1 η).2⟩
  have hf_bd : ∀ x y : Set.Ici (11 / 10 : ℝ), dist (f x.1) (f y.1) ≤ 2 + 2 * |c| := fun x y ↦ by
    rw [Real.dist_eq]
    have hdiff : f x.1 - f y.1 = (-(1 / 2) * (ramp1 x.1 - ramp1 y.1) -
        (1 / 2) * (ramp2 x.1 - ramp2 y.1)) + c * (plateau x.1 - plateau y.1) := by
      dsimp only [f]; ring
    have h1 : |-(1 / 2 : ℝ) * (ramp1 x.1 - ramp1 y.1) - (1 / 2) * (ramp2 x.1 - ramp2 y.1)| ≤ 2 := by
      rw [abs_le]; constructor <;>
        linarith [(hr1 x.1).1, (hr1 x.1).2, (hr1 y.1).1, (hr1 y.1).2,
          (hr2 x.1).1, (hr2 x.1).2, (hr2 y.1).1, (hr2 y.1).2]
    have h2 : |c * (plateau x.1 - plateau y.1)| ≤ 2 * |c| := by
      rw [abs_mul, mul_comm 2]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith [(hpl x.1).1, (hpl x.1).2, (hpl y.1).1, (hpl y.1).2]
    exact hdiff ▸ (abs_add_le _ _).trans (add_le_add h1 h2)
  let bcf := BoundedContinuousFunction.mkOfBound
    ⟨fun η : Set.Ici (11 / 10 : ℝ) ↦ f η.1, (by dsimp only [f, plateau, ramp1, ramp2]; fun_prop :
      Continuous f).comp continuous_subtype_val⟩ (2 + 2 * |c|) hf_bd
  have hlim : Filter.Tendsto (fun η : ℝ ↦ bcf ⟨max (11 / 10) η, le_max_left _ _⟩) Filter.atTop
      (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (21 : ℝ)] with η hη
    have hmax : max (11 / 10 : ℝ) η = η := max_eq_right (by linarith)
    simp only [bcf, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    dsimp only [f, plateau]
    rw [hmax, show ramp1 η = 1 from by
        dsimp only [ramp1]; rw [max_eq_right (by linarith), min_eq_left (by linarith)],
      show ramp2 η = 1 from by
        dsimp only [ramp2]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]]
    norm_num
  have h0 : bcf ⟨11 / 10, le_rfl⟩ = 0 := by
    simp only [bcf, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    dsimp only [f, plateau, ramp1, ramp2]; norm_num
  ⟨bcf, ⟨h0, hlim⟩⟩

private lemma solidExt_plateauSolid_mid {c τ : ℝ} (h1 : 6 / 5 ≤ τ) (h2 : τ ≤ 20) :
    solidExt (11 / 10) (plateauSolid c) τ = -(1 / 2) + c := by
  rw [solidExt_of_mem _ (by linarith)]
  dsimp only [plateauSolid]
  simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
  rw [show min (1 : ℝ) (max 0 (10 * (τ - 11 / 10))) = 1 from by
      rw [max_eq_right (by linarith), min_eq_left (by linarith)],
    show min (1 : ℝ) (max 0 (τ - 20)) = 0 from by
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]]
  norm_num

private lemma plateauSolid_at_two (c : ℝ) :
    (plateauSolid c).1 ⟨2, by norm_num⟩ = -(1 / 2) + c := by
  rw [← solidExt_of_mem (plateauSolid c) (by norm_num : (11 / 10 : ℝ) ≤ 2)]
  exact solidExt_plateauSolid_mid (by norm_num) (by norm_num)

private lemma dist_plateauSolid_le (c₁ c₂ : ℝ) :
    dist (plateauSolid c₁) (plateauSolid c₂) ≤ |c₁ - c₂| := by
  rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le (abs_nonneg _)]
  intro η; rw [Real.dist_eq]
  dsimp only [plateauSolid]
  simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
  set p := min (min (1 : ℝ) (max 0 (10 * (η.1 - 11 / 10)))) (1 - min 1 (max 0 (η.1 - 20)))
  have hp0 : 0 ≤ p := le_min (le_min zero_le_one (le_max_left _ _))
    (sub_nonneg.mpr (min_le_left _ _))
  have hp1 : p ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hdiff : -(1 / 2) * min 1 (max 0 (10 * (η.1 - 11 / 10))) -
      1 / 2 * min 1 (max 0 (η.1 - 20)) + c₁ * p -
      (-(1 / 2) * min 1 (max 0 (10 * (η.1 - 11 / 10))) -
      1 / 2 * min 1 (max 0 (η.1 - 20)) + c₂ * p) = (c₁ - c₂) * p := by ring
  rw [hdiff, abs_mul, abs_of_nonneg hp0]
  exact mul_le_of_le_one_right (abs_nonneg _) hp1

/-! ### Solid-phase errata counterexamples -/

/-- The exponential decay hypothesis quantified over all `u₂ ∈ solidSpace ξ` forces `K₂ y ≤ 0`
everywhere on `ℝ`. -/
theorem eq53_forces_nonpos {K₂ : ℝ → ℝ} {K_M R : ℝ} (hR : 0 < R)
    (hK₂ : ∀ ξ > 0, ∀ u₂ : solidSpace ξ, ∀ s ≥ ξ,
      K₂ (solidExt ξ u₂ s) ≤ K_M * Real.exp (-R * s ^ 2)) :
    ∀ y : ℝ, K₂ y ≤ 0 := by
  intro y
  have hlim : Filter.Tendsto (fun s : ℝ ↦ K_M * Real.exp (-R * s ^ 2)) Filter.atTop (𝓝 0) := by
    have hneg : Filter.Tendsto (fun s : ℝ ↦ -R * s ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hR) (tendsto_pow_atTop (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul K_M
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
  have h := hK₂ 1 one_pos (bumpSolid 1 s y hs) s hs.le
  rwa [solidExt_bumpSolid hs] at h

/-- When `K₂` is also nonnegative, the exponential decay hypothesis quantified over all
`u₂ ∈ solidSpace ξ` forces `K₂ y = 0` everywhere on `ℝ`. -/
theorem eq53_forces_zero {K₂ : ℝ → ℝ} {K_M R : ℝ} (hR : 0 < R) (hK₂_nn : ∀ y, 0 ≤ K₂ y)
    (hK₂ : ∀ ξ > 0, ∀ u₂ : solidSpace ξ, ∀ s ≥ ξ,
      K₂ (solidExt ξ u₂ s) ≤ K_M * Real.exp (-R * s ^ 2)) :
    ∀ y : ℝ, K₂ y = 0 :=
  fun y ↦ le_antisymm (eq53_forces_nonpos hR hK₂ y) (hK₂_nn y)

/-- The exponential-weighted Lipschitz condition quantified over all `u₂, u₂^* ∈ solidSpace ξ`
forces `K₂` to be constant on `ℝ`. -/
theorem eq55_forces_const {K₂ : ℝ → ℝ} {Ktilde₂ R : ℝ} (hR : 0 < R) (hKt : 0 ≤ Ktilde₂)
    (hK₂ : ∀ ξ > 0, ∀ u₂ u₂Star : solidSpace ξ, ∀ s ≥ ξ,
      |K₂ (solidExt ξ u₂ s) - K₂ (solidExt ξ u₂Star s)| ≤
        Ktilde₂ * Real.exp (-R * s ^ 2) * dist u₂ u₂Star) :
    ∀ y₁ y₂ : ℝ, K₂ y₁ = K₂ y₂ := by
  intro y₁ y₂
  have hlim : Filter.Tendsto (fun s : ℝ ↦ Ktilde₂ * Real.exp (-R * s ^ 2) * |y₁ - y₂|)
      Filter.atTop (𝓝 0) := by
    have hneg : Filter.Tendsto (fun s : ℝ ↦ -R * s ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hR) (tendsto_pow_atTop (by norm_num))
    simpa using ((Real.tendsto_exp_atBot.comp hneg).const_mul Ktilde₂).mul_const |y₁ - y₂|
  have hle0 : |K₂ y₁ - K₂ y₂| ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with s hs
    have h := hK₂ 1 one_pos (bumpSolid 1 s y₁ hs) (bumpSolid 1 s y₂ hs) s hs.le
    rw [solidExt_bumpSolid hs, solidExt_bumpSolid hs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (dist_bumpSolid_le hs) (by positivity))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Counterexample demonstrating that replacing `s^2` by `v^2` inside
`exp(-(R - a^2 N_M / L_m) s^2)` reverses the inequality on `[ξ, v]` for `s ≤ v`. -/
theorem proof_line708_counterexample :
    let a : ℝ := 1
    let N₂ : ℝ → ℝ := fun _ ↦ 1
    let L₂ : ℝ → ℝ := fun _ ↦ 1
    let N_M : ℝ := 1
    let L_m : ℝ := 1
    let R : ℝ := 2
    let K_M : ℝ := 1
    let ξ : ℝ := 1
    let v : ℝ := 2
    let u₂ : ℝ → ℝ := solidExt 1 (solidWitness 1)
    (K_M / ξ) * Real.exp (-(R - a ^ 2 * N_M / L_m) * v ^ 2) <
      ∫ s in ξ..v, (K_M * Real.exp (-R * s ^ 2)) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s) := by
  intro a N₂ L₂ N_M L_m R K_M ξ v u₂
  have hrhs_eq : (K_M / ξ) * Real.exp (-(R - a ^ 2 * N_M / L_m) * v ^ 2) = Real.exp (-4) := by
    dsimp only [K_M, ξ, R, a, N_M, L_m, v]; norm_num
  have hcongr : ∫ s in ξ..v, (K_M * Real.exp (-R * s ^ 2)) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s) =
      Real.exp (-4) * ∫ s in (1 : ℝ)..2, Real.exp (3 - s ^ 2) / s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hE : integE2 a N₂ L₂ ξ u₂ s = Real.exp (1 - s ^ 2) := by
      rw [integE2_def]
      have hc : ∫ τ in (1 : ℝ)..s, τ * (N₂ (u₂ τ) / L₂ (u₂ τ)) = ∫ τ in (1 : ℝ)..s, τ :=
        intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [N₂, L₂]; ring
      dsimp only [a, ξ]; rw [hc, integral_id]; congr 1; ring
    dsimp only [K_M, R]
    rw [hE, show 1 * Real.exp (-2 * s ^ 2) / (s ^ 2 * Real.exp (1 - s ^ 2)) =
        (Real.exp (-2 * s ^ 2) / Real.exp (1 - s ^ 2)) / s ^ 2 by ring, ← Real.exp_sub,
      show Real.exp (-4) * (Real.exp (3 - s ^ 2) / s ^ 2) =
        (Real.exp (-4) * Real.exp (3 - s ^ 2)) / s ^ 2 by ring, ← Real.exp_add]
    congr 2; ring
  have hcont_sub : ∀ {p q : ℝ}, 1 ≤ p → p ≤ q → IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (3 - s ^ 2) / s ^ 2) volume p q := fun {p q} hp hpq ↦
    ((Real.continuous_exp.comp (continuous_const.sub (continuous_pow 2))).continuousOn.div
      (continuousOn_pow 2) (s := Set.Icc p q)
      fun s hs ↦ pow_ne_zero 2 (by linarith [hp, hs.1])).intervalIntegrable_of_Icc hpq
  have hi1 := hcont_sub (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 7 / 6)
  have hi2 := hcont_sub (by norm_num : (1 : ℝ) ≤ 7 / 6) (by norm_num : (7 / 6 : ℝ) ≤ 4 / 3)
  have hi3 := hcont_sub (by norm_num : (1 : ℝ) ≤ 4 / 3) (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2)
  have hi4 := hcont_sub (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)
  have hsplit : ∫ s in (1 : ℝ)..2, Real.exp (3 - s ^ 2) / s ^ 2 =
      (∫ s in (1 : ℝ)..(7 / 6), Real.exp (3 - s ^ 2) / s ^ 2) +
        (∫ s in (7 / 6 : ℝ)..(4 / 3), Real.exp (3 - s ^ 2) / s ^ 2) +
        (∫ s in (4 / 3 : ℝ)..(3 / 2), Real.exp (3 - s ^ 2) / s ^ 2) +
        (∫ s in (3 / 2 : ℝ)..2, Real.exp (3 - s ^ 2) / s ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans (hi3.trans hi4)),
      ← intervalIntegral.integral_add_adjacent_intervals hi2 (hi3.trans hi4),
      ← intervalIntegral.integral_add_adjacent_intervals hi3 hi4]; ring
  have hsub_lb : ∀ {p q c : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
      (hc : c ≤ Real.exp (3 - q ^ 2)),
      (q - p) * (c / q ^ 2) ≤ ∫ s in p..q, Real.exp (3 - s ^ 2) / s ^ 2 := by
    intro p q c hp hpq hc
    have hle := intervalIntegral.integral_mono_on hpq (continuous_const.intervalIntegrable p q)
      (hcont_sub hp hpq) fun s hs ↦ div_le_div₀ (Real.exp_pos _).le (hc.trans (Real.exp_le_exp.mpr
        (sub_le_sub_left (pow_le_pow_left₀ (by linarith [hp, hs.1]) hs.2 2) 3)))
        (sq_pos_of_pos (by linarith [hp, hs.1])) (pow_le_pow_left₀ (by linarith [hp, hs.1]) hs.2 2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hexp_sum : ∀ {x c : ℝ}, 0 ≤ x →
      c ≤ ∑ i ∈ Finset.range 5, x ^ i / (Nat.factorial i : ℝ) → c ≤ Real.exp x :=
    fun hx hc ↦ hc.trans (by simpa only [Nat.cast_id] using Real.sum_le_exp_of_nonneg hx 5)
  have hexp_59 : (5 : ℝ) ≤ Real.exp (3 - (7 / 6 : ℝ) ^ 2) := by
    rw [show 3 - (7 / 6 : ℝ) ^ 2 = 59 / 36 by norm_num]
    exact hexp_sum (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hexp_11 : (336 / 100 : ℝ) ≤ Real.exp (3 - (4 / 3 : ℝ) ^ 2) := by
    rw [show 3 - (4 / 3 : ℝ) ^ 2 = 11 / 9 by norm_num]
    exact hexp_sum (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hexp_34 : (211 / 100 : ℝ) ≤ Real.exp (3 - (3 / 2 : ℝ) ^ 2) := by
    rw [show 3 - (3 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num]
    exact hexp_sum (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hb1 := hsub_lb (by norm_num) (by norm_num : (1 : ℝ) ≤ 7 / 6) hexp_59
  have hb2 := hsub_lb (by norm_num) (by norm_num : (7 / 6 : ℝ) ≤ 4 / 3) hexp_11
  have hb3 := hsub_lb (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2) hexp_34
  have hb4 : 0 ≤ ∫ s in (3 / 2 : ℝ)..2, Real.exp (3 - s ^ 2) / s ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ by positivity
  rw [hrhs_eq, hcongr]
  exact lt_mul_of_one_lt_right (Real.exp_pos _) (by linarith)

/-- Counterexample demonstrating that under all standing assumptions and with `epsilon2Printed`
strictly less than `1` at both `α₀` and `ξ > α₀`, `solidOp` can still strictly expand distances
and violate the printed Lipschitz bound `epsilon2Printed`. -/
theorem epsilon2_th2_counterexample :
    let a : ℝ := 1 / 40
    let α₀ : ℝ := 1
    let ξ : ℝ := 11 / 10
    let k : ℝ := 0
    let K_M : ℝ := 1
    let Ktilde₂ : ℝ := 1
    let K₂ : ℝ → ℝ := fun _ ↦ 0
    let L_m : ℝ := 1
    let L_M : ℝ := 1
    let Ltilde₂ : ℝ := 1 / 100
    let L₂ : ℝ → ℝ := fun _ ↦ 1
    let N_m : ℝ := 1
    let N_M : ℝ := 100
    let Ntilde₂ : ℝ := 99000
    let N₂ : ℝ → ℝ := fun x ↦ max 1 (min 100 (1 + 99000 * (x + 1 / 2)))
    (∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) ∧ (∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|) ∧
    (∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M) ∧ (∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|) ∧
    (∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) ∧ (∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|) ∧
    α₀ < ξ ∧
    epsilon2Printed a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1 ∧
    epsilon2Printed a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1 ∧
    ∀ (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
      (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
      (hcK₂ : Continuous K₂),
      ∃ u v : solidSpace ξ, 0 < dist u v ∧
        dist u v < dist (solidOp a k N₂ L₂ K₂ ξ hξ hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂ u)
          (solidOp a k N₂ L₂ K₂ ξ hξ hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂ v) ∧
        epsilon2Printed a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ * dist u v <
          dist (solidOp a k N₂ L₂ K₂ ξ hξ hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂ u)
            (solidOp a k N₂ L₂ K₂ ξ hξ hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂ v) := by
  intro a α₀ ξ k K_M Ktilde₂ K₂ L_m L_M Ltilde₂ L₂ N_m N_M Ntilde₂ N₂
  have hN_prop := max_min_affine_lip (lo := 1) (hi := 100) (slope := 99000) (offset := 1 / 2)
    (by norm_num) (by norm_num)
  have hN_bd : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M := fun x ↦ by simp [N₂, N_m, N_M]
  have hN_lip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y| := fun x y ↦ by
    simpa [N₂, Ntilde₂] using hN_prop.2 x y
  have hL_bd : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M := fun _ ↦ by norm_num [L₂, L_m, L_M]
  have hL_lip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y| := fun x y ↦ by
    dsimp only [L₂, Ltilde₂]; simp only [sub_self, abs_zero]; positivity
  have hK_bd : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M := fun _ ↦ by norm_num [K₂, K_M]
  have hK_lip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y| := fun x y ↦ by
    dsimp only [K₂, Ktilde₂]; simp only [sub_self, abs_zero]; positivity
  have heps_bd : ∀ z : ℝ, 0 ≤ z → z ≤ ξ →
      epsilon2Printed a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z < 1 := fun z hz0 hzξ ↦ by
    rw [epsilon2Printed_def, tildePhi2Rep_def, show k = 0 from rfl]
    have hg1 : gaussianRatio (a * z * √(N_m / L_M)) ≤ 11 / 200 := by
      refine (gaussianRatio_le_two_mul (by dsimp only [a, N_m, L_M]; positivity)).trans ?_
      dsimp only [a, N_m, L_M, ξ] at hzξ ⊢; norm_num at hzξ ⊢; linarith
    have hg2 : gaussianRatio (a * z * √(N_M / L_m)) ≤ 11 / 20 := by
      refine (gaussianRatio_le_two_mul (by dsimp only [a, N_M, L_m]; positivity)).trans ?_
      rw [show N_M / L_m = 10 ^ 2 by dsimp only [N_M, L_m]; norm_num, Real.sqrt_sq (by norm_num)]
      dsimp only [a, ξ] at hzξ ⊢; linarith
    have hden : 9 / 20 ≤ L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))) := by
      dsimp only [L_m]; linarith
    have hnum : 2 * L_M * (gaussianRatio (a * z * √(N_m / L_M)) *
        (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) + Ltilde₂) ≤ 3 / 40 := by
      dsimp only [L_M, L_m, N_m, Ltilde₂]; linarith
    have hdiv := div_le_div₀ (by norm_num) hnum (by norm_num) hden
    norm_num at hdiv ⊢; linarith
  have heps1 := heps_bd α₀ (by norm_num) (by norm_num)
  have heps2 := heps_bd ξ (by norm_num) le_rfl
  refine ⟨hL_bd, hL_lip, hN_bd, hN_lip, hK_bd, hK_lip, by norm_num, heps1, heps2, ?_⟩
  intro hξ hLm hL2 hN2 hK2 hcN2 hcL2 hcK2
  let u : solidSpace ξ := plateauSolid 0
  let v : solidSpace ξ := plateauSolid (1 / 1000)
  have hdist_uv : dist u v = 1 / 1000 := by
    refine le_antisymm ((dist_plateauSolid_le 0 (1 / 1000)).trans (by norm_num)) ?_
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := u.1) (g := v.1)
      ⟨2, by dsimp only [ξ]; norm_num⟩
    rw [← Subtype.dist_eq, Real.dist_eq] at h
    have h2 : |u.1 ⟨2, by dsimp only [ξ]; norm_num⟩ - v.1 ⟨2, by dsimp only [ξ]; norm_num⟩| =
        1 / 1000 := by
      dsimp only [u, v]; rw [plateauSolid_at_two 0, plateauSolid_at_two (1 / 1000)]; norm_num
    linarith
  have hNu_mid : ∀ τ ∈ Set.Icc (6 / 5 : ℝ) 20, N₂ (solidExt ξ u τ) = 1 := fun τ hτ ↦ by
    dsimp only [u, ξ]; rw [solidExt_plateauSolid_mid hτ.1 hτ.2]; dsimp only [N₂]; norm_num
  have hNv_mid : ∀ τ ∈ Set.Icc (6 / 5 : ℝ) 20, N₂ (solidExt ξ v τ) = 100 := fun τ hτ ↦ by
    dsimp only [v, ξ]; rw [solidExt_plateauSolid_mid hτ.1 hτ.2]; dsimp only [N₂]; norm_num
  have hu_le := epsilon2_u_ratio_le hξ hL2 (fun _ ↦ rfl) hN2 (fun x ↦ (hN_bd x).2) hcN2 hcL2
    u hNu_mid
  have hv_ge := epsilon2_v_ratio_ge hξ hL2 (fun _ ↦ rfl) hN2 (fun x ↦ (hN_bd x).2) hcN2 hcL2
    v hNv_mid
  have hphi0 : ∀ w : solidSpace ξ, phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ w) = 0 ∧
      phi2 a k N₂ L₂ K₂ ξ (solidExt ξ w) 10 = 0 := fun w ↦ by
    rw [phi2Inf_def, phi2_def, show k = 0 from rfl]; norm_num
  let op := solidOp a k N₂ L₂ K₂ ξ hξ hLm hL2 hN2 hK2 hcN2 hcL2 hcK2
  have hop_dist : 1 / 50 ≤ dist (op u) (op v) := by
    have hpt := BoundedContinuousFunction.dist_coe_le_dist (f := (op u).1) (g := (op v).1)
      ⟨10, by dsimp only [ξ]; norm_num⟩
    rw [← Subtype.dist_eq, Real.dist_eq, solidOp_apply, solidOp_apply, (hphi0 u).1, (hphi0 u).2,
      (hphi0 v).1, (hphi0 v).2] at hpt
    have hval : (-1 + 0) * (chi2 a N₂ L₂ ξ (solidExt ξ u) 10 /
          chi2Inf a N₂ L₂ ξ (solidExt ξ u)) - 0 -
        ((-1 + 0) * (chi2 a N₂ L₂ ξ (solidExt ξ v) 10 /
          chi2Inf a N₂ L₂ ξ (solidExt ξ v)) - 0) =
        chi2 a N₂ L₂ ξ (solidExt ξ v) 10 / chi2Inf a N₂ L₂ ξ (solidExt ξ v) -
          chi2 a N₂ L₂ ξ (solidExt ξ u) 10 / chi2Inf a N₂ L₂ ξ (solidExt ξ u) := by ring
    rw [hval] at hpt
    exact ((by linarith [hu_le, hv_ge] : 1 / 50 ≤
      chi2 a N₂ L₂ ξ (solidExt ξ v) 10 / chi2Inf a N₂ L₂ ξ (solidExt ξ v) -
        chi2 a N₂ L₂ ξ (solidExt ξ u) 10 / chi2Inf a N₂ L₂ ξ (solidExt ξ u)).trans
      (le_abs_self _)).trans hpt
  have hdist_pos : 0 < dist u v := by rw [hdist_uv]; norm_num
  have hlt1 : dist u v < dist (op u) (op v) := by rw [hdist_uv]; linarith
  exact ⟨u, v, hdist_pos, hlt1, (mul_lt_of_lt_one_left hdist_pos heps2).trans hlt1⟩

end StefanJoule
end Papers.arxiv_2311_03165

end
