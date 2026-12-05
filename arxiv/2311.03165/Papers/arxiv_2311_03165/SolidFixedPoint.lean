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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2311_03165.LiquidModuli
public import Papers.arxiv_2311_03165.SolidEstimates

/-!
# Solid-Phase Fixed-Point Solution and Parametric Continuity

Contraction proof, unique fixed-point solution `StefanJoule.solidSol`, and parametric continuity
of the translated fixed point and asymptotic boundary functionals `StefanJoule.chi2Inf`,
`StefanJoule.phi2Inf` on `[α₀, xiBar2Rep ...)` for Section 3 of Julieta Bollati,
Adriana C. Briozzo, Stanislav N. Kharin, and Targyn A. Nauryz, *Mathematical model of thermal
phenomena of closure electrical contact with Joule heat source and nonlinear thermal coefficients*
(`arXiv:2311.03165`, `BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`,
lines 777–902).

## Main declarations

* **Contraction and fixed point**: `StefanJoule.lipschitzWith_solidOp`,
  `StefanJoule.contractingWith_solidOp_of_lt_one`, `StefanJoule.contractingWith_solidOp`,
  `StefanJoule.solidFixedPt`, `StefanJoule.solidFixedPt_isFixedPt`,
  `StefanJoule.existsUnique_solidOp_fixedPt`.
* **Unique solid solution**: `StefanJoule.solidSol`, `StefanJoule.solidSol_def`,
  `StefanJoule.solidSol_self`, `StefanJoule.solidSol_continuous`,
  `StefanJoule.solidSol_tendsto_atTop`, `StefanJoule.solidSol_eq`,
  `StefanJoule.solidSol_eq_of_eq`.
* **Parametric continuity**: `StefanJoule.continuousOn_solidSol_translate`,
  `StefanJoule.continuousOn_chi2Inf_solidSol`, `StefanJoule.continuousOn_phi2Inf_solidSol`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\label{th2}` (`\eqref{epsilon2}`, `\eqref{condepsilon2}`):
  `StefanJoule.lipschitzWith_solidOp`, `StefanJoule.contractingWith_solidOp`.
* `\label{th2-a}` (`\eqref{34}`): `StefanJoule.existsUnique_solidOp_fixedPt`,
  `StefanJoule.solidSol`, `StefanJoule.solidSol_eq`, `StefanJoule.solidSol_eq_of_eq`.
* `\label{existencia-xi}` (continuity of solid-phase boundary terms):
  `StefanJoule.continuousOn_solidSol_translate`, `StefanJoule.continuousOn_chi2Inf_solidSol`,
  `StefanJoule.continuousOn_phi2Inf_solidSol`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Contraction, fixed point, and canonical solid-phase solution -/

private lemma lip_nonneg {f : ℝ → ℝ} {C : ℝ} (hLip : ∀ x y, |f x - f y| ≤ C * |x - y|) :
    0 ≤ C := by
  simpa using (abs_nonneg (f 1 - f 0)).trans (hLip 1 0)

private lemma solid_bounds_pos {K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|) :
    Continuous N₂ ∧ Continuous L₂ ∧ Continuous K₂ ∧ 0 < L_M ∧ 0 < N_M ∧ 0 ≤ K_M ∧
      0 ≤ Ntilde₂ ∧ 0 ≤ Ltilde₂ ∧ 0 ≤ Ktilde₂ :=
  ⟨continuous_of_abs_sub_le hNLip, continuous_of_abs_sub_le hLLip, continuous_of_abs_sub_le hKLip,
    hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2), hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2),
    (hK₂ 0).1.trans (hK₂ 0).2, lip_nonneg hNLip, lip_nonneg hLLip, lip_nonneg hKLip⟩

/-- Lipschitz bound for `StefanJoule.solidOp` on `StefanJoule.solidSpace ξ` with modulus
`StefanJoule.epsilon2Rep`. -/
theorem lipschitzWith_solidOp {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|) :
    LipschitzWith
      (⟨epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ,
        epsilon2Rep_nonneg ha.le ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.le.trans ((hL₂ 0).1.trans (hL₂ 0).2)) hLm.le
          (hNm.le.trans ((hN₂ 0).1.trans (hN₂ 0).2)) hNm.le
          (by simpa using (abs_nonneg (N₂ 1 - N₂ 0)).trans (hNLip 1 0))
          (by simpa using (abs_nonneg (L₂ 1 - L₂ 0)).trans (hLLip 1 0))
          (by simpa using (abs_nonneg (K₂ 1 - K₂ 0)).trans (hKLip 1 0))
          (hα₀.le.trans hαξ)⟩ : ℝ≥0)
      (solidOp a k N₂ L₂ K₂ ξ (hα₀.trans_le hαξ) hLm (fun x ↦ (hL₂ x).1)
        (fun x ↦ hNm.le.trans (hN₂ x).1) hK₂
        (continuous_of_abs_sub_le hNLip) (continuous_of_abs_sub_le hLLip)
        (continuous_of_abs_sub_le hKLip)) := by
  obtain ⟨hcN₂, hcL₂, hcK₂, hLM, hNM, hKM, hNt, hLt, hKt⟩ :=
    solid_bounds_pos hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
  have hξ : 0 < ξ := hα₀.trans_le hαξ
  have hε_nn := epsilon2Rep_nonneg (a := a) (k := k) (K_M := K_M) (L_M := L_M) (L_m := L_m)
    (N_M := N_M) (N_m := N_m) (Ntilde₂ := Ntilde₂) (Ltilde₂ := Ltilde₂) (Ktilde₂ := Ktilde₂)
    (α₀ := α₀) (z := ξ) ha.le hKM hLM.le hLm.le hNM.le hNm.le hNt hLt hKt hξ.le
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  change dist _ _ ≤
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ * dist u v
  rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le (mul_nonneg hε_nn dist_nonneg)]
  intro η
  rw [Real.dist_eq, solidOp_apply, solidOp_apply]
  set uE := solidExt ξ u
  set vE := solidExt ξ v
  set cu := chi2Inf a N₂ L₂ ξ uE
  set cv := chi2Inf a N₂ L₂ ξ vE
  set pu := phi2Inf a k N₂ L₂ K₂ ξ uE
  set pv := phi2Inf a k N₂ L₂ K₂ ξ vE
  set χu := chi2 a N₂ L₂ ξ uE η.1
  set χv := chi2 a N₂ L₂ ξ vE η.1
  set φu := phi2 a k N₂ L₂ K₂ ξ uE η.1
  set φv := phi2 a k N₂ L₂ K₂ ξ vE η.1
  have hLlo : ∀ x, L_m ≤ L₂ x := fun x ↦ (hL₂ x).1
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ hNm.le.trans (hN₂ x).1
  have hcu_pos : 0 < cu :=
    chi2Inf_pos hξ hLm hLlo hNnn (continuous_solidExt ξ u).continuousOn hcN₂ hcL₂
  have hcv_pos : 0 < cv :=
    chi2Inf_pos hξ hLm hLlo hNnn (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂
  have hχu_nn : 0 ≤ χu := chi2_nonneg η.2 fun x _ ↦ (hLm.trans_le (hLlo (uE x))).le
  have hχv_nn : 0 ≤ χv := chi2_nonneg η.2 fun x _ ↦ (hLm.trans_le (hLlo (vE x))).le
  have hχu_le : χu ≤ cu :=
    chi2_le_chi2Inf hξ η.2 hLm hLlo hNnn (continuous_solidExt ξ u).continuousOn hcN₂ hcL₂
  have hχv_le : χv ≤ cv :=
    chi2_le_chi2Inf hξ η.2 hLm hLlo hNnn (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂
  have hru : |χu / cu| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hχu_nn hcu_pos.le)]; exact (div_le_one hcu_pos).mpr hχu_le
  have hrv : |χv / cv| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hχv_nn hcv_pos.le)]; exact (div_le_one hcv_pos).mpr hχv_le
  have hpv_nn : 0 ≤ pv :=
    phi2Inf_nonneg hξ hLm hLlo hNnn hK₂ (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂ hcK₂
  have hpv_le : pv ≤ k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * α₀ ^ 2) := by
    have h1 := phi2Inf_le (a := a) (k := k) hξ hLm hLlo hNnn hK₂
      (continuous_solidExt ξ v).continuousOn hcN₂ hcL₂ hcK₂
    refine h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₀.le hαξ 2) (by positivity)
  have hp_fac : |-1 + pv| ≤ 1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2) := by
    calc |-1 + pv| ≤ |-1| + |pv| := abs_add_le (-1) pv
      _ = 1 + pv := by rw [abs_neg, abs_one, abs_of_nonneg hpv_nn]
      _ ≤ 1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2) := by
          linarith [show k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * α₀ ^ 2) =
            k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2) by ring]
  have htildePhi_le : tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ ≤
      tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ :=
    tildePhi2Rep_antitoneOn hKM hLM.le hLm.le hNM.le hNm.le hNt hLt hKt hα₀ hξ hαξ
  have hpu_diff : |pu - pv| ≤
      tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ * dist u v :=
    (abs_phi2Inf_sub_le ha hξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip u v).trans
      (mul_le_mul_of_nonneg_right htildePhi_le dist_nonneg)
  have hφ_diff : |φu - φv| ≤
      tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ * dist u v :=
    (abs_phi2_sub_le ha hξ η.2 hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip u v).trans
      (mul_le_mul_of_nonneg_right htildePhi_le dist_nonneg)
  have hχ_diff : |χu - χv| ≤ tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ * dist u v :=
    (abs_chi2_sub_le ha hξ η.2 hLm hNm hL₂ hN₂ hNLip hLLip u v).trans
      (mul_le_mul_of_nonneg_right
        (tildeChi2_le_tildeChi2Inf ha hNm hLM hLm hNM.le hNt hLt hξ) dist_nonneg)
  have hcu_diff : |cv - cu| ≤ tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ * dist u v := by
    rw [abs_sub_comm]
    exact abs_chi2Inf_sub_le ha hξ hLm hNm hL₂ hN₂ hNLip hLLip u v
  have hratio_eq : χu / cu - χv / cv = ((χu - χv) + (χv / cv) * (cv - cu)) / cu := by
    field_simp [hcu_pos.ne', hcv_pos.ne']; ring
  have hcu_ge : (1 - gaussianRatio (a * ξ * √(N_M / L_m))) / (L_M * ξ) ≤ cu :=
    chi2Inf_ge ha hξ hLm hNM hL₂ (fun x ↦ ⟨hNnn x, (hN₂ x).2⟩)
      (continuous_solidExt ξ u).continuousOn hcN₂ hcL₂
  have hg_pos : 0 < 1 - gaussianRatio (a * ξ * √(N_M / L_m)) := one_sub_gaussianRatio_pos _
  have hcu_inv : cu⁻¹ ≤ (L_M * ξ) / (1 - gaussianRatio (a * ξ * √(N_M / L_m))) :=
    (inv_anti₀ (div_pos hg_pos (mul_pos hLM hξ)) hcu_ge).trans_eq (inv_div _ _)
  have hratio_bd : |χu / cu - χv / cv| ≤
      ((2 * L_M * (gaussianRatio (a * ξ * √(N_m / L_M)) *
          (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)) /
        (L_m ^ 2 * (1 - gaussianRatio (a * ξ * √(N_M / L_m))))) * dist u v := by
    have hnum : |(χu - χv) + (χv / cv) * (cv - cu)| ≤
        2 * tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ * dist u v := by
      calc _ ≤ |χu - χv| + |χv / cv| * |cv - cu| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ * dist u v +
              1 * (tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ * dist u v) :=
            add_le_add hχ_diff (mul_le_mul hrv hcu_diff (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    have hident : 2 * tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ *
        ((L_M * ξ) / (1 - gaussianRatio (a * ξ * √(N_M / L_m)))) =
        (2 * L_M * (gaussianRatio (a * ξ * √(N_m / L_M)) *
          (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)) /
        (L_m ^ 2 * (1 - gaussianRatio (a * ξ * √(N_M / L_m)))) := by
      rw [tildeChi2Inf_def]; field_simp [hξ.ne', hLm.ne', hNm.ne', hg_pos.ne']
    rw [hratio_eq, abs_div, abs_of_pos hcu_pos, div_eq_mul_inv]
    calc _ ≤ (2 * tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ * dist u v) *
            ((L_M * ξ) / (1 - gaussianRatio (a * ξ * √(N_M / L_m)))) :=
          mul_le_mul hnum hcu_inv (inv_nonneg.mpr hcu_pos.le) ((abs_nonneg _).trans hnum)
      _ = (2 * tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ *
            ((L_M * ξ) / (1 - gaussianRatio (a * ξ * √(N_M / L_m))))) * dist u v := by ring
      _ = _ := by rw [hident]
  have hsplit : ((-1 + pu) * (χu / cu) - φu) - ((-1 + pv) * (χv / cv) - φv) =
      (pu - pv) * (χu / cu) + (-1 + pv) * (χu / cu - χv / cv) - (φu - φv) := by ring
  rw [hsplit]
  have htp_nn :
      0 ≤ tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ * dist u v :=
    (abs_nonneg _).trans hpu_diff
  calc _ ≤ |(pu - pv) * (χu / cu) + (-1 + pv) * (χu / cu - χv / cv)| + |φu - φv| :=
        abs_sub _ _
    _ ≤ |pu - pv| * |χu / cu| + |-1 + pv| * |χu / cu - χv / cv| + |φu - φv| :=
        add_le_add ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) le_rfl
    _ ≤ tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ * dist u v * 1 +
          (1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2)) *
            (((2 * L_M * (gaussianRatio (a * ξ * √(N_m / L_M)) *
              (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)) /
              (L_m ^ 2 * (1 - gaussianRatio (a * ξ * √(N_M / L_m))))) * dist u v) +
          tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ * dist u v :=
        add_le_add (add_le_add (mul_le_mul hpu_diff hru (abs_nonneg _) htp_nn)
          (mul_le_mul hp_fac hratio_bd (abs_nonneg _) (by positivity))) hφ_diff
    _ = epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ * dist u v := by
        rw [epsilon2Rep_def]; ring

/-- `solidOp` is a contraction whenever `epsilon2Rep ... α₀ ξ < 1`. -/
theorem contractingWith_solidOp_of_lt_one
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    ContractingWith
      (⟨epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ,
        epsilon2Rep_nonneg ha.le ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.le.trans ((hL₂ 0).1.trans (hL₂ 0).2)) hLm.le
          (hNm.le.trans ((hN₂ 0).1.trans (hN₂ 0).2)) hNm.le
          (by simpa using (abs_nonneg (N₂ 1 - N₂ 0)).trans (hNLip 1 0))
          (by simpa using (abs_nonneg (L₂ 1 - L₂ 0)).trans (hLLip 1 0))
          (by simpa using (abs_nonneg (K₂ 1 - K₂ 0)).trans (hKLip 1 0))
          (hα₀.le.trans hαξ)⟩ : ℝ≥0)
      (solidOp a k N₂ L₂ K₂ ξ (hα₀.trans_le hαξ) hLm (fun x ↦ (hL₂ x).1)
        (fun x ↦ hNm.le.trans (hN₂ x).1) hK₂
        (continuous_of_abs_sub_le hNLip) (continuous_of_abs_sub_le hLLip)
        (continuous_of_abs_sub_le hKLip)) :=
  ⟨NNReal.coe_lt_one.mp hεξ,
    lipschitzWith_solidOp ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip⟩

/-- `StefanJoule.solidOp` is a contraction on `StefanJoule.solidSpace ξ` for
`ξ ∈ [α₀, xiBar2Rep)`. -/
theorem contractingWith_solidOp
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (hzbar : ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) :
    ContractingWith
      (⟨epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ,
        epsilon2Rep_nonneg ha.le ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.le.trans ((hL₂ 0).1.trans (hL₂ 0).2)) hLm.le
          (hNm.le.trans ((hN₂ 0).1.trans (hN₂ 0).2)) hNm.le
          (by simpa using (abs_nonneg (N₂ 1 - N₂ 0)).trans (hNLip 1 0))
          (by simpa using (abs_nonneg (L₂ 1 - L₂ 0)).trans (hLLip 1 0))
          (by simpa using (abs_nonneg (K₂ 1 - K₂ 0)).trans (hKLip 1 0))
          (hα₀.le.trans hαξ)⟩ : ℝ≥0)
      (solidOp a k N₂ L₂ K₂ ξ (hα₀.trans_le hαξ) hLm (fun x ↦ (hL₂ x).1)
        (fun x ↦ hNm.le.trans (hN₂ x).1) hK₂
        (continuous_of_abs_sub_le hNLip) (continuous_of_abs_sub_le hLLip)
        (continuous_of_abs_sub_le hKLip)) :=
  contractingWith_solidOp_of_lt_one ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
    (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
      (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
      (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
      (lip_nonneg hLLip) hpos hε hαξ hzbar)

/-- Unique fixed point of `solidOp` in `solidSpace ξ`. -/
def solidFixedPt {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    solidSpace ξ :=
  (contractingWith_solidOp_of_lt_one ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
    hεξ).fixedPoint _

/-- `solidFixedPt` is a fixed point of `solidOp`. -/
theorem solidFixedPt_isFixedPt {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    solidOp a k N₂ L₂ K₂ ξ (hα₀.trans_le hαξ) hLm (fun x ↦ (hL₂ x).1)
        (fun x ↦ hNm.le.trans (hN₂ x).1) hK₂
        (continuous_of_abs_sub_le hNLip) (continuous_of_abs_sub_le hLLip)
        (continuous_of_abs_sub_le hKLip)
        (solidFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ) =
      solidFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ :=
  (contractingWith_solidOp_of_lt_one ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
    hεξ).fixedPoint_isFixedPt

/-- Existence and uniqueness of a fixed point of `StefanJoule.solidOp` in
`StefanJoule.solidSpace ξ`. -/
theorem existsUnique_solidOp_fixedPt
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    ∃! u : solidSpace ξ,
      solidOp a k N₂ L₂ K₂ ξ (hα₀.trans_le hαξ) hLm (fun x ↦ (hL₂ x).1)
        (fun x ↦ hNm.le.trans (hN₂ x).1) hK₂
        (continuous_of_abs_sub_le hNLip) (continuous_of_abs_sub_le hLLip)
        (continuous_of_abs_sub_le hKLip) u = u :=
  ⟨solidFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ,
    solidFixedPt_isFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ,
    fun _ hu ↦
      (contractingWith_solidOp_of_lt_one ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
        hεξ).fixedPoint_unique hu⟩

/-- Canonical solid-phase solution `u₂ : ℝ → ℝ` extended from `solidFixedPt`. -/
def solidSol {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) : ℝ → ℝ :=
  solidExt ξ (solidFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ)

/-- Defining formula for `solidSol`. -/
theorem solidSol_def {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ =
      solidExt ξ (solidFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ) := rfl

/-- `solidSol` vanishes at `ξ`. -/
theorem solidSol_self {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ ξ = 0 :=
  solidExt_self ξ _

/-- Global continuity of `solidSol`. -/
theorem solidSol_continuous {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    Continuous (solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ) :=
  continuous_solidExt ξ _

/-- `solidSol` tends to `-1` as `η → +∞`. -/
theorem solidSol_tendsto_atTop {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    Filter.Tendsto (solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ)
      Filter.atTop (𝓝 (-1)) :=
  tendsto_solidExt_atTop ξ _

/-- Integral equation satisfied by `solidSol` on `[ξ, ∞)`. -/
theorem solidSol_eq {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1) :
    ∀ η ∈ Set.Ici ξ,
      solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ η =
        (-1 + phi2Inf a k N₂ L₂ K₂ ξ
            (solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ)) *
          (chi2 a N₂ L₂ ξ (solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ) η /
            chi2Inf a N₂ L₂ ξ
              (solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ)) -
          phi2 a k N₂ L₂ K₂ ξ
            (solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ) η := by
  intro η hη
  have hfix := congr_arg (fun w : solidSpace ξ ↦ w.1 ⟨η, hη⟩)
    (solidFixedPt_isFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ)
  rw [solidOp_apply] at hfix
  rw [solidSol_def, solidExt_of_mem _ hη]
  exact hfix.symm

private lemma solidSpace_of_continuousOn_tendsto {ξ : ℝ} {v₂ : ℝ → ℝ}
    (hv_c : ContinuousOn v₂ (Set.Ici ξ)) (hv0 : v₂ ξ = 0)
    (hv_lim : Filter.Tendsto v₂ Filter.atTop (𝓝 (-1))) :
    ∃ v : solidSpace ξ, ∀ η ∈ Set.Ici ξ, solidExt ξ v η = v₂ η := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hv_lim 1 one_pos)
  set R : ℝ := max ξ M
  have hξR : ξ ≤ R := le_max_left ξ M
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨ξ, le_rfl, hξR⟩
    (hv_c.mono Set.Icc_subset_Ici_self).abs
  set B : ℝ := max |v₂ m| 2
  have hpt : ∀ η ∈ Set.Ici ξ, |v₂ η| ≤ B := fun η hη ↦ by
    by_cases hηR : η ≤ R
    · exact (hm ⟨hη, hηR⟩).trans (le_max_left _ _)
    · have h1 := hM η ((le_max_right ξ M).trans (not_le.mp hηR).le)
      rw [Real.dist_eq] at h1
      have h2 : |v₂ η| ≤ 2 := by
        calc |v₂ η| = |(v₂ η - (-1)) + (-1)| := by congr 1; ring
          _ ≤ |v₂ η - (-1)| + |-1| := abs_add_le _ _
          _ ≤ 1 + 1 := by linarith [show |(-1 : ℝ)| = 1 by norm_num]
          _ = 2 := by norm_num
      exact h2.trans (le_max_right _ _)
  have hbdd : ∀ x y : Set.Ici ξ, dist (v₂ x.1) (v₂ y.1) ≤ 2 * B := fun x y ↦ by
    rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hpt x.1 x.2, hpt y.1 y.2])
  let f_bcf := BoundedContinuousFunction.mkOfBound
    ⟨fun η : Set.Ici ξ ↦ v₂ η.1, continuousOn_iff_continuous_domRestrict.mp hv_c⟩ (2 * B) hbdd
  have hf_mem : f_bcf ∈ solidSet ξ := ⟨hv0, hv_lim.congr'
    (Filter.eventually_ge_atTop ξ |>.mono fun η hη ↦ (congrArg v₂ (max_eq_right hη)).symm)⟩
  refine ⟨⟨f_bcf, hf_mem⟩, fun η hη ↦ ?_⟩
  rw [solidExt_of_mem _ hη]; rfl

/-- Any continuous function on `[ξ, ∞)` tending to `-1` that solves the solid integral equation
agrees with `solidSol` on `[ξ, ∞)`. -/
theorem solidSol_eq_of_eq {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ : ℝ}
    {N₂ L₂ K₂ v₂ : ℝ → ℝ} (ha : 0 < a) (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hLm : 0 < L_m)
    (hNm : 0 < N_m) (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hεξ : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ξ < 1)
    (hv_c : ContinuousOn v₂ (Set.Ici ξ)) (hv_lim : Filter.Tendsto v₂ Filter.atTop (𝓝 (-1)))
    (hv_eq : ∀ η ∈ Set.Ici ξ, v₂ η = (-1 + phi2Inf a k N₂ L₂ K₂ ξ v₂) *
      (chi2 a N₂ L₂ ξ v₂ η / chi2Inf a N₂ L₂ ξ v₂) - phi2 a k N₂ L₂ K₂ ξ v₂ η) :
    ∀ η ∈ Set.Ici ξ,
      v₂ η = solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ η := by
  have hv0 : v₂ ξ = 0 := by
    have h := hv_eq ξ Set.self_mem_Ici
    rw [chi2_self, phi2_self, zero_div, mul_zero, sub_zero] at h
    exact h
  obtain ⟨v, hv⟩ := solidSpace_of_continuousOn_tendsto hv_c hv0 hv_lim
  have hv_fix : solidOp a k N₂ L₂ K₂ ξ (hα₀.trans_le hαξ) hLm (fun x ↦ (hL₂ x).1)
      (fun x ↦ hNm.le.trans (hN₂ x).1) hK₂
      (continuous_of_abs_sub_le hNLip) (continuous_of_abs_sub_le hLLip)
      (continuous_of_abs_sub_le hKLip) v = v := by
    ext η
    rw [solidOp_apply]
    have h1 : chi2 a N₂ L₂ ξ (solidExt ξ v) η.1 = chi2 a N₂ L₂ ξ v₂ η.1 :=
      chi2_congr (fun x hx ↦ hv x hx) η.2
    have h2 : phi2 a k N₂ L₂ K₂ ξ (solidExt ξ v) η.1 = phi2 a k N₂ L₂ K₂ ξ v₂ η.1 :=
      phi2_congr (fun x hx ↦ hv x hx) η.2
    have h3 : chi2Inf a N₂ L₂ ξ (solidExt ξ v) = chi2Inf a N₂ L₂ ξ v₂ :=
      chi2Inf_congr (fun x hx ↦ hv x hx)
    have h4 : phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ v) = phi2Inf a k N₂ L₂ K₂ ξ v₂ :=
      phi2Inf_congr (fun x hx ↦ hv x hx)
    rw [h1, h2, h3, h4, ← hv_eq η.1 η.2, ← hv η.1 η.2, solidExt_of_mem _ η.2]
  have hv_eq_fp : v = solidFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hεξ :=
    (contractingWith_solidOp_of_lt_one ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
      hεξ).fixedPoint_unique hv_fix
  intro η hη
  rw [← hv η hη, hv_eq_fp, solidSol_def]

/-! ### Parametric continuity on `(α₀, xiBar2Rep)` -/

private lemma integrableOn_const_div_add_sq_Ioi {α₀ C : ℝ} (hα₀ : 0 < α₀) (hC : 0 ≤ C) :
    IntegrableOn (fun x : ℝ ↦ C / (α₀ + x) ^ 2) (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C / α₀) 0
    (fun σ ↦ ?_) tendsto_id ?_
  · by_cases hσ : 0 ≤ σ
    · exact (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun x hx ↦ pow_ne_zero 2 (ne_of_gt
          (by dsimp only [Pi.add_apply, id_eq]; linarith [hx.1]))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · simp only [id_eq]
      rw [Set.Ioc_eq_empty_of_le (not_le.mp hσ).le]
      exact integrableOn_empty
  · refine Filter.eventually_ge_atTop 0 |>.mono fun σ hσ ↦ ?_
    have h_int : ∫ x in (0 : ℝ)..σ, ‖C / (α₀ + x) ^ 2‖ = C * (1 / α₀ - 1 / (α₀ + σ)) := by
      have hcon : ∫ x in (0 : ℝ)..σ, ‖C / (α₀ + x) ^ 2‖ = ∫ x in (0 : ℝ)..σ, C * ((α₀ + x) ^ 2)⁻¹ :=
        intervalIntegral.integral_congr fun x _ ↦ by
          rw [Real.norm_of_nonneg (div_nonneg hC (sq_nonneg _)), div_eq_mul_inv]
      rw [hcon, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun v : ℝ ↦ (v ^ 2)⁻¹) α₀,
        add_zero, integral_inv_sq hα₀ (by linarith)]
    dsimp only [id_eq]
    rw [h_int]
    have hsub : 1 / α₀ - 1 / (α₀ + σ) ≤ 1 / α₀ := by
      linarith [one_div_pos.mpr (by linarith : 0 < α₀ + σ)]
    exact (mul_le_mul_of_nonneg_left hsub hC).trans_eq (by ring)

private lemma continuousOn_intervalIntegral_param_upper {s : Set ℝ} {M B : ℝ}
    {f : ℝ → ℝ → ℝ} (hM : 0 ≤ M)
    (hf : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2) (s ×ˢ Set.Icc 0 M))
    (hf_bd : ∀ p ∈ s, ∀ t ∈ Set.Icc 0 M, |f p t| ≤ B) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ t in 0..q.2, f q.1 t) (s ×ˢ Set.Icc 0 M) := by
  intro ⟨p₀, y₀⟩ ⟨hp₀, hy₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_y₀ : ContinuousOn (fun p ↦ ∫ t in 0..y₀, f p t) s :=
    continuousOn_intervalIntegral_param (hf.mono (Set.prod_mono_right
      (by rw [Set.uIcc_of_le hy₀.1]; exact Set.Icc_subset_Icc_right hy₀.2)))
  have hU1 : {q : ℝ × ℝ | dist (∫ t in 0..y₀, f q.1 t) (∫ t in 0..y₀, f p₀ t) < ε / 2} ∈
      𝓝[s ×ˢ Set.Icc 0 M] (p₀, y₀) := by
    have h1 := (Metric.tendsto_nhds.mp (hcont_y₀ p₀ hp₀).tendsto) (ε / 2) (half_pos hε)
    rw [nhdsWithin_prod_eq]
    exact Filter.mem_prod_iff.mpr ⟨_, h1, Set.univ, Filter.univ_mem, fun _ h ↦ h.1⟩
  have hU2 : {q : ℝ × ℝ | (B + 1) * |q.2 - y₀| < ε / 2} ∈ 𝓝[s ×ˢ Set.Icc 0 M] (p₀, y₀) := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ (B + 1) * |q.2 - y₀|) :=
      continuous_const.mul (continuous_abs.comp (continuous_snd.sub continuous_const))
    exact nhdsWithin_le_nhds
      ((isOpen_lt hc continuous_const).mem_nhds (by simp [half_pos hε]))
  filter_upwards [Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem hU1 hU2)]
    with ⟨p, y⟩ ⟨⟨hp, hy⟩, h1, h2⟩
  simp only [Set.mem_ofPred_eq] at h1 h2
  dsimp only at ⊢
  rw [Real.dist_eq] at h1
  have hi : IntervalIntegrable (f p) volume 0 M :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hp, ht⟩).intervalIntegrable_of_Icc hM
  have hi0 : IntervalIntegrable (f p) volume 0 y₀ := hi.mono_set
    (by rw [Set.uIcc_of_le hy₀.1, Set.uIcc_of_le hM]; exact Set.Icc_subset_Icc_right hy₀.2)
  have hiy : IntervalIntegrable (f p) volume 0 y := hi.mono_set
    (by rw [Set.uIcc_of_le hy.1, Set.uIcc_of_le hM]; exact Set.Icc_subset_Icc_right hy.2)
  have hiy0 : IntervalIntegrable (f p) volume y₀ y := hi.mono_set
    (Set.uIcc_subset_Icc ⟨(min_le_left 0 M).trans hy₀.1, hy₀.2.trans (le_max_right 0 M)⟩
      ⟨(min_le_left 0 M).trans hy.1, hy.2.trans (le_max_right 0 M)⟩)
  have hsub : (∫ t in 0..y, f p t) - (∫ t in 0..y₀, f p t) = ∫ t in y₀..y, f p t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hi0 hiy0]
  have htail : |∫ t in y₀..y, f p t| ≤ B * |y - y₀| := by
    have hnorm0 : ‖∫ t in y₀..y, f p t‖ ≤ B * |y - y₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact hf_bd p hp t (Set.uIcc_subset_Icc hy₀ hy (Set.uIoc_subset_uIcc ht))
    simpa only [Real.norm_eq_abs] using hnorm0
  rw [Real.dist_eq]
  calc |(∫ t in 0..y, f p t) - (∫ t in 0..y₀, f p₀ t)|
      = |((∫ t in 0..y₀, f p t) - (∫ t in 0..y₀, f p₀ t)) +
          ((∫ t in 0..y, f p t) - (∫ t in 0..y₀, f p t))| := by congr 1; ring
    _ ≤ |(∫ t in 0..y₀, f p t) - (∫ t in 0..y₀, f p₀ t)| +
          |(∫ t in 0..y, f p t) - (∫ t in 0..y₀, f p t)| := abs_add_le _ _
    _ = |(∫ t in 0..y₀, f p t) - (∫ t in 0..y₀, f p₀ t)| + |∫ t in y₀..y, f p t| := by rw [hsub]
    _ < ε / 2 + (B + 1) * |y - y₀| := by
        have hle1 : B * |y - y₀| ≤ (B + 1) * |y - y₀| := by nlinarith [abs_nonneg (y - y₀)]
        linarith
    _ < ε := by linarith

private lemma continuousOn_solidExt_zero_param {s : Set ℝ} {v : ℝ → solidSpace 0}
    (hv : ContinuousOn v s) :
    ContinuousOn (fun q : ℝ × ℝ ↦ solidExt 0 (v q.1) q.2) (s ×ˢ Set.univ) := by
  intro ⟨ξ₀, x₀⟩ ⟨hξ₀, _⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.mp (hv ξ₀ hξ₀).tendsto) (ε / 2) (half_pos hε)
  have h2 := (Metric.tendsto_nhds.mp ((continuous_solidExt 0 (v ξ₀)).tendsto x₀))
    (ε / 2) (half_pos hε)
  have hm1 : {q : ℝ × ℝ | dist (v q.1) (v ξ₀) < ε / 2} ∈ 𝓝[s ×ˢ Set.univ] (ξ₀, x₀) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.mem_prod_iff.mpr ⟨_, h1, Set.univ, Filter.univ_mem, fun _ h ↦ h.1⟩
  have hm2 : {q : ℝ × ℝ | dist (solidExt 0 (v ξ₀) q.2) (solidExt 0 (v ξ₀) x₀) < ε / 2} ∈
      𝓝[s ×ˢ Set.univ] (ξ₀, x₀) :=
    nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      ((continuous_solidExt 0 (v ξ₀)).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (half_pos hε))))
  filter_upwards [Filter.inter_mem hm1 hm2] with ⟨ξ, x⟩ ⟨hξ, hx⟩
  simp only [Set.mem_ofPred_eq] at hξ hx
  have hd : dist (solidExt 0 (v ξ) x) (solidExt 0 (v ξ₀) x) ≤ dist (v ξ) (v ξ₀) := by
    rw [Real.dist_eq]; exact abs_solidExt_sub_le 0 (v ξ) (v ξ₀) x
  exact (dist_triangle (solidExt 0 (v ξ) x) (solidExt 0 (v ξ₀) x)
    (solidExt 0 (v ξ₀) x₀)).trans_lt (by linarith)

private lemma intervalIntegral_shift_left (f : ℝ → ℝ) (ξ x : ℝ) :
    ∫ v in ξ..ξ + x, f v = ∫ t in (0 : ℝ)..x, f (ξ + t) := by
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left f ξ (a := 0) (b := x)).symm

private noncomputable def shiftE (a : ℝ) (N₂ L₂ : ℝ → ℝ) (u : ℝ → ℝ) (ξ x : ℝ) : ℝ :=
  Real.exp (-2 * a ^ 2 * ∫ t in 0..x, (ξ + t) * (N₂ (u t) / L₂ (u t)))

private noncomputable def shiftG (a : ℝ) (N₂ L₂ : ℝ → ℝ) (v : ℝ → solidSpace 0) (ξ x : ℝ) : ℝ :=
  shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x / ((ξ + x) ^ 2 * L₂ (solidExt 0 (v ξ) x))

private noncomputable def shiftH (a : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (v : ℝ → solidSpace 0) (ξ x : ℝ) :
    ℝ :=
  shiftG a N₂ L₂ v ξ x *
    ∫ y in 0..x, K₂ (solidExt 0 (v ξ) y) / ((ξ + y) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)

private lemma integE2_untranslate {a : ℝ} {N₂ L₂ : ℝ → ℝ} (ξ : ℝ) (u₀ : solidSpace 0) (x : ℝ) :
    integE2 a N₂ L₂ ξ (solidExt ξ (untranslateSolid ξ u₀)) (ξ + x) =
      shiftE a N₂ L₂ (solidExt 0 u₀) ξ x := by
  rw [integE2_def, shiftE]; congr 2
  rw [intervalIntegral_shift_left]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [solidExt_untranslateSolid]

private lemma shiftE_le_one {a L_m : ℝ} {N₂ L₂ u : ℝ → ℝ} {ξ x : ℝ} (hξ : 0 ≤ ξ) (hx : 0 ≤ x)
    (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y) :
    shiftE a N₂ L₂ u ξ x ≤ 1 := by
  rw [shiftE, Real.exp_le_one_iff]
  have hi : 0 ≤ ∫ t in 0..x, (ξ + t) * (N₂ (u t) / L₂ (u t)) :=
    intervalIntegral.integral_nonneg hx fun t ht ↦
      mul_nonneg (by linarith [ht.1]) (div_nonneg (hN₂ _) (hLm.trans_le (hL₂ _)).le)
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) hi

private lemma shiftE_div_le_one {a L_m : ℝ} {N₂ L₂ u : ℝ → ℝ} {ξ y x : ℝ}
    (hξ : 0 ≤ ξ) (hy : 0 ≤ y) (hyx : y ≤ x) (hLm : 0 < L_m) (hL₂ : ∀ z, L_m ≤ L₂ z)
    (hN₂ : ∀ z, 0 ≤ N₂ z) (hc : Continuous u) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    shiftE a N₂ L₂ u ξ x / shiftE a N₂ L₂ u ξ y ≤ 1 := by
  have hLpos : ∀ z, 0 < L₂ z := fun z ↦ hLm.trans_le (hL₂ z)
  have hf : Continuous (fun t ↦ (ξ + t) * (N₂ (u t) / L₂ (u t))) :=
    (continuous_const.add continuous_id).mul ((hcN₂.comp hc).div (hcL₂.comp hc)
      fun _ ↦ (hLpos _).ne')
  rw [shiftE, shiftE, ← Real.exp_sub, Real.exp_le_one_iff]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 y) (hf.intervalIntegrable (μ := volume) y x)
  have hdiff : (∫ t in 0..x, (ξ + t) * (N₂ (u t) / L₂ (u t))) -
      (∫ t in 0..y, (ξ + t) * (N₂ (u t) / L₂ (u t))) =
      ∫ t in y..x, (ξ + t) * (N₂ (u t) / L₂ (u t)) := by linarith
  have hi : 0 ≤ ∫ t in y..x, (ξ + t) * (N₂ (u t) / L₂ (u t)) :=
    intervalIntegral.integral_nonneg hyx fun t ht ↦
      mul_nonneg (by linarith [ht.1]) (div_nonneg (hN₂ _) (hLpos _).le)
  rw [show -2 * a ^ 2 * (∫ t in 0..x, (ξ + t) * (N₂ (u t) / L₂ (u t))) -
      -2 * a ^ 2 * (∫ t in 0..y, (ξ + t) * (N₂ (u t) / L₂ (u t))) =
      (-2 * a ^ 2) * ((∫ t in 0..x, (ξ + t) * (N₂ (u t) / L₂ (u t))) -
        (∫ t in 0..y, (ξ + t) * (N₂ (u t) / L₂ (u t)))) by ring, hdiff]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) hi

private lemma continuousOn_shiftE_param {a L_m N_M α₀ b : ℝ} {N₂ L₂ : ℝ → ℝ}
    {v : ℝ → solidSpace 0} {M : ℝ} (hM : 0 ≤ M) (hα₀ : 0 < α₀) (hLm : 0 < L_m)
    (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hv : ContinuousOn v (Set.Icc α₀ b)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ shiftE a N₂ L₂ (solidExt 0 (v q.1)) q.1 q.2)
      (Set.Icc α₀ b ×ˢ Set.Icc 0 M) := by
  have hLpos : ∀ y, 0 < L₂ y := fun y ↦ hLm.trans_le (hL₂ y)
  have hu : ContinuousOn (fun q : ℝ × ℝ ↦ solidExt 0 (v q.1) q.2) (Set.Icc α₀ b ×ˢ Set.Icc 0 M) :=
    (continuousOn_solidExt_zero_param hv).mono (Set.prod_mono_right (Set.subset_univ _))
  have hf_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ (q.1 + q.2) * (N₂ (solidExt 0 (v q.1) q.2) / L₂ (solidExt 0 (v q.1) q.2)))
      (Set.Icc α₀ b ×ˢ Set.Icc 0 M) :=
    (continuousOn_fst.add continuousOn_snd).mul
      ((hcN₂.comp_continuousOn hu).div (hcL₂.comp_continuousOn hu) fun _ _ ↦ (hLpos _).ne')
  have hf_bd : ∀ ξ ∈ Set.Icc α₀ b, ∀ t ∈ Set.Icc 0 M,
      |(ξ + t) * (N₂ (solidExt 0 (v ξ) t) / L₂ (solidExt 0 (v ξ) t))| ≤ (b + M) * (N_M / L_m) := by
    intro ξ hξ t ht
    have h1 : 0 ≤ ξ + t := by linarith [hα₀.le.trans hξ.1, ht.1]
    have h2 : ξ + t ≤ b + M := by linarith [hξ.2, ht.2]
    have h3 : |N₂ (solidExt 0 (v ξ) t) / L₂ (solidExt 0 (v ξ) t)| ≤ N_M / L_m := by
      have hNt := hN₂ (solidExt 0 (v ξ) t)
      rw [abs_of_nonneg (div_nonneg hNt.1 (hLpos _).le)]
      exact div_le_div₀ (hNt.1.trans hNt.2) hNt.2 hLm (hL₂ _)
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul h2 h3 (abs_nonneg _) (by linarith [hα₀.le.trans hξ.1, hξ.2, hM])
  have hint := continuousOn_intervalIntegral_param_upper hM hf_cont hf_bd
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hint)

private lemma chi2_untranslate {a : ℝ} {N₂ L₂ : ℝ → ℝ} (ξ : ℝ) (v : ℝ → solidSpace 0) (σ : ℝ) :
    chi2 a N₂ L₂ ξ (solidExt ξ (untranslateSolid ξ (v ξ))) (ξ + σ) =
      ∫ x in 0..σ, shiftG a N₂ L₂ v ξ x := by
  rw [chi2_def, intervalIntegral_shift_left]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [shiftG, integE2_untranslate, solidExt_untranslateSolid]

private lemma phi2_untranslate {a k : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} (ξ : ℝ) (v : ℝ → solidSpace 0)
    (σ : ℝ) :
    phi2 a k N₂ L₂ K₂ ξ (solidExt ξ (untranslateSolid ξ (v ξ))) (ξ + σ) =
      k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ x in 0..σ, shiftH a N₂ L₂ K₂ v ξ x := by
  rw [phi2_def]; congr 1
  rw [intervalIntegral_shift_left]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [shiftH, shiftG, integE2_untranslate, solidExt_untranslateSolid]
  congr 1
  rw [intervalIntegral_shift_left]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    rw [integE2_untranslate, solidExt_untranslateSolid]

private lemma continuous_shiftE {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {v : ℝ → solidSpace 0} {ξ : ℝ}
    (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    Continuous (shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ) := by
  have hu : Continuous (solidExt 0 (v ξ)) := continuous_solidExt 0 (v ξ)
  exact Real.continuous_exp.comp (continuous_const.mul (intervalIntegral.continuous_primitive
    (fun a b ↦ ((continuous_const.add continuous_id).mul ((hcN₂.comp hu).div (hcL₂.comp hu)
      fun _ ↦ (hLm.trans_le (hL₂ _)).ne')).intervalIntegrable a b) 0))

private lemma shiftG_continuousOn_Ioi {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {v : ℝ → solidSpace 0}
    {ξ : ℝ} (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    ContinuousOn (shiftG a N₂ L₂ v ξ) (Set.Ioi 0) := by
  have hLpos : ∀ y, 0 < L₂ y := fun y ↦ hLm.trans_le (hL₂ y)
  have hu : Continuous (solidExt 0 (v ξ)) := continuous_solidExt 0 (v ξ)
  have hE : Continuous (shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ) :=
    continuous_shiftE hLm hL₂ hcN₂ hcL₂
  exact (hE.continuousOn).div
    (((continuousOn_const.add continuousOn_id).pow 2).mul (hcL₂.comp hu).continuousOn)
    fun x hx ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt (by linarith [Set.mem_Ioi.mp hx])))
      (hLpos _).ne'

private lemma shiftH_continuousOn_Ioi {a L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {v : ℝ → solidSpace 0}
    {ξ : ℝ} (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    ContinuousOn (shiftH a N₂ L₂ K₂ v ξ) (Set.Ioi 0) := by
  have hu : Continuous (solidExt 0 (v ξ)) := continuous_solidExt 0 (v ξ)
  have hE : Continuous (shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ) :=
    continuous_shiftE hLm hL₂ hcN₂ hcL₂
  have hg_ext : Continuous (fun y ↦ K₂ (solidExt 0 (v ξ) y) /
      ((max (ξ / 2) (ξ + y)) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)) :=
    (hcK₂.comp hu).div (((continuous_const.max (continuous_const.add continuous_id)).pow 2).mul hE)
      fun y ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt (by linarith [le_max_left (ξ / 2) (ξ + y)])))
        (Real.exp_pos _).ne'
  have hI_ext : Continuous (fun x ↦ ∫ y in 0..x, K₂ (solidExt 0 (v ξ) y) /
      ((max (ξ / 2) (ξ + y)) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_ext.intervalIntegrable a b) 0
  have hI : ContinuousOn (fun x ↦ ∫ y in 0..x, K₂ (solidExt 0 (v ξ) y) /
      ((ξ + y) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)) (Set.Ioi 0) := by
    refine hI_ext.continuousOn.congr fun x hx ↦ ?_
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (Set.mem_Ioi.mp hx).le] at hy
    rw [max_eq_right (by linarith [hy.1])]
  exact (shiftG_continuousOn_Ioi hξ hLm hL₂ hcN₂ hcL₂).mul hI

private lemma shiftG_abs_le {a L_m ξ₀ : ℝ} {N₂ L₂ : ℝ → ℝ} {v : ℝ → solidSpace 0} {ξ x : ℝ}
    (hξ₀ : 0 < ξ₀) (hξ : ξ₀ ≤ ξ) (hx : 0 ≤ x) (hLm : 0 < L_m)
    (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y) :
    |shiftG a N₂ L₂ v ξ x| ≤ (1 / L_m) / (ξ₀ + x) ^ 2 := by
  have hLpos : ∀ y, 0 < L₂ y := fun y ↦ hLm.trans_le (hL₂ y)
  have hE1 : shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x ≤ 1 :=
    shiftE_le_one (hξ₀.le.trans hξ) hx hLm hL₂ hN₂
  have hnn : 0 ≤ shiftG a N₂ L₂ v ξ x :=
    div_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (hLpos _).le)
  rw [abs_of_nonneg hnn, shiftG]
  calc _ ≤ 1 / ((ξ₀ + x) ^ 2 * L_m) :=
        div_le_div₀ zero_le_one hE1 (mul_pos (sq_pos_of_pos (by linarith)) hLm)
          (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) (hL₂ _) hLm.le
            (sq_nonneg _))
    _ = (1 / L_m) / (ξ₀ + x) ^ 2 := by simp only [div_eq_mul_inv, mul_inv]; ring

private lemma shiftH_abs_le {a K_M L_m ξ₀ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {v : ℝ → solidSpace 0}
    {ξ x : ℝ} (hξ₀ : 0 < ξ₀) (hξ : ξ₀ ≤ ξ) (hx : 0 ≤ x) (hLm : 0 < L_m)
    (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y) (hK₂ : ∀ y, 0 ≤ K₂ y ∧ K₂ y ≤ K_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    |shiftH a N₂ L₂ K₂ v ξ x| ≤ (K_M / (L_m * ξ₀)) / (ξ₀ + x) ^ 2 := by
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  have hLpos : ∀ y, 0 < L₂ y := fun y ↦ hLm.trans_le (hL₂ y)
  have hu : Continuous (solidExt 0 (v ξ)) := continuous_solidExt 0 (v ξ)
  have hE : Continuous (shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ) :=
    continuous_shiftE hLm hL₂ hcN₂ hcL₂
  have hK_cont : ContinuousOn (fun y ↦ K₂ (solidExt 0 (v ξ) y) /
      ((ξ + y) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)) (Set.Icc 0 x) :=
    (hcK₂.comp hu).continuousOn.div
      (((continuousOn_const.add continuousOn_id).pow 2).mul hE.continuousOn)
      fun y hy ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt (by linarith [hy.1]))) (Real.exp_pos _).ne'
  have hi_l : IntervalIntegrable (fun y ↦ shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x *
      (K₂ (solidExt 0 (v ξ) y) / ((ξ + y) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)))
      volume 0 x := (hK_cont.intervalIntegrable_of_Icc hx).const_mul _
  have hi_r : IntervalIntegrable (fun y : ℝ ↦ K_M / (ξ₀ + y) ^ 2) volume 0 x :=
    (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun y hy ↦ pow_ne_zero 2 (ne_of_gt
        (by dsimp only [Pi.add_apply, id_eq]; linarith [hy.1]))).intervalIntegrable_of_Icc hx
  have hinner_le : shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x *
      ∫ y in 0..x, K₂ (solidExt 0 (v ξ) y) /
        ((ξ + y) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y) ≤ K_M / ξ₀ := by
    rw [← intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral.integral_mono_on hx hi_l hi_r fun y hy ↦ by
      have hEd := shiftE_div_le_one (hξ₀.le.trans hξ) hy.1 hy.2 hLm hL₂ hN₂ hu hcN₂ hcL₂ (a := a)
      have hK_nn : 0 ≤ K₂ (solidExt 0 (v ξ) y) := (hK₂ _).1
      calc shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x *
            (K₂ (solidExt 0 (v ξ) y) / ((ξ + y) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y))
          = (K₂ (solidExt 0 (v ξ) y) *
              (shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x /
                shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)) / (ξ + y) ^ 2 := by
              field_simp [(Real.exp_pos _).ne']
        _ ≤ K_M / (ξ₀ + y) ^ 2 :=
              div_le_div₀ hKM ((mul_le_of_le_one_right hK_nn hEd).trans (hK₂ _).2)
                (sq_pos_of_pos (by linarith [hy.1]))
                (pow_le_pow_left₀ (by linarith [hy.1]) (by linarith [hy.1]) 2)
    have h2 : ∫ y in 0..x, K_M / (ξ₀ + y) ^ 2 = K_M * (1 / ξ₀ - 1 / (ξ₀ + x)) := by
      rw [show (fun y : ℝ ↦ K_M / (ξ₀ + y) ^ 2) = fun y ↦ K_M * ((ξ₀ + y) ^ 2)⁻¹ by
        ext y; rw [div_eq_mul_inv], intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ (t ^ 2)⁻¹) ξ₀, add_zero,
        integral_inv_sq hξ₀ (by linarith)]
    have hsub : 1 / ξ₀ - 1 / (ξ₀ + x) ≤ 1 / ξ₀ := by
      linarith [one_div_pos.mpr (by linarith : 0 < ξ₀ + x)]
    exact h1.trans (h2 ▸ (mul_le_mul_of_nonneg_left hsub hKM).trans_eq (by ring))
  have hnn : 0 ≤ shiftH a N₂ L₂ K₂ v ξ x := mul_nonneg
    (div_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (hLpos _).le))
    (intervalIntegral.integral_nonneg hx fun y hy ↦
      div_nonneg (hK₂ _).1 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  rw [abs_of_nonneg hnn, shiftH, shiftG]
  calc _ = (shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x *
            ∫ y in 0..x, K₂ (solidExt 0 (v ξ) y) /
              ((ξ + y) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ y)) /
          ((ξ + x) ^ 2 * L₂ (solidExt 0 (v ξ) x)) := by ring
    _ ≤ (K_M / ξ₀) / ((ξ₀ + x) ^ 2 * L_m) :=
          div_le_div₀ (by positivity) hinner_le (mul_pos (sq_pos_of_pos (by linarith)) hLm)
            (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) (hL₂ _) hLm.le
              (sq_nonneg _))
    _ = (K_M / (L_m * ξ₀)) / (ξ₀ + x) ^ 2 := by simp only [div_eq_mul_inv, mul_inv]; ring

private lemma shiftG_integrableOn_Ioi {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {v : ℝ → solidSpace 0}
    {ξ : ℝ} (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    IntegrableOn (shiftG a N₂ L₂ v ξ) (Set.Ioi 0) :=
  (integrableOn_const_div_add_sq_Ioi hξ (C := 1 / L_m) (by positivity)).mono'
    ((shiftG_continuousOn_Ioi hξ hLm hL₂ hcN₂ hcL₂).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact shiftG_abs_le hξ le_rfl (Set.mem_Ioi.mp hx).le hLm hL₂ hN₂)

private lemma shiftH_integrableOn_Ioi {a K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {v : ℝ → solidSpace 0}
    {ξ : ℝ} (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y)
    (hK₂ : ∀ y, 0 ≤ K₂ y ∧ K₂ y ≤ K_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) :
    IntegrableOn (shiftH a N₂ L₂ K₂ v ξ) (Set.Ioi 0) := by
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  exact (integrableOn_const_div_add_sq_Ioi hξ (C := K_M / (L_m * ξ)) (by positivity)).mono'
    ((shiftH_continuousOn_Ioi hξ hLm hL₂ hcN₂ hcL₂ hcK₂).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact shiftH_abs_le hξ le_rfl (Set.mem_Ioi.mp hx).le hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂)

private lemma chi2Inf_untranslate {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {v : ℝ → solidSpace 0}
    {ξ : ℝ} (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    chi2Inf a N₂ L₂ ξ (solidExt ξ (untranslateSolid ξ (v ξ))) =
      ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ x := by
  have hint := shiftG_integrableOn_Ioi (a := a) hξ hLm hL₂ hN₂ hcN₂ hcL₂ (v := v)
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id
  have h2 := (tendsto_chi2_atTop hξ hLm hL₂ hN₂
    (continuous_solidExt ξ (untranslateSolid ξ (v ξ))).continuousOn hcN₂ hcL₂ (a := a)).comp
    (Filter.tendsto_atTop_add_const_left Filter.atTop ξ Filter.tendsto_id)
  have h2' : Filter.Tendsto (fun σ : ℝ ↦ ∫ x in 0..σ, shiftG a N₂ L₂ v ξ x) Filter.atTop
      (𝓝 (chi2Inf a N₂ L₂ ξ (solidExt ξ (untranslateSolid ξ (v ξ))))) :=
    h2.congr fun σ ↦ by
      dsimp only [Function.comp_apply, id_eq]; exact chi2_untranslate ξ v σ
  exact tendsto_nhds_unique h2' h1

private lemma phi2Inf_untranslate {a k K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {v : ℝ → solidSpace 0}
    {ξ : ℝ} (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y)
    (hK₂ : ∀ y, 0 ≤ K₂ y ∧ K₂ y ≤ K_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) :
    phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ (untranslateSolid ξ (v ξ))) =
      k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ x := by
  have hint := shiftH_integrableOn_Ioi (a := a) hξ hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂ (v := v)
  have h1 := (intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id).const_mul
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))
  have h2 := (tendsto_phi2_atTop hξ hLm hL₂ hN₂ hK₂
    (continuous_solidExt ξ (untranslateSolid ξ (v ξ))).continuousOn hcN₂ hcL₂ hcK₂
    (a := a) (k := k)).comp (Filter.tendsto_atTop_add_const_left Filter.atTop ξ Filter.tendsto_id)
  have h2' : Filter.Tendsto (fun σ : ℝ ↦ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ x in 0..σ, shiftH a N₂ L₂ K₂ v ξ x) Filter.atTop
      (𝓝 (phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ (untranslateSolid ξ (v ξ))))) :=
    h2.congr fun σ ↦ by
      dsimp only [Function.comp_apply, id_eq]; exact phi2_untranslate ξ v σ
  exact tendsto_nhds_unique h2' h1

private lemma continuousOn_shiftG_at_x {a L_m N_M α₀ b : ℝ} {N₂ L₂ : ℝ → ℝ}
    {v : ℝ → solidSpace 0} {x : ℝ} (hx : 0 < x) (hα₀ : 0 < α₀) (hLm : 0 < L_m)
    (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hv : ContinuousOn v (Set.Icc α₀ b)) :
    ContinuousOn (fun ξ ↦ shiftG a N₂ L₂ v ξ x) (Set.Icc α₀ b) := by
  have hLpos : ∀ y, 0 < L₂ y := fun y ↦ hLm.trans_le (hL₂ y)
  have hE : ContinuousOn (fun ξ ↦ shiftE a N₂ L₂ (solidExt 0 (v ξ)) ξ x) (Set.Icc α₀ b) :=
    (continuousOn_shiftE_param hx.le hα₀ hLm hL₂ hN₂ hcN₂ hcL₂ hv).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun ξ hξ ↦ ⟨hξ, by dsimp only [id_eq]; exact ⟨hx.le, le_rfl⟩⟩
  have hu : ContinuousOn (fun ξ ↦ solidExt 0 (v ξ) x) (Set.Icc α₀ b) :=
    (continuousOn_solidExt_zero_param hv).comp
      (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦ ⟨hξ, trivial⟩
  exact hE.div (((continuousOn_id.add continuousOn_const).pow 2).mul (hcL₂.comp_continuousOn hu))
    fun ξ hξ ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt (by linarith [hα₀.trans_le hξ.1, hx])))
      (hLpos _).ne'

private lemma continuousOn_shiftH_at_x {a L_m N_M α₀ b : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    {v : ℝ → solidSpace 0} {x : ℝ} (hx : 0 < x) (hα₀ : 0 < α₀) (hLm : 0 < L_m)
    (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (hv : ContinuousOn v (Set.Icc α₀ b)) :
    ContinuousOn (fun ξ ↦ shiftH a N₂ L₂ K₂ v ξ x) (Set.Icc α₀ b) := by
  have hE := continuousOn_shiftE_param (a := a) hx.le hα₀ hLm hL₂ hN₂ hcN₂ hcL₂ hv
  have hu : ContinuousOn (fun q : ℝ × ℝ ↦ solidExt 0 (v q.1) q.2) (Set.Icc α₀ b ×ˢ Set.Icc 0 x) :=
    (continuousOn_solidExt_zero_param hv).mono (Set.prod_mono_right (Set.subset_univ _))
  have hker : ContinuousOn (fun q : ℝ × ℝ ↦ K₂ (solidExt 0 (v q.1) q.2) /
      ((q.1 + q.2) ^ 2 * shiftE a N₂ L₂ (solidExt 0 (v q.1)) q.1 q.2))
      (Set.Icc α₀ b ×ˢ Set.uIcc 0 x) := by
    rw [Set.uIcc_of_le hx.le]
    exact (hcK₂.comp_continuousOn hu).div
      (((continuousOn_fst.add continuousOn_snd).pow 2).mul hE)
      fun q hq ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt (by linarith [hq.1.1, hq.2.1])))
        (Real.exp_pos _).ne'
  exact (continuousOn_shiftG_at_x hx hα₀ hLm hL₂ hN₂ hcN₂ hcL₂ hv).mul
    (continuousOn_intervalIntegral_param hker)

private lemma continuousOn_shiftG_Ioi_param {a L_m N_M α₀ b : ℝ} {N₂ L₂ : ℝ → ℝ}
    {v : ℝ → solidSpace 0} (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y)
    (hN₂ : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hv : ContinuousOn v (Set.Icc α₀ b)) :
    ContinuousOn (fun ξ ↦ ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ x) (Set.Icc α₀ b) :=
  continuousOn_integral_Ioi_param
    (fun ξ hξ ↦ (shiftG_continuousOn_Ioi (hα₀.trans_le hξ.1) hLm hL₂ hcN₂
      hcL₂).aestronglyMeasurable measurableSet_Ioi)
    (fun ξ hξ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact shiftG_abs_le hα₀ hξ.1 (Set.mem_Ioi.mp hx).le hLm hL₂ fun y ↦ (hN₂ y).1)
    (integrableOn_const_div_add_sq_Ioi hα₀ (C := 1 / L_m) (by positivity))
    (fun ξ₀ hξ₀ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      continuousOn_shiftG_at_x hx hα₀ hLm hL₂ hN₂ hcN₂ hcL₂ hv ξ₀ hξ₀)

private lemma continuousOn_shiftG_sub_Ioi_param {a L_m N_M α₀ b ξ₀ : ℝ} {N₂ L₂ : ℝ → ℝ}
    {v : ℝ → solidSpace 0} (hα₀ : 0 < α₀) (hξ₀ : ξ₀ ∈ Set.Icc α₀ b) (hLm : 0 < L_m)
    (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hv : ContinuousOn v (Set.Icc α₀ b)) :
    ContinuousOn (fun ξ ↦ ∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀ x|)
      (Set.Icc α₀ b) :=
  continuousOn_integral_Ioi_param
    (fun ξ hξ ↦ ((shiftG_continuousOn_Ioi (hα₀.trans_le hξ.1) hLm hL₂ hcN₂ hcL₂).sub
      (shiftG_continuousOn_Ioi (hα₀.trans_le hξ₀.1) hLm hL₂ hcN₂
        hcL₂)).abs.aestronglyMeasurable measurableSet_Ioi)
    (fun ξ hξ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := shiftG_abs_le hα₀ hξ.1 (Set.mem_Ioi.mp hx).le hLm hL₂ (fun y ↦ (hN₂ y).1)
        (a := a) (v := v)
      have h2 := shiftG_abs_le hα₀ hξ₀.1 (Set.mem_Ioi.mp hx).le hLm hL₂ (fun y ↦ (hN₂ y).1)
        (a := a) (v := v)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by simp only [div_eq_mul_inv]; ring)))
    (integrableOn_const_div_add_sq_Ioi hα₀ (C := 2 * (1 / L_m)) (by positivity))
    (fun ξ₁ hξ₁ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      ((continuousOn_shiftG_at_x hx hα₀ hLm hL₂ hN₂ hcN₂ hcL₂ hv ξ₁ hξ₁).sub
        continuousWithinAt_const).abs)

private lemma continuousOn_shiftH_Ioi_param {a K_M L_m N_M α₀ b : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    {v : ℝ → solidSpace 0} (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hL₂ : ∀ y, L_m ≤ L₂ y)
    (hN₂ : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M) (hK₂ : ∀ y, 0 ≤ K₂ y ∧ K₂ y ≤ K_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (hv : ContinuousOn v (Set.Icc α₀ b)) :
    ContinuousOn (fun ξ ↦ ∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ x) (Set.Icc α₀ b) := by
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  exact continuousOn_integral_Ioi_param
    (fun ξ hξ ↦ (shiftH_continuousOn_Ioi (hα₀.trans_le hξ.1) hLm hL₂ hcN₂ hcL₂
      hcK₂).aestronglyMeasurable measurableSet_Ioi)
    (fun ξ hξ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact shiftH_abs_le hα₀ hξ.1 (Set.mem_Ioi.mp hx).le hLm hL₂ (fun y ↦ (hN₂ y).1)
        hK₂ hcN₂ hcL₂ hcK₂)
    (integrableOn_const_div_add_sq_Ioi hα₀ (C := K_M / (L_m * α₀)) (by positivity))
    (fun ξ₀ hξ₀ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      continuousOn_shiftH_at_x hx hα₀ hLm hL₂ hN₂ hcN₂ hcL₂ hcK₂ hv ξ₀ hξ₀)

private lemma continuousOn_shiftH_sub_Ioi_param {a K_M L_m N_M α₀ b ξ₀ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    {v : ℝ → solidSpace 0} (hα₀ : 0 < α₀) (hξ₀ : ξ₀ ∈ Set.Icc α₀ b) (hLm : 0 < L_m)
    (hL₂ : ∀ y, L_m ≤ L₂ y) (hN₂ : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M)
    (hK₂ : ∀ y, 0 ≤ K₂ y ∧ K₂ y ≤ K_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) (hv : ContinuousOn v (Set.Icc α₀ b)) :
    ContinuousOn (fun ξ ↦ ∫ x in Set.Ioi 0, |shiftH a N₂ L₂ K₂ v ξ x -
        shiftH a N₂ L₂ K₂ v ξ₀ x|) (Set.Icc α₀ b) := by
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  exact continuousOn_integral_Ioi_param
    (fun ξ hξ ↦ ((shiftH_continuousOn_Ioi (hα₀.trans_le hξ.1) hLm hL₂ hcN₂ hcL₂ hcK₂).sub
      (shiftH_continuousOn_Ioi (hα₀.trans_le hξ₀.1) hLm hL₂ hcN₂ hcL₂
        hcK₂)).abs.aestronglyMeasurable measurableSet_Ioi)
    (fun ξ hξ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := shiftH_abs_le hα₀ hξ.1 (Set.mem_Ioi.mp hx).le hLm hL₂ (fun y ↦ (hN₂ y).1)
        hK₂ hcN₂ hcL₂ hcK₂ (a := a) (v := v)
      have h2 := shiftH_abs_le hα₀ hξ₀.1 (Set.mem_Ioi.mp hx).le hLm hL₂ (fun y ↦ (hN₂ y).1)
        hK₂ hcN₂ hcL₂ hcK₂ (a := a) (v := v)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by simp only [div_eq_mul_inv]; ring)))
    (integrableOn_const_div_add_sq_Ioi hα₀ (C := 2 * (K_M / (L_m * α₀))) (by positivity))
    (fun ξ₁ hξ₁ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      ((continuousOn_shiftH_at_x hx hα₀ hLm hL₂ hN₂ hcN₂ hcL₂ hcK₂ hv ξ₁ hξ₁).sub
        continuousWithinAt_const).abs)

private lemma abs_integral_sub_le_Ioi {f g : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0)) :
    |(∫ x in 0..σ, f x) - (∫ x in 0..σ, g x)| ≤ ∫ x in Set.Ioi 0, |f x - g x| := by
  have hi_f : IntervalIntegrable f volume 0 σ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mpr (hf.mono_set Set.Ioc_subset_Ioi_self)
  have hi_g : IntervalIntegrable g volume 0 σ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mpr (hg.mono_set Set.Ioc_subset_Ioi_self)
  rw [← intervalIntegral.integral_sub hi_f hi_g]
  have hnorm0 : ‖∫ x in 0..σ, (f x - g x)‖ ≤ ∫ x in 0..σ, ‖f x - g x‖ :=
    intervalIntegral.norm_integral_le_integral_norm hσ
  have hnorm : |∫ x in 0..σ, (f x - g x)| ≤ ∫ x in 0..σ, |f x - g x| := by
    simpa only [Real.norm_eq_abs] using hnorm0
  calc |∫ x in 0..σ, (f x - g x)| ≤ ∫ x in 0..σ, |f x - g x| := hnorm
    _ = ∫ x in Set.Ioc 0 σ, |f x - g x| := intervalIntegral.integral_of_le hσ
    _ ≤ ∫ x in Set.Ioi 0, |f x - g x| :=
        MeasureTheory.integral_mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
          (ae_of_all _ fun _ ↦ abs_nonneg _) (hf.sub hg).abs

private lemma continuousWithinAt_Ico_of_Icc {α : Type*} {F : ℝ → α} [TopologicalSpace α]
    {a c ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Set.Ico a c)
    (hcont : ∀ b ∈ Set.Ioo ξ₀ c, ContinuousOn F (Set.Icc a b)) :
    ContinuousWithinAt F (Set.Ico a c) ξ₀ := by
  set b : ℝ := (ξ₀ + c) / 2
  have hb : b ∈ Set.Ioo ξ₀ c :=
    ⟨by dsimp only [b]; linarith [hξ₀.2], by dsimp only [b]; linarith [hξ₀.2]⟩
  have h1 := (hcont b hb) ξ₀ ⟨hξ₀.1, hb.1.le⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb.1)] with ξ hξ hξb
  exact ⟨hξ.1, hξb.le⟩

private def shiftSolidOp (a k K_M L_m : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (hLm : 0 < L_m)
    (hLlo : ∀ x, L_m ≤ L₂ x) (hNnn : ∀ x, 0 ≤ N₂ x) (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (ξ : ℝ) (u₀ : solidSpace 0) : solidSpace 0 :=
  if hξ : 0 < ξ then
    translateSolid ξ (solidOp a k N₂ L₂ K₂ ξ hξ hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂
      (untranslateSolid ξ u₀))
  else u₀

private lemma abs_shiftSolidOp_sub_le {a k K_M L_m N_M α₀ b ξ₀' ξ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hLlo : ∀ x, L_m ≤ L₂ x)
    (hN₂ : ∀ x, 0 ≤ N₂ x ∧ N₂ x ≤ N_M) (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂)
    (hξ₀' : ξ₀' ∈ Set.Icc α₀ b) (hξ : ξ ∈ Set.Icc α₀ b) (u₀ : solidSpace 0)
    (hc₀_pos : 0 < ∫ x in Set.Ioi 0, shiftG a N₂ L₂ (fun _ ↦ u₀) ξ₀' x)
    (hc_ge : (∫ x in Set.Ioi 0, shiftG a N₂ L₂ (fun _ ↦ u₀) ξ₀' x) / 2 ≤
      ∫ x in Set.Ioi 0, shiftG a N₂ L₂ (fun _ ↦ u₀) ξ x)
    (σ : Set.Ici (0 : ℝ)) :
    |(shiftSolidOp a k K_M L_m N₂ L₂ K₂ hLm hLlo (fun x ↦ (hN₂ x).1) hK₂ hcN₂ hcL₂ hcK₂
          ξ u₀).1 σ -
        (shiftSolidOp a k K_M L_m N₂ L₂ K₂ hLm hLlo (fun x ↦ (hN₂ x).1) hK₂ hcN₂ hcL₂ hcK₂
          ξ₀' u₀).1 σ| ≤
      |k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
          (∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ (fun _ ↦ u₀) ξ x) -
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
          (∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ (fun _ ↦ u₀) ξ₀' x)| +
        (1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * α₀ ^ 2)) *
          (((∫ x in Set.Ioi 0,
              |shiftG a N₂ L₂ (fun _ ↦ u₀) ξ x - shiftG a N₂ L₂ (fun _ ↦ u₀) ξ₀' x|) +
            |(∫ x in Set.Ioi 0, shiftG a N₂ L₂ (fun _ ↦ u₀) ξ₀' x) -
              ∫ x in Set.Ioi 0, shiftG a N₂ L₂ (fun _ ↦ u₀) ξ x|) /
          ((∫ x in Set.Ioi 0, shiftG a N₂ L₂ (fun _ ↦ u₀) ξ₀' x) / 2)) +
        k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
          ∫ x in Set.Ioi 0,
            |shiftH a N₂ L₂ K₂ (fun _ ↦ u₀) ξ x - shiftH a N₂ L₂ K₂ (fun _ ↦ u₀) ξ₀' x| := by
  let v : ℝ → solidSpace 0 := fun _ ↦ u₀
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ (hN₂ x).1
  have hKM : 0 ≤ K_M := (hK₂ 0).1.trans (hK₂ 0).2
  have hξ₀'_pos : 0 < ξ₀' := hα₀.trans_le hξ₀'.1
  have hξ_pos : 0 < ξ := hα₀.trans_le hξ.1
  have hT_eq : ∀ ξ' (hξ' : 0 < ξ'),
      (shiftSolidOp a k K_M L_m N₂ L₂ K₂ hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂ ξ' u₀).1 σ =
        (-1 + k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
            (∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ' x)) *
          ((∫ x in 0..σ.1, shiftG a N₂ L₂ v ξ' x) /
            (∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ' x)) -
          k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * (∫ x in 0..σ.1, shiftH a N₂ L₂ K₂ v ξ' x) := by
    intro ξ' hξ'
    simp only [shiftSolidOp, dite_eq_left hξ', translateSolid_apply, solidOp_apply]
    change (-1 + phi2Inf a k N₂ L₂ K₂ ξ' (solidExt ξ' (untranslateSolid ξ' (v ξ')))) *
        (chi2 a N₂ L₂ ξ' (solidExt ξ' (untranslateSolid ξ' (v ξ'))) (ξ' + σ.1) /
          chi2Inf a N₂ L₂ ξ' (solidExt ξ' (untranslateSolid ξ' (v ξ')))) -
        phi2 a k N₂ L₂ K₂ ξ' (solidExt ξ' (untranslateSolid ξ' (v ξ'))) (ξ' + σ.1) = _
    rw [chi2Inf_untranslate hξ' hLm hLlo hNnn hcN₂ hcL₂,
      phi2Inf_untranslate hξ' hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂,
      chi2_untranslate, phi2_untranslate]
  rw [hT_eq ξ hξ_pos, hT_eq ξ₀' hξ₀'_pos]
  set c₀ : ℝ := ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ₀' x
  set cξ : ℝ := ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ x
  set p₀ : ℝ := k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ₀' x
  set pξ : ℝ := k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ x
  set P_bd : ℝ := k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * α₀ ^ 2)
  set χξ : ℝ := ∫ x in 0..σ.1, shiftG a N₂ L₂ v ξ x
  set χ₀ : ℝ := ∫ x in 0..σ.1, shiftG a N₂ L₂ v ξ₀' x
  set φξ : ℝ := k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ x in 0..σ.1, shiftH a N₂ L₂ K₂ v ξ x
  set φ₀ : ℝ := k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ x in 0..σ.1, shiftH a N₂ L₂ K₂ v ξ₀' x
  have hcξ_pos : 0 < cξ := lt_of_lt_of_le (half_pos hc₀_pos) hc_ge
  have hp₀_nn : 0 ≤ p₀ := by
    dsimp only [p₀]
    rw [← phi2Inf_untranslate hξ₀'_pos hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂ (a := a) (k := k)
      (v := v)]
    exact phi2Inf_nonneg hξ₀'_pos hLm hLlo hNnn hK₂
      (continuous_solidExt ξ₀' (untranslateSolid ξ₀' u₀)).continuousOn hcN₂ hcL₂ hcK₂
  have hp₀_le : p₀ ≤ P_bd := by
    dsimp only [p₀, P_bd]
    rw [← phi2Inf_untranslate hξ₀'_pos hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂ (a := a) (k := k)
      (v := v)]
    have h1 := phi2Inf_le hξ₀'_pos hLm hLlo hNnn hK₂
      (continuous_solidExt ξ₀' (untranslateSolid ξ₀' u₀)).continuousOn hcN₂ hcL₂ hcK₂
      (a := a) (k := k)
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₀.le hξ₀'.1 2) (by positivity)))
  have hχ₀_nn : 0 ≤ χ₀ := by
    dsimp only [χ₀]; rw [← chi2_untranslate]
    exact chi2_nonneg (le_add_of_nonneg_right σ.2) fun _ _ ↦ (hLm.trans_le (hLlo _)).le
  have hχ₀_le : χ₀ ≤ c₀ := by
    dsimp only [χ₀, c₀]
    rw [← chi2_untranslate, ← chi2Inf_untranslate hξ₀'_pos hLm hLlo hNnn hcN₂ hcL₂]
    exact chi2_le_chi2Inf hξ₀'_pos (le_add_of_nonneg_right σ.2) hLm hLlo hNnn
      (continuous_solidExt ξ₀' (untranslateSolid ξ₀' u₀)).continuousOn hcN₂ hcL₂
  have hχξ_nn : 0 ≤ χξ := by
    dsimp only [χξ]; rw [← chi2_untranslate]
    exact chi2_nonneg (le_add_of_nonneg_right σ.2) fun _ _ ↦ (hLm.trans_le (hLlo _)).le
  have hχξ_le : χξ ≤ cξ := by
    dsimp only [χξ, cξ]
    rw [← chi2_untranslate, ← chi2Inf_untranslate hξ_pos hLm hLlo hNnn hcN₂ hcL₂]
    exact chi2_le_chi2Inf hξ_pos (le_add_of_nonneg_right σ.2) hLm hLlo hNnn
      (continuous_solidExt ξ (untranslateSolid ξ u₀)).continuousOn hcN₂ hcL₂
  have hrξ : |χξ / cξ| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hχξ_nn hcξ_pos.le)]; exact (div_le_one hcξ_pos).mpr hχξ_le
  have hr₀ : |χ₀ / c₀| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hχ₀_nn hc₀_pos.le)]; exact (div_le_one hc₀_pos).mpr hχ₀_le
  have h_p0_fac : |-1 + p₀| ≤ 1 + P_bd := by
    calc |-1 + p₀| ≤ |-1| + |p₀| := abs_add_le (-1) p₀
      _ = 1 + p₀ := by rw [abs_neg, abs_one, abs_of_nonneg hp₀_nn]
      _ ≤ 1 + P_bd := by linarith
  have hχ_diff : |χξ - χ₀| ≤
      ∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀' x| :=
    abs_integral_sub_le_Ioi σ.2
      (shiftG_integrableOn_Ioi hξ_pos hLm hLlo hNnn hcN₂ hcL₂)
      (shiftG_integrableOn_Ioi hξ₀'_pos hLm hLlo hNnn hcN₂ hcL₂)
  have hφ_diff : |φξ - φ₀| ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ x in Set.Ioi 0, |shiftH a N₂ L₂ K₂ v ξ x - shiftH a N₂ L₂ K₂ v ξ₀' x| := by
    have hk_nn : 0 ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) := by positivity
    dsimp only [φξ, φ₀]
    rw [← mul_sub, abs_mul, abs_of_nonneg hk_nn]
    exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_Ioi σ.2
      (shiftH_integrableOn_Ioi hξ_pos hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂)
      (shiftH_integrableOn_Ioi hξ₀'_pos hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂)) hk_nn
  have hratio_eq : χξ / cξ - χ₀ / c₀ = ((χξ - χ₀) + (χ₀ / c₀) * (c₀ - cξ)) / cξ := by
    field_simp [hcξ_pos.ne', hc₀_pos.ne']; ring
  have hratio_bd : |χξ / cξ - χ₀ / c₀| ≤
      ((∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀' x|) + |c₀ - cξ|) /
        (c₀ / 2) := by
    rw [hratio_eq, abs_div, abs_of_pos hcξ_pos]
    have hnum : |(χξ - χ₀) + (χ₀ / c₀) * (c₀ - cξ)| ≤
        (∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀' x|) + |c₀ - cξ| :=
      calc _ ≤ |χξ - χ₀| + |χ₀ / c₀| * |c₀ - cξ| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ (∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀' x|) +
              1 * |c₀ - cξ| := by gcongr
        _ = _ := by rw [one_mul]
    exact div_le_div₀ (by positivity) hnum (half_pos hc₀_pos) hc_ge
  have hsplit : (-1 + pξ) * (χξ / cξ) - φξ - ((-1 + p₀) * (χ₀ / c₀) - φ₀) =
      (pξ - p₀) * (χξ / cξ) + (-1 + p₀) * (χξ / cξ - χ₀ / c₀) - (φξ - φ₀) := by ring
  rw [hsplit]
  calc _ ≤ |(pξ - p₀) * (χξ / cξ) + (-1 + p₀) * (χξ / cξ - χ₀ / c₀)| + |φξ - φ₀| := abs_sub _ _
    _ ≤ |pξ - p₀| * |χξ / cξ| + |-1 + p₀| * |χξ / cξ - χ₀ / c₀| + |φξ - φ₀| := by
        gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ |pξ - p₀| * 1 + (1 + P_bd) *
          (((∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀' x|) + |c₀ - cξ|) /
            (c₀ / 2)) +
          k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
            ∫ x in Set.Ioi 0, |shiftH a N₂ L₂ K₂ v ξ x - shiftH a N₂ L₂ K₂ v ξ₀' x| := by
        gcongr
    _ = _ := by dsimp only [pξ, p₀, cξ, c₀, P_bd]; ring

private lemma continuousOn_shiftSolidOp_param {a k K_M L_m N_M α₀ b : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hLlo : ∀ x, L_m ≤ L₂ x)
    (hN₂ : ∀ x, 0 ≤ N₂ x ∧ N₂ x ≤ N_M) (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) (u₀ : solidSpace 0) :
    ContinuousOn
      (fun ξ ↦ shiftSolidOp a k K_M L_m N₂ L₂ K₂ hLm hLlo (fun x ↦ (hN₂ x).1) hK₂
        hcN₂ hcL₂ hcK₂ ξ u₀)
      (Set.Icc α₀ b) := by
  intro ξ₀' hξ₀'
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε_pos
  let v : ℝ → solidSpace 0 := fun _ ↦ u₀
  have hv_cont : ContinuousOn v (Set.Icc α₀ b) := continuousOn_const
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ (hN₂ x).1
  have hξ₀'_pos : 0 < ξ₀' := hα₀.trans_le hξ₀'.1
  set c₀ : ℝ := ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ₀' x
  have hc₀_pos : 0 < c₀ := by
    have heq := chi2Inf_untranslate hξ₀'_pos hLm hLlo hNnn hcN₂ hcL₂ (a := a) (v := v)
    dsimp only [c₀]
    rw [← heq]
    exact chi2Inf_pos hξ₀'_pos hLm hLlo hNnn
      (continuous_solidExt ξ₀' (untranslateSolid ξ₀' u₀)).continuousOn hcN₂ hcL₂
  set p₀ : ℝ := k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ₀' x
  set P_bd : ℝ := k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m * α₀ ^ 2)
  have hc_cont := continuousOn_shiftG_Ioi_param (a := a) (N_M := N_M) hα₀ hLm hLlo hN₂ hcN₂
    hcL₂ hv_cont
  have hp_cont := (continuousOn_shiftH_Ioi_param (a := a) (N_M := N_M) hα₀ hLm hLlo hN₂ hK₂
    hcN₂ hcL₂ hcK₂ hv_cont).const_mul (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))
  have hDG_cont := continuousOn_shiftG_sub_Ioi_param (a := a) (N_M := N_M) hα₀ hξ₀' hLm hLlo
    hN₂ hcN₂ hcL₂ hv_cont
  have hDH_cont := continuousOn_shiftH_sub_Ioi_param (a := a) (N_M := N_M) hα₀ hξ₀' hLm hLlo
    hN₂ hK₂ hcN₂ hcL₂ hcK₂ hv_cont
  let err : ℝ → ℝ := fun ξ ↦
    |k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * (∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ x) - p₀| +
      (1 + P_bd) * (((∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀' x|) +
        |c₀ - ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ x|) / (c₀ / 2)) +
      k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        ∫ x in Set.Ioi 0, |shiftH a N₂ L₂ K₂ v ξ x - shiftH a N₂ L₂ K₂ v ξ₀' x|
  have herr_cont : ContinuousWithinAt err (Set.Icc α₀ b) ξ₀' := by
    have h1 : ContinuousWithinAt (fun ξ ↦
        |k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
          (∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ v ξ x) - p₀|)
        (Set.Icc α₀ b) ξ₀' := ((hp_cont ξ₀' hξ₀').sub continuousWithinAt_const).abs
    have h2 : ContinuousWithinAt (fun ξ ↦ (1 + P_bd) *
        (((∫ x in Set.Ioi 0, |shiftG a N₂ L₂ v ξ x - shiftG a N₂ L₂ v ξ₀' x|) +
          |c₀ - ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ x|) / (c₀ / 2))) (Set.Icc α₀ b) ξ₀' :=
      continuousWithinAt_const.mul (((hDG_cont ξ₀' hξ₀').add
        ((continuousWithinAt_const.sub (hc_cont ξ₀' hξ₀')).abs)).div_const _)
    have h3 := (hDH_cont ξ₀' hξ₀').const_mul (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2))
    exact (h1.add h2).add h3
  have herr0 : err ξ₀' = 0 := by simp [err, p₀, c₀]
  have h_err_lt : ∀ᶠ ξ in 𝓝[Set.Icc α₀ b] ξ₀', err ξ < ε / 2 := by
    have h := Metric.tendsto_nhds.mp herr_cont.tendsto (ε / 2) (half_pos hε_pos)
    refine h.mono fun ξ hξ ↦ ?_
    rw [herr0, Real.dist_eq, sub_zero] at hξ
    exact (le_abs_self _).trans_lt hξ
  have h_c_ge : ∀ᶠ ξ in 𝓝[Set.Icc α₀ b] ξ₀', c₀ / 2 ≤ ∫ x in Set.Ioi 0, shiftG a N₂ L₂ v ξ x := by
    have h := Metric.tendsto_nhds.mp (hc_cont ξ₀' hξ₀').tendsto (c₀ / 2) (half_pos hc₀_pos)
    refine h.mono fun ξ hξ ↦ ?_
    rw [Real.dist_eq] at hξ
    linarith [abs_sub_le_iff.mp hξ.le |>.2]
  filter_upwards [self_mem_nhdsWithin, h_err_lt, h_c_ge] with ξ hξ herr_lt hc_ge
  rw [Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_le (half_pos hε_pos).le).mpr (fun σ ↦ ?_) |>.trans_lt
    (half_lt_self hε_pos)
  rw [Real.dist_eq]
  exact (abs_shiftSolidOp_sub_le ha hα₀ hLm hLlo hN₂ hK₂ hcN₂ hcL₂ hcK₂ hξ₀' hξ u₀ hc₀_pos
    hc_ge σ).trans herr_lt.le

/-- Parametric continuity of the translated solid-phase fixed point `ξ ↦ translateSolid ξ u₂(ξ)`
on `[α₀, xiBar2Rep)`. -/
theorem continuousOn_solidSol_translate
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    {F : ℝ → solidSpace 0}
    (hF : ∀ ξ (hαξ : α₀ ≤ ξ)
      (hzbar : ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀),
      F ξ = translateSolid ξ (solidFixedPt ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
        (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
          (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
          (by simpa using (abs_nonneg (L₂ 1 - L₂ 0)).trans (hLLip 1 0))
          hpos hε hαξ hzbar))) :
    ContinuousOn F (Set.Ico α₀ (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)) := by
  obtain ⟨hcN₂, hcL₂, hcK₂, hLM, hNM, hKM, hNt, hLt, hKt⟩ :=
    solid_bounds_pos hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
  have hLlo : ∀ x, L_m ≤ L₂ x := fun x ↦ (hL₂ x).1
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ hNm.le.trans (hN₂ x).1
  have hN₂' : ∀ y, 0 ≤ N₂ y ∧ N₂ y ≤ N_M := fun y ↦ ⟨hNnn y, (hN₂ y).2⟩
  set xiBar := xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀
  let T := shiftSolidOp a k K_M L_m N₂ L₂ K₂ hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂
  intro ξ₀ hξ₀
  refine continuousWithinAt_Ico_of_Icc hξ₀ fun b hb ↦ ?_
  have hαb : α₀ ≤ b := hξ₀.1.trans hb.1.le
  have hεb_lt : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ b < 1 :=
    epsilon2Rep_lt_one ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε hαb hb.2
  have hεb_nn : 0 ≤ epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ b :=
    epsilon2Rep_nonneg ha.le hKM hLM.le hLm.le hNM.le hNm.le hNt hLt hKt (hα₀.le.trans hαb)
  let K : ℝ≥0 := ⟨epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ b, hεb_nn⟩
  refine continuousOn_fixedPt_of_param (T := T) (K := K) (NNReal.coe_lt_one.mp hεb_lt)
    (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
    (fun u₀ ↦ continuousOn_shiftSolidOp_param ha hα₀ hLm hLlo hN₂' hK₂ hcN₂ hcL₂ hcK₂ u₀)
  · have hξ_pos : 0 < ξ := hα₀.trans_le hξ.1
    refine LipschitzWith.of_dist_le_mul fun u₀ v₀ ↦ ?_
    change dist (T ξ u₀) (T ξ v₀) ≤
      epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ b * dist u₀ v₀
    simp only [T, shiftSolidOp, dite_eq_left hξ_pos, dist_translateSolid]
    have hLip_op := (lipschitzWith_solidOp (k := k) ha hα₀ hξ.1 hLm hNm hL₂ hN₂ hK₂ hNLip hLLip
      hKLip).dist_le_mul (untranslateSolid ξ u₀) (untranslateSolid ξ v₀)
    rw [dist_untranslateSolid] at hLip_op
    have hmono := (strictMonoOn_epsilon2Rep (k := k) (Ntilde₂ := Ntilde₂) (Ktilde₂ := Ktilde₂)
      ha hα₀ hKM hLM hLm hNM hNm hLt hpos).monotoneOn hξ.1 hαb hξ.2
    exact hLip_op.trans (mul_le_mul_of_nonneg_right hmono dist_nonneg)
  · have hξ_pos : 0 < ξ := hα₀.trans_le hξ.1
    have hξbar : ξ < xiBar := hξ.2.trans_lt hb.2
    change T ξ (F ξ) = F ξ
    simp only [T, shiftSolidOp, dite_eq_left hξ_pos, hF ξ hξ.1 hξbar,
      untranslateSolid_translateSolid, solidFixedPt_isFixedPt]

/-- Parametric continuity of `ξ ↦ chi2Inf ... ξ (solidSol ...)` on `[α₀, xiBar2Rep)`. -/
theorem continuousOn_chi2Inf_solidSol
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    {U : ℝ → ℝ → ℝ}
    (hU : ∀ ξ (hαξ : α₀ ≤ ξ)
      (hzbar : ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀),
      ∀ η ∈ Set.Ici ξ, U ξ η = solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
        (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
          (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
          (by simpa using (abs_nonneg (L₂ 1 - L₂ 0)).trans (hLLip 1 0))
          hpos hε hαξ hzbar) η) :
    ContinuousOn (fun ξ ↦ chi2Inf a N₂ L₂ ξ (U ξ))
      (Set.Ico α₀ (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)) := by
  obtain ⟨hcN₂, hcL₂, _, hLM, hNM, hKM, _, hLt, _⟩ :=
    solid_bounds_pos hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
  have hLlo : ∀ x, L_m ≤ L₂ x := fun x ↦ (hL₂ x).1
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ hNm.le.trans (hN₂ x).1
  set xiBar := xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀
  let F : ℝ → solidSpace 0 := fun ξ ↦
    if h : α₀ ≤ ξ ∧ ξ < xiBar then
      translateSolid ξ (solidFixedPt ha hα₀ h.1 hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
        (epsilon2Rep_lt_one ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε h.1 h.2))
    else solidWitness 0
  have hF_cont : ContinuousOn F (Set.Ico α₀ xiBar) :=
    continuousOn_solidSol_translate ha hα₀ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hpos hε
      fun ξ hαξ hzbar ↦ dite_eq_left ⟨hαξ, hzbar⟩
  intro ξ₀ hξ₀
  refine continuousWithinAt_Ico_of_Icc hξ₀ fun b hb ↦ ?_
  have hcont_I : ContinuousOn (fun ξ ↦ ∫ x in Set.Ioi 0, shiftG a N₂ L₂ F ξ x) (Set.Icc α₀ b) :=
    continuousOn_shiftG_Ioi_param (N_M := N_M) hα₀ hLm hLlo
      (fun y ↦ ⟨hNnn y, (hN₂ y).2⟩) hcN₂ hcL₂
      (hF_cont.mono fun ξ hξ ↦ ⟨hξ.1, hξ.2.trans_lt hb.2⟩)
  refine hcont_I.congr fun ξ hξ ↦ ?_
  have hξ_pos : 0 < ξ := hα₀.trans_le hξ.1
  have hξbar : ξ < xiBar := hξ.2.trans_lt hb.2
  dsimp only
  rw [← chi2Inf_untranslate hξ_pos hLm hLlo hNnn hcN₂ hcL₂ (a := a) (v := F)]
  refine chi2Inf_congr fun η hη ↦ ?_
  have hFξ : F ξ = translateSolid ξ (solidFixedPt ha hα₀ hξ.1 hLm hNm hL₂ hN₂ hK₂ hNLip hLLip
      hKLip (epsilon2Rep_lt_one ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε hξ.1 hξbar)) :=
    dite_eq_left ⟨hξ.1, hξbar⟩
  rw [hFξ, untranslateSolid_translateSolid, ← solidSol_def, hU ξ hξ.1 hξbar η hη]

/-- Parametric continuity of `ξ ↦ phi2Inf ... ξ (solidSol ...)` on `[α₀, xiBar2Rep)`. -/
theorem continuousOn_phi2Inf_solidSol
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ} {N₂ L₂ K₂ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₂ : ∀ x, L_m ≤ L₂ x ∧ L₂ x ≤ L_M) (hN₂ : ∀ x, N_m ≤ N₂ x ∧ N₂ x ≤ N_M)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M)
    (hNLip : ∀ x y, |N₂ x - N₂ y| ≤ Ntilde₂ * |x - y|)
    (hLLip : ∀ x y, |L₂ x - L₂ y| ≤ Ltilde₂ * |x - y|)
    (hKLip : ∀ x y, |K₂ x - K₂ y| ≤ Ktilde₂ * |x - y|)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    {U : ℝ → ℝ → ℝ}
    (hU : ∀ ξ (hαξ : α₀ ≤ ξ)
      (hzbar : ξ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀),
      ∀ η ∈ Set.Ici ξ, U ξ η = solidSol ha hα₀ hαξ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
        (epsilon2Rep_lt_one ha hα₀ ((hK₂ 0).1.trans (hK₂ 0).2)
          (hLm.trans_le ((hL₂ 0).1.trans (hL₂ 0).2)) hLm
          (hNm.trans_le ((hN₂ 0).1.trans (hN₂ 0).2)) hNm
          (by simpa using (abs_nonneg (L₂ 1 - L₂ 0)).trans (hLLip 1 0))
          hpos hε hαξ hzbar) η) :
    ContinuousOn (fun ξ ↦ phi2Inf a k N₂ L₂ K₂ ξ (U ξ))
      (Set.Ico α₀ (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)) := by
  obtain ⟨hcN₂, hcL₂, hcK₂, hLM, hNM, hKM, _, hLt, _⟩ :=
    solid_bounds_pos hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
  have hLlo : ∀ x, L_m ≤ L₂ x := fun x ↦ (hL₂ x).1
  have hNnn : ∀ x, 0 ≤ N₂ x := fun x ↦ hNm.le.trans (hN₂ x).1
  set xiBar := xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀
  let F : ℝ → solidSpace 0 := fun ξ ↦
    if h : α₀ ≤ ξ ∧ ξ < xiBar then
      translateSolid ξ (solidFixedPt ha hα₀ h.1 hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip
        (epsilon2Rep_lt_one ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε h.1 h.2))
    else solidWitness 0
  have hF_cont : ContinuousOn F (Set.Ico α₀ xiBar) :=
    continuousOn_solidSol_translate ha hα₀ hLm hNm hL₂ hN₂ hK₂ hNLip hLLip hKLip hpos hε
      fun ξ hαξ hzbar ↦ dite_eq_left ⟨hαξ, hzbar⟩
  intro ξ₀ hξ₀
  refine continuousWithinAt_Ico_of_Icc hξ₀ fun b hb ↦ ?_
  have hcont_I : ContinuousOn (fun ξ ↦ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
      ∫ x in Set.Ioi 0, shiftH a N₂ L₂ K₂ F ξ x) (Set.Icc α₀ b) :=
    (continuousOn_shiftH_Ioi_param (N_M := N_M) hα₀ hLm hLlo
      (fun y ↦ ⟨hNnn y, (hN₂ y).2⟩) hK₂ hcN₂ hcL₂ hcK₂
      (hF_cont.mono fun ξ hξ ↦ ⟨hξ.1, hξ.2.trans_lt hb.2⟩)).const_mul _
  refine hcont_I.congr fun ξ hξ ↦ ?_
  have hξ_pos : 0 < ξ := hα₀.trans_le hξ.1
  have hξbar : ξ < xiBar := hξ.2.trans_lt hb.2
  dsimp only
  rw [← phi2Inf_untranslate hξ_pos hLm hLlo hNnn hK₂ hcN₂ hcL₂ hcK₂ (a := a) (k := k) (v := F)]
  refine phi2Inf_congr fun η hη ↦ ?_
  have hFξ : F ξ = translateSolid ξ (solidFixedPt ha hα₀ hξ.1 hLm hNm hL₂ hN₂ hK₂ hNLip hLLip
      hKLip (epsilon2Rep_lt_one ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε hξ.1 hξbar)) :=
    dite_eq_left ⟨hξ.1, hξbar⟩
  rw [hFξ, untranslateSolid_translateSolid, ← solidSol_def, hU ξ hξ.1 hξbar η hη]

end StefanJoule
end Papers.arxiv_2311_03165

end
