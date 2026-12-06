module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Gabor Orosz, Aaron D.
   Ames, "On the Safety of Connected Cruise Control: Analysis and Synthesis with Control Barrier
   Functions", arXiv:2309.00074 (v1), https://arxiv.org/abs/2309.00074. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2309_00074.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section II: Connected Cruise Control, Safety Measures, and Stability Charts

Formalization of Section II of Molnar, Orosz, and Ames, *"On the Safety of Connected Cruise
Control: Analysis and Synthesis with Control Barrier Functions"* (`arXiv:2309.00074v1`), under
standard Lean axioms:

1. **Connected cruise control regularity**: Fréchet derivatives of the state coordinate maps
   (`hasFDerivAt_stateDist`, `hasFDerivAt_stateVel`, `hasFDerivAt_stateLeadVel`), bounds and
   global Lipschitz constants for the range and speed policies (`lipschitzWith_rangePolicyV`,
   `lipschitzWith_speedPolicyW`), global Lipschitz continuity of the nominal CCC controller
   (`lipschitzWith_cccDesiredLaw`), and local Lipschitz continuity of the closed-loop vector field
   (`locallyLipschitz_cccClosedLoop`).
2. **Safety measures and safe sets**: Fréchet differentiability of the distance, time-headway, and
   time-to-conflict safety indicators (`hasFDerivAt_distBarrier`, `hasFDerivAt_headwayBarrier`,
   `hasFDerivAt_ttcBarrier`) and the strictness hierarchy `headwaySafeSet_subset_distSafeSet` and
   `headwaySafeSet_subset_ttcSafeSet` for non-reversing vehicles.
3. **Plant and string stability charts**: unconditional implication from string stability to plant
   stability (`IsStringStable.isPlantStable`) from Fig. 4.
4. **Table I concrete parameter sets**: verification that `tableIGainsP` is both plant stable and
   string stable while `tableIGainsQ` is plant stable and not string stable.

## Source correspondence

- Compiled source: `2023_cdc.tex` (Section II,
  `arXiv:2309.00074v1`):
  - Eq. (1): `hasFDerivAt_stateDist`, `hasFDerivAt_stateVel`,
    `hasFDerivAt_stateLeadVel`, `locallyLipschitz_cccClosedLoop`.
  - Eqs. (2)–(3): `rangePolicyV_le_linear`,
    `rangePolicyV_le_vMax`, `lipschitzWith_rangePolicyV`, `speedPolicyW_le_self`,
    `speedPolicyW_le_vMax`, `lipschitzWith_speedPolicyW`, `lipschitzWith_cccDesiredLaw`.
  - Eqs. (4)–(6):
    `hasFDerivAt_distBarrier`, `differentiable_distBarrier`, `hasFDerivAt_headwayBarrier`,
    `differentiable_headwayBarrier`, `hasFDerivAt_ttcBarrier`, `differentiable_ttcBarrier`,
    `headwaySafeSet_subset_distSafeSet`, `headwaySafeSet_subset_ttcSafeSet`.
  - Fig. 4: `IsStringStable.isPlantStable`.
  - Table I: `tableIGainsP_isPlantStable`,
    `tableIGainsP_isStringStable`, `tableIGainsQ_isPlantStable`,
    `not_isStringStable_tableIGainsQ`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_00074

/-! ## 1. Coordinate Differentiability and Controller Regularity -/

section DynamicsRegularity

/-- Fréchet derivative of the inter-vehicle distance coordinate `stateDist`. -/
theorem hasFDerivAt_stateDist (x : CCCState) :
    HasFDerivAt stateDist (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
  rw [stateDist_def]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : CCCState →L[ℝ] ℝ).hasFDerivAt

/-- Fréchet derivative of the ego speed coordinate `stateVel`. -/
theorem hasFDerivAt_stateVel (x : CCCState) :
    HasFDerivAt stateVel (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
  rw [stateVel_def]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : CCCState →L[ℝ] ℝ).hasFDerivAt

/-- Fréchet derivative of the lead speed coordinate `stateLeadVel`. -/
theorem hasFDerivAt_stateLeadVel (x : CCCState) :
    HasFDerivAt stateLeadVel (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
  rw [stateLeadVel_def]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : CCCState →L[ℝ] ℝ).hasFDerivAt

/-- Upper bound of the range policy by its linear ramp. -/
theorem rangePolicyV_le_linear (P : CCCParams) (D : ℝ) :
    rangePolicyV P D ≤ P.kappa * (D - P.dSt) := by
  rw [rangePolicyV_apply P]
  exact min_le_left _ _

/-- Upper bound of the range policy by the speed limit `v_max`. -/
theorem rangePolicyV_le_vMax (P : CCCParams) (D : ℝ) :
    rangePolicyV P D ≤ P.vMax := by
  rw [rangePolicyV_apply P]
  exact min_le_right _ _

/-- Global Lipschitz bound with constant `κ` for the range policy `rangePolicyV P`. -/
theorem lipschitzWith_rangePolicyV (P : CCCParams) :
    LipschitzWith ⟨P.kappa, P.kappa_pos.le⟩ (rangePolicyV P) := by
  rw [rangePolicyV_def]
  have hlin : LipschitzWith ⟨P.kappa, P.kappa_pos.le⟩ (fun D : ℝ ↦ P.kappa * (D - P.dSt)) := by
    refine LipschitzWith.of_dist_le_mul fun D₁ D₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show P.kappa * (D₁ - P.dSt) - P.kappa * (D₂ - P.dSt) =
        P.kappa * (D₁ - D₂) by ring, abs_mul, abs_of_pos P.kappa_pos]
    rfl
  exact hlin.min_const P.vMax

/-- Upper bound of the speed policy by the lead vehicle speed. -/
theorem speedPolicyW_le_self (P : CCCParams) (vL : ℝ) :
    speedPolicyW P vL ≤ vL := by
  rw [speedPolicyW_apply P]
  exact min_le_left _ _

/-- Upper bound of the speed policy by the speed limit `v_max`. -/
theorem speedPolicyW_le_vMax (P : CCCParams) (vL : ℝ) :
    speedPolicyW P vL ≤ P.vMax := by
  rw [speedPolicyW_apply P]
  exact min_le_right _ _

/-- Global `1`-Lipschitz bound for the speed policy `speedPolicyW P`. -/
theorem lipschitzWith_speedPolicyW (P : CCCParams) :
    LipschitzWith 1 (speedPolicyW P) := by
  rw [speedPolicyW_def]
  exact LipschitzWith.id.min_const P.vMax

/-- Global Lipschitz bound for `cccDesiredLaw P G aL` when `aL` is Lipschitz with constant
`KaL`. -/
theorem lipschitzWith_cccDesiredLaw (P : CCCParams) (G : CCCGains) {aL : ℝ → ℝ} {KaL : ℝ≥0}
    (haL : LipschitzWith KaL aL) :
    LipschitzWith (cccDesiredLawLip P G KaL) (cccDesiredLaw P G aL) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h0 : |stateDist x - stateDist y| ≤ ‖x - y‖ := by
    simpa only [stateDist_apply, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (x - y) (0 : Fin 3)
  have h1 : |stateVel x - stateVel y| ≤ ‖x - y‖ := by
    simpa only [stateVel_apply, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (x - y) (1 : Fin 3)
  have h2 : |stateLeadVel x - stateLeadVel y| ≤ ‖x - y‖ := by
    simpa only [stateLeadVel_apply, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (x - y) (2 : Fin 3)
  have hV : |rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)| ≤
      P.kappa * |stateDist x - stateDist y| := by
    have hV0 := (lipschitzWith_rangePolicyV P).dist_le_mul (stateDist x) (stateDist y)
    rwa [Real.dist_eq, Real.dist_eq] at hV0
  have hW : |speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)| ≤
      |stateLeadVel x - stateLeadVel y| := by
    have hW0 := (lipschitzWith_speedPolicyW P).dist_le_mul (stateLeadVel x) (stateLeadVel y)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hW0
  have ha : |aL (stateLeadVel x) - aL (stateLeadVel y)| ≤
      (KaL : ℝ) * |stateLeadVel x - stateLeadVel y| := by
    have ha0 := haL.dist_le_mul (stateLeadVel x) (stateLeadVel y)
    rwa [Real.dist_eq, Real.dist_eq] at ha0
  rw [Real.dist_eq, dist_eq_norm, coe_cccDesiredLawLip]
  have hdiff : cccDesiredLaw P G aL x - cccDesiredLaw P G aL y =
      G.A * (rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)) -
        G.A * (stateVel x - stateVel y) +
        G.B * (speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)) -
        G.B * (stateVel x - stateVel y) +
        G.C * (aL (stateLeadVel x) - aL (stateLeadVel y)) := by
    simp only [cccDesiredLaw_apply]; ring
  rw [hdiff]
  have htri : |G.A * (rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)) -
        G.A * (stateVel x - stateVel y) +
        G.B * (speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)) -
        G.B * (stateVel x - stateVel y) +
        G.C * (aL (stateLeadVel x) - aL (stateLeadVel y))| ≤
      |G.A| * |rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)| +
        |G.A| * |stateVel x - stateVel y| +
        |G.B| * |speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)| +
        |G.B| * |stateVel x - stateVel y| +
        |G.C| * |aL (stateLeadVel x) - aL (stateLeadVel y)| := by
    have t1 := abs_add_le
      (G.A * (rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)) -
        G.A * (stateVel x - stateVel y) +
        G.B * (speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)) -
        G.B * (stateVel x - stateVel y))
      (G.C * (aL (stateLeadVel x) - aL (stateLeadVel y)))
    have t2 := abs_sub_le
      (G.A * (rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)) -
        G.A * (stateVel x - stateVel y) +
        G.B * (speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)))
      (0 : ℝ) (G.B * (stateVel x - stateVel y))
    have t3 := abs_add_le
      (G.A * (rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)) -
        G.A * (stateVel x - stateVel y))
      (G.B * (speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)))
    have t4 := abs_sub_le
      (G.A * (rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)))
      (0 : ℝ) (G.A * (stateVel x - stateVel y))
    simp only [sub_zero, zero_sub, abs_neg, abs_mul] at t1 t2 t3 t4
    linarith
  have hbound : |G.A| * |rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)| +
        |G.A| * |stateVel x - stateVel y| +
        |G.B| * |speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)| +
        |G.B| * |stateVel x - stateVel y| +
        |G.C| * |aL (stateLeadVel x) - aL (stateLeadVel y)| ≤
      (|G.A| * P.kappa + |G.A| + |G.B| + |G.B| + |G.C| * (KaL : ℝ)) * ‖x - y‖ := by
    have b1 : |G.A| * |rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)| ≤
        |G.A| * P.kappa * ‖x - y‖ := by
      calc |G.A| * |rangePolicyV P (stateDist x) - rangePolicyV P (stateDist y)|
          ≤ |G.A| * (P.kappa * |stateDist x - stateDist y|) :=
            mul_le_mul_of_nonneg_left hV (abs_nonneg G.A)
        _ = (|G.A| * P.kappa) * |stateDist x - stateDist y| := by ring
        _ ≤ (|G.A| * P.kappa) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left h0 (mul_nonneg (abs_nonneg G.A) P.kappa_pos.le)
    have b2 : |G.A| * |stateVel x - stateVel y| ≤ |G.A| * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg G.A)
    have b3 : |G.B| * |speedPolicyW P (stateLeadVel x) - speedPolicyW P (stateLeadVel y)| ≤
        |G.B| * ‖x - y‖ :=
      (mul_le_mul_of_nonneg_left hW (abs_nonneg G.B)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg G.B))
    have b4 : |G.B| * |stateVel x - stateVel y| ≤ |G.B| * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg G.B)
    have b5 : |G.C| * |aL (stateLeadVel x) - aL (stateLeadVel y)| ≤
        |G.C| * (KaL : ℝ) * ‖x - y‖ := by
      calc |G.C| * |aL (stateLeadVel x) - aL (stateLeadVel y)|
          ≤ |G.C| * ((KaL : ℝ) * |stateLeadVel x - stateLeadVel y|) :=
            mul_le_mul_of_nonneg_left ha (abs_nonneg G.C)
        _ = (|G.C| * (KaL : ℝ)) * |stateLeadVel x - stateLeadVel y| := by ring
        _ ≤ (|G.C| * (KaL : ℝ)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg G.C) KaL.coe_nonneg)
    linarith
  exact htri.trans hbound

/-- Locally Lipschitz continuity of `cccDrift p aL + k • cccInputVec` from locally Lipschitz
`p`, `aL`, and `k : CCCState → ℝ`. -/
theorem locallyLipschitz_cccClosedLoop {p aL : ℝ → ℝ} {k : CCCState → ℝ}
    (hp : LocallyLipschitz p) (haL : LocallyLipschitz aL) (hk : LocallyLipschitz k) :
    LocallyLipschitz (fun x : CCCState ↦ cccDrift p aL x + k x • cccInputVec x) := by
  have heq : (fun x : CCCState ↦ cccDrift p aL x + k x • cccInputVec x) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
        fun x : CCCState ↦
          ![stateLeadVel x - stateVel x, k x - p (stateVel x), aL (stateLeadVel x)] := by
    funext x
    refine cccState_ext ?_ ?_ ?_
    · rw [← cccSystemField_apply, stateDist_cccSystemField]
      simp only [stateDist_apply, Function.comp_apply]; rfl
    · rw [← cccSystemField_apply, stateVel_cccSystemField]
      simp only [stateVel_apply, Function.comp_apply]; rfl
    · rw [← cccSystemField_apply, stateLeadVel_cccSystemField]
      simp only [stateLeadVel_apply, Function.comp_apply]; rfl
  rw [heq]
  have hcoord : LocallyLipschitz (fun x : CCCState ↦
      ![stateLeadVel x - stateVel x, k x - p (stateVel x), aL (stateLeadVel x)]) := by
    rw [← locallyLipschitzOn_univ]
    intro x _
    have hproj1 : LocallyLipschitz (fun z : CCCState ↦ stateVel z) := by
      have hfun : (fun z : CCCState ↦ stateVel z) =
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : CCCState →L[ℝ] ℝ) := by
        funext z; exact stateVel_apply z
      rw [hfun]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :
        CCCState →L[ℝ] ℝ).lipschitzWith.locallyLipschitz
    have hproj2 : LocallyLipschitz (fun z : CCCState ↦ stateLeadVel z) := by
      have hfun : (fun z : CCCState ↦ stateLeadVel z) =
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : CCCState →L[ℝ] ℝ) := by
        funext z; exact stateLeadVel_apply z
      rw [hfun]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
        CCCState →L[ℝ] ℝ).lipschitzWith.locallyLipschitz
    have h0_lip : LipschitzWith 2 (fun z : CCCState ↦ stateLeadVel z - stateVel z) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, dist_eq_norm]
      have ha1 : |stateLeadVel a - stateLeadVel b| ≤ ‖a - b‖ := by
        simpa only [stateLeadVel_apply, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (a - b) (2 : Fin 3)
      have hb1 : |stateVel a - stateVel b| ≤ ‖a - b‖ := by
        simpa only [stateVel_apply, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (a - b) (1 : Fin 3)
      have hd : (stateLeadVel a - stateVel a) - (stateLeadVel b - stateVel b) =
          (stateLeadVel a - stateLeadVel b) - (stateVel a - stateVel b) := by ring
      rw [hd]
      have htri := abs_sub_le (stateLeadVel a - stateLeadVel b) 0 (stateVel a - stateVel b)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      have h2 : ((2 : ℝ≥0) : ℝ) = 2 := rfl
      rw [h2]
      linarith
    obtain ⟨Kp, tp, htp, hKp⟩ := (hp.comp hproj1) x
    obtain ⟨Ka, ta, hta, hKa⟩ := (haL.comp hproj2) x
    obtain ⟨Kk, tk, htk, hKk⟩ := hk x
    refine ⟨max 2 (max (Kk + Kp) Ka), tp ∩ ta ∩ tk,
      nhdsWithin_le_nhds (inter_mem (inter_mem htp hta) htk),
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [dist_pi_le_iff (by positivity)]
    intro i
    fin_cases i
    · refine (h0_lip.dist_le_mul a b).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact_mod_cast le_max_left (2 : ℝ≥0) _
    · have hk_ab := hKk.dist_le_mul a ha.2 b hb.2
      have hp_ab : |p (stateVel a) - p (stateVel b)| ≤ (Kp : ℝ) * dist a b := by
        simpa only [Real.dist_eq, Function.comp_apply] using hKp.dist_le_mul a ha.1.1 b hb.1.1
      rw [Real.dist_eq] at hk_ab
      change |k a - p (stateVel a) - (k b - p (stateVel b))| ≤
        (max 2 (max (Kk + Kp) Ka) : ℝ≥0) * dist a b
      have hd : (k a - p (stateVel a)) - (k b - p (stateVel b)) =
          (k a - k b) - (p (stateVel a) - p (stateVel b)) := by ring
      rw [hd]
      have htri := abs_sub_le (k a - k b) 0 (p (stateVel a) - p (stateVel b))
      simp only [sub_zero, zero_sub, abs_neg] at htri
      have hle : |(k a - k b) - (p (stateVel a) - p (stateVel b))| ≤
          (Kk : ℝ) * dist a b + (Kp : ℝ) * dist a b :=
        htri.trans (add_le_add hk_ab hp_ab)
      have hconst : (Kk : ℝ) + Kp ≤ (max 2 (max (Kk + Kp) Ka) : ℝ≥0) := by
        exact_mod_cast (le_max_left _ Ka).trans (le_max_right 2 _)
      nlinarith [dist_nonneg (x := a) (y := b)]
    · refine (hKa.dist_le_mul a ha.1.2 b hb.1.2).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
      exact_mod_cast (le_max_right (Kk + Kp) Ka).trans (le_max_right 2 _)
  have hequiv :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  exact hequiv.comp hcoord

end DynamicsRegularity

/-! ## 2. Differentiability of Safety Indicators and Safe-Set Hierarchy -/

section SafetyMeasures

/-- Fréchet derivative of the distance safety indicator `distBarrier P`. -/
theorem hasFDerivAt_distBarrier (P : CCCParams) (x : CCCState) :
    HasFDerivAt (distBarrier P) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
  rw [distBarrier_def]
  exact (hasFDerivAt_stateDist x).sub_const P.dSf

/-- Global differentiability of `distBarrier P`. -/
theorem differentiable_distBarrier (P : CCCParams) : Differentiable ℝ (distBarrier P) :=
  fun x ↦ (hasFDerivAt_distBarrier P x).differentiableAt

/-- Fréchet derivative of the time-headway safety indicator `headwayBarrier P`. -/
theorem hasFDerivAt_headwayBarrier (P : CCCParams) (x : CCCState) :
    HasFDerivAt (headwayBarrier P)
      ((P.th⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) -
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
  rw [headwayBarrier_def]
  have h1 : HasFDerivAt (fun z : CCCState ↦ (stateDist z - P.dSf) / P.th)
      (P.th⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      ((hasFDerivAt_stateDist x).sub_const P.dSf).const_mul P.th⁻¹
  exact h1.sub (hasFDerivAt_stateVel x)

/-- Global differentiability of `headwayBarrier P`. -/
theorem differentiable_headwayBarrier (P : CCCParams) : Differentiable ℝ (headwayBarrier P) :=
  fun x ↦ (hasFDerivAt_headwayBarrier P x).differentiableAt

/-- Fréchet derivative of the time-to-conflict safety indicator `ttcBarrier P`. -/
theorem hasFDerivAt_ttcBarrier (P : CCCParams) (x : CCCState) :
    HasFDerivAt (ttcBarrier P)
      ((P.ttc⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) -
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
  rw [ttcBarrier_def]
  have h1 : HasFDerivAt (fun z : CCCState ↦ (stateDist z - P.dSf) / P.ttc)
      (P.ttc⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      ((hasFDerivAt_stateDist x).sub_const P.dSf).const_mul P.ttc⁻¹
  exact (h1.add (hasFDerivAt_stateLeadVel x)).sub (hasFDerivAt_stateVel x)

/-- Global differentiability of `ttcBarrier P`. -/
theorem differentiable_ttcBarrier (P : CCCParams) : Differentiable ℝ (ttcBarrier P) :=
  fun x ↦ (hasFDerivAt_ttcBarrier P x).differentiableAt

/-- Strictness of time headway over distance for non-reversing ego vehicles (`0 ≤ v`). -/
theorem headwaySafeSet_subset_distSafeSet (P : CCCParams) {x : CCCState}
    (hx : x ∈ headwaySafeSet P) (hv : 0 ≤ stateVel x) :
    x ∈ distSafeSet P := by
  rw [mem_headwaySafeSet_iff] at hx
  rw [mem_distSafeSet_iff]
  nlinarith [P.th_pos]

/-- Strictness of time headway over time to conflict when `T_h = T_c` and `0 ≤ v_L`. -/
theorem headwaySafeSet_subset_ttcSafeSet (P : CCCParams) (hth : P.th = P.ttc) {x : CCCState}
    (hx : x ∈ headwaySafeSet P) (hvL : 0 ≤ stateLeadVel x) :
    x ∈ ttcSafeSet P := by
  rw [mem_headwaySafeSet_iff] at hx
  rw [mem_ttcSafeSet_iff, ← hth]
  nlinarith [P.th_pos]

end SafetyMeasures

/-! ## 3. Stability Implications and Concrete Parameter Verification -/

section StabilityAndTableI

/-- String stability implies plant stability unconditionally for all feedback gains. -/
theorem IsStringStable.isPlantStable {P : CCCParams} {G : CCCGains}
    (hs : IsStringStable P G) : IsPlantStable G := by
  obtain ⟨hA, hstr, hC⟩ := isStringStable_iff.mp hs
  have hCk : 0 ≤ (1 - G.C) * P.kappa := mul_nonneg (sub_nonneg.mpr hC) P.kappa_pos.le
  exact isPlantStable_iff.mpr ⟨hA, by linarith⟩

/-- Concrete parameter point P is plant stable. -/
theorem tableIGainsP_isPlantStable : IsPlantStable tableIGainsP := by
  simp; norm_num

/-- Concrete parameter point P is string stable. -/
theorem tableIGainsP_isStringStable : IsStringStable tableIParams tableIGainsP := by
  simp; norm_num

/-- Concrete parameter point Q is plant stable. -/
theorem tableIGainsQ_isPlantStable : IsPlantStable tableIGainsQ := by
  simp; norm_num

/-- Concrete parameter point Q is not string stable. -/
theorem not_isStringStable_tableIGainsQ : ¬ IsStringStable tableIParams tableIGainsQ := by
  simp; norm_num

end StabilityAndTableI

end Papers.arxiv_2309_00074
