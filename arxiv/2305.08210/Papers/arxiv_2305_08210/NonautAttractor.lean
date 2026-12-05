module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Dynamics.Attractor.PullbackAttractor.Basic
public import Papers.arxiv_2305_08210.Equilibria
public import Papers.arxiv_2305_08210.GlobalWellPosedness
public import Papers.arxiv_2305_08210.NonautWellPosedness

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nonautonomous Process, Pullback Attractors, and Contraction Stability (`arXiv:2305.08210`)

Nonautonomous process, compact absorbing set, pullback attractor existence, uniform strict
contraction under `HBV.NonautSubthreshold` and `HBV.NonautContractingCond`, singleton disease-free
entire solution `(ξ₀(t), 0, 0)` with `HasDerivAt` and exponential stability rates, Theorem 4.1
counterexample, Section 5.1 witness, and Table `set2` non-blowup proof for `arXiv:2305.08210v1`
(`Main.tex`), under standard Lean axioms.

## Source correspondence
- §4.1–4.4: `HBV.nonautProcess`, `HBV.isSpatialProcessOn_nonautProcess`, `HBV.absorbingSet`,
  `HBV.exists_pullbackAttractor_nonautProcess`, `HBV.uniformStrictlyContracting_nonautProcess`,
  `HBV.uniformStrictlyContracting_of_contractingCond`,
  `HBV.nonaut_singleton_pullbackAttractor_and_exp_stability`,
  `HBV.nonaut_thm42_of_contractingCond`.
- §5.1: `HBV.nonaut_thm42_example_witness`,
  `HBV.counterexample_nonaut_thm41_mu2_gt_effProd_insufficient`,
  `HBV.table_set2_bounded_auto_and_nonaut`.
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Metric Real Set
open PaperLib
open scoped NNReal Topology

namespace HBV

/-! ## 1. Nonautonomous Process, Absorbing Set, and Pullback Attractor -/

/-- Nonautonomous dynamical process `(t, t₀, u₀) ↦ nonautSol Q t₀ u₀ t` for the HBV model. -/
noncomputable def nonautProcess (Q : NonautParams) (t t₀ : ℝ) (u₀ : State) : State :=
  nonautSol Q t₀ u₀ t

/-- Defining equality for `HBV.nonautProcess`. -/
theorem nonautProcess_def (Q : NonautParams) (t t₀ : ℝ) (u₀ : State) :
    nonautProcess Q t t₀ u₀ = nonautSol Q t₀ u₀ t := by rfl

/-- Initial-time identity `nonautProcess Q t₀ t₀ u₀ = u₀`. -/
@[simp, grind =]
theorem nonautProcess_self (Q : NonautParams) (t₀ : ℝ) (u₀ : State) :
    nonautProcess Q t₀ t₀ u₀ = u₀ := by rw [nonautProcess_def, nonautSol_init]

/-- `HBV.nonautProcess Q` is a spatially continuous nonautonomous process on
`ODE.nonnegOrthant (Fin 3)`. -/
theorem isSpatialProcessOn_nonautProcess (Q : NonautParams) :
    Dynamics.IsSpatialProcessOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3)) := by
  rw [Dynamics.isSpatialProcessOn_iff]
  refine ⟨fun t₀ x _ ↦ nonautProcess_self Q t₀ x, fun t₀ t₁ t₂ h₀₁ h₁₂ x hx ↦ ?_,
    fun t₀ t ht x hx ↦ nonautSol_mem_nonnegOrthant Q hx ht, fun t₀ t ht ↦ ?_⟩
  · simpa only [nonautProcess_def] using (nonautSol_comp Q hx h₀₁ h₁₂).symm
  · intro u₀ hu₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
    let L : ℝ := (boxLipConst Q.toParams (ballBoxRadius Q (‖u₀‖ + 1)) : ℝ)
    let C : ℝ := Real.exp (L * (t - t₀)); have hC_pos : 0 < C := Real.exp_pos _
    refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (by positivity), fun x hx hdist ↦ ?_⟩
    have hlip := nonautSol_dist_le_of_closedBall Q ht
      ⟨hx, Metric.mem_closedBall.mpr (hdist.le.trans (min_le_left _ _))⟩
      ⟨hu₀, Metric.mem_closedBall_self zero_le_one⟩
    calc dist (nonautProcess Q t t₀ x) (nonautProcess Q t t₀ u₀)
      _ ≤ dist x u₀ * C := hlip
      _ < (ε / (2 * C)) * C := mul_lt_mul_of_pos_right (hdist.trans_le (min_le_right _ _)) hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε

/-- Canonical compact positively invariant uniformly absorbing set for `HBV.nonautProcess Q`. -/
noncomputable def absorbingSet (Q : NonautParams) : Set State :=
  {u ∈ ODE.nonnegOrthant (Fin 3) | u 0 + u 1 ≤ Q.ΛM / Q.muStar + 1 ∧
    u 2 ≤ Q.effProd * (Q.ΛM / Q.muStar + 1) / Q.μ₃ + 1}

/-- Defining equality for `HBV.absorbingSet`. -/
theorem absorbingSet_def (Q : NonautParams) :
    absorbingSet Q = {u ∈ ODE.nonnegOrthant (Fin 3) | u 0 + u 1 ≤ Q.ΛM / Q.muStar + 1 ∧
      u 2 ≤ Q.effProd * (Q.ΛM / Q.muStar + 1) / Q.μ₃ + 1} := by rfl

/-- Membership characterization for `HBV.absorbingSet`. -/
@[simp, grind =]
theorem mem_absorbingSet_iff {Q : NonautParams} {u : State} :
    u ∈ absorbingSet Q ↔ u ∈ ODE.nonnegOrthant (Fin 3) ∧ u 0 + u 1 ≤ Q.ΛM / Q.muStar + 1 ∧
      u 2 ≤ Q.effProd * (Q.ΛM / Q.muStar + 1) / Q.μ₃ + 1 := by rfl

/-- `HBV.absorbingSet Q` is contained in `ODE.nonnegOrthant (Fin 3)`. -/
theorem absorbingSet_subset_nonnegOrthant (Q : NonautParams) :
    absorbingSet Q ⊆ ODE.nonnegOrthant (Fin 3) := fun _ hu ↦ hu.1

/-- `HBV.absorbingSet Q` is nonempty (containing `0`). -/
theorem nonempty_absorbingSet (Q : NonautParams) : (absorbingSet Q).Nonempty := by
  have := Q.ΛM_pos; have := Q.muStar_pos; have := Q.effProd_pos; have := Q.hμ₃
  refine ⟨0, mem_absorbingSet_iff.mpr ⟨ODE.zero_mem_nonnegOrthant (Fin 3), ?_, ?_⟩⟩ <;>
    simp only [PiLp.zero_apply, add_zero] <;> positivity

/-- `HBV.absorbingSet Q` is compact in `HBV.State`. -/
theorem isCompact_absorbingSet (Q : NonautParams) : IsCompact (absorbingSet Q) := by
  let M₀ : ℝ := Q.ΛM / Q.muStar + 1; let N₀ : ℝ := Q.effProd * M₀ / Q.μ₃ + 1
  have hclosed : IsClosed (absorbingSet Q) := by
    rw [show absorbingSet Q = ODE.nonnegOrthant (Fin 3) ∩ ((fun u : State ↦ u 0 + u 1) ⁻¹' Iic M₀
        ∩ (fun u : State ↦ u 2) ⁻¹' Iic N₀) by ext u; simp [mem_absorbingSet_iff, M₀, N₀]]
    exact (ODE.isClosed_nonnegOrthant (Fin 3)).inter ((isClosed_Iic.preimage
      ((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous)).inter
      (isClosed_Iic.preimage (EuclideanSpace.proj 2).continuous))
  refine isCompact_of_isClosed_isBounded hclosed (isBounded_iff_forall_norm_le.mpr ⟨M₀ + N₀, ?_⟩)
  intro u hu; rw [mem_absorbingSet_iff] at hu; have hnn := mem_nonnegOrthant_iff_coords.mp hu.1
  refine (norm_le_sum_abs u).trans ?_; dsimp only [M₀, N₀]
  rw [abs_of_nonneg hnn.1, abs_of_nonneg hnn.2.1, abs_of_nonneg hnn.2.2]
  linarith [hu.2.1, hu.2.2]

/-- `HBV.absorbingSet Q` is positively invariant under `HBV.nonautProcess Q`. -/
theorem absorbingSet_posInvariant (Q : NonautParams) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    nonautProcess Q t t₀ '' absorbingSet Q ⊆ absorbingSet Q := by
  rintro _ ⟨u₀, hu₀, rfl⟩; rw [nonautProcess_def]; rw [mem_absorbingSet_iff] at hu₀ ⊢
  have hM : nonautXYBound Q u₀ ≤ Q.ΛM / Q.muStar + 1 := by
    rw [nonautXYBound_def]; exact max_le hu₀.2.1 (by linarith)
  have hZ : nonautZBound Q u₀ ≤ Q.effProd * (Q.ΛM / Q.muStar + 1) / Q.μ₃ + 1 := by
    rw [nonautZBound_def]
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM Q.effProd_pos.le) Q.hμ₃.le
    exact max_le hu₀.2.2 (by linarith)
  exact ⟨nonautSol_mem_nonnegOrthant Q hu₀.1 ht, (nonautSol_sum_le Q hu₀.1 ht).2.trans hM,
    (nonautSol_z_le_max Q hu₀.1 ht).trans hZ⟩

/-- `HBV.absorbingSet Q` is uniformly absorbing on `ODE.nonnegOrthant (Fin 3)`. -/
theorem isUniformlyAbsorbingOn_absorbingSet (Q : NonautParams) :
    Dynamics.IsUniformlyAbsorbingOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3))
      (absorbingSet Q) := by
  rw [Dynamics.isUniformlyAbsorbingOn_iff]
  refine ⟨absorbingSet_subset_nonnegOrthant Q, fun B hBS hBb ↦ ?_⟩
  obtain ⟨R, hR, hBR⟩ := hBb.subset_closedBall_lt 0 (0 : State)
  let Mxy : ℝ := max (2 * R) (Q.ΛM / Q.muStar); let Zmax : ℝ := max R (Q.effProd * Mxy / Q.μ₃)
  have hZmax_pos : 0 < Zmax := lt_max_of_lt_left hR
  let T₁ : ℝ := Real.log (max (2 * R / (1 / 2)) 1) / Q.muStar
  let T₂ : ℝ := Real.log (max (2 * Zmax / 1) 1) / Q.μ₃
  have hwait1 := wait_sum_le_of_closedBall Q hR (by norm_num : (0 : ℝ) < 1 / 2)
  have hT₂_nn : 0 ≤ T₂ := div_nonneg (Real.log_nonneg (le_max_right _ _)) Q.hμ₃.le
  refine ⟨T₁ + T₂, add_nonneg hwait1.1 hT₂_nn, fun t₀ t ht x hxB ↦ ?_⟩
  have hx_mem : x ∈ ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall 0 R := ⟨hBS hxB, hBR hxB⟩
  have hbd : ∀ i : Fin 3, x i ≤ R := fun i ↦ (abs_le.mp ((abs_coord_le_norm x i).trans
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hBR hxB))).2
  let s₀ : ℝ := t₀ + T₁; have hs₀_ge : t₀ ≤ s₀ := by dsimp only [s₀, T₁]; linarith [hwait1.1]
  have ht_ge_s₀ : s₀ ≤ t := by dsimp only [s₀]; linarith
  have hus₀_nn := nonautSol_mem_nonnegOrthant Q hx_mem.1 hs₀_ge
  have hus₀_xy : nonautXYBound Q (nonautSol Q t₀ x s₀) ≤ Q.ΛM / Q.muStar + 1 := by
    rw [nonautXYBound_def]
    exact max_le (by linarith [hwait1.2 t₀ x hx_mem s₀ le_rfl]) (by linarith)
  have hus₀_z : nonautSol Q t₀ x s₀ 2 ≤ Zmax := (nonautSol_z_le_max Q hx_mem.1 hs₀_ge).trans (by
    rw [nonautZBound_def, nonautXYBound_def]
    exact max_le (le_max_of_le_left (hbd 2)) (le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le (le_max_of_le_left (by linarith [hbd 0, hbd 1]))
        (le_max_right _ _)) Q.effProd_pos.le) Q.hμ₃.le)))
  have hz_exp := (nonautSol_z_exp_le Q hus₀_nn ht_ge_s₀).2
  rw [nonautProcess_def, ← nonautSol_comp Q hx_mem.1 hs₀_ge ht_ge_s₀]
  have hexp_z : Real.exp (-Q.μ₃ * (t - s₀)) ≤ 1 / (2 * Zmax) :=
    exp_neg_mul_le_div (by positivity) zero_lt_one Q.hμ₃ rfl (by linarith)
  have hterm_z1 : Real.exp (-Q.μ₃ * (t - s₀)) * nonautSol Q t₀ x s₀ 2 ≤ 1 / 2 :=
    (mul_le_mul hexp_z hus₀_z (mem_nonnegOrthant_iff_coords.mp hus₀_nn).2.2
      (by positivity)).trans_eq (by field_simp [hZmax_pos.ne'])
  have hfac_nn : 0 ≤ (1 - Real.exp (-Q.μ₃ * (t - s₀))) / Q.μ₃ :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Q.hμ₃]))) Q.hμ₃.le
  have hfac : (1 - Real.exp (-Q.μ₃ * (t - s₀))) / Q.μ₃ ≤ 1 / Q.μ₃ :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-Q.μ₃ * (t - s₀))]) Q.hμ₃.le
  have hterm_z2 : Q.effProd * nonautXYBound Q (nonautSol Q t₀ x s₀) *
      ((1 - Real.exp (-Q.μ₃ * (t - s₀))) / Q.μ₃) ≤
      Q.effProd * (Q.ΛM / Q.muStar + 1) / Q.μ₃ := by
    have := Q.ΛM_pos; have := Q.muStar_pos; have := Q.effProd_pos
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hus₀_xy Q.effProd_pos.le) hfac hfac_nn
      (by positivity)).trans_eq (by ring)
  rw [mem_absorbingSet_iff]
  refine ⟨nonautSol_mem_nonnegOrthant Q hus₀_nn ht_ge_s₀, ?_, by linarith⟩
  rw [nonautSol_comp Q hx_mem.1 hs₀_ge ht_ge_s₀]
  linarith [hwait1.2 t₀ x hx_mem t (by dsimp only [T₁] at ht ⊢; linarith [hT₂_nn])]

/-- Unconditional pullback attractor existence for `HBV.nonautProcess Q`. -/
theorem exists_pullbackAttractor_nonautProcess (Q : NonautParams) :
    Dynamics.IsPullbackAttractorOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3))
      (Dynamics.pullbackImageInter (nonautProcess Q) (absorbingSet Q)) :=
  Dynamics.isPullbackAttractorOn_pullbackImageInter (isSpatialProcessOn_nonautProcess Q)
    (nonempty_absorbingSet Q) (isCompact_absorbingSet Q)
    (fun _ _ ht ↦ absorbingSet_posInvariant Q ht) (isUniformlyAbsorbingOn_absorbingSet Q)

/-! ## 2. Uniform Strict Contraction and Singleton Disease-Free Attractor -/

private noncomputable def subthresholdDeltaX (Q : NonautParams) : ℝ :=
  ((Q.μ₂ + Q.q) * Q.μ₃ - Q.effBeta * (Q.ΛM / Q.muStar) * Q.effProd) /
    (2 * Q.effBeta * Q.effProd)
private noncomputable def lyapA (Q : NonautParams) : ℝ :=
  Q.effBeta * (Q.ΛM / Q.muStar + subthresholdDeltaX Q)
private noncomputable def lyapW (Q : NonautParams) : ℝ := lyapA Q / Q.effProd
private noncomputable def lyapEta (Q : NonautParams) : ℝ :=
  let M_YZ := (Q.μ₂ + Q.q) * Q.μ₃ * lyapW Q - lyapA Q ^ 2
  min (Q.μ₂ + Q.q) (min Q.μ₃ (M_YZ / (lyapW Q * (Q.μ₂ + Q.q + Q.μ₃)))) / 2
private noncomputable def lyapEpsX (Q : NonautParams) : ℝ :=
  min 1 (min (lyapEta Q * Q.μ₁ / (4 * Q.q ^ 2)) (lyapEta Q * lyapW Q * Q.μ₁ / (4 * lyapA Q ^ 2)))
private noncomputable def lyapDeltaZ (Q : NonautParams) : ℝ :=
  min 1 (lyapEta Q * lyapEpsX Q * Q.μ₁ / (4 * Q.effBeta ^ 2))
private noncomputable def lyapAlpha (Q : NonautParams) : ℝ := min (Q.μ₁ / 2) (lyapEta Q)
private noncomputable def yzWeight (Q : NonautParams) : ℝ :=
  (lyapA Q / Q.μ₃ + (Q.μ₂ + Q.q) / Q.effProd) / 2
private noncomputable def yzRate (Q : NonautParams) : ℝ :=
  min (Q.μ₂ + Q.q - yzWeight Q * Q.effProd) ((yzWeight Q * Q.μ₃ - lyapA Q) / yzWeight Q)

private lemma lyapW_mul_effProd (Q : NonautParams) : lyapW Q * Q.effProd = lyapA Q :=
  div_mul_cancel₀ _ Q.effProd_pos.ne'
private lemma subthreshold_a_mul_c_lt {Q : NonautParams} (hsub : NonautSubthreshold Q) :
    lyapA Q * Q.effProd < (Q.μ₂ + Q.q) * Q.μ₃ := by
  rw [nonautSubthreshold_iff] at hsub
  have heq : lyapA Q * Q.effProd =
      (Q.effBeta * (Q.ΛM / Q.muStar) * Q.effProd + (Q.μ₂ + Q.q) * Q.μ₃) / 2 := by
    dsimp only [lyapA, subthresholdDeltaX]
    field_simp [Q.effBeta_pos.ne', Q.effProd_pos.ne']; ring
  linarith
private lemma lyap_pos {Q : NonautParams} (hsub : NonautSubthreshold Q) :
    0 < subthresholdDeltaX Q ∧ 0 < lyapA Q ∧ 0 < lyapW Q ∧
      0 < lyapEta Q ∧ 0 < lyapEpsX Q ∧ 0 < lyapDeltaZ Q := by
  have hδx : 0 < subthresholdDeltaX Q := div_pos (sub_pos.mpr (nonautSubthreshold_iff.mp hsub))
    (mul_pos (mul_pos zero_lt_two Q.effBeta_pos) Q.effProd_pos)
  have ha : 0 < lyapA Q := mul_pos Q.effBeta_pos (add_pos (div_pos Q.ΛM_pos Q.muStar_pos) hδx)
  have hw : 0 < lyapW Q := div_pos ha Q.effProd_pos
  have hM : 0 < (Q.μ₂ + Q.q) * Q.μ₃ * lyapW Q - lyapA Q ^ 2 := by
    rw [show (Q.μ₂ + Q.q) * Q.μ₃ * lyapW Q - lyapA Q ^ 2 =
        ((Q.μ₂ + Q.q) * Q.μ₃ - lyapA Q * Q.effProd) * lyapW Q by
      rw [← lyapW_mul_effProd Q]; ring]
    exact mul_pos (sub_pos.mpr (subthreshold_a_mul_c_lt hsub)) hw
  have hη : 0 < lyapEta Q := half_pos (lt_min (add_pos Q.hμ₂ Q.hq)
    (lt_min Q.hμ₃ (div_pos hM (mul_pos hw (add_pos (add_pos Q.hμ₂ Q.hq) Q.hμ₃)))))
  have hμ₁ := Q.hμ₁; have hq := Q.hq; have hβ := Q.effBeta_pos
  have hε : 0 < lyapEpsX Q := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  exact ⟨hδx, ha, hw, hη, hε, lt_min zero_lt_one (by positivity)⟩
private lemma yz_pos {Q : NonautParams} (hsub : NonautSubthreshold Q) :
    0 < yzWeight Q ∧ 0 < yzRate Q := by
  have ha := (lyap_pos hsub).2.1; have hμ₃ := Q.hμ₃; have hμ₂ := Q.hμ₂; have hq := Q.hq
  have hep := Q.effProd_pos; have hw : 0 < yzWeight Q := by dsimp only [yzWeight]; positivity
  have hlt : lyapA Q / Q.μ₃ < (Q.μ₂ + Q.q) / Q.effProd := by
    rw [div_lt_div_iff₀ hμ₃ hep]; linarith [subthreshold_a_mul_c_lt hsub]
  have hlo : lyapA Q / Q.μ₃ < yzWeight Q := by dsimp only [yzWeight]; linarith
  have hhi : yzWeight Q < (Q.μ₂ + Q.q) / Q.effProd := by dsimp only [yzWeight]; linarith
  exact ⟨hw, lt_min (by linarith [(lt_div_iff₀ hep).mp hhi])
    (div_pos (by linarith [(div_lt_iff₀ hμ₃).mp hlo]) hw)⟩
private lemma tendsto_mul_exp_neg_nat {C r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ C * Real.exp (-r * (n : ℝ))) atTop (𝓝 0) :=
  by simpa using (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
    (neg_lt_zero.mpr hr)).mpr tendsto_natCast_atTop_atTop)).const_mul C

private lemma yz_lyapunov_decay_of_x_le {Q : NonautParams} (hsub : NonautSubthreshold Q)
    {t₀ s₀ : ℝ} {u₀ : State} (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hs₀ : t₀ ≤ s₀)
    (hx_le : ∀ s ∈ Ici s₀, nonautSol Q t₀ u₀ s 0 ≤ Q.ΛM / Q.muStar + subthresholdDeltaX Q) :
    ∀ t ≥ s₀, nonautSol Q t₀ u₀ t 1 + yzWeight Q * nonautSol Q t₀ u₀ t 2 ≤
      (nonautSol Q t₀ u₀ s₀ 1 + yzWeight Q * nonautSol Q t₀ u₀ s₀ 2) *
        Real.exp (-yzRate Q * (t - s₀)) := by
  intro t ht; have hw_pos := (yz_pos hsub).1
  let u := nonautSol Q t₀ u₀; have hu := nonautSol_spec Q t₀ hu₀
  let E : ℝ → ℝ := fun s ↦ u s 1 + yzWeight Q * u s 2
  let E' : ℝ → ℝ := fun s ↦
    nonautField Q.toParams Q.Λ s (u s) 1 + yzWeight Q * nonautField Q.toParams Q.Λ s (u s) 2
  have hEle : ∀ s ∈ Ici s₀, E' s ≤ -yzRate Q * E s := fun s hs ↦ by
    have hsnn := mem_nonnegOrthant_iff_coords.mp
      (nonautSol_mem_nonnegOrthant Q hu₀ (hs₀.trans hs))
    have hE'eq : E' s = Q.effBeta * u s 0 * u s 2 +
        (yzWeight Q * Q.effProd - (Q.μ₂ + Q.q)) * u s 1 - yzWeight Q * Q.μ₃ * u s 2 := by
      dsimp only [E']; simp only [nonautField_apply_one, nonautField_apply_two]; ring
    have hterm_xz : Q.effBeta * u s 0 * u s 2 ≤ lyapA Q * u s 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hx_le s hs) Q.effBeta_pos.le) hsnn.2.2
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_left _ _ : yzRate Q ≤ Q.μ₂ + Q.q - yzWeight Q * Q.effProd) hsnn.2.1
    have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hw_pos).mp
      (min_le_right _ _ : yzRate Q ≤ (yzWeight Q * Q.μ₃ - lyapA Q) / yzWeight Q)) hsnn.2.2
    dsimp only [E, u, yzRate] at *; linarith
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (((coord_continuousOn hu.continuousOn 1).add (continuousOn_const.mul
      (coord_continuousOn hu.continuousOn 2))).mono (Ici_subset_Ici.mpr hs₀))
    (fun s hs ↦ let hd := hu.hasDerivWithinAt_Ici (hs₀.trans hs)
      (hasDerivWithinAt_coord hd 1).add ((hasDerivWithinAt_coord hd 2).const_mul (yzWeight Q)))
    hEle ht
private lemma yz_quadratic_form_bound {a c μ₂ q μ₃ w η₀ κ Y Z : ℝ} (hκ0 : 0 ≤ κ) (hκa : κ ≤ a)
    (hwc : w * c = a) (hA : 0 < μ₂ + q - η₀) (hdisc : a ^ 2 ≤ (μ₂ + q - η₀) * (μ₃ - η₀) * w) :
    -(μ₂ + q) * Y ^ 2 + (κ + w * c) * Y * Z - w * μ₃ * Z ^ 2 ≤ -η₀ * Y ^ 2 - η₀ * w * Z ^ 2 := by
  let A : ℝ := μ₂ + q - η₀; let B : ℝ := κ + w * c; let C : ℝ := (μ₃ - η₀) * w
  have ha0 : 0 ≤ a := hκ0.trans hκa
  have hB : |B| ≤ 2 * a := abs_le.mpr ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith⟩
  have hB_sq : B ^ 2 ≤ 4 * A * C := (sq_abs B).symm ▸ (sq_le_sq' (by linarith [abs_nonneg B])
    hB).trans (by dsimp only [A, C]; nlinarith)
  have hpos : 0 ≤ A * Y ^ 2 - B * Y * Z + C * Z ^ 2 := by
    nlinarith [add_nonneg (sq_nonneg (2 * A * Y - B * Z))
      (mul_nonneg (sub_nonneg.mpr hB_sq) (sq_nonneg Z)),
      show 4 * A * (A * Y ^ 2 - B * Y * Z + C * Z ^ 2) =
        (2 * A * Y - B * Z) ^ 2 + (4 * A * C - B ^ 2) * Z ^ 2 by ring]
  dsimp only [A, B, C] at hpos; linarith
private lemma cross_mul_le_weighted_sq {A B x y : ℝ} (hA : 0 < A) :
    B * x * y ≤ (A / 4) * x ^ 2 + (B ^ 2 / A) * y ^ 2 := by
  have hsq : 0 ≤ A * ((A / 4) * x ^ 2 + (B ^ 2 / A) * y ^ 2 - B * x * y) := by
    rw [show A * ((A / 4) * x ^ 2 + (B ^ 2 / A) * y ^ 2 - B * x * y) =
        ((A / 2) * x - B * y) ^ 2 by field_simp [hA.ne']; ring]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsq hA)
private lemma weighted_diff_lyapunov_deriv_le {Q : NonautParams} (hsub : NonautSubthreshold Q)
    {x₁ z₂ X Y Z : ℝ} (hx₁0 : 0 ≤ x₁) (hx₁a : Q.effBeta * x₁ ≤ lyapA Q)
    (hz₂0 : 0 ≤ z₂) (hz₂d : z₂ ≤ lyapDeltaZ Q) :
    lyapEpsX Q * X * (-(Q.μ₁ + Q.effBeta * z₂) * X + Q.q * Y - Q.effBeta * x₁ * Z) +
        Y * (Q.effBeta * z₂ * X - (Q.μ₂ + Q.q) * Y + Q.effBeta * x₁ * Z) +
        lyapW Q * Z * (Q.effProd * Y - Q.μ₃ * Z) ≤
      -lyapAlpha Q * ((1 / 2 : ℝ) * (lyapEpsX Q * X ^ 2 + Y ^ 2 + lyapW Q * Z ^ 2)) := by
  obtain ⟨_, ha_pos, hw_pos, hη₀_pos, hεX_pos, hδz_pos⟩ := lyap_pos hsub
  have hμ₁ := Q.hμ₁; have hq := Q.hq; have hβ := Q.effBeta_pos
  have hA_pos : 0 < Q.μ₂ + Q.q - lyapEta Q := by
    have : lyapEta Q ≤ (Q.μ₂ + Q.q) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two; linarith [add_pos Q.hμ₂ hq]
  have hdisc : lyapA Q ^ 2 ≤ (Q.μ₂ + Q.q - lyapEta Q) * (Q.μ₃ - lyapEta Q) * lyapW Q := by
    let M_YZ := (Q.μ₂ + Q.q) * Q.μ₃ * lyapW Q - lyapA Q ^ 2
    have hη_bd : lyapEta Q ≤ M_YZ / (lyapW Q * (Q.μ₂ + Q.q + Q.μ₃)) / 2 :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two
    have hsum_pos : 0 < Q.μ₂ + Q.q + Q.μ₃ := add_pos (add_pos Q.hμ₂ hq) Q.hμ₃
    have hmul_le : lyapEta Q * (lyapW Q * (Q.μ₂ + Q.q + Q.μ₃)) ≤ M_YZ / 2 :=
      (mul_le_mul_of_nonneg_right hη_bd (mul_pos hw_pos hsum_pos).le).trans_eq
        (by field_simp [hw_pos.ne', hsum_pos.ne'])
    nlinarith [mul_nonneg (sq_nonneg (lyapEta Q)) hw_pos.le,
      show (Q.μ₂ + Q.q - lyapEta Q) * (Q.μ₃ - lyapEta Q) * lyapW Q - lyapA Q ^ 2 =
        M_YZ - lyapEta Q * (lyapW Q * (Q.μ₂ + Q.q + Q.μ₃)) + lyapEta Q ^ 2 * lyapW Q by
      dsimp only [M_YZ]; ring]
  have hεX1 : lyapEpsX Q * (Q.q ^ 2 / Q.μ₁) ≤ lyapEta Q / 4 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans_eq (by field_simp [hq.ne', hμ₁.ne'])
  have hεX2 : lyapEpsX Q * (lyapA Q ^ 2 / Q.μ₁) ≤ lyapEta Q * lyapW Q / 4 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq (by field_simp [ha_pos.ne', hμ₁.ne'])
  have hδz_bd : (Q.effBeta * lyapDeltaZ Q) ^ 2 / (lyapEpsX Q * Q.μ₁) ≤ lyapEta Q / 4 := by
    let r_z := lyapEta Q * lyapEpsX Q * Q.μ₁ / (4 * Q.effBeta ^ 2)
    have hsq : lyapDeltaZ Q ^ 2 ≤ r_z := (sq (lyapDeltaZ Q)).symm ▸ (mul_le_mul (min_le_left _ _)
      (min_le_right _ _) hδz_pos.le zero_le_one).trans_eq (one_mul _)
    rw [mul_pow]; exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
      (mul_pos hεX_pos hμ₁).le).trans_eq
        (by dsimp only [r_z]; field_simp [hβ.ne', hεX_pos.ne', hμ₁.ne'])
  have hq_cs : lyapEpsX Q * (Q.q * X * Y) ≤
      (lyapEpsX Q * Q.μ₁ / 4) * X ^ 2 + (lyapEpsX Q * (Q.q ^ 2 / Q.μ₁)) * Y ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left
      (cross_mul_le_weighted_sq (B := Q.q) (x := X) (y := Y) hμ₁) hεX_pos.le]
  have hx_cs : lyapEpsX Q * (-(Q.effBeta * x₁) * X * Z) ≤
      (lyapEpsX Q * Q.μ₁ / 4) * X ^ 2 + (lyapEpsX Q * (lyapA Q ^ 2 / Q.μ₁)) * Z ^ 2 := by
    have hkx : (-(Q.effBeta * x₁)) ^ 2 ≤ lyapA Q ^ 2 :=
      (neg_sq (Q.effBeta * x₁)).symm ▸ pow_le_pow_left₀ (mul_nonneg hβ.le hx₁0) hx₁a 2
    have h1 : -(Q.effBeta * x₁) * X * Z ≤ (Q.μ₁ / 4) * X ^ 2 + (lyapA Q ^ 2 / Q.μ₁) * Z ^ 2 :=
      (cross_mul_le_weighted_sq (B := -(Q.effBeta * x₁)) (x := X) (y := Z) hμ₁).trans (by gcongr)
    linarith [mul_le_mul_of_nonneg_left h1 hεX_pos.le]
  have hz_cs : Q.effBeta * z₂ * X * Y ≤ (lyapEpsX Q * Q.μ₁ / 4) * X ^ 2 +
      ((Q.effBeta * lyapDeltaZ Q) ^ 2 / (lyapEpsX Q * Q.μ₁)) * Y ^ 2 := by
    have hbz : (Q.effBeta * z₂) ^ 2 ≤ (Q.effBeta * lyapDeltaZ Q) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hβ.le hz₂0) (mul_le_mul_of_nonneg_left hz₂d hβ.le) 2
    exact (cross_mul_le_weighted_sq (B := Q.effBeta * z₂) (x := X) (y := Y)
      (mul_pos hεX_pos hμ₁)).trans (by gcongr)
  have hyz := yz_quadratic_form_bound (κ := Q.effBeta * x₁) (Y := Y) (Z := Z)
    (mul_nonneg hβ.le hx₁0) hx₁a (lyapW_mul_effProd Q) hA_pos hdisc
  have hxz : 0 ≤ (lyapEpsX Q * Q.effBeta * z₂) * X ^ 2 := by positivity
  have hy2 : (lyapEpsX Q * (Q.q ^ 2 / Q.μ₁)) * Y ^ 2 +
      ((Q.effBeta * lyapDeltaZ Q) ^ 2 / (lyapEpsX Q * Q.μ₁)) * Y ^ 2 ≤
      (lyapEta Q / 2) * Y ^ 2 := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Y)
  have hz2 := mul_le_mul_of_nonneg_right hεX2 (sq_nonneg Z)
  have h1 := mul_le_mul_of_nonneg_right (show lyapAlpha Q ≤ Q.μ₁ / 2 from min_le_left _ _)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (lyapEpsX Q * X ^ 2))
  have h2 := mul_le_mul_of_nonneg_right (show lyapAlpha Q ≤ lyapEta Q from min_le_right _ _)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * Y ^ 2)
  have h3 := mul_le_mul_of_nonneg_right (show lyapAlpha Q ≤ lyapEta Q from min_le_right _ _)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (lyapW Q * Z ^ 2))
  have hid :
      lyapEpsX Q * X * (-(Q.μ₁ + Q.effBeta * z₂) * X + Q.q * Y - Q.effBeta * x₁ * Z) +
          Y * (Q.effBeta * z₂ * X - (Q.μ₂ + Q.q) * Y + Q.effBeta * x₁ * Z) +
          lyapW Q * Z * (Q.effProd * Y - Q.μ₃ * Z) =
        -(lyapEpsX Q * Q.μ₁) * X ^ 2 - (lyapEpsX Q * Q.effBeta * z₂) * X ^ 2 +
          lyapEpsX Q * (Q.q * X * Y) + lyapEpsX Q * (-(Q.effBeta * x₁) * X * Z) +
          Q.effBeta * z₂ * X * Y + (-(Q.μ₂ + Q.q) * Y ^ 2 +
            (Q.effBeta * x₁ + lyapW Q * Q.effProd) * Y * Z - lyapW Q * Q.μ₃ * Z ^ 2) := by ring
  rw [hid]; linarith [mul_nonneg hη₀_pos.le (mul_nonneg hw_pos.le (sq_nonneg Z))]

private lemma weighted_diff_exp_decay_on_Ici {Q : NonautParams} (hsub : NonautSubthreshold Q)
    {t₀ s₁ t : ℝ} (hs₁ : t₀ ≤ s₁) (ht : s₁ ≤ t) {x₀ y₀ : State}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hbound : ∀ s ∈ Ici s₁,
      Q.effBeta * nonautSol Q t₀ x₀ s 0 ≤ lyapA Q ∧ nonautSol Q t₀ y₀ s 2 ≤ lyapDeltaZ Q) :
    let W := fun s : ℝ ↦ (1 / 2 : ℝ) *
      (lyapEpsX Q * (nonautSol Q t₀ x₀ s 0 - nonautSol Q t₀ y₀ s 0) ^ 2 +
        (nonautSol Q t₀ x₀ s 1 - nonautSol Q t₀ y₀ s 1) ^ 2 +
        lyapW Q * (nonautSol Q t₀ x₀ s 2 - nonautSol Q t₀ y₀ s 2) ^ 2)
    W t ≤ W s₁ * Real.exp (-lyapAlpha Q * (t - s₁)) := by
  intro W; let u₁ := nonautSol Q t₀ x₀; let u₂ := nonautSol Q t₀ y₀
  have hu₁ := nonautSol_spec Q t₀ hx₀; have hu₂ := nonautSol_spec Q t₀ hy₀
  let X := fun s ↦ u₁ s 0 - u₂ s 0; let Y := fun s ↦ u₁ s 1 - u₂ s 1
  let Z := fun s ↦ u₁ s 2 - u₂ s 2; let Z' := fun s ↦ Q.effProd * Y s - Q.μ₃ * Z s
  let X' := fun s ↦ -(Q.μ₁ + Q.effBeta * u₂ s 2) * X s + Q.q * Y s - Q.effBeta * u₁ s 0 * Z s
  let Y' := fun s ↦ Q.effBeta * u₂ s 2 * X s - (Q.μ₂ + Q.q) * Y s + Q.effBeta * u₁ s 0 * Z s
  let W' : ℝ → ℝ := fun s ↦ lyapEpsX Q * X s * X' s + Y s * Y' s + lyapW Q * Z s * Z' s
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ u₁ s i - u₂ s i) (Ici s₁) :=
    ((coord_continuousOn hu₁.continuousOn i).sub (coord_continuousOn hu₂.continuousOn i)).mono
      (Ici_subset_Ici.mpr hs₁)
  have hW_deriv : ∀ s ∈ Ici s₁, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    have hcd (i : Fin 3) : HasDerivWithinAt (fun r ↦ u₁ r i - u₂ r i)
        (nonautField Q.toParams Q.Λ s (u₁ s) i - nonautField Q.toParams Q.Λ s (u₂ s) i)
        (Ici s) s :=
      (hasDerivWithinAt_coord (hu₁.hasDerivWithinAt_Ici (hs₁.trans hs)) i).sub
        (hasDerivWithinAt_coord (hu₂.hasDerivWithinAt_Ici (hs₁.trans hs)) i)
    have hsq : ∀ {f : ℝ → ℝ} {f' c : ℝ}, HasDerivWithinAt f f' (Ici s) s →
        HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * (c * f r ^ 2)) (c * f s * f') (Ici s) s :=
      fun hf ↦ by convert ((hf.pow 2).const_mul _).const_mul (1 / 2 : ℝ) using 1; ring
    have hXd : HasDerivWithinAt X (X' s) (Ici s) s := (hcd 0).congr_deriv
      (by simp only [nonautField_apply_zero]; dsimp only [X, Y, Z, X']; ring)
    have hYd : HasDerivWithinAt Y (Y' s) (Ici s) s := (hcd 1).congr_deriv
      (by simp only [nonautField_apply_one]; dsimp only [X, Y, Z, Y']; ring)
    have hZd : HasDerivWithinAt Z (Z' s) (Ici s) s := (hcd 2).congr_deriv
      (by simp only [nonautField_apply_two]; dsimp only [Y, Z, Z']; ring)
    have hsqY := hsq hYd (c := 1); simp only [one_mul] at hsqY
    exact (((hsq hXd (c := lyapEpsX Q)).add hsqY).add (hsq hZd (c := lyapW Q))).congr
      (fun r _ ↦ by simp only [Pi.add_apply]; dsimp only [W, X, Y, Z]; ring)
      (by simp only [Pi.add_apply]; dsimp only [X, Y, Z]; ring)
  have hW_le : ∀ s ∈ Ici s₁, W' s ≤ -lyapAlpha Q * W s := fun s hs ↦
    weighted_diff_lyapunov_deriv_le hsub
      (mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hx₀ (hs₁.trans hs))).1
      (hbound s hs).1
      (mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hy₀ (hs₁.trans hs))).2.2
      (hbound s hs).2
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (continuousOn_const.mul (((continuousOn_const.mul ((hc 0).pow 2)).add ((hc 1).pow 2)).add
      (continuousOn_const.mul ((hc 2).pow 2)))) hW_deriv hW_le ht

private lemma subthreshold_wait_x_and_z (Q : NonautParams) (hsub : NonautSubthreshold Q)
    {R : ℝ} (hR : 0 < R) :
    ∃ T ≥ 0, ∀ t₀ : ℝ, ∀ z₀ ∈ ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall 0 R,
      (∀ s ≥ t₀ + T, nonautSol Q t₀ z₀ s 0 ≤ Q.ΛM / Q.muStar + subthresholdDeltaX Q) ∧
      (∀ s ≥ t₀ + T, nonautSol Q t₀ z₀ s 2 ≤ lyapDeltaZ Q) := by
  obtain ⟨hδx, _, _, _, _, hδz⟩ := lyap_pos hsub; obtain ⟨hw_yz_pos, hγ_yz_pos⟩ := yz_pos hsub
  let M_R : ℝ := max (2 * R) (Q.ΛM / Q.muStar); let Z_R : ℝ := max R (Q.effProd * M_R / Q.μ₃)
  let E_max : ℝ := M_R + yzWeight Q * Z_R
  have hE_max_pos : 0 < E_max := by
    have : 0 < M_R := lt_max_of_lt_left (mul_pos zero_lt_two hR); positivity
  have hwait1 := wait_sum_le_of_closedBall Q hR hδx
  let T₁ : ℝ := Real.log (max (2 * R / subthresholdDeltaX Q) 1) / Q.muStar
  let T₂ : ℝ := Real.log (max ((E_max / yzWeight Q) / lyapDeltaZ Q) 1) / yzRate Q
  have hT₂_nn : 0 ≤ T₂ := div_nonneg (Real.log_nonneg (le_max_right _ _)) hγ_yz_pos.le
  refine ⟨T₁ + T₂, add_nonneg hwait1.1 hT₂_nn, fun t₀ z₀ hz₀ ↦ ?_⟩
  have hz_bd : ∀ i : Fin 3, z₀ i ≤ R := fun i ↦ (abs_le.mp ((abs_coord_le_norm z₀ i).trans
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₀.2))).2
  have hx_wait : ∀ s ≥ t₀ + T₁, nonautSol Q t₀ z₀ s 0 ≤ Q.ΛM / Q.muStar + subthresholdDeltaX Q :=
    fun s hs ↦ by
      have hsnn := mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hz₀.1
        (t₀ := t₀) (t := s) (by dsimp only [T₁] at hs; linarith [hwait1.1]))
      linarith [hwait1.2 t₀ z₀ hz₀ s (by dsimp only [T₁] at hs; exact hs)]
  refine ⟨fun s hs ↦ hx_wait s (by linarith [hT₂_nn]), fun s hs ↦ ?_⟩
  let s₀ : ℝ := t₀ + T₁; have hs₀_ge : t₀ ≤ s₀ := by dsimp only [s₀, T₁]; linarith [hwait1.1]
  have hs_ge_s₀ : s₀ ≤ s := by dsimp only [s₀]; linarith
  have hdec := yz_lyapunov_decay_of_x_le hsub hz₀.1 hs₀_ge hx_wait s hs_ge_s₀
  have hsnn := mem_nonnegOrthant_iff_coords.mp
    (nonautSol_mem_nonnegOrthant Q hz₀.1 (hs₀_ge.trans hs_ge_s₀))
  have hs₀_nn := mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hz₀.1 hs₀_ge)
  have hM_z : nonautXYBound Q z₀ ≤ M_R := by
    rw [nonautXYBound_def]
    exact max_le (le_max_of_le_left (by linarith [hz_bd 0, hz_bd 1])) (le_max_right _ _)
  have hs₀_2 : nonautSol Q t₀ z₀ s₀ 2 ≤ Z_R := (nonautSol_z_le_max Q hz₀.1 hs₀_ge).trans (by
    rw [nonautZBound_def]; exact max_le (le_max_of_le_left (hz_bd 2)) (le_max_of_le_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_z Q.effProd_pos.le) Q.hμ₃.le)))
  have hE_s₀ : nonautSol Q t₀ z₀ s₀ 1 + yzWeight Q * nonautSol Q t₀ z₀ s₀ 2 ≤ E_max :=
    add_le_add (by linarith [(nonautSol_sum_le Q hz₀.1 hs₀_ge).2, hs₀_nn.1])
      (mul_le_mul_of_nonneg_left hs₀_2 hw_yz_pos.le)
  have hexp_le := exp_neg_mul_le_div (div_pos hE_max_pos hw_yz_pos) hδz hγ_yz_pos rfl
    (show s - s₀ ≥ T₂ by dsimp only [s₀]; linarith)
  refine (mul_le_mul_iff_right₀ hw_yz_pos).mp
    ((by linarith [hsnn.2.1] : _ ≤ nonautSol Q t₀ z₀ s 1 + yzWeight Q * _).trans
      ((hdec.trans (mul_le_mul hE_s₀ hexp_le (Real.exp_pos _).le hE_max_pos.le)).trans_eq
        (by field_simp [hw_yz_pos.ne', hE_max_pos.ne'])))

private lemma weighted_sq_sandwich {ε_X w : ℝ} (u v : State) :
    let c_min := min ε_X (min 1 w); let c_max := max ε_X (max 1 w)
    (1 / 2 : ℝ) * c_min * dist u v ^ 2 ≤
        (1 / 2 : ℝ) * (ε_X * (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + w * (u 2 - v 2) ^ 2) ∧
      (1 / 2 : ℝ) * (ε_X * (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + w * (u 2 - v 2) ^ 2) ≤
        (1 / 2 : ℝ) * c_max * dist u v ^ 2 := by
  intro c_min c_max; rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  exact ⟨by nlinarith [min_le_left ε_X (min 1 w),
      (min_le_right ε_X (min 1 w)).trans (min_le_left 1 w),
      (min_le_right ε_X (min 1 w)).trans (min_le_right 1 w),
      sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)],
    by nlinarith [le_max_left ε_X (max 1 w),
      (le_max_left 1 w).trans (le_max_right ε_X (max 1 w)),
      (le_max_right 1 w).trans (le_max_right ε_X (max 1 w)),
      sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]⟩

/-- Uniform strictly contracting property: under `HBV.NonautSubthreshold Q`, `HBV.nonautProcess Q`
is uniformly strictly contracting on `ODE.nonnegOrthant (Fin 3)` relative to `0`. -/
theorem uniformStrictlyContracting_nonautProcess (Q : NonautParams)
    (hsub : NonautSubthreshold Q) : Dynamics.IsUniformlyStrictlyContractingOn
      (nonautProcess Q) (ODE.nonnegOrthant (Fin 3)) 0 := by
  rw [Dynamics.isUniformlyStrictlyContractingOn_iff]
  intro R hR; obtain ⟨_, _, hw_lyap, hη_pos, hεX_pos, _⟩ := lyap_pos hsub
  have hα_pos : 0 < lyapAlpha Q := lt_min (half_pos Q.hμ₁) hη_pos
  obtain ⟨T, hT_nn, hwait⟩ := subthreshold_wait_x_and_z Q hsub hR
  let L_R : ℝ := (boxLipConst Q.toParams (ballBoxRadius Q (‖(0 : State)‖ + R)) : ℝ)
  have hL_R_nn : 0 ≤ L_R := (boxLipConst Q.toParams _).2
  let c_min : ℝ := min (lyapEpsX Q) (min 1 (lyapW Q))
  let c_max : ℝ := max (lyapEpsX Q) (max 1 (lyapW Q))
  have hc_min_pos : 0 < c_min := lt_min hεX_pos (lt_min zero_lt_one hw_lyap)
  have hc_max_pos : 0 < c_max := lt_max_of_lt_left hεX_pos
  let K_R : ℝ := (c_max / c_min) * Real.exp ((2 * L_R + lyapAlpha Q) * T)
  have hc_ratio : 1 ≤ c_max / c_min :=
    (one_le_div hc_min_pos).mpr ((min_le_left _ _).trans (le_max_left _ _))
  refine ⟨K_R, mul_pos (div_pos hc_max_pos hc_min_pos) (Real.exp_pos _),
    lyapAlpha Q, hα_pos, fun t₀ t ht x₀ hx₀ y₀ hy₀ ↦ ?_⟩
  have h_early : ∀ s ∈ Icc t₀ (t₀ + T), dist (nonautSol Q t₀ x₀ s) (nonautSol Q t₀ y₀ s) ^ 2 ≤
      Real.exp (2 * L_R * T) * dist x₀ y₀ ^ 2 := fun s hs ↦ by
    have h2 : dist (nonautSol Q t₀ x₀ s) (nonautSol Q t₀ y₀ s) ≤
        dist x₀ y₀ * Real.exp (L_R * T) :=
      (nonautSol_dist_le_of_closedBall Q hs.1 hx₀ hy₀).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hL_R_nn))
        dist_nonneg)
    have hsq := pow_le_pow_left₀ dist_nonneg h2 2
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (L_R * T) = 2 * L_R * T by
      norm_num; ring, mul_comm (dist x₀ y₀ ^ 2)] at hsq; exact hsq
  rcases le_or_gt t (t₀ + T) with ht_early | ht_late
  · have hexp : Real.exp (2 * L_R * T) ≤
        Real.exp ((2 * L_R + lyapAlpha Q) * T) * Real.exp (-lyapAlpha Q * (t - t₀)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [ht_early, hα_pos]
    rw [nonautProcess_def, nonautProcess_def]
    exact (h_early t ⟨ht, ht_early⟩).trans (mul_le_mul_of_nonneg_right (hexp.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le hc_ratio)
        (Real.exp_pos _).le)) (sq_nonneg _))
  · let s₁ : ℝ := t₀ + T
    have hW_decay := weighted_diff_exp_decay_on_Ici hsub (t₀ := t₀) (s₁ := s₁) (t := t)
      (by dsimp only [s₁]; linarith) ht_late.le hx₀.1 hy₀.1 fun s hs ↦
      ⟨mul_le_mul_of_nonneg_left ((hwait t₀ x₀ hx₀).1 s hs) Q.effBeta_pos.le,
        (hwait t₀ y₀ hy₀).2 s hs⟩
    have hW_low := (weighted_sq_sandwich (ε_X := lyapEpsX Q) (w := lyapW Q)
      (nonautSol Q t₀ x₀ t) (nonautSol Q t₀ y₀ t)).1
    have hW_up := (weighted_sq_sandwich (ε_X := lyapEpsX Q) (w := lyapW Q)
      (nonautSol Q t₀ x₀ s₁) (nonautSol Q t₀ y₀ s₁)).2
    have h1 : c_min * dist (nonautSol Q t₀ x₀ t) (nonautSol Q t₀ y₀ t) ^ 2 ≤
        c_max * dist (nonautSol Q t₀ x₀ s₁) (nonautSol Q t₀ y₀ s₁) ^ 2 *
          Real.exp (-lyapAlpha Q * (t - s₁)) := by
      linarith [hW_low.trans (hW_decay.trans
        (mul_le_mul_of_nonneg_right hW_up (Real.exp_pos _).le))]
    have hexp_mul : Real.exp (2 * L_R * T) * Real.exp (-lyapAlpha Q * (t - s₁)) =
        Real.exp ((2 * L_R + lyapAlpha Q) * T) * Real.exp (-lyapAlpha Q * (t - t₀)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s₁]; ring
    rw [nonautProcess_def, nonautProcess_def, ← mul_le_mul_iff_right₀ hc_min_pos]
    calc c_min * dist (nonautSol Q t₀ x₀ t) (nonautSol Q t₀ y₀ t) ^ 2
      _ ≤ c_max * (Real.exp (2 * L_R * T) * dist x₀ y₀ ^ 2) *
            Real.exp (-lyapAlpha Q * (t - s₁)) :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (h_early s₁ ⟨by linarith, le_rfl⟩) hc_max_pos.le) (Real.exp_pos _).le)
      _ = c_min * (K_R * Real.exp (-lyapAlpha Q * (t - t₀)) * dist x₀ y₀ ^ 2) := by
          dsimp only [K_R]
          rw [show c_max * (Real.exp (2 * L_R * T) * dist x₀ y₀ ^ 2) *
              Real.exp (-lyapAlpha Q * (t - s₁)) = c_max * dist x₀ y₀ ^ 2 *
              (Real.exp (2 * L_R * T) * Real.exp (-lyapAlpha Q * (t - s₁))) by ring, hexp_mul]
          field_simp [hc_min_pos.ne']

/-- Uniform strict contraction on `ODE.nonnegOrthant (Fin 3)` directly under
`HBV.NonautContractingCond Q b₁` (`0 ≤ b₁`). -/
theorem uniformStrictlyContracting_of_contractingCond (Q : NonautParams) {b₁ : ℝ}
    (hb₁ : 0 ≤ b₁) (hcond : NonautContractingCond Q b₁) :
    Dynamics.IsUniformlyStrictlyContractingOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3)) 0 :=
  uniformStrictlyContracting_nonautProcess Q (hcond.nonautSubthreshold hb₁)

/-- Singleton pullback attractor, unique bounded disease-free entire solution, and global forward
and pullback exponential stability under `HBV.NonautSubthreshold Q`. -/
theorem nonaut_singleton_pullbackAttractor_and_exp_stability
    (Q : NonautParams) (hsub : NonautSubthreshold Q) :
    ∃ ξ : ℝ → State,
      (∀ t, ξ t ∈ absorbingSet Q) ∧ (∀ t, ξ t = mkState (ξ t 0) 0 0) ∧
      (∀ t, HasDerivAt ξ (nonautField Q.toParams Q.Λ t (ξ t)) t) ∧
      Dynamics.IsEntireSolutionOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3)) ξ ∧
      (∀ t, Dynamics.pullbackImageInter (nonautProcess Q) (absorbingSet Q) t = {ξ t}) ∧
      Dynamics.IsPullbackAttractorOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3))
        (fun t ↦ {ξ t}) ∧
      Dynamics.IsForwardAttractingOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3))
        (fun t ↦ {ξ t}) ∧
      (∀ B ⊆ ODE.nonnegOrthant (Fin 3), Bornology.IsBounded B →
        ∃ T ≥ 0, ∃ C > 0, ∃ α > 0, ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B,
          dist (nonautProcess Q t t₀ x) (ξ t) ^ 2 ≤ C * Real.exp (-α * (t - t₀))) ∧
      (∀ R > 0, ∃ K_c > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t →
        ∀ x ∈ ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall 0 R,
          dist (nonautProcess Q t t₀ x) (ξ t) ^ 2 ≤
            K_c * Real.exp (-α * (t - t₀)) * dist x (ξ t₀) ^ 2) ∧
      (∀ η : ℝ → State, Dynamics.IsEntireSolutionOn (nonautProcess Q)
        (ODE.nonnegOrthant (Fin 3)) η → Bornology.IsBounded (Set.range η) → η = ξ) := by
  obtain ⟨ξ, hξ_K, hξ_sol, hA_eq, hAtt, hFwd, hAbs_rate, hBall_rate, hUniq⟩ :=
    Dynamics.exists_unique_entireSolution_of_isUniformlyStrictlyContractingOn
      (isSpatialProcessOn_nonautProcess Q) (nonempty_absorbingSet Q) (isCompact_absorbingSet Q)
      (fun _ _ ht ↦ absorbingSet_posInvariant Q ht) (isUniformlyAbsorbingOn_absorbingSet Q)
      (uniformStrictlyContracting_nonautProcess Q hsub)
  have hξ_xy_le : ∀ t, ξ t 0 ≤ Q.ΛM / Q.muStar := fun t ↦ by
    have hle_n : ∀ n : ℕ, ξ t 0 ≤ (Q.ΛM / Q.muStar + 1) * Real.exp (-Q.muStar * (n : ℝ)) +
        Q.ΛM / Q.muStar := fun n ↦ by
      have hst : t - (n : ℝ) ≤ t := by linarith
      have hmem := mem_absorbingSet_iff.mp (hξ_K (t - (n : ℝ)))
      have hexp := nonautSol_sum_exp_le Q hmem.1 hst
      rw [show nonautSol Q (t - (n : ℝ)) (ξ (t - (n : ℝ))) t = ξ t from hξ_sol.map_eq hst,
        show t - (t - (n : ℝ)) = (n : ℝ) by ring] at hexp
      linarith [mul_le_mul_of_nonneg_right hmem.2.1 (Real.exp_pos (-Q.muStar * (n : ℝ))).le,
        mul_le_of_le_one_right (div_nonneg Q.ΛM_pos.le Q.muStar_pos.le)
          (by linarith [Real.exp_pos (-Q.muStar * (n : ℝ))] :
            1 - Real.exp (-Q.muStar * (n : ℝ)) ≤ 1),
        (mem_nonnegOrthant_iff_coords.mp (hξ_sol.mem t)).2.1]
    simpa only [zero_add] using le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_mul_exp_neg_nat Q.muStar_pos (C := Q.ΛM / Q.muStar + 1)).add_const
        (Q.ΛM / Q.muStar)) (Eventually.of_forall hle_n)
  have hξ_dfe : ∀ t, ξ t = mkState (ξ t 0) 0 0 := fun t ↦ by
    obtain ⟨hw_pos, hγ_pos⟩ := yz_pos hsub
    let M₀ : ℝ := Q.ΛM / Q.muStar + 1; let N₀ : ℝ := Q.effProd * M₀ / Q.μ₃ + 1
    have h_all : ∀ n : ℕ, ξ t 1 + yzWeight Q * ξ t 2 ≤
        (M₀ + yzWeight Q * N₀) * Real.exp (-yzRate Q * (n : ℝ)) := fun n ↦ by
      have hst : t - (n : ℝ) ≤ t := by linarith
      have hmem := mem_absorbingSet_iff.mp (hξ_K (t - (n : ℝ)))
      have h1 := yz_lyapunov_decay_of_x_le hsub hmem.1 le_rfl (fun s hs ↦ by
        rw [show nonautSol Q (t - (n : ℝ)) (ξ (t - (n : ℝ))) s = ξ s from hξ_sol.map_eq hs]
        linarith [hξ_xy_le s, (lyap_pos hsub).1]) t hst
      rw [show nonautSol Q (t - (n : ℝ)) (ξ (t - (n : ℝ))) t = ξ t from hξ_sol.map_eq hst,
        nonautSol_init, show t - (t - (n : ℝ)) = (n : ℝ) by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (add_le_add (by linarith [hmem.2.1,
        (mem_nonnegOrthant_iff_coords.mp hmem.1).1] : ξ (t - (n : ℝ)) 1 ≤ M₀)
        (mul_le_mul_of_nonneg_left hmem.2.2 hw_pos.le)) (Real.exp_pos _).le)
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_mul_exp_neg_nat hγ_pos (C := M₀ + yzWeight Q * N₀)) (Eventually.of_forall h_all)
    have htnn := mem_nonnegOrthant_iff_coords.mp (hξ_sol.mem t)
    ext i; fin_cases i <;> simp [mkState_zero, mkState_one, mkState_two,
      (by nlinarith [hw_pos, htnn.2.1, htnn.2.2] : ξ t 1 = 0),
      (by nlinarith [hw_pos, htnn.2.1, htnn.2.2] : ξ t 2 = 0)]
  have hξ_deriv : ∀ t, HasDerivAt ξ (nonautField Q.toParams Q.Λ t (ξ t)) t := fun t ↦ by
    have hd := ((nonautSol_spec Q (t - 1) (hξ_sol.mem (t - 1))).hasDerivAt
      (by linarith : t - 1 < t)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds (by linarith : t - 1 < t)] with s hs
        exact (hξ_sol.map_eq hs.le).symm)
    rwa [show nonautSol Q (t - 1) (ξ (t - 1)) t = ξ t from hξ_sol.map_eq (by linarith)] at hd
  exact ⟨ξ, hξ_K, hξ_dfe, hξ_deriv, hξ_sol, hA_eq, hAtt, hFwd, hAbs_rate, hBall_rate, hUniq⟩

/-- Combined `L¹` uniform bound, singleton disease-free pullback attractor, and exponential
stability under `Q.effProd < Q.μ₂` and `HBV.NonautContractingCond Q b₁` (`0 ≤ b₁`), including
`HasDerivAt` and both explicit exponential stability rates. -/
theorem nonaut_thm42_of_contractingCond (Q : NonautParams) {b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (h : Q.effProd < Q.μ₂ ∧ NonautContractingCond Q b₁) :
    (∀ t₀ : ℝ, ∀ u₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ t ≥ t₀,
      let α := min Q.μ₁ (min (Q.μ₂ - Q.effProd) Q.μ₃)
      nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 + nonautSol Q t₀ u₀ t 2 ≤
        max (u₀ 0 + u₀ 1 + u₀ 2) (Q.ΛM / α)) ∧
    (∃ ξ : ℝ → State,
      (∀ t, ξ t ∈ absorbingSet Q) ∧ (∀ t, ξ t = mkState (ξ t 0) 0 0) ∧
      (∀ t, HasDerivAt ξ (nonautField Q.toParams Q.Λ t (ξ t)) t) ∧
      Dynamics.IsEntireSolutionOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3)) ξ ∧
      (∀ t, Dynamics.pullbackImageInter (nonautProcess Q) (absorbingSet Q) t = {ξ t}) ∧
      Dynamics.IsPullbackAttractorOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3))
        (fun t ↦ {ξ t}) ∧
      Dynamics.IsForwardAttractingOn (nonautProcess Q) (ODE.nonnegOrthant (Fin 3))
        (fun t ↦ {ξ t}) ∧
      (∀ B ⊆ ODE.nonnegOrthant (Fin 3), Bornology.IsBounded B →
        ∃ T ≥ 0, ∃ C > 0, ∃ α > 0, ∀ t₀ t, t₀ + T ≤ t → ∀ x ∈ B,
          dist (nonautProcess Q t t₀ x) (ξ t) ^ 2 ≤ C * Real.exp (-α * (t - t₀))) ∧
      (∀ R > 0, ∃ K_c > 0, ∃ α > 0, ∀ t₀ t, t₀ ≤ t →
        ∀ x ∈ ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall 0 R,
          dist (nonautProcess Q t t₀ x) (ξ t) ^ 2 ≤
            K_c * Real.exp (-α * (t - t₀)) * dist x (ξ t₀) ^ 2) ∧
      (∀ η : ℝ → State, Dynamics.IsEntireSolutionOn (nonautProcess Q)
        (ODE.nonnegOrthant (Fin 3)) η → Bornology.IsBounded (Set.range η) → η = ξ)) :=
  ⟨fun _ _ hu₀ _ ht ↦ nonautSol_l1_le Q h.1 hu₀ ht,
    nonaut_singleton_pullbackAttractor_and_exp_stability Q (h.2.nonautSubthreshold hb₁)⟩

/-! ## 3. Erratum Counterexamples, Active Witness, and Table `set2` Analysis -/

/-- Explicit counterexample showing `Q.Λm < Q.ΛM` and `Q.effProd < Q.μ₂` alone do not imply
`Dynamics.IsUniformlyStrictlyContractingOn` for `HBV.nonautProcess Q` on
`ODE.nonnegOrthant (Fin 3)`. -/
theorem counterexample_nonaut_thm41_mu2_gt_effProd_insufficient :
    ∃ Q : NonautParams, Q.Λm < Q.ΛM ∧ Q.effProd < Q.μ₂ ∧
      ¬ Dynamics.IsUniformlyStrictlyContractingOn (nonautProcess Q)
          (ODE.nonnegOrthant (Fin 3)) 0 := by
  let Q : NonautParams :=
    { μ₁ := 1, μ₂ := 2, μ₃ := 1 / 2, β := 2, η := 1 / 2, ε := 1 / 2, p := 2, q := 1
      hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
      hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
      hp := by norm_num, hq := by norm_num, Λ := fun _ ↦ 10, Λm := 9, ΛM := 11
      hΛm_pos := by norm_num, hΛ_le := by norm_num, hΛ_cont := continuous_const
      hΛ_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩ }
  refine ⟨Q, by norm_num [Q], by rw [Params.effProd_def]; norm_num [Q], fun hUSC ↦ ?_⟩
  let u₁ : State := mkState 10 0 0; let u₂ : State := mkState (3 / 2) (17 / 4) (17 / 2)
  have hball (a b c : ℝ) (habc : a ^ 2 + b ^ 2 + c ^ 2 ≤ 144) :
      mkState a b c ∈ Metric.closedBall (0 : State) 12 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mkState_zero, mkState_one, mkState_two]
    linarith
  have hnn (a b c : ℝ) (h0 : 0 ≤ a) (h1 : 0 ≤ b) (h2 : 0 ≤ c) :
      mkState a b c ∈ ODE.nonnegOrthant (Fin 3) :=
    mem_nonnegOrthant_iff_coords.mpr (by simp [h0, h1, h2])
  have hzero_mk (a b c : ℝ) (h0 : Q.Λ 0 - Q.μ₁ * a - Q.effBeta * a * c + Q.q * b = 0)
      (h1 : Q.effBeta * a * c - Q.μ₂ * b - Q.q * b = 0) (h2 : Q.effProd * b - Q.μ₃ * c = 0)
      (t : ℝ) : nonautField Q.toParams Q.Λ t (mkState a b c) = 0 := by
    have hΛt : Q.Λ t = Q.Λ 0 := rfl; ext i; fin_cases i <;>
      [change nonautField Q.toParams Q.Λ t (mkState a b c) 0 = 0;
       change nonautField Q.toParams Q.Λ t (mkState a b c) 1 = 0;
       change nonautField Q.toParams Q.Λ t (mkState a b c) 2 = 0] <;>
      simp [nonautField_apply_zero, nonautField_apply_one, nonautField_apply_two,
        mkState_zero, mkState_one, mkState_two, hΛt, h0, h1, h2]
  have hu₁_nn := hnn 10 0 0 (by norm_num) le_rfl le_rfl
  have hu₂_nn := hnn (3 / 2) (17 / 4) (17 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hzero₁ := hzero_mk 10 0 0 (by rw [Params.effBeta_def]; norm_num [Q])
    (by rw [Params.effBeta_def]; norm_num [Q]) (by rw [Params.effProd_def]; norm_num [Q])
  have hzero₂ := hzero_mk (3 / 2) (17 / 4) (17 / 2) (by rw [Params.effBeta_def]; norm_num [Q])
    (by rw [Params.effBeta_def]; norm_num [Q]) (by rw [Params.effProd_def]; norm_num [Q])
  have hfix (u : State) (hu : u ∈ ODE.nonnegOrthant (Fin 3))
      (hz : ∀ t, nonautField Q.toParams Q.Λ t u = 0) (t : ℝ) (ht : 0 ≤ t) :
      nonautProcess Q t 0 u = u := by
    rw [nonautProcess_def, ← nonautSol_eq_of_isNonautSolOnIci hu (isNonautSolOnIci_iff.mpr
      ⟨rfl, fun s _ ↦ (hz s).symm ▸ (hasDerivAt_const s u).hasDerivWithinAt⟩) ht]
  obtain ⟨K, hK, α, hα, hbound⟩ :=
    Dynamics.isUniformlyStrictlyContractingOn_iff.mp hUSC 12 (by norm_num)
  let t : ℝ := max 0 (Real.log (max (2 * K) 1) / α); have ht0 : 0 ≤ t := le_max_left _ _
  have hcontr := hbound 0 t ht0 u₁ ⟨hu₁_nn, hball 10 0 0 (by norm_num)⟩ u₂
    ⟨hu₂_nn, hball (3 / 2) (17 / 4) (17 / 2) (by norm_num)⟩
  rw [hfix u₁ hu₁_nn hzero₁ t ht0, hfix u₂ hu₂_nn hzero₂ t ht0, sub_zero] at hcontr
  have hexp_lt : K * Real.exp (-α * t) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (exp_neg_mul_le_div (mul_pos zero_lt_two hK) zero_lt_one hα
      (by simp) (le_max_right _ _)) hK.le).trans_eq (by field_simp [hK.ne'])
  have hdist_pos : 0 < dist u₁ u₂ ^ 2 := sq_pos_of_pos (dist_pos.mpr fun heq ↦ by
    have h1 := congrArg (fun v : State ↦ v 1) heq; simp only [u₁, u₂, mkState_one] at h1
    norm_num at h1)
  nlinarith

/-- Joint non-vacuity witness on `HBV.exampleNonautParams` (`Λ(t) = cos (2 * t + π / 3) + 10`). -/
theorem nonaut_thm42_example_witness :
    0 < exampleNonautParams.Λm ∧ exampleNonautParams.Λm < exampleNonautParams.ΛM ∧
      exampleNonautParams.Λ 0 ≠ exampleNonautParams.Λ (Real.pi / 2) ∧
      exampleNonautParams.effProd < exampleNonautParams.μ₂ ∧
      NonautContractingCond exampleNonautParams 15 ∧
      (∃ ξ : ℝ → State, (∀ t, ξ t = mkState (ξ t 0) 0 0) ∧
        Dynamics.IsPullbackAttractorOn (nonautProcess exampleNonautParams)
          (ODE.nonnegOrthant (Fin 3)) (fun t ↦ {ξ t}) ∧
        Dynamics.IsForwardAttractingOn (nonautProcess exampleNonautParams)
          (ODE.nonnegOrthant (Fin 3)) (fun t ↦ {ξ t})) := by
  obtain ⟨h0, hlt, hnc⟩ := exampleNonautParams_active
  obtain ⟨hprod, hcc, _⟩ := exampleNonautParams_conds
  obtain ⟨_, ξ, _, hdfe, _, _, _, hAtt, hFwd, _⟩ :=
    nonaut_thm42_of_contractingCond exampleNonautParams (by norm_num) ⟨hprod, hcc⟩
  exact ⟨h0, hlt, hnc, hprod, hcc, ξ, hdfe, hAtt, hFwd⟩

/-- **Global boundedness of autonomous and nonautonomous trajectories for the parameter tuple
`μ₁ = 6, μ₂ = 7, μ₃ = 1 / 10, β = 3 / 10, η = 1 / 2, ε = 1 / 10, p = 5, q = 10, Λ = 20`**: these
parameters satisfy `(1 - ε) * p < μ₂` and `1 < R₀`, violate the third viral contraction inequality
(hence fail `HBV.NonautContractingCond Q b₁` whenever `Q.toParams = P.toParams` and `20 ≤ Q.ΛM`),
yet every autonomous trajectory `autoSol P t₀ u₀` and nonautonomous trajectory `nonautSol Q t₀ u₀`
remains globally nonnegative and uniformly bounded. -/
theorem table_set2_bounded_auto_and_nonaut :
    ∃ P : AutoParams,
      P.μ₁ = 6 ∧ P.μ₂ = 7 ∧ P.μ₃ = 1 / 10 ∧ P.β = 3 / 10 ∧ P.η = 1 / 2 ∧
      P.ε = 1 / 10 ∧ P.p = 5 ∧ P.q = 10 ∧ P.Λ = 20 ∧
      P.effProd < P.μ₂ ∧ 1 < basicReprodNum P ∧
      ¬ (P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃) ∧
      (∀ Q : NonautParams, Q.toParams = P.toParams → 20 ≤ Q.ΛM →
        ∀ b₁ : ℝ, ¬ NonautContractingCond Q b₁) ∧
      (∀ t₀ : ℝ, ∀ u₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ t ≥ t₀,
        autoSol P t₀ u₀ t ∈ ODE.nonnegOrthant (Fin 3) ∧
        autoSol P t₀ u₀ t 0 + autoSol P t₀ u₀ t 1 ≤ max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) ∧
        autoSol P t₀ u₀ t 2 ≤
          max (u₀ 2) (P.effProd * max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) / P.μ₃)) ∧
      (∀ Q : NonautParams, Q.toParams = P.toParams →
        ∀ t₀ : ℝ, ∀ u₀ ∈ ODE.nonnegOrthant (Fin 3), ∀ t ≥ t₀,
          nonautSol Q t₀ u₀ t ∈ ODE.nonnegOrthant (Fin 3) ∧
          (let α := min Q.μ₁ (min (Q.μ₂ - Q.effProd) Q.μ₃)
          nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 + nonautSol Q t₀ u₀ t 2 ≤
            max (u₀ 0 + u₀ 1 + u₀ 2) (Q.ΛM / α))) := by
  let P : AutoParams :=
    { μ₁ := 6, μ₂ := 7, μ₃ := 1 / 10, β := 3 / 10, η := 1 / 2, ε := 1 / 10, p := 5, q := 10
      Λ := 20, hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
      hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
      hp := by norm_num, hq := by norm_num, hΛ := by norm_num }
  have hprod : P.effProd < P.μ₂ := by rw [Params.effProd_def]; norm_num [P]
  have hR0 : 1 < basicReprodNum P := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]; norm_num [P]
  have hfail : ¬ (P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃) := by
    rw [Params.effProd_def, Params.effBeta_def, Params.muStar_def]; norm_num [P]
  refine ⟨P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hprod, hR0, hfail, ?_,
    fun _ _ hu₀ _ ht ↦ ⟨(autoSol_mem_nonnegOrthant P hu₀ ht).1,
      (autoSol_sum_le P hu₀ ht).2, autoSol_z_le_max P hu₀ ht⟩, ?_⟩
  · intro Q hQ hΛM b₁ hcond
    have h3 := (nonautContractingCond_iff.mp hcond).2.2
    rw [congrArg Params.effProd hQ, congrArg Params.effBeta hQ,
      congrArg Params.muStar hQ, congrArg Params.μ₃ hQ] at h3
    linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith [show P.Λ = 20 by rfl] : P.Λ ≤ Q.ΛM) P.muStar_pos.le) P.effBeta_pos.le,
      not_lt.mp hfail]
  · intro Q hQ t₀ u₀ hu₀ t ht
    exact ⟨nonautSol_mem_nonnegOrthant Q hu₀ ht, nonautSol_l1_le Q (by
      rw [congrArg Params.effProd hQ, congrArg Params.μ₂ hQ]; exact hprod) hu₀ ht⟩

end HBV
end Papers.arxiv_2305_08210
end
