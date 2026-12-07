module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v2), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.SlowTrajectoryEngine
public import Papers.arxiv_2304_09576.TargetAndActivation
import PaperLib.Analysis.ODE.CompactExit
import Papers.arxiv_2304_09576.FastMinSensitivity
import Papers.arxiv_2304_09576.GradientBounds
import Papers.arxiv_2304_09576.HeavisideProjection
import Papers.arxiv_2304_09576.HessianSpectrum
import Papers.arxiv_2304_09576.StepGradientControl
import Papers.arxiv_2304_09576.UniformInit

/-!
# Slow-System Trajectory Control, Proposition 3, and Theorem 2 (`arXiv:2304.09576`)

Finite-time discontinuity alignment and global $L^2$ convergence for the two-timescale limit ODE
$\dot{u}(\tau) = -(\nabla_u L_\eta)(a_\eta^*(u(\tau)), u(\tau))$ in Pierre Marion and Raphaël
Berthier, *"Leveraging the two-timescale regime to demonstrate convergence of neural networks"*
(`arXiv:2304.09576v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Compact trap region and initialization bridge** (`trapPosSet`, `isCompact_trapPosSet`,
   `isGoodInit_to_initGood`): compactness of $\{u \in [0, 1]^m \mid \Delta_\eta(u) \ge
   D_{\mathrm{trap}}\} \subseteq \mathcal{U}_\eta$ and conversion from `IsGoodInit` to `InitGood`.
2. **General perturbed slow-system trajectory control** (`slow_perturbed_trajectory_control`,
   `slowMaxSol_trap_control`): non-collision, trap invariance, maximal existence up to
   $\mathcal{T} = 6 / (\Delta f)^2$, and $\eta$-proximity to every interior target discontinuity,
   shared by Proposition 3 and Phase 2 of Theorem 1.
3. **Proposition 3 (`\label{prop:final-control-slow-system}`, `prop_final_control_slow_system`)**:
   under $D$-good initialization with $D = 2^{13/2} \sqrt{m+1} M \sqrt{\eta} / \Delta f$,
   `slowMaxSol` exists at least on $[0, 6 / (\Delta f)^2]$ and places a neuron within $\eta$ of
   every interior breakpoint $v_i$.
4. **Theorem 2 (`\label{thm:final-fs-cv}`, `thm_final_fs_cv`, `thm_final_fs_cv_ennreal`)**:
   for i.i.d. uniform initial positions with
   $m \ge \frac{6}{\Delta v}(4 + \log n + \log(1/\delta))$ and
   $\eta \le \frac{2^{-19}}{M^2} \min\!\left(\frac{\delta^2 (\Delta f)^2}{(m+1)^5},
   \frac{\xi}{n}\right)$, with probability at least $1 - \delta$ the two-timescale limit ODE
   survives until $\mathcal{T} = 6 / (\Delta f)^2$ and achieves $L^2([0, 1])$ error $\le \xi$.

## Main declarations

* `Papers.arxiv_2304_09576.trapPosSet`, `Papers.arxiv_2304_09576.isCompact_trapPosSet`
* `Papers.arxiv_2304_09576.isGoodInit_to_initGood`
* `Papers.arxiv_2304_09576.slow_perturbed_trajectory_control`,
  `Papers.arxiv_2304_09576.slowMaxSol_trap_control`
* `Papers.arxiv_2304_09576.prop_final_control_slow_system`
* `Papers.arxiv_2304_09576.thm_final_fs_cv`, `Papers.arxiv_2304_09576.thm_final_fs_cv_ennreal`

## Source correspondence

- `main.tex` (`arXiv:2304.09576v2`): Proposition 3
  (`\label{prop:final-control-slow-system}`, `main.tex:407-410, 1081-1245`) and Theorem 2
  (`\label{thm:final-fs-cv}`, `main.tex:414-434, 1246-1274`).

## Formalization Notes

Minor factor-of-$1/2$ and phase-2 radius slips in the paper's Proposition 3 proof
(`main.tex:1156,1169,1197,1227`) do not affect Proposition 3 (`prop_final_control_slow_system`) or
Theorem 2 (`thm_final_fs_cv`); see the verified Lean proofs.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

/-! ## 1. Compact Trap Set and Initialization Bridge -/

/-- Compact trap region $\{u \in [0, 1]^m \mid \Delta_\eta(u) \ge D_{\mathrm{trap}}\}$. -/
def trapPosSet (m : ℕ) (η D_trap : ℝ) : Set (PosVec m) :=
  {u ∈ unitCubePos m | D_trap ≤ neuronGap η u}

/-- Defining equality for `trapPosSet`. -/
theorem trapPosSet_def (m : ℕ) (η D_trap : ℝ) :
    trapPosSet m η D_trap = {u ∈ unitCubePos m | D_trap ≤ neuronGap η u} := by rfl

@[simp]
theorem mem_trapPosSet_iff {m : ℕ} {η D_trap : ℝ} {u : PosVec m} :
    u ∈ trapPosSet m η D_trap ↔ u ∈ unitCubePos m ∧ D_trap ≤ neuronGap η u := by rfl

theorem trapPosSet_subset_validPosSet (m : ℕ) {η D_trap : ℝ} (hD : 2 * η < D_trap) :
    trapPosSet m η D_trap ⊆ validPosSet η := fun _ ⟨hc, hg⟩ ↦ validPosSet_of_gap hD hc hg

/-- `trapPosSet m η D_trap` is compact in `PosVec m`. -/
theorem isCompact_trapPosSet (m : ℕ) (η D_trap : ℝ) : IsCompact (trapPosSet m η D_trap) := by
  have hcube : IsClosed (unitCubePos m) := by
    rw [show unitCubePos m = ⋂ j : Fin m, (fun u : PosVec m ↦ u j) ⁻¹' Icc 0 1 by ext u; simp]
    exact isClosed_iInter fun j ↦
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)
  have hcl : IsClosed (trapPosSet m η D_trap) :=
    hcube.inter (isClosed_Ici.preimage (continuous_neuronGap η))
  have hsub : trapPosSet m η D_trap ⊆ closedBall (0 : PosVec m) (Real.sqrt m) :=
    fun u ⟨hc, _⟩ ↦ by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin m, ‖u j‖ ^ 2
          ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hj := mem_unitCubePos_iff.mp hc j
            rw [Real.norm_eq_abs, abs_of_nonneg hj.1, sq_le_one_iff₀ hj.1]; exact hj.2
        _ = m := by simp
  exact (isCompact_closedBall (0 : PosVec m) (Real.sqrt m)).of_isClosed_subset hcl hsub

private lemma no_neuron_on_breakpoint_of_isGoodInit {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η D : ℝ} (hη : 0 ≤ η) (hD : 2 * η < D)
    {u₀ : PosVec m} (hu : IsGoodInit hf η D u₀) (i : Fin (n + 1)) (j : Fin m) :
    u₀ j ≠ targetBreakpoints hf i := by
  intro heq
  obtain ⟨hu_cube, _, hu_gap, hu_sym⟩ := isGoodInit_iff.mp hu
  have hv := validPosSet_of_gap hD hu_cube hu_gap
  have h01 := coord_mem_Ioo_valid0 hη hv j
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rw [show i = 0 from Fin.ext hi0, targetBreakpoints_zero hf] at heq; linarith [h01.1]
  rcases eq_or_lt_of_le (Fin.is_le i) with hin | hin
  · rw [show i = Fin.last n from Fin.ext hin, targetBreakpoints_last hf] at heq; linarith [h01.2]
  obtain ⟨_, hjL_eq, _, hjL_max⟩ := exists_eq_leftFlankPos ⟨j, heq.le⟩
  obtain ⟨_, hjR_eq, _, hjR_min⟩ := exists_eq_rightFlankPos ⟨j, heq.ge⟩
  have hL := le_antisymm (leftFlankPos_le_of_nonneg (targetBreakpoints_mem_Icc hf i).1)
    (by linarith [hjL_eq ▸ hjL_max j heq.le])
  have hR := le_antisymm (by linarith [hjR_eq ▸ hjR_min j heq.ge])
    (le_rightFlankPos_of_le_one (targetBreakpoints_mem_Icc hf i).2)
  have hsym := hu_sym i (Nat.pos_of_ne_zero hi0) hin
  rw [hL, hR, show targetBreakpoints hf i + targetBreakpoints hf i -
    2 * targetBreakpoints hf i = 0 by ring, abs_zero] at hsym; linarith

/-- Every $D$-good initialization (`IsGoodInit`) with $D > 2\eta$ satisfies `InitGood`. -/
theorem isGoodInit_to_initGood {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {η D : ℝ} (hη : 0 ≤ η) (hD : 2 * η < D)
    {u₀ : PosVec m} (hu : IsGoodInit hf η D u₀) : InitGood hf η D u₀ := by
  have hno := no_neuron_on_breakpoint_of_isGoodInit hf hη hD hu
  obtain ⟨hu_cube, hu_cnt, hu_gap, hu_sym⟩ := isGoodInit_iff.mp hu
  refine initGood_iff.mpr ⟨hu_cube, fun r ↦ ?_, hu_gap, fun i hi0 hin ↦ Or.inl (hu_sym i hi0 hin)⟩
  have heq : (Finset.univ.filter fun j : Fin m ↦
      targetBreakpoints hf r.castSucc < u₀ j ∧ u₀ j < targetBreakpoints hf r.succ) =
      Finset.univ.filter fun j : Fin m ↦
        targetBreakpoints hf r.castSucc ≤ u₀ j ∧ u₀ j ≤ targetBreakpoints hf r.succ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩, fun ⟨h1, h2⟩ ↦
      ⟨lt_of_le_of_ne h1 (hno r.castSucc j).symm, lt_of_le_of_ne h2 (hno r.succ j)⟩⟩
  rw [heq, ← pieceNeuronCount_apply hf u₀ r]; exact (by omega : 4 ≤ 6).trans (hu_cnt r)

/-! ## 2. Perturbed Slow-System Trajectory Control Engine -/

private lemma strict_gap_and_barrier_of_weakGoodOn {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end T_bar : ℝ}
    (hη : 0 < η) (hΔf : 0 < Δf) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hD₀_trap : D_trap < D₀) (hη_trap : 4 * η ≤ D_trap) (hΔg_df : 40 * Δg ≤ Δf ^ 2)
    (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2) (hT_bar : T_bar ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T_bar))
    (hu_deriv : ∀ τ ∈ Ioc 0 T_bar, HasDerivWithinAt u (u' τ) (Icc 0 T_bar) τ)
    (hgood : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar)
    (hpert : ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
      |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg) :
    (∀ τ ∈ Icc 0 T_bar, D_trap < neuronGap η (u τ) ∧ (∀ j : Fin m, 0 < u τ j ∧ u τ j < 1) ∧
      ∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n),
        let p := sortedPosPerm u₀; let v := targetBreakpoints hf i
        (isLeftCloser hη hD₀ hinit hi0 hin →
          u τ (p (flankKLL hη hD₀ hinit hi0 hin)) < v - D_trap / 2 ∧
            v + D_trap / 2 < u τ (p (flankKR hη hD₀ hinit hi0 hin))) ∧
        (¬ isLeftCloser hη hD₀ hinit hi0 hin →
          u τ (p (flankKL hη hD₀ hinit hi0 hin)) < v - D_trap / 2 ∧
            v + D_trap / 2 < u τ (p (flankKRR hη hD₀ hinit hi0 hin)))) ∧
    (5 / Δf ^ 2 < T_bar → ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      ∃ j : Fin m, |u T_bar j - targetBreakpoints hf i| < η) := by
  let p := sortedPosPerm u₀
  have hm4 := pos_m_of_initGood hf hη hD₀ hinit
  have hbl (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n)
      (hL : isLeftCloser hη hD₀ hinit hi0 hin) :=
    block_leftCloser_control hσ hη hΔf hΔg hf hD₀ hD_trap hD₀_trap hη_trap hΔg_df hΔg_trap
      hT_bar h_drift hinit hu0 hu_cont hu_deriv hgood hpert hi0 hin hL
  have hbr (i : Fin (n + 1)) (hi0 : 0 < i.1) (hin : i.1 < n)
      (hR : ¬ isLeftCloser hη hD₀ hinit hi0 hin) :=
    block_rightCloser_control hσ hη hΔf hΔg hf hD₀ hD_trap hD₀_trap hη_trap hΔg_df hΔg_trap
      hT_bar h_drift hinit hu0 hu_cont hu_deriv hgood hpert hi0 hin hR
  have hna {k k' : Fin m} (hk : k.1 + 1 = k'.1) (hna : ¬ isActivePair hη hD₀ hinit k k')
      {τ : ℝ} (hτ : τ ∈ Icc 0 T_bar) :=
    nonactive_pair_gap_gt hσ hη hΔf hΔg hf hD₀ hD_trap hη_trap hT_bar h_drift hinit hu0 hu_cont
      hu_deriv hgood hpert hk hna hτ
  have hbd {τ : ℝ} (hτ : τ ∈ Icc 0 T_bar) :=
    boundary_coords_trap hσ hη hΔg hf hD₀ hD_trap hη_trap hT_bar h_drift hinit hu0 hu_cont
      hu_deriv hgood hpert hτ
  refine ⟨fun τ hτ ↦ ?_, fun h5 i hi0 hin ↦ ?_⟩
  · let z : Fin (m + 2) → ℝ := extPos η (WithLp.toLp 2 (fun k : Fin m ↦ u τ (p k)))
    have hz_adj : ∀ s : Fin (m + 1), D_trap < z s.succ - z s.castSucc := fun s ↦ by
      rcases eq_or_ne s.1 0 with hs0 | hs0
      · have hs : s = 0 := Fin.ext hs0
        rw [hs, Fin.castSucc_zero, show (0 : Fin (m + 1)).succ =
          (⟨0, by omega⟩ : Fin m).castSucc.succ from Fin.ext rfl]
        simpa only [z, extPos_zero, extPos_castSucc_succ, PiLp.toLp_apply] using (hbd hτ).1
      rcases eq_or_lt_of_le (Fin.is_le s) with hsm | hsm
      · have hs : s = Fin.last m := Fin.ext hsm
        rw [hs, Fin.succ_last, show (Fin.last m : Fin (m + 1)).castSucc =
          (⟨m - 1, by omega⟩ : Fin m).castSucc.succ from Fin.ext (by simp [Fin.last]; omega)]
        simpa only [z, extPos_last, extPos_castSucc_succ, PiLp.toLp_apply] using (hbd hτ).2.1
      · let k : Fin m := ⟨s.1 - 1, by omega⟩; let k' : Fin m := ⟨s.1, hsm⟩
        have hk_eq : k.1 + 1 = k'.1 := by simp [k, k']; omega
        rw [show s.castSucc = k.castSucc.succ from Fin.ext (by simp [k]; omega),
          show s.succ = k'.castSucc.succ from Fin.ext (by simp [k'])]
        simp only [z, extPos_castSucc_succ]
        by_cases ha : isActivePair hη hD₀ hinit k k'
        · rcases isActivePair_iff.mp ha with ⟨i, hi0, hin, ⟨hL, ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩⟩ |
              ⟨hR, ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩⟩⟩
          · rw [hk1, hk2]; exact ((hbl i hi0 hin hL).1 τ hτ).1
          · rw [hk1, hk2]; exact ((hbl i hi0 hin hL).1 τ hτ).2.1
          · rw [hk1, hk2]; exact ((hbr i hi0 hin hR).1 τ hτ).1
          · rw [hk1, hk2]; exact ((hbr i hi0 hin hR).1 τ hτ).2.1
        · exact hna hk_eq ha hτ
    have hz_mono : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun s ↦ by
      linarith [hz_adj s]
    have hz_diff {s₁ s₂ : Fin (m + 2)} (hs : s₁ < s₂) : D_trap < z s₂ - z s₁ := by
      let s : Fin (m + 1) := ⟨s₁.1, by have := Fin.lt_def.mp hs; omega⟩
      have hss : s.succ ≤ s₂ := Fin.le_def.mpr (Fin.lt_def.mp hs)
      have hs_eq : s.castSucc = s₁ := Fin.ext rfl
      linarith [hs_eq ▸ hz_adj s, hz_mono.monotone hss]
    let sOf : Fin (m + 2) → Fin (m + 2) := fun a ↦
      if a.1 = 0 then 0
      else if h : a.1 - 1 < m then (p.symm ⟨a.1 - 1, h⟩).castSucc.succ
      else Fin.last (m + 1)
    have hsOf_val (a : Fin (m + 2)) : z (sOf a) = extPos η (u τ) a := by
      dsimp only [sOf]; rw [extPos_apply]; split_ifs with h0 hm
      · simp [z, extPos_zero]
      · simp [z, extPos_castSucc_succ]
      · simp [z, extPos_last]
    have hsOf_inj : Function.Injective sOf := fun a b hab ↦ by
      by_contra hne
      have hne' := ne_of_lt ((lt_neuronGap_iff.mp
        (mem_validPosSet_iff.mp (weakGoodOn_iff.mp hgood τ hτ).1).2 a b hne).trans_le'
          (by positivity))
      rw [← hsOf_val a, ← hsOf_val b, hab, sub_self, abs_zero] at hne'; exact hne' rfl
    refine ⟨lt_neuronGap_iff.mpr fun a b hab ↦ ?_, fun j ↦ ?_, fun i hi0 hin ↦ ?_⟩
    · rw [← hsOf_val a, ← hsOf_val b]
      rcases lt_or_gt_of_ne (hsOf_inj.ne hab) with hlt | hgt
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hz_mono hlt))]; exact hz_diff hlt
      · rw [abs_of_pos (sub_pos.mpr (hz_mono hgt))]; exact hz_diff hgt
    · have hm_ord := (weakGoodOn_iff.mp hgood τ hτ).2.2.2.1
      let k₀ : Fin m := ⟨0, by omega⟩; let k_last : Fin m := ⟨m - 1, by omega⟩
      have h0 : 0 < u τ (p k₀) := (hbd hτ).2.2.1
      have h1 : u τ (p k_last) < 1 := (hbd hτ).2.2.2
      let k := p.symm j
      have hjk : u τ j = u τ (p k) := by simp [k, p]
      rw [hjk]
      exact ⟨h0.trans_le (hm_ord.monotone (Fin.le_def.mpr (by simp [k₀]))),
        (hm_ord.monotone (Fin.le_def.mpr (by simp [k_last]; omega))).trans_lt h1⟩
    · refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
      · obtain ⟨_, _, h1, h2⟩ := (hbl i hi0 hin hL).1 τ hτ; exact ⟨h1, h2⟩
      · obtain ⟨_, _, h1, h2⟩ := (hbr i hi0 hin hR).1 τ hτ; exact ⟨h1, h2⟩
  · by_cases hL : isLeftCloser hη hD₀ hinit hi0 hin
    · exact ⟨_, (hbl i hi0 hin hL).2 h5⟩
    · exact ⟨_, (hbr i hi0 hin hL).2 h5⟩

/-- Shared perturbed slow-system trajectory control theorem, usable by both Proposition 3
(`slowVectorField`) and Phase 2 of Theorem 1 (rescaled `gfMaxSol`). -/
theorem slow_perturbed_trajectory_control {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end T_stop : ℝ}
    (hη : 0 < η) (hΔf : 0 < Δf) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hD₀_trap : D_trap < D₀) (hη_trap : 4 * η ≤ D_trap) (hΔg_df : 40 * Δg ≤ Δf ^ 2)
    (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2) (hT_stop : 0 ≤ T_stop) (hT_stop_le : T_stop ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀) {u u' : ℝ → PosVec m} (hu0 : u 0 = u₀)
    (hu_cont : ContinuousOn u (Icc 0 T_stop))
    (hu_deriv : ∀ τ ∈ Ioc 0 T_stop, HasDerivWithinAt u (u' τ) (Icc 0 T_stop) τ)
    (hpert : ∀ T_bar ∈ Icc 0 T_stop, WeakGoodOn hf hη hD₀ hinit D_trap u T_bar →
      ∀ τ ∈ Icc 0 T_bar, ∀ j : Fin m,
        |u' τ j + gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (u τ)) u_) (u τ) j| ≤ Δg) :
    WeakGoodOn hf hη hD₀ hinit D_trap u T_stop ∧
      (∀ τ ∈ Icc 0 T_stop, u τ ∈ trapPosSet m η D_trap ∧ D_trap < neuronGap η (u τ)) ∧
      (5 / Δf ^ 2 < T_stop → ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
        ∃ j : Fin m, |u T_stop j - targetBreakpoints hf i| < η) := by
  classical
  let p := sortedPosPerm u₀
  let GoodAt : PosVec m → Prop := fun w ↦ w ∈ validPosSet η ∧ D_trap ≤ neuronGap η w ∧
    (∀ r : Fin n, 2 ≤ pieceNeuronCount hf w r) ∧
    StrictMono (fun k : Fin m ↦ w (p k)) ∧ BarrierWeak hη hD₀ hinit D_trap w
  obtain ⟨_, hinit_cnt, hinit_gap, _⟩ := initGood_iff.mp hinit
  have hgood0 : GoodAt u₀ := by
    refine ⟨init_validPosSet hD₀ hinit, hD₀_trap.le.trans hinit_gap, fun r ↦ ?_,
      strictMono_sorted_apply (validPosSet_subset_zero hη.le (init_validPosSet hD₀ hinit)), ?_⟩
    · rw [pieceNeuronCount_apply]
      refine (by omega : 2 ≤ 4).trans ((hinit_cnt r).trans (Finset.card_le_card fun j hj ↦ ?_))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1.le, hj.2.le⟩
    · refine barrierWeak_iff.mpr fun i hi0 hin ↦ ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
      · have h1 := (init_closer_dichotomy hη hD₀ hinit hi0 hin).resolve_right fun h ↦ h.1 hL
        have hfl := (init_flank_bounds hη hD₀ hinit hi0 hin).1
        have hc := (flankK_chain_lt hη hD₀ hinit hi0 hin).1
        have hgLL := gap_ge_of_neuronGap hinit_gap (p.injective.ne hc.ne)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (strictMono_sorted_apply
          (validPosSet_subset_zero hη.le (init_validPosSet hD₀ hinit)) hc))] at hgLL
        dsimp only at hfl h1 ⊢; exact ⟨by linarith, by linarith⟩
      · have h1 := (init_closer_dichotomy hη hD₀ hinit hi0 hin).resolve_left fun h ↦ hR h.1
        have hfr := (init_flank_bounds hη hD₀ hinit hi0 hin).2
        have hc := (flankK_chain_lt hη hD₀ hinit hi0 hin).2.2
        have hgRR := gap_ge_of_neuronGap hinit_gap (p.injective.ne hc.ne')
        rw [abs_of_pos (sub_pos.mpr (strictMono_sorted_apply
          (validPosSet_subset_zero hη.le (init_validPosSet hD₀ hinit)) hc))] at hgRR
        dsimp only at hfr h1 ⊢; exact ⟨by linarith, by linarith⟩
  have hweak_all : WeakGoodOn hf hη hD₀ hinit D_trap u T_stop := by
    by_contra hnot
    let Bad : Set ℝ := {τ ∈ Icc 0 T_stop | ¬ GoodAt (u τ)}
    have hBad_ne : Bad.Nonempty := by_contra fun hne ↦
      hnot (weakGoodOn_iff.mpr fun τ hτ ↦ by_contra fun hg ↦ hne ⟨τ, hτ, hg⟩)
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ h ↦ h.1.1⟩
    let T_bar := sInf Bad
    have hT_bar_nn : 0 ≤ T_bar := le_csInf hBad_ne fun _ h ↦ h.1.1
    have hT_bar_le : T_bar ≤ T_stop := by
      obtain ⟨τ, hτ⟩ := hBad_ne; exact (csInf_le hBad_bdd hτ).trans hτ.1.2
    have hbefore : ∀ τ ∈ Ico 0 T_bar, GoodAt (u τ) := fun τ hτ ↦ by_contra fun hn ↦
      not_le_of_gt hτ.2 (csInf_le hBad_bdd ⟨⟨hτ.1, hτ.2.le.trans hT_bar_le⟩, hn⟩)
    have hgood_bar : GoodAt (u T_bar) := by
      rcases eq_or_lt_of_le hT_bar_nn with h0 | hpos
      · rw [← h0, hu0]; exact hgood0
      · have : (𝓝[Ioo 0 T_bar] T_bar).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hpos]; infer_instance
        have htend : Tendsto u (𝓝[Ioo 0 T_bar] T_bar) (𝓝 (u T_bar)) :=
          (hu_cont T_bar ⟨hT_bar_nn, hT_bar_le⟩).mono_left (nhdsWithin_mono T_bar
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hT_bar_le)))
        have hc_bar : u T_bar ∈ unitCubePos m := mem_unitCubePos_iff.mpr fun j ↦
          isClosed_Icc.mem_of_tendsto ((PiLp.continuous_apply 2
              (fun _ : Fin m ↦ ℝ) j).continuousAt.tendsto.comp htend)
            (mem_of_superset self_mem_nhdsWithin fun s hs ↦ mem_unitCubePos_iff.mp
              (mem_validPosSet_iff.mp (hbefore s (Ioo_subset_Ico_self hs)).1).1 j)
        have hgap_bar : D_trap ≤ neuronGap η (u T_bar) :=
          isClosed_Ici.mem_of_tendsto ((continuous_neuronGap η).continuousAt.tendsto.comp htend)
            (mem_of_superset self_mem_nhdsWithin fun s hs ↦
              (hbefore s (Ioo_subset_Ico_self hs)).2.1)
        have hval_bar : u T_bar ∈ validPosSet η :=
          validPosSet_of_gap (by linarith) hc_bar hgap_bar
        have hval0 : ∀ τ ∈ Icc 0 T_bar, u τ ∈ validPosSet 0 := fun τ hτ ↦
          validPosSet_subset_zero hη.le ((eq_or_lt_of_le hτ.2).elim (fun e ↦ e ▸ hval_bar)
            fun hlt ↦ (hbefore τ ⟨hτ.1, hlt⟩).1)
        have hmono_bar : StrictMono (fun k : Fin m ↦ u T_bar (p k)) := fun k₁ k₂ hk ↦ by
          simpa [p, hu0] using strictMono_sorted_on_Icc
            (hu_cont.mono (Icc_subset_Icc_right hT_bar_le)) hval0 ⟨hT_bar_nn, le_rfl⟩ hk
        have hbar_bar : BarrierWeak hη hD₀ hinit D_trap (u T_bar) :=
          barrierWeak_iff.mpr fun i hi0 hin ↦ by
            have ht j : Tendsto (fun s ↦ u s j) (𝓝[Ioo 0 T_bar] T_bar) (𝓝 (u T_bar j)) :=
              (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).continuousAt.tendsto.comp htend
            refine ⟨fun hL ↦ ⟨isClosed_Iic.mem_of_tendsto (ht _) (mem_of_superset
                self_mem_nhdsWithin fun s hs ↦ ((barrierWeak_iff.mp (hbefore s
                  (Ioo_subset_Ico_self hs)).2.2.2.2 i hi0 hin).1 hL).1),
              isClosed_Ici.mem_of_tendsto (ht _) (mem_of_superset
                self_mem_nhdsWithin fun s hs ↦ ((barrierWeak_iff.mp (hbefore s
                  (Ioo_subset_Ico_self hs)).2.2.2.2 i hi0 hin).1 hL).2)⟩,
              fun hR ↦ ⟨isClosed_Iic.mem_of_tendsto (ht _) (mem_of_superset
                self_mem_nhdsWithin fun s hs ↦ ((barrierWeak_iff.mp (hbefore s
                  (Ioo_subset_Ico_self hs)).2.2.2.2 i hi0 hin).2 hR).1),
              isClosed_Ici.mem_of_tendsto (ht _) (mem_of_superset
                self_mem_nhdsWithin fun s hs ↦ ((barrierWeak_iff.mp (hbefore s
                  (Ioo_subset_Ico_self hs)).2.2.2.2 i hi0 hin).2 hR).2)⟩⟩
        have h01_bar := coord_mem_Ioo_valid0 hη.le hval_bar
        have hmono_bar' : StrictMono (fun k ↦ u T_bar (sortedPosPerm u₀ k)) := hmono_bar
        have hcnt_bar : ∀ r : Fin n, 2 ≤ pieceNeuronCount hf (u T_bar) r :=
          pieceNeuronCount_ge_two_of_barrier hf hη hD₀ hD_trap hinit h01_bar hmono_bar' hbar_bar
        exact ⟨hval_bar, hgap_bar, hcnt_bar, hmono_bar, hbar_bar⟩
    have hweak_bar : WeakGoodOn hf hη hD₀ hinit D_trap u T_bar :=
      weakGoodOn_iff.mpr fun τ hτ ↦
        (eq_or_lt_of_le hτ.2).elim (fun e ↦ e ▸ hgood_bar) fun hlt ↦ hbefore τ ⟨hτ.1, hlt⟩
    have hT_bar_lt : T_bar < T_stop := lt_of_le_of_ne hT_bar_le fun heq ↦ by
      obtain ⟨τ, hτ_mem, hτ_not⟩ := hBad_ne
      have hτ_bar : τ ≤ T_bar := heq ▸ hτ_mem.2
      exact hτ_not (weakGoodOn_iff.mp hweak_bar τ ⟨hτ_mem.1, hτ_bar⟩)
    have hstrict := (strict_gap_and_barrier_of_weakGoodOn hσ hη hΔf hΔg hf hD₀ hD_trap hD₀_trap
      hη_trap hΔg_df hΔg_trap (hT_bar_le.trans hT_stop_le) h_drift hinit hu0
      (hu_cont.mono (Icc_subset_Icc_right hT_bar_le))
      (fun τ hτ ↦ (hu_deriv τ ⟨hτ.1, hτ.2.trans hT_bar_le⟩).mono (Icc_subset_Icc_right hT_bar_le))
      hweak_bar (hpert T_bar ⟨hT_bar_nn, hT_bar_le⟩ hweak_bar)).1 T_bar ⟨hT_bar_nn, le_rfl⟩
    let barSet : Fin (n + 1) → Set (PosVec m) := fun i ↦
      if h : 0 < i.1 ∧ i.1 < n then
        if _ : isLeftCloser hη hD₀ hinit h.1 h.2 then
          {w | w (p (flankKLL hη hD₀ hinit h.1 h.2)) < targetBreakpoints hf i - D_trap / 2 ∧
            targetBreakpoints hf i + D_trap / 2 < w (p (flankKR hη hD₀ hinit h.1 h.2))}
        else
          {w | w (p (flankKL hη hD₀ hinit h.1 h.2)) < targetBreakpoints hf i - D_trap / 2 ∧
            targetBreakpoints hf i + D_trap / 2 < w (p (flankKRR hη hD₀ hinit h.1 h.2))}
      else Set.univ
    have hbar_open : ∀ i, IsOpen (barSet i) := fun i ↦ by
      dsimp only [barSet]; split_ifs <;> first
        | exact isOpen_univ
        | exact (isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) _)).inter
            (isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) _))
    let U : Set (PosVec m) :=
      {w | D_trap < neuronGap η w} ∩
        (⋂ j : Fin m, {w | 0 < w j ∧ w j < 1}) ∩
        (⋂ i : Fin (n + 1), barSet i)
    have hU_open : IsOpen U := ((isOpen_Ioi.preimage (continuous_neuronGap η)).inter
      (isOpen_iInter_of_finite fun j ↦ (isOpen_Ioi.inter isOpen_Iio).preimage
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j))).inter
      (isOpen_iInter_of_finite hbar_open)
    have hU_mem : u T_bar ∈ U := ⟨⟨hstrict.1, mem_iInter.mpr hstrict.2.1⟩,
      mem_iInter.mpr fun i ↦ by
        dsimp only [barSet]
        by_cases h : 0 < i.1 ∧ i.1 < n
        · rw [dite_eq_left_of_eq_true (eq_true h)]
          by_cases hL : isLeftCloser hη hD₀ hinit h.1 h.2
          · rw [dite_eq_left_of_eq_true (eq_true hL)]; exact (hstrict.2.2 i h.1 h.2).1 hL
          · rw [dite_eq_right_of_eq_false (eq_false hL)]; exact (hstrict.2.2 i h.1 h.2).2 hL
        · rw [dite_eq_right_of_eq_false (eq_false h)]; trivial⟩
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hu_cont T_bar ⟨hT_bar_nn, hT_bar_le⟩ (hU_open.mem_nhds hU_mem))
    let T_ext := min T_stop (T_bar + δ / 2)
    have hT_bar_ext : T_bar < T_ext := lt_min hT_bar_lt (by linarith)
    have hT_ext_stop : T_ext ≤ T_stop := min_le_left _ _
    have hval_ext : ∀ τ ∈ Icc 0 T_ext, u τ ∈ validPosSet η := fun τ hτ ↦ by
      rcases lt_or_ge τ T_bar with hlt | hge
      · exact (hbefore τ ⟨hτ.1, hlt⟩).1
      · have huτ : u τ ∈ U := hδ_ball ⟨by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith [hτ.2, min_le_right T_stop (T_bar + δ / 2)],
          ⟨hτ.1, hτ.2.trans hT_ext_stop⟩⟩
        exact validPosSet_of_gap (by linarith) (mem_unitCubePos_iff.mpr fun j ↦
          ⟨(mem_iInter.mp huτ.1.2 j).1.le, (mem_iInter.mp huτ.1.2 j).2.le⟩) huτ.1.1.le
    have hgood_ext : ∀ τ ∈ Icc 0 T_ext, GoodAt (u τ) := fun τ hτ ↦ by
      rcases lt_or_ge τ T_bar with hlt | hge
      · exact hbefore τ ⟨hτ.1, hlt⟩
      · have huτ : u τ ∈ U := hδ_ball ⟨by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith [hτ.2, min_le_right T_stop (T_bar + δ / 2)],
          ⟨hτ.1, hτ.2.trans hT_ext_stop⟩⟩
        have hmono_τ : StrictMono (fun k : Fin m ↦ u τ (p k)) := fun k₁ k₂ hk ↦ by
          simpa [p, hu0] using strictMono_sorted_on_Icc
            (hu_cont.mono (Icc_subset_Icc_right hT_ext_stop))
            (fun s hs ↦ validPosSet_subset_zero hη.le (hval_ext s hs)) hτ hk
        have hbar_τ : BarrierWeak hη hD₀ hinit D_trap (u τ) :=
          barrierWeak_iff.mpr fun i hi0 hin ↦ by
            have hi := mem_iInter.mp huτ.2 i; dsimp only [barSet] at hi
            rw [dite_eq_left_of_eq_true (eq_true ⟨hi0, hin⟩)] at hi
            refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
            · rw [dite_eq_left_of_eq_true (eq_true hL)] at hi; exact ⟨hi.1.le, hi.2.le⟩
            · rw [dite_eq_right_of_eq_false (eq_false hR)] at hi; exact ⟨hi.1.le, hi.2.le⟩
        have hcnt_τ := pieceNeuronCount_ge_two_of_barrier hf hη hD₀ hD_trap hinit
          (fun j ↦ mem_iInter.mp huτ.1.2 j) hmono_τ hbar_τ
        exact ⟨hval_ext τ hτ, huτ.1.1.le, hcnt_τ, hmono_τ, hbar_τ⟩
    have hle_inf : T_ext ≤ T_bar := le_csInf hBad_ne fun τ hτ ↦
      le_of_not_gt fun hlt ↦ hτ.2 (hgood_ext τ ⟨hτ.1.1, hlt.le⟩)
    linarith
  have hstr := (strict_gap_and_barrier_of_weakGoodOn hσ hη hΔf hΔg hf hD₀ hD_trap hD₀_trap
    hη_trap hΔg_df hΔg_trap hT_stop_le h_drift hinit hu0 hu_cont hu_deriv hweak_all
    (hpert T_stop ⟨hT_stop, le_rfl⟩ hweak_all)).1
  exact ⟨hweak_all, fun τ hτ ↦ ⟨⟨(mem_validPosSet_iff.mp (weakGoodOn_iff.mp hweak_all τ hτ).1).1,
    (weakGoodOn_iff.mp hweak_all τ hτ).2.1⟩, (hstr τ hτ).1⟩,
    (strict_gap_and_barrier_of_weakGoodOn hσ hη hΔf hΔg hf hD₀ hD_trap hD₀_trap hη_trap hΔg_df
      hΔg_trap hT_stop_le h_drift hinit hu0 hu_cont hu_deriv hweak_all
      (hpert T_stop ⟨hT_stop, le_rfl⟩ hweak_all)).2⟩

/-- Maximal ODE existence and control on `slowMaxInterval` under `InitGood` and a slow-gradient
error bound on `validPosSet η ∩ {w | D_trap ≤ neuronGap η w}`. -/
theorem slowMaxSol_trap_control {n m : ℕ} {Δv Δf M : ℝ} {fStar σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η D₀ D_trap Δg T_end : ℝ}
    (hη : 0 < η) (hΔf : 0 < Δf) (hΔg : 0 ≤ Δg)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hD₀ : 2 * η < D₀) (hD_trap : 0 < D_trap)
    (hD₀_trap : D_trap < D₀) (hη_trap : 4 * η ≤ D_trap) (hΔg_df : 40 * Δg ≤ Δf ^ 2)
    (hΔg_trap : 4 * Δg ≤ D_trap * Δf ^ 2) (hT_end : 0 ≤ T_end)
    (h_drift : 2 * η + 2 * T_end * Δg + T_end * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D₀ - D_trap)
    {u₀ : PosVec m} (hinit : InitGood hf η D₀ u₀)
    (h_err : ∀ w : PosVec m, w ∈ validPosSet η → D_trap ≤ neuronGap η w →
      ∀ j : Fin m, |slowGradMap σ η fStar w j -
        gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar w) u_) w j| ≤ Δg) :
    T_end ∈ slowMaxInterval σ η fStar u₀ ∧
      WeakGoodOn hf hη hD₀ hinit D_trap (slowMaxSol σ η fStar u₀) T_end ∧
      (5 / Δf ^ 2 < T_end → ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
        ∃ j : Fin m, |slowMaxSol σ η fStar u₀ T_end j - targetBreakpoints hf i| < η) := by
  let v := slowVectorField (m := m) σ η fStar
  let Ω := validPosSet (m := m) η
  have hΩ : IsOpen Ω := isOpen_validPosSet hη
  have hv : LocallyLipschitzOn Ω v := locallyLipschitzOn_slowVectorField hσ hη hf
  have h_pert_of {T_stop : ℝ} {x : ℝ → PosVec m}
      (hx_sol : ODE.IsLocalForwardODESol v Ω u₀ T_stop x)
      (hT_stop_le : T_stop ≤ T_end) :=
    slow_perturbed_trajectory_control hσ hη hΔf hΔg hf hD₀ hD_trap hD₀_trap hη_trap hΔg_df
      hΔg_trap hx_sol.nonneg hT_stop_le h_drift hinit hx_sol.apply_zero hx_sol.continuousOn
      (fun τ hτ ↦ hx_sol.hasDerivWithinAt ⟨hτ.1.le, hτ.2⟩)
      fun T_bar _ hw τ hτ j ↦ by
        have h_eq : v (x τ) j +
            gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (x τ)) u_) (x τ) j =
            -(slowGradMap σ η fStar (x τ) j -
              gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar (x τ)) u_) (x τ) j) := by
          simp only [v, slowVectorField_apply, PiLp.neg_apply]; ring
        rw [h_eq, abs_neg]
        exact h_err (x τ) (weakGoodOn_iff.mp hw τ hτ).1 (weakGoodOn_iff.mp hw τ hτ).2.1 j
  have hT_mem : T_end ∈ slowMaxInterval σ η fStar u₀ := by
    rw [slowMaxInterval_def]
    rcases ODE.exists_globalForwardODESol_or_compact_exit hΩ hv (init_validPosSet hD₀ hinit) with
      ⟨x, hx, _⟩ | ⟨T_max, _, x, hS_eq, hx_ico, _, hexit⟩
    · exact ⟨x, hx.restrict_Icc hT_end⟩
    · rw [hS_eq]; refine ⟨hT_end, by_contra fun hge ↦ ?_⟩; push Not at hge
      obtain ⟨t₀, ht₀, hout⟩ :=
        hexit (trapPosSet m η D_trap) (isCompact_trapPosSet m η D_trap)
          (trapPosSet_subset_validPosSet m (by linarith))
      have htrap := (h_pert_of (hx_ico.restrict_Icc ht₀.1 ht₀.2) (ht₀.2.le.trans hge)).2.1
        t₀ ⟨ht₀.1, le_rfl⟩
      exact hout t₀ ⟨le_rfl, ht₀.2⟩ htrap.1
  have hT_mem' : T_end ∈ ODE.forwardExistenceSet v Ω u₀ := by
    rwa [← slowMaxInterval_def]
  have hx_sol := isLocalForwardODESol_maximalForwardSol hv hT_mem'
  have hres := h_pert_of hx_sol le_rfl
  rw [show slowMaxSol σ η fStar u₀ = maximalForwardSol v Ω u₀ from
    funext (slowMaxSol_apply σ η fStar u₀)]
  exact ⟨hT_mem, hres.1, hres.2.2⟩

/-! ## 3. Proposition 3 -/

private lemma rpow_thirteen_halves_sq : (2 ^ (13 / 2 : ℝ)) ^ 2 = (8192 : ℝ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Proposition 3 (`\label{prop:final-control-slow-system}`, `main.tex:407-410`): if
$f^* \in \mathcal{F}_{n, \Delta v, \Delta f, M}$ and $u(0)$ is $D$-good with
$D = 2^{13/2} \sqrt{m+1} M \sqrt{\eta} / \Delta f$, then the maximal solution of the two-timescale
limit ODE exists at least on $[0, 6 / (\Delta f)^2]$ and at $\mathcal{T} = 6 / (\Delta f)^2$ every
interior discontinuity $v_i$ lies within distance $< \eta$ of some neuron $u_j(\mathcal{T})$. -/
theorem prop_final_control_slow_system {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    {η : ℝ} (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔf : 0 < Δf) (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {u₀ : PosVec m}
    (hu₀ : IsGoodInit hf η (2 ^ (13 / 2 : ℝ) * Real.sqrt (m + 1) * M * Real.sqrt η / Δf) u₀) :
    let T := 6 / Δf ^ 2
    T ∈ slowMaxInterval σ η fStar u₀ ∧
      ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
        ∃ j : Fin m, |slowMaxSol σ η fStar u₀ T j - targetBreakpoints hf i| < η := by
  have h2M : Δf ≤ 2 * M := deltaF_le_two_mul hn hf
  have hM : 0 < M := by linarith
  obtain ⟨hu₀_cube, hu₀_cnt, hu₀_gap, _⟩ := isGoodInit_iff.mp hu₀
  have hm6 : 6 ≤ m := by
    have h0 := hu₀_cnt ⟨0, by omega⟩
    rw [pieceNeuronCount_apply] at h0
    exact h0.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  let D : ℝ := 2 ^ (13 / 2 : ℝ) * Real.sqrt (m + 1) * M * Real.sqrt η / Δf
  have hD_pos : 0 < D := by positivity
  have hD_le1 : D ≤ 1 := by
    let j0 : Fin m := ⟨0, by omega⟩; let j1 : Fin m := ⟨1, by omega⟩
    have hgap := le_neuronGap_iff.mp hu₀_gap j0.castSucc.succ j1.castSucc.succ
      (by intro h; have := congrArg Fin.val h; simp [j0, j1] at this)
    simp only [extPos_castSucc_succ] at hgap
    have hc0 := mem_unitCubePos_iff.mp hu₀_cube j0; have hc1 := mem_unitCubePos_iff.mp hu₀_cube j1
    exact hgap.trans (abs_le.mpr ⟨by linarith [hc0.1, hc1.2], by linarith [hc0.2, hc1.1]⟩)
  have hD2 : D ^ 2 = 8192 * (m + 1 : ℝ) * M ^ 2 * η / Δf ^ 2 := by
    dsimp only [D]; rw [div_pow, mul_pow, mul_pow, mul_pow, rpow_thirteen_halves_sq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hη.le]
  have hη_eq : η = Δf ^ 2 * D ^ 2 / (8192 * (m + 1 : ℝ) * M ^ 2) := by
    rw [hD2]; field_simp [hΔf.ne', hM.ne', (by positivity : (0 : ℝ) < (m + 1 : ℝ))]
  have hη_le : η ≤ 1 / 2048 := by
    have hnum : Δf ^ 2 * D ^ 2 ≤ 4 * M ^ 2 := by
      have h1 : Δf ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ hΔf.le h2M 2
      have h2 : D ^ 2 ≤ 1 := (pow_le_one₀ hD_pos.le hD_le1)
      nlinarith [sq_nonneg M, sq_nonneg D]
    have hden : (8192 : ℝ) * M ^ 2 ≤ 8192 * (m + 1 : ℝ) * M ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      nlinarith [sq_nonneg M]
    rw [hη_eq]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
      (by field_simp [hM.ne']; norm_num)
  have h16η_lt_D : 16 * η < D := by
    have hsq : (16 * η) ^ 2 < D ^ 2 := by
      have h1 : (16 * η) ^ 2 ≤ η / 8 := by nlinarith
      have h2 : 2048 * η ≤ D ^ 2 := by
        rw [hD2]
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        have hΔ2 : Δf ^ 2 ≤ 4 * M ^ 2 := (pow_le_pow_left₀ hΔf.le h2M 2).trans_eq (by ring)
        rw [le_div_iff₀ (sq_pos_of_pos hΔf)]
        calc 2048 * η * Δf ^ 2 ≤ 2048 * η * (4 * M ^ 2) :=
              mul_le_mul_of_nonneg_left hΔ2 (by positivity)
          _ = 8192 * 1 * M ^ 2 * η := by ring
          _ ≤ 8192 * (m + 1 : ℝ) * M ^ 2 * η := by gcongr
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hD_pos.le hsq
  let D_trap := D / 2; let Δg := D * Δf ^ 2 / 60; let T := 6 / Δf ^ 2
  have hT_pos : 0 < T := by positivity
  have hinit := isGoodInit_to_initGood hf hη.le (by linarith) hu₀
  have h_err : ∀ w : PosVec m, w ∈ validPosSet η → D_trap ≤ neuronGap η w → ∀ j : Fin m,
      |slowGradMap σ η fStar w j -
        gradient (fun u_ ↦ loss σ η fStar (aStar σ 0 fStar w) u_) w j| ≤ Δg := by
    intro w hw hgap j
    have ha_le : ‖aStar σ η fStar w - aStar σ 0 fStar w‖ ≤
        D * Δf ^ 2 / (256 * M * Real.sqrt (m + 1)) := by
      have h1 := norm_aStar_sub_zero_le hσ hη.le hf hw
      have h2 : 16 * M * Real.sqrt (m + 1) * η / neuronGap η w ≤
          16 * M * Real.sqrt (m + 1) * η / D_trap :=
        div_le_div_of_nonneg_left (by positivity) (by dsimp only [D_trap]; linarith) hgap
      refine h1.trans (h2.trans_eq ?_)
      have hsq_pos : 0 < Real.sqrt (m + 1) := by positivity
      dsimp only [D_trap]; rw [hη_eq]; field_simp [hM.ne', hD_pos.ne', hsq_pos.ne']
      rw [Real.sq_sqrt (by positivity)]; ring
    let R := D * Δf ^ 2 / (256 * M * Real.sqrt (m + 1))
    have hR : 0 ≤ R := by positivity
    have hsg := abs_slowGradMap_sub_aStar_zero_le hσ hη hf hw j
    have hmono : 2 * M * (Real.sqrt (m + 1) + 1) * ‖aStar σ η fStar w - aStar σ 0 fStar w‖ +
        Real.sqrt (m + 1) * ‖aStar σ η fStar w - aStar σ 0 fStar w‖ ^ 2 ≤
        2 * M * (Real.sqrt (m + 1) + 1) * R + Real.sqrt (m + 1) * R ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left ha_le (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha_le 2) (by positivity))
    have hm1_sq : (1 : ℝ) ≤ Real.sqrt (m + 1) := by
      simp [Real.one_le_sqrt, (by exact_mod_cast (by omega : 1 ≤ m + 1) : (1 : ℝ) ≤ m + 1)]
    have ht1 : 2 * M * (Real.sqrt (m + 1) + 1) * R ≤ D * Δf ^ 2 / 64 := by
      have hs : Real.sqrt (m + 1) + 1 ≤ 2 * Real.sqrt (m + 1) := by linarith
      calc 2 * M * (Real.sqrt (m + 1) + 1) * R
          ≤ 2 * M * (2 * Real.sqrt (m + 1)) * R := by gcongr
        _ = D * Δf ^ 2 / 64 := by
            dsimp only [R]; field_simp [hM.ne', (by positivity : 0 < Real.sqrt (m + 1))]; ring
    have ht2 : Real.sqrt (m + 1) * R ^ 2 ≤ D * Δf ^ 2 / 16384 := by
      have hD2_le : D ^ 2 ≤ D := by nlinarith [hD_pos, hD_le1]
      have hΔ2 : Δf ^ 2 ≤ 4 * M ^ 2 := (pow_le_pow_left₀ hΔf.le h2M 2).trans_eq (by ring)
      have hsq_pos : 0 < Real.sqrt (m + 1) := by positivity
      calc Real.sqrt (m + 1) * R ^ 2
          = (D ^ 2 * Δf ^ 2) * Δf ^ 2 / (65536 * M ^ 2 * Real.sqrt (m + 1)) := by
            dsimp only [R]; rw [div_pow, mul_pow, mul_pow]
            field_simp [hM.ne', hsq_pos.ne']; norm_num
        _ ≤ (D * (4 * M ^ 2)) * Δf ^ 2 / (65536 * M ^ 2 * 1) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul hD2_le hΔ2 (sq_nonneg _) hD_pos.le)
                (sq_nonneg _)) (by positivity) (by gcongr)
        _ = D * Δf ^ 2 / 16384 := by field_simp [hM.ne']; norm_num
    refine hsg.trans (hmono.trans ?_)
    have hDΔ : 0 ≤ D * Δf ^ 2 := by positivity
    dsimp only [Δg]; linarith
  have hdrift : 2 * η + 2 * T * Δg + T * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) < D - D_trap := by
    have ht2 : 2 * T * Δg = D / 5 := by dsimp only [T, Δg]; field_simp [hΔf.ne']; ring
    have ht3 : T * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) = 3 * η / (512 * (m + 1 : ℝ)) := by
      have h1 : T * (2 * η ^ 2 * M ^ 2 / D_trap ^ 2) =
          (6 / Δf ^ 2) * (8 * ((Δf ^ 2 * D ^ 2 / (8192 * (m + 1 : ℝ) * M ^ 2)) * η) * M ^ 2 /
            D ^ 2) := by
        dsimp only [T, D_trap]; rw [sq η]; nth_rw 1 [hη_eq]; ring
      rw [h1]; field_simp [hΔf.ne', hD_pos.ne', hM.ne', (by positivity : (0 : ℝ) < (m + 1 : ℝ))]
      norm_num
    have ht3_le : 3 * η / (512 * (m + 1 : ℝ)) ≤ 3 * η / 512 := by
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    dsimp only [D_trap] at ht3 ⊢; linarith
  have hctrl := slowMaxSol_trap_control hσ hη hΔf (by positivity) hf (by linarith)
    (by dsimp [D_trap]; linarith) (by dsimp [D_trap]; linarith) (by dsimp [D_trap]; linarith)
    (by dsimp [Δg]; nlinarith [sq_nonneg Δf]) (by dsimp [Δg, D_trap]; nlinarith [sq_nonneg Δf])
    hT_pos.le hdrift hinit h_err
  exact ⟨hctrl.1, hctrl.2.2 (div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hΔf))⟩

/-! ## 4. Theorem 2 -/

private lemma thm2_param_bounds {n m : ℕ} {Δv Δf M ξ δ η : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ (-19 : ℤ) : ℝ) / M ^ 2) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 5) (ξ / n)) :
    2 ^ (13 / 2 : ℝ) * Real.sqrt (m + 1) * M * Real.sqrt η / Δf ≤ δ / (6 * (m + 1 : ℝ) ^ 2) ∧
      3 * η ≤ Δv ∧ 6 * M ^ 2 * η * n ≤ ξ := by
  have h2M : Δf ≤ 2 * M := deltaF_le_two_mul hn hf
  have hM : 0 < M := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hη1 : η ≤ (2 ^ (-19 : ℤ) : ℝ) / M ^ 2 * (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 5) :=
    hηQ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hη2 : η ≤ (2 ^ (-19 : ℤ) : ℝ) / M ^ 2 * (ξ / n) :=
    hηQ.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  let D : ℝ := 2 ^ (13 / 2 : ℝ) * Real.sqrt (m + 1) * M * Real.sqrt η / Δf
  have hD_le : D ≤ δ / (6 * (m + 1 : ℝ) ^ 2) := by
    have hD2 : D ^ 2 = 8192 * (m + 1 : ℝ) * M ^ 2 * η / Δf ^ 2 := by
      dsimp only [D]; rw [div_pow, mul_pow, mul_pow, mul_pow, rpow_thirteen_halves_sq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hη.le]
    have hsq : D ^ 2 ≤ (δ / (8 * (m + 1 : ℝ) ^ 2)) ^ 2 := by
      rw [hD2]; refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 (by positivity))
        (sq_nonneg Δf)).trans_eq ?_
      rw [div_pow, mul_pow]; norm_num
      field_simp [hΔf.ne', hM.ne', (by positivity : (0 : ℝ) < (m + 1 : ℝ))]
      ring
    have hD8 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    exact hD8.trans (div_le_div_of_nonneg_left hδ.le (by positivity)
      (by nlinarith [sq_nonneg (m + 1 : ℝ)]))
  have hlog_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_δ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
  have hm_ge_24dv : 24 / Δv ≤ m := by
    have h4 : (4 : ℝ) ≤ 4 + Real.log n + Real.log (1 / δ) := by linarith
    calc 24 / Δv = (6 / Δv) * 4 := by ring
      _ ≤ (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ m := hm
  have h3η : 3 * η ≤ Δv := by
    have hm1_inv : 1 / (m + 1 : ℝ) ≤ Δv := by
      have hm1_ge : 24 / Δv ≤ (m + 1 : ℝ) := hm_ge_24dv.trans (by linarith)
      have hdiv : 1 / (m + 1 : ℝ) ≤ Δv / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : 24 ≤ Δv * (m + 1 : ℝ) := (div_le_iff₀' hΔv).mp hm1_ge
        linarith
      linarith
    have hη_m : 3 * η ≤ 1 / (m + 1 : ℝ) := by
      have hnum : δ ^ 2 * Δf ^ 2 ≤ 4 * M ^ 2 := by
        have h1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
        have h2 : Δf ^ 2 ≤ 4 * M ^ 2 := (pow_le_pow_left₀ hΔf.le h2M 2).trans_eq (by ring)
        nlinarith [sq_nonneg M]
      have hden : (m + 1 : ℝ) ≤ (m + 1 : ℝ) ^ 5 := by
        have hp : 1 ≤ (m + 1 : ℝ) ^ 4 := one_le_pow₀ hm1
        nlinarith
      have hstep : (2 ^ (-19 : ℤ) : ℝ) / M ^ 2 * (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 5) ≤
          (2 ^ (-19 : ℤ) : ℝ) / M ^ 2 * (4 * M ^ 2 / (m + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden)
          (by positivity)
      have h3 : 3 * ((2 ^ (-19 : ℤ) : ℝ) / M ^ 2 * (4 * M ^ 2 / (m + 1 : ℝ))) =
          12 * (2 ^ (-19 : ℤ) : ℝ) / (m + 1 : ℝ) := by
        field_simp [hM.ne', (by positivity : (0 : ℝ) < (m + 1 : ℝ))]; norm_num
      have h4 : 12 * (2 ^ (-19 : ℤ) : ℝ) ≤ 1 := by norm_num
      calc 3 * η ≤ 3 * ((2 ^ (-19 : ℤ) : ℝ) / M ^ 2 * (4 * M ^ 2 / (m + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hη1.trans hstep) (by norm_num)
        _ = 12 * (2 ^ (-19 : ℤ) : ℝ) / (m + 1 : ℝ) := h3
        _ ≤ 1 / (m + 1 : ℝ) := div_le_div_of_nonneg_right h4 (by positivity)
    exact hη_m.trans hm1_inv
  have hξ_bd : 6 * M ^ 2 * η * n ≤ ξ := by
    calc 6 * M ^ 2 * η * n
        ≤ 6 * M ^ 2 * ((2 ^ (-19 : ℤ) : ℝ) / M ^ 2 * (ξ / n)) * n := by gcongr
      _ = 6 * (2 ^ (-19 : ℤ) : ℝ) * ξ := by field_simp [hM.ne', hn_pos.ne']
      _ ≤ 1 * ξ := mul_le_mul_of_nonneg_right (by norm_num) hξ.le
      _ = ξ := one_mul ξ
  exact ⟨hD_le, h3η, hξ_bd⟩

/-- Theorem 2 (`\label{thm:final-fs-cv}`, `main.tex:414-434`, `ENNReal` probability form):
with universal constant $C = 2^{-19}$ and threshold
$Q = \frac{C}{M^2} \min\!\left(\frac{\delta^2 (\Delta f)^2}{(m+1)^5}, \frac{\xi}{n}\right)$,
whenever $0 < \eta \le Q$, with probability at least $1 - \delta$ the maximal solution of the
two-timescale limit ODE exists until $\mathcal{T} = 6 / (\Delta f)^2$ and satisfies
$\int_0^1 |f^*(x) - f_\eta(x; a_\eta^*(u(\mathcal{T})), u(\mathcal{T}))|^2 \, dx \le \xi$. -/
theorem thm_final_fs_cv_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {ξ δ η : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ (-19 : ℤ) : ℝ) / M ^ 2) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 5) (ξ / n))
    {u₀ : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u₀ ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u₀ ω j) (Icc (0 : ℝ) 1) P volume) :
    let T := 6 / Δf ^ 2
    ENNReal.ofReal (1 - δ) ≤ P {ω | T ∈ slowMaxInterval σ η fStar (u₀ ω) ∧
      ∫ x in (0 : ℝ)..1,
        |fStar x - evalNet σ η (aStar σ η fStar (slowMaxSol σ η fStar (u₀ ω) T))
          (slowMaxSol σ η fStar (u₀ ω) T) x| ^ 2 ≤ ξ} := by
  by_cases hδ1 : δ ≤ 1
  · obtain ⟨hD_le, h3η, hξ_bd⟩ := thm2_param_bounds hn hΔv hΔf hf hξ hδ hδ1 hm hη hηQ
    let D := 2 ^ (13 / 2 : ℝ) * Real.sqrt (m + 1) * M * Real.sqrt η / Δf
    have hprob := prob_isGoodInit_ge hn hΔv hf hη.le hδ hm hindep hunif
    refine hprob.trans (measure_mono fun ω hω ↦ ?_)
    have hgood_D : IsGoodInit hf η D (u₀ ω) := IsGoodInit.mono_D hD_le hω
    obtain ⟨hT_mem, hnear⟩ := prop_final_control_slow_system hσ hn hΔf hη hf hgood_D
    have huT_valid : slowMaxSol σ η fStar (u₀ ω) (6 / Δf ^ 2) ∈ validPosSet η := by
      have hv := locallyLipschitzOn_slowVectorField (m := m) hσ hη hf
      rw [slowMaxSol_apply]
      exact (isLocalForwardODESol_maximalForwardSol hv
        (slowMaxInterval_def σ η fStar (u₀ ω) ▸ hT_mem)).mem_domain ⟨by positivity, le_rfl⟩
    have herr := integral_sq_evalNet_aStar_sub_fStar_le hσ hη.le hf huT_valid h3η hnear
    have hcomm : ∫ x in (0 : ℝ)..1, |fStar x - evalNet σ η
        (aStar σ η fStar (slowMaxSol σ η fStar (u₀ ω) (6 / Δf ^ 2)))
        (slowMaxSol σ η fStar (u₀ ω) (6 / Δf ^ 2)) x| ^ 2 =
        ∫ x in (0 : ℝ)..1, (evalNet σ η
        (aStar σ η fStar (slowMaxSol σ η fStar (u₀ ω) (6 / Δf ^ 2)))
        (slowMaxSol σ η fStar (u₀ ω) (6 / Δf ^ 2)) x - fStar x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [sq_abs]; ring
    exact ⟨hT_mem, hcomm ▸ herr.trans hξ_bd⟩
  · push Not at hδ1
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact bot_le

/-- Theorem 2 (`\label{thm:final-fs-cv}`, `main.tex:414-434`, `P.real` form):
with $C = 2^{-19}$ and $Q = \frac{C}{M^2} \min\!\left(\frac{\delta^2 (\Delta f)^2}{(m+1)^5},
\frac{\xi}{n}\right)$, whenever $0 < \eta \le Q$, the recovery event holds with real probability
at least $1 - \delta$. -/
theorem thm_final_fs_cv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) (hn : 2 ≤ n) (hΔv : 0 < Δv) (hΔf : 0 < Δf)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {ξ δ η : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    (hη : 0 < η)
    (hηQ : η ≤ ((2 ^ (-19 : ℤ) : ℝ) / M ^ 2) *
      min (δ ^ 2 * Δf ^ 2 / (m + 1 : ℝ) ^ 5) (ξ / n))
    {u₀ : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u₀ ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u₀ ω j) (Icc (0 : ℝ) 1) P volume) :
    let T := 6 / Δf ^ 2
    1 - δ ≤ P.real {ω | T ∈ slowMaxInterval σ η fStar (u₀ ω) ∧
      ∫ x in (0 : ℝ)..1,
        |fStar x - evalNet σ η (aStar σ η fStar (slowMaxSol σ η fStar (u₀ ω) T))
          (slowMaxSol σ η fStar (u₀ ω) T) x| ^ 2 ≤ ξ} := by
  dsimp only
  by_cases hδ1 : δ ≤ 1
  · rw [Measure.real_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp
      (thm_final_fs_cv_ennreal hσ hn hΔv hΔf hf hξ hδ hm hη hηQ hindep hunif)
  · push Not at hδ1
    exact (by linarith : 1 - δ ≤ 0).trans (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)

end Papers.arxiv_2304_09576
