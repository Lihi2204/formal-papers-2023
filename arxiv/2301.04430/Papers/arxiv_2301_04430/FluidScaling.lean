module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.FeasibilityGeometry
public import Papers.arxiv_2301_04430.TypesAndErgodicity

import Mathlib.Topology.Order.Compact

/-!
# NAC-FL Fluid Scaling, Planar FFW Target Geometry, and Scaled-Process Bounds

Greedy per-round NAC-FL action selection, uniqueness and continuity of the planar Fluid-Frank-Wolfe
(FFW) target `ffwTarget` and 1D optimal-rounds map `ffwOptR`, the FFW differential equation
`IsFFWTrajectory`, box invariance of discrete NAC-FL and continuous FFW trajectories, and
scaled-process increment and asymptotic Lipschitz bounds for `arXiv:2301.04430v1` under
standard Lean axioms.

## Main declarations

- **Greedy NAC-FL selection & FFW target**: `IsGreedyNACFLSelector`, `nacflGreedySel`,
  `isGreedyNACFLSelector_nacflGreedySel`, `eq_of_isGreedyNACFLSelector`,
  `continuousOn_isGreedyNACFLSelector`, `ffwTarget`, `ffwTarget_mem_feasibleSet`,
  `isMinOn_convFeasibleSet_ffwTarget`, `eq_ffwTarget_of_isMinOn_convFeasibleSet`,
  `pairDot_ffwTarget_sub_eq_fwGap`, `continuousOn_ffwTarget`, `continuous_fwGap_convFeasibleSet`,
  `ffwOptR`, `ffwTarget_eq_ffwOptR_optDelayCurve`, `continuousOn_ffwOptR`, `antitoneOn_ffwOptR`.
- **FFW ODE & scaled NAC-FL process**: `IsFFWTrajectory`, `nacflIterFixed_mem_box`,
  `isFFWTrajectory_mem_box`, `isFFWTrajectory_target_eq_ffwTarget`, `nacflScaledProcess`,
  `pairNorm_nacflIterFixed_succ_sub_le`, `pairNorm_nacflScaledProcess_sub_le`,
  `limsup_pairNorm_nacflScaledProcess_sub_le`.

## Source correspondence

- `algo:gradient-based`, `eq:FW_update` (`main.tex` L536–600): `IsGreedyNACFLSelector`,
  `nacflGreedySel`, `ffwTarget`, `ffwOptR`.
- `prop:fluid_limit`, `eq:differential_equation` (`main.tex` L1104–1116, L1207–1238):
  `IsFFWTrajectory`, `nacflScaledProcess`, `pairNorm_nacflIterFixed_succ_sub_le`,
  `pairNorm_nacflScaledProcess_sub_le`, `limsup_pairNorm_nacflScaledProcess_sub_le`.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Greedy NAC-FL Action Selection and Planar FFW Target `ffwTarget` -/

/-- Predicate that `sel est c` selects a compression vector in `CompVecSet m q_max` minimizing
`nacflStepObj 1 est.1 est.2 N h d_dur · c` for every planar estimate `est` and state `c`. -/
def IsGreedyNACFLSelector {C : Type*} (m : ℕ) (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) : Prop :=
  ∀ est c, sel est c ∈ CompVecSet m q_max ∧
    ∀ q ∈ CompVecSet m q_max,
      nacflStepObj 1 est.1 est.2 N h d_dur (sel est c) c ≤
        nacflStepObj 1 est.1 est.2 N h d_dur q c

theorem isGreedyNACFLSelector_def {C : Type*} (m : ℕ) (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) :
    IsGreedyNACFLSelector m q_max N h d_dur sel =
      (∀ est c, sel est c ∈ CompVecSet m q_max ∧
        ∀ q ∈ CompVecSet m q_max,
          nacflStepObj 1 est.1 est.2 N h d_dur (sel est c) c ≤
            nacflStepObj 1 est.1 est.2 N h d_dur q c) := by rfl

@[simp, grind =]
theorem isGreedyNACFLSelector_iff {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {sel : (ℝ × ℝ) → C → Fin m → ℝ} :
    IsGreedyNACFLSelector m q_max N h d_dur sel ↔
      ∀ est c, sel est c ∈ CompVecSet m q_max ∧
        ∀ q ∈ CompVecSet m q_max,
          nacflStepObj 1 est.1 est.2 N h d_dur (sel est c) c ≤
            nacflStepObj 1 est.1 est.2 N h d_dur q c := by rfl

/-- Canonical greedy NAC-FL action selector choosing a minimizer of `nacflStepObj` on
`CompVecSet m q_max`. -/
def nacflGreedySel {C : Type*} {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (est : ℝ × ℝ) (c : C) : Fin m → ℝ :=
  Classical.epsilon fun q₀ ↦ q₀ ∈ CompVecSet m q_max ∧ ∀ q ∈ CompVecSet m q_max,
    nacflStepObj 1 est.1 est.2 N h d_dur q₀ c ≤ nacflStepObj 1 est.1 est.2 N h d_dur q c

theorem nacflGreedySel_def {C : Type*} {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (est : ℝ × ℝ) (c : C) :
    nacflGreedySel q_max N h d_dur est c =
      Classical.epsilon (fun q₀ ↦ q₀ ∈ CompVecSet m q_max ∧ ∀ q ∈ CompVecSet m q_max,
        nacflStepObj 1 est.1 est.2 N h d_dur q₀ c ≤
          nacflStepObj 1 est.1 est.2 N h d_dur q c) := by rfl

section GreedySelector

variable {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
  {d_dur : (Fin m → ℝ) → C → ℝ}

private lemma continuousOn_vecMap_compVecSet (hass : ErrorSuffStatAssump m q_max N h) :
    ContinuousOn (vecMap (m := m) h) (CompVecSet m q_max) :=
  continuousOn_pi.mpr fun j ↦ hass.h_cont.comp (continuous_apply j).continuousOn fun _ hq ↦ hq j

private lemma continuousOn_nacflStepObj (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (est : ℝ × ℝ) (c : C) :
    ContinuousOn (fun q ↦ nacflStepObj 1 est.1 est.2 N h d_dur q c) (CompVecSet m q_max) := by
  have h1 : ContinuousOn (fun q ↦ 1 * est.1 * d_dur q c) (CompVecSet m q_max) :=
    continuousOn_const.mul (hd.cont c)
  have h2 : ContinuousOn (fun q ↦ est.2 * N (vecMap h q)) (CompVecSet m q_max) :=
    continuousOn_const.mul
      (hass.hN.continuous.comp_continuousOn (continuousOn_vecMap_compVecSet hass))
  exact (h1.add h2).congr fun q _ ↦ nacflStepObj_def 1 est.1 est.2 N h d_dur q c

private lemma exists_min_nacflStepObj (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (est : ℝ × ℝ) (c : C) :
    ∃ q₀, q₀ ∈ CompVecSet m q_max ∧ ∀ q ∈ CompVecSet m q_max,
      nacflStepObj 1 est.1 est.2 N h d_dur q₀ c ≤ nacflStepObj 1 est.1 est.2 N h d_dur q c := by
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_compVecSet m q_max).exists_isMinOn
    (compVecSet_nonempty hass.hq_max.le) (continuousOn_nacflStepObj hass hd est c)
  exact ⟨q₀, hq₀, fun q hq ↦ hmin hq⟩

/-- Under `ErrorSuffStatAssump` and `CommDelayAssump`, `nacflGreedySel` is a valid greedy NAC-FL
action selector. -/
theorem isGreedyNACFLSelector_nacflGreedySel (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) :
    IsGreedyNACFLSelector m q_max N h d_dur (nacflGreedySel q_max N h d_dur) :=
  fun est c ↦ Classical.epsilon_spec (exists_min_nacflStepObj hass hd est c)

/-- Under `StrictCommDelayAssump`, for every `est` with `0 < est.1 ∧ 0 ≤ est.2` and every `c : C`,
the minimizer of `q ↦ nacflStepObj 1 est.1 est.2 N h d_dur q c` on `CompVecSet m q_max` is
unique. -/
theorem eq_of_isMin_nacflStepObj (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) {est : ℝ × ℝ} (hest1 : 0 < est.1)
    (hest2 : 0 ≤ est.2) {c : C} {q₁ q₂ : Fin m → ℝ} (hq₁ : q₁ ∈ CompVecSet m q_max)
    (hq₂ : q₂ ∈ CompVecSet m q_max)
    (hmin₁ : ∀ q ∈ CompVecSet m q_max,
      nacflStepObj 1 est.1 est.2 N h d_dur q₁ c ≤ nacflStepObj 1 est.1 est.2 N h d_dur q c)
    (hmin₂ : ∀ q ∈ CompVecSet m q_max,
      nacflStepObj 1 est.1 est.2 N h d_dur q₂ c ≤ nacflStepObj 1 est.1 est.2 N h d_dur q c) :
    q₁ = q₂ := by
  by_contra hne
  set r₁ := vecMap h q₁
  set r₂ := vecMap h q₂
  have hr₁ : r₁ ∈ RVecSet m h q_max := hass.vecMap_mem_rVecSet hq₁
  have hr₂ : r₂ ∈ RVecSet m h q_max := hass.vecMap_mem_rVecSet hq₂
  have hr_ne : r₁ ≠ r₂ := fun heq ↦ hne <| by
    rw [← hass.vecInv_vecMap hq₁, ← hass.vecInv_vecMap hq₂]; exact congrArg _ heq
  set r_mid : Fin m → ℝ := (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂
  have hr_mid : r_mid ∈ RVecSet m h q_max := (convex_rVecSet m h q_max) hr₁ hr₂
    (by norm_num) (by norm_num) (by norm_num)
  set q_mid := vecInv q_max h r_mid
  have hq_mid : q_mid ∈ CompVecSet m q_max := hass.vecInv_mem_compVecSet r_mid
  have hN_le : N (vecMap h q_mid) ≤ (1 / 2 : ℝ) * N r₁ + (1 / 2 : ℝ) * N r₂ := by
    rw [hass.vecMap_vecInv hr_mid]
    simpa [r_mid, smul_eq_mul] using hass.hN.convexOn_univ.2 trivial trivial
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hd_lt : d_dur q_mid c < (1 / 2 : ℝ) * d_dur q₁ c + (1 / 2 : ℝ) * d_dur q₂ c := by
    have hsc := (hd.strictConvex c).2 hr₁ hr₂ hr_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa [q_mid, r_mid, r₁, r₂, hass.vecInv_vecMap hq₁, hass.vecInv_vecMap hq₂,
      smul_eq_mul] using hsc
  have h1 := hmin₁ q_mid hq_mid
  have h2 := hmin₂ q_mid hq_mid
  simp only [nacflStepObj_def, one_mul] at h1 h2
  nlinarith [mul_lt_mul_of_pos_left hd_lt hest1, mul_le_mul_of_nonneg_left hN_le hest2]

/-- Under `StrictCommDelayAssump`, any two greedy NAC-FL selectors agree at every `est` with
`0 < est.1 ∧ 0 ≤ est.2` and every network state `c : C`. -/
theorem eq_of_isGreedyNACFLSelector (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) {sel₁ sel₂ : (ℝ × ℝ) → C → Fin m → ℝ}
    (hsel₁ : IsGreedyNACFLSelector m q_max N h d_dur sel₁)
    (hsel₂ : IsGreedyNACFLSelector m q_max N h d_dur sel₂) {est : ℝ × ℝ}
    (hest : 0 < est.1 ∧ 0 ≤ est.2) (c : C) :
    sel₁ est c = sel₂ est c :=
  eq_of_isMin_nacflStepObj hass hd hest.1 hest.2 (hsel₁ est c).1 (hsel₂ est c).1
    (hsel₁ est c).2 (hsel₂ est c).2

/-- Under `StrictCommDelayAssump`, every greedy NAC-FL selector `est ↦ sel est c` is continuous on
`{est : ℝ × ℝ | 0 < est.1 ∧ 0 ≤ est.2}` for each network state `c : C`. -/
theorem continuousOn_isGreedyNACFLSelector (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) {sel : (ℝ × ℝ) → C → Fin m → ℝ}
    (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel) (c : C) :
    ContinuousOn (fun est ↦ sel est c) {est : ℝ × ℝ | 0 < est.1 ∧ 0 ≤ est.2} := by
  intro est₀ hest₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set q₀ := sel est₀ c
  have hq₀ : q₀ ∈ CompVecSet m q_max := (hsel est₀ c).1
  set K : Set (Fin m → ℝ) := CompVecSet m q_max \ Metric.ball q₀ ε
  have hK_comp : IsCompact K := (isCompact_compVecSet m q_max).diff Metric.isOpen_ball
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun est _ _ ↦ ?_⟩
    by_contra hnot
    have hmem : sel est c ∈ K := ⟨(hsel est c).1, hnot⟩
    rwa [hK_emp] at hmem
  · obtain ⟨d_min, d_max, hd_pos, hd_le, hdb⟩ := hd.commDelay.bounded_pos
    have hd_max_pos : 0 < d_max := hd_pos.trans_le hd_le
    obtain ⟨q₁, hq₁K, hq₁_min⟩ := hK_comp.exists_isMinOn hK_ne
      ((continuousOn_nacflStepObj hass hd.commDelay est₀ c).mono Set.sdiff_subset)
    have hq₁_ne : q₁ ≠ q₀ := fun heq ↦ hq₁K.2 (by simp [heq, hε])
    have hgap_pos : 0 < nacflStepObj 1 est₀.1 est₀.2 N h d_dur q₁ c -
        nacflStepObj 1 est₀.1 est₀.2 N h d_dur q₀ c := by
      refine sub_pos.mpr (lt_of_le_of_ne ((hsel est₀ c).2 q₁ hq₁K.1) fun heq ↦ hq₁_ne ?_)
      exact eq_of_isMin_nacflStepObj hass hd hest₀.1 hest₀.2 hq₁K.1 hq₀
        (fun q hq ↦ heq.symm.trans_le ((hsel est₀ c).2 q hq)) (hsel est₀ c).2
    set η := nacflStepObj 1 est₀.1 est₀.2 N h d_dur q₁ c -
      nacflStepObj 1 est₀.1 est₀.2 N h d_dur q₀ c
    set B := d_max + rMax N h q_max
    have hB_pos : 0 < B := add_pos hd_max_pos hass.rMax_pos
    have hlip (est : ℝ × ℝ) {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max) :
        |nacflStepObj 1 est.1 est.2 N h d_dur q c -
          nacflStepObj 1 est₀.1 est₀.2 N h d_dur q c| ≤ B * dist est est₀ := by
      have hdiff : nacflStepObj 1 est.1 est.2 N h d_dur q c -
          nacflStepObj 1 est₀.1 est₀.2 N h d_dur q c =
          (est.1 - est₀.1) * d_dur q c + (est.2 - est₀.2) * N (vecMap h q) := by
        simp only [nacflStepObj_def]; ring
      have he1 : |est.1 - est₀.1| ≤ dist est est₀ := by
        rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
      have he2 : |est.2 - est₀.2| ≤ dist est est₀ := by
        rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
      have hdq : |d_dur q c| ≤ d_max := by
        rw [abs_of_pos (hd_pos.trans_le (hdb q hq c).1)]; exact (hdb q hq c).2
      have hNq : |N (vecMap h q)| ≤ rMax N h q_max := by
        rw [abs_of_nonneg (hass.hN.nonneg _)]; exact (hass.norm_vecMap_mem_Icc hq).2
      rw [hdiff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hm1 : |est.1 - est₀.1| * |d_dur q c| ≤ dist est est₀ * d_max :=
        mul_le_mul he1 hdq (abs_nonneg _) dist_nonneg
      have hm2 : |est.2 - est₀.2| * |N (vecMap h q)| ≤ dist est est₀ * rMax N h q_max :=
        mul_le_mul he2 hNq (abs_nonneg _) dist_nonneg
      dsimp only [B]; linarith
    refine ⟨η / (3 * B), div_pos hgap_pos (by positivity), fun est _ hdist ↦ ?_⟩
    by_contra hnot
    have hmemK : sel est c ∈ K := ⟨(hsel est c).1, hnot⟩
    have hK_ge : nacflStepObj 1 est₀.1 est₀.2 N h d_dur q₀ c + η ≤
        nacflStepObj 1 est₀.1 est₀.2 N h d_dur (sel est c) c := by
      have hle : nacflStepObj 1 est₀.1 est₀.2 N h d_dur q₁ c ≤
          nacflStepObj 1 est₀.1 est₀.2 N h d_dur (sel est c) c := hq₁_min hmemK
      dsimp only [η]; linarith
    have hbd1 := (abs_le.mp (hlip est hq₀)).2
    have hbd2 := (abs_le.mp (hlip est hmemK.1)).1
    have hopt := (hsel est c).2 q₀ hq₀
    have hB_dist : B * dist est est₀ < η / 3 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * B)).mp hdist
      linarith
    linarith

end GreedySelector

/-- Planar Fluid-Frank-Wolfe target `(tildeR (nacflGreedySel est), tildeD (nacflGreedySel est))`. -/
def ffwTarget {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (est : ℝ × ℝ) : ℝ × ℝ :=
  (tildeR N h μ (nacflGreedySel q_max N h d_dur est),
   tildeD d_dur μ (nacflGreedySel q_max N h d_dur est))

theorem ffwTarget_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) :
    ffwTarget q_max N h d_dur μ = fun est ↦
      (tildeR N h μ (nacflGreedySel q_max N h d_dur est),
       tildeD d_dur μ (nacflGreedySel q_max N h d_dur est)) := by rfl

@[simp, grind =]
theorem ffwTarget_apply {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (est : ℝ × ℝ) :
    ffwTarget q_max N h d_dur μ est =
      (tildeR N h μ (nacflGreedySel q_max N h d_dur est),
       tildeD d_dur μ (nacflGreedySel q_max N h d_dur est)) := by rfl

/-- One-dimensional optimal expected-rounds map `u ↦ (ffwTarget (1, u)).1` parameterized by the
gradient ratio `u = d / r ≥ 0`. -/
def ffwOptR {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (u : ℝ) : ℝ :=
  (ffwTarget q_max N h d_dur μ (1, u)).1

theorem ffwOptR_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) :
    ffwOptR q_max N h d_dur μ = fun u ↦ (ffwTarget q_max N h d_dur μ (1, u)).1 := by rfl

@[simp, grind =]
theorem ffwOptR_apply {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (u : ℝ) :
    ffwOptR q_max N h d_dur μ u = (ffwTarget q_max N h d_dur μ (1, u)).1 := by rfl

section FFWTargetGeometry

variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
  {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
  {M : Matrix C C ℝ} {μ : C → ℝ}

omit [DecidableEq C] in
/-- For every planar estimate `est`, `ffwTarget` belongs to `feasibleSet`. -/
theorem ffwTarget_mem_feasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) (est : ℝ × ℝ) :
    ffwTarget q_max N h d_dur μ est ∈ feasibleSet q_max N h d_dur μ :=
  ⟨nacflGreedySel q_max N h d_dur est,
    fun c ↦ (isGreedyNACFLSelector_nacflGreedySel hass hd est c).1, rfl⟩

omit [DecidableEq C] in
/-- For every planar estimate `est`, `ffwTarget` belongs to `convFeasibleSet`. -/
theorem ffwTarget_mem_convFeasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) (est : ℝ × ℝ) :
    ffwTarget q_max N h d_dur μ est ∈ convFeasibleSet q_max N h d_dur μ :=
  subset_convFeasibleSet q_max N h d_dur μ (ffwTarget_mem_feasibleSet hass hd μ est)

omit [DecidableEq C] in
/-- Selector independence of `ffwTarget` on `{est | 0 < est.1 ∧ 0 ≤ est.2}` under
`StrictCommDelayAssump`. -/
theorem tildeRD_eq_ffwTarget_of_isGreedyNACFLSelector (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (μ : C → ℝ)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel)
    {est : ℝ × ℝ} (hest : 0 < est.1 ∧ 0 ≤ est.2) :
    (∑ c : C, μ c * N (vecMap h (sel est c)), ∑ c : C, μ c * d_dur (sel est c) c) =
      ffwTarget q_max N h d_dur μ est := by
  have heq : sel est = nacflGreedySel q_max N h d_dur est :=
    funext fun c ↦ eq_of_isGreedyNACFLSelector hass hd hsel
      (isGreedyNACFLSelector_nacflGreedySel hass hd.commDelay) hest c
  simp [ffwTarget_apply, heq]

omit [DecidableEq C] in
private lemma pairDot_gradProdObj_tildeRD (est : ℝ × ℝ) (π : C → Fin m → ℝ) :
    pairDot (gradProdObj est) (tildeR N h μ π, tildeD d_dur μ π) =
      ∑ c : C, μ c * nacflStepObj 1 est.1 est.2 N h d_dur (π c) c := by
  simp only [pairDot_apply, gradProdObj_apply, tildeR_apply, tildeD_apply, nacflStepObj_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- For every `est : ℝ × ℝ`, `ffwTarget` minimizes `v ↦ pairDot (gradProdObj est) v` over
`convFeasibleSet` (`main.tex` L1264). -/
theorem isMinOn_convFeasibleSet_ffwTarget (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) (est : ℝ × ℝ) :
    ∀ w ∈ convFeasibleSet q_max N h d_dur μ,
      pairDot (gradProdObj est) (ffwTarget q_max N h d_dur μ est) ≤
        pairDot (gradProdObj est) w := by
  set v₀ := ffwTarget q_max N h d_dur μ est
  have hfeas : feasibleSet q_max N h d_dur μ ⊆
      {w : ℝ × ℝ | pairDot (gradProdObj est) v₀ ≤ pairDot (gradProdObj est) w} := by
    rintro _ ⟨π, hπ, rfl⟩
    change pairDot (gradProdObj est) v₀ ≤
      pairDot (gradProdObj est) (tildeR N h μ π, tildeD d_dur μ π)
    dsimp only [v₀]
    rw [ffwTarget_apply, pairDot_gradProdObj_tildeRD, pairDot_gradProdObj_tildeRD]
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
      ((isGreedyNACFLSelector_nacflGreedySel hass hd est c).2 (π c) (hπ c)) (hM.mu_nonneg c)
  have hconv : Convex ℝ
      {w : ℝ × ℝ | pairDot (gradProdObj est) v₀ ≤ pairDot (gradProdObj est) w} := by
    intro x hx y hy a b ha hb hab
    change pairDot (gradProdObj est) v₀ ≤ pairDot (gradProdObj est) (a • x + b • y)
    rw [pairDot_add_right, pairDot_smul_right, pairDot_smul_right]
    change pairDot (gradProdObj est) v₀ ≤ pairDot (gradProdObj est) x at hx
    change pairDot (gradProdObj est) v₀ ≤ pairDot (gradProdObj est) y at hy
    have hsum : a * pairDot (gradProdObj est) v₀ + b * pairDot (gradProdObj est) v₀ =
        pairDot (gradProdObj est) v₀ := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  exact fun w hw ↦ convexHull_min hfeas hconv hw

/-- Stationary expectation identity `∑ c, μ c * Y*_c = ∇H(est)ᵀ ffwTarget(est)` (`main.tex`
L1264). -/
theorem sum_mu_nacflStepObj_eq_pairDot_ffwTarget (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel)
    (est : ℝ × ℝ) :
    ∑ c : C, μ c * nacflStepObj 1 est.1 est.2 N h d_dur (sel est c) c =
      pairDot (gradProdObj est) (ffwTarget q_max N h d_dur μ est) := by
  have hsel_eq (c : C) : nacflStepObj 1 est.1 est.2 N h d_dur (sel est c) c =
      nacflStepObj 1 est.1 est.2 N h d_dur (nacflGreedySel q_max N h d_dur est c) c :=
    le_antisymm
      ((hsel est c).2 _ (isGreedyNACFLSelector_nacflGreedySel hass hd est c).1)
      ((isGreedyNACFLSelector_nacflGreedySel hass hd est c).2 _ (hsel est c).1)
  have _ := hM
  rw [ffwTarget_apply, pairDot_gradProdObj_tildeRD]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hsel_eq c]

/-- Under `StrictCommDelayAssump`, whenever `0 < est.1`, `ffwTarget ... est` is the **unique**
minimizer of `v ↦ pairDot (gradProdObj est) v` over `convFeasibleSet`, and lies on
`optDelayCurve`. -/
theorem eq_ffwTarget_of_isMinOn_convFeasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {est : ℝ × ℝ}
    (hest1 : 0 < est.1) {w : ℝ × ℝ} (hw : w ∈ convFeasibleSet q_max N h d_dur μ)
    (hmin : ∀ z ∈ convFeasibleSet q_max N h d_dur μ,
      pairDot (gradProdObj est) w ≤ pairDot (gradProdObj est) z) :
    w = ffwTarget q_max N h d_dur μ est ∧
      w.2 = optDelayCurve q_max N h d_dur μ w.1 := by
  set CF := convFeasibleSet q_max N h d_dur μ
  set v₀ := ffwTarget q_max N h d_dur μ est
  have hv₀_mem : v₀ ∈ CF := ffwTarget_mem_convFeasibleSet hass hd.commDelay μ est
  have hv₀_min := isMinOn_convFeasibleSet_ffwTarget hass hd.commDelay hM est
  have hon_curve {z : ℝ × ℝ} (hz : z ∈ CF)
      (hz_min : ∀ u ∈ CF, pairDot (gradProdObj est) z ≤ pairDot (gradProdObj est) u) :
      z.1 ∈ Set.Icc (rMin N h) (rMax N h q_max) ∧
        z.2 = optDelayCurve q_max N h d_dur μ z.1 := by
    have hp := pos_of_mem_convFeasibleSet hass hd.commDelay hM hz
    have hcf : (z.1, optDelayCurve q_max N h d_dur μ z.1) ∈ CF :=
      subset_convFeasibleSet _ _ _ _ _
        (optDelayCurve_mem_feasibleSet hass hd.commDelay hM ⟨hp.1, hp.2.1⟩)
    have hle := hz_min _ hcf
    simp only [pairDot_apply, gradProdObj_apply] at hle
    exact ⟨⟨hp.1, hp.2.1⟩, le_antisymm (by nlinarith)
      (optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hz)⟩
  obtain ⟨hw_Icc, hw_c⟩ := hon_curve hw hmin
  obtain ⟨hv_Icc, hv_c⟩ := hon_curve hv₀_mem hv₀_min
  have hw1 : w.1 = v₀.1 := by
    by_contra hne
    set r_mid := (1 / 2 : ℝ) * w.1 + (1 / 2 : ℝ) * v₀.1
    have hr_mid : r_mid ∈ Set.Icc (rMin N h) (rMax N h q_max) :=
      (convex_Icc _ _) hw_Icc hv_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_cf : (r_mid, optDelayCurve q_max N h d_dur μ r_mid) ∈ CF :=
      subset_convFeasibleSet _ _ _ _ _
        (optDelayCurve_mem_feasibleSet hass hd.commDelay hM hr_mid)
    have hsc := (strictConvexOn_optDelayCurve hass hd hM).2 hw_Icc hv_Icc hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    have h1 := hmin _ hmid_cf
    have h2 := hv₀_min _ hmid_cf
    simp only [pairDot_apply, gradProdObj_apply, r_mid] at h1 h2
    rw [← hw_c, ← hv_c] at hsc
    nlinarith [mul_lt_mul_of_pos_left hsc hest1]
  exact ⟨Prod.ext hw1 (hw_c.trans ((congrArg (optDelayCurve q_max N h d_dur μ) hw1).trans
    hv_c.symm)), hw_c⟩

/-- For every `est : ℝ × ℝ`, `∇H(est)ᵀ (ffwTarget(est) - est) = fwGap(convFeasibleSet, est)`. -/
theorem pairDot_ffwTarget_sub_eq_fwGap (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) (est : ℝ × ℝ) :
    pairDot (gradProdObj est) (ffwTarget q_max N h d_dur μ est - est) =
      fwGap (convFeasibleSet q_max N h d_dur μ) est := by
  set CF := convFeasibleSet q_max N h d_dur μ
  set g : (ℝ × ℝ) → ℝ := fun v ↦ pairDot (gradProdObj est) (v - est)
  have hg_cont : Continuous g := by
    have : g = fun v ↦ est.2 * (v.1 - est.1) + est.1 * (v.2 - est.2) := by
      ext v; simp [g, pairDot_apply, gradProdObj_apply]
    rw [this]; fun_prop
  have himg_comp : IsCompact (g '' CF) := (isCompact_convFeasibleSet hass hd μ).image hg_cont
  have hmem : g (ffwTarget q_max N h d_dur μ est) ∈ g '' CF :=
    ⟨ffwTarget q_max N h d_dur μ est, ffwTarget_mem_convFeasibleSet hass hd μ est, rfl⟩
  rw [fwGap_def]
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le himg_comp.bddBelow hmem)
  rintro _ ⟨w, hw, rfl⟩
  dsimp only [g]
  rw [pairDot_sub_right, pairDot_sub_right]
  linarith [isMinOn_convFeasibleSet_ffwTarget hass hd hM est w hw]

omit [Fintype C] [DecidableEq C] in
private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {P : Set (ℝ × ℝ)}
    {f : ι → (ℝ × ℝ) → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) P) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [DecidableEq C] in
/-- Continuity of `ffwTarget` on `{est : ℝ × ℝ | 0 < est.1 ∧ 0 ≤ est.2}` under
`StrictCommDelayAssump`. -/
theorem continuousOn_ffwTarget (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    ContinuousOn (ffwTarget q_max N h d_dur μ) {est : ℝ × ℝ | 0 < est.1 ∧ 0 ≤ est.2} := by
  set P : Set (ℝ × ℝ) := {est | 0 < est.1 ∧ 0 ≤ est.2}
  have hsel := isGreedyNACFLSelector_nacflGreedySel hass hd.commDelay
  have hcont_c (c : C) : ContinuousOn (fun est ↦ nacflGreedySel q_max N h d_dur est c) P :=
    continuousOn_isGreedyNACFLSelector hass hd hsel c
  have hmaps_c (c : C) : MapsTo (fun est ↦ nacflGreedySel q_max N h d_dur est c) P
      (CompVecSet m q_max) := fun est _ ↦ (hsel est c).1
  have hR : ContinuousOn (fun est ↦ tildeR N h μ (nacflGreedySel q_max N h d_dur est)) P := by
    simp only [tildeR_apply]
    exact continuousOn_sum_finset Finset.univ fun c _ ↦ continuousOn_const.mul <|
      hass.hN.continuous.comp_continuousOn <|
        (continuousOn_vecMap_compVecSet hass).comp (hcont_c c) (hmaps_c c)
  have hD : ContinuousOn (fun est ↦ tildeD d_dur μ (nacflGreedySel q_max N h d_dur est)) P := by
    simp only [tildeD_apply]
    exact continuousOn_sum_finset Finset.univ fun c _ ↦ continuousOn_const.mul <|
      (hd.commDelay.cont c).comp (hcont_c c) (hmaps_c c)
  exact hR.prodMk hD

omit [DecidableEq C] in
/-- Global continuity of `fwGap S` on `ℝ × ℝ` for any nonempty compact `S ⊆ ℝ × ℝ`. -/
theorem continuous_fwGap_of_isCompact {S : Set (ℝ × ℝ)} (hS_comp : IsCompact S)
    (hS_ne : S.Nonempty) : Continuous (fwGap S) := by
  obtain ⟨B, hB⟩ := (hS_comp.image continuous_pairNorm).isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB _ ⟨hS_ne.some, hS_ne.some_mem, rfl⟩)
  set f : (ℝ × ℝ) → ℝ := fun x ↦ sInf ((fun v : ℝ × ℝ ↦ pairDot (gradProdObj x) v) '' S)
  have hf_eq (x : ℝ × ℝ) : fwGap S x = f x - 2 * x.1 * x.2 := by
    rw [fwGap_def]
    have hcomp_f : IsCompact ((fun v : ℝ × ℝ ↦ pairDot (gradProdObj x) v) '' S) :=
      hS_comp.image ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd))
    have hcomp_g : IsCompact ((fun v : ℝ × ℝ ↦ pairDot (gradProdObj x) (v - x)) '' S) :=
      hS_comp.image (((continuous_const.mul (continuous_fst.sub continuous_const)).add
        (continuous_const.mul (continuous_snd.sub continuous_const))))
    have hpt (v : ℝ × ℝ) :
        pairDot (gradProdObj x) (v - x) = pairDot (gradProdObj x) v - 2 * x.1 * x.2 := by
      simp only [pairDot_apply, gradProdObj_apply, Prod.fst_sub, Prod.snd_sub]; ring
    refine le_antisymm ?_ ?_
    · have hle : fwGap S x + 2 * x.1 * x.2 ≤ f x := by
        refine le_csInf (hS_ne.image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        have hm : pairDot (gradProdObj x) (v - x) ∈
            (fun u ↦ pairDot (gradProdObj x) (u - x)) '' S := ⟨v, hv, rfl⟩
        have h1 : fwGap S x ≤ pairDot (gradProdObj x) (v - x) := by
          rw [fwGap_def]; exact csInf_le hcomp_g.bddBelow hm
        linarith [hpt v]
      rw [← fwGap_def]; linarith
    · refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      have h1 : f x ≤ pairDot (gradProdObj x) v := csInf_le hcomp_f.bddBelow ⟨v, hv, rfl⟩
      linarith [hpt v]
  have hf_lip (x y : ℝ × ℝ) : |f x - f y| ≤ B * pairNorm (x - y) := by
    have hle_dir (u w : ℝ × ℝ) : f u - f w ≤ B * pairNorm (u - w) := by
      have hcomp_u : IsCompact ((fun v : ℝ × ℝ ↦ pairDot (gradProdObj u) v) '' S) :=
        hS_comp.image ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))
      have hle_w : f u - B * pairNorm (u - w) ≤ f w := by
        refine le_csInf (hS_ne.image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        have hfu : f u ≤ pairDot (gradProdObj u) v :=
          csInf_le hcomp_u.bddBelow ⟨v, hv, rfl⟩
        have hdiff : pairDot (gradProdObj u) v - pairDot (gradProdObj w) v =
            pairDot (gradProdObj (u - w)) v := by
          simp only [pairDot_apply, gradProdObj_apply, Prod.fst_sub, Prod.snd_sub]; ring
        have hcs := (abs_le.mp (abs_pairDot_le (gradProdObj (u - w)) v)).2
        have hgn : pairNorm (gradProdObj (u - w)) = pairNorm (u - w) := by
          simp only [pairNorm_def, gradProdObj_apply]; congr 1; ring
        have hvn : pairNorm v ≤ B := by
          have := hB (pairNorm v) ⟨v, hv, rfl⟩
          rwa [Real.norm_of_nonneg (pairNorm_nonneg v)] at this
        rw [hgn] at hcs
        nlinarith [mul_le_mul_of_nonneg_left hvn (pairNorm_nonneg (u - w))]
      linarith
    exact abs_sub_le_iff.mpr ⟨hle_dir x y, pairNorm_sub_comm x y ▸ hle_dir y x⟩
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / ((B + 1) * Real.sqrt 2), div_pos hε (by positivity), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hpn : pairNorm (y - x) ≤ Real.sqrt 2 * dist y x := by
      rw [dist_eq_norm]; exact pairNorm_le_sqrt_two_mul_norm (y - x)
    have h1 : |f y - f x| ≤ (B + 1) * Real.sqrt 2 * dist y x := by
      calc |f y - f x| ≤ B * pairNorm (y - x) := hf_lip y x
        _ ≤ (B + 1) * pairNorm (y - x) :=
            mul_le_mul_of_nonneg_right (by linarith) (pairNorm_nonneg _)
        _ ≤ (B + 1) * (Real.sqrt 2 * dist y x) :=
            mul_le_mul_of_nonneg_left hpn (by positivity)
        _ = (B + 1) * Real.sqrt 2 * dist y x := by ring
    exact h1.trans_lt ((lt_div_iff₀' (by positivity)).mp hy)
  have h2 : Continuous (fun x : ℝ × ℝ ↦ f x - 2 * x.1 * x.2) :=
    hf_cont.sub ((continuous_const.mul continuous_fst).mul continuous_snd)
  exact h2.congr fun x ↦ (hf_eq x).symm

omit [DecidableEq C] in
/-- Global continuity of `fwGap (convFeasibleSet q_max N h d_dur μ)` on `ℝ × ℝ`. -/
theorem continuous_fwGap_convFeasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    Continuous (fwGap (convFeasibleSet q_max N h d_dur μ)) :=
  continuous_fwGap_of_isCompact (isCompact_convFeasibleSet hass hd μ)
    ((feasibleSet_nonempty hass.hq_max.le N h d_dur μ).mono
      (subset_convFeasibleSet q_max N h d_dur μ))

/-- Range bound `ffwOptR ... u ∈ [rMin N h, rMax N h q_max]`. -/
theorem ffwOptR_mem_Icc (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) (u : ℝ) :
    ffwOptR q_max N h d_dur μ u ∈ Set.Icc (rMin N h) (rMax N h q_max) := by
  have hp := pos_of_mem_convFeasibleSet hass hd hM
    (ffwTarget_mem_convFeasibleSet hass hd μ (1, u))
  exact ⟨hp.1, hp.2.1⟩

/-- Scale-invariant 1D ratio representation of `ffwTarget` on `{est | 0 < est.1 ∧ 0 ≤ est.2}`. -/
theorem ffwTarget_eq_ffwOptR_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {est : ℝ × ℝ}
    (hest : 0 < est.1 ∧ 0 ≤ est.2) :
    ffwTarget q_max N h d_dur μ est =
      (ffwOptR q_max N h d_dur μ (est.2 / est.1),
       optDelayCurve q_max N h d_dur μ (ffwOptR q_max N h d_dur μ (est.2 / est.1))) := by
  set u := est.2 / est.1
  have hv_mem := ffwTarget_mem_convFeasibleSet hass hd.commDelay μ (1, u)
  have hv_min_1u := isMinOn_convFeasibleSet_ffwTarget hass hd.commDelay hM (1, u)
  have hscale (z : ℝ × ℝ) :
      pairDot (gradProdObj est) z = est.1 * pairDot (gradProdObj (1, u)) z := by
    simp only [pairDot_apply, gradProdObj_apply, u]
    field_simp [hest.1.ne']
  have hv_min_est : ∀ z ∈ convFeasibleSet q_max N h d_dur μ,
      pairDot (gradProdObj est) (ffwTarget q_max N h d_dur μ (1, u)) ≤
        pairDot (gradProdObj est) z := fun z hz ↦ by
    rw [hscale, hscale]
    exact mul_le_mul_of_nonneg_left (hv_min_1u z hz) hest.1.le
  obtain ⟨heq, hcurve⟩ := eq_ffwTarget_of_isMinOn_convFeasibleSet hass hd hM hest.1
    hv_mem hv_min_est
  exact heq.symm.trans (Prod.ext rfl hcurve)

omit [DecidableEq C] in
/-- Continuity of `ffwOptR` on `[0, ∞)`. -/
theorem continuousOn_ffwOptR (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    ContinuousOn (ffwOptR q_max N h d_dur μ) (Set.Ici 0) :=
  continuous_fst.comp_continuousOn <| (continuousOn_ffwTarget hass hd μ).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦ ⟨zero_lt_one, hu⟩

/-- Antitone dependence of `ffwOptR` on `[0, ∞)`. -/
theorem antitoneOn_ffwOptR (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    AntitoneOn (ffwOptR q_max N h d_dur μ) (Set.Ici 0) := by
  intro u₁ _ u₂ _ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · set v₁ := ffwTarget q_max N h d_dur μ (1, u₁)
    set v₂ := ffwTarget q_max N h d_dur μ (1, u₂)
    have h1 := isMinOn_convFeasibleSet_ffwTarget hass hd hM (1, u₁) v₂
      (ffwTarget_mem_convFeasibleSet hass hd μ (1, u₂))
    have h2 := isMinOn_convFeasibleSet_ffwTarget hass hd hM (1, u₂) v₁
      (ffwTarget_mem_convFeasibleSet hass hd μ (1, u₁))
    simp only [pairDot_apply, gradProdObj_apply] at h1 h2
    have hprod : (u₂ - u₁) * (v₂.1 - v₁.1) ≤ 0 := by linarith
    have hsub_nonpos : v₂.1 - v₁.1 ≤ 0 := by
      by_contra! hpos
      linarith [mul_pos (sub_pos.mpr hlt) hpos]
    change v₂.1 ≤ v₁.1
    linarith

end FFWTargetGeometry

/-! ### 2. FFW Differential Equation, Box Invariance, and Scaled NAC-FL Process -/

/-- Fluid-Frank-Wolfe (FFW) trajectory predicate (`eq:differential_equation`, `main.tex`
L1108–1113): `x 0 = x₀`, and for all `s ≥ 0`, `x'(s) = v(s) - x(s)` with
`v(s) ∈ argmin_{w ∈ conv(V_ε)} ∇H(x(s))ᵀ w`. -/
def IsFFWTrajectory {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (x₀ : ℝ × ℝ)
    (x v : ℝ → ℝ × ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ s ≥ 0, HasDerivAt x (v s - x s) s ∧
    v s ∈ convFeasibleSet q_max N h d_dur μ ∧
    ∀ w ∈ convFeasibleSet q_max N h d_dur μ,
      pairDot (gradProdObj (x s)) (v s) ≤ pairDot (gradProdObj (x s)) w

theorem isFFWTrajectory_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (x₀ : ℝ × ℝ)
    (x v : ℝ → ℝ × ℝ) :
    IsFFWTrajectory q_max N h d_dur μ x₀ x v =
      (x 0 = x₀ ∧ ∀ s ≥ 0, HasDerivAt x (v s - x s) s ∧
        v s ∈ convFeasibleSet q_max N h d_dur μ ∧
        ∀ w ∈ convFeasibleSet q_max N h d_dur μ,
          pairDot (gradProdObj (x s)) (v s) ≤ pairDot (gradProdObj (x s)) w) := by rfl

@[simp, grind =]
theorem isFFWTrajectory_iff {C : Type*} [Fintype C] {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {μ : C → ℝ} {x₀ : ℝ × ℝ}
    {x v : ℝ → ℝ × ℝ} :
    IsFFWTrajectory q_max N h d_dur μ x₀ x v ↔
      x 0 = x₀ ∧ ∀ s ≥ 0, HasDerivAt x (v s - x s) s ∧
        v s ∈ convFeasibleSet q_max N h d_dur μ ∧
        ∀ w ∈ convFeasibleSet q_max N h d_dur μ,
          pairDot (gradProdObj (x s)) (v s) ≤ pairDot (gradProdObj (x s)) w := by rfl

/-- Continuous-time scaled NAC-FL process `s ↦ X_β^{⌊s / β⌋₊}` (`main.tex` L1209). -/
def nacflScaledProcess {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ)
    (x₀ : ℝ × ℝ) (ω : ℕ → C) (s : ℝ) : ℝ × ℝ :=
  nacflIterFixed N h d_dur sel β x₀ ω ⌊s / β⌋₊

theorem nacflScaledProcess_def {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ)
    (x₀ : ℝ × ℝ) (ω : ℕ → C) :
    nacflScaledProcess N h d_dur sel β x₀ ω =
      fun s ↦ nacflIterFixed N h d_dur sel β x₀ ω ⌊s / β⌋₊ := by rfl

@[simp, grind =]
theorem nacflScaledProcess_apply {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ)
    (x₀ : ℝ × ℝ) (ω : ℕ → C) (s : ℝ) :
    nacflScaledProcess N h d_dur sel β x₀ ω s =
      nacflIterFixed N h d_dur sel β x₀ ω ⌊s / β⌋₊ := by rfl

section BoxInvarianceAndScaledBounds

/-- Discrete box invariance of `nacflIterFixed` for any step size `β ∈ [0, 1]` (in particular
`β ∈ (0, 1)`). -/
theorem nacflIterFixed_mem_box {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : ∀ est c, sel est c ∈ CompVecSet m q_max)
    {r_lo r_hi d_lo d_hi : ℝ} (hr_lo : r_lo ≤ rMin N h) (hr_hi : rMax N h q_max ≤ r_hi)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi) (ω : ℕ → C) (n : ℕ) :
    nacflIterFixed N h d_dur sel β x₀ ω n ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi := by
  rw [nacflIterFixed_def]
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [nacflIter_succ, nacflRunningUpdate_def]
    set est := nacflIter N h d_dur sel (fun _ ↦ β) x₀ ω n
    have hq := hsel est (ω n)
    have hN := hass.norm_vecMap_mem_Icc hq
    have hdq := hd_bounds _ hq (ω n)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · nlinarith [ih.1.1, hN.1, hr_lo, hβ.1, hβ.2]
    · nlinarith [ih.1.2, hN.2, hr_hi, hβ.1, hβ.2]
    · nlinarith [ih.2.1, hdq.1, hβ.1, hβ.2]
    · nlinarith [ih.2.2, hdq.2, hβ.1, hβ.2]

private lemma duhamel_Icc_of_hasDerivAt {y w : ℝ → ℝ} {lo hi : ℝ} (hy0 : y 0 ∈ Set.Icc lo hi)
    (hderiv : ∀ s ≥ 0, HasDerivAt y (w s - y s) s) (hw : ∀ s ≥ 0, w s ∈ Set.Icc lo hi)
    {s : ℝ} (hs : 0 ≤ s) :
    y s ∈ Set.Icc (Real.exp (-s) * y 0 + (1 - Real.exp (-s)) * lo)
      (Real.exp (-s) * y 0 + (1 - Real.exp (-s)) * hi) := by
  have hexp_deriv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u ↦ Real.exp u * y u) (Real.exp t * w t) t :=
    ((Real.hasDerivAt_exp t).mul (hderiv t ht)).congr_deriv (by ring)
  have hlo_fn : MonotoneOn (fun u ↦ Real.exp u * y u - lo * Real.exp u) (Set.Ici 0) := by
    have hd_lo (t : ℝ) (ht : t ∈ Set.Ici 0) :
        HasDerivAt (fun u ↦ Real.exp u * y u - lo * Real.exp u) (Real.exp t * (w t - lo)) t :=
      ((hexp_deriv t ht).sub ((Real.hasDerivAt_exp t).const_mul lo)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd_lo t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_lo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hd_lo t (interior_subset ht)).deriv]
    exact mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr (hw t (interior_subset ht)).1)
  have hhi_fn : MonotoneOn (fun u ↦ hi * Real.exp u - Real.exp u * y u) (Set.Ici 0) := by
    have hd_hi (t : ℝ) (ht : t ∈ Set.Ici 0) :
        HasDerivAt (fun u ↦ hi * Real.exp u - Real.exp u * y u) (Real.exp t * (hi - w t)) t :=
      (((Real.hasDerivAt_exp t).const_mul hi).sub (hexp_deriv t ht)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd_hi t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_hi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hd_hi t (interior_subset ht)).deriv]
    exact mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr (hw t (interior_subset ht)).2)
  have h1 := hlo_fn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  have h2 := hhi_fn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  simp only [Real.exp_zero, one_mul, mul_one] at h1 h2
  have hexp_neg : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have _ := hy0
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left h1 hpos.le
    have hrhs : Real.exp (-s) * (Real.exp s * y s - lo * Real.exp s) = y s - lo := by
      calc Real.exp (-s) * (Real.exp s * y s - lo * Real.exp s)
          = (Real.exp (-s) * Real.exp s) * (y s - lo) := by ring
        _ = y s - lo := by rw [hexp_neg, one_mul]
    linarith
  · have hm := mul_le_mul_of_nonneg_left h2 hpos.le
    have hrhs : Real.exp (-s) * (hi * Real.exp s - Real.exp s * y s) = hi - y s := by
      calc Real.exp (-s) * (hi * Real.exp s - Real.exp s * y s)
          = (Real.exp (-s) * Real.exp s) * (hi - y s) := by ring
        _ = hi - y s := by rw [hexp_neg, one_mul]
    linarith

/-- Box invariance of any continuous-time `IsFFWTrajectory` via Duhamel's formula. -/
theorem isFFWTrajectory_mem_box {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {M : Matrix C C ℝ}
    {μ : C → ℝ} (hass : ErrorSuffStatAssump m q_max N h) (hM : MarkovNetworkAssump C M μ)
    {r_lo r_hi d_lo d_hi : ℝ} (hr_lo : r_lo ≤ rMin N h) (hr_hi : rMax N h q_max ≤ r_hi)
    (hd_bounds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi)
    {x v : ℝ → ℝ × ℝ} (htraj : IsFFWTrajectory q_max N h d_dur μ x₀ x v)
    {s : ℝ} (hs : 0 ≤ s) :
    x s ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi := by
  have hcf_box : convFeasibleSet q_max N h d_dur μ ⊆
      Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi := by
    refine convexHull_min (fun _ hmem ↦ ?_) ((convex_Icc _ _).prod (convex_Icc _ _))
    rcases hmem with ⟨π, hπ, rfl⟩
    have hsum {lo hi : ℝ} {g : C → ℝ} (hg : ∀ c, g c ∈ Set.Icc lo hi) :
        (∑ c : C, μ c * g c) ∈ Set.Icc lo hi :=
      ⟨(one_mul lo).symm.trans_le <| hM.sum_mu ▸ (Finset.sum_mul _ _ lo).trans_le
        (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).1 (hM.mu_nonneg c)),
       (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).2 (hM.mu_nonneg c)).trans_eq
        ((Finset.sum_mul _ _ hi).symm.trans (by rw [hM.sum_mu, one_mul]))⟩
    exact ⟨hsum fun c ↦ ⟨hr_lo.trans (hass.norm_vecMap_mem_Icc (hπ c)).1,
      (hass.norm_vecMap_mem_Icc (hπ c)).2.trans hr_hi⟩,
      hsum fun c ↦ hd_bounds (π c) (hπ c) c⟩
  obtain ⟨hx0_eq, hode⟩ := htraj
  have hv_box (t : ℝ) (ht : 0 ≤ t) : v t ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi :=
    hcf_box (hode t ht).2.1
  have hd1 (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun u ↦ (x u).1) ((v t).1 - (x t).1) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t ht).1
  have hd2 (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun u ↦ (x u).2) ((v t).2 - (x t).2) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t ht).1
  have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hb1 := duhamel_Icc_of_hasDerivAt (hx0_eq ▸ hx₀.1) hd1 (fun t ht ↦ (hv_box t ht).1) hs
  have hb2 := duhamel_Icc_of_hasDerivAt (hx0_eq ▸ hx₀.2) hd2 (fun t ht ↦ (hv_box t ht).2) hs
  rw [hx0_eq] at hb1 hb2
  exact ⟨⟨by nlinarith [hx₀.1.1, hb1.1], by nlinarith [hx₀.1.2, hb1.2]⟩,
    ⟨by nlinarith [hx₀.2.1, hb2.1], by nlinarith [hx₀.2.2, hb2.2]⟩⟩

/-- Every `IsFFWTrajectory` starting in the positive orthant `0 < x₀.1 ∧ 0 < x₀.2` stays strictly
positive and satisfies `v s = ffwTarget ... (x s)` for all `s ≥ 0`. -/
theorem isFFWTrajectory_target_eq_ffwTarget {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}
    {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    {M : Matrix C C ℝ} {μ : C → ℝ} (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2) {x v : ℝ → ℝ × ℝ}
    (htraj : IsFFWTrajectory q_max N h d_dur μ x₀ x v) {s : ℝ} (hs : 0 ≤ s) :
    0 < (x s).1 ∧ 0 < (x s).2 ∧ v s = ffwTarget q_max N h d_dur μ (x s) := by
  obtain ⟨d_min, _, hd_pos, _, hdb⟩ := hd.commDelay.bounded_pos
  have hmem := isFFWTrajectory_mem_box hass hM (min_le_right _ _) (le_max_right _ _)
    (fun q hq c ↦ ⟨(min_le_right _ _).trans (hdb q hq c).1,
      (hdb q hq c).2.trans (le_max_right _ _)⟩)
    ⟨⟨min_le_left x₀.1 _, le_max_left _ _⟩, ⟨min_le_left x₀.2 d_min, le_max_left _ _⟩⟩ htraj hs
  have hx1_pos : 0 < (x s).1 := (lt_min hx₀.1 hass.rMin_pos).trans_le hmem.1.1
  have hx2_pos : 0 < (x s).2 := (lt_min hx₀.2 hd_pos).trans_le hmem.2.1
  obtain ⟨_, hode⟩ := htraj
  exact ⟨hx1_pos, hx2_pos, (eq_ffwTarget_of_isMinOn_convFeasibleSet hass hd hM hx1_pos
    (hode s hs).2.1 (hode s hs).2.2).1⟩

/-- Norm bound `pairNorm (nacflIterFixed ... n) ≤ K` along `nacflIterFixed` for `β ∈ [0, 1]`. -/
theorem pairNorm_nacflIterFixed_le {C : Type*} {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ}
    {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {sel : (ℝ × ℝ) → C → Fin m → ℝ}
    (hsel : ∀ est c, sel est c ∈ CompVecSet m q_max) {β K : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {x₀ : ℝ × ℝ} (hx₀ : pairNorm x₀ ≤ K)
    (hK : ∀ q ∈ CompVecSet m q_max, ∀ c : C, pairNorm (N (vecMap h q), d_dur q c) ≤ K)
    (ω : ℕ → C) (n : ℕ) :
    pairNorm (nacflIterFixed N h d_dur sel β x₀ ω n) ≤ K := by
  rw [nacflIterFixed_def]
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [nacflIter_succ, nacflRunningUpdate_def]
    set est := nacflIter N h d_dur sel (fun _ ↦ β) x₀ ω n
    set V : ℝ × ℝ := (N (vecMap h (sel est (ω n))), d_dur (sel est (ω n)) (ω n))
    have hupd : ((1 - β) * est.1 + β * V.1, (1 - β) * est.2 + β * V.2) =
        (1 - β) • est + β • V := by ext <;> simp
    rw [hupd]
    calc pairNorm ((1 - β) • est + β • V)
        ≤ pairNorm ((1 - β) • est) + pairNorm (β • V) := pairNorm_add_le _ _
      _ = |1 - β| * pairNorm est + |β| * pairNorm V := by rw [pairNorm_smul, pairNorm_smul]
      _ = (1 - β) * pairNorm est + β * pairNorm V := by
          rw [abs_of_nonneg (sub_nonneg.mpr hβ.2), abs_of_nonneg hβ.1]
      _ ≤ (1 - β) * K + β * K := add_le_add
          (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hβ.2))
          (mul_le_mul_of_nonneg_left (hK _ (hsel est (ω n)) (ω n)) hβ.1)
      _ = K := by ring

/-- Single-step Euclidean increment bound
`pairNorm (nacflIterFixed ... (n + 1) - nacflIterFixed ... n) ≤ 2 * β * K` (`main.tex` L1231). -/
theorem pairNorm_nacflIterFixed_succ_sub_le {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : ∀ est c, sel est c ∈ CompVecSet m q_max)
    {β K : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {x₀ : ℝ × ℝ} (hx₀ : pairNorm x₀ ≤ K)
    (hK : ∀ q ∈ CompVecSet m q_max, ∀ c : C, pairNorm (N (vecMap h q), d_dur q c) ≤ K)
    (ω : ℕ → C) (n : ℕ) :
    pairNorm (nacflIterFixed N h d_dur sel β x₀ ω (n + 1) -
      nacflIterFixed N h d_dur sel β x₀ ω n) ≤ 2 * β * K := by
  have hn_le := pairNorm_nacflIterFixed_le hsel hβ hx₀ hK ω n
  rw [nacflIterFixed_def, nacflIter_succ, nacflRunningUpdate_def]
  set est := nacflIter N h d_dur sel (fun _ ↦ β) x₀ ω n
  set V : ℝ × ℝ := (N (vecMap h (sel est (ω n))), d_dur (sel est (ω n)) (ω n))
  have hsub : ((1 - β) * est.1 + β * V.1, (1 - β) * est.2 + β * V.2) - est =
      β • (V + (-1 : ℝ) • est) := by ext <;> simp <;> ring
  rw [hsub, pairNorm_smul, abs_of_nonneg hβ.1]
  have hV_le : pairNorm V ≤ K := hK _ (hsel est (ω n)) (ω n)
  have htri : pairNorm (V + (-1 : ℝ) • est) ≤ 2 * K := by
    calc pairNorm (V + (-1 : ℝ) • est)
        ≤ pairNorm V + pairNorm ((-1 : ℝ) • est) := pairNorm_add_le _ _
      _ = pairNorm V + pairNorm est := by rw [pairNorm_smul]; norm_num
      _ ≤ K + K := add_le_add hV_le hn_le
      _ = 2 * K := by ring
  nlinarith [hβ.1]

theorem pairNorm_nacflIterFixed_dist_le {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : ∀ est c, sel est c ∈ CompVecSet m q_max)
    {β K : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {x₀ : ℝ × ℝ} (hx₀ : pairNorm x₀ ≤ K)
    (hK : ∀ q ∈ CompVecSet m q_max, ∀ c : C, pairNorm (N (vecMap h q), d_dur q c) ≤ K)
    (ω : ℕ → C) (n₁ n₂ : ℕ) :
    pairNorm (nacflIterFixed N h d_dur sel β x₀ ω n₁ -
      nacflIterFixed N h d_dur sel β x₀ ω n₂) ≤
      2 * β * K * |(n₁ : ℝ) - (n₂ : ℝ)| := by
  have hadd (a d : ℕ) :
      pairNorm (nacflIterFixed N h d_dur sel β x₀ ω (a + d) -
        nacflIterFixed N h d_dur sel β x₀ ω a) ≤ 2 * β * K * (d : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : nacflIterFixed N h d_dur sel β x₀ ω (a + (d + 1)) -
          nacflIterFixed N h d_dur sel β x₀ ω a =
          (nacflIterFixed N h d_dur sel β x₀ ω ((a + d) + 1) -
            nacflIterFixed N h d_dur sel β x₀ ω (a + d)) +
          (nacflIterFixed N h d_dur sel β x₀ ω (a + d) -
            nacflIterFixed N h d_dur sel β x₀ ω a) := by abel_nf
      rw [hsplit, Nat.cast_add, Nat.cast_one]
      linarith [pairNorm_add_le
        (nacflIterFixed N h d_dur sel β x₀ ω ((a + d) + 1) -
          nacflIterFixed N h d_dur sel β x₀ ω (a + d))
        (nacflIterFixed N h d_dur sel β x₀ ω (a + d) -
          nacflIterFixed N h d_dur sel β x₀ ω a),
        pairNorm_nacflIterFixed_succ_sub_le hsel hβ hx₀ hK ω (a + d)]
  rcases le_total n₂ n₁ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    exact hadd n₂ d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pairNorm_sub_comm, show (n₁ : ℝ) - ((n₁ + d : ℕ) : ℝ) = -(d : ℝ) by push_cast; ring,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    exact hadd n₁ d

/-- Scaled-process increment bound
`pairNorm (nacflScaledProcess ... s₁ - nacflScaledProcess ... s₂) ≤ 2 * K * (|s₁ - s₂| + β)` for
all `s₁, s₂ ≥ 0` and `β ∈ (0, 1)` (`main.tex` L1232–1234). -/
theorem pairNorm_nacflScaledProcess_sub_le {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : ∀ est c, sel est c ∈ CompVecSet m q_max)
    {β K : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x₀ : ℝ × ℝ} (hx₀ : pairNorm x₀ ≤ K)
    (hK : ∀ q ∈ CompVecSet m q_max, ∀ c : C, pairNorm (N (vecMap h q), d_dur q c) ≤ K)
    (ω : ℕ → C) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    pairNorm (nacflScaledProcess N h d_dur sel β x₀ ω s₁ -
      nacflScaledProcess N h d_dur sel β x₀ ω s₂) ≤ 2 * K * (|s₁ - s₂| + β) := by
  have hK0 : 0 ≤ K := (pairNorm_nonneg x₀).trans hx₀
  rw [nacflScaledProcess_apply, nacflScaledProcess_apply]
  have h1_lo : s₁ / β - 1 < (⌊s₁ / β⌋₊ : ℝ) := Nat.sub_one_lt_floor (s₁ / β)
  have h1_hi : (⌊s₁ / β⌋₊ : ℝ) ≤ s₁ / β := Nat.floor_le (div_nonneg hs₁ hβ.1.le)
  have h2_lo : s₂ / β - 1 < (⌊s₂ / β⌋₊ : ℝ) := Nat.sub_one_lt_floor (s₂ / β)
  have h2_hi : (⌊s₂ / β⌋₊ : ℝ) ≤ s₂ / β := Nat.floor_le (div_nonneg hs₂ hβ.1.le)
  have habs : |(⌊s₁ / β⌋₊ : ℝ) - (⌊s₂ / β⌋₊ : ℝ)| ≤ |s₁ - s₂| / β + 1 := by
    rw [abs_le]
    have hd1 : (s₁ - s₂) / β ≤ |s₁ - s₂| / β :=
      div_le_div_of_nonneg_right (le_abs_self _) hβ.1.le
    have hd2 : (s₂ - s₁) / β ≤ |s₁ - s₂| / β :=
      abs_sub_comm s₂ s₁ ▸ div_le_div_of_nonneg_right (le_abs_self _) hβ.1.le
    have hs12 : s₁ / β - s₂ / β = (s₁ - s₂) / β := (sub_div s₁ s₂ β).symm
    have hs21 : s₂ / β - s₁ / β = (s₂ - s₁) / β := (sub_div s₂ s₁ β).symm
    exact ⟨by linarith, by linarith⟩
  have h2βK : 0 ≤ 2 * β * K := mul_nonneg (mul_nonneg (by norm_num) hβ.1.le) hK0
  calc pairNorm (nacflIterFixed N h d_dur sel β x₀ ω ⌊s₁ / β⌋₊ -
      nacflIterFixed N h d_dur sel β x₀ ω ⌊s₂ / β⌋₊)
      ≤ 2 * β * K * |(⌊s₁ / β⌋₊ : ℝ) - (⌊s₂ / β⌋₊ : ℝ)| :=
        pairNorm_nacflIterFixed_dist_le hsel ⟨hβ.1.le, hβ.2.le⟩ hx₀ hK ω _ _
    _ ≤ 2 * β * K * (|s₁ - s₂| / β + 1) := mul_le_mul_of_nonneg_left habs h2βK
    _ = 2 * K * (|s₁ - s₂| + β) := by field_simp [hβ.1.ne']

/-- Asymptotic Lipschitz bound (`main.tex` L1236–1238): along any sequence `β_k ∈ (0, 1)` with
`β_k → 0`, `limsup_{k → ∞} pairNorm (x_{β_k}(s₁) - x_{β_k}(s₂)) ≤ 2 * K * |s₁ - s₂|`. -/
theorem limsup_pairNorm_nacflScaledProcess_sub_le {C : Type*} {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : ∀ est c, sel est c ∈ CompVecSet m q_max)
    {K : ℝ} (hK : ∀ q ∈ CompVecSet m q_max, ∀ c : C, pairNorm (N (vecMap h q), d_dur q c) ≤ K)
    {β : ℕ → ℝ} (hβ_mem : ∀ k, β k ∈ Set.Ioo (0 : ℝ) 1) (hβ_lim : Tendsto β atTop (𝓝 0))
    {y : ℕ → ℝ × ℝ} (hy : ∀ k, pairNorm (y k) ≤ K) (ω : ℕ → ℕ → C)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    Filter.limsup (fun k ↦ pairNorm (nacflScaledProcess N h d_dur sel (β k) (y k) (ω k) s₁ -
      nacflScaledProcess N h d_dur sel (β k) (y k) (ω k) s₂)) atTop ≤
      2 * K * |s₁ - s₂| := by
  set g : ℕ → ℝ := fun k ↦ pairNorm (nacflScaledProcess N h d_dur sel (β k) (y k) (ω k) s₁ -
    nacflScaledProcess N h d_dur sel (β k) (y k) (ω k) s₂)
  set u : ℕ → ℝ := fun k ↦ 2 * K * (|s₁ - s₂| + β k)
  have hle : ∀ k, g k ≤ u k := fun k ↦
    pairNorm_nacflScaledProcess_sub_le hsel (hβ_mem k) (hy k) hK (ω k) hs₁ hs₂
  have hu_lim : Tendsto u atTop (𝓝 (2 * K * |s₁ - s₂|)) := by
    simpa [u] using tendsto_const_nhds.mul (tendsto_const_nhds.add hβ_lim)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop g :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun _ ↦
      pairNorm_nonneg _)
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hle) hcobdd
    hu_lim.isBoundedUnder_le).trans_eq hu_lim.limsup_eq

end BoxInvarianceAndScaledBounds

end Papers.arxiv_2301_04430
