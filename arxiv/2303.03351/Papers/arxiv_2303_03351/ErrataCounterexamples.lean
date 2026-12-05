module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Nikitina, Sergejs Rogovs,
   Matthias Gerdts, "Piecewise linear value function approximations in nonlinear dynamic
   scheduling problems with VTOLs", arXiv:2303.03351, https://arxiv.org/abs/2303.03351. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03351.ForwardTrajectory

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2303.03351`)

Formal disproofs on genuine, well-posed and globally partitioned `VTOLFleet 2 1 1` configurations
backing every item documented in `README.md#formalization-notes` under standard Lean axioms:

1. **Time-omitted static Eikonal equation (`errata1_evolutionaryEikonal_counterexample`,
   `manuscript.tex:380-385`)**: constructs a well-posed 2D `VTOLFleet 2 1 1` (`tStar = 4`) with a
   vanishing annular shell obstacle `{ y | 3 / 2 < ‖y‖ < 5 / 2 }` before `t = 2`, proving directly
   on `vtolValueFun fleet` that `vtolValueFun fleet 0 x₀ = 7 / 2 ≠ 2 = vtolValueFun fleet 4 x₀`,
   `vtolValueFun fleet t x = 7 / 2 - t` on `(-1 / 4, 1 / 4) × B(x₀, 1 / 4)`, and at `(0, x₀)` with
   `x₀ ∈ fleet.freeSpace 0`, `∂_t V_h(0, x₀) = -1 ≠ 0`, `∇_x V_h(0, x₀) = 0`,
   `-∂_t V_h(0, x₀) + ‖∇_x V_h(0, x₀)‖ = 1`, and `‖∇_x V_h(0, x₀)‖ = 0 ≠ 1`.
2. **Unclamped Kružkov iteration leakage and target collapse
   (`errata2_unclampedKruzhkov_counterexample`, `manuscript.tex:446-456`)**: constructs a
   well-posed 2D `VTOLFleet 2 1 1` (`target = B̄(0, 1/4)`, obstacle `B((-1, 0), 1/4)`) where one
   unclamped step `vtolUnclampedKruzhkovStep` from `vtolKruzhkovInit` leaks positive value `1 > 0`
   onto obstacle point `(-1, 0)` and collapses target point `(0, 0)` from `1` to `0`, whereas
   clamped `vtolKruzhkovStepFun` and `vtolKruzhkovVal` maintain `0` and `1`.
3. **Periodic off-by-one wraparound (`errata3_periodicIndex_counterexample`,
   `manuscript.tex:466-471`)**: constructs a `2`-periodic 2D `VTOLFleet 2 1 1` (`T = 2, h = 1,
   K = 2`) where the paper's `k = 0..K` wrap (`t₂ ↦ t₀`, period `K + 1 = 3`) assigns
   `≤ Real.exp (-3) < Real.exp (-2) = vtolKruzhkovVal` at `(2, (9/4, 0))`, whereas the `Fin K`
   (`K * h = T`) reduction `vtolKruzhkovPeriodicVal` recovers exact `Real.exp (-2)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_03351`:

- `vtolUnclampedKruzhkovStep`, `vtolUnclampedKruzhkovStep_def`,
  `vtolUnclampedKruzhkovStep_apply`
- `errata1_evolutionaryEikonal_counterexample`
- `errata2_unclampedKruzhkov_counterexample`
- `errata3_periodicIndex_counterexample`

## Source correspondence

In `manuscript.tex`:
- `\label{eq:Eikonal}` (`manuscript.tex:380-385`): `errata1_evolutionaryEikonal_counterexample`.
- Unclamped Kružkov step (`manuscript.tex:446-456`): `vtolUnclampedKruzhkovStep`,
  `errata2_unclampedKruzhkov_counterexample`.
- Case 1 periodic loop `k = 0..K` (`manuscript.tex:466-471`):
  `errata3_periodicIndex_counterexample`.

## Formalization Notes

All three theorems in this file directly refute the naive formulations in `manuscript.tex` while
confirming the repaired formulations used in `VTOLProblem.lean` and `KruzhkovSolver.lean`.
-/

public section

namespace Papers.arxiv_2303_03351

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Shared radial-bounce trajectory and unit-speed Lipschitz helpers -/

private lemma intervalIntegral_const_of_eqOn_uIoo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b) {c : E}
    (h : EqOn u (fun _ ↦ c) (uIoo a b)) :
    IntervalIntegrable u volume a b ∧ ∫ s in a..b, u s = (b - a) • c := by
  have hae : ∀ᵐ s ∂volume.restrict (uIoc a b), u s = c := by
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ h (by rwa [uIoo_of_le hab])
  refine ⟨intervalIntegrable_const.congr_uIoo h.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae),
    intervalIntegral.integral_const]

private noncomputable def radialBouncePath {n_x : ℕ} (ex : EuclideanSpace ℝ (Fin n_x))
    (t₀ s₂ r₀ rT s : ℝ) : EuclideanSpace ℝ (Fin n_x) :=
  max rT (min (r₀ + (s - t₀)) (rT + (s₂ - s))) • ex

private noncomputable def radialBounceCtrl {n_x : ℕ} (ex : EuclideanSpace ℝ (Fin n_x))
    (s₁ s₂ s : ℝ) : EuclideanSpace ℝ (Fin n_x) :=
  if s < s₁ then ex else if s < s₂ then -ex else 0

private lemma radialBouncePath_norm {n_x : ℕ} {ex : EuclideanSpace ℝ (Fin n_x)} (hex : ‖ex‖ = 1)
    {t₀ s₂ r₀ rT : ℝ} (hrT : 0 ≤ rT) (s : ℝ) :
    ‖radialBouncePath ex t₀ s₂ r₀ rT s‖ = max rT (min (r₀ + (s - t₀)) (rT + (s₂ - s))) := by
  dsimp only [radialBouncePath]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrT.trans (le_max_left _ _)), hex, mul_one]

private lemma radialBounce_stateAdmissible {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {ex : EuclideanSpace ℝ (Fin n_x)} (hex : ‖ex‖ = 1) {t₀ s₁ s₂ r₀ rT : ℝ}
    (hr₀ : rT ≤ r₀) (ht₁ : t₀ ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hbal : r₀ + (s₁ - t₀) = rT + (s₂ - s₁))
    (hpart : ∀ s ≥ t₀, fleet.IsPartitionedAt s)
    (hfree : ∀ s, t₀ ≤ s → s < s₂ → radialBouncePath ex t₀ s₂ r₀ rT s ∈ fleet.freeSpace s)
    (htar : rT • ex ∈ fleet.target) :
    IsVTOLStateAdmissible fleet t₀ (r₀ • ex)
      (radialBouncePath ex t₀ s₂ r₀ rT) (radialBounceCtrl ex s₁ s₂) ∧
    vtolPathLength fleet (radialBouncePath ex t₀ s₂ r₀ rT) t₀ = s₂ - t₀ := by
  let y := radialBouncePath ex t₀ s₂ r₀ rT
  let u := radialBounceCtrl ex s₁ s₂
  have hy_tar : ∀ s, s₂ ≤ s → y s = rT • ex := fun s hs ↦ by
    dsimp only [y, radialBouncePath]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  have hcost_eq : EqOn (fun s ↦ Set.indicator (fleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (y s))
      (Set.indicator (Ioo t₀ s₂) (fun _ ↦ (1 : ℝ))) (Ioi t₀) := fun s hs ↦ by
    rw [mem_Ioi] at hs
    dsimp only
    rcases lt_or_ge s s₂ with hlt | hge
    · rw [Set.indicator_of_mem (hfree s hs.le hlt),
        Set.indicator_of_mem (⟨hs, hlt⟩ : s ∈ Ioo t₀ s₂)]
    · have hyt : y s ∈ fleet.target := hy_tar s hge ▸ htar
      rw [Set.indicator_of_notMem ((hpart s hs.le).not_mem_freeSpace_of_mem_target hyt),
        Set.indicator_of_notMem (fun hm : s ∈ Ioo t₀ s₂ ↦ not_lt_of_ge hge hm.2)]
  have hex_sph : ex ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 :=
    mem_sphere_zero_iff_norm.mpr hex
  have hneg_sph : -ex ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n_x)) 1 :=
    mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hex])
  have hadm : IsVTOLStateAdmissible fleet t₀ (r₀ • ex) y u := by
    rw [isVTOLStateAdmissible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [y, radialBouncePath]
      rw [sub_self, add_zero, min_eq_left (by linarith), max_eq_right hr₀]
    · exact ((continuous_const.max ((continuous_const.add
        (continuous_id.sub continuous_const)).min
        (continuous_const.add (continuous_const.sub continuous_id)))).smul
        continuous_const).continuousOn
    · intro s hs
      rcases lt_or_ge s s₂ with hlt | hge
      · exact Or.inl (hfree s hs hlt)
      · exact Or.inr (hy_tar s hge ▸ htar)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      by_cases hs₂ : s < s₂
      · rw [vtolControlSet_of_mem_freeSpace (hfree s hs hs₂)]
        dsimp only [u, radialBounceCtrl]
        by_cases hs₁ : s < s₁
        · rw [ite_eq_left hs₁]; exact hex_sph
        · rw [ite_eq_right hs₁, ite_eq_left hs₂]; exact hneg_sph
      · have hyt : y s ∈ fleet.target := hy_tar s (not_lt.mp hs₂) ▸ htar
        rw [vtolControlSet_of_mem_target_of_partitioned (hpart s hs) hyt, mem_singleton_iff]
        dsimp only [u, radialBounceCtrl]
        rw [ite_eq_right (not_lt.mpr (hs₁₂.trans (not_lt.mp hs₂))), ite_eq_right hs₂]
    · intro s hs
      rcases le_or_gt s s₁ with hs₁ | hs₁
      · obtain ⟨hi, hint⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) hs (c := ex)
          fun r hr ↦ by
            rw [uIoo_of_le hs] at hr; dsimp only [u, radialBounceCtrl]
            exact ite_eq_left (hr.2.trans_le hs₁)
        refine ⟨hi, ?_⟩
        rw [hint, ← add_smul]
        dsimp only [y, radialBouncePath]
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rcases le_or_gt s s₂ with hs₂ | hs₂
        · obtain ⟨hi1, hint1⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) ht₁ (c := ex)
            fun r hr ↦ by
              rw [uIoo_of_le ht₁] at hr; dsimp only [u, radialBounceCtrl]; exact ite_eq_left hr.2
          obtain ⟨hi2, hint2⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) hs₁.le (c := -ex)
            fun r hr ↦ by
              rw [uIoo_of_le hs₁.le] at hr; dsimp only [u, radialBounceCtrl]
              rw [ite_eq_right (not_lt.mpr hr.1.le), ite_eq_left (hr.2.trans_le hs₂)]
          refine ⟨hi1.trans hi2, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, smul_neg,
            ← add_assoc, ← add_smul, ← sub_eq_add_neg, ← sub_smul]
          dsimp only [y, radialBouncePath]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          exact congrArg (· • ex) (by linarith)
        · obtain ⟨hi1, hint1⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) ht₁ (c := ex)
            fun r hr ↦ by
              rw [uIoo_of_le ht₁] at hr; dsimp only [u, radialBounceCtrl]; exact ite_eq_left hr.2
          obtain ⟨hi2, hint2⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) hs₁₂ (c := -ex)
            fun r hr ↦ by
              rw [uIoo_of_le hs₁₂] at hr; dsimp only [u, radialBounceCtrl]
              rw [ite_eq_right (not_lt.mpr hr.1.le), ite_eq_left hr.2]
          obtain ⟨hi3, hint3⟩ := intervalIntegral_const_of_eqOn_uIoo (u := u) hs₂.le
            (c := (0 : EuclideanSpace ℝ (Fin n_x))) fun r hr ↦ by
              rw [uIoo_of_le hs₂.le] at hr; dsimp only [u, radialBounceCtrl]
              rw [ite_eq_right (not_lt.mpr (hs₁₂.trans hr.1.le)),
                ite_eq_right (not_lt.mpr hr.1.le)]
          refine ⟨(hi1.trans hi2).trans hi3, ?_⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
            ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint1, hint2, hint3,
            smul_zero, add_zero, smul_neg, ← add_assoc, ← add_smul, ← sub_eq_add_neg, ← sub_smul,
            hy_tar s hs₂.le]
          exact congrArg (· • ex) (by linarith)
    · have hi : IntegrableOn (Set.indicator (Ioo t₀ s₂) (fun _ : ℝ ↦ (1 : ℝ))) (Ioi t₀) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
        exact integrableOn_const (C := (1 : ℝ)) (hs := by
          rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
          exact measure_Ioo_lt_top.ne)
      exact hi.congr_fun hcost_eq.symm measurableSet_Ioi
  refine ⟨hadm, ?_⟩
  rw [vtolPathLength_apply, setIntegral_congr_fun measurableSet_Ioi hcost_eq,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (ht₁.trans hs₁₂)]

private lemma norm_sub_le_of_stateAdmissible {n_x N P : ℕ} {fleet : VTOLFleet n_x N P} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {y u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hadm : IsVTOLStateAdmissible fleet t₀ x₀ y u) {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    ‖y b - y a‖ ≤ b - a := by
  obtain ⟨hi_b, hba⟩ := hadm.2.2.2.2.1 b (ha.trans hab)
  obtain ⟨hi_a, haa⟩ := hadm.2.2.2.2.1 a ha
  have hdiff : y b - y a = ∫ s in a..b, u s := by
    rw [hba, haa, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hi_b hi_a]
  have hae_u : ∀ᵐ s ∂volume, s ∈ uIoc a b → ‖u s‖ ≤ (1 : ℝ) := by
    have hsub : uIoc a b ⊆ Ici t₀ := by rw [uIoc_of_le hab]; exact fun _ hs ↦ ha.trans hs.1.le
    rw [← ae_restrict_iff' measurableSet_uIoc]
    exact (ae_restrict_of_ae_restrict_of_subset hsub hadm.2.2.2.1).mono
      fun _ hs ↦ (mem_vtolControlSet_imp hs).2
  rw [hdiff]
  calc ‖∫ s in a..b, u s‖ ≤ 1 * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_u
    _ = b - a := by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)]

private lemma vtolPathLength_ge_of_freeSpace_Ioo {n_x N P : ℕ} {fleet : VTOLFleet n_x N P}
    {t₀ T : ℝ} (hT : t₀ ≤ T) {x₀ : EuclideanSpace ℝ (Fin n_x)}
    {y u : ℝ → EuclideanSpace ℝ (Fin n_x)} (hadm : IsVTOLStateAdmissible fleet t₀ x₀ y u)
    (hfree : ∀ s ∈ Ioo t₀ T, y s ∈ fleet.freeSpace s) :
    T - t₀ ≤ vtolPathLength fleet y t₀ := by
  have hcon : EqOn (fun _ ↦ (1 : ℝ))
      (fun s ↦ Set.indicator (fleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (y s)) (Ioo t₀ T) :=
    fun s hs ↦ (Set.indicator_of_mem (hfree s hs) (fun _ ↦ (1 : ℝ))).symm
  have h1eq : T - t₀ = ∫ s in Ioo t₀ T,
      Set.indicator (fleet.freeSpace s) (fun _ ↦ (1 : ℝ)) (y s) := by
    rw [← setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le hT]
  rw [vtolPathLength_apply, h1eq]
  exact setIntegral_mono_set hadm.2.2.2.2.2
    (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    Ioo_subset_Ioi_self.eventuallySubset

/-! ### Erratum 1: time-dependent Eikonal PDE and time argument omission -/

section Erratum1

private def err1Annulus : Set (EuclideanSpace ℝ (Fin 2)) :=
  { y | 3 / 2 < ‖y‖ ∧ ‖y‖ < 5 / 2 }

private noncomputable def err1Fleet : VTOLFleet 2 1 1 where
  target := Metric.closedBall 0 1
  obstacle _ t := if t < 2 then err1Annulus else ∅
  freeSpace t :=
    Metric.closedBall 0 10 \ (Metric.closedBall 0 1 ∪ if t < 2 then err1Annulus else ∅)
  ambient _ := Metric.closedBall 0 10
  initPos _ := WithLp.toLp 2 ![3, 0]
  velocity := 1
  tMin _ := 0
  tMax _ := 6
  alpha := 1
  bigM := 20
  tStar := 4

private lemma err1Obs_disjoint_target (t : ℝ) :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (if t < 2 then err1Annulus else ∅) := by
  rw [Set.disjoint_left]
  intro y hyT hyO
  rw [Metric.mem_closedBall, dist_zero_right] at hyT
  split_ifs at hyO with ht
  · linarith [hyO.1]
  · exact hyO

private lemma err1Obs_subset_ambient (t : ℝ) :
    (if t < 2 then err1Annulus else ∅) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 := by
  intro y hy
  split_ifs at hy with ht
  · rw [Metric.mem_closedBall, dist_zero_right]; linarith [hy.2]
  · exact False.elim hy

private lemma err1Fleet_isPartitionedAt (t : ℝ) : err1Fleet.IsPartitionedAt t := by
  rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
  have hobs : (⋃ p : Fin 1, err1Fleet.obstacle p t) = if t < 2 then err1Annulus else ∅ := by
    ext y; simp [err1Fleet]
  rw [hobs]
  refine ⟨?_, err1Obs_disjoint_target t,
    Set.disjoint_left.mpr fun _ hyT hyS ↦ hyS.2 (Or.inl hyT),
    Set.disjoint_left.mpr fun _ hyO hyS ↦ hyS.2 (Or.inr hyO)⟩
  ext y
  change y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ↔ _
  refine ⟨fun hy ↦ ?_, ?_⟩
  · by_cases hyTO : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        (if t < 2 then err1Annulus else ∅)
    · exact Or.inl hyTO
    · exact Or.inr ⟨hy, hyTO⟩
  · rintro ((hyT | hyO) | ⟨hy, _⟩)
    · exact (Metric.mem_closedBall.mp hyT).trans (by norm_num)
    · exact err1Obs_subset_ambient t hyO
    · exact hy

private lemma err1Fleet_isStaticAfterTStar : err1Fleet.IsStaticAfterTStar := by
  rw [VTOLFleet.isStaticAfterTStar_iff]
  have hnot4 : ¬ ((4 : ℝ) < 2) := by norm_num
  refine ⟨fun _ t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnot : ¬ (t < 2) := by dsimp [err1Fleet] at ht; linarith
    dsimp only [err1Fleet]; rw [ite_eq_right hnot, ite_eq_right hnot4]
  · have hnot : ¬ (t < 2) := by dsimp [err1Fleet] at ht; linarith
    dsimp only [err1Fleet]; rw [ite_eq_right hnot, ite_eq_right hnot4]

private lemma err1Fleet_isClosed_safe :
    IsClosed { p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ err1Fleet.freeSpace p.1 ∪ err1Fleet.target } := by
  have heq : { p : ℝ × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ err1Fleet.freeSpace p.1 ∪ err1Fleet.target } =
      { p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 ∈ Metric.closedBall 0 10 } ∩
        { p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 < 2 ∧ 3 / 2 < ‖p.2‖ ∧ ‖p.2‖ < 5 / 2 }ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_union, err1Fleet, Set.mem_sdiff]
    refine ⟨?_, fun ⟨h10, hnot⟩ ↦ ?_⟩
    · rintro (⟨h10, hnot⟩ | h1)
      · refine ⟨h10, fun ⟨hq1, hlo, hhi⟩ ↦ hnot (Or.inr ?_)⟩
        rw [ite_eq_left hq1]; exact ⟨hlo, hhi⟩
      · refine ⟨(Metric.mem_closedBall.mp h1).trans (by norm_num), fun ⟨_, hlo, _⟩ ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right] at h1; linarith
    · by_cases h1 : q.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      · exact Or.inr h1
      · refine Or.inl ⟨h10, fun h ↦ h.elim h1 fun hO ↦ ?_⟩
        by_cases hq1 : q.1 < 2
        · rw [ite_eq_left hq1] at hO; exact hnot ⟨hq1, hO.1, hO.2⟩
        · rw [ite_eq_right hq1] at hO; exact hO
  rw [heq]
  have hop : IsOpen { p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.1 < 2 ∧ 3 / 2 < ‖p.2‖ ∧ ‖p.2‖ < 5 / 2 } :=
    (isOpen_Iio.preimage continuous_fst).inter
      ((isOpen_Ioi.preimage continuous_snd.norm).inter (isOpen_Iio.preimage continuous_snd.norm))
  exact (Metric.isClosed_closedBall.preimage continuous_snd).inter hop.isClosed_compl

private lemma err1_mem_freeSpace_of_norm {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy1 : 1 < ‖y‖) (hy10 : ‖y‖ ≤ 10) (hobs : t < 2 → 5 / 2 ≤ ‖y‖) :
    y ∈ err1Fleet.freeSpace t := by
  refine ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hy10), ?_⟩
  rintro (hT | hO)
  · rw [Metric.mem_closedBall, dist_zero_right] at hT; linarith
  · by_cases ht2 : t < 2
    · rw [ite_eq_left ht2] at hO; linarith [hobs ht2, hO.2]
    · rw [ite_eq_right ht2] at hO; exact hO

private lemma err1Fleet_isWellPosed : err1Fleet.IsWellPosed := by
  rw [VTOLFleet.isWellPosed_iff]
  refine ⟨by norm_num, by simp [err1Fleet], fun _ ↦ by simp [err1Fleet],
    fun t _ ↦ err1Fleet_isPartitionedAt t, fun i t_i ht_i ↦ ?_, err1Fleet_isStaticAfterTStar⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hinit : (3 : ℝ) • e₀ = err1Fleet.initPos i := by
    ext k; fin_cases k <;> simp [e₀, err1Fleet]
  have htar : (1 : ℝ) • e₀ ∈ err1Fleet.target := by
    rw [err1Fleet, Metric.mem_closedBall, dist_zero_right, one_smul, he₀]
  obtain ⟨hadm, _⟩ := radialBounce_stateAdmissible (fleet := err1Fleet) he₀
    (t₀ := t_i) (s₁ := t_i + 2) (s₂ := t_i + 6) (r₀ := 3) (rT := 1)
    (by norm_num) (by linarith) (by linarith) (by ring)
    (fun s _ ↦ err1Fleet_isPartitionedAt s)
    (fun s hs1 hs2 ↦ by
      have hn := radialBouncePath_norm he₀ zero_le_one
        (t₀ := t_i) (s₂ := t_i + 6) (r₀ := 3) s
      have hgt1 : 1 < ‖radialBouncePath e₀ t_i (t_i + 6) 3 1 s‖ := by
        rw [hn]; exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
      have hle10 : ‖radialBouncePath e₀ t_i (t_i + 6) 3 1 s‖ ≤ 10 := by
        rw [hn]; exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
      refine err1_mem_freeSpace_of_norm hgt1 hle10 fun hs_lt2 ↦ ?_
      rw [hn]
      exact le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _))
    htar
  exact ⟨_, _, hinit ▸ hadm⟩

private lemma err1_val_four :
    vtolValueFun err1Fleet 4 (WithLp.toLp 2 ![3, 0]) = 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hx₀_eq : (3 : ℝ) • e₀ = x₀ := by ext k; fin_cases k <;> simp [e₀, x₀]
  have hx₀_norm : ‖x₀‖ = 3 := by rw [← hx₀_eq, norm_smul, Real.norm_eq_abs, he₀]; norm_num
  have htar : (1 : ℝ) • e₀ ∈ err1Fleet.target := by
    rw [err1Fleet, Metric.mem_closedBall, dist_zero_right, one_smul, he₀]
  obtain ⟨hadm4, hlen4⟩ := radialBounce_stateAdmissible (fleet := err1Fleet) he₀
    (t₀ := 4) (s₁ := 4) (s₂ := 6) (r₀ := 3) (rT := 1)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    (fun s _ ↦ err1Fleet_isPartitionedAt s)
    (fun s hs1 hs2 ↦ by
      have hn := radialBouncePath_norm he₀ zero_le_one (t₀ := 4) (s₂ := 6) (r₀ := 3) s
      refine err1_mem_freeSpace_of_norm ?_ ?_ fun hs_lt2 ↦ absurd hs_lt2 (by linarith)
      · rw [hn]; exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
      · rw [hn]; exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith)))
    htar
  have hadm4' : IsVTOLStateAdmissible err1Fleet 4 x₀
      (radialBouncePath e₀ 4 6 3 1) (radialBounceCtrl e₀ 4 6) := hx₀_eq ▸ hadm4
  refine le_antisymm ((vtolValueFun_le_of_stateAdmissible hadm4').trans_eq (by linarith)) ?_
  rw [vtolValueFun_eq_sInf_stateAdmissible err1Fleet err1Fleet_isClosed_safe 4 x₀]
  refine le_csInf ⟨_, _, _, hadm4', rfl⟩ ?_
  rintro _ ⟨y, u, hadm, rfl⟩
  have hge := vtolPathLength_ge_of_freeSpace_Ioo (by norm_num : (4 : ℝ) ≤ 6) hadm fun s hs ↦ by
    have hnd : ‖y s - x₀‖ ≤ s - 4 := by
      simpa only [hadm.1] using norm_sub_le_of_stateAdmissible hadm le_rfl hs.1.le
    have htri : ‖x₀‖ ≤ ‖x₀ - y s‖ + ‖y s‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x₀ - y s) (y s)
    rw [hx₀_norm, norm_sub_rev] at htri
    refine (hadm.2.2.1 s hs.1.le).resolve_right fun hT ↦ ?_
    rw [err1Fleet, Metric.mem_closedBall, dist_zero_right] at hT
    linarith [hs.2]
  linarith

private lemma err1_val_local_eq {t : ℝ} (ht : t ∈ Ioo (-1 / 4 : ℝ) (1 / 4))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (WithLp.toLp 2 ![3, 0]) (1 / 4)) :
    x ∈ err1Fleet.freeSpace t ∧
      (∃ y u, IsVTOLStateAdmissible err1Fleet t x y u) ∧
      vtolValueFun err1Fleet t x = 7 / 2 - t := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  have hx₀_norm : ‖x₀‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x₀, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hdist : ‖x - x₀‖ < 1 / 4 := by simpa only [Metric.mem_ball, dist_eq_norm, x₀] using hx
  have hx_lo : 11 / 4 < ‖x‖ := by
    have htri : ‖x₀‖ ≤ ‖x₀ - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x₀ - x) x
    rw [hx₀_norm, norm_sub_rev] at htri; linarith
  have hx_hi : ‖x‖ < 13 / 4 := by
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
    rw [hx₀_norm] at htri; linarith
  have hx_free : x ∈ err1Fleet.freeSpace t :=
    err1_mem_freeSpace_of_norm (by linarith) (by linarith) fun _ ↦ by linarith
  have hx_pos : 0 < ‖x‖ := by linarith
  let ex : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
  have hex : ‖ex‖ = 1 := by
    dsimp only [ex]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
      inv_mul_cancel₀ hx_pos.ne']
  have hrx : ‖x‖ • ex = x := by
    dsimp only [ex]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have htar : (1 : ℝ) • ex ∈ err1Fleet.target := by
    rw [err1Fleet, Metric.mem_closedBall, dist_zero_right, one_smul, hex]
  set s₁ : ℝ := (9 / 2 + t - ‖x‖) / 2 with hs₁_def
  obtain ⟨hadm_b, hlen_b⟩ := radialBounce_stateAdmissible (fleet := err1Fleet) hex
    (t₀ := t) (s₁ := s₁) (s₂ := 7 / 2) (r₀ := ‖x‖) (rT := 1)
    (by linarith) (by linarith [ht.2, hs₁_def]) (by linarith [ht.2, hs₁_def])
    (by linarith [hs₁_def]) (fun s _ ↦ err1Fleet_isPartitionedAt s)
    (fun s hs1 hs2 ↦ by
      have hn := radialBouncePath_norm hex zero_le_one (t₀ := t) (s₂ := 7 / 2) (r₀ := ‖x‖) s
      refine err1_mem_freeSpace_of_norm ?_ ?_ fun hs_lt2 ↦ ?_
      · rw [hn]; exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
      · rw [hn]; exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith [ht.1]))
      · rw [hn]; exact le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _))
    htar
  have hadm_x : IsVTOLStateAdmissible err1Fleet t x
      (radialBouncePath ex t (7 / 2) ‖x‖ 1) (radialBounceCtrl ex s₁ (7 / 2)) := by
    convert hadm_b using 2; exact hrx.symm
  refine ⟨hx_free, ⟨_, _, hadm_x⟩, le_antisymm
    ((vtolValueFun_le_of_stateAdmissible hadm_x).trans_eq hlen_b) ?_⟩
  rw [vtolValueFun_eq_sInf_stateAdmissible err1Fleet err1Fleet_isClosed_safe t x]
  refine le_csInf ⟨_, _, _, hadm_x, rfl⟩ ?_
  rintro _ ⟨y, u, hadm, rfl⟩
  have hy_ge52 : ∀ s ∈ Icc t 2, 5 / 2 ≤ ‖y s‖ := fun s hs ↦ by
    by_contra hlt
    push Not at hlt
    set c : ℝ := max 2 ((‖y s‖ + 5 / 2) / 2) with hc_def
    have hc_gt_ys : ‖y s‖ < c := lt_max_of_lt_right (by linarith)
    have hc_lt52 : c < 5 / 2 := max_lt (by norm_num) (by linarith)
    have hc_ge2 : 2 ≤ c := le_max_left _ _
    have hyt_norm : ‖y t‖ = ‖x‖ := by rw [hadm.1]
    have hcont : ContinuousOn (fun r ↦ ‖y r‖) (Icc t s) :=
      continuous_norm.comp_continuousOn (hadm.2.1.mono fun _ hr ↦ hr.1)
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hs.1 hcont
      ⟨hc_gt_ys.le, by linarith [hyt_norm]⟩
    have hr_ne_s : r ≠ s := fun hrs ↦ by subst hrs; linarith
    have hr_lt2 : r < 2 := (lt_of_le_of_ne hr_mem.2 hr_ne_s).trans_le hs.2
    rcases hadm.2.2.1 r hr_mem.1 with hrS | hrT
    · apply hrS.2
      right
      rw [ite_eq_left hr_lt2]
      exact ⟨by linarith, by linarith⟩
    · rw [err1Fleet, Metric.mem_closedBall, dist_zero_right] at hrT
      linarith
  refine vtolPathLength_ge_of_freeSpace_Ioo (by linarith [ht.2]) hadm fun s hs ↦ ?_
  have hgt1 : 1 < ‖y s‖ := by
    rcases le_or_gt s 2 with hs2 | hs2
    · linarith [hy_ge52 s ⟨hs.1.le, hs2⟩]
    · have hy2 : 5 / 2 ≤ ‖y 2‖ := hy_ge52 2 ⟨by linarith [ht.2], le_rfl⟩
      have hnd : ‖y s - y 2‖ ≤ s - 2 :=
        norm_sub_le_of_stateAdmissible hadm (by linarith [ht.2]) hs2.le
      have htri : ‖y 2‖ ≤ ‖y 2 - y s‖ + ‖y s‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y 2 - y s) (y s)
      rw [norm_sub_rev] at htri
      linarith [hs.2]
  refine (hadm.2.2.1 s hs.1.le).resolve_right fun hT ↦ ?_
  rw [err1Fleet, Metric.mem_closedBall, dist_zero_right] at hT; linarith

/-- **Counterexample to Erratum 1**: constructs a well-posed, globally partitioned
`VTOLFleet 2 1 1` (`tStar = 4`, vanishing annular shell obstacle before `t = 2`) where:
1. `vtolValueFun fleet 0 x₀ = 7 / 2` and `vtolValueFun fleet 4 x₀ = 2`, so
   `vtolValueFun fleet 0 x₀ ≠ vtolValueFun fleet 4 x₀` (refuting time-independence of `V_h`);
2. for all `t ∈ Ioo (-1 / 4) (1 / 4)` and `x ∈ Metric.ball x₀ (1 / 4)`,
   `vtolValueFun fleet t x = 7 / 2 - t`;
3. at `(0, x₀)` with `x₀ ∈ fleet.freeSpace 0`, `vtolValueFun fleet` itself has joint `WithLp 2`
   gradient `WithLp.toLp 2 (0, -1)`, time derivative `vt = -1 ≠ 0`, and spatial gradient `gx = 0`
   with `‖gx‖ = 0 ≠ 1`, satisfying the exact evolutionary Eikonal equation `-vt + ‖gx‖ = 1` while
   violating the static Eikonal equation `‖∇_x V_h(0, x₀)‖ = 1`. -/
theorem errata1_evolutionaryEikonal_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let gx : EuclideanSpace ℝ (Fin 2) := 0
    let vt : ℝ := -1
    ∃ fleet : VTOLFleet 2 1 1,
      fleet.IsWellPosed ∧
      (∀ t, fleet.IsPartitionedAt t) ∧
      IsClosed { p : ℝ × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ fleet.freeSpace p.1 ∪ fleet.target } ∧
      x₀ ∈ fleet.freeSpace 0 ∧
      vtolValueFun fleet 0 x₀ = 7 / 2 ∧
      vtolValueFun fleet 4 x₀ = 2 ∧
      vtolValueFun fleet 0 x₀ ≠ vtolValueFun fleet 4 x₀ ∧
      (∀ t ∈ Ioo (-1 / 4 : ℝ) (1 / 4), ∀ x ∈ Metric.ball x₀ (1 / 4),
        vtolValueFun fleet t x = 7 / 2 - t) ∧
      HasGradientAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        vtolValueFun fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1)
        (WithLp.toLp 2 (gx, vt)) (WithLp.toLp 2 (x₀, 0)) ∧
      HasDerivAt (fun t ↦ vtolValueFun fleet t x₀) vt 0 ∧
      HasGradientAt (vtolValueFun fleet 0) gx x₀ ∧
      -vt + ‖gx‖ = 1 ∧
      vt ≠ 0 ∧
      ‖gx‖ ≠ 1 := by
  intro x₀ gx vt
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) := WithLp.toLp 2 (x₀, 0)
  have hp_mem : ∀ p ∈ Metric.ball p₀ (1 / 4),
      (WithLp.ofLp p).2 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧
        (WithLp.ofLp p).1 ∈ Metric.ball x₀ (1 / 4) := fun p hp ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hsub : p - p₀ = WithLp.toLp 2 ((WithLp.ofLp p).1 - x₀, (WithLp.ofLp p).2) := by
      apply WithLp.ofLp_injective; ext <;> simp [p₀]
    have hsq : ‖p - p₀‖ ^ 2 = ‖(WithLp.ofLp p).1 - x₀‖ ^ 2 + (WithLp.ofLp p).2 ^ 2 := by
      rw [hsub, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]; simp [sq]
    have hlt_sq : ‖(WithLp.ofLp p).1 - x₀‖ ^ 2 + (WithLp.ofLp p).2 ^ 2 < (1 / 4) ^ 2 := by
      nlinarith [norm_nonneg (p - p₀)]
    have ht_abs : |(WithLp.ofLp p).2| < 1 / 4 := by
      nlinarith [sq_abs ((WithLp.ofLp p).2), abs_nonneg ((WithLp.ofLp p).2),
        sq_nonneg ‖(WithLp.ofLp p).1 - x₀‖]
    have hx_lt : ‖(WithLp.ofLp p).1 - x₀‖ < 1 / 4 := by
      nlinarith [norm_nonneg ((WithLp.ofLp p).1 - x₀), sq_nonneg ((WithLp.ofLp p).2)]
    exact ⟨⟨by linarith [(abs_lt.mp ht_abs).1], (abs_lt.mp ht_abs).2⟩,
      by rwa [Metric.mem_ball, dist_eq_norm]⟩
  have hball_nhds : Metric.ball p₀ (1 / 4) ∈ 𝓝 p₀ :=
    Metric.ball_mem_nhds p₀ (by norm_num)
  have hfree_nhds : { p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) |
      (WithLp.ofLp p).1 ∈ err1Fleet.freeSpace (WithLp.ofLp p).2 } ∈ 𝓝 p₀ :=
    Filter.mem_of_superset hball_nhds fun p hp ↦
      (err1_val_local_eq (hp_mem p hp).1 (hp_mem p hp).2).1
  have hreach_nhds : ∀ᶠ p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) in 𝓝 p₀,
      ∃ y u, IsVTOLStateAdmissible err1Fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1 y u :=
    Filter.mem_of_superset hball_nhds fun p hp ↦
      (err1_val_local_eq (hp_mem p hp).1 (hp_mem p hp).2).2.1
  have heq_nhds : (fun p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        vtolValueFun err1Fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1) =ᶠ[𝓝 p₀]
      fun p ↦ 7 / 2 - (WithLp.ofLp p).2 :=
    Filter.mem_of_superset hball_nhds fun p hp ↦
      (err1_val_local_eq (hp_mem p hp).1 (hp_mem p hp).2).2.2
  have hgrad_lin : HasGradientAt
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ 7 / 2 - (WithLp.ofLp p).2)
      (WithLp.toLp 2 (gx, vt)) p₀ := by
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
        7 / 2 - (WithLp.ofLp (p₀ + h)).2 - (7 / 2 - (WithLp.ofLp p₀).2) -
          (InnerProductSpace.toDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
            (WithLp.toLp 2 (gx, vt))) h) = fun _ ↦ 0 := by
      ext h
      simp [p₀, gx, vt, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hgrad : HasGradientAt (fun p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      vtolValueFun err1Fleet (WithLp.ofLp p).2 (WithLp.ofLp p).1)
      (WithLp.toLp 2 (gx, vt)) p₀ :=
    hgrad_lin.congr_of_eventuallyEq heq_nhds
  obtain ⟨hgx, hvt, heik⟩ :=
    vtol_evolutionaryEikonal_of_hasGradientAt (by norm_num : 0 < 2) hfree_nhds hreach_nhds hgrad
  have h0_loc := err1_val_local_eq (show (0 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) by norm_num)
    (Metric.mem_ball_self (x := x₀) (by norm_num))
  have hval0 : vtolValueFun err1Fleet 0 x₀ = 7 / 2 := by linarith [h0_loc.2.2]
  have hval4 : vtolValueFun err1Fleet 4 x₀ = 2 := err1_val_four
  refine ⟨err1Fleet, err1Fleet_isWellPosed, err1Fleet_isPartitionedAt, err1Fleet_isClosed_safe,
    h0_loc.1, hval0, hval4, by linarith,
    fun t ht x hx ↦ (err1_val_local_eq ht hx).2.2, hgrad, hvt, hgx, heik,
    by norm_num [vt], by simp [gx]⟩

end Erratum1

/-! ### Erratum 2: unclamped Kružkov iteration boundary leakage and target collapse -/

section Erratum2

/-- Naive unclamped Kružkov Bellman step `sup_{u ∈ U} exp(-c(x, u)) V(k + 1, f(x, u))` applied
uniformly to all grid-state pairs `p = (k, x)` without target or obstacle clamping. -/
noncomputable def vtolUnclampedKruzhkovStep {X U : Type*} (step : X → U → X)
    (cost : X → U → ℝ) (V : ℕ × X → ℝ) (p : ℕ × X) : ℝ :=
  sSup { r | ∃ u : U, r = Real.exp (-cost p.2 u) * V (p.1 + 1, step p.2 u) }

/-- Unapplied definitional unfolding of `vtolUnclampedKruzhkovStep`. -/
theorem vtolUnclampedKruzhkovStep_def {X U : Type*} (step : X → U → X) (cost : X → U → ℝ)
    (V : ℕ × X → ℝ) :
    vtolUnclampedKruzhkovStep step cost V = fun p ↦
      sSup { r | ∃ u : U, r = Real.exp (-cost p.2 u) * V (p.1 + 1, step p.2 u) } := by rfl

/-- Pointwise evaluation of `vtolUnclampedKruzhkovStep`. -/
@[simp, grind =]
lemma vtolUnclampedKruzhkovStep_apply {X U : Type*} (step : X → U → X) (cost : X → U → ℝ)
    (V : ℕ × X → ℝ) (p : ℕ × X) :
    vtolUnclampedKruzhkovStep step cost V p =
      sSup { r | ∃ u : U, r = Real.exp (-cost p.2 u) * V (p.1 + 1, step p.2 u) } := by rfl

private noncomputable def err2Fleet : VTOLFleet 2 1 1 where
  target := Metric.closedBall 0 (1 / 4)
  obstacle _ _ := Metric.ball (WithLp.toLp 2 ![-1, 0]) (1 / 4)
  freeSpace _ := Metric.closedBall 0 5 \
    (Metric.closedBall 0 (1 / 4) ∪ Metric.ball (WithLp.toLp 2 ![-1, 0]) (1 / 4))
  ambient _ := Metric.closedBall 0 5
  initPos _ := WithLp.toLp 2 ![1, 0]
  velocity := 1
  tMin _ := 0
  tMax _ := 4
  alpha := 1
  bigM := 10
  tStar := 4

private lemma err2Fleet_isPartitionedAt (t : ℝ) : err2Fleet.IsPartitionedAt t := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
  have hobs : (⋃ p : Fin 1, err2Fleet.obstacle p t) = Metric.ball c (1 / 4) := by
    ext y; simp [err2Fleet, c]
  rw [hobs]
  have hdisj : Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
      (Metric.ball c (1 / 4)) := by
    rw [Set.disjoint_left]
    intro y hyT hyO
    rw [Metric.mem_closedBall, dist_zero_right] at hyT
    rw [Metric.mem_ball, dist_eq_norm] at hyO
    have h0 : |y 0| ≤ 1 / 4 := (PiLp.norm_apply_le y 0).trans hyT
    have hd0 : |y 0 - (-1)| < 1 / 4 :=
      (PiLp.norm_apply_le (y - c) 0).trans_lt (by simpa [c] using hyO)
    linarith [(abs_lt.mp hd0).2, (abs_le.mp h0).1]
  refine ⟨?_, hdisj, ?_, ?_⟩
  · ext y
    change y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 ↔ _
    constructor
    · intro hy
      by_cases hyTO : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ∪
          Metric.ball c (1 / 4)
      · exact Or.inl hyTO
      · exact Or.inr ⟨hy, hyTO⟩
    · rintro ((hyT | hyO) | ⟨hy, _⟩)
      · exact (Metric.mem_closedBall.mp hyT).trans (by norm_num)
      · rw [Metric.mem_ball, dist_eq_norm] at hyO
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by
          simpa only [sub_add_cancel] using norm_add_le (y - c) c
        have hc : ‖c‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [c]
        linarith
      · exact hy
  · rw [Set.disjoint_left]; intro y hyT hyS; exact hyS.2 (Or.inl hyT)
  · rw [Set.disjoint_left]; intro y hyO hyS; exact hyS.2 (Or.inr hyO)

private lemma err2Fleet_isWellPosed : err2Fleet.IsWellPosed := by
  rw [VTOLFleet.isWellPosed_iff]
  refine ⟨by norm_num, by simp [err2Fleet], fun _ ↦ by simp [err2Fleet],
    fun t _ ↦ err2Fleet_isPartitionedAt t, fun i t_i _ ↦ ?_,
    ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hinit : (1 : ℝ) • e₀ = err2Fleet.initPos i := by
    ext k; fin_cases k <;> simp [e₀, err2Fleet]
  have htar : (1 / 4 : ℝ) • e₀ ∈ err2Fleet.target := by
    rw [err2Fleet, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀]
    norm_num
  obtain ⟨hadm, _⟩ := radialBounce_stateAdmissible (fleet := err2Fleet) he₀
    (t₀ := t_i) (s₁ := t_i) (s₂ := t_i + 3 / 4) (r₀ := 1) (rT := 1 / 4)
    (by norm_num) le_rfl (by linarith) (by ring)
    (fun s _ ↦ err2Fleet_isPartitionedAt s)
    (fun s hs1 hs2 ↦ by
      have hn := radialBouncePath_norm he₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (t₀ := t_i) (s₂ := t_i + 3 / 4) (r₀ := 1) s
      have hgt : 1 / 4 < ‖radialBouncePath e₀ t_i (t_i + 3 / 4) 1 (1 / 4) s‖ := by
        rw [hn]; exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
      have hle : ‖radialBouncePath e₀ t_i (t_i + 3 / 4) 1 (1 / 4) s‖ ≤ 5 := by
        rw [hn]; exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
      refine ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hle), ?_⟩
      rintro (hT | hO)
      · rw [Metric.mem_closedBall, dist_zero_right] at hT; linarith
      · rw [Metric.mem_ball, dist_eq_norm] at hO
        have hc0 : 0 ≤ (radialBouncePath e₀ t_i (t_i + 3 / 4) 1 (1 / 4) s) 0 := by
          dsimp only [radialBouncePath]
          simp only [PiLp.smul_apply, e₀, Matrix.cons_val_zero, smul_eq_mul, mul_one]
          exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 4) (le_max_left _ _)
        have hd0 := (PiLp.norm_apply_le
          (radialBouncePath e₀ t_i (t_i + 3 / 4) 1 (1 / 4) s - WithLp.toLp 2 ![-1, 0]) 0).trans_lt
          hO
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at hd0
        linarith [(abs_lt.mp hd0).2])
    htar
  exact ⟨_, _, hinit ▸ hadm⟩

/-- **Counterexample to Erratum 2**: on a well-posed, globally partitioned `VTOLFleet 2 1 1` with
sub-step target `Ω_T = B̄(0, 1/4)` and obstacle `B((-1, 0), 1/4)`, one unclamped Kružkov iteration
`vtolUnclampedKruzhkovStep` from `vtolKruzhkovInit` leaks positive value `1 > 0` onto obstacle
point `(-1, 0)` and collapses target point `(0, 0)` from `1` to `0`, whereas clamped
`vtolKruzhkovStepFun` and `vtolKruzhkovVal` maintain `0` and `1`. -/
theorem errata2_unclampedKruzhkov_counterexample :
    let yObs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let yT : EuclideanSpace ℝ (Fin 2) := 0
    have h2 : (0 : ℕ) < 2 := by norm_num
    have h1 : (0 : ℝ) < 1 := by norm_num
    ∃ fleet : VTOLFleet 2 1 1,
      fleet.IsWellPosed ∧
      (∀ t, fleet.IsPartitionedAt t) ∧
      yObs ∈ fleet.obstaclesUnion 0 ∧
      yT ∈ fleet.target ∧
      vtolUnclampedKruzhkovStep (vtolEulerStep 1) (vtolDiscreteCost fleet 1 0 0)
        (vtolKruzhkovInit fleet) (0, yObs) = 1 ∧
      vtolUnclampedKruzhkovStep (vtolEulerStep 1) (vtolDiscreteCost fleet 1 0 0)
        (vtolKruzhkovInit fleet) (0, yT) = 0 ∧
      vtolKruzhkovStepFun fleet 1 0 (vtolKruzhkovInit fleet) (0, yObs) = 0 ∧
      vtolKruzhkovStepFun fleet 1 0 (vtolKruzhkovInit fleet) (0, yT) = 1 ∧
      vtolKruzhkovVal h2 fleet h1 0 (0, yObs) = 0 ∧
      vtolKruzhkovVal h2 fleet h1 0 (0, yT) = 1 := by
  intro yObs yT h2 h1
  have hyObs_memO : yObs ∈ err2Fleet.obstaclesUnion 0 := by
    rw [VTOLFleet.obstaclesUnion_apply]
    exact Set.mem_iUnion.mpr ⟨0, by simp [err2Fleet, yObs]⟩
  have hyT_memT : yT ∈ err2Fleet.target := by simp [err2Fleet, yT]
  have hyObs_notT : yObs ∉ err2Fleet.target :=
    Set.disjoint_right.mp (err2Fleet_isPartitionedAt 0).2.1 hyObs_memO
  have hyObs_notS : yObs ∉ err2Fleet.freeSpace (Scheduling.gridTime 0 1 0) :=
    Set.disjoint_left.mp (err2Fleet_isPartitionedAt 0).2.2.2 hyObs_memO
  let uPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  have hstep_obs : vtolEulerStep 1 yObs uPos ∈ err2Fleet.target := by
    rw [err2Fleet, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp [vtolEulerStep_apply, yObs, uPos]
  have huncl_obs :
      vtolUnclampedKruzhkovStep (vtolEulerStep 1) (vtolDiscreteCost err2Fleet 1 0 0)
        (vtolKruzhkovInit err2Fleet) (0, yObs) = 1 := by
    rw [vtolUnclampedKruzhkovStep_apply]
    have hbdd : BddAbove { r | ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        r = Real.exp (-vtolDiscreteCost err2Fleet 1 0 0 yObs u) *
          vtolKruzhkovInit err2Fleet (0 + 1, vtolEulerStep 1 yObs u) } := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u, rfl⟩
      rw [vtolDiscreteCost_of_notMem_freeSpace hyObs_notS, neg_zero, Real.exp_zero, one_mul]
      exact (Dynamics.kruzhkovInit_mem_Icc _ _).2
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, uPos, rfl⟩ ?_
      rintro _ ⟨u, rfl⟩
      rw [vtolDiscreteCost_of_notMem_freeSpace hyObs_notS, neg_zero, Real.exp_zero, one_mul]
      exact (Dynamics.kruzhkovInit_mem_Icc _ _).2
    · refine le_csSup hbdd ⟨uPos, ?_⟩
      rw [vtolDiscreteCost_of_notMem_freeSpace hyObs_notS, neg_zero, Real.exp_zero, one_mul]
      exact (Dynamics.kruzhkovInit_of_mem hstep_obs).symm
  have huncl_T :
      vtolUnclampedKruzhkovStep (vtolEulerStep 1) (vtolDiscreteCost err2Fleet 1 0 0)
        (vtolKruzhkovInit err2Fleet) (0, yT) = 0 := by
    rw [vtolUnclampedKruzhkovStep_apply]
    have hset : { r | ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        r = Real.exp (-vtolDiscreteCost err2Fleet 1 0 0 yT u) *
          vtolKruzhkovInit err2Fleet (0 + 1, vtolEulerStep 1 yT u) } = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hnotT : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          vtolEulerStep 1 yT u ∉ err2Fleet.target := fun u hmem ↦ by
        rw [err2Fleet, Metric.mem_closedBall, dist_zero_right, vtolEulerStep_apply,
          show yT = 0 from rfl, zero_add, one_smul] at hmem
        have hu := mem_sphere_zero_iff_norm.mp u.2
        linarith
      have hinit_notT : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          vtolKruzhkovInit err2Fleet (0 + 1, vtolEulerStep 1 yT u) = 0 := fun u ↦
        Dynamics.kruzhkovInit_of_notMem (hnotT u)
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ by rw [hinit_notT u, mul_zero],
        fun hr ↦ ⟨uPos, by rw [hr, hinit_notT uPos, mul_zero]⟩⟩
    rw [hset, csSup_singleton]
  have hcl_obs : vtolKruzhkovStepFun err2Fleet 1 0 (vtolKruzhkovInit err2Fleet) (0, yObs) = 0 :=
    Dynamics.kruzhkovStepFun_of_notMem hyObs_notT hyObs_notS
  have hcl_T : vtolKruzhkovStepFun err2Fleet 1 0 (vtolKruzhkovInit err2Fleet) (0, yT) = 1 :=
    Dynamics.kruzhkovStepFun_of_mem_target hyT_memT
  have hval_obs : vtolKruzhkovVal h2 err2Fleet h1 0 (0, yObs) = 0 := by
    rw [vtolKruzhkovVal_eq_kruzhkovTransform_reachCost,
      vtolReachCost_of_notMem_safe err2Fleet 1 0 0 (err2Fleet_isPartitionedAt _)
        (Or.inr hyObs_memO), Dynamics.kruzhkovTransform_top]
  have hval_T : vtolKruzhkovVal h2 err2Fleet h1 0 (0, yT) = 1 := by
    rw [vtolKruzhkovVal_eq_kruzhkovTransform_reachCost,
      vtolReachCost_of_mem_target h2 err2Fleet 1 0 0 hyT_memT, Dynamics.kruzhkovTransform_zero]
  exact ⟨err2Fleet, err2Fleet_isWellPosed, err2Fleet_isPartitionedAt, hyObs_memO, hyT_memT,
    huncl_obs, huncl_T, hcl_obs, hcl_T, hval_obs, hval_T⟩

end Erratum2

/-! ### Erratum 3: periodic-index off-by-one wraparound (`k = 0..K` vs `Fin K`) -/

section Erratum3

private noncomputable def err3ObsCenter (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if Int.floor t % 2 = 0 then WithLp.toLp 2 ![3 / 2, 0] else WithLp.toLp 2 ![-5, 0]

private noncomputable def err3Fleet : VTOLFleet 2 1 1 where
  target := Metric.closedBall 0 (1 / 2)
  obstacle _ t := Metric.ball (err3ObsCenter t) (3 / 4)
  freeSpace t := Metric.closedBall 0 10 \
    (Metric.closedBall 0 (1 / 2) ∪ Metric.ball (err3ObsCenter t) (3 / 4))
  ambient _ := Metric.closedBall 0 10
  initPos _ := WithLp.toLp 2 ![9 / 4, 0]
  velocity := 1
  tMin _ := 0
  tMax _ := 4
  alpha := 1
  bigM := 10
  tStar := 4

private lemma err3ObsCenter_norm_bounds (t : ℝ) :
    3 / 2 ≤ ‖err3ObsCenter t‖ ∧ ‖err3ObsCenter t‖ ≤ 5 := by
  dsimp only [err3ObsCenter]
  split_ifs
  · have hn : ‖WithLp.toLp 2 ![3 / 2, (0 : ℝ)]‖ = 3 / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [hn]; constructor <;> norm_num
  · have hn : ‖WithLp.toLp 2 ![-5, (0 : ℝ)]‖ = 5 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hn]; constructor <;> norm_num

private lemma err3Fleet_isPartitionedAt (t : ℝ) : err3Fleet.IsPartitionedAt t := by
  rw [VTOLFleet.isPartitionedAt_iff, VTOLFleet.obstaclesUnion_apply]
  have hobs : (⋃ p : Fin 1, err3Fleet.obstacle p t) = Metric.ball (err3ObsCenter t) (3 / 4) := by
    ext y; simp [err3Fleet]
  rw [hobs]
  obtain ⟨hc_lo, hc_hi⟩ := err3ObsCenter_norm_bounds t
  have hdisj : Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
      (Metric.ball (err3ObsCenter t) (3 / 4)) := by
    rw [Set.disjoint_left]
    intro y hyT hyO
    rw [Metric.mem_closedBall, dist_zero_right] at hyT
    rw [Metric.mem_ball, dist_eq_norm] at hyO
    have htri : ‖err3ObsCenter t‖ ≤ ‖err3ObsCenter t - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (err3ObsCenter t - y) y
    rw [norm_sub_rev] at htri
    linarith
  refine ⟨?_, hdisj, ?_, ?_⟩
  · ext y
    change y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ↔ _
    constructor
    · intro hy
      by_cases hyTO : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∪
          Metric.ball (err3ObsCenter t) (3 / 4)
      · exact Or.inl hyTO
      · exact Or.inr ⟨hy, hyTO⟩
    · rintro ((hyT | hyO) | ⟨hy, _⟩)
      · exact (Metric.mem_closedBall.mp hyT).trans (by norm_num)
      · rw [Metric.mem_ball, dist_eq_norm] at hyO
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖y‖ ≤ ‖y - err3ObsCenter t‖ + ‖err3ObsCenter t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (y - err3ObsCenter t) (err3ObsCenter t)
        linarith
      · exact hy
  · rw [Set.disjoint_left]; intro y hyT hyS; exact hyS.2 (Or.inl hyT)
  · rw [Set.disjoint_left]; intro y hyO hyS; exact hyS.2 (Or.inr hyO)

/-- **Counterexample to Erratum 3**: on a `2`-periodic `VTOLFleet 2 1 1` (`T = 2, h = 1, K = 2`),
the paper's `k = 0..K` wrap (`t₂ ↦ t₀`, period `K + 1 = 3`) yields
`≤ Real.exp (-3) < Real.exp (-2)` at `(2, (9/4, 0))`, whereas the `Fin K` (`K * h = T`) reduction
`vtolKruzhkovPeriodicVal` matches `vtolKruzhkovVal = Real.exp (-2)`. -/
theorem errata3_periodicIndex_counterexample :
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 4, 0]
    have h2 : (0 : ℕ) < 2 := by norm_num
    have hK2 : (0 : ℕ) < 2 := by norm_num
    have hK3 : (0 : ℕ) < 3 := by norm_num
    have h1 : (0 : ℝ) < 1 := by norm_num
    ∃ fleet : VTOLFleet 2 1 1,
      fleet.IsPeriodic 2 ∧
      (∀ t, fleet.IsPartitionedAt t) ∧
      vtolKruzhkovVal h2 fleet h1 0 (2, y₀) = Real.exp (-2) ∧
      vtolKruzhkovPeriodicVal h2 hK2 fleet h1 0 (⟨2 % 2, Nat.mod_lt 2 hK2⟩, y₀) =
        vtolKruzhkovVal h2 fleet h1 0 (0, y₀) ∧
      vtolKruzhkovPeriodicVal h2 hK3 fleet h1 0 (⟨2, by decide⟩, y₀) ≤ Real.exp (-3) ∧
      vtolKruzhkovPeriodicVal h2 hK3 fleet h1 0 (⟨2, by decide⟩, y₀) ≠
        vtolKruzhkovVal h2 fleet h1 0 (2, y₀) := by
  intro y₀ h2 hK2 hK3 h1
  have hper : err3Fleet.IsPeriodic 2 := by
    have hfl : ∀ t : ℝ, Int.floor (t + 2) % 2 = Int.floor t % 2 := fun t ↦ by
      rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]; omega
    exact ⟨fun _ t ↦ by simp only [err3Fleet, err3ObsCenter, hfl t],
      fun t ↦ by simp only [err3Fleet, err3ObsCenter, hfl t]⟩
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 4, 0]
  let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  let uNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![-1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  have hy₀_norm : ‖y₀‖ = 9 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [y₀, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  have hy₁_norm : ‖y₁‖ = 5 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [y₁, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hy₀_free2 : y₀ ∈ err3Fleet.freeSpace (Scheduling.gridTime 0 1 2) := by
    have hfl : Int.floor (Scheduling.gridTime 0 1 2) % 2 = 0 := by
      rw [show Scheduling.gridTime 0 1 2 = ((2 : ℤ) : ℝ) by
        simp [Scheduling.gridTime_def], Int.floor_intCast]; decide
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hy₀_norm]; norm_num, ?_⟩
    rintro (hT | hO)
    · rw [Metric.mem_closedBall, dist_zero_right, hy₀_norm] at hT; norm_num at hT
    · simp only [err3ObsCenter, hfl, ↓reduceIte, Metric.mem_ball, dist_eq_norm] at hO
      have hn : ‖y₀ - WithLp.toLp 2 ![3 / 2, (0 : ℝ)]‖ = 3 / 4 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
          Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
        simp [y₀]; norm_num
      linarith
  have hy₁_free3 : y₁ ∈ err3Fleet.freeSpace (Scheduling.gridTime 0 1 3) := by
    have hfl : Int.floor (Scheduling.gridTime 0 1 3) % 2 ≠ 0 := by
      rw [show Scheduling.gridTime 0 1 3 = ((3 : ℤ) : ℝ) by
        simp [Scheduling.gridTime_def], Int.floor_intCast]; decide
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hy₁_norm]; norm_num, ?_⟩
    rintro (hT | hO)
    · rw [Metric.mem_closedBall, dist_zero_right, hy₁_norm] at hT; norm_num at hT
    · simp only [err3ObsCenter, hfl, ↓reduceIte, Metric.mem_ball, dist_eq_norm] at hO
      have hn : ‖y₁ - WithLp.toLp 2 ![-5, (0 : ℝ)]‖ = 25 / 4 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
          Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
        simp [y₁]; norm_num
      linarith
  have hy₂_tar : y₂ ∈ err3Fleet.target := by
    rw [err3Fleet, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [y₂]; norm_num
  have hreach2 : Dynamics.IsReachInSteps (vtolEulerStep 1) err3Fleet.target
      (fun j ↦ err3Fleet.freeSpace (Scheduling.gridTime 0 1 j)) 2 y₀ (fun _ ↦ uNeg) 2 := by
    rw [Dynamics.isReachInSteps_succ_iff, Dynamics.isReachInSteps_succ_iff,
      Dynamics.isReachInSteps_zero_iff]
    have hs1 : vtolEulerStep 1 y₀ uNeg = y₁ := by
      ext j; fin_cases j <;> simp [vtolEulerStep_apply, y₀, y₁, uNeg]; norm_num
    have hs2 : vtolEulerStep 1 y₁ uNeg = y₂ := by
      ext j; fin_cases j <;> simp [vtolEulerStep_apply, y₁, y₂, uNeg]; norm_num
    rw [hs1, hs2]
    exact ⟨hy₀_free2, hy₁_free3, hy₂_tar⟩
  have hcost2 : vtolReachCost err3Fleet 1 0 2 y₀ = 2 := by
    refine le_antisymm ((Dynamics.reachCost_le hreach2).trans_eq (by simp)) ?_
    rw [vtolReachCost_apply, Dynamics.reachCost_def]
    refine le_iInf fun u ↦ le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    cases m with
    | zero =>
      rw [Dynamics.isReachInSteps_zero_iff, err3Fleet, Metric.mem_closedBall,
        dist_zero_right, hy₀_norm] at hm
      norm_num at hm
    | succ m' =>
      cases m' with
      | zero =>
        rw [Dynamics.isReachInSteps_succ_iff, Dynamics.isReachInSteps_zero_iff] at hm
        have h1tar := hm.2
        rw [err3Fleet, Metric.mem_closedBall, dist_zero_right, vtolEulerStep_apply, one_smul]
          at h1tar
        have hu1 : ‖(u 0).1‖ = 1 := mem_sphere_zero_iff_norm.mp (u 0).2
        have htri : ‖y₀‖ ≤ ‖y₀ + (u 0).1‖ + ‖(u 0).1‖ := by
          simpa only [add_neg_cancel_right, norm_neg] using norm_add_le (y₀ + (u 0).1) (-(u 0).1)
        rw [hy₀_norm, hu1] at htri
        linarith
      | succ m'' =>
        have h2le : (2 : ℝ≥0∞) ≤ ((m'' + 1 + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega : 2 ≤ m'' + 1 + 1)
        simpa only [ENNReal.ofReal_one, mul_one] using h2le
  have hval_exact : vtolKruzhkovVal h2 err3Fleet h1 0 (2, y₀) = Real.exp (-2) := by
    rw [vtolKruzhkovVal_eq_kruzhkovTransform_reachCost, hcost2,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      Dynamics.kruzhkovTransform_ofReal (by norm_num)]
  have hper_exact :
      vtolKruzhkovPeriodicVal h2 hK2 err3Fleet h1 0 (⟨2 % 2, Nat.mod_lt 2 hK2⟩, y₀) =
        vtolKruzhkovVal h2 err3Fleet h1 0 (0, y₀) := by
    simpa only [Fin.val_mk] using
      vtolKruzhkovPeriodicVal_eq_kruzhkovVal h2 hK2 hper (by norm_num : (2 : ℝ) * 1 = 2) h1 0
        ⟨2 % 2, Nat.mod_lt 2 hK2⟩ y₀
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := nonempty_vtolUnitSphere h2
  set V3 := vtolKruzhkovPeriodicVal h2 hK3 err3Fleet h1 0
  have hV3_fp : Dynamics.kruzhkovPeriodicStepOp hK3 (vtolEulerStep 1) err3Fleet.target
      (fun k ↦ err3Fleet.freeSpace (Scheduling.gridTime 0 1 k)) 1 V3 = V3 :=
    Dynamics.kruzhkovPeriodicVal_isFixedPt hK3 (vtolEulerStep 1) err3Fleet.target
      (fun k ↦ err3Fleet.freeSpace (Scheduling.gridTime 0 1 k)) h1
  have hV3_le_one : ∀ q, V3 q ≤ 1 := by
    have hnorm1 : ‖V3‖ ≤ 1 := by
      have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have he0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      have hbd_all : ‖V3‖ ≤ max 1 (Real.exp (-1) * ‖V3‖) := by
        conv_lhs => rw [← hV3_fp]
        refine lp.norm_le_of_forall_le (le_trans zero_le_one (le_max_left _ _)) fun q ↦ ?_
        rw [Dynamics.kruzhkovPeriodicStepOp_apply, Dynamics.kruzhkovIndexedStep_def,
          Real.norm_eq_abs]
        classical
        split_ifs
        · simpa only [abs_one] using le_max_left (1 : ℝ) (Real.exp (-1) * ‖V3‖)
        · have hterm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              |Real.exp (-1) * V3 (⟨(q.1.val + 1) % 3, Nat.mod_lt _ hK3⟩,
                vtolEulerStep 1 q.2 u)| ≤ Real.exp (-1) * ‖V3‖ := fun u ↦ by
            rw [abs_mul, abs_of_nonneg he0]
            have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero V3
              (⟨(q.1.val + 1) % 3, Nat.mod_lt _ hK3⟩, vtolEulerStep 1 q.2 u)
            rw [Real.norm_eq_abs] at hpt
            exact mul_le_mul_of_nonneg_left hpt he0
          obtain ⟨u₀⟩ := nonempty_vtolUnitSphere h2
          have hne : { r | ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              r = Real.exp (-1) * V3 (⟨(q.1.val + 1) % 3, Nat.mod_lt _ hK3⟩,
                vtolEulerStep 1 q.2 u) }.Nonempty := ⟨_, u₀, rfl⟩
          have hbdd : BddAbove { r | ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
              r = Real.exp (-1) * V3 (⟨(q.1.val + 1) % 3, Nat.mod_lt _ hK3⟩,
                vtolEulerStep 1 q.2 u) } :=
            ⟨Real.exp (-1) * ‖V3‖, fun _ ⟨u, hu⟩ ↦ hu ▸ (abs_le.mp (hterm u)).2⟩
          exact (abs_le.mpr ⟨(abs_le.mp (hterm u₀)).1.trans (le_csSup hbdd ⟨u₀, rfl⟩),
            csSup_le hne fun _ ⟨u, hu⟩ ↦ hu ▸ (abs_le.mp (hterm u)).2⟩).trans (le_max_right _ _)
        · simpa only [abs_zero] using le_trans zero_le_one (le_max_left _ _)
      rcases le_max_iff.mp hbd_all with h1' | h2'
      · exact h1'
      · nlinarith [norm_nonneg V3]
    intro q
    have hpt := lp.norm_apply_le_norm ENNReal.top_ne_zero V3 q
    rw [Real.norm_eq_abs] at hpt
    exact (le_abs_self _).trans (hpt.trans hnorm1)
  have hV3_le3 : V3 (⟨2, by decide⟩, y₀) ≤ Real.exp (-3) := by
    have hpt2 := (congrArg (fun V : lp (fun _ : Fin 3 × EuclideanSpace ℝ (Fin 2) ↦ ℝ) ⊤ ↦
      V (⟨2, by decide⟩, y₀)) hV3_fp).symm
    rw [Dynamics.kruzhkovPeriodicStepOp_apply, Dynamics.kruzhkovIndexedStep_def] at hpt2
    classical
    dsimp only at hpt2
    have hy₀_notT : y₀ ∉ err3Fleet.target :=
      (err3Fleet_isPartitionedAt _).not_mem_freeSpace_of_mem_target.mt (not_not.mpr hy₀_free2)
    rw [ite_eq_right hy₀_notT, ite_eq_left hy₀_free2] at hpt2
    rw [hpt2]
    obtain ⟨u₀⟩ := nonempty_vtolUnitSphere h2
    refine csSup_le ⟨_, u₀, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    have hnext2 : (⟨(2 + 1) % 3, Nat.mod_lt _ hK3⟩ : Fin 3) = ⟨0, by decide⟩ := by decide
    rw [hnext2]
    set y := vtolEulerStep 1 y₀ u
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hy_gt_half : 1 / 2 < ‖y‖ := by
      have htri : ‖y₀‖ ≤ ‖y‖ + ‖u.1‖ := by
        simpa only [y, vtolEulerStep_apply, one_smul, add_neg_cancel_right, norm_neg] using
          norm_add_le (y₀ + u.1) (-u.1)
      rw [hy₀_norm, hu1] at htri
      linarith
    have hy_notT : y ∉ err3Fleet.target := fun hT ↦ by
      rw [err3Fleet, Metric.mem_closedBall, dist_zero_right] at hT; linarith
    have hV0_le : V3 (⟨0, by decide⟩, y) ≤ Real.exp (-2) := by
      have hpt0 := (congrArg (fun V : lp (fun _ : Fin 3 × EuclideanSpace ℝ (Fin 2) ↦ ℝ) ⊤ ↦
        V (⟨0, by decide⟩, y)) hV3_fp).symm
      rw [Dynamics.kruzhkovPeriodicStepOp_apply, Dynamics.kruzhkovIndexedStep_def] at hpt0
      classical
      dsimp only at hpt0
      rw [ite_eq_right hy_notT] at hpt0
      by_cases hyS0 : y ∈ err3Fleet.freeSpace (Scheduling.gridTime 0 1 0)
      · rw [ite_eq_left hyS0] at hpt0
        have hy_ge74 : 7 / 4 ≤ ‖y‖ := by
          have hfl0 : Int.floor (Scheduling.gridTime 0 1 0) % 2 = 0 := by
            rw [show Scheduling.gridTime 0 1 0 = ((0 : ℤ) : ℝ) by
              simp [Scheduling.gridTime_def], Int.floor_intCast]; decide
          have hobs0 : 3 / 4 ≤ ‖y - WithLp.toLp 2 ![3 / 2, (0 : ℝ)]‖ := by
            by_contra hlt
            push Not at hlt
            apply hyS0.2
            right
            simp only [err3ObsCenter, Scheduling.gridTime_def, Nat.cast_zero, zero_mul,
              add_zero, Int.floor_zero, Int.zero_emod, ↓reduceIte, Metric.mem_ball, dist_eq_norm]
            exact hlt
          have hsq_obs : (3 / 4 : ℝ) ^ 2 ≤ (y 0 - 3 / 2) ^ 2 + (y 1) ^ 2 := by
            have hn : (3 / 4 : ℝ) ^ 2 ≤ ‖y - WithLp.toLp 2 ![3 / 2, (0 : ℝ)]‖ ^ 2 := by
              nlinarith
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hn
            simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
              Real.norm_eq_abs, sq_abs] at hn
            exact hn
          have hsq_u : (y 0 - 9 / 4) ^ 2 + (y 1) ^ 2 = 1 := by
            have hd : ‖y - y₀‖ = 1 := by
              simpa only [y, vtolEulerStep_apply, one_smul, add_sub_cancel_left] using hu1
            have hn := congrArg (fun r : ℝ ↦ r ^ 2) hd
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hn
            simp only [PiLp.sub_apply, y₀, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
              Real.norm_eq_abs, sq_abs] at hn
            linarith
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.le_sqrt (by norm_num) (by positivity)]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith
        rw [hpt0]
        refine csSup_le ⟨_, u₀, rfl⟩ ?_
        rintro _ ⟨v, rfl⟩
        have hnext0 : (⟨(0 + 1) % 3, Nat.mod_lt _ hK3⟩ : Fin 3) = ⟨1, by decide⟩ := by decide
        rw [hnext0]
        set z := vtolEulerStep 1 y v
        have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        have hz_notT : z ∉ err3Fleet.target := fun hT ↦ by
          have htri : ‖y‖ ≤ ‖z‖ + ‖v.1‖ := by
            simpa only [z, vtolEulerStep_apply, one_smul, add_neg_cancel_right, norm_neg] using
              norm_add_le (y + v.1) (-v.1)
          rw [hv1] at htri
          rw [err3Fleet, Metric.mem_closedBall, dist_zero_right] at hT
          linarith
        have hV1_le : V3 (⟨1, by decide⟩, z) ≤ Real.exp (-1) := by
          have hpt1 := (congrArg (fun V : lp (fun _ : Fin 3 × EuclideanSpace ℝ (Fin 2) ↦ ℝ) ⊤ ↦
            V (⟨1, by decide⟩, z)) hV3_fp).symm
          rw [Dynamics.kruzhkovPeriodicStepOp_apply, Dynamics.kruzhkovIndexedStep_def] at hpt1
          classical
          dsimp only at hpt1
          rw [ite_eq_right hz_notT] at hpt1
          by_cases hzS1 : z ∈ err3Fleet.freeSpace (Scheduling.gridTime 0 1 1)
          · rw [ite_eq_left hzS1] at hpt1
            rw [hpt1]
            refine csSup_le ⟨_, u₀, rfl⟩ ?_
            rintro _ ⟨w, rfl⟩
            exact mul_le_of_le_one_right (Real.exp_pos _).le (hV3_le_one _)
          · rw [ite_eq_right hzS1] at hpt1
            rw [hpt1]
            exact (Real.exp_pos _).le
        calc Real.exp (-1) * V3 (⟨1, by decide⟩, z)
            ≤ Real.exp (-1) * Real.exp (-1) :=
              mul_le_mul_of_nonneg_left hV1_le (Real.exp_pos _).le
          _ = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      · rw [ite_eq_right hyS0] at hpt0
        rw [hpt0]
        exact (Real.exp_pos _).le
    calc Real.exp (-1) * V3 (⟨0, by decide⟩, y)
        ≤ Real.exp (-1) * Real.exp (-2) :=
          mul_le_mul_of_nonneg_left hV0_le (Real.exp_pos _).le
      _ = Real.exp (-3) := by rw [← Real.exp_add]; norm_num
  have hne_val : vtolKruzhkovPeriodicVal h2 hK3 err3Fleet h1 0 (⟨2, by decide⟩, y₀) ≠
      vtolKruzhkovVal h2 err3Fleet h1 0 (2, y₀) := by
    rw [hval_exact]
    exact ne_of_lt (hV3_le3.trans_lt (Real.exp_lt_exp.mpr (by norm_num)))
  exact ⟨err3Fleet, hper, err3Fleet_isPartitionedAt, hval_exact, hper_exact, hV3_le3, hne_val⟩

end Erratum3

end Papers.arxiv_2303_03351
