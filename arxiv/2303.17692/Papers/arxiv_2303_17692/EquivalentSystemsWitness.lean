module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.EquivalentSystems

/-!
# Concrete Steady-State ODE Witness and Wave-Speed Erratum Counterexample

Non-degenerate steady-state moving-flow witness on `threeNodeNetwork` simultaneously solving
`IsPartialDensityODE`, `IsTotalDensityPressureODE`, and `IsIsolatedPressureODE` (Section 4,
`arXiv:2303.17692`), together with a counterexample verifying the `main.tex` line 270 typo in the
definition of $\bm{a}$.

## Main declarations

- `exists_threeNode_isolatedPressure_steady_witness`: simultaneous solution of the partial-density,
  total density-pressure, and isolated pressure ODE systems on `threeNodeNetwork`.
- `line270_waveSpeed_typo_counterexample`: counterexample showing that replacing $\sigma_2^2$ by
  $(\bm{\alpha}^{(2)})^2$ in $\bm{a}^2$ breaks `IsTotalDensityPressureODE` on `threeNodeNetwork`.

## Source correspondence

- `main.tex` (, line 270).

## Formalization Notes

- `main.tex` line 270 writes $\bm{a} = (\sigma_1^2 \bm{\alpha}^{(1)} + \alpha_2^2
  \bm{\alpha}^{(2)})^{1/2}$; `line270_waveSpeed_typo_counterexample` proves that using
  $(\bm{\alpha}^{(2)})^2$ in place of $\sigma_2^2$ violates Eq. `(21)`.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2303_17692

/-! ### 3. Concrete Steady-State Moving-Flow Witness on `threeNodeNetwork` -/

section ConcreteWitness

private lemma threeNode_sum_nonSlack (f : Fin threeNodeNetwork.nonSlackCount → ℝ) :
    (∑ j, f j) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have hu : (Finset.univ : Finset (Fin threeNodeNetwork.nonSlackCount)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext j; fin_cases j <;> simp only [Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, true_iff] <;> decide
  rw [hu, Finset.sum_pair (by decide)]

private lemma threeNode_sum_slack (f : Fin threeNodeNetwork.slackCount → ℝ) :
    (∑ i, f i) = f ⟨0, by decide⟩ := by
  have hu : (Finset.univ : Finset (Fin threeNodeNetwork.slackCount)) = {⟨0, by decide⟩} := by
    ext i; fin_cases i; simp only [Finset.mem_univ, Finset.mem_singleton]
  rw [hu, Finset.sum_singleton]

private lemma threeNode_inEdges_0 :
    threeNodeNetwork.inEdges (threeNodeNetwork.nonSlackNode ⟨0, by decide⟩) = {⟨0, by decide⟩} := by
  ext k; fin_cases k <;> simp only [GasNetwork.mem_inEdges, Finset.mem_singleton, Fin.ext_iff] <;>
    decide
private lemma threeNode_outEdges_0 :
    threeNodeNetwork.outEdges (threeNodeNetwork.nonSlackNode ⟨0, by decide⟩) =
      {⟨1, by decide⟩} := by
  ext k; fin_cases k <;> simp only [GasNetwork.mem_outEdges, Finset.mem_singleton, Fin.ext_iff] <;>
    decide
private lemma threeNode_inEdges_1 :
    threeNodeNetwork.inEdges (threeNodeNetwork.nonSlackNode ⟨1, by decide⟩) = {⟨1, by decide⟩} := by
  ext k; fin_cases k <;> simp only [GasNetwork.mem_inEdges, Finset.mem_singleton, Fin.ext_iff] <;>
    decide
private lemma threeNode_outEdges_1 :
    threeNodeNetwork.outEdges (threeNodeNetwork.nonSlackNode ⟨1, by decide⟩) = ∅ := by
  ext k; fin_cases k <;>
    simp only [GasNetwork.mem_outEdges, Finset.notMem_empty, iff_false] <;> decide

private lemma threeNode_wInc_entries :
    let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
    let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
    let s0 : Fin threeNodeNetwork.slackCount := ⟨0, by decide⟩
    let v0 : Fin threeNodeNetwork.nonSlackCount := ⟨0, by decide⟩
    let v1 : Fin threeNodeNetwork.nonSlackCount := ⟨1, by decide⟩
    weightedNonSlackPos threeNodeNetwork threeNodeControls e0 v0 = 1.02 ∧
    weightedNonSlackPos threeNodeNetwork threeNodeControls e0 v1 = 0 ∧
    weightedNonSlackPos threeNodeNetwork threeNodeControls e1 v0 = 0 ∧
    weightedNonSlackPos threeNodeNetwork threeNodeControls e1 v1 = 1.01 ∧
    weightedSlackIncidence threeNodeNetwork threeNodeControls e0 s0 = -1.0678 ∧
    weightedSlackIncidence threeNodeNetwork threeNodeControls e1 s0 = 0 ∧
    weightedNonSlackIncidence threeNodeNetwork threeNodeControls e0 v0 = 1.02 ∧
    weightedNonSlackIncidence threeNodeNetwork threeNodeControls e0 v1 = 0 ∧
    weightedNonSlackIncidence threeNodeNetwork threeNodeControls e1 v0 = -1.0140 ∧
    weightedNonSlackIncidence threeNodeNetwork threeNodeControls e1 v1 = 1.01 := by
  intro e0 e1 s0 v0 v1
  have ht00 : threeNodeNetwork.tgt e0 = threeNodeNetwork.nonSlackNode v0 := rfl
  have ht01 : threeNodeNetwork.tgt e0 ≠ threeNodeNetwork.nonSlackNode v1 := by decide
  have ht10 : threeNodeNetwork.tgt e1 ≠ threeNodeNetwork.nonSlackNode v0 := by decide
  have ht11 : threeNodeNetwork.tgt e1 = threeNodeNetwork.nonSlackNode v1 := rfl
  have hss0 : threeNodeNetwork.src e0 = threeNodeNetwork.slackNode s0 := rfl
  have hsn10 : threeNodeNetwork.src e1 = threeNodeNetwork.nonSlackNode v0 := rfl
  have hμo0 : threeNodeControls.muOver e0 = 1.02 := rfl
  have hμo1 : threeNodeControls.muOver e1 = 1.01 := rfl
  have hμu0 : threeNodeControls.muUnder e0 = 1.0678 := rfl
  have hμu1 : threeNodeControls.muUnder e1 = 1.0140 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weightedNonSlackPos_apply threeNodeNetwork threeNodeControls]; simp [ht00, hμo0]
  · rw [weightedNonSlackPos_apply threeNodeNetwork threeNodeControls]; simp [ht01]
  · rw [weightedNonSlackPos_apply threeNodeNetwork threeNodeControls]; simp [ht10]
  · rw [weightedNonSlackPos_apply threeNodeNetwork threeNodeControls]; simp [ht11, hμo1]
  · rw [weightedSlackIncidence_apply threeNodeNetwork threeNodeControls]
    simp [show threeNodeNetwork.tgt e0 ≠ threeNodeNetwork.slackNode s0 by decide, hss0, hμu0]
  · rw [weightedSlackIncidence_apply threeNodeNetwork threeNodeControls]
    simp [show threeNodeNetwork.tgt e1 ≠ threeNodeNetwork.slackNode s0 by decide,
      show threeNodeNetwork.src e1 ≠ threeNodeNetwork.slackNode s0 by decide]
  · rw [weightedNonSlackIncidence_apply threeNodeNetwork threeNodeControls]; simp [ht00, hμo0]
  · rw [weightedNonSlackIncidence_apply threeNodeNetwork threeNodeControls]
    simp [ht01, show threeNodeNetwork.src e0 ≠ threeNodeNetwork.nonSlackNode v1 by decide]
  · rw [weightedNonSlackIncidence_apply threeNodeNetwork threeNodeControls]
    simp [ht10, hsn10, hμu1]
  · rw [weightedNonSlackIncidence_apply threeNodeNetwork threeNodeControls]; simp [ht11, hμo1]

private lemma threeNode_steady_fluxes :
    let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
    let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
    let v0 : Fin threeNodeNetwork.nonSlackCount := ⟨0, by decide⟩
    let ηv : ℝ := 1 / 50
    let η : Fin 2 → Fin threeNodeNetwork.nonSlackCount → ℝ := fun m _ ↦ if m = 0 then 1 - ηv else ηv
    let s : Fin 2 → Fin threeNodeNetwork.slackCount → ℝ := fun m _ ↦ if m = 0 then 49 else 1
    let ρVal : Fin threeNodeNetwork.nonSlackCount → ℝ := fun j ↦ if j = v0 then 52.34 else 10
    let ρNode : Fin 2 → Fin threeNodeNetwork.nonSlackCount → ℝ := fun m j ↦ η m j * ρVal j
    let S := threeNodeNetwork.waves.sigma1 ^ 2 * (1 - ηv) + threeNodeNetwork.waves.sigma2 ^ 2 * ηv
    let F₀ := partialDensityFlux threeNodeNetwork threeNodeControls s ρNode
    0 < S ∧
      F₀ e0 = (threeNodeNetwork.pipe e0).hydraulicFactor * Real.sqrt (53.3868 * 0.0032 * S) ∧
      F₀ e1 = (threeNodeNetwork.pipe e1).hydraulicFactor * Real.sqrt (10.1 * 42.97276 * S) := by
  intro e0 e1 v0 ηv η s ρVal ρNode S F₀
  let s0 : Fin threeNodeNetwork.slackCount := ⟨0, by decide⟩
  let v1 : Fin threeNodeNetwork.nonSlackCount := ⟨1, by decide⟩
  have hS_pos : 0 < S := by
    have h1 := threeNodeNetwork.waves.sigma1_pos
    have h2 := threeNodeNetwork.waves.sigma2_pos
    dsimp only [S, ηv]; positivity
  obtain ⟨hp00, hp01, hp10, hp11, hms0, hms1, hmd00, hmd01, hmd10, hmd11⟩ := threeNode_wInc_entries
  have hv10 : v1 ≠ v0 := by decide
  have hρv0 : ρVal v0 = 52.34 := by simp [ρVal]
  have hρv1 : ρVal v1 = 10 := by simp [ρVal, hv10]
  have hη0 : ∀ j, η 0 j = 1 - ηv := fun _ ↦ rfl
  have hη1 : ∀ j, η 1 j = ηv := fun _ ↦ rfl
  have hs0_0 : s 0 s0 = 49 := rfl; have hs1_0 : s 1 s0 = 1 := rfl
  have hy0 : (weightedNonSlackPos threeNodeNetwork threeNodeControls *ᵥ (ρNode 0 + ρNode 1)) e0 =
      53.3868 := by
    rw [Matrix.mulVec_apply_eq_sum, threeNode_sum_nonSlack]
    change weightedNonSlackPos threeNodeNetwork threeNodeControls e0 v0 *
        (ρNode 0 v0 + ρNode 1 v0) +
      weightedNonSlackPos threeNodeNetwork threeNodeControls e0 v1 *
        (ρNode 0 v1 + ρNode 1 v1) = _
    rw [hp00, hp01]; dsimp only [ρNode]; rw [hη0 v0, hη1 v0, hρv0]; norm_num [ηv]
  have hy1 : (weightedNonSlackPos threeNodeNetwork threeNodeControls *ᵥ (ρNode 0 + ρNode 1)) e1 =
      10.1 := by
    rw [Matrix.mulVec_apply_eq_sum, threeNode_sum_nonSlack]
    change weightedNonSlackPos threeNodeNetwork threeNodeControls e1 v0 *
        (ρNode 0 v0 + ρNode 1 v0) +
      weightedNonSlackPos threeNodeNetwork threeNodeControls e1 v1 *
        (ρNode 0 v1 + ρNode 1 v1) = _
    rw [hp10, hp11]; dsimp only [ρNode]; rw [hη0 v0, hη1 v0, hρv1]; norm_num [ηv]
  have hz0 : (threeNodeNetwork.waves.sigma1 ^ 2 •
        (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ s 0 +
          weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ ρNode 0) +
      threeNodeNetwork.waves.sigma2 ^ 2 •
        (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ s 1 +
          weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ ρNode 1)) e0 =
      S * (-0.0032) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum]
    rw [threeNode_sum_slack, threeNode_sum_nonSlack, threeNode_sum_slack, threeNode_sum_nonSlack]
    change _ * (weightedSlackIncidence threeNodeNetwork threeNodeControls e0 s0 * s 0 s0 +
      (weightedNonSlackIncidence threeNodeNetwork threeNodeControls e0 v0 * ρNode 0 v0 +
        weightedNonSlackIncidence threeNodeNetwork threeNodeControls e0 v1 * ρNode 0 v1)) +
      _ * (weightedSlackIncidence threeNodeNetwork threeNodeControls e0 s0 * s 1 s0 +
      (weightedNonSlackIncidence threeNodeNetwork threeNodeControls e0 v0 * ρNode 1 v0 +
        weightedNonSlackIncidence threeNodeNetwork threeNodeControls e0 v1 * ρNode 1 v1)) = _
    rw [hms0, hmd00, hmd01, hs0_0, hs1_0]; dsimp only [ρNode]
    rw [hη0 v0, hη1 v0, hρv0]; dsimp only [S, ηv]; ring
  have hz1 : (threeNodeNetwork.waves.sigma1 ^ 2 •
        (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ s 0 +
          weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ ρNode 0) +
      threeNodeNetwork.waves.sigma2 ^ 2 •
        (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ s 1 +
          weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ ρNode 1)) e1 =
      S * (-42.97276) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum]
    rw [threeNode_sum_slack, threeNode_sum_nonSlack, threeNode_sum_slack, threeNode_sum_nonSlack]
    change _ * (weightedSlackIncidence threeNodeNetwork threeNodeControls e1 s0 * s 0 s0 +
      (weightedNonSlackIncidence threeNodeNetwork threeNodeControls e1 v0 * ρNode 0 v0 +
        weightedNonSlackIncidence threeNodeNetwork threeNodeControls e1 v1 * ρNode 0 v1)) +
      _ * (weightedSlackIncidence threeNodeNetwork threeNodeControls e1 s0 * s 1 s0 +
      (weightedNonSlackIncidence threeNodeNetwork threeNodeControls e1 v0 * ρNode 1 v0 +
        weightedNonSlackIncidence threeNodeNetwork threeNodeControls e1 v1 * ρNode 1 v1)) = _
    rw [hms1, hmd10, hmd11, hs0_0, hs1_0]; dsimp only [ρNode]
    rw [hη0 v0, hη1 v0, hρv0, hρv1]; dsimp only [S, ηv]; ring
  refine ⟨hS_pos, ?_, ?_⟩
  · dsimp only [F₀]
    rw [partialDensityFlux_def threeNodeNetwork threeNodeControls, fluxVec_apply, fluxElim_def,
      hy0, hz0, Real.sign_of_neg (by nlinarith only [hS_pos]), neg_neg, one_mul,
      abs_of_neg (by nlinarith only [hS_pos] : 53.3868 * (S * (-0.0032)) < 0)]; ring_nf
  · dsimp only [F₀]
    rw [partialDensityFlux_def threeNodeNetwork threeNodeControls, fluxVec_apply, fluxElim_def,
      hy1, hz1, Real.sign_of_neg (by nlinarith only [hS_pos]), neg_neg, one_mul,
      abs_of_neg (by nlinarith only [hS_pos] : 10.1 * (S * (-42.97276)) < 0)]; ring_nf

private lemma exists_threeNode_steady_with_s :
    let s : ℝ → Fin 2 → Fin threeNodeNetwork.slackCount → ℝ :=
      fun _ m _ ↦ if m = 0 then 49 else 1
    ∃ (β : ℝ → Fin 2 → Fin threeNodeNetwork.injCount → ℝ)
      (q : Fin threeNodeNetwork.injCount → ℝ) (w : Fin threeNodeNetwork.withdrawCount → ℝ)
      (cSq : Fin threeNodeNetwork.nonSlackCount → ℝ)
      (ρNode : ℝ → Fin 2 → Fin threeNodeNetwork.nonSlackCount → ℝ),
      let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
      let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
      let q0 : Fin threeNodeNetwork.injCount := ⟨0, by decide⟩
      let w0 : Fin threeNodeNetwork.withdrawCount := ⟨0, by decide⟩
      0 < q q0 ∧ 0 < w w0 ∧ (∀ j, 0 < cSq j) ∧
      (∀ t, 0 < partialDensityFlux threeNodeNetwork threeNodeControls (s t) (ρNode t) e0 ∧
        0 < partialDensityFlux threeNodeNetwork threeNodeControls (s t) (ρNode t) e1) ∧
      IsPartialDensityODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls) s β
        (fun _ ↦ netDemandVec threeNodeNetwork q w) ρNode ∧
      IsTotalDensityPressureODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls)
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (s t 0) (s t 1))
        (fun t ↦ slackWaveSpeedSq threeNodeNetwork
          (vecMassFraction (s t) 0) (vecMassFraction (s t) 1))
        (fun t ↦ injWaveSpeedSq threeNodeNetwork (β t 0) (β t 1))
        (fun _ ↦ netDemandVec threeNodeNetwork q w)
        (fun t ↦ totalDensityVec (ρNode t 0) (ρNode t 1))
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (ρNode t 0) (ρNode t 1)) ∧
      IsIsolatedPressureODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls)
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (s t 0) (s t 1))
        (fun t ↦ slackWaveSpeedSq threeNodeNetwork
          (vecMassFraction (s t) 0) (vecMassFraction (s t) 1))
        (fun t ↦ injWaveSpeedSq threeNodeNetwork (β t 0) (β t 1))
        cSq (fun _ ↦ netDemandVec threeNodeNetwork q w)
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (ρNode t 0) (ρNode t 1)) := by
  intro s
  let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
  let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
  let s0 : Fin threeNodeNetwork.slackCount := ⟨0, by decide⟩
  let q0 : Fin threeNodeNetwork.injCount := ⟨0, by decide⟩
  let w0 : Fin threeNodeNetwork.withdrawCount := ⟨0, by decide⟩
  let v0 : Fin threeNodeNetwork.nonSlackCount := ⟨0, by decide⟩
  let v1 : Fin threeNodeNetwork.nonSlackCount := ⟨1, by decide⟩
  let ηv : ℝ := 1 / 50
  let η : Fin 2 → Fin threeNodeNetwork.nonSlackCount → ℝ := fun m _ ↦ if m = 0 then 1 - ηv else ηv
  let β : ℝ → Fin 2 → Fin threeNodeNetwork.injCount → ℝ := fun _ m _ ↦ if m = 0 then 1 - ηv else ηv
  let ρVal : Fin threeNodeNetwork.nonSlackCount → ℝ := fun j ↦ if j = v0 then 52.34 else 10
  let ρNode : ℝ → Fin 2 → Fin threeNodeNetwork.nonSlackCount → ℝ := fun _ m j ↦ η m j * ρVal j
  let F₀ := partialDensityFlux threeNodeNetwork threeNodeControls (s 0) (ρNode 0)
  let q : Fin threeNodeNetwork.injCount → ℝ := fun _ ↦
    (threeNodeNetwork.pipe e1).crossSectionArea * F₀ e1 -
      (threeNodeNetwork.pipe e0).crossSectionArea * F₀ e0
  let w : Fin threeNodeNetwork.withdrawCount → ℝ :=
    fun _ ↦ (threeNodeNetwork.pipe e1).crossSectionArea * F₀ e1
  let S := threeNodeNetwork.waves.sigma1 ^ 2 * (1 - ηv) + threeNodeNetwork.waves.sigma2 ^ 2 * ηv
  let cSq : Fin threeNodeNetwork.nonSlackCount → ℝ :=
    fun j ↦ threeNodeNetwork.waves.sigma1 ^ 2 * η 0 j + threeNodeNetwork.waves.sigma2 ^ 2 * η 1 j
  have hS_pos : 0 < S := threeNode_steady_fluxes.1
  have hF0_eq : F₀ e0 =
      (threeNodeNetwork.pipe e0).hydraulicFactor * Real.sqrt (53.3868 * 0.0032 * S) :=
    threeNode_steady_fluxes.2.1
  have hF1_eq : F₀ e1 =
      (threeNodeNetwork.pipe e1).hydraulicFactor * Real.sqrt (10.1 * 42.97276 * S) :=
    threeNode_steady_fluxes.2.2
  have hcPos : ∀ j, 0 < cSq j := fun j ↦ by
    have heq : cSq j = S := by simp [cSq, η, S]
    rw [heq]; exact hS_pos
  have hF0_pos : 0 < F₀ e0 := by
    rw [hF0_eq]; exact mul_pos (threeNodeNetwork.pipe e0).hydraulicFactor_pos
      (Real.sqrt_pos.mpr (by nlinarith only [hS_pos]))
  have hF1_pos : 0 < F₀ e1 := by
    rw [hF1_eq]; exact mul_pos (threeNodeNetwork.pipe e1).hydraulicFactor_pos
      (Real.sqrt_pos.mpr (by nlinarith only [hS_pos]))
  have hχ0_eq : (threeNodeNetwork.pipe e0).crossSectionArea = Real.pi * 0.9144 ^ 2 / 4 := by
    have hd : (threeNodeNetwork.pipe e0).diameter = 0.9144 := rfl
    rw [GasPipe.crossSectionArea_def, PipeFlow.crossSectionArea_def, hd]
  have hχ1_eq : (threeNodeNetwork.pipe e1).crossSectionArea = Real.pi * 0.635 ^ 2 / 4 := by
    have hd : (threeNodeNetwork.pipe e1).diameter = 0.635 := rfl
    rw [GasPipe.crossSectionArea_def, PipeFlow.crossSectionArea_def, hd]
  have hΛ0_sq : (threeNodeNetwork.pipe e0).hydraulicFactor ^ 2 = 0.009144 := by
    have hd : (threeNodeNetwork.pipe e0).diameter = 0.9144 := rfl
    have hf : (threeNodeNetwork.pipe e0).friction = 0.01 := rfl
    have hl : (threeNodeNetwork.pipe e0).length = 20000 := rfl
    rw [(threeNodeNetwork.pipe e0).hydraulicFactor_sq, hd, hf, hl]; norm_num
  have hΛ1_sq : (threeNodeNetwork.pipe e1).hydraulicFactor ^ 2 = 1.27 / 900 := by
    have hd : (threeNodeNetwork.pipe e1).diameter = 0.635 := rfl
    have hf : (threeNodeNetwork.pipe e1).friction = 0.015 := rfl
    have hl : (threeNodeNetwork.pipe e1).length = 60000 := rfl
    rw [(threeNodeNetwork.pipe e1).hydraulicFactor_sq, hd, hf, hl]; norm_num
  have hq0_pos : 0 < q q0 := by
    dsimp only [q]
    have h0_pos := mul_pos (threeNodeNetwork.pipe e0).crossSectionArea_pos hF0_pos
    have h1_pos := mul_pos (threeNodeNetwork.pipe e1).crossSectionArea_pos hF1_pos
    have hsq_lt : ((threeNodeNetwork.pipe e0).crossSectionArea * F₀ e0) ^ 2 <
        ((threeNodeNetwork.pipe e1).crossSectionArea * F₀ e1) ^ 2 := by
      rw [mul_pow, mul_pow, hF0_eq, hF1_eq, mul_pow, mul_pow, hΛ0_sq, hΛ1_sq, hχ0_eq, hχ1_eq,
        Real.sq_sqrt (by nlinarith only [hS_pos]), Real.sq_sqrt (by nlinarith only [hS_pos])]
      have hnum : (0.9144 : ℝ) ^ 4 * (0.009144 * (53.3868 * 0.0032)) <
          (0.635 : ℝ) ^ 4 * (1.27 / 900 * (10.1 * 42.97276)) := by norm_num
      have hmul := mul_lt_mul_of_pos_left hnum
        (mul_pos (by positivity : (0 : ℝ) < (Real.pi / 4) ^ 2) hS_pos)
      linarith only [hmul]
    nlinarith only [h0_pos, h1_pos, hsq_lt]
  have hw0_pos : 0 < w w0 := mul_pos (threeNodeNetwork.pipe e1).crossSectionArea_pos hF1_pos
  have hv10 : v1 ≠ v0 := by decide
  have hode_pd : IsPartialDensityODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls) s β
      (fun _ ↦ netDemandVec threeNodeNetwork q w) ρNode := by
    refine ⟨by norm_num, fun _ _ i ↦ by fin_cases i; dsimp only [s]; norm_num,
      fun _ _ j ↦ ?_, fun _ _ i ↦ by fin_cases i; dsimp only [β]; norm_num [ηv],
      fun t _ m ↦ ⟨0, fun j ↦ hasDerivAt_const t (ρNode t m j), ?_⟩⟩
    · have hj : j = v0 ∨ j = v1 := by fin_cases j <;> simp [v0, v1]
      rcases hj with rfl | rfl <;> dsimp only [ρNode, η, ρVal]
      · simp only [ite_true]; norm_num [ηv]
      · simp only [ite_true, one_ne_zero, ite_false, hv10]; norm_num [ηv]
    rw [Matrix.mulVec_zero]; ext j
    have hF_const :
        partialDensityFlux threeNodeNetwork threeNodeControls (s t) (ρNode t) = F₀ := rfl
    rw [Pi.zero_apply, Pi.sub_apply, hF_const, signedNonSlackIncidence_transpose_area_mulVec]
    have hα_val : vecMassFraction (s t) m s0 = η m j := by
      fin_cases m <;> dsimp only [vecMassFraction_apply, s, η, ηv] <;>
        simp [massFraction_zero, massFraction_one] <;> norm_num
    have hη_val : ∀ j', vecMassFraction (ρNode t) m j' = η m j := fun j' ↦ by
      have hj' : j' = v0 ∨ j' = v1 := by fin_cases j' <;> simp [v0, v1]
      fin_cases m <;> rcases hj' with rfl | rfl <;>
        dsimp only [vecMassFraction_apply, ρNode, η, ρVal]
      · simp only [ite_true]; norm_num [ηv]
      · simp only [ite_true, hv10, ite_false]; norm_num [ηv]
      · simp only [ite_true, one_ne_zero, ite_false]; norm_num [ηv]
      · simp only [ite_false, one_ne_zero, hv10]; norm_num [ηv]
    have hβ_val : β t m q0 = η m j := by fin_cases m <;> rfl
    have hj : j = v0 ∨ j = v1 := by fin_cases j <;> simp [v0, v1]
    have hsrc0 : threeNodeNetwork.src e0 = threeNodeNetwork.slackNode s0 := rfl
    have hsrc1 : threeNodeNetwork.src e1 = threeNodeNetwork.nonSlackNode v0 := rfl
    have hj0 : v0 = threeNodeNetwork.injNonSlackNode q0 := rfl
    have hj1 : v1 = threeNodeNetwork.withdrawNonSlackNode w0 := rfl
    have hin0 := threeNode_inEdges_0; have hout0 := threeNode_outEdges_0
    have hin1 := threeNode_inEdges_1; have hout1 := threeNode_outEdges_1
    rcases hj with rfl | rfl
    · have hinl0 := inletVec_apply_slack threeNodeNetwork (vecMassFraction (s t) m)
        (vecMassFraction (ρNode t) m) hsrc0
      have hinl1 := inletVec_apply_nonSlack threeNodeNetwork (vecMassFraction (s t) m)
        (vecMassFraction (ρNode t) m) hsrc1
      rw [hα_val] at hinl0; rw [hη_val v0] at hinl1; change 0 = _ - _; dsimp only
      rw [hin0, hout0, Finset.sum_singleton, Finset.sum_singleton, hinl0, hinl1, hj0,
        demandCoeff_apply_inj, netDemandVec_inj, hβ_val]
      dsimp only [q]; ring
    · have hinl1 := inletVec_apply_nonSlack threeNodeNetwork (vecMassFraction (s t) m)
        (vecMassFraction (ρNode t) m) hsrc1
      rw [hη_val v0] at hinl1; change 0 = _ - _; dsimp only
      rw [hin1, hout1, Finset.sum_singleton, Finset.sum_empty, sub_zero, hinl1, hj1,
        demandCoeff_apply_withdraw, netDemandVec_withdraw, ← hj1, hη_val v1]
      dsimp only [w]; ring
  have hode_tot := isTotalDensityPressureODE_of_isPartialDensityODE hode_pd
  have hode_iso := isIsolatedPressureODE_of_isPartialDensityODE hode_pd
    (fun t _ m j ↦ by
      have hsum : ρNode t 0 j + ρNode t 1 j = ρVal j := by
        dsimp only [ρNode, η]; norm_num [ηv]; ring
      rw [hsum])
    hcPos
  exact ⟨β, q, w, cSq, ρNode, hq0_pos, hw0_pos, hcPos,
    fun _ ↦ ⟨hF0_pos, hF1_pos⟩, hode_pd, hode_tot, hode_iso⟩

/-- Non-degenerate steady-state moving-flow witness on `threeNodeNetwork` with `threeNodeControls`
($\eta^{(1)} = 1/50$, $F_0, F_1, q_0, w_0 > 0$), simultaneously solving `IsPartialDensityODE`,
`IsTotalDensityPressureODE`, and `IsIsolatedPressureODE`. -/
theorem exists_threeNode_isolatedPressure_steady_witness :
    ∃ (s : ℝ → Fin 2 → Fin threeNodeNetwork.slackCount → ℝ)
      (β : ℝ → Fin 2 → Fin threeNodeNetwork.injCount → ℝ)
      (q : Fin threeNodeNetwork.injCount → ℝ) (w : Fin threeNodeNetwork.withdrawCount → ℝ)
      (cSq : Fin threeNodeNetwork.nonSlackCount → ℝ)
      (ρNode : ℝ → Fin 2 → Fin threeNodeNetwork.nonSlackCount → ℝ),
      let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
      let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
      let q0 : Fin threeNodeNetwork.injCount := ⟨0, by decide⟩
      let w0 : Fin threeNodeNetwork.withdrawCount := ⟨0, by decide⟩
      0 < q q0 ∧ 0 < w w0 ∧ (∀ j, 0 < cSq j) ∧
      (∀ t, 0 < partialDensityFlux threeNodeNetwork threeNodeControls (s t) (ρNode t) e0 ∧
        0 < partialDensityFlux threeNodeNetwork threeNodeControls (s t) (ρNode t) e1) ∧
      IsPartialDensityODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls) s β
        (fun _ ↦ netDemandVec threeNodeNetwork q w) ρNode ∧
      IsTotalDensityPressureODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls)
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (s t 0) (s t 1))
        (fun t ↦ slackWaveSpeedSq threeNodeNetwork
          (vecMassFraction (s t) 0) (vecMassFraction (s t) 1))
        (fun t ↦ injWaveSpeedSq threeNodeNetwork (β t 0) (β t 1))
        (fun _ ↦ netDemandVec threeNodeNetwork q w)
        (fun t ↦ totalDensityVec (ρNode t 0) (ρNode t 1))
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (ρNode t 0) (ρNode t 1)) ∧
      IsIsolatedPressureODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls)
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (s t 0) (s t 1))
        (fun t ↦ slackWaveSpeedSq threeNodeNetwork
          (vecMassFraction (s t) 0) (vecMassFraction (s t) 1))
        (fun t ↦ injWaveSpeedSq threeNodeNetwork (β t 0) (β t 1))
        cSq (fun _ ↦ netDemandVec threeNodeNetwork q w)
        (fun t ↦ totalPressureVec threeNodeNetwork.waves (ρNode t 0) (ρNode t 1)) :=
  ⟨fun _ m _ ↦ if m = 0 then 49 else 1, exists_threeNode_steady_with_s⟩

/-- Erratum witness for `main.tex` line 270: replacing $\sigma_2^2$ by $(\bm{\alpha}^{(2)})^2$
in $\bm{a}^2$ fails `IsTotalDensityPressureODE` on the `threeNodeNetwork` steady solution. -/
theorem line270_waveSpeed_typo_counterexample :
    ∃ (s : ℝ → Fin 2 → Fin threeNodeNetwork.slackCount → ℝ)
      (β : ℝ → Fin 2 → Fin threeNodeNetwork.injCount → ℝ)
      (q : Fin threeNodeNetwork.injCount → ℝ) (w : Fin threeNodeNetwork.withdrawCount → ℝ)
      (ρNode : ℝ → Fin 2 → Fin threeNodeNetwork.nonSlackCount → ℝ),
      IsPartialDensityODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls) s β
        (fun _ ↦ netDemandVec threeNodeNetwork q w) ρNode ∧
      ¬ IsTotalDensityPressureODE threeNodeNetwork 10 (fun _ ↦ threeNodeControls)
          (fun t ↦ totalPressureVec threeNodeNetwork.waves (s t 0) (s t 1))
          (fun t i ↦ threeNodeNetwork.waves.sigma1 ^ 2 * vecMassFraction (s t) 0 i +
            (vecMassFraction (s t) 1 i) ^ 2 * vecMassFraction (s t) 1 i)
          (fun t ↦ injWaveSpeedSq threeNodeNetwork (β t 0) (β t 1))
          (fun _ ↦ netDemandVec threeNodeNetwork q w)
          (fun t ↦ totalDensityVec (ρNode t 0) (ρNode t 1))
          (fun t ↦ totalPressureVec threeNodeNetwork.waves (ρNode t 0) (ρNode t 1)) := by
  let s : ℝ → Fin 2 → Fin threeNodeNetwork.slackCount → ℝ :=
    fun _ m _ ↦ if m = 0 then 49 else 1
  obtain ⟨β, q, w, _, ρNode, _, _, _, hFpos, hpd, htot, _⟩ := exists_threeNode_steady_with_s
  refine ⟨s, β, q, w, ρNode, hpd, fun hbad ↦ ?_⟩
  let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
  let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
  let s0 : Fin threeNodeNetwork.slackCount := ⟨0, by decide⟩
  let v0 : Fin threeNodeNetwork.nonSlackCount := ⟨0, by decide⟩
  have hsrc0 : threeNodeNetwork.src e0 = threeNodeNetwork.slackNode s0 := rfl
  have hsrc1 : threeNodeNetwork.src e1 = threeNodeNetwork.nonSlackNode v0 := rfl
  obtain ⟨_, _, hsys_ok⟩ := htot
  obtain ⟨_, _, hsys_bad⟩ := hbad
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 10 := ⟨le_rfl, by norm_num⟩
  obtain ⟨_, pD₁, _, hdp₁, _, heqp₁⟩ := hsys_ok 0 ht0
  obtain ⟨_, pD₂, _, hdp₂, _, heqp₂⟩ := hsys_bad 0 ht0
  have hp_eq : pD₁ = pD₂ := funext fun j ↦ (hdp₁ j).unique (hdp₂ j)
  rw [← hp_eq, heqp₁] at heqp₂
  have hrow := congrFun heqp₂ v0
  dsimp only [s] at hrow ⊢
  simp only [Pi.sub_apply] at hrow
  have heq_sub := sub_eq_zero.mpr hrow
  have hsub_cancel : ∀ x y z : ℝ, (x - z) - (y - z) = x - y := fun x y z ↦ by ring
  rw [hsub_cancel, signedNonSlackIncidence_transpose_area_mulVec,
    signedNonSlackIncidence_transpose_area_mulVec, threeNode_inEdges_0, threeNode_outEdges_0]
    at heq_sub
  simp_rw [Finset.sum_singleton] at heq_sub
  set s₀ : Fin 2 → Fin threeNodeNetwork.slackCount → ℝ := fun m _ ↦ if m = 0 then 49 else 1
  have hin0 : (absMat (signedSlackNeg threeNodeNetwork) *ᵥ
        slackWaveSpeedSq threeNodeNetwork (vecMassFraction s₀ 0) (vecMassFraction s₀ 1) +
      absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
        (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
          totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e0 =
      threeNodeNetwork.waves.sigma1 ^ 2 * (49 / 50) +
        threeNodeNetwork.waves.sigma2 ^ 2 * (1 / 50) := by
    rw [inletVec_apply_slack threeNodeNetwork _ _ hsrc0, slackWaveSpeedSq_apply]
    dsimp only [vecMassFraction_apply, s₀]
    rw [mixtureWaveSpeedSq_def, massFraction_zero, massFraction_one]; norm_num
  have hbad0 : (absMat (signedSlackNeg threeNodeNetwork) *ᵥ
        (fun i ↦ threeNodeNetwork.waves.sigma1 ^ 2 * vecMassFraction s₀ 0 i +
          (vecMassFraction s₀ 1 i) ^ 2 * vecMassFraction s₀ 1 i) +
      absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
        (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
          totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e0 =
      threeNodeNetwork.waves.sigma1 ^ 2 * (49 / 50) + (1 / 50 : ℝ) ^ 2 * (1 / 50) := by
    rw [inletVec_apply_slack threeNodeNetwork _ _ hsrc0]
    dsimp only [vecMassFraction_apply, s₀]
    rw [massFraction_zero, massFraction_one]; norm_num
  have h1_eq : (absMat (signedSlackNeg threeNodeNetwork) *ᵥ
        slackWaveSpeedSq threeNodeNetwork (vecMassFraction s₀ 0) (vecMassFraction s₀ 1) +
      absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
        (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
          totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e1 =
      (absMat (signedSlackNeg threeNodeNetwork) *ᵥ
        (fun i ↦ threeNodeNetwork.waves.sigma1 ^ 2 * vecMassFraction s₀ 0 i +
          (vecMassFraction s₀ 1 i) ^ 2 * vecMassFraction s₀ 1 i) +
      absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
        (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
          totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e1 := by
    rw [inletVec_apply_nonSlack threeNodeNetwork _ _ hsrc1,
      inletVec_apply_nonSlack threeNodeNetwork _ _ hsrc1]
  have heq_sub' :
      (threeNodeNetwork.pipe e0).crossSectionArea *
          ((absMat (signedSlackNeg threeNodeNetwork) *ᵥ
              slackWaveSpeedSq threeNodeNetwork (vecMassFraction s₀ 0) (vecMassFraction s₀ 1) +
            absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
              (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
                totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e0 *
            fluxVec threeNodeNetwork
              (weightedNonSlackPos threeNodeNetwork threeNodeControls *ᵥ
                totalDensityVec (ρNode 0 0) (ρNode 0 1))
              (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (s₀ 0) (s₀ 1) +
                weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1)) e0) -
        (threeNodeNetwork.pipe e1).crossSectionArea *
          ((absMat (signedSlackNeg threeNodeNetwork) *ᵥ
              slackWaveSpeedSq threeNodeNetwork (vecMassFraction s₀ 0) (vecMassFraction s₀ 1) +
            absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
              (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
                totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e1 *
            fluxVec threeNodeNetwork
              (weightedNonSlackPos threeNodeNetwork threeNodeControls *ᵥ
                totalDensityVec (ρNode 0 0) (ρNode 0 1))
              (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (s₀ 0) (s₀ 1) +
                weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1)) e1) -
      ((threeNodeNetwork.pipe e0).crossSectionArea *
          ((absMat (signedSlackNeg threeNodeNetwork) *ᵥ
              (fun i ↦ threeNodeNetwork.waves.sigma1 ^ 2 * vecMassFraction s₀ 0 i +
                (vecMassFraction s₀ 1 i) ^ 2 * vecMassFraction s₀ 1 i) +
            absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
              (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
                totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e0 *
            fluxVec threeNodeNetwork
              (weightedNonSlackPos threeNodeNetwork threeNodeControls *ᵥ
                totalDensityVec (ρNode 0 0) (ρNode 0 1))
              (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (s₀ 0) (s₀ 1) +
                weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1)) e0) -
        (threeNodeNetwork.pipe e1).crossSectionArea *
          ((absMat (signedSlackNeg threeNodeNetwork) *ᵥ
              (fun i ↦ threeNodeNetwork.waves.sigma1 ^ 2 * vecMassFraction s₀ 0 i +
                (vecMassFraction s₀ 1 i) ^ 2 * vecMassFraction s₀ 1 i) +
            absMat (signedNonSlackNeg threeNodeNetwork) *ᵥ
              (fun j ↦ totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1) j /
                totalDensityVec (ρNode 0 0) (ρNode 0 1) j)) e1 *
            fluxVec threeNodeNetwork
              (weightedNonSlackPos threeNodeNetwork threeNodeControls *ᵥ
                totalDensityVec (ρNode 0 0) (ρNode 0 1))
              (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (s₀ 0) (s₀ 1) +
                weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
                  totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1)) e1)) = 0 := by
    exact heq_sub
  rw [hin0, hbad0, h1_eq] at heq_sub'
  set F0 := fluxVec threeNodeNetwork
    (weightedNonSlackPos threeNodeNetwork threeNodeControls *ᵥ
      totalDensityVec (ρNode 0 0) (ρNode 0 1))
    (weightedSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
        totalPressureVec threeNodeNetwork.waves (s₀ 0) (s₀ 1) +
      weightedNonSlackIncidence threeNodeNetwork threeNodeControls *ᵥ
        totalPressureVec threeNodeNetwork.waves (ρNode 0 0) (ρNode 0 1)) e0
  have hF0_eq : F0 = partialDensityFlux threeNodeNetwork threeNodeControls s₀ (ρNode 0) e0 :=
    congrFun (partialDensityFlux_eq_pressureFlux threeNodeNetwork threeNodeControls s₀
      (ρNode 0)).symm e0
  have hF0_pos : 0 < F0 := hF0_eq ▸ (hFpos 0).1
  have hχ0 : 0 < (threeNodeNetwork.pipe e0).crossSectionArea :=
    (threeNodeNetwork.pipe e0).crossSectionArea_pos
  have hσ2 : threeNodeNetwork.waves.sigma2 = 2.8 * 377 := hydrogenMethaneWaveSpeeds_sigma2
  have hprod : (threeNodeNetwork.pipe e0).crossSectionArea *
      ((threeNodeNetwork.waves.sigma2 ^ 2 - (1 / 50 : ℝ) ^ 2) * (1 / 50) * F0) = 0 := by
    linarith [heq_sub']
  have hpos_prod : 0 < (threeNodeNetwork.pipe e0).crossSectionArea *
      ((threeNodeNetwork.waves.sigma2 ^ 2 - (1 / 50 : ℝ) ^ 2) * (1 / 50) * F0) := by
    refine mul_pos hχ0 (mul_pos (mul_pos ?_ (by norm_num)) hF0_pos)
    rw [hσ2]; norm_num
  linarith

end ConcreteWitness

end Papers.arxiv_2303_17692
