module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.Segment.Model
public import Papers.arxiv_2311_08796.Segment.RandomModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Kernel.PMF

/-!
# Canonical Ionescu--Tulcea Laws for Two-Walker LERRW on $P_3 = \{-1, 0, 1\}$

Canonical path-space probability measures (`alternatingSegmentMeasure`, `randomSegmentMeasure`) on
`MultiPathSpace 2` constructed via `Kernel.trajMeasure` (Ionescu--Tulcea) together with proofs that
the coordinate process `multiCoord` satisfies `IsAlternatingSegmentERRW`
(`isAlternatingSegmentERRW_canonical`) and `IsRandomSegmentERRW` (`isRandomSegmentERRW_canonical`)
under standard Lean axioms, for Gantert--Michel--Reis (`arXiv:2311.08796v1`, §3.1--§3.2).
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_08796

private theorem fin2_ne_iff_eq_sub_cl {j i : Fin 2} : j ≠ i ↔ j = 1 - i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem fin2_sub_ne_self_cl (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

private theorem iicCrossings_frestrictLe_two (n : ℕ) (z : ℤ) (ω : MultiPathSpace 2) :
    iicCrossings (frestrictLe n ω) z = multiCrossingCount multiCoord n z ω := by
  simp only [iicCrossings_def, multiCrossingCount_def, frestrictLe_apply, multiCoord_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun m ↦
    if edgeTraversed (ω m i) (ω (m + 1) i) z then 1 else 0) n

private noncomputable def segBranchProb (sel : ℕ → Fin 2 → ℝ) (c : ℤ → ℕ)
    (x : Fin 2 → ℤ) (n : ℕ) (p : Fin 2 × Bool) : ℝ :=
  sel n p.1 * segmentDirProb (x p.1) (1 + (c (-1) : ℝ)) (1 + (c 0 : ℝ)) p.2

private theorem segBranchProb_nonneg {sel : ℕ → Fin 2 → ℝ} (hnn : ∀ n i, 0 ≤ sel n i)
    (c : ℤ → ℕ) (x : Fin 2 → ℤ) (n : ℕ) (p : Fin 2 × Bool) :
    0 ≤ segBranchProb sel c x n p :=
  mul_nonneg (hnn n p.1) (segmentDirProb_nonneg (x p.1) (by positivity) (by positivity) p.2)

private theorem segBranchProb_sum_bool (sel : ℕ → Fin 2 → ℝ) (c : ℤ → ℕ) (x : Fin 2 → ℤ)
    (n : ℕ) (i : Fin 2) :
    segBranchProb sel c x n (i, true) + segBranchProb sel c x n (i, false) = sel n i := by
  simp only [segBranchProb, ← mul_add]
  rw [segmentDirProb_sum_bool (x i) (by positivity), mul_one]

private theorem segBranchProb_sum {sel : ℕ → Fin 2 → ℝ} (hsum : ∀ n, sel n 0 + sel n 1 = 1)
    (c : ℤ → ℕ) (x : Fin 2 → ℤ) (n : ℕ) :
    ∑ p : Fin 2 × Bool, segBranchProb sel c x n p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, segBranchProb_sum_bool]
  rw [Fin.sum_univ_two, hsum n]

private theorem segBranchProb_le_one {sel : ℕ → Fin 2 → ℝ} (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) (c : ℤ → ℕ) (x : Fin 2 → ℤ) (n : ℕ) (p : Fin 2 × Bool) :
    segBranchProb sel c x n p ≤ 1 :=
  (Finset.single_le_sum (fun q _ ↦ segBranchProb_nonneg hnn c x n q)
    (Finset.mem_univ p)).trans_eq (segBranchProb_sum hsum c x n)

private noncomputable def segTransitionProb (sel : ℕ → Fin 2 → ℝ) (c : ℤ → ℕ)
    (x : Fin 2 → ℤ) (n : ℕ) (y : Fin 2 → ℤ) : ℝ :=
  ∑ p : Fin 2 × Bool, if y = stepTarget x p then segBranchProb sel c x n p else 0

private theorem segTransitionProb_stepTarget (sel : ℕ → Fin 2 → ℝ) (c : ℤ → ℕ)
    (x : Fin 2 → ℤ) (n : ℕ) (p : Fin 2 × Bool) :
    segTransitionProb sel c x n (stepTarget x p) = segBranchProb sel c x n p := by
  rw [segTransitionProb, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    exact ite_eq_right_iff.mpr fun h ↦ absurd (stepTarget_injective x h).symm hqp
  · intro habs; exact (habs (Finset.mem_univ p)).elim

private theorem segTransitionProb_eq_zero_of_not_branch (sel : ℕ → Fin 2 → ℝ) (c : ℤ → ℕ)
    (x : Fin 2 → ℤ) (n : ℕ) {y : Fin 2 → ℤ}
    (hy : ¬∃ p : Fin 2 × Bool, segBranchProb sel c x n p ≠ 0 ∧ y = stepTarget x p) :
    segTransitionProb sel c x n y = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with h
  · exact Classical.byContradiction fun hp ↦ hy ⟨p, hp, h⟩
  · rfl

private noncomputable def segStepPMF (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) (n : ℕ) (u : Π _ : Finset.Iic n, Fin 2 → ℤ) :
    PMF (Fin 2 → ℤ) :=
  let x := u ⟨n, Finset.mem_Iic.2 le_rfl⟩; let c := iicCrossings u
  (PMF.ofFintype (fun p : Fin 2 × Bool ↦ ENNReal.ofReal (segBranchProb sel c x n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ segBranchProb_nonneg hnn c x n p,
      segBranchProb_sum hsum c x n, ENNReal.ofReal_one])).map (stepTarget x)

private theorem segStepPMF_apply (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) (n : ℕ) (u : Π _ : Finset.Iic n, Fin 2 → ℤ)
    (y : Fin 2 → ℤ) :
    segStepPMF sel hnn hsum n u y = ENNReal.ofReal
      (segTransitionProb sel (iicCrossings u) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) n y) := by
  let x := u ⟨n, Finset.mem_Iic.2 le_rfl⟩; let c := iicCrossings u
  simp only [segStepPMF, PMF.map_apply, PMF.ofFintype_apply, tsum_fintype, segTransitionProb]
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
    split_ifs; exacts [segBranchProb_nonneg hnn c x n p, le_rfl]]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp

private noncomputable def segKernel (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Fin 2 → ℤ) (Fin 2 → ℤ) :=
  Kernel.ofPMF (segStepPMF sel hnn hsum n)

private instance instIsMarkovKernelSegKernel (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) (n : ℕ) :
    IsMarkovKernel (segKernel sel hnn hsum n) := by
  rw [segKernel]; infer_instance

private noncomputable def segMeasure (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) : Measure (MultiPathSpace 2) :=
  Kernel.trajMeasure (Measure.dirac (fun _ ↦ 0)) (segKernel sel hnn hsum)

private instance instIsProbabilityMeasureSegMeasure (sel : ℕ → Fin 2 → ℝ)
    (hnn : ∀ n i, 0 ≤ sel n i) (hsum : ∀ n, sel n 0 + sel n 1 = 1) :
    IsProbabilityMeasure (segMeasure sel hnn hsum) := by
  rw [segMeasure]; infer_instance

private theorem segMeasure_init_pos (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) :
    ∀ᵐ ω ∂(segMeasure sel hnn hsum), ∀ i : Fin 2, multiCoord i 0 ω = 0 := by
  let x₀ : Fin 2 → ℤ := fun _ ↦ 0
  let ev0 : (Π _ : Finset.Iic 0, Fin 2 → ℤ) → Fin 2 → ℤ := fun u ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩
  have hev0 : Measurable ev0 := measurable_pi_apply _
  have h0 : (segMeasure sel hnn hsum).map (ev0 ∘ frestrictLe 0) = Measure.dirac x₀ := by
    rw [← Measure.map_map hev0 (measurable_frestrictLe 0), segMeasure,
      Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map hev0 (MeasurableEquiv.measurable _),
      (by ext x i; rfl :
        (ev0 ∘ (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Fin 2 → ℤ).symm) = id),
      Measure.map_id]
  filter_upwards [ae_of_ae_map (measurable_pi_apply 0).aemeasurable
    (h0.symm ▸ (ae_dirac_iff (measurableSet_singleton x₀)).mpr rfl)] with ω hω i
  simp [multiCoord_apply, hω, x₀]

private theorem segMeasure_branch_ae (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) (n : ℕ) :
    ∀ᵐ ω ∂(segMeasure sel hnn hsum), ∃ p : Fin 2 × Bool,
      segBranchProb sel (fun z ↦ multiCrossingCount multiCoord n z ω) (ω n) n p ≠ 0 ∧
      ω (n + 1) = stepTarget (ω n) p := by
  let P := segMeasure sel hnn hsum
  let φ : MultiPathSpace 2 → (Π _ : Finset.Iic n, Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    fun ω ↦ (frestrictLe n ω, ω (n + 1))
  let S : Set ((Π _ : Finset.Iic n, Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    {q | ∃ p : Fin 2 × Bool,
      segBranchProb sel (iicCrossings q.1) (q.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩) n p ≠ 0 ∧
      q.2 = stepTarget (q.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩) p}
  have hS : P.map φ Sᶜ = 0 := by
    rw [show P.map φ = P.map (frestrictLe n) ⊗ₘ segKernel sel hnn hsum n from by
        dsimp only [P, φ]; rw [segMeasure]
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm,
      Measure.compProd_apply MeasurableSet.of_discrete]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u ↦ ?_)
    change (segKernel sel hnn hsum n u) (Prod.mk u ⁻¹' Sᶜ) = 0
    rw [segKernel, Kernel.ofPMF_apply,
      (segStepPMF sel hnn hsum n u).toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
      Set.disjoint_iff]
    intro y ⟨hy_supp, hy_not⟩
    exact (PMF.mem_support_iff _ _).mp hy_supp <| by
      rw [segStepPMF_apply, segTransitionProb_eq_zero_of_not_branch _ _ _ _ hy_not,
        ENNReal.ofReal_zero]
  rw [Measure.map_apply ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
    MeasurableSet.of_discrete] at hS
  filter_upwards [ae_iff.mpr hS] with ω hω
  have hω' : φ ω ∈ S := by simpa using hω
  rcases hω' with ⟨p, hp, hy⟩
  refine ⟨p, ?_, by simpa [φ, frestrictLe_apply] using hy⟩
  simpa [φ, frestrictLe_apply, segBranchProb, iicCrossings_frestrictLe_two] using hp

private theorem segMeasure_mem_segment_ae (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) :
    ∀ᵐ ω ∂(segMeasure sel hnn hsum), ∀ n (j : Fin 2),
      multiCoord j n ω ∈ ({-1, 0, 1} : Set ℤ) := by
  filter_upwards [segMeasure_init_pos sel hnn hsum,
    ae_all_iff.mpr (segMeasure_branch_ae sel hnn hsum)] with ω h0 hbr n
  induction n with
  | zero => intro j; rw [h0 j]; simp
  | succ n ih =>
    intro j
    rcases hbr n with ⟨⟨i, b⟩, hp, hy⟩
    have hdir : segmentDirProb (ω n i)
        (1 + (multiCrossingCount multiCoord n (-1) ω : ℝ))
        (1 + (multiCrossingCount multiCoord n 0 ω : ℝ)) b ≠ 0 := right_ne_zero_of_mul hp
    simp only [multiCoord_apply] at ih ⊢
    rw [hy, stepTarget_def]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact segmentDirProb_target_mem (ih j) hdir
    · rw [Function.update_of_ne hj]; exact ih j

private theorem segMeasure_condProb_step (sel : ℕ → Fin 2 → ℝ) (hnn : ∀ n i, 0 ≤ sel n i)
    (hsum : ∀ n, sel n 0 + sel n 1 = 1) (n : ℕ) (i : Fin 2) (b : Bool) :
    let P := segMeasure sel hnn hsum
    let E : Set (MultiPathSpace 2) := {ω | multiCoord i (n + 1) ω =
      (if b then multiCoord i n ω + 1 else multiCoord i n ω - 1) ∧
      multiCoord (1 - i) (n + 1) ω = multiCoord (1 - i) n ω}
    P[E.indicator (1 : MultiPathSpace 2 → ℝ) |
        segmentHistory (multiCoord (K := 2)) measurable_multiCoord n] =ᵐ[P]
      fun ω ↦ sel n i * segmentDirProb (multiCoord i n ω)
        (segmentWeight multiCoord n (-1) ω) (segmentWeight multiCoord n 0 ω) b := by
  intro P E
  rw [segmentHistory_def, multiHistory_multiCoord_eq_piLE, Filtration.piLE_eq_comap_frestrictLe]
  let π : MultiPathSpace 2 → Π _ : Finset.Iic n, Fin 2 → ℤ := frestrictLe n
  let g : (Π _ : Finset.Iic n, Fin 2 → ℤ) → ℝ := fun u ↦
    segBranchProb sel (iicCrossings u) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) n (i, b)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap π inferInstance] (fun ω ↦ g (π ω)) :=
    ((measurable_of_countable (f := g)).comp (comap_measurable π)).stronglyMeasurable
  simp_rw [← show ∀ ω, g (π ω) = sel n i * segmentDirProb (multiCoord i n ω)
      (segmentWeight multiCoord n (-1) ω) (segmentWeight multiCoord n 0 ω) b from fun ω ↦ by
    simp [g, π, segBranchProb, segmentWeight_def, iicCrossings_frestrictLe_two,
      multiCoord_apply, frestrictLe_apply]]
  let S₀ : Set ((Π _ : Finset.Iic n, Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    {q | q.2 = stepTarget (q.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩) (i, b)}
  let f₀ := S₀.indicator (fun _ ↦ (1 : ℝ))
  have hE_eq : E = (fun ω ↦ (π ω, ω (n + 1))) ⁻¹' S₀ := by
    ext ω
    simp only [E, S₀, π, Set.mem_preimage, Set.mem_ofPred_eq, multiCoord_apply,
      stepTarget_def, frestrictLe_apply, funext_iff]
    refine ⟨fun ⟨h1, h2⟩ j ↦ ?_, fun h ↦ ⟨by simpa using h i, ?_⟩⟩
    · by_cases hj : j = i
      · subst hj; simpa using h1
      · rw [Function.update_of_ne hj, fin2_ne_iff_eq_sub_cl.mp hj]; exact h2
    · have hsub := h (1 - i)
      rwa [Function.update_of_ne (fin2_sub_ne_self_cl i)] at hsub
  have hE_ind : E.indicator (1 : MultiPathSpace 2 → ℝ) = fun ω ↦ f₀ (π ω, ω (n + 1)) :=
    hE_eq ▸ rfl
  have hmap : Measurable (fun ω : MultiPathSpace 2 ↦ (π ω, ω (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hE_int : Integrable (E.indicator (1 : MultiPathSpace 2 → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (by rw [hE_eq]; exact hmap MeasurableSet.of_discrete)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (measurable_frestrictLe n).comap_le hE_int
    (fun _ _ _ ↦ (Integrable.of_bound (hg_sm.mono (measurable_frestrictLe n).comap_le
      ).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (segBranchProb_nonneg hnn _ _ n _)]
        exact segBranchProb_le_one hnn hsum _ _ n _)).integrableOn) ?_
    hg_sm.aestronglyMeasurable).symm
  rintro s ⟨T, hT, rfl⟩ _
  have h_cp : P.map (fun ω ↦ (π ω, ω (n + 1))) = P.map π ⊗ₘ segKernel sel hnn hsum n := by
    dsimp only [P, π]; rw [segMeasure]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hf₀_int : IntegrableOn f₀ (T ×ˢ Set.univ) (P.map π ⊗ₘ segKernel sel hnn hsum n) := by
    rw [← h_cp]
    refine Integrable.integrableOn ((integrable_map_measure
      (measurable_of_countable (f := f₀)).aestronglyMeasurable hmap.aemeasurable).mpr ?_)
    change Integrable (fun ω ↦ f₀ (π ω, ω (n + 1))) P; rwa [← hE_ind]
  rw [← setIntegral_map hT (measurable_of_countable (f := g)).aestronglyMeasurable
      (measurable_frestrictLe n).aemeasurable,
    show ∫ ω in π ⁻¹' T, E.indicator (1 : MultiPathSpace 2 → ℝ) ω ∂P =
      ∫ u in T, ∫ y, f₀ (u, y) ∂segKernel sel hnn hsum n u ∂(P.map π) from by
      rw [hE_ind, show π ⁻¹' T = (fun ω ↦ (π ω, ω (n + 1))) ⁻¹' (T ×ˢ Set.univ) from by
          ext ω; simp,
        ← setIntegral_map (hT.prod .univ)
          (measurable_of_countable (f := f₀)).aestronglyMeasurable hmap.aemeasurable,
        h_cp, Measure.setIntegral_compProd hT .univ hf₀_int]
      simp_rw [setIntegral_univ]]
  refine setIntegral_congr_fun hT fun u _ ↦ ?_
  let y₀ := stepTarget (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (i, b)
  rw [show (fun y ↦ f₀ (u, y)) = ({y₀} : Set (Fin 2 → ℤ)).indicator (fun _ ↦ 1) from by
      ext y; simp only [f₀, S₀, y₀, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff],
    integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one, Measure.real,
    segKernel, Kernel.ofPMF_apply_singleton, segStepPMF_apply, segTransitionProb_stepTarget,
    ENNReal.toReal_ofReal (segBranchProb_nonneg hnn _ _ n (i, b))]

private def altSelection (n : ℕ) (i : Fin 2) : ℝ :=
  if i = activeAlternatingWalker n then 1 else 0

private theorem altSelection_nonneg (n : ℕ) (i : Fin 2) : 0 ≤ altSelection n i := by
  rw [altSelection]; split_ifs <;> norm_num

private theorem altSelection_sum (n : ℕ) : altSelection n 0 + altSelection n 1 = 1 := by
  rw [altSelection, altSelection]
  rcases Fin.exists_fin_two.mp ⟨activeAlternatingWalker n, rfl⟩ with h | h <;> simp [h]

/-- Canonical Ionescu--Tulcea probability measure on `MultiPathSpace 2` for the alternating
two-walker LERRW on `{-1, 0, 1}`. -/
noncomputable def alternatingSegmentMeasure : Measure (MultiPathSpace 2) :=
  segMeasure altSelection altSelection_nonneg altSelection_sum

instance instIsProbabilityMeasureAlternatingSegmentMeasure :
    IsProbabilityMeasure alternatingSegmentMeasure := by
  rw [alternatingSegmentMeasure]; infer_instance

/-- The canonical coordinate process `multiCoord` under `alternatingSegmentMeasure` satisfies
`IsAlternatingSegmentERRW`. -/
theorem isAlternatingSegmentERRW_canonical :
    IsAlternatingSegmentERRW multiCoord alternatingSegmentMeasure where
  measurable_X := measurable_multiCoord
  init_pos := segMeasure_init_pos altSelection altSelection_nonneg altSelection_sum
  step_support n := by
    filter_upwards [segMeasure_mem_segment_ae altSelection altSelection_nonneg altSelection_sum,
      segMeasure_branch_ae altSelection altSelection_nonneg altSelection_sum n] with ω hmem
      ⟨⟨i, b⟩, hp, hy⟩
    have hsel : altSelection n i ≠ 0 := left_ne_zero_of_mul hp
    have hi : i = activeAlternatingWalker n := by
      by_contra hne; simp [altSelection, hne] at hsel
    subst hi
    refine ⟨hmem (n + 1) _, ?_, ?_⟩
    · simp only [multiCoord_apply, hy, stepTarget_def, Function.update_self]
      cases b <;> simp
    · simp only [multiCoord_apply, hy, stepTarget_def,
        Function.update_of_ne (fin2_sub_ne_self_cl _)]
  condProb_right n := by
    dsimp only; rw [alternatingSegmentMeasure]
    exact (segMeasure_condProb_step altSelection altSelection_nonneg altSelection_sum n
      (activeAlternatingWalker n) true).mono fun ω hω ↦ by simpa [altSelection] using hω
  condProb_left n := by
    dsimp only; rw [alternatingSegmentMeasure]
    exact (segMeasure_condProb_step altSelection altSelection_nonneg altSelection_sum n
      (activeAlternatingWalker n) false).mono fun ω hω ↦ by simpa [altSelection] using hω

private noncomputable def randSelection (_n : ℕ) (_i : Fin 2) : ℝ := 1 / 2

private theorem randSelection_nonneg (n : ℕ) (i : Fin 2) : 0 ≤ randSelection n i := by
  rw [randSelection]; norm_num

private theorem randSelection_sum (n : ℕ) : randSelection n 0 + randSelection n 1 = 1 := by
  rw [randSelection, randSelection]; norm_num

/-- Canonical Ionescu--Tulcea probability measure on `MultiPathSpace 2` for the random-selection
two-walker LERRW on `{-1, 0, 1}`. -/
noncomputable def randomSegmentMeasure : Measure (MultiPathSpace 2) :=
  segMeasure randSelection randSelection_nonneg randSelection_sum

instance instIsProbabilityMeasureRandomSegmentMeasure :
    IsProbabilityMeasure randomSegmentMeasure := by
  rw [randomSegmentMeasure]; infer_instance

/-- The canonical coordinate process `multiCoord` under `randomSegmentMeasure` satisfies
`IsRandomSegmentERRW`. -/
theorem isRandomSegmentERRW_canonical :
    IsRandomSegmentERRW multiCoord randomSegmentMeasure where
  measurable_X := measurable_multiCoord
  init_pos := segMeasure_init_pos randSelection randSelection_nonneg randSelection_sum
  step_support n := by
    filter_upwards [segMeasure_mem_segment_ae randSelection randSelection_nonneg randSelection_sum,
      segMeasure_branch_ae randSelection randSelection_nonneg randSelection_sum n] with ω hmem
      ⟨⟨i, b⟩, _, hy⟩
    refine ⟨i, hmem (n + 1) i, ?_, ?_⟩
    · simp only [multiCoord_apply, hy, stepTarget_def, Function.update_self]
      cases b <;> simp
    · simp only [multiCoord_apply, hy, stepTarget_def,
        Function.update_of_ne (fin2_sub_ne_self_cl i)]
  condProb_right n i := by
    rw [randomSegmentMeasure]
    exact (segMeasure_condProb_step randSelection randSelection_nonneg randSelection_sum n i
      true).mono fun ω hω ↦ by simpa [randSelection] using hω
  condProb_left n i := by
    rw [randomSegmentMeasure]
    exact (segMeasure_condProb_step randSelection randSelection_nonneg randSelection_sum n i
      false).mono fun ω hω ↦ by simpa [randSelection] using hω

end Papers.arxiv_2311_08796

end
