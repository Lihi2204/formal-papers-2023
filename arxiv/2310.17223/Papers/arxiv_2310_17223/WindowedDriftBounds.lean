module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17223.WindowedConsistency
public import Papers.arxiv_2310_17223.WindowedCuSum

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional Moment and Drift Lower Bounds (`lemma:LB on Exp`)

This module formalizes the off-diagonal drift penalties `optDriftPenalty` (`J^θ`) and
`actDriftPenalty` (`K_a^θ`), conditional moment upper bounds along the MLE
(`memLp_llrStep_mle_Ppost`, `condExp_llrStep_mle_le_maxKL`, `condExp_llrStep_mle_sq_le`),
the repaired conditional drift lower bounds `lem_lb_exp_repaired_mem` /
`lem_lb_exp_repaired_notMem` (`lemma:LB on Exp`, `paper.tex:755-826`), and positivity for large `q`
(`lem_lb_exp_pos_of_large_q`). All results hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».minCrossLLROpt`, `Papers.«arxiv-2310.17223».optDriftPenalty`,
  `Papers.«arxiv-2310.17223».minCrossLLR`, `Papers.«arxiv-2310.17223».actDriftPenalty`:
  off-diagonal worst-case cross-LLR means and drift penalties `J^θ`, `K_a^θ`.
* `Papers.«arxiv-2310.17223».condExp_llrStep_mle_le_maxKL`,
  `Papers.«arxiv-2310.17223».condExp_llrStep_mle_sq_le`: conditional mean and `L²` upper bounds.
* `Papers.«arxiv-2310.17223».lem_lb_exp_repaired_mem`,
  `Papers.«arxiv-2310.17223».lem_lb_exp_repaired_notMem`,
  `Papers.«arxiv-2310.17223».lem_lb_exp_pos_of_large_q`: repaired drift lower bounds and
  positivity for large `q`.
-/

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

section DriftBounds

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

/-- Worst-case off-diagonal optimal cross-LLR mean `min_{u ≠ θ} B_{a^*(u)}(θ, u)` (`paper.tex:766`).
-/
noncomputable def minCrossLLROpt (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (θ : Θ) : ℝ :=
  (Finset.univ.erase θ).inf'
    (let ⟨u, hu⟩ := exists_ne θ; ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩)
    fun u ↦ crossLLRMean M θ u (optAction M u)

/-- Definitional formula for `minCrossLLROpt`. -/
theorem minCrossLLROpt_def (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (θ : Θ) :
    minCrossLLROpt M θ = (Finset.univ.erase θ).inf'
      (let ⟨u, hu⟩ := exists_ne θ; ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩)
      fun u ↦ crossLLRMean M θ u (optAction M u) := by rfl

/-- `minCrossLLROpt M θ ≤ crossLLRMean M θ u (optAction M u)` for every `u ≠ θ`. -/
theorem minCrossLLROpt_le (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (θ : Θ) {u : Θ} (hu : u ≠ θ) :
    minCrossLLROpt M θ ≤ crossLLRMean M θ u (optAction M u) :=
  Finset.inf'_le (fun u ↦ crossLLRMean M θ u (optAction M u))
    (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)

/-- Under `SupportEquiv` and `AssumpA1Cross`, `minCrossLLROpt M θ ≤ maxKL M θ`. -/
theorem minCrossLLROpt_le_maxKL {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (hsupp : M.SupportEquiv)
    (hA1c : AssumpA1Cross M) (θ : Θ) : minCrossLLROpt M θ ≤ maxKL M θ :=
  let ⟨_, hu⟩ := exists_ne θ
  (minCrossLLROpt_le M θ hu).trans (crossLLRMean_optAction_le_maxKL hsupp hA1c θ _)

/-- Off-diagonal drift penalty `J^θ := (|Θ| - 1) (I^θ - min_{u ≠ θ} B_{a^*(u)}(θ, u))`
(`paper.tex:766`). -/
noncomputable def optDriftPenalty (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (θ : Θ) : ℝ :=
  ((Fintype.card Θ : ℝ) - 1) * (maxKL M θ - minCrossLLROpt M θ)

/-- Definitional formula for `optDriftPenalty`. -/
theorem optDriftPenalty_def (M : DensityModel lam 𝔸 Θ) [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (θ : Θ) :
    optDriftPenalty M θ =
      ((Fintype.card Θ : ℝ) - 1) * (maxKL M θ - minCrossLLROpt M θ) := by rfl

/-- Under `SupportEquiv` and `AssumpA1Cross`, `0 ≤ optDriftPenalty M θ`. -/
theorem optDriftPenalty_nonneg {M : DensityModel lam 𝔸 Θ} [Fintype 𝔸] [Nonempty 𝔸]
    [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ] (hsupp : M.SupportEquiv)
    (hA1c : AssumpA1Cross M) (θ : Θ) : 0 ≤ optDriftPenalty M θ :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Fintype.one_lt_card.le))
    (sub_nonneg.mpr (minCrossLLROpt_le_maxKL hsupp hA1c θ))

/-- Worst-case off-diagonal cross-LLR mean `min_{u ≠ θ} B_a(θ, u)` (`paper.tex:767`). -/
noncomputable def minCrossLLR (M : DensityModel lam 𝔸 Θ) [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] (θ : Θ) (a : 𝔸) : ℝ :=
  (Finset.univ.erase θ).inf'
    (let ⟨u, hu⟩ := exists_ne θ; ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩)
    fun u ↦ crossLLRMean M θ u a

/-- Definitional formula for `minCrossLLR`. -/
theorem minCrossLLR_def (M : DensityModel lam 𝔸 Θ) [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] (θ : Θ) (a : 𝔸) :
    minCrossLLR M θ a = (Finset.univ.erase θ).inf'
      (let ⟨u, hu⟩ := exists_ne θ; ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩)
      fun u ↦ crossLLRMean M θ u a := by rfl

/-- `minCrossLLR M θ a ≤ crossLLRMean M θ u a` for every `u ≠ θ`. -/
theorem minCrossLLR_le (M : DensityModel lam 𝔸 Θ) [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] (θ : Θ) (a : 𝔸) {u : Θ} (hu : u ≠ θ) :
    minCrossLLR M θ a ≤ crossLLRMean M θ u a :=
  Finset.inf'_le (fun u ↦ crossLLRMean M θ u a) (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)

/-- Under `SupportEquiv` and `AssumpA1Cross`, `minCrossLLR M θ a ≤ klStep M θ a`. -/
theorem minCrossLLR_le_klStep {M : DensityModel lam 𝔸 Θ} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M) (θ : Θ) (a : 𝔸) :
    minCrossLLR M θ a ≤ klStep M θ a :=
  let ⟨_, hu⟩ := exists_ne θ
  (minCrossLLR_le M θ a hu).trans (crossLLRMean_le_klStep hsupp hA1c θ _ a)

/-- Action-wise off-diagonal drift penalty `K_a^θ := (|Θ| - 1) (I_a^θ - min_{u ≠ θ} B_a(θ, u))`
(`paper.tex:767`). -/
noncomputable def actDriftPenalty (M : DensityModel lam 𝔸 Θ) [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] (θ : Θ) (a : 𝔸) : ℝ :=
  ((Fintype.card Θ : ℝ) - 1) * (klStep M θ a - minCrossLLR M θ a)

/-- Definitional formula for `actDriftPenalty`. -/
theorem actDriftPenalty_def (M : DensityModel lam 𝔸 Θ) [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] (θ : Θ) (a : 𝔸) :
    actDriftPenalty M θ a =
      ((Fintype.card Θ : ℝ) - 1) * (klStep M θ a - minCrossLLR M θ a) := by rfl

/-- Under `SupportEquiv` and `AssumpA1Cross`, `0 ≤ actDriftPenalty M θ a`. -/
theorem actDriftPenalty_nonneg {M : DensityModel lam 𝔸 Θ} [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M) (θ : Θ) (a : 𝔸) :
    0 ≤ actDriftPenalty M θ a :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Fintype.one_lt_card.le))
    (sub_nonneg.mpr (minCrossLLR_le_klStep hsupp hA1c θ a))

/-- Under `AssumpA1Cross M`, `llrStep M (mleθ M A w n ω) A n ω` belongs to `L²(Ppost M ν θ A)` for
every `ν ≤ n` and `w < n`. -/
theorem memLp_llrStep_mle_Ppost [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    {M : DensityModel lam 𝔸 Θ} (hA1c : AssumpA1Cross M) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    {w ν n : ℕ} (hνn : ν ≤ n) (hwn : w < n) :
    MemLp (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω) 2 (Ppost M ν θ A) := by
  rw [assumpA1Cross_iff] at hA1c; obtain ⟨V, hV⟩ := hA1c
  refine (memLp_two_iff_integrable_sq ((measurable_llrStep_mle M A hwn).mono
    ((obsFiltration 𝓧).le n) le_rfl).aestronglyMeasurable).mpr ?_
  let φ : Θ → 𝔸 → 𝓧 → ℝ := fun u a x ↦ Real.log (M.fPost u a x / M.fPre a x) ^ 2
  have hint := integrable_mle_step (M.postStepLaw ν θ) M A hwn φ
    (fun u a ↦ (((M.measurable_fPost u a).div (M.measurable_fPre a)).log).pow_const 2) fun u a ↦ by
      rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hνn)]
      exact (hV θ u a).1
  rw [show (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω ^ 2) = fun ω ↦
      φ (mleθ M A w n ω) (A.act n ω) (obs n ω) from
    funext fun ω ↦ by dsimp only [φ]; rw [llrStep_apply], Ppost_def]; exact hint

/-- Under `AssumpA1Cross M`, `llrStep M (mleθ M A w n ω) A n ω` is `Ppost M ν θ A`-integrable for
`ν ≤ n` and `w < n`. -/
theorem integrable_llrStep_mle [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    {M : DensityModel lam 𝔸 Θ} (hA1c : AssumpA1Cross M) (θ : Θ) (A : ControlPolicy 𝓧 𝔸)
    {w ν n : ℕ} (hνn : ν ≤ n) (hwn : w < n) :
    Integrable (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω) (Ppost M ν θ A) :=
  (memLp_llrStep_mle_Ppost hA1c θ A hνn hwn).integrable one_le_two

/-- Under `SupportEquiv` and `AssumpA1Cross`, the one-step conditional drift of `llrStep` along
`mleθ` given `obsFiltration 𝓧 (n - 1)` is at most `maxKL M θ` (`1 ≤ w`, `ν ≤ n`, `w < n`). -/
theorem condExp_llrStep_mle_le_maxKL [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {w ν n : ℕ} (hw : 1 ≤ w) (hνn : ν ≤ n) (hwn : w < n) :
    (Ppost M ν θ A)[fun ω ↦ llrStep M (mleθ M A w n ω) A n ω |
        obsFiltration 𝓧 (n - 1)] ≤ᵐ[Ppost M ν θ A] fun _ ↦ maxKL M θ := by
  let φ : Θ → 𝔸 → 𝓧 → ℝ := fun u a x ↦ Real.log (M.fPost u a x / M.fPre a x)
  have hce := (integrable_and_condExp_mle_step_obsFiltration (M.postStepLaw ν θ) M A hw hwn φ
    (fun u a ↦ ((M.measurable_fPost u a).div (M.measurable_fPre a)).log) fun u a ↦ by
      rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hνn)]
      exact (memLp_and_integrable_log_of_assumpA1Cross hA1c θ u a).2).2
  rw [← Ppost_def] at hce
  rw [show (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω) = fun ω ↦
      φ (mleθ M A w n ω) (A.act n ω) (obs n ω) from funext fun ω ↦ by rw [llrStep_apply]]
  filter_upwards [hce] with ω hω
  rw [hω]; simp only [DensityModel.postStepLaw_apply, not_lt.mpr hνn, ↓reduceIte, φ]
  simp_rw [← crossLLRMean_def]
  rw [sum_indicator_eq (mleθ M A w n) (fun u ω' ↦ crossLLRMean M θ u (A.act n ω')) ω]
  exact (crossLLRMean_le_klStep hsupp hA1c θ _ _).trans (klStep_le_maxKL M θ _)

/-- Under a uniform cross-second-moment bound `V`, the conditional second moment of `llrStep` along
`mleθ` given `obsFiltration 𝓧 (n - 1)` is at most `V` (`1 ≤ w`, `ν ≤ n`, `w < n`). -/
theorem condExp_llrStep_mle_sq_le [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    {M : DensityModel lam 𝔸 Θ} {V : ℝ}
    (hV : ∀ θ u a,
      Integrable (fun x ↦ Real.log (M.fPost u a x / M.fPre a x) ^ 2) (M.postStepMeasure θ a) ∧
      ∫ x, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a) < V)
    (θ : Θ) (A : ControlPolicy 𝓧 𝔸) {w ν n : ℕ} (hw : 1 ≤ w) (hνn : ν ≤ n) (hwn : w < n) :
    (Ppost M ν θ A)[fun ω ↦ llrStep M (mleθ M A w n ω) A n ω ^ 2 |
        obsFiltration 𝓧 (n - 1)] ≤ᵐ[Ppost M ν θ A] fun _ ↦ V := by
  let φ : Θ → 𝔸 → 𝓧 → ℝ := fun u a x ↦ Real.log (M.fPost u a x / M.fPre a x) ^ 2
  have hce := (integrable_and_condExp_mle_step_obsFiltration (M.postStepLaw ν θ) M A hw hwn φ
    (fun u a ↦ (((M.measurable_fPost u a).div (M.measurable_fPre a)).log).pow_const 2) fun u a ↦ by
      rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hνn)]
      exact (hV θ u a).1).2
  rw [← Ppost_def] at hce
  rw [show (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω ^ 2) = fun ω ↦
      φ (mleθ M A w n ω) (A.act n ω) (obs n ω) from
    funext fun ω ↦ by dsimp only [φ]; rw [llrStep_apply]]
  filter_upwards [hce] with ω hω
  rw [hω]; simp only [DensityModel.postStepLaw_apply, not_lt.mpr hνn, ↓reduceIte]
  rw [sum_indicator_eq (mleθ M A w n)
    (fun u ω' ↦ ∫ y, φ u (A.act n ω') y ∂(M.postStepMeasure θ (A.act n ω'))) ω]
  exact (hV θ (mleθ M A w n ω) (A.act n ω)).2.le

private lemma condExp_lower_of_sub_indicator {Ω : Type*} {m₀ m₁ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm₀₁ : m₀ ≤ m₁) (hm₁ : m₁ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E) {hi lo C : ℝ} (hlo_hi : lo ≤ hi)
    (hf_mid : (fun ω ↦ hi - (hi - lo) * E.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[P] P[f | m₁])
    (hE_m0 : P[E.indicator (fun _ ↦ (1 : ℝ)) | m₀] ≤ᵐ[P] fun _ ↦ C) :
    (fun _ ↦ hi - (hi - lo) * C) ≤ᵐ[P] P[f | m₀] := by
  let g : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g P := (integrable_const 1).indicator hE
  filter_upwards [condExp_condExp_of_le (μ := P) (f := f) hm₀₁ hm₁,
    condExp_mono ((integrable_const hi).sub (hg_int.const_mul _)) integrable_condExp hf_mid
      (m := m₀), condExp_sub (integrable_const hi) (hg_int.smul (hi - lo)) m₀,
    condExp_smul (hi - lo) g m₀ (μ := P),
    condExp_const (μ := P) (hm₀₁.trans hm₁) hi |>.eventuallyEq, hE_m0]
      with ω ht hm hsub hsm hc he
  rw [← ht]; refine le_trans ?_ hm
  change hi - (hi - lo) * C ≤ P[(fun _ ↦ hi) - (hi - lo) • g | m₀] ω
  rw [hsub, Pi.sub_apply, hc, hsm, Pi.smul_apply, smul_eq_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hlo_hi)) hi

/-- **Repaired Lemma 4 (exploration case `n ∈ 𝒩`, `lemma:LB on Exp`, `paper.tex:755-826`)**:
for `1 ≤ w`, `1 ≤ ν`, and `ν + 2 * w ≤ n` with `n ∈ 𝒩`, conditioning
`llrStep M (mleθ M A* w n) A* n` on `obsFiltration 𝓧 (n - w - 2)` under
`Ppost M ν θ (wccPolicy M w 𝒩)` yields the exploration drift lower bound. -/
theorem lem_lb_exp_repaired_mem [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    {w q ν n : ℕ} (hw : 1 ≤ w) (hν : 1 ≤ ν) (hn : ν + 2 * w ≤ n)
    {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩) (θ : Θ) (hn𝒩 : n ∈ 𝒩) :
    let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
    (fun _ ↦ (Fintype.card 𝔸 : ℝ)⁻¹ *
      ∑ a : 𝔸, (klStep M θ a - actDriftPenalty M θ a * maxBhatCoeff M ^ q)) ≤ᵐ[
        Ppost M ν θ A]
      (Ppost M ν θ A)[fun ω ↦ llrStep M (mleθ M A w n ω) A n ω |
        obsFiltration 𝓧 (n - w - 2)] := by
  dsimp only; let A := wccPolicy (𝓧 := 𝓧) M w 𝒩; let P := Ppost M ν θ A
  let E : Set (PathSpace 𝓧) := {ω | mleθ M A w n ω ≠ θ}
  have hE_meas : MeasurableSet E :=
    (preRandSigma_le (n - 1) _ (measurableSet_mleθ_eq_preRandSigma M A (by omega) θ)).compl
  have hcons := lem_cons_repaired hsupp A hw hν hn h𝒩 θ fun m hm ↦
    ⟨unifAction 𝔸, measurable_unifAction, map_unifAction_uniform, Eventually.of_forall fun ω ↦
      wccPolicy_act_of_le_or_mem M w 𝒩 (by have := h𝒩.le_of_mem hm; omega) (Or.inr hm) ω⟩
  let φ : Θ → 𝔸 → 𝓧 → ℝ := fun u a x ↦ Real.log (M.fPost u a x / M.fPre a x)
  have hφ_meas (u : Θ) (a : 𝔸) : Measurable (φ u a) :=
    ((M.measurable_fPost u a).div (M.measurable_fPre a)).log
  have hφ_int (u : Θ) (a : 𝔸) : Integrable (φ u a) (M.postStepLaw ν θ n a) := by
    rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    exact (memLp_and_integrable_log_of_assumpA1Cross hA1c θ u a).2
  have hfn : (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω) =
      fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω) := funext fun ω ↦ by rw [llrStep_apply]
  have hce_u (u : Θ) : P[fun ω' ↦ φ u (A.act n ω') (obs n ω') | preRandSigma 𝓧 (n - 1)] =ᵐ[P]
      fun _ ↦ (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, crossLLRMean M θ u a := by
    have h := condExp_step_eq_uniform_of_law (M.postStepLaw ν θ) A (n - 1) le_rfl (unifAction 𝔸)
      measurable_unifAction map_unifAction_uniform (Eventually.of_forall fun ω ↦ by
        rw [show n - 1 + 1 = n by omega]
        exact wccPolicy_act_of_le_or_mem M w 𝒩 (by omega) (Or.inr hn𝒩) ω) (φ u) (hφ_meas u)
      (fun a ↦ by rw [show n - 1 + 1 = n by omega]; exact hφ_int u a)
    simpa only [← Ppost_def, show n - 1 + 1 = n by omega, DensityModel.postStepLaw_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ n < ν), φ, ← crossLLRMean_def] using h
  have hce_mid := condExp_mle_step_of_condExp (M.postStepLaw ν θ) M A (by omega : 1 ≤ n)
    (preRandSigma_le (n - 1)) (measurableSet_mleθ_eq_preRandSigma M A (w := w) (by omega)) φ
    hφ_meas hφ_int (fun u _ ↦ (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, crossLLRMean M θ u a)
    (fun u ↦ by rw [← Ppost_def]; exact hce_u u)
  rw [← Ppost_def] at hce_mid
  let hi := (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, klStep M θ a
  let lo := (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, minCrossLLR M θ a
  have hf_mid : (fun ω ↦ hi - (hi - lo) * E.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[P]
      P[fun ω ↦ llrStep M (mleθ M A w n ω) A n ω | preRandSigma 𝓧 (n - 1)] := by
    rw [hfn]; filter_upwards [hce_mid] with ω hω
    rw [hω, sum_indicator_eq (mleθ M A w n)
      (fun u _ ↦ (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, crossLLRMean M θ u a) ω]
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem, mul_one, sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ ↦ minCrossLLR_le M θ a hmem) (by positivity)
    · rw [Set.indicator_of_notMem hmem, mul_zero, sub_zero, not_ne_iff.mp hmem]
      simp_rw [crossLLRMean_self hsupp hA1c.to_assumpA1 θ]; rfl
  have hfin := condExp_lower_of_sub_indicator
    (((obsFiltration 𝓧).mono (by omega : n - w - 2 ≤ n - 2)).trans
      ((obsFiltration_le_preRandSigma_succ (n - 2)).trans_eq (by congr 1; omega)))
    (preRandSigma_le (n - 1)) hE_meas (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ ↦ minCrossLLR_le_klStep hsupp hA1c θ a) (by positivity))
    hf_mid hcons
  have halg : hi - (hi - lo) * (((Fintype.card Θ : ℝ) - 1) * maxBhatCoeff M ^ q) =
      (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸,
        (klStep M θ a - actDriftPenalty M θ a * maxBhatCoeff M ^ q) := by
    dsimp only [hi, lo]; simp_rw [actDriftPenalty_def]; rw [Finset.sum_sub_distrib]
    rw [show ∑ a : 𝔸, ((Fintype.card Θ : ℝ) - 1) * (klStep M θ a - minCrossLLR M θ a) *
          maxBhatCoeff M ^ q = ((∑ a : 𝔸, klStep M θ a) - ∑ a : 𝔸, minCrossLLR M θ a) *
          (((Fintype.card Θ : ℝ) - 1) * maxBhatCoeff M ^ q) from by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by ring]
    ring
  exact halg ▸ hfin

/-- **Repaired Lemma 4 (exploitation case `n ∉ 𝒩`, `lemma:LB on Exp`, `paper.tex:755-826`)**:
for `1 ≤ w`, `1 ≤ ν`, and `ν + 2 * w ≤ n` with `n ∉ 𝒩`, conditioning
`llrStep M (mleθ M A* w n) A* n` on `obsFiltration 𝓧 (n - w - 2)` under
`Ppost M ν θ (wccPolicy M w 𝒩)` yields the exploitation drift lower bound. -/
theorem lem_lb_exp_repaired_notMem [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [DecidableEq Θ] [Nontrivial Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (hA1c : AssumpA1Cross M)
    {w q ν n : ℕ} (hw : 1 ≤ w) (hν : 1 ≤ ν) (hn : ν + 2 * w ≤ n)
    {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩) (θ : Θ) (hn𝒩 : n ∉ 𝒩) :
    let A := wccPolicy (𝓧 := 𝓧) M w 𝒩
    (fun _ ↦ maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q) ≤ᵐ[Ppost M ν θ A]
      (Ppost M ν θ A)[fun ω ↦ llrStep M (mleθ M A w n ω) A n ω |
        obsFiltration 𝓧 (n - w - 2)] := by
  dsimp only; let A := wccPolicy (𝓧 := 𝓧) M w 𝒩; let P := Ppost M ν θ A
  let E : Set (PathSpace 𝓧) := {ω | mleθ M A w n ω ≠ θ}
  have hE_meas : MeasurableSet E :=
    (preRandSigma_le (n - 1) _ (measurableSet_mleθ_eq_preRandSigma M A (by omega) θ)).compl
  have hcons := lem_cons_repaired hsupp A hw hν hn h𝒩 θ fun m hm ↦
    ⟨unifAction 𝔸, measurable_unifAction, map_unifAction_uniform, Eventually.of_forall fun ω ↦
      wccPolicy_act_of_le_or_mem M w 𝒩 (by have := h𝒩.le_of_mem hm; omega) (Or.inr hm) ω⟩
  let φ : Θ → 𝔸 → 𝓧 → ℝ := fun u a x ↦ Real.log (M.fPost u a x / M.fPre a x)
  have hφ_meas (u : Θ) (a : 𝔸) : Measurable (φ u a) :=
    ((M.measurable_fPost u a).div (M.measurable_fPre a)).log
  have hφ_int (u : Θ) (a : 𝔸) : Integrable (φ u a) (M.postStepLaw ν θ n a) := by
    rw [DensityModel.postStepLaw_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    exact (memLp_and_integrable_log_of_assumpA1Cross hA1c θ u a).2
  have hfn : (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω) =
      fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω) := funext fun ω ↦ by rw [llrStep_apply]
  have hce_mid := (integrable_and_condExp_mle_step_obsFiltration (M.postStepLaw ν θ) M A hw
    (by omega : w < n) φ hφ_meas hφ_int).2
  rw [← Ppost_def] at hce_mid; let hi := maxKL M θ; let lo := minCrossLLROpt M θ
  have hf_mid : (fun ω ↦ hi - (hi - lo) * E.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[P]
      P[fun ω ↦ llrStep M (mleθ M A w n ω) A n ω | obsFiltration 𝓧 (n - 1)] := by
    rw [hfn]; filter_upwards [hce_mid] with ω hω
    rw [hω]; simp only [DensityModel.postStepLaw_apply, not_lt.mpr (by omega : ν ≤ n), ↓reduceIte,
      φ]; simp_rw [← crossLLRMean_def]
    rw [sum_indicator_eq (mleθ M A w n) (fun u ω' ↦ crossLLRMean M θ u (A.act n ω')) ω,
      wccPolicy_act_of_gt_of_notMem M hw (by omega : w < n) hn𝒩 ω]
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem, mul_one, sub_sub_cancel]; exact minCrossLLROpt_le M θ hmem
    · rw [Set.indicator_of_notMem hmem, mul_zero, sub_zero, not_ne_iff.mp hmem,
        crossLLRMean_self hsupp hA1c.to_assumpA1 θ, klStep_optAction]
  exact (show hi - (hi - lo) * (((Fintype.card Θ : ℝ) - 1) * maxBhatCoeff M ^ q) =
    maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q from by
      dsimp only [hi, lo]; rw [optDriftPenalty_def]; ring) ▸ condExp_lower_of_sub_indicator
    ((obsFiltration 𝓧).mono (by omega : n - w - 2 ≤ n - 1)) ((obsFiltration 𝓧).le (n - 1))
    hE_meas (minCrossLLROpt_le_maxKL hsupp hA1c θ) hf_mid hcons

/-- For sufficiently large `q`, both drift lower bounds in `lem_lb_exp_repaired_mem` and
`lem_lb_exp_repaired_notMem` are strictly positive uniformly in `θ : Θ` under `AssumpA2` and
`AssumpA3` (`paper.tex:770, 813-826`). -/
theorem lem_lb_exp_pos_of_large_q [Fintype 𝔸] [Nonempty 𝔸] [Fintype Θ] [DecidableEq Θ]
    [Nontrivial Θ] {M : DensityModel lam 𝔸 Θ} (hA2 : AssumpA2 M) (hA3 : AssumpA3 M) :
    ∃ Q₀ : ℕ, ∀ θ : Θ, ∀ q : ℕ, Q₀ ≤ q →
      0 < maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q ∧
        0 < (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸,
          (klStep M θ a - actDriftPenalty M θ a * maxBhatCoeff M ^ q) := by
  obtain ⟨hρ_nn, _⟩ := maxBhatCoeff_bounds M
  have hρ_tend : Tendsto (fun q : ℕ ↦ maxBhatCoeff M ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn (maxBhatCoeff_lt_one hA3)
  have hlin (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) :
      ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 0 < c₁ - c₂ * maxBhatCoeff M ^ q :=
    Filter.eventually_atTop.mp <|
      (show Tendsto (fun q : ℕ ↦ c₁ - c₂ * maxBhatCoeff M ^ q) atTop (𝓝 c₁) by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hρ_tend)).eventually
        (lt_mem_nhds hc₁)
  have hQθ : ∀ θ : Θ, ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      0 < maxKL M θ - optDriftPenalty M θ * maxBhatCoeff M ^ q ∧
        0 < (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸,
          (klStep M θ a - actDriftPenalty M θ a * maxBhatCoeff M ^ q) := fun θ ↦ by
    obtain ⟨Q₁, hQ₁⟩ := hlin (maxKL M θ) (optDriftPenalty M θ) (maxKL_pos_of_assumpA2 hA2 θ)
    obtain ⟨a₀, ha₀⟩ := (assumpA2_iff M).mp hA2 θ
    have hsum_pos : 0 < ∑ a : 𝔸, klStep M θ a :=
      ha₀.trans_le (Finset.single_le_sum (fun a _ ↦ klStep_nonneg M θ a) (Finset.mem_univ a₀))
    obtain ⟨Q₂, hQ₂⟩ := hlin ((Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, klStep M θ a)
      ((Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, actDriftPenalty M θ a)
      (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hsum_pos)
    refine ⟨max Q₁ Q₂, fun q hq ↦ ⟨hQ₁ q ((le_max_left _ _).trans hq), ?_⟩⟩
    rw [show (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸,
        (klStep M θ a - actDriftPenalty M θ a * maxBhatCoeff M ^ q) =
      (Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, klStep M θ a -
        ((Fintype.card 𝔸 : ℝ)⁻¹ * ∑ a : 𝔸, actDriftPenalty M θ a) * maxBhatCoeff M ^ q by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, mul_assoc]]
    exact hQ₂ q ((le_max_right _ _).trans hq)
  choose Q hQ using hQθ
  exact ⟨Finset.univ.sup Q, fun θ q hq ↦ hQ θ q ((Finset.le_sup (Finset.mem_univ θ)).trans hq)⟩

end DriftBounds

end Papers.arxiv_2310_17223
