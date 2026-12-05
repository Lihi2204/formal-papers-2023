module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Karim Dahia, Bruno Hérissé,
   Frédéric Jean, "Dual Particle Output Feedback Control based on Lyapunov drifts for nonlinear
   syst", arXiv:2303.14094 (v1), https://arxiv.org/abs/2303.14094v1, DOI:
   https://doi.org/10.1109/CDC.2018.8619640. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14094.System
public import PaperLib.Probability.MarkovChain.FosterLyapunovDrift
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Perfect-Information Foster–Lyapunov Drift (Proposition 1)

This module formalizes Section 5.1 (`Foster-Lyapunov drift in case of perfect information`,
lines 241–291) of Flayac, Dahia, Hérissé, and Jean (`arXiv:2303.14094v1`):

* Admissible state-feedback policies `\alpha : \mathbb{R}^{n_x} \to \mathbb{R}^{n_u}` with
  `\alpha(x) \in \mathbb{U}_0`.
* The closed-loop Markov transition kernel for `X_{k+1} = f(X_k, \alpha(X_k), \xi_k)`
  (`(\ref{sys_dyn_perfect_info})`).
* Geometric Foster–Lyapunov drift instantiation via `ProbabilityTheory.Kernel.HasGeometricDrift`
  and **Proposition 1** (`\label{prop_drift}`, lines 277–285) along the canonical Markov chain path
  law `TauCeti.Probability.markovChainLaw`.
* Markov, state-norm, and monotone radial concentration tail bounds (`sample.tex` line 289).

## Main declarations

* `Papers.arxiv_2303_14094.IsAdmissibleFeedbackPolicy`: state-feedback admissibility
  `\forall x, \alpha(x) \in U_0`.
* `Papers.arxiv_2303_14094.closedLoopKernel`: perfect-information closed-loop Markov kernel.
* `Papers.arxiv_2303_14094.closedLoopKernel_hasGeometricDrift`: bridge to
  `ProbabilityTheory.Kernel.HasGeometricDrift`.
* `Papers.arxiv_2303_14094.prop_drift`: Proposition 1 multi-step geometric
  drift expectation bound `E_x[V(X_k)] \le \lambda^k V(x) + b (1 - \lambda)^{-1}`.
* `Papers.arxiv_2303_14094.prop_drift_concentration`,
  `Papers.arxiv_2303_14094.prop_drift_norm_concentration`,
  `Papers.arxiv_2303_14094.prop_drift_radial_concentration`: Lyapunov and norm tail bounds.

## Source correspondence

* `sample.tex`: Section 5.1 (lines 241–291), equation
  `(\ref{sys_dyn_perfect_info})`, and Proposition 1 (`\label{prop_drift}`, lines 277–285).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2303_14094

section PerfectInfoDrift

variable {nx nu nxi : ℕ}

/-- Admissibility of a time-homogeneous state-feedback control policy `\alpha : \mathbb{R}^{n_x}
\to \mathbb{R}^{n_u}`: `\forall x, \alpha(x) \in U_0` (`sample.tex` line 247). -/
def IsAdmissibleFeedbackPolicy
    {nx nu : ℕ} (U0 : Set (StateVec nu)) (α : StateVec nx → StateVec nu) : Prop :=
  ∀ x : StateVec nx, α x ∈ U0

@[simp]
theorem isAdmissibleFeedbackPolicy_iff
    {nx nu : ℕ} (U0 : Set (StateVec nu)) (α : StateVec nx → StateVec nu) :
    IsAdmissibleFeedbackPolicy U0 α ↔ ∀ x : StateVec nx, α x ∈ U0 :=
  Iff.rfl

/-- Closed-loop transition kernel on `ℝ^{n_x}` for `X_{k+1} = f(X_k, \alpha(X_k), \xi_k)`
(`(\ref{sys_dyn_perfect_info})`), obtained by pulling `controlledTransitionKernel f pXi` back along
`x \mapsto (x, \alpha(x))`. -/
noncomputable def closedLoopKernel
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (pXi : Measure (StateVec nxi)) (α : StateVec nx → StateVec nu) (hα : Measurable α) :
    Kernel (StateVec nx) (StateVec nx) :=
  (controlledTransitionKernel f pXi).comap
    (fun x : StateVec nx => (x, α x)) (measurable_id.prodMk hα)

/-- Definitional unfolding of `closedLoopKernel`. -/
theorem closedLoopKernel_def
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (pXi : Measure (StateVec nxi)) (α : StateVec nx → StateVec nu) (hα : Measurable α) :
    closedLoopKernel f pXi α hα =
      (controlledTransitionKernel f pXi).comap
        (fun x : StateVec nx => (x, α x)) (measurable_id.prodMk hα) := by
  rw [closedLoopKernel]

/-- Evaluation of `closedLoopKernel` at a state `x : ℝ^{n_x}`. -/
@[simp]
theorem closedLoopKernel_apply
    (f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx)
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    (pXi : Measure (StateVec nxi)) [IsProbabilityMeasure pXi]
    (α : StateVec nx → StateVec nu) (hα : Measurable α) (x : StateVec nx) :
    closedLoopKernel f pXi α hα x = pXi.map (fun ξ => f x (α x) ξ) := by
  rw [closedLoopKernel_def, Kernel.comap_apply,
    controlledTransitionKernel_apply f hf pXi x (α x)]

/-- `closedLoopKernel` is a Markov kernel whenever `f` and `α` are measurable and `pXi` is a
probability measure. -/
theorem isMarkovKernel_closedLoopKernel
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    (pXi : Measure (StateVec nxi)) [IsProbabilityMeasure pXi]
    {α : StateVec nx → StateVec nu} (hα : Measurable α) :
    IsMarkovKernel (closedLoopKernel f pXi α hα) where
  isProbabilityMeasure x := by
    rw [closedLoopKernel_apply f hf pXi α hα x]
    exact (Measure.isProbabilityMeasure_map_iff
      (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable).mpr
      inferInstance

/-- Under `0 < b` and `sSup (g '' C) = b`, the set `C` is necessarily nonempty because in `ℝ`,
`sSup ∅ = 0 ≠ b`. -/
theorem nonempty_returnSet_of_sSup_eq_pos
    {α : Type*} {g : α → ℝ} {C : Set α} {b : ℝ}
    (hb : 0 < b) (hbSup : sSup (g '' C) = b) :
    C.Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  rw [hEmpty, Set.image_empty, Real.sSup_empty] at hbSup
  linarith

/-- If `C` is compact and `g` is continuous on `C`, then `g '' C` is bounded above. -/
theorem bddAbove_image_of_isCompact {α : Type*} [TopologicalSpace α] {g : α → ℝ} {C : Set α}
    (hC : IsCompact C) (hg : ContinuousOn g C) :
    BddAbove (g '' C) :=
  (hC.image_of_continuousOn hg).bddAbove

/-- Bridge from the hypotheses of Proposition 1 to
`ProbabilityTheory.Kernel.HasGeometricDrift` on `closedLoopKernel`. -/
theorem closedLoopKernel_hasGeometricDrift
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    {pXi : Measure (StateVec nxi)} [IsProbabilityMeasure pXi]
    {b lamMin : ℝ} (hb : 0 < b) (hLamMin0 : 0 ≤ lamMin) (hLamMin1 : lamMin < 1)
    {V : StateVec nx → ℝ} (hVmeas : Measurable V) (hVnonneg : ∀ x, 0 ≤ V x)
    {C : Set (StateVec nx)} {α : StateVec nx → StateVec nu} (hα : Measurable α)
    (hInt : ∀ x, Integrable (fun ξ => V (f x (α x) ξ)) pXi)
    (hDriftOut : ∀ x ∉ C, ∫ ξ, V (f x (α x) ξ) ∂pXi ≤ lamMin * V x)
    (hBdd : BddAbove ((fun x => ∫ ξ, V (f x (α x) ξ) ∂pXi) '' C))
    (hbSup : sSup ((fun x => ∫ ξ, V (f x (α x) ξ) ∂pXi) '' C) = b) :
    ProbabilityTheory.Kernel.HasGeometricDrift
      (closedLoopKernel f pXi α hα) V C lamMin b := by
  have hStepMeas : ∀ x : StateVec nx, Measurable (fun ξ => f x (α x) ξ) := fun x =>
    hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hKernelInt : ∀ x : StateVec nx, Integrable V (closedLoopKernel f pXi α hα x) := fun x => by
    rw [closedLoopKernel_apply f hf pXi α hα x]
    exact (integrable_map_measure hVmeas.aestronglyMeasurable
      (hStepMeas x).aemeasurable).mpr (hInt x)
  have hKernelIntegral : ∀ x : StateVec nx,
      ∫ y, V y ∂closedLoopKernel f pXi α hα x = ∫ ξ, V (f x (α x) ξ) ∂pXi := fun x => by
    rw [closedLoopKernel_apply f hf pXi α hα x,
      integral_map (hStepMeas x).aemeasurable hVmeas.aestronglyMeasurable]
  rw [ProbabilityTheory.Kernel.hasGeometricDrift_iff]
  refine ⟨hVnonneg, hLamMin0, hLamMin1, hb.le, ?_, ?_⟩
  · intro x hx
    refine ⟨hKernelInt x, ?_⟩
    rw [hKernelIntegral x]
    exact hDriftOut x hx
  · intro x hx
    refine ⟨hKernelInt x, ?_⟩
    rw [hKernelIntegral x, ← hbSup]
    exact le_csSup hBdd (Set.mem_image_of_mem _ hx)

/-- **Proposition 1 (`\label{prop_drift}`, `sample.tex` lines 277–285)**:
Under the geometric Foster–Lyapunov drift condition for a measurable state-feedback policy `α`,
non-negative measurable Lyapunov function `V`, return set `C` (compact in the source statement,
proved here for an arbitrary subset `C ⊆ ℝ^{n_x}`), contraction rate `λ_{min} ∈ [0, 1)`, and
supremum `b = sup_{x ∈ C} E_x[V(X_1)] > 0`, every `λ ∈ [λ_{min}, 1)` satisfies the multi-step
drift bound `E_x[V(X_k)] ≤ λ^k V(x) + b (1 - λ)⁻¹` along the closed-loop Markov chain `X_k`
(`(\ref{sys_dyn_perfect_info})`). -/
theorem prop_drift
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    {pXi : Measure (StateVec nxi)} [IsProbabilityMeasure pXi]
    {b lamMin : ℝ} (hb : 0 < b) (hLamMin0 : 0 ≤ lamMin) (hLamMin1 : lamMin < 1)
    {V : StateVec nx → ℝ} (hVmeas : Measurable V) (hVnonneg : ∀ x, 0 ≤ V x)
    {C : Set (StateVec nx)}
    {α : StateVec nx → StateVec nu} (hα : Measurable α)
    (hInt : ∀ x, Integrable (fun ξ => V (f x (α x) ξ)) pXi)
    (hDriftOut : ∀ x ∉ C, ∫ ξ, V (f x (α x) ξ) ∂pXi ≤ lamMin * V x)
    (hBdd : BddAbove ((fun x => ∫ ξ, V (f x (α x) ξ) ∂pXi) '' C))
    (hbSup : sSup ((fun x => ∫ ξ, V (f x (α x) ξ) ∂pXi) '' C) = b) :
    ∀ lam ∈ Set.Ico lamMin 1, ∀ (k : ℕ) (x : StateVec nx),
      ∫ w, V (w k) ∂@TauCeti.Probability.markovChainLaw (StateVec nx) _
          (Measure.dirac x) (closedLoopKernel f pXi α hα)
          (isMarkovKernel_closedLoopKernel hf pXi hα) ≤
        lam ^ k * V x + b * (1 - lam)⁻¹ := by
  intro lam hlam k x
  have hMin := closedLoopKernel_hasGeometricDrift hf hb hLamMin0 hLamMin1 hVmeas hVnonneg hα hInt
    hDriftOut hBdd hbSup
  have hLam := hMin.mono hlam.1 hlam.2
  exact @ProbabilityTheory.Kernel.HasGeometricDrift.integral_markovChainLaw_le _ _
    (closedLoopKernel f pXi α hα) V C lam b hLam
    (isMarkovKernel_closedLoopKernel hf pXi hα) hVmeas k x

/-- Admissibility of every control `α(w k) ∈ U_0` along closed-loop sample paths. -/
theorem prop_drift_control_admissible
    {U0 : Set (StateVec nu)} {α : StateVec nx → StateVec nu}
    (hAdm : IsAdmissibleFeedbackPolicy U0 α) (w : ℕ → StateVec nx) (k : ℕ) :
    α (w k) ∈ U0 :=
  hAdm (w k)

/-- Lyapunov-level Markov concentration tail bound accompanying Proposition 1 (`sample.tex`
line 289): for `r > 0`, `P_x(V(X_k) ≥ r) ≤ (λ^k V(x) + b (1 - λ)⁻¹) / r`. -/
theorem prop_drift_concentration
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    {pXi : Measure (StateVec nxi)} [IsProbabilityMeasure pXi]
    {b lamMin : ℝ} (hb : 0 < b) (hLamMin0 : 0 ≤ lamMin) (hLamMin1 : lamMin < 1)
    {V : StateVec nx → ℝ} (hVmeas : Measurable V) (hVnonneg : ∀ x, 0 ≤ V x)
    {C : Set (StateVec nx)} {α : StateVec nx → StateVec nu} (hα : Measurable α)
    (hInt : ∀ x, Integrable (fun ξ => V (f x (α x) ξ)) pXi)
    (hDriftOut : ∀ x ∉ C, ∫ ξ, V (f x (α x) ξ) ∂pXi ≤ lamMin * V x)
    (hBdd : BddAbove ((fun x => ∫ ξ, V (f x (α x) ξ) ∂pXi) '' C))
    (hbSup : sSup ((fun x => ∫ ξ, V (f x (α x) ξ) ∂pXi) '' C) = b) :
    ∀ lam ∈ Set.Ico lamMin 1, ∀ (k : ℕ) (x : StateVec nx) {r : ℝ}, 0 < r →
      (@TauCeti.Probability.markovChainLaw (StateVec nx) _
          (Measure.dirac x) (closedLoopKernel f pXi α hα)
          (isMarkovKernel_closedLoopKernel hf pXi hα)).real {w | r ≤ V (w k)} ≤
        (lam ^ k * V x + b * (1 - lam)⁻¹) / r := by
  intro lam hlam k x r hr
  have hMin := closedLoopKernel_hasGeometricDrift hf hb hLamMin0 hLamMin1 hVmeas hVnonneg hα hInt
    hDriftOut hBdd hbSup
  have hLam := hMin.mono hlam.1 hlam.2
  exact @ProbabilityTheory.Kernel.HasGeometricDrift.prob_ge_le _ _
    (closedLoopKernel f pXi α hα) V C lam b hLam
    (isMarkovKernel_closedLoopKernel hf pXi hα) hVmeas k x r hr

/-- State-norm concentration tail bound (`sample.tex` line 289): under `HasGeometricDrift`, if
`V` is lower-bounded by `c > 0` on `{z | r < ‖z‖}`, then `P_x(‖X_k‖ > r) ≤
(λ^k V(x) + b (1 - λ)⁻¹) / c` for every `λ ∈ [λ_{min}, 1)`. -/
theorem prop_drift_norm_concentration
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    {pXi : Measure (StateVec nxi)} [IsProbabilityMeasure pXi]
    {b lamMin : ℝ} {V : StateVec nx → ℝ} (hVmeas : Measurable V)
    {C : Set (StateVec nx)} {α : StateVec nx → StateVec nu} (hα : Measurable α)
    (hDrift : ProbabilityTheory.Kernel.HasGeometricDrift
      (closedLoopKernel f pXi α hα) V C lamMin b)
    {r c : ℝ} (hc : 0 < c) (hNorm : ∀ z : StateVec nx, r < ‖z‖ → c ≤ V z) :
    ∀ lam ∈ Set.Ico lamMin 1, ∀ (k : ℕ) (x : StateVec nx),
      (@TauCeti.Probability.markovChainLaw (StateVec nx) _
          (Measure.dirac x) (closedLoopKernel f pXi α hα)
          (isMarkovKernel_closedLoopKernel hf pXi hα)).real {w | r < ‖w k‖} ≤
        (lam ^ k * V x + b * (1 - lam)⁻¹) / c := by
  intro lam hlam k x
  have : IsMarkovKernel (closedLoopKernel f pXi α hα) :=
    isMarkovKernel_closedLoopKernel hf pXi hα
  have hSub : {w : ℕ → StateVec nx | r < ‖w k‖} ⊆ {w : ℕ → StateVec nx | c ≤ V (w k)} :=
    fun w hw => hNorm (w k) hw
  exact le_trans (measureReal_mono hSub) ((hDrift.mono hlam.1 hlam.2).prob_ge_le hVmeas k x hc)

/-- Monotone radial concentration tail bound (`sample.tex` line 289): if `V(z) ≥ φ(‖z‖)` for a
monotone function `φ : ℝ → ℝ` with `φ(r) > 0`, then `P_x(‖X_k‖ > r)` decays at rate
`(λ^k V(x) + b (1 - λ)⁻¹) / φ(r)`. -/
theorem prop_drift_radial_concentration
    {f : StateVec nx → StateVec nu → StateVec nxi → StateVec nx}
    (hf : Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi => f p.1 p.2.1 p.2.2))
    {pXi : Measure (StateVec nxi)} [IsProbabilityMeasure pXi]
    {b lamMin : ℝ} {V : StateVec nx → ℝ} (hVmeas : Measurable V)
    {C : Set (StateVec nx)} {α : StateVec nx → StateVec nu} (hα : Measurable α)
    (hDrift : ProbabilityTheory.Kernel.HasGeometricDrift
      (closedLoopKernel f pXi α hα) V C lamMin b)
    {φ : ℝ → ℝ} (hφMono : Monotone φ) (hφLe : ∀ z : StateVec nx, φ ‖z‖ ≤ V z)
    {r : ℝ} (hφPos : 0 < φ r) :
    ∀ lam ∈ Set.Ico lamMin 1, ∀ (k : ℕ) (x : StateVec nx),
      (@TauCeti.Probability.markovChainLaw (StateVec nx) _
          (Measure.dirac x) (closedLoopKernel f pXi α hα)
          (isMarkovKernel_closedLoopKernel hf pXi hα)).real {w | r < ‖w k‖} ≤
        (lam ^ k * V x + b * (1 - lam)⁻¹) / φ r :=
  prop_drift_norm_concentration hf hVmeas hα hDrift hφPos
    (fun z hz => le_trans (hφMono hz.le) (hφLe z))

end PerfectInfoDrift

end Papers.arxiv_2303_14094
