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
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dual Stochastic Model Predictive Control Formulations

This module formalizes Section 3.2 (`Dual stochastic model predictive control`, lines 148–215) and
the Fisher-information experiment-design cost `(\ref{inst_cost_exp})` (`sample.tex` line 298) of
Flayac, Dahia, Hérissé, and Jean (`arXiv:2303.14094v1`):

* Stage and terminal cost decompositions `g_i = g_i^{stab} + g_i^{eco}` (`(\ref{inst_cost})`),
  purely economic stage costs `g_i = g_i^{eco}` (`(\ref{inst_cost_eco})`), the LQG quadratic cost
  `x^T M_x x + u^T M_u u`, and integrated experiment-design costs `g_i^{ex} = g_i + g_i^{info}`
  (`(\ref{inst_cost_inf})`) and `g_i^{ex} = g_i^{eco} + g_i^{fish}(J_i)` (`(\ref{inst_cost_exp})`).
* The belief-space finite-horizon stochastic optimal control problem `(P^k_C)` with closed-loop
  filtering recursion `\tilde{\mu}_{i+1} = F(\tilde{\mu}_i, Y_{i+1}, \pi_i(\tilde{\mu}_i))` and
  control admissibility `U_i \in \mathbb{U}_i`.
* The explicit dual finite-horizon problem `(P^k_{\mathrm{ex}})` with open-loop belief
  propagation `\tilde{\mu}_{i+1|0} = G(\tilde{\mu}_{i|0}, u_i)`.

## Main declarations

* `Papers.arxiv_2303_14094.decomposedCost`, `Papers.arxiv_2303_14094.decomposedFinalCost`,
  `Papers.arxiv_2303_14094.lqgStageCost`, `Papers.arxiv_2303_14094.experimentDesignCost`,
  `Papers.arxiv_2303_14094.fimExperimentCost`: SMPC cost decompositions and LQG /
  Fisher-information stage costs.
* `Papers.arxiv_2303_14094.IsAdmissibleControlSeq`,
  `Papers.arxiv_2303_14094.IsAdmissiblePolicySeq`,
  `Papers.arxiv_2303_14094.policyBelief`, `Papers.arxiv_2303_14094.beliefControlObjective`:
  belief-space optimal control problem `(P^k_C)`.
* `Papers.arxiv_2303_14094.extendControl`, `Papers.arxiv_2303_14094.explicitDualObjective`:
  open-loop explicit dual problem `(P^k_{\mathrm{ex}})`.

## Source correspondence

* `sample.tex`: Section 3.2 (lines 148–215), equations
  `(\ref{inst_cost})`, `(\ref{inst_cost_eco})`, `(\ref{inst_cost_inf})`, problems `(P^k_C)` and
  `(P^k_{\mathrm{ex}})`, and equation `(\ref{inst_cost_exp})` (line 298).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

public section

namespace Papers.arxiv_2303_14094

section DualStochasticMPC

variable {nx nu nxi ny : ℕ}

/-- Stability-plus-economic stage cost decomposition `g_i = g_i^{stab} + g_i^{eco}` from
equation `(\ref{inst_cost})`. -/
def decomposedCost (gStab gEco : StateVec nx → StateVec nu → StateVec nxi → ℝ) :
    StateVec nx → StateVec nu → StateVec nxi → ℝ :=
  fun x u xi => gStab x u xi + gEco x u xi

@[simp]
theorem decomposedCost_apply (gStab gEco : StateVec nx → StateVec nu → StateVec nxi → ℝ)
    (x : StateVec nx) (u : StateVec nu) (xi : StateVec nxi) :
    decomposedCost gStab gEco x u xi = gStab x u xi + gEco x u xi := by
  rw [decomposedCost]

/-- Stability-plus-economic terminal cost decomposition `g_T = g_T^{stab} + g_T^{eco}` from
equation `(\ref{inst_cost})`. -/
def decomposedFinalCost (gStabT gEcoT : StateVec nx → ℝ) : StateVec nx → ℝ :=
  fun x => gStabT x + gEcoT x

@[simp]
theorem decomposedFinalCost_apply (gStabT gEcoT : StateVec nx → ℝ) (x : StateVec nx) :
    decomposedFinalCost gStabT gEcoT x = gStabT x + gEcoT x := by
  rw [decomposedFinalCost]

/-- LQG quadratic stage cost `g_i(x, u, ξ) = x^T M_x x + u^T M_u u` (`sample.tex` line 165). -/
def lqgStageCost (Mx : Matrix (Fin nx) (Fin nx) ℝ) (Mu : Matrix (Fin nu) (Fin nu) ℝ) :
    StateVec nx → StateVec nu → StateVec nxi → ℝ :=
  fun x u _ => dotProduct x.ofLp (Mx *ᵥ x.ofLp) + dotProduct u.ofLp (Mu *ᵥ u.ofLp)

@[simp]
theorem lqgStageCost_apply (Mx : Matrix (Fin nx) (Fin nx) ℝ) (Mu : Matrix (Fin nu) (Fin nu) ℝ)
    (x : StateVec nx) (u : StateVec nu) (xi : StateVec nxi) :
    lqgStageCost Mx Mu x u xi =
      dotProduct x.ofLp (Mx *ᵥ x.ofLp) + dotProduct u.ofLp (Mu *ᵥ u.ofLp) := by
  rw [lqgStageCost]

/-- The LQG quadratic stage cost realizes `decomposedCost` with `g^{stab}(x, u, ξ) = x^T M_x x`
and `g^{eco}(x, u, ξ) = u^T M_u u`. -/
theorem lqgStageCost_eq_decomposedCost
    (Mx : Matrix (Fin nx) (Fin nx) ℝ) (Mu : Matrix (Fin nu) (Fin nu) ℝ) :
    lqgStageCost (nxi := nxi) Mx Mu =
      decomposedCost
        (fun x _ _ => dotProduct x.ofLp (Mx *ᵥ x.ofLp))
        (fun _ u _ => dotProduct u.ofLp (Mu *ᵥ u.ofLp)) := by
  ext x u xi
  simp

/-- Joint continuity of `lqgStageCost`. -/
theorem continuous_lqgStageCost
    (Mx : Matrix (Fin nx) (Fin nx) ℝ) (Mu : Matrix (Fin nu) (Fin nu) ℝ) :
    Continuous (fun p : StateVec nx × StateVec nu × StateVec nxi =>
      lqgStageCost Mx Mu p.1 p.2.1 p.2.2) := by
  have hx : Continuous (fun x : StateVec nx => dotProduct x.ofLp (Mx *ᵥ x.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    · exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hu : Continuous (fun u : StateVec nu => dotProduct u.ofLp (Mu *ᵥ u.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
    · exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    · exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  have hSum : Continuous (fun p : StateVec nx × StateVec nu × StateVec nxi =>
      dotProduct p.1.ofLp (Mx *ᵥ p.1.ofLp) + dotProduct p.2.1.ofLp (Mu *ᵥ p.2.1.ofLp)) :=
    (hx.comp continuous_fst).add (hu.comp (continuous_fst.comp continuous_snd))
  simpa only [lqgStageCost_apply] using hSum

/-- Joint Borel measurability of `lqgStageCost`. -/
theorem measurable_lqgStageCost
    (Mx : Matrix (Fin nx) (Fin nx) ℝ) (Mu : Matrix (Fin nu) (Fin nu) ℝ) :
    Measurable (fun p : StateVec nx × StateVec nu × StateVec nxi =>
      lqgStageCost Mx Mu p.1 p.2.1 p.2.2) :=
  (continuous_lqgStageCost Mx Mu).measurable

/-- Nonnegativity of `lqgStageCost` for positive semidefinite weighting matrices `M_x, M_u`. -/
theorem lqgStageCost_nonneg
    {Mx : Matrix (Fin nx) (Fin nx) ℝ} {Mu : Matrix (Fin nu) (Fin nu) ℝ}
    (hMx : Mx.PosSemidef) (hMu : Mu.PosSemidef)
    (x : StateVec nx) (u : StateVec nu) (xi : StateVec nxi) :
    0 ≤ lqgStageCost Mx Mu x u xi := by
  have hx : 0 ≤ dotProduct x.ofLp (Mx *ᵥ x.ofLp) := by
    simpa [star_trivial] using hMx.dotProduct_mulVec_nonneg x.ofLp
  have hu : 0 ≤ dotProduct u.ofLp (Mu *ᵥ u.ofLp) := by
    simpa [star_trivial] using hMu.dotProduct_mulVec_nonneg u.ofLp
  rw [lqgStageCost_apply]
  exact add_nonneg hx hu

/-- When `M_x` and `M_u` are positive definite, `lqgStageCost Mx Mu x u ξ` vanishes if and only
if `x = 0` and `u = 0`. -/
theorem lqgStageCost_eq_zero_iff
    {Mx : Matrix (Fin nx) (Fin nx) ℝ} {Mu : Matrix (Fin nu) (Fin nu) ℝ}
    (hMx : Mx.PosDef) (hMu : Mu.PosDef)
    (x : StateVec nx) (u : StateVec nu) (xi : StateVec nxi) :
    lqgStageCost Mx Mu x u xi = 0 ↔ x = 0 ∧ u = 0 := by
  refine ⟨fun h => ?_, fun ⟨hx0, hu0⟩ => by simp [hx0, hu0]⟩
  have hxNonneg : 0 ≤ dotProduct x.ofLp (Mx *ᵥ x.ofLp) := by
    simpa [star_trivial] using hMx.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have huNonneg : 0 ≤ dotProduct u.ofLp (Mu *ᵥ u.ofLp) := by
    simpa [star_trivial] using hMu.posSemidef.dotProduct_mulVec_nonneg u.ofLp
  rw [lqgStageCost_apply] at h
  have hxZero : dotProduct x.ofLp (Mx *ᵥ x.ofLp) = 0 := by linarith
  have huZero : dotProduct u.ofLp (Mu *ᵥ u.ofLp) = 0 := by linarith
  refine ⟨?_, ?_⟩
  · by_contra hxNe
    have hxLp : x.ofLp ≠ 0 := fun hLp => hxNe (WithLp.ofLp_injective 2 (by simpa using hLp))
    have hxPos : 0 < dotProduct x.ofLp (Mx *ᵥ x.ofLp) := by
      simpa [star_trivial] using hMx.dotProduct_mulVec_pos hxLp
    linarith
  · by_contra huNe
    have huLp : u.ofLp ≠ 0 := fun hLp => huNe (WithLp.ofLp_injective 2 (by simpa using hLp))
    have huPos : 0 < dotProduct u.ofLp (Mu *ᵥ u.ofLp) := by
      simpa [star_trivial] using hMu.dotProduct_mulVec_pos huLp
    linarith

/-- Explicit dual integrated experiment-design stage cost `g_i^{ex} = g_i + g_i^{info}` from
equation `(\ref{inst_cost_inf})`. -/
def experimentDesignCost (g gInfo : StateVec nx → StateVec nu → StateVec nxi → ℝ) :
    StateVec nx → StateVec nu → StateVec nxi → ℝ :=
  fun x u xi => g x u xi + gInfo x u xi

@[simp]
theorem experimentDesignCost_apply (g gInfo : StateVec nx → StateVec nu → StateVec nxi → ℝ)
    (x : StateVec nx) (u : StateVec nu) (xi : StateVec nxi) :
    experimentDesignCost g gInfo x u xi = g x u xi + gInfo x u xi := by
  rw [experimentDesignCost]

/-- Explicit dual integrated experiment-design terminal cost `g_T^{ex} = g_T + g_T^{info}` from
equation `(\ref{inst_cost_inf})`. -/
def experimentDesignFinalCost (gT gInfoT : StateVec nx → ℝ) : StateVec nx → ℝ :=
  fun x => gT x + gInfoT x

@[simp]
theorem experimentDesignFinalCost_apply (gT gInfoT : StateVec nx → ℝ) (x : StateVec nx) :
    experimentDesignFinalCost gT gInfoT x = gT x + gInfoT x := by
  rw [experimentDesignFinalCost]

/-- Fisher-information explicit dual stage cost `g_i^{ex}(x, u, ξ, J) = g_i^{eco}(x, u, ξ) +
g_i^{fish}(J)` from equations `(\ref{inst_cost_eco})` and `(\ref{inst_cost_exp})`. -/
def fimExperimentCost
    (gEco : StateVec nx → StateVec nu → StateVec nxi → ℝ)
    (gFish : Matrix (Fin nx) (Fin nx) ℝ → ℝ) :
    StateVec nx → StateVec nu → StateVec nxi → Matrix (Fin nx) (Fin nx) ℝ → ℝ :=
  fun x u xi J => gEco x u xi + gFish J

@[simp]
theorem fimExperimentCost_apply
    (gEco : StateVec nx → StateVec nu → StateVec nxi → ℝ)
    (gFish : Matrix (Fin nx) (Fin nx) ℝ → ℝ)
    (x : StateVec nx) (u : StateVec nu) (xi : StateVec nxi)
    (J : Matrix (Fin nx) (Fin nx) ℝ) :
    fimExperimentCost gEco gFish x u xi J = gEco x u xi + gFish J := by
  rw [fimExperimentCost]

/-- Fisher-information explicit dual terminal cost `g_T^{ex}(x, J) = g_T^{eco}(x) +
g_T^{fish}(J)` (`sample.tex` line 296). -/
def fimExperimentFinalCost
    (gEcoT : StateVec nx → ℝ) (gFishT : Matrix (Fin nx) (Fin nx) ℝ → ℝ) :
    StateVec nx → Matrix (Fin nx) (Fin nx) ℝ → ℝ :=
  fun x J => gEcoT x + gFishT J

@[simp]
theorem fimExperimentFinalCost_apply
    (gEcoT : StateVec nx → ℝ) (gFishT : Matrix (Fin nx) (Fin nx) ℝ → ℝ)
    (x : StateVec nx) (J : Matrix (Fin nx) (Fin nx) ℝ) :
    fimExperimentFinalCost gEcoT gFishT x J = gEcoT x + gFishT J := by
  rw [fimExperimentFinalCost]

/-- Specialization of `fimExperimentCost` to a canonical coordinate Fisher information matrix
`InformationTheory.fisherMatrix S` preserves positive semidefiniteness of the matrix argument. -/
theorem fimExperimentCost_fisherMatrix_posSemidef
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : (Fin nx → ℝ) →L[ℝ] Lp ℝ 2 μ)
    (gEco : StateVec nx → StateVec nu → StateVec nxi → ℝ)
    (gFish : Matrix (Fin nx) (Fin nx) ℝ → ℝ)
    (x : StateVec nx) (u : StateVec nu) (xi : StateVec nxi) :
    (InformationTheory.fisherMatrix S).PosSemidef ∧
      fimExperimentCost gEco gFish x u xi (InformationTheory.fisherMatrix S) =
        gEco x u xi + gFish (InformationTheory.fisherMatrix S) :=
  ⟨InformationTheory.posSemidef_fisherMatrix S, by rw [fimExperimentCost_apply]⟩

/-- Admissibility of a finite-horizon control sequence `u : Fin T → StateVec nu` with respect to
constraint sets `U_i ⊆ ℝ^{n_u}`. -/
def IsAdmissibleControlSeq
    {nu : ℕ} (T : ℕ) (U : Fin T → Set (StateVec nu))
    (u : Fin T → StateVec nu) : Prop :=
  ∀ i : Fin T, u i ∈ U i

@[simp]
theorem isAdmissibleControlSeq_iff
    {nu : ℕ} (T : ℕ) (U : Fin T → Set (StateVec nu)) (u : Fin T → StateVec nu) :
    IsAdmissibleControlSeq T U u ↔ ∀ i : Fin T, u i ∈ U i :=
  Iff.rfl

/-- Closed-loop filtering belief recursion `\tilde{\mu}_{i+1} = F(\tilde{\mu}_i, Y_{i+1},
\pi_i(\tilde{\mu}_i))` from `\tilde{\mu}_0 = \mu_k` in problem `(P^k_C)` (`sample.tex` lines
180–183). -/
noncomputable def policyBelief
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (μk : Measure (StateVec nx))
    {T : ℕ} (π : Fin T → BeliefControlPolicy nx nu) (Y : ℕ → StateVec ny) :
    ℕ → Measure (StateVec nx)
  | 0 => μk
  | i + 1 =>
    let μi := policyBelief K ρ μk π Y i
    if h : i < T then filterUpdate K ρ μi (Y (i + 1)) (π ⟨i, h⟩ μi) else μi

@[simp]
theorem policyBelief_zero
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (μk : Measure (StateVec nx))
    {T : ℕ} (π : Fin T → BeliefControlPolicy nx nu) (Y : ℕ → StateVec ny) :
    policyBelief K ρ μk π Y 0 = μk := by
  rw [policyBelief]

theorem policyBelief_succ_lt
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (μk : Measure (StateVec nx))
    {T : ℕ} (π : Fin T → BeliefControlPolicy nx nu) (Y : ℕ → StateVec ny) (i : Fin T) :
    policyBelief K ρ μk π Y (i.val + 1) =
      filterUpdate K ρ (policyBelief K ρ μk π Y i.val) (Y (i.val + 1))
        (π i (policyBelief K ρ μk π Y i.val)) := by
  rw [policyBelief]
  simp [i.isLt]

/-- Agreement of `policyBelief` with `filteredBelief` from `System.lean` along the realized
control sequence `U_i = \pi_i(\tilde{\mu}_i)` for all `i ≤ T`. -/
theorem policyBelief_eq_filteredBelief
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (μk : Measure (StateVec nx))
    {T : ℕ} (π : Fin T → BeliefControlPolicy nx nu) (Y : ℕ → StateVec ny) :
    let U : ℕ → StateVec nu := fun i =>
      if h : i < T then π ⟨i, h⟩ (policyBelief K ρ μk π Y i) else 0
    ∀ i ≤ T, policyBelief K ρ μk π Y i = filteredBelief K ρ μk Y U i := by
  intro U i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hiLt : i < T := Nat.lt_of_succ_le hi
    have hIH := ih hiLt.le
    have hU : U i = π ⟨i, hiLt⟩ (policyBelief K ρ μk π Y i) := by
      dsimp [U]
      split_ifs
      rfl
    rw [policyBelief_succ_lt K ρ μk π Y ⟨i, hiLt⟩, filteredBelief_succ, hU, hIH]

/-- Uniform admissibility of a belief-space policy sequence `\pi_{0:T-1}` for problem `(P^k_C)`. -/
def IsAdmissiblePolicySeq {nx nu : ℕ} (T : ℕ) (U : Fin T → Set (StateVec nu))
    (π : Fin T → BeliefControlPolicy nx nu) : Prop :=
  ∀ (i : Fin T) (μ : Measure (StateVec nx)), π i μ ∈ U i

@[simp]
theorem isAdmissiblePolicySeq_iff {nx nu : ℕ} (T : ℕ) (U : Fin T → Set (StateVec nu))
    (π : Fin T → BeliefControlPolicy nx nu) :
    IsAdmissiblePolicySeq T U π ↔ ∀ (i : Fin T) (μ : Measure (StateVec nx)), π i μ ∈ U i :=
  Iff.rfl

/-- Realized control sequence admissibility along any observation trajectory `Y` under
`IsAdmissiblePolicySeq`. -/
theorem IsAdmissiblePolicySeq.admissible_controls
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (μk : Measure (StateVec nx))
    {T : ℕ} {U : Fin T → Set (StateVec nu)} {π : Fin T → BeliefControlPolicy nx nu}
    (hπ : IsAdmissiblePolicySeq T U π) (Y : ℕ → StateVec ny) :
    IsAdmissibleControlSeq T U (fun i => π i (policyBelief K ρ μk π Y i.val)) :=
  fun i => hπ i _

/-- Observation-path conditional cost inside the expectation of problem `(P^k_C)` (`sample.tex`
line 179). -/
noncomputable def beliefControlPathCost
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (pXi : Measure (StateVec nxi))
    (μk : Measure (StateVec nx)) (T : ℕ)
    (g : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gT : StateVec nx → ℝ)
    (π : Fin T → BeliefControlPolicy nx nu) (Y : ℕ → StateVec ny) : ℝ :=
  (∑ i : Fin T,
    let μi := policyBelief K ρ μk π Y i.val
    ∫ x, ∫ ξ, g i x (π i μi) ξ ∂pXi ∂μi) +
    ∫ x, gT x ∂(policyBelief K ρ μk π Y T)

/-- Finite-horizon expected cost functional for the belief-space optimal control problem `(P^k_C)`
(`sample.tex` line 179), integrated against the observation path law `Pobs`. -/
noncomputable def beliefControlObjective
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (pXi : Measure (StateVec nxi))
    (Pobs : Measure (ℕ → StateVec ny)) (μk : Measure (StateVec nx)) (T : ℕ)
    (g : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gT : StateVec nx → ℝ)
    (π : Fin T → BeliefControlPolicy nx nu) : ℝ :=
  ∫ Y, beliefControlPathCost K ρ pXi μk T g gT π Y ∂Pobs

@[simp]
theorem beliefControlObjective_apply
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (ρ : StateVec ny → StateVec nx → ℝ) (pXi : Measure (StateVec nxi))
    (Pobs : Measure (ℕ → StateVec ny)) (μk : Measure (StateVec nx)) (T : ℕ)
    (g : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gT : StateVec nx → ℝ)
    (π : Fin T → BeliefControlPolicy nx nu) :
    beliefControlObjective K ρ pXi Pobs μk T g gT π =
      ∫ Y, beliefControlPathCost K ρ pXi μk T g gT π Y ∂Pobs := by
  rw [beliefControlObjective]

/-- Extension of a finite-horizon control sequence `u : Fin T → StateVec nu` by `0` past `T` for
recursive indexing in `openLoopPredict`. -/
def extendControl {nu T : ℕ} (u : Fin T → StateVec nu) : ℕ → StateVec nu :=
  fun i => if h : i < T then u ⟨i, h⟩ else 0

@[simp]
theorem extendControl_fin {nu T : ℕ} (u : Fin T → StateVec nu) (i : Fin T) :
    extendControl u i.val = u i := by
  simp [extendControl, i.isLt]

/-- Multi-step open-loop prediction `openLoopPredict K μ u k` depends only on controls at times
strictly before `k`. -/
theorem openLoopPredict_eq_of_lt
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx)) (μ : Measure (StateVec nx))
    {u₁ u₂ : ℕ → StateVec nu} {k : ℕ} (hEq : ∀ i < k, u₁ i = u₂ i) :
    openLoopPredict K μ u₁ k = openLoopPredict K μ u₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [openLoopPredict_succ, openLoopPredict_succ,
      ih (fun i hi => hEq i (Nat.lt_succ_of_lt hi)), hEq k (Nat.lt_succ_self k)]

/-- Finite-horizon expected cost functional for the explicit dual problem `(P^k_{\mathrm{ex}})`
(`sample.tex` line 208), propagating `\tilde{\mu}_{i+1|0} = G(\tilde{\mu}_{i|0}, u_i)` via
`openLoopPredict`. -/
noncomputable def explicitDualObjective
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (pXi : Measure (StateVec nxi)) (μk : Measure (StateVec nx)) (T : ℕ)
    (gEx : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gExT : StateVec nx → ℝ)
    (u : Fin T → StateVec nu) : ℝ :=
  (∑ i : Fin T,
    ∫ x, ∫ ξ, gEx i x (u i) ξ ∂pXi ∂(openLoopPredict K μk (extendControl u) i.val)) +
    ∫ x, gExT x ∂(openLoopPredict K μk (extendControl u) T)

@[simp]
theorem explicitDualObjective_apply
    (K : Kernel (StateVec nx × StateVec nu) (StateVec nx))
    (pXi : Measure (StateVec nxi)) (μk : Measure (StateVec nx)) (T : ℕ)
    (gEx : Fin T → StateVec nx → StateVec nu → StateVec nxi → ℝ) (gExT : StateVec nx → ℝ)
    (u : Fin T → StateVec nu) :
    explicitDualObjective K pXi μk T gEx gExT u =
      (∑ i : Fin T,
        ∫ x, ∫ ξ, gEx i x (u i) ξ ∂pXi ∂(openLoopPredict K μk (extendControl u) i.val)) +
        ∫ x, gExT x ∂(openLoopPredict K μk (extendControl u) T) := by
  rw [explicitDualObjective]

end DualStochasticMPC

end Papers.arxiv_2303_14094
