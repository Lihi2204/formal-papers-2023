module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionysis Kalogerias, Spyridon Pougkakiotis,
   "Strong Duality Relations in Nonconvex Risk-Constrained Learning", arXiv:2312.01110 (v1),
   https://arxiv.org/abs/2312.01110. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.VectorMeasure.Lyapunov
public import Papers.arxiv_2312_01110.LearningDuality

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Risk-Neutral Constrained Learning (Section IV)

Formalizes Section IV (`article.tex:383–410`) of Dionysis Kalogerias and Spyridon Pougkakiotis,
*"Strong Duality Relations in Nonconvex Risk-Constrained Learning"* (`arXiv:2312.01110v1`):
direct $\sigma$-finite strong duality via Lyapunov's convexity theorem and supporting hyperplanes
(`SigmaFiniteCLProgram`, `strong_duality_sigmaFinite_CL0`, `strong_duality_sigmaFinite_CL`),
specialization to `RiskConstrainedLearning` (`IsRiskNeutral`, `strong_duality_risk_neutral_CL`),
and concrete witnesses (`lebesgueSigmaFiniteCL`, `witnessRCL`). All results use standard axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2312_01110

/-- **$\sigma$-finite Risk-Neutral Constrained Learning Program `(CL)` and `(CL0)`
(`article.tex:391–407`)**: expectation-based learning over a $\sigma$-finite nonatomic Borel
measure $\mathcal{D}_{\boldsymbol{X}_0}$ on $\mathbb{R}^d$. -/
structure SigmaFiniteCLProgram (d k m : ℕ) where
  /-- Common marginal measure $\mathcal{D}_{\boldsymbol{X}_0}$ on $\mathbb{R}^d$. -/
  DX0 : Measure (Fin d → ℝ)
  /-- Constraint marginal measures $\mathcal{D}_{\boldsymbol{X}_i}$ on $\mathbb{R}^d$. -/
  DX : Fin m → Measure (Fin d → ℝ)
  /-- Joint objective distribution $\mathcal{D}_0$ on $\mathbb{R}^d \times \mathbb{R}$. -/
  D0 : Measure ((Fin d → ℝ) × ℝ)
  /-- Joint constraint distributions $\mathcal{D}_i$ on $\mathbb{R}^d \times \mathbb{R}$. -/
  D : Fin m → Measure ((Fin d → ℝ) × ℝ)
  /-- Decomposable policy space $\mathcal{F}$. -/
  policySet : Set ((Fin d → ℝ) → (Fin k → ℝ))
  /-- Objective loss $\ell_0$. -/
  ℓ0 : (Fin k → ℝ) × ℝ → ℝ
  /-- Constraint losses $\ell_i$. -/
  ℓ : Fin m → (Fin k → ℝ) × ℝ → ℝ
  /-- Parameterized objective posterior risk $F_0(\boldsymbol{z}, \boldsymbol{x})$. -/
  F0 : (Fin k → ℝ) → (Fin d → ℝ) → ℝ
  /-- Parameterized constraint posterior risks $F_i(\boldsymbol{z}, \boldsymbol{x})$. -/
  Fi : Fin m → (Fin k → ℝ) → (Fin d → ℝ) → ℝ
  /-- Risk constraint thresholds $c_i \in \mathbb{R}$. -/
  c : Fin m → ℝ

namespace SigmaFiniteCLProgram

variable {d k m : ℕ} (cl : SigmaFiniteCLProgram d k m)

/-- Radon–Nikodym density $d\mathcal{D}_{\boldsymbol{X}_i}/d\mathcal{D}_{\boldsymbol{X}_0}$. -/
noncomputable def rnWeight (i : Fin m) (x : Fin d → ℝ) : ℝ := ((cl.DX i).rnDeriv cl.DX0 x).toReal
theorem rnWeight_def (i : Fin m) (x : Fin d → ℝ) :
    cl.rnWeight i x = ((cl.DX i).rnDeriv cl.DX0 x).toReal := by rfl
/-- Reweighted constraint integrand $G_i = F_i w_i$. -/
noncomputable def Gi (i : Fin m) (z : Fin k → ℝ) (x : Fin d → ℝ) : ℝ :=
  cl.Fi i z x * cl.rnWeight i x
@[simp] theorem Gi_apply (i : Fin m) (z : Fin k → ℝ) (x : Fin d → ℝ) :
    cl.Gi i z x = cl.Fi i z x * cl.rnWeight i x := by rfl

/-- Objective functional of `(CL)` (`\eqref{eq:risk-neutral CLearning}`). -/
noncomputable def objectiveCL (f : (Fin d → ℝ) → (Fin k → ℝ)) : ℝ :=
  ∫ xy, cl.ℓ0 (f xy.1, xy.2) ∂cl.D0
theorem objectiveCL_def (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    cl.objectiveCL f = ∫ xy, cl.ℓ0 (f xy.1, xy.2) ∂cl.D0 := by rfl
/-- Constraint functional of `(CL)` (`\eqref{eq:risk-neutral CLearning}`). -/
noncomputable def constraintCL (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) : ℝ :=
  ∫ xy, cl.ℓ i (f xy.1, xy.2) ∂(cl.D i)
theorem constraintCL_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) :
    cl.constraintCL f i = ∫ xy, cl.ℓ i (f xy.1, xy.2) ∂(cl.D i) := by rfl
/-- Objective functional of `(CL0)` (`\eqref{eq:risk-neutral CLearning reformulated}`). -/
noncomputable def objectiveCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) : ℝ := ∫ x, cl.F0 (f x) x ∂cl.DX0
theorem objectiveCL0_def (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    cl.objectiveCL0 f = ∫ x, cl.F0 (f x) x ∂cl.DX0 := by rfl
/-- Constraint functional of `(CL0)` (`\eqref{eq:risk-neutral CLearning reformulated}`). -/
noncomputable def constraintCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) : ℝ :=
  ∫ x, cl.Gi i (f x) x ∂cl.DX0
theorem constraintCL0_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) :
    cl.constraintCL0 f i = ∫ x, cl.Gi i (f x) x ∂cl.DX0 := by rfl

/-- Primal feasibility in `(CL)`. -/
def IsFeasibleCL (f : (Fin d → ℝ) → (Fin k → ℝ)) : Prop :=
  f ∈ cl.policySet ∧ ∀ i : Fin m, cl.constraintCL f i ≤ cl.c i
@[simp] theorem isFeasibleCL_iff {f : (Fin d → ℝ) → (Fin k → ℝ)} :
    cl.IsFeasibleCL f ↔ f ∈ cl.policySet ∧ ∀ i : Fin m, cl.constraintCL f i ≤ cl.c i := by rfl
/-- Primal feasibility in `(CL0)`. -/
def IsFeasibleCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) : Prop :=
  f ∈ cl.policySet ∧ ∀ i : Fin m, cl.constraintCL0 f i ≤ cl.c i
@[simp] theorem isFeasibleCL0_iff {f : (Fin d → ℝ) → (Fin k → ℝ)} :
    cl.IsFeasibleCL0 f ↔ f ∈ cl.policySet ∧ ∀ i : Fin m, cl.constraintCL0 f i ≤ cl.c i := by rfl

/-- Optimal primal value $\mathsf{P}^*_{\mathrm{CL}}$ of `(CL)`. -/
noncomputable def primalOptValCL : ℝ := sInf (cl.objectiveCL '' {f | cl.IsFeasibleCL f})
theorem primalOptValCL_def :
    cl.primalOptValCL = sInf (cl.objectiveCL '' {f | cl.IsFeasibleCL f}) := by rfl
/-- Optimal primal value $\mathsf{P}^*_{\mathrm{CL0}}$ of `(CL0)`. -/
noncomputable def primalOptValCL0 : ℝ := sInf (cl.objectiveCL0 '' {f | cl.IsFeasibleCL0 f})
theorem primalOptValCL0_def :
    cl.primalOptValCL0 = sInf (cl.objectiveCL0 '' {f | cl.IsFeasibleCL0 f}) := by rfl

/-- Lagrangian of `(CL)`. -/
noncomputable def lagrangianCL (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) : ℝ :=
  cl.objectiveCL f + ∑ i : Fin m, lam i * (cl.constraintCL f i - cl.c i)
theorem lagrangianCL_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) :
    cl.lagrangianCL f lam =
      cl.objectiveCL f + ∑ i : Fin m, lam i * (cl.constraintCL f i - cl.c i) := by rfl
/-- Lagrangian of `(CL0)`. -/
noncomputable def lagrangianCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) : ℝ :=
  cl.objectiveCL0 f + ∑ i : Fin m, lam i * (cl.constraintCL0 f i - cl.c i)
theorem lagrangianCL0_def (f : (Fin d → ℝ) → (Fin k → ℝ)) (lam : Fin m → ℝ) :
    cl.lagrangianCL0 f lam =
      cl.objectiveCL0 f + ∑ i : Fin m, lam i * (cl.constraintCL0 f i - cl.c i) := by rfl

/-- Dual function $d_{\mathrm{CL}}(\boldsymbol{\lambda})$ of `(CL)`. -/
noncomputable def dualFunCL (lam : Fin m → ℝ) : ℝ :=
  sInf ((fun f ↦ cl.lagrangianCL f lam) '' cl.policySet)
theorem dualFunCL_def (lam : Fin m → ℝ) :
    cl.dualFunCL lam = sInf ((fun f ↦ cl.lagrangianCL f lam) '' cl.policySet) := by rfl
/-- Dual function $d_{\mathrm{CL0}}(\boldsymbol{\lambda})$ of `(CL0)`. -/
noncomputable def dualFunCL0 (lam : Fin m → ℝ) : ℝ :=
  sInf ((fun f ↦ cl.lagrangianCL0 f lam) '' cl.policySet)
theorem dualFunCL0_def (lam : Fin m → ℝ) :
    cl.dualFunCL0 lam = sInf ((fun f ↦ cl.lagrangianCL0 f lam) '' cl.policySet) := by rfl

/-- Optimal dual value $\mathsf{D}^*_{\mathrm{CL}}$ of `(CL)`. -/
noncomputable def dualOptValCL : ℝ := sSup (cl.dualFunCL '' {lam : Fin m → ℝ |
  (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ cl.lagrangianCL f lam) '' cl.policySet)})
theorem dualOptValCL_def : cl.dualOptValCL = sSup (cl.dualFunCL '' {lam : Fin m → ℝ |
    (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ cl.lagrangianCL f lam) '' cl.policySet)}) := by rfl
/-- Optimal dual value $\mathsf{D}^*_{\mathrm{CL0}}$ of `(CL0)`. -/
noncomputable def dualOptValCL0 : ℝ := sSup (cl.dualFunCL0 '' {lam : Fin m → ℝ |
  (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ cl.lagrangianCL0 f lam) '' cl.policySet)})
theorem dualOptValCL0_def : cl.dualOptValCL0 = sSup (cl.dualFunCL0 '' {lam : Fin m → ℝ |
    (∀ i, 0 ≤ lam i) ∧ BddBelow ((fun f ↦ cl.lagrangianCL0 f lam) '' cl.policySet)}) := by rfl

/-- **Standing assumptions for $\sigma$-finite `(CL0)` (`article.tex:397–407`)**. -/
structure SigmaFiniteCL0Assumption : Prop where
  sigmaFinite_DX0 : SigmaFinite cl.DX0
  atomless_DX0 : IsAtomless cl.DX0
  decomposable_policySet : IsDecomposablePolicySet cl.policySet
  integrable_F0 : ∀ ⦃f⦄, f ∈ cl.policySet → Integrable (fun x ↦ cl.F0 (f x) x) cl.DX0
  integrable_Gi : ∀ ⦃f⦄, f ∈ cl.policySet → ∀ i : Fin m,
    Integrable (fun x ↦ cl.Gi i (f x) x) cl.DX0
  slater : ∃ fS ∈ cl.policySet, ∀ i : Fin m, cl.constraintCL0 fS i < cl.c i
  bddBelow_primalObj : BddBelow (cl.objectiveCL0 '' {f | cl.IsFeasibleCL0 f})

/-- **A. A. Lyapunov Convexity for $\sigma$-finite `(CL0)` (`article.tex:404–407`)**. -/
theorem exists_switchPolicy_integral_convexComb_sigmaFinite
    [SigmaFinite cl.DX0] [IsAtomless cl.DX0] (hdecomp : IsDecomposablePolicySet cl.policySet)
    (hintF0 : ∀ ⦃f⦄, f ∈ cl.policySet → Integrable (fun x ↦ cl.F0 (f x) x) cl.DX0)
    (hintGi : ∀ ⦃f⦄, f ∈ cl.policySet → ∀ i : Fin m,
      Integrable (fun x ↦ cl.Gi i (f x) x) cl.DX0)
    {f₁ f₂ : (Fin d → ℝ) → (Fin k → ℝ)} (hf₁ : f₁ ∈ cl.policySet) (hf₂ : f₂ ∈ cl.policySet)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ fHat ∈ cl.policySet,
      (∫ x, cl.F0 (fHat x) x ∂cl.DX0 =
        α * (∫ x, cl.F0 (f₁ x) x ∂cl.DX0) + (1 - α) * (∫ x, cl.F0 (f₂ x) x ∂cl.DX0)) ∧
      (∀ i : Fin m, ∫ x, cl.Gi i (fHat x) x ∂cl.DX0 =
        α * (∫ x, cl.Gi i (f₁ x) x ∂cl.DX0) + (1 - α) * (∫ x, cl.Gi i (f₂ x) x ∂cl.DX0)) := by
  let eIdx := Fintype.equivFin (Fin (m + 1) × Bool)
  let pairFn : Fin (m + 1) → Bool → (Fin d → ℝ) → ℝ := fun q b x ↦
    let f := if b then f₁ else f₂; Fin.cases (cl.F0 (f x) x) (fun i ↦ cl.Gi i (f x) x) q
  have hpair (q b) : Integrable (pairFn q b) cl.DX0 := by
    cases b <;> [exact Fin.cases (hintF0 hf₂) (hintGi hf₂) q;
      exact Fin.cases (hintF0 hf₁) (hintGi hf₁) q]
  obtain ⟨E, hEm, hE_eq⟩ := SignedMeasure.exists_measurableSet_apply_eq_mul_of_isAtomless_of_null
    (fun idx ↦ cl.DX0.withDensityᵥ (pairFn (eIdx.symm idx).1 (eIdx.symm idx).2))
    (fun _ _ hE h0 ↦ by
      rw [withDensityᵥ_apply (hpair _ _) hE, Measure.restrict_eq_zero.mpr h0,
        integral_zero_measure]) hα0 hα1
  let fHat := switchPolicy E f₁ f₂
  have hsplit (q) (HHat : (Fin d → ℝ) → ℝ) (hInt : Integrable HHat cl.DX0)
      (h1 : ∀ x ∈ E, HHat x = pairFn q true x) (h2 : ∀ x ∉ E, HHat x = pairFn q false x) :
      ∫ x, HHat x ∂cl.DX0 =
        α * (∫ x, pairFn q true x ∂cl.DX0) + (1 - α) * (∫ x, pairFn q false x ∂cl.DX0) := by
    have hE_set (b) : ∫ x in E, pairFn q b x ∂cl.DX0 = α * ∫ x, pairFn q b x ∂cl.DX0 := by
      have h := hE_eq (eIdx (q, b))
      rwa [Equiv.symm_apply_apply, withDensityᵥ_apply (hpair q b) hEm,
        withDensityᵥ_apply (hpair q b) MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← integral_add_compl hEm hInt, setIntegral_congr_fun hEm h1,
      setIntegral_congr_fun hEm.compl h2, hE_set true]
    linarith [integral_add_compl hEm (hpair q false), hE_set false]
  have hfHat : fHat ∈ cl.policySet := (isDecomposablePolicySet_iff.mp hdecomp) hf₁ hf₂ hEm
  have hm (x) (hx : x ∈ E) : fHat x = f₁ x := switchPolicy_of_mem _ _ hx
  have hnm (x) (hx : x ∉ E) : fHat x = f₂ x := switchPolicy_of_notMem _ _ hx
  refine ⟨fHat, hfHat, hsplit 0 _ (hintF0 hfHat) (fun x hx ↦ by simp [pairFn, hm x hx])
    (fun x hx ↦ by simp [pairFn, hnm x hx]), fun i ↦ hsplit i.succ _ (hintGi hfHat i)
    (fun x hx ↦ by simp [pairFn, hm x hx]) (fun x hx ↦ by simp [pairFn, hnm x hx])⟩

/-- **Epigraph cost-constraint set $\mathcal{C}_{\mathrm{CL0}}$ of `(CL0)`**. -/
def costConstraintSetCL0 : Set (ℝ × (Fin m → ℝ)) := { u : ℝ × (Fin m → ℝ) | ∃ f ∈ cl.policySet,
  cl.objectiveCL0 f ≤ u.1 ∧ ∀ i : Fin m, cl.constraintCL0 f i - cl.c i ≤ u.2 i }
@[simp] theorem mem_costConstraintSetCL0_iff {u : ℝ × (Fin m → ℝ)} :
    u ∈ cl.costConstraintSetCL0 ↔ ∃ f ∈ cl.policySet,
      cl.objectiveCL0 f ≤ u.1 ∧ ∀ i, cl.constraintCL0 f i - cl.c i ≤ u.2 i := by rfl

/-- **Exact convexity of `cl.costConstraintSetCL0` (`article.tex:404–407`)** without closure. -/
theorem convex_costConstraintSetCL0_sigmaFinite
    [SigmaFinite cl.DX0] [IsAtomless cl.DX0] (hdecomp : IsDecomposablePolicySet cl.policySet)
    (hintF0 : ∀ ⦃f⦄, f ∈ cl.policySet → Integrable (fun x ↦ cl.F0 (f x) x) cl.DX0)
    (hintGi : ∀ ⦃f⦄, f ∈ cl.policySet → ∀ i : Fin m,
      Integrable (fun x ↦ cl.Gi i (f x) x) cl.DX0) :
    Convex ℝ cl.costConstraintSetCL0 := by
  intro u hu v hv α β hα0 hβ0 hαβ
  obtain ⟨hα1, rfl⟩ : α ≤ 1 ∧ β = 1 - α := ⟨by linarith, by linarith⟩
  rcases cl.mem_costConstraintSetCL0_iff.mp hu with ⟨f₁, hf₁, hu0, hu1⟩
  rcases cl.mem_costConstraintSetCL0_iff.mp hv with ⟨f₂, hf₂, hv0, hv1⟩
  obtain ⟨fHat, hfHat, hF0_eq, hGi_eq⟩ := cl.exists_switchPolicy_integral_convexComb_sigmaFinite
    hdecomp hintF0 hintGi hf₁ hf₂ hα0 hα1
  refine cl.mem_costConstraintSetCL0_iff.mpr ⟨fHat, hfHat, ?_, fun i ↦ ?_⟩
  · change cl.objectiveCL0 fHat ≤ α * u.1 + (1 - α) * v.1
    rw [cl.objectiveCL0_def] at hu0 hv0 ⊢; rw [hF0_eq]; nlinarith
  · change cl.constraintCL0 fHat i - cl.c i ≤ α * u.2 i + (1 - α) * v.2 i
    simp_rw [cl.constraintCL0_def] at hu1 hv1 ⊢; rw [hGi_eq i]; nlinarith [hu1 i, hv1 i]

/-- **Perturbed utility-constraint hypograph set of `(CL0)` (`article.tex:405`)**. -/
def utilityHypographCL0 : Set (ℝ × (Fin 0 → ℝ) × (Fin m → ℝ)) := { w | ∃ f ∈ cl.policySet,
  w.1 ≤ -cl.objectiveCL0 f ∧ ∀ i : Fin m, w.2.2 i ≤ cl.c i - cl.constraintCL0 f i }
@[simp] theorem mem_utilityHypographCL0_iff {w : ℝ × (Fin 0 → ℝ) × (Fin m → ℝ)} :
    w ∈ cl.utilityHypographCL0 ↔ ∃ f ∈ cl.policySet,
      w.1 ≤ -cl.objectiveCL0 f ∧ ∀ i : Fin m, w.2.2 i ≤ cl.c i - cl.constraintCL0 f i := by rfl

/-- **Exact convexity of `cl.utilityHypographCL0` (`article.tex:404–407`)**. -/
theorem convex_utilityHypographCL0_sigmaFinite
    [SigmaFinite cl.DX0] [IsAtomless cl.DX0] (hdecomp : IsDecomposablePolicySet cl.policySet)
    (hintF0 : ∀ ⦃f⦄, f ∈ cl.policySet → Integrable (fun x ↦ cl.F0 (f x) x) cl.DX0)
    (hintGi : ∀ ⦃f⦄, f ∈ cl.policySet → ∀ i : Fin m,
      Integrable (fun x ↦ cl.Gi i (f x) x) cl.DX0) :
    Convex ℝ cl.utilityHypographCL0 := by
  intro u hu v hv α β hα0 hβ0 hαβ
  rcases cl.mem_utilityHypographCL0_iff.mp hu with ⟨f₁, hf₁, hu1, hu2⟩
  rcases cl.mem_utilityHypographCL0_iff.mp hv with ⟨f₂, hf₂, hv1, hv2⟩
  rcases cl.convex_costConstraintSetCL0_sigmaFinite hdecomp hintF0 hintGi
    (x := (-u.1, fun i ↦ -u.2.2 i)) (y := (-v.1, fun i ↦ -v.2.2 i))
    (cl.mem_costConstraintSetCL0_iff.mpr ⟨f₁, hf₁, by dsimp; linarith,
      fun i ↦ by dsimp; linarith [hu2 i]⟩)
    (cl.mem_costConstraintSetCL0_iff.mpr ⟨f₂, hf₂, by dsimp; linarith,
      fun i ↦ by dsimp; linarith [hv2 i]⟩) hα0 hβ0 hαβ with ⟨f, hf, h0, h1⟩
  exact cl.mem_utilityHypographCL0_iff.mpr ⟨f, hf, by dsimp at h0 ⊢; linarith,
    fun i ↦ by have hi := h1 i; dsimp at hi ⊢; linarith⟩

private theorem dualFunCL0_le_primalOptValCL0
    {f₀ : (Fin d → ℝ) → (Fin k → ℝ)} (hfeas₀ : cl.IsFeasibleCL0 f₀)
    {lam : Fin m → ℝ} (hlam : ∀ i : Fin m, 0 ≤ lam i)
    (hbdd : BddBelow ((fun f ↦ cl.lagrangianCL0 f lam) '' cl.policySet)) :
    cl.dualFunCL0 lam ≤ cl.primalOptValCL0 := by
  rw [cl.primalOptValCL0_def]; refine le_csInf ⟨_, f₀, hfeas₀, rfl⟩ fun _ ⟨f, hf, h⟩ ↦ h ▸ ?_
  rw [cl.dualFunCL0_def]
  have hsum : ∑ i : Fin m, lam i * (cl.constraintCL0 f i - cl.c i) ≤ 0 := Finset.sum_nonpos
    fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i)
      (sub_nonpos.mpr ((cl.isFeasibleCL0_iff.mp hf).2 i))
  exact (csInf_le hbdd ⟨f, (cl.isFeasibleCL0_iff.mp hf).1, rfl⟩).trans
    (by dsimp only; rw [cl.lagrangianCL0_def]; linarith)

/-- **Direct $\sigma$-finite strong duality for `(CL0)` (`article.tex:399–407`)**. -/
theorem strong_duality_sigmaFinite_CL0 (hassu : cl.SigmaFiniteCL0Assumption) :
    ∃ lam : Fin m → ℝ, (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ f ∈ cl.policySet, cl.primalOptValCL0 ≤ cl.lagrangianCL0 f lam) ∧
      cl.dualFunCL0 lam = cl.primalOptValCL0 ∧ cl.primalOptValCL0 = cl.dualOptValCL0 := by
  have hsf := hassu.sigmaFinite_DX0; have hatom := hassu.atomless_DX0
  let wf : ((Fin d → ℝ) → (Fin k → ℝ)) → ℝ × (Fin 0 → ℝ) × (Fin m → ℝ) :=
    fun f ↦ (-cl.objectiveCL0 f, (0 : Fin 0 → ℝ), fun i ↦ cl.c i - cl.constraintCL0 f i)
  have hwf : ∀ {f}, f ∈ cl.policySet → wf f ∈ cl.utilityHypographCL0 :=
    fun hf ↦ cl.mem_utilityHypographCL0_iff.mpr ⟨_, hf, le_rfl, fun _ ↦ le_rfl⟩
  have hdown : ∀ ⦃w w' : ℝ × (Fin 0 → ℝ) × (Fin m → ℝ)⦄, w ∈ cl.utilityHypographCL0 →
      w'.1 ≤ w.1 → (∀ j, w'.2.1 j ≤ w.2.1 j) → (∀ i, w'.2.2 i ≤ w.2.2 i) →
      w' ∈ cl.utilityHypographCL0 := fun _ _ hw h1 _ h22 ↦
    let ⟨f, hf, hw1, hw2⟩ := cl.mem_utilityHypographCL0_iff.mp hw
    cl.mem_utilityHypographCL0_iff.mpr ⟨f, hf, h1.trans hw1, fun i ↦ (h22 i).trans (hw2 i)⟩
  have hopt : ∀ w ∈ cl.utilityHypographCL0,
      (∀ j, 0 ≤ w.2.1 j) → (∀ i, 0 ≤ w.2.2 i) → w.1 ≤ -cl.primalOptValCL0 := by
    rintro w hw _ hw22; obtain ⟨f, hf, hw1, hw2⟩ := cl.mem_utilityHypographCL0_iff.mp hw
    rw [cl.primalOptValCL0_def]; linarith [csInf_le hassu.bddBelow_primalObj
      ⟨f, cl.isFeasibleCL0_iff.mpr ⟨hf, fun i ↦ by linarith [hw22 i, hw2 i]⟩, rfl⟩]
  obtain ⟨fS, hfS, hstrict⟩ := hassu.slater
  obtain ⟨lam, _, hlam_nonneg, _, hsep⟩ := exists_nonneg_multipliers_of_convex hdown hopt
    (hwf hfS) (fun j ↦ Fin.elim0 j) (fun i ↦ sub_pos.mpr (hstrict i))
    (cl.convex_utilityHypographCL0_sigmaFinite hassu.decomposable_policySet
      hassu.integrable_F0 hassu.integrable_Gi)
  have hLag_ge : ∀ f ∈ cl.policySet, cl.primalOptValCL0 ≤ cl.lagrangianCL0 f lam := fun f hf ↦ by
    have h1 := hsep _ (hwf hf)
    simp only [wf, Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_sub,
      Finset.sum_sub_distrib] at h1
    rw [cl.lagrangianCL0_def]; simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  have hbdd_lag : BddBelow ((fun f ↦ cl.lagrangianCL0 f lam) '' cl.policySet) :=
    ⟨cl.primalOptValCL0, fun _ ⟨f, hf, h⟩ ↦ h ▸ hLag_ge f hf⟩
  have hfeasS : cl.IsFeasibleCL0 fS := cl.isFeasibleCL0_iff.mpr ⟨hfS, fun i ↦ (hstrict i).le⟩
  have hle {l : Fin m → ℝ} (hl : ∀ i, 0 ≤ l i)
      (hb : BddBelow ((fun f ↦ cl.lagrangianCL0 f l) '' cl.policySet)) :=
    cl.dualFunCL0_le_primalOptValCL0 hfeasS hl hb
  have hdual_eq : cl.dualFunCL0 lam = cl.primalOptValCL0 := le_antisymm (hle hlam_nonneg hbdd_lag)
    (by rw [cl.dualFunCL0_def]
        exact le_csInf ⟨_, fS, hfS, rfl⟩ fun _ ⟨f, hf, h⟩ ↦ h ▸ hLag_ge f hf)
  refine ⟨lam, hlam_nonneg, hLag_ge, hdual_eq, le_antisymm ?_ ?_⟩
  · rw [← hdual_eq, cl.dualOptValCL0_def]
    exact le_csSup ⟨_, fun _ ⟨_, ⟨hl, hb⟩, h⟩ ↦ h ▸ hle hl hb⟩ ⟨_, ⟨hlam_nonneg, hbdd_lag⟩, rfl⟩
  · rw [cl.dualOptValCL0_def]
    exact csSup_le ⟨_, lam, ⟨hlam_nonneg, hbdd_lag⟩, rfl⟩ fun _ ⟨_, ⟨hl, hb⟩, h⟩ ↦ h ▸ hle hl hb

/-- Radon–Nikodym change of variables for $\sigma$-finite measures. -/
theorem integral_mul_rnWeight_sigmaFinite [SigmaFinite cl.DX0] {i : Fin m}
    [SigmaFinite (cl.DX i)] (hac : cl.DX i ≪ cl.DX0) (Z : (Fin d → ℝ) → ℝ) :
    ∫ x, Z x * cl.rnWeight i x ∂cl.DX0 = ∫ x, Z x ∂(cl.DX i) := by
  rw [← Measure.withDensity_rnDeriv_eq (cl.DX i) cl.DX0 hac,
    integral_withDensity_eq_integral_toReal_smul
      ((cl.DX i).measurable_rnDeriv cl.DX0) ((cl.DX i).rnDeriv_lt_top cl.DX0)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [rnWeight_def, smul_eq_mul, mul_comm])

/-- Exact equivalence `(CL) = (CL0)` in the $\sigma$-finite setting. -/
theorem problem_reformulation_sigmaFinite
    [SigmaFinite cl.DX0] [∀ i : Fin m, SigmaFinite (cl.DX i)]
    (ac_DX : ∀ i : Fin m, cl.DX i ≪ cl.DX0)
    (hTower0 : ∀ ⦃f⦄, f ∈ cl.policySet →
      ∫ x, cl.F0 (f x) x ∂cl.DX0 = ∫ xy, cl.ℓ0 (f xy.1, xy.2) ∂cl.D0)
    (hTower : ∀ ⦃f⦄, f ∈ cl.policySet → ∀ i : Fin m,
      ∫ x, cl.Fi i (f x) x ∂(cl.DX i) = ∫ xy, cl.ℓ i (f xy.1, xy.2) ∂(cl.D i)) :
    (∀ f ∈ cl.policySet, cl.objectiveCL0 f = cl.objectiveCL f) ∧
    (∀ f ∈ cl.policySet, ∀ i : Fin m, cl.constraintCL0 f i = cl.constraintCL f i) ∧
    (∀ f, cl.IsFeasibleCL0 f ↔ cl.IsFeasibleCL f) ∧
    (∀ f ∈ cl.policySet, ∀ lam : Fin m → ℝ, cl.lagrangianCL0 f lam = cl.lagrangianCL f lam) ∧
    (∀ lam : Fin m → ℝ, cl.dualFunCL0 lam = cl.dualFunCL lam) ∧
    cl.primalOptValCL0 = cl.primalOptValCL ∧ cl.dualOptValCL0 = cl.dualOptValCL := by
  have hObj (f) (hf : f ∈ cl.policySet) : cl.objectiveCL0 f = cl.objectiveCL f :=
    (cl.objectiveCL0_def f).trans ((hTower0 hf).trans (cl.objectiveCL_def f).symm)
  have hConstr (f) (hf : f ∈ cl.policySet) (i) : cl.constraintCL0 f i = cl.constraintCL f i := by
    rw [cl.constraintCL0_def, cl.constraintCL_def]; simp_rw [Gi_apply]
    rw [cl.integral_mul_rnWeight_sigmaFinite (ac_DX i), hTower hf i]
  have hFeas (f) : cl.IsFeasibleCL0 f ↔ cl.IsFeasibleCL f := by
    rw [cl.isFeasibleCL0_iff, cl.isFeasibleCL_iff]
    exact and_congr_right fun hf ↦ forall_congr' fun i ↦ by rw [hConstr f hf i]
  have hLag (f) (hf : f ∈ cl.policySet) (lam) :
      cl.lagrangianCL0 f lam = cl.lagrangianCL f lam := by
    rw [cl.lagrangianCL0_def, cl.lagrangianCL_def, hObj f hf]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hConstr f hf i]
  have hDualFun (lam) : cl.dualFunCL0 lam = cl.dualFunCL lam := by
    rw [cl.dualFunCL0_def, cl.dualFunCL_def, image_congr fun f hf ↦ hLag f hf lam]
  refine ⟨hObj, hConstr, hFeas, hLag, hDualFun, ?_, ?_⟩
  · rw [cl.primalOptValCL0_def, cl.primalOptValCL_def,
      show {f | cl.IsFeasibleCL0 f} = {f | cl.IsFeasibleCL f} from Set.ext hFeas]
    exact congrArg sInf (image_congr fun f hf ↦ hObj f (cl.isFeasibleCL_iff.mp hf).1)
  · rw [cl.dualOptValCL0_def, cl.dualOptValCL_def]; congr 1; ext v
    simp only [mem_image, mem_ofPred_eq, hDualFun]
    exact exists_congr fun lam ↦ and_congr_left fun _ ↦
      by rw [image_congr fun f hf ↦ hLag f hf lam]

/-- **Direct $\sigma$-finite strong duality for `(CL)` (`article.tex:397–407`)**. -/
theorem strong_duality_sigmaFinite_CL
    (hassu : cl.SigmaFiniteCL0Assumption) [∀ i : Fin m, SigmaFinite (cl.DX i)]
    (ac_DX : ∀ i : Fin m, cl.DX i ≪ cl.DX0)
    (hTower0 : ∀ ⦃f⦄, f ∈ cl.policySet →
      ∫ x, cl.F0 (f x) x ∂cl.DX0 = ∫ xy, cl.ℓ0 (f xy.1, xy.2) ∂cl.D0)
    (hTower : ∀ ⦃f⦄, f ∈ cl.policySet → ∀ i : Fin m,
      ∫ x, cl.Fi i (f x) x ∂(cl.DX i) = ∫ xy, cl.ℓ i (f xy.1, xy.2) ∂(cl.D i)) :
    ∃ lam : Fin m → ℝ, (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ f ∈ cl.policySet, cl.primalOptValCL ≤ cl.lagrangianCL f lam) ∧
      cl.dualFunCL lam = cl.primalOptValCL ∧ cl.primalOptValCL = cl.dualOptValCL ∧
      cl.dualFunCL0 lam = cl.primalOptValCL0 ∧ cl.primalOptValCL0 = cl.dualOptValCL0 := by
  have hsf := hassu.sigmaFinite_DX0
  obtain ⟨lam, hlam, hLag0, hDual0, hGap0⟩ := cl.strong_duality_sigmaFinite_CL0 hassu
  obtain ⟨_, _, _, hLagEq, hDualFun, hP, hD⟩ :=
    cl.problem_reformulation_sigmaFinite ac_DX hTower0 hTower
  exact ⟨lam, hlam, fun f hf ↦ hP ▸ hLagEq f hf lam ▸ hLag0 f hf,
    hDualFun lam ▸ hP ▸ hDual0, hP ▸ hD ▸ hGap0, hDual0, hGap0⟩

end SigmaFiniteCLProgram

namespace RiskConstrainedLearning

variable {Ω : Type*} [MeasurableSpace Ω] {d k m : ℕ} (rcl : RiskConstrainedLearning Ω d k m)

/-- **Section IV risk-neutral setting (`article.tex:384–396`)**. -/
structure IsRiskNeutral : Prop where
  ρ0_eq : rcl.ρ0 = expectationRisk (rcl.μ.map rcl.X0)
  ρ_eq : ∀ i : Fin m, rcl.ρ i = expectationRisk (rcl.μ.map (rcl.X i))
  ρHat0_eq : rcl.ρHat0 = condExpectationMapping rcl.DY0
  ρHat_eq : ∀ i : Fin m, rcl.ρHat i = condExpectationMapping (rcl.DY i)

private theorem expectationRisk_eval_eq_integral {α : Type*} [MeasurableSpace α]
    (P : Measure α) (Z : α → ℝ) : (expectationRisk P).eval Z = ∫ x, Z x ∂P := by
  by_cases hZ : Integrable Z P <;>
    [exact expectationRisk_eval P hZ;
     rw [ConvexLscPosHomRisk.eval_of_not_integrable _ hZ, integral_undef hZ]]

/-- **Tower-property reduction of the `(RCL)` objective to `(CL)` (`article.tex:385–396`)**. -/
theorem objectiveRCL_eq_integral_D0 (hrn : rcl.IsRiskNeutral) (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) :
    rcl.objectiveRCL f = ∫ xy, rcl.ℓ0 (f xy.1, xy.2) ∂rcl.D0 := by
  rw [rcl.objectiveRCL_def, hrn.ρ0_eq, expectationRisk_eval_eq_integral, ← rcl.DX0_def,
    hrn.ρHat0_eq, integral_condExpectationMapping_eq_integral_compProd rcl.DX0 rcl.DY0 rcl.ℓ0 f
      (by rw [rcl.DX0_compProd_DY0]; exact rcl.integrable_loss0 hassu3 hf), rcl.DX0_compProd_DY0]

/-- **Tower-property reduction of `(RCL)` constraints to `(CL)` (`article.tex:385–396`)**. -/
theorem constraintRCL_eq_integral_D (hrn : rcl.IsRiskNeutral) (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) (i : Fin m) :
    rcl.constraintRCL f i = ∫ xy, rcl.ℓ i (f xy.1, xy.2) ∂(rcl.D i) := by
  rw [rcl.constraintRCL_def, hrn.ρ_eq i, expectationRisk_eval_eq_integral, ← rcl.DX_def i,
    hrn.ρHat_eq i, integral_condExpectationMapping_eq_integral_compProd
      (rcl.DX i) (rcl.DY i) (rcl.ℓ i) f
      (by rw [rcl.DX_compProd_DY i]; exact rcl.integrable_loss hassu3 hf i), rcl.DX_compProd_DY i]

/-- **Reformulated `(CL0)` objective (`article.tex:399–404`)**. -/
theorem objectiveRCL0_eq_integral_F0 (hrn : rcl.IsRiskNeutral) (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.objectiveRCL0 f = ∫ x, rcl.F0 (f x) x ∂rcl.DX0 := by
  rw [rcl.objectiveRCL0_def, hrn.ρ0_eq, expectationRisk_eval_eq_integral, ← rcl.DX0_def]

/-- **Reformulated `(CL0)` constraints (`article.tex:399–404`)**. -/
theorem constraintRCL0_eq_integral_Gi (hrn : rcl.IsRiskNeutral)
    (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : f ∈ rcl.policySet) (i : Fin m) :
    rcl.constraintRCL0 f i = ∫ x, rcl.Gi i (f x) x ∂rcl.DX0 := by
  rw [rcl.constraintRCL0_def, rcl.rhoTilde_Gi_eq_rho_Fi hassu2 hassu3 hf i,
    hrn.ρ_eq i, expectationRisk_eval_eq_integral, ← rcl.DX_def i]
  simp_rw [rcl.Gi_apply]; rw [rcl.integral_mul_rnWeight hassu2 i]

/-- Realize a `RiskConstrainedLearning` problem as a `SigmaFiniteCLProgram`. -/
noncomputable def toSigmaFiniteCLProgram : SigmaFiniteCLProgram d k m where
  DX0 := rcl.DX0; DX := rcl.DX; D0 := rcl.D0; D := rcl.D
  policySet := rcl.policySet; ℓ0 := rcl.ℓ0; ℓ := rcl.ℓ; F0 := rcl.F0; Fi := rcl.Fi; c := rcl.c

@[simp] theorem toSigmaFiniteCLProgram_DX0 : rcl.toSigmaFiniteCLProgram.DX0 = rcl.DX0 := by rfl
@[simp] theorem toSigmaFiniteCLProgram_DX : rcl.toSigmaFiniteCLProgram.DX = rcl.DX := by rfl
@[simp] theorem toSigmaFiniteCLProgram_D0 : rcl.toSigmaFiniteCLProgram.D0 = rcl.D0 := by rfl
@[simp] theorem toSigmaFiniteCLProgram_D : rcl.toSigmaFiniteCLProgram.D = rcl.D := by rfl
@[simp] theorem toSigmaFiniteCLProgram_policySet :
    rcl.toSigmaFiniteCLProgram.policySet = rcl.policySet := by rfl
@[simp] theorem toSigmaFiniteCLProgram_F0 : rcl.toSigmaFiniteCLProgram.F0 = rcl.F0 := by rfl
@[simp] theorem toSigmaFiniteCLProgram_Fi : rcl.toSigmaFiniteCLProgram.Fi = rcl.Fi := by rfl
@[simp] theorem toSigmaFiniteCLProgram_c : rcl.toSigmaFiniteCLProgram.c = rcl.c := by rfl
theorem toSigmaFiniteCLProgram_Gi (i : Fin m) (z : Fin k → ℝ) (x : Fin d → ℝ) :
    rcl.toSigmaFiniteCLProgram.Gi i z x = rcl.Gi i z x := by
  rw [SigmaFiniteCLProgram.Gi_apply, rcl.Gi_apply, SigmaFiniteCLProgram.rnWeight_def,
    rcl.rnWeight_def]; rfl
theorem toSigmaFiniteCLProgram_objectiveCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) :
    rcl.toSigmaFiniteCLProgram.objectiveCL0 f = ∫ x, rcl.F0 (f x) x ∂rcl.DX0 :=
  by rw [SigmaFiniteCLProgram.objectiveCL0_def]; rfl
theorem toSigmaFiniteCLProgram_constraintCL0 (f : (Fin d → ℝ) → (Fin k → ℝ)) (i : Fin m) :
    rcl.toSigmaFiniteCLProgram.constraintCL0 f i = ∫ x, rcl.Gi i (f x) x ∂rcl.DX0 :=
  by rw [SigmaFiniteCLProgram.constraintCL0_def]; simp_rw [toSigmaFiniteCLProgram_Gi]; rfl

private theorem toSigmaFiniteCLProgram_hyps
    (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3) :
    SigmaFinite rcl.toSigmaFiniteCLProgram.DX0 ∧ IsAtomless rcl.toSigmaFiniteCLProgram.DX0 ∧
    (∀ ⦃f⦄, f ∈ rcl.toSigmaFiniteCLProgram.policySet → Integrable
      (fun x ↦ rcl.toSigmaFiniteCLProgram.F0 (f x) x) rcl.toSigmaFiniteCLProgram.DX0) ∧
    (∀ ⦃f⦄, f ∈ rcl.toSigmaFiniteCLProgram.policySet → ∀ i : Fin m, Integrable
      (fun x ↦ rcl.toSigmaFiniteCLProgram.Gi i (f x) x) rcl.toSigmaFiniteCLProgram.DX0) :=
  ⟨by rw [toSigmaFiniteCLProgram_DX0]; infer_instance, hassu2.atomless_DX0,
   fun _ hf ↦ rcl.integrable_F0 hassu3 hf, fun _ hf i ↦ by
     rw [toSigmaFiniteCLProgram_DX0]
     simpa only [toSigmaFiniteCLProgram_Gi] using rcl.integrable_Gi hassu2 hassu3 hf i⟩

/-- **A. A. Lyapunov convexity for `(CL0)` (`article.tex:404–407`)**. -/
theorem exists_switchPolicy_integral_F0_Gi_convexComb
    (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    {f₁ f₂ : (Fin d → ℝ) → (Fin k → ℝ)} (hf₁ : f₁ ∈ rcl.policySet) (hf₂ : f₂ ∈ rcl.policySet)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ fHat ∈ rcl.policySet,
      (∫ x, rcl.F0 (fHat x) x ∂rcl.DX0 =
        α * (∫ x, rcl.F0 (f₁ x) x ∂rcl.DX0) + (1 - α) * (∫ x, rcl.F0 (f₂ x) x ∂rcl.DX0)) ∧
      (∀ i : Fin m, ∫ x, rcl.Gi i (fHat x) x ∂rcl.DX0 =
        α * (∫ x, rcl.Gi i (f₁ x) x ∂rcl.DX0) + (1 - α) * (∫ x, rcl.Gi i (f₂ x) x ∂rcl.DX0)) := by
  obtain ⟨_, _, hintF0, hintGi⟩ := rcl.toSigmaFiniteCLProgram_hyps hassu2 hassu3
  simpa only [toSigmaFiniteCLProgram_policySet, toSigmaFiniteCLProgram_DX0,
    toSigmaFiniteCLProgram_F0, toSigmaFiniteCLProgram_Gi] using
    rcl.toSigmaFiniteCLProgram.exists_switchPolicy_integral_convexComb_sigmaFinite
      hassu3.decomposable_policySet hintF0 hintGi hf₁ hf₂ hα0 hα1

/-- Epigraph cost-constraint set $\mathcal{C}_{\mathrm{CL0}}$ of `(CL0)`. -/
def costConstraintSetCL0 : Set (ℝ × (Fin m → ℝ)) := { u : ℝ × (Fin m → ℝ) | ∃ f ∈ rcl.policySet,
  (∫ x, rcl.F0 (f x) x ∂rcl.DX0 ≤ u.1) ∧ ∀ i, (∫ x, rcl.Gi i (f x) x ∂rcl.DX0) - rcl.c i ≤ u.2 i }
@[simp] theorem mem_costConstraintSetCL0_iff {u : ℝ × (Fin m → ℝ)} :
    u ∈ rcl.costConstraintSetCL0 ↔ ∃ f ∈ rcl.policySet,
      (∫ x, rcl.F0 (f x) x ∂rcl.DX0 ≤ u.1) ∧
      ∀ i, (∫ x, rcl.Gi i (f x) x ∂rcl.DX0) - rcl.c i ≤ u.2 i := by rfl

/-- **Exact convexity of the risk-neutral cost-constraint set (`article.tex:404–407`)**. -/
theorem convex_costConstraintSetCL0 (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3) :
    Convex ℝ rcl.costConstraintSetCL0 := by
  obtain ⟨_, _, hintF0, hintGi⟩ := rcl.toSigmaFiniteCLProgram_hyps hassu2 hassu3
  have heq : rcl.costConstraintSetCL0 = rcl.toSigmaFiniteCLProgram.costConstraintSetCL0 := Set.ext
    fun _ ↦ by simp only [mem_costConstraintSetCL0_iff,
      SigmaFiniteCLProgram.mem_costConstraintSetCL0_iff, toSigmaFiniteCLProgram_policySet,
      toSigmaFiniteCLProgram_objectiveCL0, toSigmaFiniteCLProgram_constraintCL0,
      toSigmaFiniteCLProgram_c]
  rw [heq]; exact rcl.toSigmaFiniteCLProgram.convex_costConstraintSetCL0_sigmaFinite
    hassu3.decomposable_policySet hintF0 hintGi

/-- **Section IV Main Result: Strong Duality for Risk-Neutral Constrained Learning `(CL)`
(`article.tex:397–407`)**, routed via `toSigmaFiniteCLProgram` &
`strong_duality_sigmaFinite_CL0`. -/
theorem strong_duality_risk_neutral_CL
    (hrn : rcl.IsRiskNeutral) (hassu2 : rcl.Assumption2) (hassu3 : rcl.Assumption3)
    (hslater : rcl.SlaterRCL) (hbdd : BddBelow (rcl.objectiveRCL '' {f | rcl.IsFeasibleRCL f})) :
    ∃ lam : Fin m → ℝ, (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ f ∈ rcl.policySet,
        rcl.primalOptValRCL ≤ (∫ xy, rcl.ℓ0 (f xy.1, xy.2) ∂rcl.D0) +
          ∑ i : Fin m, lam i * ((∫ xy, rcl.ℓ i (f xy.1, xy.2) ∂(rcl.D i)) - rcl.c i)) ∧
      rcl.dualFunRCL lam = rcl.primalOptValRCL ∧ rcl.primalOptValRCL = rcl.dualOptValRCL ∧
      rcl.dualFunRCL0 lam = rcl.primalOptValRCL0 ∧ rcl.primalOptValRCL0 = rcl.dualOptValRCL0 := by
  let cl := rcl.toSigmaFiniteCLProgram
  obtain ⟨hsf, hatom, hintF0, hintGi⟩ := rcl.toSigmaFiniteCLProgram_hyps hassu2 hassu3
  obtain ⟨_, _, hFeasR, hLagR, hDualFunR, hPrimalR, hDualOptR⟩ :=
    rcl.thm_problem_reformulation hassu2 hassu3
  have hObj (f) : cl.objectiveCL0 f = rcl.objectiveRCL0 f :=
    (rcl.toSigmaFiniteCLProgram_objectiveCL0 f).trans
      (rcl.objectiveRCL0_eq_integral_F0 hrn f).symm
  have hConstr {f} (hf : f ∈ rcl.policySet) (i) : cl.constraintCL0 f i = rcl.constraintRCL0 f i :=
    (rcl.toSigmaFiniteCLProgram_constraintCL0 f i).trans
      (rcl.constraintRCL0_eq_integral_Gi hrn hassu2 hassu3 hf i).symm
  have hFeas (f) : cl.IsFeasibleCL0 f ↔ rcl.IsFeasibleRCL0 f := by
    rw [SigmaFiniteCLProgram.isFeasibleCL0_iff, rcl.isFeasibleRCL0_iff,
      toSigmaFiniteCLProgram_policySet, toSigmaFiniteCLProgram_c]
    exact and_congr_right fun hf ↦ forall_congr' fun i ↦ by rw [hConstr hf i]
  have hPrimal0 : cl.primalOptValCL0 = rcl.primalOptValRCL0 := by
    rw [SigmaFiniteCLProgram.primalOptValCL0_def, rcl.primalOptValRCL0_def]
    simp only [hObj, hFeas]
  have hLag0 {f} (hf : f ∈ rcl.policySet) (lam) :
      cl.lagrangianCL0 f lam = rcl.lagrangianRCL0 f lam := by
    rw [SigmaFiniteCLProgram.lagrangianCL0_def, rcl.lagrangianRCL0_def, hObj,
      toSigmaFiniteCLProgram_c]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hConstr hf i]
  have hDualFun0 (lam) : cl.dualFunCL0 lam = rcl.dualFunRCL0 lam := by
    rw [SigmaFiniteCLProgram.dualFunCL0_def, rcl.dualFunRCL0_def,
      toSigmaFiniteCLProgram_policySet, image_congr fun f hf ↦ hLag0 hf lam]
  have hDualOpt0 : cl.dualOptValCL0 = rcl.dualOptValRCL0 := by
    rw [SigmaFiniteCLProgram.dualOptValCL0_def, rcl.dualOptValRCL0_def]; congr 1; ext v
    simp only [mem_image, mem_ofPred_eq, hDualFun0]
    exact exists_congr fun lam ↦ and_congr_left fun _ ↦ by
      rw [toSigmaFiniteCLProgram_policySet, image_congr fun f hf ↦ hLag0 hf lam]
  obtain ⟨fS, hfS, hs⟩ := (rcl.slaterRCL_iff_slaterRCL0 hassu2 hassu3).mp hslater
  have hslaterCL0 : ∃ fS ∈ cl.policySet, ∀ i, cl.constraintCL0 fS i < cl.c i :=
    ⟨fS, hfS, fun i ↦ by rw [hConstr hfS i, toSigmaFiniteCLProgram_c]; exact hs i⟩
  have hbddCL0 : BddBelow (cl.objectiveCL0 '' {f | cl.IsFeasibleCL0 f}) :=
    ⟨hbdd.choose, fun _ ⟨f, hf, h⟩ ↦ h ▸ hObj f ▸ rcl.objectiveRCL0_eq_objectiveRCL f ▸
      hbdd.choose_spec ⟨f, (hFeasR f).mp ((hFeas f).mp hf), rfl⟩⟩
  obtain ⟨lam, hlam_nonneg, hLag, hDual, hGap⟩ := cl.strong_duality_sigmaFinite_CL0
    ⟨hsf, hatom, hassu3.decomposable_policySet, hintF0, hintGi, hslaterCL0, hbddCL0⟩
  refine ⟨lam, hlam_nonneg, fun f hf ↦ ?_,
    hDualFunR lam ▸ hPrimalR ▸ hDualFun0 lam ▸ hPrimal0 ▸ hDual,
    hPrimalR ▸ hDualOptR ▸ hPrimal0 ▸ hDualOpt0 ▸ hGap,
    hDualFun0 lam ▸ hPrimal0 ▸ hDual, hPrimal0 ▸ hDualOpt0 ▸ hGap⟩
  have h1 := hLag f hf
  rw [hPrimal0, hPrimalR, hLag0 hf lam, hLagR f hf lam, rcl.lagrangianRCL_def,
    rcl.objectiveRCL_eq_integral_D0 hrn hassu3 hf] at h1
  simp_rw [rcl.constraintRCL_eq_integral_D hrn hassu3 hf] at h1; exact h1

end RiskConstrainedLearning

private def witnessPolicySet : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) :=
  { f : (Fin 1 → ℝ) → (Fin 1 → ℝ) | Measurable f ∧ ∀ x, f x 0 = 0 ∨ f x 0 = 1 / 2 }

private theorem isDecomposable_witnessPolicySet : IsDecomposablePolicySet witnessPolicySet :=
  isDecomposablePolicySet_iff.mpr fun _ hf₁ _ hf₂ E hE ↦
    ⟨Measurable.switchPolicy hE hf₁.1 hf₂.1, fun x ↦ by
      by_cases hx : x ∈ E <;>
        [rw [switchPolicy_of_mem _ _ hx]; rw [switchPolicy_of_notMem _ _ hx]] <;>
        [exact hf₁.2 x; exact hf₂.2 x]⟩

private noncomputable def nonconvexBump (z : Fin 1 → ℝ) : ℝ :=
  if z 0 = 0 then 0 else 1 + Real.sin (z 0) ^ 2

private theorem measurable_nonconvexBump {α : Type*} [MeasurableSpace α]
    {g : α → Fin 1 → ℝ} (hg : Measurable g) : Measurable (fun a ↦ nonconvexBump (g a)) := by
  classical
  exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply 0).comp hg) measurable_const)
    measurable_const (measurable_const.add ((Real.continuous_sin.measurable.comp
      ((measurable_pi_apply 0).comp hg)).pow_const 2))

private theorem nonconvexBump_nonneg_le_two (z : Fin 1 → ℝ) :
    0 ≤ nonconvexBump z ∧ nonconvexBump z ≤ 2 := by
  dsimp [nonconvexBump]; split_ifs <;>
    [exact ⟨le_rfl, by norm_num⟩; exact ⟨by positivity, by linarith [Real.sin_sq_le_one (z 0)]⟩]

/-- **Concrete $\sigma$-finite Lebesgue witness (`article.tex:398, 405`)**. -/
noncomputable def lebesgueSigmaFiniteCL : SigmaFiniteCLProgram 1 1 1 where
  DX0 := (volume : Measure (Fin 1 → ℝ)); DX := fun _ ↦ (volume : Measure (Fin 1 → ℝ))
  D0 := (volume : Measure (Fin 1 → ℝ)).prod (Measure.dirac 0)
  D := fun _ ↦ (volume : Measure (Fin 1 → ℝ)).prod (Measure.dirac 0)
  policySet := witnessPolicySet
  ℓ0 := fun zy ↦ nonconvexBump zy.1; ℓ := fun _ zy ↦ |zy.1 0|
  F0 := fun z x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then nonconvexBump z else 0
  Fi := fun _ z x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then |z 0| else 0
  c := fun _ ↦ 1

/-- `lebesgueSigmaFiniteCL` operates over an infinite $\sigma$-finite measure, satisfies
`SigmaFiniteCL0Assumption`, and exhibits strong duality. -/
theorem lebesgueSigmaFiniteCL_strong_duality :
    ¬ IsFiniteMeasure (volume : Measure (Fin 1 → ℝ)) ∧
    lebesgueSigmaFiniteCL.SigmaFiniteCL0Assumption ∧
    ∃ lam : Fin 1 → ℝ, (∀ i, 0 ≤ lam i) ∧
      (∀ f ∈ lebesgueSigmaFiniteCL.policySet,
        lebesgueSigmaFiniteCL.primalOptValCL0 ≤ lebesgueSigmaFiniteCL.lagrangianCL0 f lam) ∧
      lebesgueSigmaFiniteCL.dualFunCL0 lam = lebesgueSigmaFiniteCL.primalOptValCL0 ∧
      lebesgueSigmaFiniteCL.primalOptValCL0 = lebesgueSigmaFiniteCL.dualOptValCL0 := by
  have hnot_fin : ¬ IsFiniteMeasure (volume : Measure (Fin 1 → ℝ)) := fun h ↦
    h.measure_univ_lt_top.ne (by rw [← Set.pi_univ univ, volume_pi, Measure.pi_pi]; simp)
  let S : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ∈ Icc (-1 : ℝ) 1}
  have hS_meas : MeasurableSet S := measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hS_vol : (volume : Measure (Fin 1 → ℝ)) S < ∞ := by
    have heq : S = Set.pi univ (fun _ : Fin 1 ↦ Icc (-1 : ℝ) 1) := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_pi]
      exact ⟨fun h i _ ↦ by simpa [Fin.fin_one_eq_zero i] using h, fun h ↦ h 0 (mem_univ 0)⟩
    rw [heq, volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]
  have hint_S {g₀ : (Fin 1 → ℝ) → ℝ} (hm : Measurable g₀) (hb : ∀ x ∈ S, |g₀ x| ≤ 2) :
      Integrable (fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then g₀ x else 0) volume :=
    Integrable.mono' ((integrableOn_const hS_vol.ne (C := (2 : ℝ))).integrable_indicator hS_meas)
      (Measurable.ite hS_meas hm measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]; split_ifs with h <;> [exact hb x hx; exact absurd hx h]
        · rw [Set.indicator_of_notMem hx]; split_ifs with h <;>
            [exact absurd h hx; rw [abs_zero]])
  have hIntF0 : ∀ ⦃f⦄, f ∈ lebesgueSigmaFiniteCL.policySet →
      Integrable (fun x ↦ lebesgueSigmaFiniteCL.F0 (f x) x) volume := fun f hf ↦
    hint_S (measurable_nonconvexBump hf.1) fun x _ ↦ by
      have hb := nonconvexBump_nonneg_le_two (f x); rw [abs_of_nonneg hb.1]; exact hb.2
  have hIntGi : ∀ ⦃f⦄, f ∈ lebesgueSigmaFiniteCL.policySet → ∀ i : Fin 1,
      Integrable (fun x ↦ lebesgueSigmaFiniteCL.Gi i (f x) x) volume := fun f hf i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine (hint_S (g₀ := fun x ↦ |f x 0|)
      (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp hf.1)) fun x _ ↦ by
        rw [abs_abs]
        rcases hf.2 x with h0 | hhalf <;> [rw [h0]; rw [hhalf]] <;> norm_num).congr ?_
    filter_upwards [Measure.rnDeriv_self (volume : Measure (Fin 1 → ℝ))] with x hx
    rw [SigmaFiniteCLProgram.Gi_apply, SigmaFiniteCLProgram.rnWeight_def]
    dsimp [lebesgueSigmaFiniteCL]; simp [hx]
  have hassu : lebesgueSigmaFiniteCL.SigmaFiniteCL0Assumption :=
    ⟨by dsimp [lebesgueSigmaFiniteCL]; infer_instance, isAtomless_volume_fin zero_lt_one,
     isDecomposable_witnessPolicySet, hIntF0, hIntGi,
     ⟨fun _ ↦ 0, ⟨measurable_const, fun _ ↦ Or.inl rfl⟩, fun i ↦ by
       obtain rfl : i = 0 := Subsingleton.elim i 0; rw [SigmaFiniteCLProgram.constraintCL0_def]
       change ∫ x, lebesgueSigmaFiniteCL.Gi 0 (0 : Fin 1 → ℝ) x ∂volume < 1
       simp [SigmaFiniteCLProgram.Gi_apply, lebesgueSigmaFiniteCL]⟩,
     ⟨0, fun _ ⟨f, _, h⟩ ↦ h ▸ by
       rw [SigmaFiniteCLProgram.objectiveCL0_def]
       exact integral_nonneg fun x ↦ by
         dsimp [lebesgueSigmaFiniteCL]; split_ifs <;>
           [exact (nonconvexBump_nonneg_le_two _).1; exact le_rfl]⟩⟩
  exact ⟨hnot_fin, hassu, lebesgueSigmaFiniteCL.strong_duality_sigmaFinite_CL0 hassu⟩

/-- Atomless unit-interval feature probability measure on $\mathbb{R}^1$. -/
noncomputable def unitCubeProbMeasure : Measure (Fin 1 → ℝ) :=
  volume.restrict (Set.pi univ fun _ : Fin 1 ↦ Icc (0 : ℝ) 1)
instance : IsProbabilityMeasure unitCubeProbMeasure := ⟨by
  dsimp [unitCubeProbMeasure]
  rw [Measure.restrict_apply_univ, volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]⟩
theorem isAtomless_unitCubeProbMeasure : IsAtomless unitCubeProbMeasure :=
  isAtomless_iff_nullSingletonClass.mpr (by dsimp [unitCubeProbMeasure]; infer_instance)

/-- Geometric probability distribution on $\mathbb{N}$ with $p(\{n\}) = 2^{-(n+1)}$. -/
noncomputable def geomHalfProb : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n
theorem geomHalfProb_singleton (n : ℕ) : geomHalfProb {n} = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  rw [geomHalfProb, Measure.sum_apply _ (measurableSet_singleton n)]
  exact (tsum_eq_single n fun k hk ↦ by simp [hk.symm]).trans (by simp)
instance : IsProbabilityMeasure geomHalfProb := ⟨by
  rw [geomHalfProb, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

private theorem integrable_nat_geomHalfProb : Integrable (fun n : ℕ ↦ (n : ℝ)) geomHalfProb := by
  rw [geomHalfProb]; refine integrable_sum_dirac (fun n ↦ ENNReal.pow_ne_top (by simp)) ?_
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num)).mul_left (1 / 2 : ℝ)).congr fun n ↦ ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, pow_succ' _ n, pow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg n), one_div]; ring

private noncomputable def witnessAmbientMeasure : Measure ((Fin 1 → ℝ) × ℕ) :=
  unitCubeProbMeasure.prod geomHalfProb
private instance : IsProbabilityMeasure witnessAmbientMeasure := by
  dsimp [witnessAmbientMeasure]; infer_instance
private noncomputable def witnessLoss0 (zy : (Fin 1 → ℝ) × ℝ) : ℝ := |zy.2| + nonconvexBump zy.1
private theorem measurable_witnessLoss0_comp {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)} (hf : Measurable f) :
    Measurable (fun xy : (Fin 1 → ℝ) × ℝ ↦ witnessLoss0 (f xy.1, xy.2)) :=
  (continuous_abs.measurable.comp measurable_snd).add
    (measurable_nonconvexBump (hf.comp measurable_fst))
private noncomputable def witnessCondExp : ConditionalRiskMapping 1 :=
  condExpectationMapping (condDistrib (fun ω ↦ (ω.2 : ℝ)) Prod.fst witnessAmbientMeasure)

/-- **Concrete risk-neutral learning witness with unbounded $Y_0$ (`article.tex:406`)**. -/
noncomputable def witnessRCL : RiskConstrainedLearning ((Fin 1 → ℝ) × ℕ) 1 1 1 where
  μ := witnessAmbientMeasure; isProb_μ := inferInstance
  X0 := Prod.fst; Y0 := fun ω ↦ (ω.2 : ℝ); X := fun _ ↦ Prod.fst; Y := fun _ ω ↦ (ω.2 : ℝ)
  measurable_X0 := measurable_fst; measurable_X := fun _ ↦ measurable_fst
  measurable_Y0 := measurable_from_top.comp measurable_snd
  measurable_Y := fun _ ↦ measurable_from_top.comp measurable_snd
  p := 1; p' := 1; one_le_p := le_rfl; one_le_p' := le_rfl; policySet := witnessPolicySet
  ℓ0 := witnessLoss0; ℓ := fun _ zy ↦ |zy.1 0|
  ℓ0_nonneg := fun zy ↦ add_nonneg (abs_nonneg _) (nonconvexBump_nonneg_le_two zy.1).1
  ℓ_nonneg := fun _ _ ↦ abs_nonneg _
  ρ0 := expectationRisk (witnessAmbientMeasure.map Prod.fst)
  ρ := fun _ ↦ expectationRisk (witnessAmbientMeasure.map Prod.fst)
  ρHat0 := witnessCondExp; ρHat := fun _ ↦ witnessCondExp
  ρHat0_maps := (mapsZ2ToZ1_condExpectationMapping measurable_fst
    (measurable_from_top.comp measurable_snd) le_rfl le_rfl).mapsZ2ToZ1On _
  ρHat_maps := fun _ ↦ (mapsZ2ToZ1_condExpectationMapping measurable_fst
    (measurable_from_top.comp measurable_snd) le_rfl le_rfl).mapsZ2ToZ1On _
  ρHat0_aem := fun f hf _ ↦ by
    rw [ConditionalRiskMapping.evalLoss_def]; exact (measurable_condExpectationMapping_eval _
      (measurable_witnessLoss0_comp hf.1)).aestronglyMeasurable
  ρHat_aem := fun _ f hf _ ↦ by
    rw [ConditionalRiskMapping.evalLoss_def]; exact (measurable_condExpectationMapping_eval _
      (continuous_abs.measurable.comp ((measurable_pi_apply 0).comp
        (hf.1.comp measurable_fst)))).aestronglyMeasurable
  c := fun _ ↦ 1

/-- **Joint non-vacuity and strong-duality witness (`article.tex:406`)**. -/
theorem witnessRCL_satisfies_all_assumptions_and_strong_duality :
    witnessRCL.Assumption2 ∧ witnessRCL.Assumption3 ∧ witnessRCL.SlaterRCL ∧
    witnessRCL.OuterRiskEnvelopesL1Compact ∧ witnessRCL.IsRiskNeutral ∧
    witnessRCL.toRCP.Assumption1 ∧ (∀ M : ℝ, 0 < witnessRCL.μ {ω | M < witnessRCL.Y0 ω}) ∧
    witnessRCL.primalOptValRCL = witnessRCL.dualOptValRCL := by
  have hassu2 : witnessRCL.Assumption2 := ⟨by
    rw [RiskConstrainedLearning.DX0_def]; change IsAtomless (witnessAmbientMeasure.map Prod.fst)
    simpa [witnessAmbientMeasure, Measure.map_fst_prod] using isAtomless_unitCubeProbMeasure,
    fun _ ↦ by rw [RiskConstrainedLearning.DX_def, RiskConstrainedLearning.DX0_def]; rfl⟩
  have hY_int : Integrable (fun ω : (Fin 1 → ℝ) × ℕ ↦ (ω.2 : ℝ)) witnessAmbientMeasure :=
    (integrable_map_measure (measurable_from_top : Measurable ((↑) : ℕ → ℝ)).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by
        simpa [witnessAmbientMeasure, Measure.map_snd_prod] using integrable_nat_geomHalfProb)
  have hMemZ2_0 : ∀ ⦃f⦄, f ∈ witnessRCL.policySet →
      (fun xy : (Fin 1 → ℝ) × ℝ ↦ witnessRCL.ℓ0 (f xy.1, xy.2)) ∈ Z2Space witnessRCL.D0 1 :=
    fun f hf ↦ by
      have hm := measurable_witnessLoss0_comp hf.1
      let m : (Fin 1 → ℝ) × ℕ → (Fin 1 → ℝ) × ℝ := fun ω ↦ (ω.1, (ω.2 : ℝ))
      have hmm : Measurable m := measurable_fst.prodMk (measurable_from_top.comp measurable_snd)
      refine mem_Z2Space_iff.mpr ⟨hm, memLp_one_iff_integrable.mpr (by
        rw [RiskConstrainedLearning.D0_def]
        refine (integrable_map_measure hm.aestronglyMeasurable hmm.aemeasurable).mpr
          (Integrable.mono' (hY_int.add (integrable_const (2 : ℝ)))
            (hm.comp hmm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_))
        have hb := nonconvexBump_nonneg_le_two (f ω.1)
        rw [Real.norm_eq_abs]; dsimp [witnessLoss0]
        rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hb.1), abs_of_nonneg (Nat.cast_nonneg ω.2)]
        linarith [hb.2])⟩
  have hMemZ2_i : ∀ ⦃f⦄, f ∈ witnessRCL.policySet → ∀ i : Fin 1, (fun xy : (Fin 1 → ℝ) × ℝ ↦
      witnessRCL.ℓ i (f xy.1, xy.2)) ∈ Z2Space (witnessRCL.D i) 1 := fun f hf i ↦ by
    have hm : Measurable (fun xy : (Fin 1 → ℝ) × ℝ ↦ witnessRCL.ℓ i (f xy.1, xy.2)) :=
      continuous_abs.measurable.comp ((measurable_pi_apply 0).comp (hf.1.comp measurable_fst))
    refine mem_Z2Space_iff.mpr ⟨hm, memLp_one_iff_integrable.mpr (Integrable.mono'
      (integrable_const (1 : ℝ)) hm.aestronglyMeasurable (Eventually.of_forall fun xy ↦ ?_))⟩
    rw [Real.norm_eq_abs]; dsimp [witnessRCL]; rw [abs_abs]
    rcases hf.2 xy.1 with h0 | hhalf <;> [rw [h0]; rw [hhalf]] <;> norm_num
  have hassu3 : witnessRCL.Assumption3 := ⟨isDecomposable_witnessPolicySet, hMemZ2_0, hMemZ2_i⟩
  have hrn : witnessRCL.IsRiskNeutral :=
    ⟨rfl, fun _ ↦ rfl, by rw [RiskConstrainedLearning.DY0_def]; rfl,
     fun _ ↦ by rw [RiskConstrainedLearning.DY_def]; rfl⟩
  have hz : (fun _ : Fin 1 → ℝ ↦ (0 : Fin 1 → ℝ)) ∈ witnessRCL.policySet :=
    ⟨measurable_const, fun _ ↦ Or.inl rfl⟩
  have hslater : witnessRCL.SlaterRCL := witnessRCL.slaterRCL_iff.mpr ⟨_, hz, fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [witnessRCL.constraintRCL_eq_integral_D hrn hassu3 hz 0]
    change ∫ xy, witnessRCL.ℓ 0 (0, xy.2) ∂(witnessRCL.D 0) < 1; simp [witnessRCL]⟩
  have hl1 : witnessRCL.OuterRiskEnvelopesL1Compact :=
    RiskConstrainedLearning.OuterRiskEnvelopesL1Compact.of_singleton_envelopes witnessRCL hassu2
      (hasSingletonDualEnvelope_expectationRisk _)
      (fun _ ↦ hasSingletonDualEnvelope_expectationRisk _)
  have hbdd : BddBelow (witnessRCL.objectiveRCL '' {f | witnessRCL.IsFeasibleRCL f}) :=
    ⟨0, fun _ ⟨f, hf, h⟩ ↦ h ▸ by
      have hf' := (witnessRCL.isFeasibleRCL_iff.mp hf).1
      rw [witnessRCL.objectiveRCL_eq_integral_D0 hrn hassu3 hf']
      exact integral_nonneg fun _ ↦ witnessRCL.ℓ0_nonneg _⟩
  have hunb : ∀ M : ℝ, 0 < witnessRCL.μ {ω | M < witnessRCL.Y0 ω} := fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine (?_ : (0 : ℝ≥0∞) < witnessAmbientMeasure (Set.univ ×ˢ ({N} : Set ℕ))).trans_le
      (measure_mono fun ⟨_, n⟩ ⟨_, hn⟩ ↦ by rw [mem_singleton_iff] at hn; subst hn; exact hN)
    rw [witnessAmbientMeasure, Measure.prod_prod, measure_univ, one_mul, geomHalfProb_singleton]
    exact ENNReal.pow_pos (by norm_num) _
  obtain ⟨_, _, _, _, hGap, _, _⟩ :=
    witnessRCL.strong_duality_risk_neutral_CL hrn hassu2 hassu3 hslater hbdd
  exact ⟨hassu2, hassu3, hslater, hl1, hrn,
    witnessRCL.toRCP_assumption1 hassu2 hassu3 hslater hbdd, hunb, hGap⟩

end Papers.arxiv_2312_01110
