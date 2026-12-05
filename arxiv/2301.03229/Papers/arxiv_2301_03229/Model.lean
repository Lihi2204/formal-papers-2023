module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v1), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.CDF
public import Mathlib.Probability.IdentDistrib

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# 2-Dimensional Sinusoidal Model, LAD Objective, Assumptions, and Information Matrices

Foundational definitions, regularity assumptions, measurable LAD estimator selection, asymptotic
information matrices, and filter bridge for the 2D sinusoidal model (`arXiv:2301.03229v1`).

## Main declarations

* `Param`, `ParamOne`, `ampA`, `ampB`, `freqL`, `freqM`, `oneBlockEquiv`, `paramBox`, `paramBoxOne`,
  `permuteParam`, `alignPerm`
* `sinusoidSignal`, `sinusoidSignalOne`, `observedSignal`, `ladObjective`, `ladObjectiveOne`,
  `periodogram2D`, `exists_measurable_ladMinimizer`
* `IsInteriorParam`, `IsIdentifiableMultiParam`, `IsLADNoise`, `hasDerivAt_cdf_of_isLADNoise`,
  `bddAbove_range_of_isLADNoise`
* `infoBlock`, `infoMatrix`, `dotProduct_mulVec_infoBlock_eq`, `posDef_infoBlock`,
  `posDef_infoMatrix`, `oneBlockEquiv_infoMatrix`, `prodAtTop_eq_comap_min`

## Source correspondence

* `Introduction.tex` (`\eqref{eqn:1}`, L7): `sinusoidSignal`, `observedSignal`, `periodogram2D`.
* `Assumptions.tex` (`\label{as1}`, `\label{as2}`): `paramBox`, `ladObjective`,
  `exists_measurable_ladMinimizer`, `IsInteriorParam`, `IsLADNoise`,
  `hasDerivAt_cdf_of_isLADNoise`, `bddAbove_range_of_isLADNoise`.
* `SC_AN.tex` (`\label{theorem:1}`, `\label{theorem:2}`): `ParamOne`, `oneBlockEquiv`,
  `sinusoidSignalOne`, `ladObjectiveOne`, `infoBlock`, `dotProduct_mulVec_infoBlock_eq`,
  `posDef_infoBlock`, `prodAtTop_eq_comap_min`.
* `SC_ANmultiple.tex` (`\label{theorem:3}`, `\label{theorem:4}`): `permuteParam`, `alignPerm`,
  `IsIdentifiableMultiParam`, `infoMatrix`, `posDef_infoMatrix`, `oneBlockEquiv_infoMatrix`.

## Regularity notes

* `Introduction.tex` (L7) places $|\cdot|^2$ inside the sum for $I(\lambda, \mu)$;
  `periodogram2D` formalizes $\frac{1}{TS} |\sum_{t,s} y(t,s) e^{-i(\lambda t + \mu s)}|^2$.
* `SC_AN.tex` and `SC_ANmultiple.tex` tacitly assume nonzero amplitudes $(A_k^0, B_k^0) \neq (0, 0)$
  and pairwise distinct frequencies $(\lambda_m^0, \mu_m^0) \neq (\lambda_n^0, \mu_n^0)$
  (`IsIdentifiableMultiParam`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2301_03229

/-! ### 1. Parameter spaces and coordinate accessors -/

/-- Parameter space $\mathbb{R}^{4p}$ for a $p$-component 2-dimensional sinusoidal model, indexed by
`Fin p × Fin 4` (coordinates $(A_k, B_k, \lambda_k, \mu_k)$). -/
abbrev Param (p : ℕ) : Type := EuclideanSpace ℝ (Fin p × Fin 4)

/-- Parameter space $\mathbb{R}^4$ for a single-component ($p = 1$) 2-dimensional sinusoidal model
with coordinates $(A, B, \lambda, \mu)$. -/
abbrev ParamOne : Type := EuclideanSpace ℝ (Fin 4)

/-- Cosine amplitude $A_k$ of the $k$-th harmonic component of $\theta \in \mathrm{Param}\, p$. -/
def ampA {p : ℕ} (θ : Param p) (k : Fin p) : ℝ := θ (k, 0)
/-- Sine amplitude $B_k$ of the $k$-th harmonic component of $\theta \in \mathrm{Param}\, p$. -/
def ampB {p : ℕ} (θ : Param p) (k : Fin p) : ℝ := θ (k, 1)
/-- Frequency $\lambda_k$ of the $k$-th harmonic component of $\theta \in \mathrm{Param}\, p$. -/
def freqL {p : ℕ} (θ : Param p) (k : Fin p) : ℝ := θ (k, 2)
/-- Frequency $\mu_k$ of the $k$-th harmonic component of $\theta \in \mathrm{Param}\, p$. -/
def freqM {p : ℕ} (θ : Param p) (k : Fin p) : ℝ := θ (k, 3)
/-- Cosine amplitude $A$ of a single-component parameter $\theta \in \mathrm{ParamOne}$. -/
def ampA₁ (θ : ParamOne) : ℝ := θ 0
/-- Sine amplitude $B$ of a single-component parameter $\theta \in \mathrm{ParamOne}$. -/
def ampB₁ (θ : ParamOne) : ℝ := θ 1
/-- First frequency $\lambda$ of a single-component parameter $\theta \in \mathrm{ParamOne}$. -/
def freqL₁ (θ : ParamOne) : ℝ := θ 2
/-- Second frequency $\mu$ of a single-component parameter $\theta \in \mathrm{ParamOne}$. -/
def freqM₁ (θ : ParamOne) : ℝ := θ 3
lemma ampA_eq {p : ℕ} (θ : Param p) (k : Fin p) : ampA θ k = θ (k, 0) := rfl
lemma ampB_eq {p : ℕ} (θ : Param p) (k : Fin p) : ampB θ k = θ (k, 1) := rfl
lemma freqL_eq {p : ℕ} (θ : Param p) (k : Fin p) : freqL θ k = θ (k, 2) := rfl
lemma freqM_eq {p : ℕ} (θ : Param p) (k : Fin p) : freqM θ k = θ (k, 3) := rfl
lemma ampA₁_eq (θ : ParamOne) : ampA₁ θ = θ 0 := rfl
lemma ampB₁_eq (θ : ParamOne) : ampB₁ θ = θ 1 := rfl
lemma freqL₁_eq (θ : ParamOne) : freqL₁ θ = θ 2 := rfl
lemma freqM₁_eq (θ : ParamOne) : freqM₁ θ = θ 3 := rfl

@[simp] lemma ampA_zero {p : ℕ} (k : Fin p) : ampA (0 : Param p) k = 0 := rfl
@[simp] lemma ampB_zero {p : ℕ} (k : Fin p) : ampB (0 : Param p) k = 0 := rfl
@[simp] lemma freqL_zero {p : ℕ} (k : Fin p) : freqL (0 : Param p) k = 0 := rfl
@[simp] lemma freqM_zero {p : ℕ} (k : Fin p) : freqM (0 : Param p) k = 0 := rfl
@[simp] lemma ampA_neg {p : ℕ} (θ : Param p) (k : Fin p) : ampA (-θ) k = -ampA θ k := rfl
@[simp] lemma ampB_neg {p : ℕ} (θ : Param p) (k : Fin p) : ampB (-θ) k = -ampB θ k := rfl
@[simp] lemma freqL_neg {p : ℕ} (θ : Param p) (k : Fin p) : freqL (-θ) k = -freqL θ k := rfl
@[simp] lemma freqM_neg {p : ℕ} (θ : Param p) (k : Fin p) : freqM (-θ) k = -freqM θ k := rfl
@[simp] lemma ampA_add {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    ampA (θ₁ + θ₂) k = ampA θ₁ k + ampA θ₂ k := rfl
@[simp] lemma ampB_add {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    ampB (θ₁ + θ₂) k = ampB θ₁ k + ampB θ₂ k := rfl
@[simp] lemma freqL_add {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    freqL (θ₁ + θ₂) k = freqL θ₁ k + freqL θ₂ k := rfl
@[simp] lemma freqM_add {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    freqM (θ₁ + θ₂) k = freqM θ₁ k + freqM θ₂ k := rfl
@[simp] lemma ampA_sub {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    ampA (θ₁ - θ₂) k = ampA θ₁ k - ampA θ₂ k := rfl
@[simp] lemma ampB_sub {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    ampB (θ₁ - θ₂) k = ampB θ₁ k - ampB θ₂ k := rfl
@[simp] lemma freqL_sub {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    freqL (θ₁ - θ₂) k = freqL θ₁ k - freqL θ₂ k := rfl
@[simp] lemma freqM_sub {p : ℕ} (θ₁ θ₂ : Param p) (k : Fin p) :
    freqM (θ₁ - θ₂) k = freqM θ₁ k - freqM θ₂ k := rfl
@[simp] lemma ampA_smul {p : ℕ} (c : ℝ) (θ : Param p) (k : Fin p) :
    ampA (c • θ) k = c * ampA θ k := rfl
@[simp] lemma ampB_smul {p : ℕ} (c : ℝ) (θ : Param p) (k : Fin p) :
    ampB (c • θ) k = c * ampB θ k := rfl
@[simp] lemma freqL_smul {p : ℕ} (c : ℝ) (θ : Param p) (k : Fin p) :
    freqL (c • θ) k = c * freqL θ k := rfl
@[simp] lemma freqM_smul {p : ℕ} (c : ℝ) (θ : Param p) (k : Fin p) :
    freqM (c • θ) k = c * freqM θ k := rfl

@[simp] lemma ampA₁_zero : ampA₁ 0 = 0 := rfl
@[simp] lemma ampB₁_zero : ampB₁ 0 = 0 := rfl
@[simp] lemma freqL₁_zero : freqL₁ 0 = 0 := rfl
@[simp] lemma freqM₁_zero : freqM₁ 0 = 0 := rfl
@[simp] lemma ampA₁_neg (θ : ParamOne) : ampA₁ (-θ) = -ampA₁ θ := rfl
@[simp] lemma ampB₁_neg (θ : ParamOne) : ampB₁ (-θ) = -ampB₁ θ := rfl
@[simp] lemma freqL₁_neg (θ : ParamOne) : freqL₁ (-θ) = -freqL₁ θ := rfl
@[simp] lemma freqM₁_neg (θ : ParamOne) : freqM₁ (-θ) = -freqM₁ θ := rfl
@[simp] lemma ampA₁_add (θ₁ θ₂ : ParamOne) : ampA₁ (θ₁ + θ₂) = ampA₁ θ₁ + ampA₁ θ₂ := rfl
@[simp] lemma ampB₁_add (θ₁ θ₂ : ParamOne) : ampB₁ (θ₁ + θ₂) = ampB₁ θ₁ + ampB₁ θ₂ := rfl
@[simp] lemma freqL₁_add (θ₁ θ₂ : ParamOne) : freqL₁ (θ₁ + θ₂) = freqL₁ θ₁ + freqL₁ θ₂ := rfl
@[simp] lemma freqM₁_add (θ₁ θ₂ : ParamOne) : freqM₁ (θ₁ + θ₂) = freqM₁ θ₁ + freqM₁ θ₂ := rfl
@[simp] lemma ampA₁_sub (θ₁ θ₂ : ParamOne) : ampA₁ (θ₁ - θ₂) = ampA₁ θ₁ - ampA₁ θ₂ := rfl
@[simp] lemma ampB₁_sub (θ₁ θ₂ : ParamOne) : ampB₁ (θ₁ - θ₂) = ampB₁ θ₁ - ampB₁ θ₂ := rfl
@[simp] lemma freqL₁_sub (θ₁ θ₂ : ParamOne) : freqL₁ (θ₁ - θ₂) = freqL₁ θ₁ - freqL₁ θ₂ := rfl
@[simp] lemma freqM₁_sub (θ₁ θ₂ : ParamOne) : freqM₁ (θ₁ - θ₂) = freqM₁ θ₁ - freqM₁ θ₂ := rfl
@[simp] lemma ampA₁_smul (c : ℝ) (θ : ParamOne) : ampA₁ (c • θ) = c * ampA₁ θ := rfl
@[simp] lemma ampB₁_smul (c : ℝ) (θ : ParamOne) : ampB₁ (c • θ) = c * ampB₁ θ := rfl
@[simp] lemma freqL₁_smul (c : ℝ) (θ : ParamOne) : freqL₁ (c • θ) = c * freqL₁ θ := rfl
@[simp] lemma freqM₁_smul (c : ℝ) (θ : ParamOne) : freqM₁ (c • θ) = c * freqM₁ θ := rfl

@[fun_prop] lemma continuous_ampA {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ ampA θ k) :=
  PiLp.continuous_apply 2 (fun _ : Fin p × Fin 4 ↦ ℝ) (k, 0)
@[fun_prop] lemma continuous_ampB {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ ampB θ k) :=
  PiLp.continuous_apply 2 (fun _ : Fin p × Fin 4 ↦ ℝ) (k, 1)
@[fun_prop] lemma continuous_freqL {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ freqL θ k) :=
  PiLp.continuous_apply 2 (fun _ : Fin p × Fin 4 ↦ ℝ) (k, 2)
@[fun_prop] lemma continuous_freqM {p : ℕ} (k : Fin p) :
    Continuous (fun θ : Param p ↦ freqM θ k) :=
  PiLp.continuous_apply 2 (fun _ : Fin p × Fin 4 ↦ ℝ) (k, 3)
@[fun_prop] lemma continuous_ampA₁ : Continuous ampA₁ :=
  PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0
@[fun_prop] lemma continuous_ampB₁ : Continuous ampB₁ :=
  PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1
@[fun_prop] lemma continuous_freqL₁ : Continuous freqL₁ :=
  PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2
@[fun_prop] lemma continuous_freqM₁ : Continuous freqM₁ :=
  PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3

/-- Canonical linear isometric equivalence `Param 1 ≃ₗᵢ[ℝ] ParamOne` identifying the single-block
parameter space $\mathbb{R}^{1 \times 4}$ with $\mathbb{R}^4$. -/
def oneBlockEquiv : Param 1 ≃ₗᵢ[ℝ] ParamOne :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    { toFun := fun x ↦ x.2, invFun := fun i ↦ (0, i),
      left_inv := fun x ↦ Prod.ext (Fin.eq_zero x.1).symm rfl, right_inv := fun _ ↦ rfl }

@[simp] lemma oneBlockEquiv_apply (θ : Param 1) (i : Fin 4) : oneBlockEquiv θ i = θ (0, i) := by
  rw [oneBlockEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
@[simp] lemma oneBlockEquiv_symm_apply (θ : ParamOne) (x : Fin 1 × Fin 4) :
    oneBlockEquiv.symm θ x = θ x.2 := by
  rw [oneBlockEquiv, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
@[simp] lemma ampA₁_oneBlockEquiv (θ : Param 1) : ampA₁ (oneBlockEquiv θ) = ampA θ 0 := by
  simp [ampA₁_eq, ampA_eq]
@[simp] lemma ampB₁_oneBlockEquiv (θ : Param 1) : ampB₁ (oneBlockEquiv θ) = ampB θ 0 := by
  simp [ampB₁_eq, ampB_eq]
@[simp] lemma freqL₁_oneBlockEquiv (θ : Param 1) : freqL₁ (oneBlockEquiv θ) = freqL θ 0 := by
  simp [freqL₁_eq, freqL_eq]
@[simp] lemma freqM₁_oneBlockEquiv (θ : Param 1) : freqM₁ (oneBlockEquiv θ) = freqM θ 0 := by
  simp [freqM₁_eq, freqM_eq]
@[simp] lemma ampA_oneBlockEquiv_symm (θ : ParamOne) (k : Fin 1) :
    ampA (oneBlockEquiv.symm θ) k = ampA₁ θ := by simp [ampA_eq, ampA₁_eq]
@[simp] lemma ampB_oneBlockEquiv_symm (θ : ParamOne) (k : Fin 1) :
    ampB (oneBlockEquiv.symm θ) k = ampB₁ θ := by simp [ampB_eq, ampB₁_eq]
@[simp] lemma freqL_oneBlockEquiv_symm (θ : ParamOne) (k : Fin 1) :
    freqL (oneBlockEquiv.symm θ) k = freqL₁ θ := by simp [freqL_eq, freqL₁_eq]
@[simp] lemma freqM_oneBlockEquiv_symm (θ : ParamOne) (k : Fin 1) :
    freqM (oneBlockEquiv.symm θ) k = freqM₁ θ := by simp [freqM_eq, freqM₁_eq]

/-- Box parameter space $\Theta = (K \times K \times [0, \pi] \times [0, \pi])^p \subseteq
\mathrm{Param}\, p$. -/
def paramBox (K : Set ℝ) (p : ℕ) : Set (Param p) :=
  {θ | ∀ k, θ (k, 0) ∈ K ∧ θ (k, 1) ∈ K ∧
    θ (k, 2) ∈ Set.Icc 0 Real.pi ∧ θ (k, 3) ∈ Set.Icc 0 Real.pi}

/-- Single-component box parameter space $K \times K \times [0, \pi] \times [0, \pi] \subseteq
\mathrm{ParamOne}$. -/
def paramBoxOne (K : Set ℝ) : Set ParamOne :=
  {θ | θ 0 ∈ K ∧ θ 1 ∈ K ∧ θ 2 ∈ Set.Icc 0 Real.pi ∧ θ 3 ∈ Set.Icc 0 Real.pi}

@[simp] lemma mem_paramBox_iff {K : Set ℝ} {p : ℕ} {θ : Param p} :
    θ ∈ paramBox K p ↔ ∀ k, ampA θ k ∈ K ∧ ampB θ k ∈ K ∧
      freqL θ k ∈ Set.Icc 0 Real.pi ∧ freqM θ k ∈ Set.Icc 0 Real.pi := Iff.rfl
@[simp] lemma mem_paramBoxOne_iff {K : Set ℝ} {θ : ParamOne} :
    θ ∈ paramBoxOne K ↔ ampA₁ θ ∈ K ∧ ampB₁ θ ∈ K ∧
      freqL₁ θ ∈ Set.Icc 0 Real.pi ∧ freqM₁ θ ∈ Set.Icc 0 Real.pi := Iff.rfl
lemma oneBlockEquiv_mem_paramBoxOne_iff {K : Set ℝ} {θ : Param 1} :
    oneBlockEquiv θ ∈ paramBoxOne K ↔ θ ∈ paramBox K 1 := by simp [Fin.forall_fin_one]

lemma paramBox_one_eq_preimage_paramBoxOne (K : Set ℝ) :
    paramBox K 1 = oneBlockEquiv ⁻¹' paramBoxOne K := by
  ext θ; exact oneBlockEquiv_mem_paramBoxOne_iff.symm

private def boxCoord (K : Set ℝ) : Fin 4 → Set ℝ
  | 0 => K | 1 => K | 2 => Set.Icc 0 Real.pi | 3 => Set.Icc 0 Real.pi

private lemma paramBox_eq_preimage_pi (K : Set ℝ) (p : ℕ) :
    paramBox K p =
      (EuclideanSpace.equiv (Fin p × Fin 4) ℝ).toHomeomorph ⁻¹'
        Set.pi Set.univ (fun x : Fin p × Fin 4 ↦ boxCoord K x.2) := by
  ext θ; refine ⟨fun h ⟨k, j⟩ _ ↦ ?_, fun h k ↦ ?_⟩
  · fin_cases j <;> [exact (h k).1; exact (h k).2.1; exact (h k).2.2.1; exact (h k).2.2.2]
  · exact ⟨h (k, 0) (Set.mem_univ _), h (k, 1) (Set.mem_univ _),
      h (k, 2) (Set.mem_univ _), h (k, 3) (Set.mem_univ _)⟩

/-- If $K \subseteq \mathbb{R}$ is compact, then `paramBox K p` is compact in `Param p`. -/
theorem isCompact_paramBox {K : Set ℝ} {p : ℕ} (hK : IsCompact K) :
    IsCompact (paramBox K p) := by
  rw [paramBox_eq_preimage_pi]
  refine (EuclideanSpace.equiv (Fin p × Fin 4) ℝ).toHomeomorph.isCompact_preimage.mpr ?_
  refine isCompact_univ_pi fun ⟨_, j⟩ ↦ ?_
  fin_cases j <;> simp only [boxCoord] <;> [exact hK; exact hK; exact isCompact_Icc;
    exact isCompact_Icc]

/-- If $K \subseteq \mathbb{R}$ is nonempty, then `paramBox K p` is nonempty. -/
theorem nonempty_paramBox {K : Set ℝ} (hK : K.Nonempty) (p : ℕ) : (paramBox K p).Nonempty := by
  obtain ⟨a, ha⟩ := hK
  exact ⟨WithLp.toLp 2 (fun x : Fin p × Fin 4 ↦ if x.2.val < 2 then a else 0),
    fun _ ↦ ⟨ha, ha, ⟨le_rfl, Real.pi_nonneg⟩, ⟨le_rfl, Real.pi_nonneg⟩⟩⟩

/-- Componentwise characterization of the topological interior of `paramBox K p`. -/
theorem mem_interior_paramBox_iff {K : Set ℝ} {p : ℕ} {θ : Param p} :
    θ ∈ interior (paramBox K p) ↔
      ∀ k, ampA θ k ∈ interior K ∧ ampB θ k ∈ interior K ∧
        freqL θ k ∈ Set.Ioo 0 Real.pi ∧ freqM θ k ∈ Set.Ioo 0 Real.pi := by
  rw [paramBox_eq_preimage_pi, ← Homeomorph.preimage_interior, Set.mem_preimage,
    interior_pi_set Set.finite_univ, Set.mem_pi]
  refine ⟨fun h k ↦ ⟨?_, ?_, ?_, ?_⟩, fun h ⟨k, j⟩ _ ↦ ?_⟩
  · simpa [boxCoord, ampA_eq] using h (k, 0) (Set.mem_univ _)
  · simpa [boxCoord, ampB_eq] using h (k, 1) (Set.mem_univ _)
  · simpa [boxCoord, interior_Icc, freqL_eq] using h (k, 2) (Set.mem_univ _)
  · simpa [boxCoord, interior_Icc, freqM_eq] using h (k, 3) (Set.mem_univ _)
  · fin_cases j <;> simp only [boxCoord, interior_Icc] <;>
      [exact (h k).1; exact (h k).2.1; exact (h k).2.2.1; exact (h k).2.2.2]

/-- If $K \subseteq \mathbb{R}$ is compact, then `paramBoxOne K` is compact in `ParamOne`. -/
theorem isCompact_paramBoxOne {K : Set ℝ} (hK : IsCompact K) : IsCompact (paramBoxOne K) := by
  have hcomp : IsCompact (paramBox K 1) := isCompact_paramBox hK
  rw [paramBox_one_eq_preimage_paramBoxOne] at hcomp
  exact oneBlockEquiv.toHomeomorph.isCompact_preimage.mp hcomp

/-- If $K \subseteq \mathbb{R}$ is nonempty, then `paramBoxOne K` is nonempty. -/
theorem nonempty_paramBoxOne {K : Set ℝ} (hK : K.Nonempty) : (paramBoxOne K).Nonempty :=
  let ⟨θ, hθ⟩ := nonempty_paramBox hK 1
  ⟨oneBlockEquiv θ, oneBlockEquiv_mem_paramBoxOne_iff.mpr hθ⟩

private lemma oneBlockEquiv_preimage_interior (S : Set ParamOne) :
    interior (oneBlockEquiv ⁻¹' S) = oneBlockEquiv ⁻¹' interior S := by
  simpa using (oneBlockEquiv.toHomeomorph.preimage_interior S).symm

/-- Componentwise characterization of the topological interior of `paramBoxOne K`. -/
theorem mem_interior_paramBoxOne_iff {K : Set ℝ} {θ : ParamOne} :
    θ ∈ interior (paramBoxOne K) ↔
      ampA₁ θ ∈ interior K ∧ ampB₁ θ ∈ interior K ∧
        freqL₁ θ ∈ Set.Ioo 0 Real.pi ∧ freqM₁ θ ∈ Set.Ioo 0 Real.pi := by
  have hmem : oneBlockEquiv.symm θ ∈ interior (paramBox K 1) ↔ θ ∈ interior (paramBoxOne K) := by
    rw [paramBox_one_eq_preimage_paramBoxOne, oneBlockEquiv_preimage_interior, Set.mem_preimage,
      oneBlockEquiv.apply_symm_apply]
  rw [← hmem, mem_interior_paramBox_iff, Fin.forall_fin_one]; simp

/-- Permutation of the $p$ harmonic component blocks of `Param p`, sending block $k$ to the
block originally at $\sigma^{-1}(k)$, as a linear isometric equivalence. -/
def permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p)) : Param p ≃ₗᵢ[ℝ] Param p :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr σ (Equiv.refl (Fin 4)))

@[simp] lemma permuteParam_apply {p : ℕ} (σ : Equiv.Perm (Fin p)) (θ : Param p)
    (x : Fin p × Fin 4) : permuteParam σ θ x = θ (σ⁻¹ x.1, x.2) := by
  rw [permuteParam, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
@[simp] lemma ampA_permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p)) (θ : Param p) (k : Fin p) :
    ampA (permuteParam σ θ) k = ampA θ (σ⁻¹ k) := by simp [ampA_eq]
@[simp] lemma ampB_permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p)) (θ : Param p) (k : Fin p) :
    ampB (permuteParam σ θ) k = ampB θ (σ⁻¹ k) := by simp [ampB_eq]
@[simp] lemma freqL_permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p)) (θ : Param p) (k : Fin p) :
    freqL (permuteParam σ θ) k = freqL θ (σ⁻¹ k) := by simp [freqL_eq]
@[simp] lemma freqM_permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p)) (θ : Param p) (k : Fin p) :
    freqM (permuteParam σ θ) k = freqM θ (σ⁻¹ k) := by simp [freqM_eq]

/-- The identity permutation acts as the identity linear isometry on `Param p`. -/
lemma permuteParam_one {p : ℕ} :
    permuteParam (1 : Equiv.Perm (Fin p)) = LinearIsometryEquiv.refl ℝ (Param p) := by
  ext θ x; simp only [permuteParam_apply]; rfl
@[simp] lemma permuteParam_one_apply {p : ℕ} (θ : Param p) :
    permuteParam (1 : Equiv.Perm (Fin p)) θ = θ := by ext x; simp only [permuteParam_apply]; rfl

/-- Composition law for block permutations on `Param p`. -/
lemma permuteParam_mul {p : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin p)) :
    permuteParam (σ₁ * σ₂) = (permuteParam σ₂).trans (permuteParam σ₁) := by
  ext θ x; simp [Equiv.Perm.mul_def]
@[simp] lemma permuteParam_mul_apply {p : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin p)) (θ : Param p) :
    permuteParam (σ₁ * σ₂) θ = permuteParam σ₁ (permuteParam σ₂ θ) := by
  ext x; simp [Equiv.Perm.mul_def]
@[simp] lemma permuteParam_symm {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    (permuteParam σ).symm = permuteParam σ⁻¹ := by
  ext θ x
  rw [permuteParam, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
lemma permuteParam_mem_paramBox_iff {K : Set ℝ} {p : ℕ} {σ : Equiv.Perm (Fin p)}
    {θ : Param p} : permuteParam σ θ ∈ paramBox K p ↔ θ ∈ paramBox K p := by
  simp only [mem_paramBox_iff, ampA_permuteParam, ampB_permuteParam, freqL_permuteParam,
    freqM_permuteParam]
  exact ⟨fun h k ↦ by simpa using h (σ k), fun h k ↦ h (σ⁻¹ k)⟩
@[simp] lemma norm_permuteParam_sub_permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p))
    (θ₁ θ₂ : Param p) : ‖permuteParam σ θ₁ - permuteParam σ θ₂‖ = ‖θ₁ - θ₂‖ := by
  rw [← map_sub, (permuteParam σ).norm_map]
lemma dist_permuteParam_permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p))
    (θ₁ θ₂ : Param p) : dist (permuteParam σ θ₁) (permuteParam σ θ₂) = dist θ₁ θ₂ := by
  simp [dist_eq_norm]

/-- Deterministic component-alignment permutation choosing the least-indexed permutation (under
`Fintype.equivFin (Equiv.Perm (Fin p))`) minimizing `dist (permuteParam σ θ) θ₀`. -/
def alignPerm {p : ℕ} (θ₀ θ : Param p) : Equiv.Perm (Fin p) :=
  let e := Fintype.equivFin (Equiv.Perm (Fin p))
  let S : Finset (Fin (Fintype.card (Equiv.Perm (Fin p)))) :=
    Finset.univ.filter fun i ↦
      ∀ j, dist (permuteParam (e.symm i) θ) θ₀ ≤ dist (permuteParam (e.symm j) θ) θ₀
  have hne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image
      (fun i : Fin (Fintype.card (Equiv.Perm (Fin p))) ↦ dist (permuteParam (e.symm i) θ) θ₀)
      ⟨e 1, Finset.mem_univ _⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩
  e.symm (S.min' hne)

/-- The permutation selected by `alignPerm θ₀ θ` minimizes `dist (permuteParam σ θ) θ₀` over
all `σ : Equiv.Perm (Fin p)`. -/
theorem dist_permuteParam_alignPerm_le {p : ℕ} (θ₀ θ : Param p) (σ : Equiv.Perm (Fin p)) :
    dist (permuteParam (alignPerm θ₀ θ) θ) θ₀ ≤ dist (permuteParam σ θ) θ₀ := by
  let e := Fintype.equivFin (Equiv.Perm (Fin p))
  let S : Finset (Fin (Fintype.card (Equiv.Perm (Fin p)))) := Finset.univ.filter fun i ↦
    ∀ j, dist (permuteParam (e.symm i) θ) θ₀ ≤ dist (permuteParam (e.symm j) θ) θ₀
  have hmem : ∀ i ∈ S, ∀ j, dist (permuteParam (e.symm i) θ) θ₀ ≤
      dist (permuteParam (e.symm j) θ) θ₀ := fun i hi ↦ (Finset.mem_filter.mp hi).2
  simpa [alignPerm, Equiv.symm_apply_apply] using hmem _ (Finset.min'_mem S _) (e σ)

private lemma preimage_singleton_alignPerm {p : ℕ} (θ₀ : Param p) (σ : Equiv.Perm (Fin p)) :
    let e := Fintype.equivFin (Equiv.Perm (Fin p))
    {θ : Param p | alignPerm θ₀ θ = σ} =
      (⋂ j, {θ : Param p | dist (permuteParam σ θ) θ₀ ≤
        dist (permuteParam (e.symm j) θ) θ₀}) ∩
      (⋂ k : {k : Fin (Fintype.card (Equiv.Perm (Fin p))) // k < e σ},
        ⋃ j, {θ : Param p | dist (permuteParam (e.symm j) θ) θ₀ <
          dist (permuteParam (e.symm k.1) θ) θ₀}) := by
  let e := Fintype.equivFin (Equiv.Perm (Fin p))
  ext θ; rw [Set.mem_ofPred_eq, alignPerm, Equiv.symm_apply_eq]
  simp only [Finset.min'_eq_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  refine ⟨fun ⟨hmin, hle⟩ ↦ ⟨hmin, fun k ↦ ?_⟩, fun ⟨hmin, hlt⟩ ↦ ⟨hmin, fun k hk ↦ ?_⟩⟩
  · by_contra hnot; push Not at hnot; exact absurd (hle k hnot) (not_le.mpr k.2)
  · refine not_lt.mp fun hlt_k ↦ ?_
    obtain ⟨j, hj⟩ := hlt ⟨k, hlt_k⟩; exact absurd (hk j) (not_le.mpr hj)

/-- Preimages under `alignPerm θ₀` are Borel measurable in `Param p`. -/
theorem measurableSet_preimage_alignPerm {p : ℕ} (θ₀ : Param p)
    (S : Set (Equiv.Perm (Fin p))) : MeasurableSet (alignPerm θ₀ ⁻¹' S) := by
  have hsingle : ∀ σ : Equiv.Perm (Fin p), MeasurableSet {θ : Param p | alignPerm θ₀ θ = σ} := by
    intro σ; rw [preimage_singleton_alignPerm]
    exact MeasurableSet.inter
      (MeasurableSet.iInter fun _ ↦ (isClosed_le (by fun_prop) (by fun_prop)).measurableSet)
      (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet)
  rw [show alignPerm θ₀ ⁻¹' S = ⋃ σ ∈ S, {θ : Param p | alignPerm θ₀ θ = σ} by ext θ; simp]
  exact MeasurableSet.biUnion (Set.to_countable S) fun σ _ ↦ hsingle σ

/-- `alignPerm θ₀` is Borel measurable for any `MeasurableSpace` on `Equiv.Perm (Fin p)`. -/
theorem measurable_alignPerm {p : ℕ} (m : MeasurableSpace (Equiv.Perm (Fin p))) (θ₀ : Param p) :
    @Measurable (Param p) (Equiv.Perm (Fin p)) inferInstance m (alignPerm θ₀) :=
  fun S _ ↦ measurableSet_preimage_alignPerm θ₀ S

/-- The aligned parameter map `θ ↦ permuteParam (alignPerm θ₀ θ) θ` is Borel measurable. -/
@[fun_prop] theorem measurable_permuteParam_alignPerm {p : ℕ} (θ₀ : Param p) :
    Measurable (fun θ : Param p ↦ permuteParam (alignPerm θ₀ θ) θ) := by
  intro U hU
  rw [show (fun θ : Param p ↦ permuteParam (alignPerm θ₀ θ) θ) ⁻¹' U = ⋃ σ : Equiv.Perm (Fin p),
    ({θ : Param p | alignPerm θ₀ θ = σ} ∩ (permuteParam σ ⁻¹' U)) by ext θ; simp]
  exact MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter
    (by simpa [Set.preimage] using measurableSet_preimage_alignPerm θ₀ {σ})
    ((permuteParam σ).continuous.measurable hU)
lemma permuteParam_alignPerm_mem_paramBox_iff {K : Set ℝ} {p : ℕ} {θ₀ θ : Param p} :
    permuteParam (alignPerm θ₀ θ) θ ∈ paramBox K p ↔ θ ∈ paramBox K p :=
  permuteParam_mem_paramBox_iff

/-! ### 2. Sinusoidal signal, LAD objective, periodogram, and measurable minimizer -/

/-- Deterministic 2-dimensional $p$-component sinusoidal signal evaluated at lattice site $(t, s)$:
$$\sum_{k=1}^p \big(A_k \cos(\lambda_k t + \mu_k s) + B_k \sin(\lambda_k t + \mu_k s)\big).$$ -/
def sinusoidSignal {p : ℕ} (θ : Param p) (t s : ℕ) : ℝ :=
  ∑ k : Fin p,
    (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
      ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s))

/-- Deterministic 2-dimensional single-component sinusoidal signal evaluated at $(t, s)$. -/
def sinusoidSignalOne (θ : ParamOne) (t s : ℕ) : ℝ :=
  ampA₁ θ * Real.cos (freqL₁ θ * t + freqM₁ θ * s) +
    ampB₁ θ * Real.sin (freqL₁ θ * t + freqM₁ θ * s)

@[simp] lemma sinusoidSignalOne_oneBlockEquiv (θ : Param 1) (t s : ℕ) :
    sinusoidSignalOne (oneBlockEquiv θ) t s = sinusoidSignal θ t s := by
  simp [sinusoidSignalOne, sinusoidSignal]
@[simp] lemma sinusoidSignal_oneBlockEquiv_symm (θ : ParamOne) (t s : ℕ) :
    sinusoidSignal (oneBlockEquiv.symm θ) t s = sinusoidSignalOne θ t s := by
  simp [sinusoidSignalOne, sinusoidSignal]
@[simp] lemma sinusoidSignal_permuteParam {p : ℕ} (σ : Equiv.Perm (Fin p)) (θ : Param p)
    (t s : ℕ) : sinusoidSignal (permuteParam σ θ) t s = sinusoidSignal θ t s := by
  simp only [sinusoidSignal, ampA_permuteParam, ampB_permuteParam, freqL_permuteParam,
    freqM_permuteParam]
  exact Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl

/-- For fixed lattice site $(t, s)$, `sinusoidSignal · t s` is continuous on `Param p`. -/
@[fun_prop] theorem continuous_sinusoidSignal {p : ℕ} (t s : ℕ) :
    Continuous (fun θ : Param p ↦ sinusoidSignal θ t s) := by unfold sinusoidSignal; fun_prop

/-- For fixed lattice site $(t, s)$, `sinusoidSignalOne · t s` is continuous on `ParamOne`. -/
@[fun_prop] theorem continuous_sinusoidSignalOne (t s : ℕ) :
    Continuous (fun θ : ParamOne ↦ sinusoidSignalOne θ t s) := by unfold sinusoidSignalOne; fun_prop

private lemma measurable_paramCoord {p : ℕ} (x : Fin p × Fin 4) :
    Measurable (fun θ : Param p ↦ θ x) :=
  (measurable_pi_apply x).comp (WithLp.measurable_ofLp 2 (Fin p × Fin 4 → ℝ))

private lemma measurable_sinusoidSignal {p : ℕ} (t s : ℕ) :
    Measurable (fun θ : Param p ↦ sinusoidSignal θ t s) := by
  unfold sinusoidSignal ampA ampB freqL freqM
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.add ?_ ?_
  · exact (measurable_paramCoord (k, 0)).mul (Real.measurable_cos.comp
      (((measurable_paramCoord (k, 2)).mul_const _).add
        ((measurable_paramCoord (k, 3)).mul_const _)))
  · exact (measurable_paramCoord (k, 1)).mul (Real.measurable_sin.comp
      (((measurable_paramCoord (k, 2)).mul_const _).add
        ((measurable_paramCoord (k, 3)).mul_const _)))

/-- Observed 2-dimensional noisy signal $y(t, s) = \mu(t, s; \theta_0) + \varepsilon(t, s)$. -/
def observedSignal {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) : ℝ := sinusoidSignal θ₀ t s + ε (t, s) ω

/-- Sample Least Absolute Deviation (LAD) objective function on `Param p`:
$$Q_{T,S}(\theta) = \frac{1}{TS} \sum_{t=1}^T \sum_{s=1}^S |y(t, s) - \mu(t, s; \theta)|.$$ -/
def ladObjective {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : Param p) : ℝ :=
  ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
    |y t s ω - sinusoidSignal θ t s|

/-- Sample Least Absolute Deviation (LAD) objective function on `ParamOne` ($p = 1$). -/
def ladObjectiveOne {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω) (θ : ParamOne) : ℝ :=
  ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
    |y t s ω - sinusoidSignalOne θ t s|

@[simp] lemma ladObjectiveOne_oneBlockEquiv {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : Param 1) : ladObjectiveOne y T S ω (oneBlockEquiv θ) = ladObjective y T S ω θ := by
  simp [ladObjectiveOne, ladObjective]
@[simp] lemma ladObjective_oneBlockEquiv_symm {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : ParamOne) : ladObjective y T S ω (oneBlockEquiv.symm θ) = ladObjectiveOne y T S ω θ := by
  simp [ladObjectiveOne, ladObjective]
/-- The LAD objective `ladObjective` is invariant under component block permutations. -/
@[simp] theorem ladObjective_permuteParam {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (σ : Equiv.Perm (Fin p)) (θ : Param p) :
    ladObjective y T S ω (permuteParam σ θ) = ladObjective y T S ω θ := by simp [ladObjective]
/-- For fixed `y`, `(T, S)`, and `ω`, `ladObjective y T S ω` is continuous on `Param p`. -/
@[fun_prop] theorem continuous_ladObjective {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) : Continuous (ladObjective (p := p) y T S ω) := by unfold ladObjective; fun_prop
/-- For fixed `y`, `(T, S)`, and `ω`, `ladObjectiveOne y T S ω` is continuous on `ParamOne`. -/
@[fun_prop] theorem continuous_ladObjectiveOne {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) : Continuous (ladObjectiveOne y T S ω) := by unfold ladObjectiveOne; fun_prop

/-- Joint measurability of `ladObjective` in `(ω, θ) : Ω × Param p` whenever every observation
`y t s` is measurable. -/
theorem measurable_ladObjective_uncurry {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s)) (T S : ℕ) :
    Measurable (fun q : Ω × Param p ↦ ladObjective y T S q.1 q.2) := by
  have hterm : ∀ t s, Measurable (fun q : Ω × Param p ↦ |y t s q.1 - sinusoidSignal q.2 t s|) :=
    fun t s ↦ continuous_abs.measurable.comp
      (((hy t s).comp measurable_fst).sub ((measurable_sinusoidSignal t s).comp measurable_snd))
  have hsum : Measurable (fun q : Ω × Param p ↦
      ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, |y t s q.1 - sinusoidSignal q.2 t s|) :=
    Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦ hterm t s
  simpa only [ladObjective] using hsum.const_mul ((T * S : ℝ)⁻¹)

/-- For fixed `θ : Param p`, `ω ↦ ladObjective y T S ω θ` is measurable whenever each `y t s` is
measurable. -/
theorem measurable_ladObjective {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s)) (T S : ℕ) (θ : Param p) :
    Measurable (fun ω ↦ ladObjective y T S ω θ) := by
  have hterm : ∀ t s, Measurable (fun ω ↦ |y t s ω - sinusoidSignal θ t s|) :=
    fun t s ↦ continuous_abs.measurable.comp ((hy t s).sub_const _)
  have hsum : Measurable (fun ω ↦
      ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S, |y t s ω - sinusoidSignal θ t s|) :=
    Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun s _ ↦ hterm t s
  simpa only [ladObjective] using hsum.const_mul ((T * S : ℝ)⁻¹)

/-- 2-dimensional periodogram function
$$I(\lambda, \mu) = \frac{1}{TS} \left| \sum_{t=1}^T \sum_{s=1}^S y(t, s)
e^{-i(\lambda t + \mu s)} \right|^2.$$ -/
def periodogram2D (y : ℕ → ℕ → ℝ) (T S : ℕ) (l m : ℝ) : ℝ :=
  ((T * S : ℝ)⁻¹) * Complex.normSq
    (∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      (y t s : ℂ) * Complex.exp (-(Complex.I * (l * t + m * s))))

/-- The 2-dimensional periodogram `periodogram2D` is nonnegative everywhere. -/
lemma periodogram2D_nonneg (y : ℕ → ℕ → ℝ) (T S : ℕ) (l m : ℝ) :
    0 ≤ periodogram2D y T S l m :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Complex.normSq_nonneg _)

private lemma sum_Icc_one_eq_sum_fin (T : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ t : Fin T, f (t.1 + 1) := by
  symm
  refine Finset.sum_bij (fun (t : Fin T) _ ↦ t.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos t.1, t.2⟩
  · intro t₁ _ t₂ _ h; exact Fin.ext (Nat.succ.inj h)
  · intro n hn; obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hn1⟩

/-- Existence of a Borel-measurable LAD estimator sequence `θ_hat T S : Ω → Param p` taking values
in any nonempty compact parameter subset `Θ' : Set (Param p)` and minimizing `ladObjective y T S ω`
on `Θ'` pointwise in `ω`, via `MeasureTheory.exists_measurable_mem_argmaxCorrespondence`. -/
theorem exists_measurable_ladMinimizer {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s))
    {Θ' : Set (Param p)} (hΘ'_ne : Θ'.Nonempty) (hΘ'_comp : IsCompact Θ') :
    ∃ θ_hat : ℕ → ℕ → Ω → Param p,
      (∀ T S, Measurable (θ_hat T S)) ∧
      ∀ T S ω, θ_hat T S ω ∈ Θ' ∧ IsMinOn (ladObjective y T S ω) Θ' (θ_hat T S ω) := by
  have hsingle : ∀ T S : ℕ, ∃ f : Ω → Param p, Measurable f ∧
      ∀ ω, f ω ∈ Θ' ∧ IsMinOn (ladObjective y T S ω) Θ' (f ω) := by
    intro T S
    let Γ : (Fin T × Fin S → ℝ) → Set (Param p) := fun _ ↦ Θ'
    let F : (Fin T × Fin S → ℝ) → Param p → ℝ := fun x θ ↦
      -(((T * S : ℝ)⁻¹) * ∑ t : Fin T, ∑ s : Fin S,
        |x (t, s) - sinusoidSignal θ (t.1 + 1) (s.1 + 1)|)
    have hΓ : IsContinuousCorrespondence Γ :=
      ⟨fun _ ↦ hΘ'_ne, fun _ ↦ hΘ'_comp, UpperHemicontinuous.const, LowerHemicontinuous.const⟩
    have hF : Continuous (Function.uncurry F) := by
      change Continuous (fun q : (Fin T × Fin S → ℝ) × Param p ↦
        -(((T * S : ℝ)⁻¹) * ∑ t : Fin T, ∑ s : Fin S,
          |q.1 (t, s) - sinusoidSignal q.2 (t.1 + 1) (s.1 + 1)|)); fun_prop
    obtain ⟨σ, hσ_meas, hσ_max, -, -⟩ :=
      MeasureTheory.exists_measurable_mem_argmaxCorrespondence hΓ hF
    let obs : Ω → (Fin T × Fin S → ℝ) := fun ω ts ↦ y (ts.1.1 + 1) (ts.2.1 + 1) ω
    have hobs_meas : Measurable obs := measurable_pi_iff.mpr fun ts ↦ hy (ts.1.1 + 1) (ts.2.1 + 1)
    refine ⟨fun ω ↦ σ (obs ω), hσ_meas.comp hobs_meas, fun ω ↦ ?_⟩
    obtain ⟨hmem, hismax⟩ := (mem_argmaxCorrespondence_iff).mp (hσ_max (obs ω))
    refine ⟨hmem, fun θ hθ ↦ ?_⟩
    have hF_eq : ∀ θ', F (obs ω) θ' = -ladObjective y T S ω θ' := by
      intro θ'; simp only [F, ladObjective, obs]; congr 2; rw [sum_Icc_one_eq_sum_fin]
      exact Finset.sum_congr rfl fun t _ ↦
        (sum_Icc_one_eq_sum_fin S fun s ↦ |y (t.1 + 1) s ω - sinusoidSignal θ' (t.1 + 1) s|).symm
    have hle : F (obs ω) θ ≤ F (obs ω) (σ (obs ω)) := hismax hθ
    rw [hF_eq θ, hF_eq (σ (obs ω)), neg_le_neg_iff] at hle; exact hle
  choose θ_hat hmeas hmin using hsingle; exact ⟨θ_hat, hmeas, hmin⟩
/-- Existence of a Borel-measurable LAD estimator sequence over any nonempty closed subset
`Θ' ⊆ paramBox K p` when `K` is compact. -/
theorem exists_measurable_ladMinimizer_of_isClosed {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s))
    {K : Set ℝ} (hK : IsCompact K) {Θ' : Set (Param p)} (hΘ'_ne : Θ'.Nonempty)
    (hΘ'_closed : IsClosed Θ') (hΘ'_sub : Θ' ⊆ paramBox K p) :
    ∃ θ_hat : ℕ → ℕ → Ω → Param p, (∀ T S, Measurable (θ_hat T S)) ∧
      ∀ T S ω, θ_hat T S ω ∈ Θ' ∧ IsMinOn (ladObjective y T S ω) Θ' (θ_hat T S ω) :=
  exists_measurable_ladMinimizer hy hΘ'_ne
    ((isCompact_paramBox hK).of_isClosed_subset hΘ'_closed hΘ'_sub)
/-- Existence of a Borel-measurable LAD estimator sequence taking values in `paramBox K p`
when `K` is nonempty and compact. -/
theorem exists_measurable_ladMinimizer_paramBox {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s))
    {K : Set ℝ} (hK_ne : K.Nonempty) (hK : IsCompact K) :
    ∃ θ_hat : ℕ → ℕ → Ω → Param p, (∀ T S, Measurable (θ_hat T S)) ∧
      ∀ T S ω, θ_hat T S ω ∈ paramBox K p ∧
        IsMinOn (ladObjective y T S ω) (paramBox K p) (θ_hat T S ω) :=
  exists_measurable_ladMinimizer hy (nonempty_paramBox hK_ne p) (isCompact_paramBox hK)
/-- Single-component specialization of `exists_measurable_ladMinimizer` for `ParamOne`. -/
theorem exists_measurable_ladMinimizerOne {Ω : Type*} [MeasurableSpace Ω]
    {y : ℕ → ℕ → Ω → ℝ} (hy : ∀ t s, Measurable (y t s))
    {Θ' : Set ParamOne} (hΘ'_ne : Θ'.Nonempty) (hΘ'_comp : IsCompact Θ') :
    ∃ θ_hat : ℕ → ℕ → Ω → ParamOne, (∀ T S, Measurable (θ_hat T S)) ∧
      ∀ T S ω, θ_hat T S ω ∈ Θ' ∧ IsMinOn (ladObjectiveOne y T S ω) Θ' (θ_hat T S ω) := by
  let Θ₁ : Set (Param 1) := oneBlockEquiv ⁻¹' Θ'
  have hΘ₁_ne : Θ₁.Nonempty := let ⟨θ, hθ⟩ := hΘ'_ne; ⟨oneBlockEquiv.symm θ, by simp [Θ₁, hθ]⟩
  have hΘ₁_comp : IsCompact Θ₁ := oneBlockEquiv.toHomeomorph.isCompact_preimage.mpr hΘ'_comp
  obtain ⟨θ_hat, hmeas, hmin⟩ := exists_measurable_ladMinimizer hy hΘ₁_ne hΘ₁_comp
  refine ⟨fun T S ω ↦ oneBlockEquiv (θ_hat T S ω),
    fun T S ↦ oneBlockEquiv.continuous.measurable.comp (hmeas T S), fun T S ω ↦ ?_⟩
  obtain ⟨hmem, hismin⟩ := hmin T S ω
  exact ⟨hmem, fun θ hθ ↦ by simpa using hismin (a := oneBlockEquiv.symm θ) (by simp [Θ₁, hθ])⟩

/-! ### 3. Model assumptions -/

/-- Assumption 1 (`\label{as1}`): $K \subseteq \mathbb{R}$ is compact and $\theta_0$ lies in the
topological interior of `paramBox K p`. -/
def IsInteriorParam (K : Set ℝ) {p : ℕ} (θ₀ : Param p) : Prop :=
  IsCompact K ∧ θ₀ ∈ interior (paramBox K p)
/-- Single-component version of `IsInteriorParam` on `ParamOne`. -/
def IsInteriorParamOne (K : Set ℝ) (θ₀ : ParamOne) : Prop :=
  IsCompact K ∧ θ₀ ∈ interior (paramBoxOne K)
lemma isInteriorParam_iff {K : Set ℝ} {p : ℕ} {θ₀ : Param p} :
    IsInteriorParam K θ₀ ↔ IsCompact K ∧ θ₀ ∈ interior (paramBox K p) := Iff.rfl
/-- Componentwise characterization of `IsInteriorParam K θ₀`. -/
theorem isInteriorParam_iff_coords {K : Set ℝ} {p : ℕ} {θ₀ : Param p} :
    IsInteriorParam K θ₀ ↔
      IsCompact K ∧ ∀ k, ampA θ₀ k ∈ interior K ∧ ampB θ₀ k ∈ interior K ∧
        freqL θ₀ k ∈ Set.Ioo 0 Real.pi ∧ freqM θ₀ k ∈ Set.Ioo 0 Real.pi := by
  rw [isInteriorParam_iff, mem_interior_paramBox_iff]
@[simp] lemma isInteriorParamOne_oneBlockEquiv_iff {K : Set ℝ} {θ₀ : Param 1} :
    IsInteriorParamOne K (oneBlockEquiv θ₀) ↔ IsInteriorParam K θ₀ := by
  rw [IsInteriorParamOne, IsInteriorParam, paramBox_one_eq_preimage_paramBoxOne,
    oneBlockEquiv_preimage_interior, Set.mem_preimage]
lemma IsInteriorParam.isCompact {K : Set ℝ} {p : ℕ} {θ₀ : Param p}
    (h : IsInteriorParam K θ₀) : IsCompact K := h.1
lemma IsInteriorParam.mem_paramBox {K : Set ℝ} {p : ℕ} {θ₀ : Param p}
    (h : IsInteriorParam K θ₀) : θ₀ ∈ paramBox K p := interior_subset h.2
lemma IsInteriorParam.freqL_mem_Ioo {K : Set ℝ} {p : ℕ} {θ₀ : Param p}
    (h : IsInteriorParam K θ₀) (k : Fin p) : freqL θ₀ k ∈ Set.Ioo 0 Real.pi :=
  ((isInteriorParam_iff_coords.mp h).2 k).2.2.1
lemma IsInteriorParam.freqM_mem_Ioo {K : Set ℝ} {p : ℕ} {θ₀ : Param p}
    (h : IsInteriorParam K θ₀) (k : Fin p) : freqM θ₀ k ∈ Set.Ioo 0 Real.pi :=
  ((isInteriorParam_iff_coords.mp h).2 k).2.2.2
@[simp] lemma isInteriorParam_permuteParam_iff {K : Set ℝ} {p : ℕ} {σ : Equiv.Perm (Fin p)}
    {θ₀ : Param p} : IsInteriorParam K (permuteParam σ θ₀) ↔ IsInteriorParam K θ₀ := by
  simp only [isInteriorParam_iff_coords, ampA_permuteParam, ampB_permuteParam,
    freqL_permuteParam, freqM_permuteParam]
  exact and_congr_right fun _ ↦ ⟨fun h k ↦ by simpa using h (σ k), fun h k ↦ h (σ⁻¹ k)⟩

/-- Multi-component identifiability condition: every harmonic component has nonzero amplitude pair
$(A_k^0, B_k^0) \neq (0, 0)$ and distinct components have pairwise distinct frequency pairs
$(\lambda_m^0, \mu_m^0) \neq (\lambda_n^0, \mu_n^0)$. -/
def IsIdentifiableMultiParam {p : ℕ} (θ₀ : Param p) : Prop :=
  (∀ k : Fin p, (ampA θ₀ k, ampB θ₀ k) ≠ (0, 0)) ∧
    Pairwise (fun m n : Fin p ↦ (freqL θ₀ m, freqM θ₀ m) ≠ (freqL θ₀ n, freqM θ₀ n))
lemma isIdentifiableMultiParam_iff {p : ℕ} {θ₀ : Param p} :
    IsIdentifiableMultiParam θ₀ ↔
      (∀ k : Fin p, (ampA θ₀ k, ampB θ₀ k) ≠ (0, 0)) ∧
        Pairwise (fun m n : Fin p ↦ (freqL θ₀ m, freqM θ₀ m) ≠ (freqL θ₀ n, freqM θ₀ n)) :=
  Iff.rfl
@[simp] lemma isIdentifiableMultiParam_permuteParam_iff {p : ℕ} {σ : Equiv.Perm (Fin p)}
    {θ₀ : Param p} :
    IsIdentifiableMultiParam (permuteParam σ θ₀) ↔ IsIdentifiableMultiParam θ₀ := by
  simp only [IsIdentifiableMultiParam, ampA_permuteParam, ampB_permuteParam,
    freqL_permuteParam, freqM_permuteParam]
  refine and_congr ⟨fun h k ↦ by simpa using h (σ k), fun h k ↦ h (σ⁻¹ k)⟩ ?_
  refine ⟨fun h m n hmn ↦ ?_, fun h m n hmn ↦ h (σ⁻¹.injective.ne hmn)⟩
  simpa using h (σ.injective.ne hmn)

/-- Assumption 2 (`\label{as2}`): the noise array $\varepsilon(t, s)$ is i.i.d. with common
continuous nonnegative density $g$ wrt Lebesgue measure, unique median at $0$, everywhere
differentiable density with bounded derivative $g'$, and finite second moment. -/
def IsLADNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℕ × ℕ → Ω → ℝ) (g : ℝ → ℝ) : Prop :=
  iIndepFun ε P ∧ (∀ t s, Measurable (ε (t, s))) ∧
    (∀ t s, IdentDistrib (ε (t, s)) (ε (1, 1)) P P) ∧ Continuous g ∧ (∀ x, 0 ≤ g x) ∧
    P.map (ε (1, 1)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
    cdf (P.map (ε (1, 1))) 0 = 1 / 2 ∧ (∀ x < 0, cdf (P.map (ε (1, 1))) x < 1 / 2) ∧
    (∀ x > 0, 1 / 2 < cdf (P.map (ε (1, 1))) x) ∧
    (∃ g' : ℝ → ℝ, (∀ x, HasDerivAt g (g' x) x) ∧ BddAbove (Set.range (fun x ↦ |g' x|))) ∧
    MemLp (ε (1, 1)) 2 P

namespace IsLADNoise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
lemma iIndepFun (h : IsLADNoise P ε g) : ProbabilityTheory.iIndepFun ε P := h.1
lemma measurable (h : IsLADNoise P ε g) (t s : ℕ) : Measurable (ε (t, s)) := h.2.1 t s
lemma identDistrib (h : IsLADNoise P ε g) (t s : ℕ) :
    IdentDistrib (ε (t, s)) (ε (1, 1)) P P := h.2.2.1 t s
lemma continuous (h : IsLADNoise P ε g) : Continuous g := h.2.2.2.1
lemma nonneg (h : IsLADNoise P ε g) (x : ℝ) : 0 ≤ g x := h.2.2.2.2.1 x
lemma map_eq (h : IsLADNoise P ε g) :
    P.map (ε (1, 1)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := h.2.2.2.2.2.1
lemma cdf_zero (h : IsLADNoise P ε g) : cdf (P.map (ε (1, 1))) 0 = 1 / 2 := h.2.2.2.2.2.2.1
lemma cdf_lt_half (h : IsLADNoise P ε g) {x : ℝ} (hx : x < 0) :
    cdf (P.map (ε (1, 1))) x < 1 / 2 := h.2.2.2.2.2.2.2.1 x hx
lemma half_lt_cdf (h : IsLADNoise P ε g) {x : ℝ} (hx : 0 < x) :
    1 / 2 < cdf (P.map (ε (1, 1))) x := h.2.2.2.2.2.2.2.2.1 x hx
lemma exists_hasDerivAt (h : IsLADNoise P ε g) :
    ∃ g' : ℝ → ℝ, (∀ x, HasDerivAt g (g' x) x) ∧ BddAbove (Set.range (fun x ↦ |g' x|)) :=
  h.2.2.2.2.2.2.2.2.2.1
lemma memLp (h : IsLADNoise P ε g) : MemLp (ε (1, 1)) 2 P := h.2.2.2.2.2.2.2.2.2.2
end IsLADNoise

/-- Under `IsLADNoise`, the common noise density $g$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_of_isLADNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (h : IsLADNoise P ε g) :
    Integrable g volume :=
  TauCeti.Probability.integrable_of_eq_withDensity h.map_eq h.continuous.aemeasurable
    (ae_of_all _ h.nonneg)

/-- Under `IsLADNoise`, the common noise CDF is differentiable everywhere on $\mathbb{R}$ with
derivative equal to $g$. -/
theorem hasDerivAt_cdf_of_isLADNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (h : IsLADNoise P ε g) (x : ℝ) :
    HasDerivAt (cdf (P.map (ε (1, 1)))) (g x) x :=
  TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity h.map_eq h.continuous.aemeasurable
    (ae_of_all _ h.nonneg) h.continuous.continuousAt

/-- Under `IsLADNoise`, the continuous density $g$ is globally bounded above on $\mathbb{R}$
(since $\int g = 1$, $g \ge 0$, and $g'$ is bounded). -/
theorem bddAbove_range_of_isLADNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (h : IsLADNoise P ε g) :
    BddAbove (Set.range g) := by
  obtain ⟨g', hg', M, hM⟩ := h.exists_hasDerivAt
  have hM_bound : ∀ z, ‖g' z‖ ≤ M := fun z ↦ by simpa [Real.norm_eq_abs] using hM ⟨z, rfl⟩
  have hint : Integrable g volume := integrable_of_isLADNoise h
  refine ⟨M + ∫ y, g y, Set.forall_mem_range.mpr fun x ↦ ?_⟩
  have hdiff : ∀ y ∈ Set.Icc x (x + 1), g x - M ≤ g y := fun y hy ↦ by
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z _ ↦ (hg' z).hasDerivWithinAt) (fun z _ ↦ hM_bound z) y hy
    rw [Real.norm_eq_abs] at hmv
    have hsub : g x - g y ≤ |g y - g x| := abs_sub_comm (g y) (g x) ▸ le_abs_self _
    linarith [mul_le_of_le_one_right ((abs_nonneg (g' 0)).trans (hM ⟨0, rfl⟩))
      (sub_le_iff_le_add'.mpr hy.2)]
  have hconst : g x - M = ∫ _ in Set.Icc x (x + 1), (g x - M) := by
    rw [MeasureTheory.setIntegral_const]; simp [Measure.real_def]
  have hmono := MeasureTheory.setIntegral_mono_on
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint.integrableOn measurableSet_Icc hdiff
  have hle := MeasureTheory.setIntegral_le_integral (s := Set.Icc x (x + 1))
    hint (ae_of_all _ h.nonneg)
  linarith

/-! ### 4. Asymptotic information matrices -/

/-- The $4 \times 4$ asymptotic information matrix block $\Sigma(A, B)$ appearing in Theorem 2 and
the diagonal blocks of Theorem 4. -/
def infoBlock (A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 | 1, 1 => 1 / 2
    | 0, 2 | 0, 3 | 2, 0 | 3, 0 => B / 4
    | 1, 2 | 1, 3 | 2, 1 | 3, 1 => -A / 4
    | 2, 2 | 3, 3 => (A ^ 2 + B ^ 2) / 6
    | 2, 3 | 3, 2 => (A ^ 2 + B ^ 2) / 8
    | 0, 1 | 1, 0 => 0

/-- The $4p \times 4p$ block-diagonal asymptotic information matrix $\Sigma(\theta)$ of the
$p$-component model, whose $(m, n)$-block is `infoBlock (ampA θ m) (ampB θ m)` when $m = n$ and
$0$ otherwise. -/
def infoMatrix {p : ℕ} (θ : Param p) : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then infoBlock (ampA θ a.1) (ampB θ a.1) a.2 b.2 else 0

/-- Exact sum-of-squares algebraic formula for the quadratic form of `infoBlock A B`:
$$x^T \Sigma(A, B) x = \frac{1}{2}\left(x_0 + \frac{B}{2}(x_2 + x_3)\right)^2 +
\frac{1}{2}\left(x_1 - \frac{A}{2}(x_2 + x_3)\right)^2 +
\frac{A^2 + B^2}{24}(x_2^2 + x_3^2).$$ -/
theorem dotProduct_mulVec_infoBlock_eq (A B : ℝ) (x : Fin 4 → ℝ) :
    x ⬝ᵥ infoBlock A B *ᵥ x =
      (x 0 + B * (x 2 + x 3) / 2) ^ 2 / 2 + (x 1 - A * (x 2 + x 3) / 2) ^ 2 / 2 +
        (A ^ 2 + B ^ 2) * (x 2 ^ 2 + x 3 ^ 2) / 24 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, infoBlock, Matrix.of_apply]; ring

/-- `infoBlock A B` is symmetric (real Hermitian). -/
theorem isHermitian_infoBlock (A B : ℝ) : (infoBlock A B).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- `infoBlock A B` is positive semidefinite for all $A, B \in \mathbb{R}$. -/
theorem posSemidef_infoBlock (A B : ℝ) : (infoBlock A B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_infoBlock A B) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_infoBlock_eq]; positivity
/-- `infoBlock A B` is positive definite whenever $(A, B) \neq (0, 0)$. -/
theorem posDef_infoBlock {A B : ℝ} (hAB : (A, B) ≠ (0, 0)) : (infoBlock A B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_infoBlock A B) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_mulVec_infoBlock_eq]
  have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
    by_contra hle
    have hzero : A ^ 2 + B ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    exact hAB (Prod.ext (by nlinarith [sq_nonneg A, sq_nonneg B])
      (by nlinarith [sq_nonneg A, sq_nonneg B]))
  have ht1 : 0 ≤ (x 0 + B * (x 2 + x 3) / 2) ^ 2 / 2 := by positivity
  have ht2 : 0 ≤ (x 1 - A * (x 2 + x 3) / 2) ^ 2 / 2 := by positivity
  have ht3 : 0 ≤ (A ^ 2 + B ^ 2) * (x 2 ^ 2 + x 3 ^ 2) / 24 := by positivity
  refine lt_of_le_of_ne (by positivity) fun heq ↦ hx (funext fun i ↦ ?_)
  have hx23 : x 2 ^ 2 + x 3 ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (A ^ 2 + B ^ 2) * (x 2 ^ 2 + x 3 ^ 2) = 0)).resolve_left
      hAB_pos.ne'
  have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hx3 : x 3 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hx0 : x 0 = 0 := by
    have hz1 : (x 0 + B * (x 2 + x 3) / 2) ^ 2 / 2 = 0 := by linarith
    rw [hx2, hx3] at hz1; nlinarith
  have hx1 : x 1 = 0 := by
    have hz2 : (x 1 - A * (x 2 + x 3) / 2) ^ 2 / 2 = 0 := by linarith
    rw [hx2, hx3] at hz2; nlinarith
  fin_cases i <;> assumption

/-- `infoMatrix θ` is symmetric (real Hermitian). -/
theorem isHermitian_infoMatrix {p : ℕ} (θ : Param p) : (infoMatrix θ).IsHermitian := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [Matrix.conjTranspose_apply, star_trivial, infoMatrix, Matrix.of_apply]
  by_cases h : k = l
  · subst h; simp only [↓reduceIte]
    exact congr_fun (congr_fun (isHermitian_infoBlock (ampA θ k) (ampB θ k)).eq i) j
  · simp [h, Ne.symm h]

/-- Block decomposition of the quadratic form of `infoMatrix θ` as the sum over $k$ of the
quadratic forms of `infoBlock (ampA θ k) (ampB θ k)`. -/
theorem dotProduct_mulVec_infoMatrix_eq {p : ℕ} (θ : Param p) (x : Fin p × Fin 4 → ℝ) :
    x ⬝ᵥ infoMatrix θ *ᵥ x =
      ∑ k : Fin p,
        (fun j ↦ x (k, j)) ⬝ᵥ infoBlock (ampA θ k) (ampB θ k) *ᵥ (fun j ↦ x (k, j)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, infoMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg (x (k, i) * ·) ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp

/-- `infoMatrix θ` is positive semidefinite for every parameter `θ : Param p`. -/
theorem posSemidef_infoMatrix {p : ℕ} (θ : Param p) : (infoMatrix θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_infoMatrix θ) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_infoMatrix_eq]
  exact Finset.sum_nonneg fun k _ ↦ by
    simpa [star_trivial] using
      (posSemidef_infoBlock (ampA θ k) (ampB θ k)).dotProduct_mulVec_nonneg (fun j ↦ x (k, j))

/-- `infoMatrix θ` is positive definite whenever every harmonic component has nonzero amplitude
pair $(A_k, B_k) \neq (0, 0)$. -/
theorem posDef_infoMatrix {p : ℕ} {θ : Param p}
    (hθ : ∀ k : Fin p, (ampA θ k, ampB θ k) ≠ (0, 0)) : (infoMatrix θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_infoMatrix θ) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_mulVec_infoMatrix_eq]
  have hne : ∃ k : Fin p, (fun j ↦ x (k, j)) ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext fun ⟨k, j⟩ ↦ congr_fun (hall k) j)
  obtain ⟨k₀, hk₀⟩ := hne
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · simpa [star_trivial] using
      (posSemidef_infoBlock (ampA θ k) (ampB θ k)).dotProduct_mulVec_nonneg (fun j ↦ x (k, j))
  · simpa [star_trivial] using (posDef_infoBlock (hθ k₀)).dotProduct_mulVec_pos hk₀

/-- Under the $p = 1$ identification `oneBlockEquiv`, the single-block submatrix of
`infoMatrix θ` coincides with `infoBlock (ampA₁ (oneBlockEquiv θ)) (ampB₁ (oneBlockEquiv θ))`. -/
theorem oneBlockEquiv_infoMatrix (θ : Param 1) :
    (infoMatrix θ).submatrix (fun j : Fin 4 ↦ ((0 : Fin 1), j))
      (fun j : Fin 4 ↦ ((0 : Fin 1), j)) =
      infoBlock (ampA₁ (oneBlockEquiv θ)) (ampB₁ (oneBlockEquiv θ)) := by ext i j; simp [infoMatrix]

/-! ### 5. Filter bridge for `min {T, S} → ∞` -/

/-- The product filter `atTop ×ˢ atTop` on `ℕ × ℕ` coincides with the pullback of `atTop` along
`(T, S) ↦ min T S`, formalizing $\min\{T, S\} \to \infty$. -/
theorem prodAtTop_eq_comap_min :
    (Filter.atTop : Filter ℕ) ×ˢ (Filter.atTop : Filter ℕ) =
      Filter.comap (fun p : ℕ × ℕ ↦ min p.1 p.2) Filter.atTop := by
  refine le_antisymm ?_ ?_
  · rw [← Filter.tendsto_iff_comap, Filter.tendsto_atTop]
    exact fun N ↦ Filter.Eventually.mono
      ((Filter.eventually_ge_atTop N).prod_mk (Filter.eventually_ge_atTop N))
      fun p hp ↦ le_min hp.1 hp.2
  · rw [Filter.prod_eq_inf]
    exact le_inf
      (Filter.tendsto_iff_comap.mp
        (Filter.tendsto_atTop_mono (fun p ↦ min_le_left p.1 p.2) Filter.tendsto_comap))
      (Filter.tendsto_iff_comap.mp
        (Filter.tendsto_atTop_mono (fun p ↦ min_le_right p.1 p.2) Filter.tendsto_comap))
end Papers.arxiv_2301_03229
