module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-!
# Rotor Chain Langevin Dynamics and Itô Energy Balance

This module formalizes the stochastic Langevin equations of motion, the local and total Itô
energy balance identities, and nonequilibrium stationary state (NESS) heat-flux conservation
for the coupled `N`-site rotor chain of `arXiv:2309.03328v1`.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

/-! ### 1. Coupled Rotor-Chain Langevin SDE Solution Predicate -/

section LangevinDefinition

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Strong `L²` multi-Brownian Itô solution predicate for the coupled `N`-site rotor-chain
Langevin dynamics. -/
def IsRotorLangevinSolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ₀ : Ω → PhaseSpace N) (φ : ℝ≥0 → Ω → PhaseSpace N) : Prop :=
  (∀ j : Fin N, IsMultiItoProcess ℱ W P hW
    (fun t ω ↦ posCoord (φ t ω) j)
    (fun ω ↦ posCoord (φ₀ ω) j)
    (fun s ω ↦ momCoord (φ s ω) j / m j)
    (fun _ _ _ ↦ 0)) ∧
  (∀ j : Fin N, IsMultiItoProcess ℱ W P hW
    (fun t ω ↦ momCoord (φ t ω) j)
    (fun ω ↦ momCoord (φ₀ ω) j)
    (fun s ω ↦ -M j * posCoord (φ s ω) j -
      ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l) -
      ζ j * momCoord (φ s ω) j)
    (fun k _ _ ↦ if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0))

/-- Definitional unfolding of `IsRotorLangevinSolution`. -/
theorem isRotorLangevinSolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (φ₀ : Ω → PhaseSpace N) (φ : ℝ≥0 → Ω → PhaseSpace N) :
    IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ =
      ((∀ j : Fin N, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ posCoord (φ t ω) j)
        (fun ω ↦ posCoord (φ₀ ω) j)
        (fun s ω ↦ momCoord (φ s ω) j / m j)
        (fun _ _ _ ↦ 0)) ∧
      (∀ j : Fin N, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ momCoord (φ t ω) j)
        (fun ω ↦ momCoord (φ₀ ω) j)
        (fun s ω ↦ -M j * posCoord (φ s ω) j -
          ∑ l ∈ Finset.univ.erase j,
            pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l) -
          ζ j * momCoord (φ s ω) j)
        (fun k _ _ ↦ if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0))) := by
  rfl

/-- Coordinatewise `IsMultiItoProcess` characterization of `IsRotorLangevinSolution`. -/
@[simp, grind =]
theorem isRotorLangevinSolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    {m M ζ T : Fin N → ℝ} {lam : Fin N → Fin N → ℝ} {κ : ℝ}
    {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N} :
    IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ ↔
      (∀ j : Fin N, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ posCoord (φ t ω) j)
        (fun ω ↦ posCoord (φ₀ ω) j)
        (fun s ω ↦ momCoord (φ s ω) j / m j)
        (fun _ _ _ ↦ 0)) ∧
      (∀ j : Fin N, IsMultiItoProcess ℱ W P hW
        (fun t ω ↦ momCoord (φ t ω) j)
        (fun ω ↦ momCoord (φ₀ ω) j)
        (fun s ω ↦ -M j * posCoord (φ s ω) j -
          ∑ l ∈ Finset.univ.erase j,
            pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l) -
          ζ j * momCoord (φ s ω) j)
        (fun k _ _ ↦ if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0)) := by
  rfl

section Projections

variable {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
  {m M ζ T : Fin N → ℝ} {lam : Fin N → Fin N → ℝ} {κ : ℝ}
  {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N}

/-- Position-coordinate `IsMultiItoProcess` projection of `IsRotorLangevinSolution`. -/
theorem IsRotorLangevinSolution.isMultiItoProcess_posCoord
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ posCoord (φ t ω) j)
      (fun ω ↦ posCoord (φ₀ ω) j)
      (fun s ω ↦ momCoord (φ s ω) j / m j)
      (fun _ _ _ ↦ 0) :=
  hφ.1 j

/-- Momentum-coordinate `IsMultiItoProcess` projection of `IsRotorLangevinSolution`. -/
theorem IsRotorLangevinSolution.isMultiItoProcess_momCoord
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ momCoord (φ t ω) j)
      (fun ω ↦ momCoord (φ₀ ω) j)
      (fun s ω ↦ -M j * posCoord (φ s ω) j -
        ∑ l ∈ Finset.univ.erase j,
          pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l) -
        ζ j * momCoord (φ s ω) j)
      (fun k _ _ ↦ if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0) :=
  hφ.2 j

private lemma neg_driftMatrix_mulVec_sub_nonlinearForceVec_inl (m M ζ : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (ψ : PhaseSpace N) (j : Fin N) :
    (WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ ψ.ofLp) -
      nonlinearForceVec lam κ ψ).ofLp (Sum.inl j) = momCoord ψ j / m j := by
  simp only [WithLp.ofLp_sub, Matrix.neg_mulVec, driftMatrix_apply, Pi.sub_apply, Pi.neg_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Matrix.neg_apply, Matrix.diagonal_apply, ite_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, nonlinearForceVec_apply, ofPosMom_ofLp,
    Sum.elim_inl, Pi.zero_apply, momCoord_apply, div_eq_mul_inv]
  ring

private lemma neg_driftMatrix_mulVec_sub_nonlinearForceVec_inr (m M ζ : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (ψ : PhaseSpace N) (j : Fin N) :
    (WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ ψ.ofLp) -
      nonlinearForceVec lam κ ψ).ofLp (Sum.inr j) =
      -M j * posCoord ψ j -
        ∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord ψ j - posCoord ψ l) -
        ζ j * momCoord ψ j := by
  simp only [WithLp.ofLp_sub, Matrix.neg_mulVec, driftMatrix_apply, Pi.sub_apply, Pi.neg_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, nonlinearForceVec_apply, ofPosMom_ofLp, Sum.elim_inr,
    posCoord_apply, momCoord_apply]
  ring

private lemma diffusionMatrix_col_inl (m ζ T : Fin N → ℝ) (k j : Fin N) :
    (WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))).ofLp (Sum.inl j) = 0 := by
  simp [diffusionMatrix_apply]

private lemma diffusionMatrix_col_inr (m ζ T : Fin N → ℝ) (k j : Fin N) :
    (WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))).ofLp (Sum.inr j) =
      if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0 := by
  simp only [diffusionMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Characterization of `IsRotorLangevinSolution` as a vector multi-Brownian Itô process
`IsVectorMultiItoProcess` in phase space `PhaseSpace N`. -/
theorem isRotorLangevinSolution_iff_isVectorMultiItoProcess :
    IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ ↔
      IsVectorMultiItoProcess ℱ W P hW φ φ₀
        (fun s ω ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) -
          nonlinearForceVec lam κ (φ s ω))
        (fun k _ _ ↦ WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) := by
  rw [isRotorLangevinSolution_iff, isVectorMultiItoProcess_iff, Sum.forall]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)
  · have hdr : (fun s ω ↦ momCoord (φ s ω) j / m j) =
        fun s ω ↦ (WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) -
          nonlinearForceVec lam κ (φ s ω)).ofLp (Sum.inl j) := by
      ext s ω; exact (neg_driftMatrix_mulVec_sub_nonlinearForceVec_inl m M ζ lam κ _ j).symm
    have hdf : (fun (_ : Fin N) (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) =
        fun k _ _ ↦
          (WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))).ofLp (Sum.inl j) := by
      ext k s ω; exact (diffusionMatrix_col_inl m ζ T k j).symm
    rw [hdr, hdf]
    simp only [posCoord_apply]
  · have hdr : (fun s ω ↦ -M j * posCoord (φ s ω) j -
          ∑ l ∈ Finset.univ.erase j,
            pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l) -
          ζ j * momCoord (φ s ω) j) =
        fun s ω ↦ (WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) -
          nonlinearForceVec lam κ (φ s ω)).ofLp (Sum.inr j) := by
      ext s ω; exact (neg_driftMatrix_mulVec_sub_nonlinearForceVec_inr m M ζ lam κ _ j).symm
    have hdf : (fun (k : Fin N) (_ : ℝ≥0) (_ : Ω) ↦
          if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0) =
        fun k _ _ ↦
          (WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))).ofLp (Sum.inr j) := by
      ext k s ω; exact (diffusionMatrix_col_inr m ζ T k j).symm
    rw [hdr, hdf]
    simp only [momCoord_apply]

/-- Vector multi-Brownian Itô process projection of `IsRotorLangevinSolution`. -/
theorem IsRotorLangevinSolution.isVectorMultiItoProcess
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) :
    IsVectorMultiItoProcess ℱ W P hW φ φ₀
      (fun s ω ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) -
        nonlinearForceVec lam κ (φ s ω))
      (fun k _ _ ↦ WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) :=
  isRotorLangevinSolution_iff_isVectorMultiItoProcess.mp hφ

/-- Strong `ℱ 0`-measurability of the initial phase-space state `φ₀`. -/
theorem IsRotorLangevinSolution.stronglyMeasurable_init
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) :
    StronglyMeasurable[ℱ 0] φ₀ :=
  hφ.isVectorMultiItoProcess.stronglyMeasurable_init

/-- `L²(P)` membership of the initial phase-space state `φ₀`. -/
theorem IsRotorLangevinSolution.memLp_init
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) :
    MemLp φ₀ 2 P :=
  hφ.isVectorMultiItoProcess.memLp_init

/-- Strong predictability of the phase-space trajectory `φ`. -/
theorem IsRotorLangevinSolution.isStronglyPredictable
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) :
    IsStronglyPredictable ℱ φ :=
  hφ.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost-sure sample-path continuity of `φ` in `PhaseSpace N`. -/
theorem IsRotorLangevinSolution.ae_continuous
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ φ t ω) :=
  hφ.isVectorMultiItoProcess.ae_continuous

/-- Pointwise-in-time `L²(P)` membership of `φ t`. -/
theorem IsRotorLangevinSolution.memLp
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (t : ℝ≥0) :
    MemLp (φ t) 2 P :=
  hφ.isVectorMultiItoProcess.memLp t

/-- Initial condition agreement `φ 0 =ᵐ[P] φ₀`. -/
theorem IsRotorLangevinSolution.zero_ae_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) :
    φ 0 =ᵐ[P] φ₀ :=
  hφ.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- Product-measure `L²` membership of `φ` on `(timeMeasure U).prod P`. -/
theorem IsRotorLangevinSolution.memLp_timeMeasure [IsProbabilityMeasure P]
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (U : ℝ≥0) :
    MemLp (Function.uncurry φ) 2 ((timeMeasure U).prod P) :=
  hφ.isVectorMultiItoProcess.memLp_timeMeasure hW_cont U

end Projections

/-! ### 2. Uncoupled Ornstein-Uhlenbeck Specialization (Eq. (11a)) -/

/-- Strong `L²` solution predicate for the uncoupled (`lam = 0`) linear Ornstein-Uhlenbeck
rotor-chain dynamics. -/
def IsUncoupledOUSolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (φ₀ : Ω → PhaseSpace N) (φ : ℝ≥0 → Ω → PhaseSpace N) : Prop :=
  IsLinearItoSDESolution ℱ W P hW (fun _ ↦ -driftMatrix m M ζ) 0 0
    (fun k _ _ ↦ WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) φ₀ φ

/-- Definitional unfolding of `IsUncoupledOUSolution`. -/
theorem isUncoupledOUSolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin N → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (m M ζ T : Fin N → ℝ) (φ₀ : Ω → PhaseSpace N) (φ : ℝ≥0 → Ω → PhaseSpace N) :
    IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀ φ =
      IsLinearItoSDESolution ℱ W P hW (fun _ ↦ -driftMatrix m M ζ) 0 0
        (fun k _ _ ↦ WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) φ₀ φ := by
  rfl

/-- Definitional `↔` characterization of `IsUncoupledOUSolution`. -/
@[simp, grind =]
theorem isUncoupledOUSolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    {m M ζ T : Fin N → ℝ} {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N} :
    IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀ φ ↔
      IsLinearItoSDESolution ℱ W P hW (fun _ ↦ -driftMatrix m M ζ) 0 0
        (fun k _ _ ↦ WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) φ₀ φ := by
  rfl

/-- Equivalence between the zero-coupling (`lam = 0`) specialization of
`IsRotorLangevinSolution` and `IsLinearItoSDESolution`. -/
theorem isRotorLangevinSolution_zero_lam_iff_isLinearItoSDESolution
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    {m M ζ T : Fin N → ℝ} {κ : ℝ} {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N} :
    IsRotorLangevinSolution ℱ W P hW m M ζ T 0 κ φ₀ φ ↔
      IsLinearItoSDESolution ℱ W P hW (fun _ ↦ -driftMatrix m M ζ) 0 0
        (fun k _ _ ↦ WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) φ₀ φ := by
  rw [isRotorLangevinSolution_iff_isVectorMultiItoProcess,
    isLinearItoSDESolution_iff_isVectorMultiItoProcess]
  have hnf (ψ : PhaseSpace N) : nonlinearForceVec (0 : Fin N → Fin N → ℝ) κ ψ = 0 := by
    apply WithLp.ofLp_injective 2
    ext x; cases x <;> simp [pairForce_apply]
  have hdr :
      (fun s ω ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) -
        nonlinearForceVec (0 : Fin N → Fin N → ℝ) κ (φ s ω)) =
      fun s ω ↦ WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) +
        (0 : ℝ≥0 → Ω → PhaseSpace N) s ω := by
    ext s ω x; rw [hnf (φ s ω)]; simp
  have hdf :
      (fun k _ _ ↦ WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k))) =
      fun k s ω ↦
        WithLp.toLp 2 ((0 : Fin N → ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) k s *ᵥ
          (φ s ω).ofLp) + WithLp.toLp 2 (fun x ↦ diffusionMatrix m ζ T x (Sum.inr k)) := by
    ext k s ω x; simp
  rw [hdr, ← hdf]

/-- Equivalence between `IsRotorLangevinSolution` at `lam = 0` and `IsUncoupledOUSolution`. -/
theorem isRotorLangevinSolution_zero_lam_iff_isUncoupledOUSolution
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    {m M ζ T : Fin N → ℝ} {κ : ℝ} {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N} :
    IsRotorLangevinSolution ℱ W P hW m M ζ T 0 κ φ₀ φ ↔
      IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀ φ :=
  isRotorLangevinSolution_zero_lam_iff_isLinearItoSDESolution

end LangevinDefinition

/-! ### 3. Algebraic Flux Identities, Regularity, Pathwise FTC, and Itô Energy Balance -/

section AlgebraicFlux

variable {N : ℕ}

/-- Algebraic flux-force splitting identity at site `j` for symmetric couplings
`lam j l = lam l j`. -/
theorem flux_force_split_eq (m : Fin N → ℝ) {lam : Fin N → Fin N → ℝ}
    (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ) (q p : Fin N → ℝ) (j : Fin N) :
    -(∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l)) * (p j / m j) +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
          pairForce lam κ j l (q j - q l) * (p j / m j - p l / m l) =
      leftHeatFlux m lam κ q p j - rightHeatFlux m lam κ q p j := by
  have hcomb :
      -(∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (q j - q l)) * (p j / m j) +
        (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
          pairForce lam κ j l (q j - q l) * (p j / m j - p l / m l) =
        ∑ l ∈ Finset.univ.erase j,
          (-(1 / 2 : ℝ) * (pairForce lam κ j l (q j - q l) * (p j / m j + p l / m l))) := by
    rw [neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
    Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ lt_asymm h1 h2
  have hunion :
      Finset.univ.erase j = Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  rw [hcomb, hunion, Finset.sum_union hdisj]
  have hleft :
      ∑ l ∈ Finset.univ.filter (· < j),
          (-(1 / 2 : ℝ) * (pairForce lam κ j l (q j - q l) * (p j / m j + p l / m l))) =
        leftHeatFlux m lam κ q p j := by
    rw [leftHeatFlux_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pairForce_sub_symm (hlam j l) κ q]
    ring
  have hright :
      ∑ l ∈ Finset.univ.filter (j < ·),
          (-(1 / 2 : ℝ) * (pairForce lam κ j l (q j - q l) * (p j / m j + p l / m l))) =
        -rightHeatFlux m lam κ q p j := by
    rw [rightHeatFlux_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hleft, hright, sub_eq_add_neg]

/-- Antisymmetric telescoping of total chain heat flux:
`∑ j, (leftHeatFlux j - rightHeatFlux j) = 0`. -/
theorem sum_leftHeatFlux_sub_rightHeatFlux_eq_zero (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (q p : Fin N → ℝ) :
    ∑ j : Fin N, (leftHeatFlux m lam κ q p j - rightHeatFlux m lam κ q p j) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [leftHeatFlux_apply, rightHeatFlux_apply, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hjl : j < l <;> simp [hjl, add_comm]

end AlgebraicFlux

section EnergyBalanceHelpers

private lemma memLp_div_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (c : ℝ) :
    MemLp (fun x ↦ f x / c) p μ := by
  have heq : (fun x ↦ f x / c) = fun x ↦ c⁻¹ * f x := funext fun x ↦ by ring
  rw [heq]
  exact hf.const_mul c⁻¹

private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g
      (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private lemma ae_continuous_setIntegral_Ioc_of_bi {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  have hnat (k : ℕ) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
    filter_upwards [((hH.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
      Function.uncurry_apply_pair] using hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  refine continuous_integral_Ioc_of_forall_integrable fun T ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge T
  exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)

private lemma hasDerivAt_pairPotential {N : ℕ} (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (j l : Fin N) (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ pairPotential lam κ j l r) (pairForce lam κ j l x) x := by
  have h0 : HasDerivAt (fun r : ℝ ↦ κ * r) (κ * 1) x := (hasDerivAt_id x).const_mul κ
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.cos (κ * r)) (-Real.sin (κ * x) * (κ * 1)) x :=
    (Real.hasDerivAt_cos (κ * x)).comp x h0
  have h2 :
      HasDerivAt (fun r : ℝ ↦ 1 - Real.cos (κ * r)) (0 - (-Real.sin (κ * x) * (κ * 1))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h1
  convert h2.const_mul (lam j l) using 1
  · ext r; exact pairPotential_apply lam κ j l r
  · rw [pairForce_apply]; ring

private lemma continuous_expectation_of_dominated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℝ≥0 → Ω → ℝ}
    (hm : ∀ s : ℝ≥0, AEStronglyMeasurable (f s) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦ f s ω))
    (hbdd : ∀ U : ℝ≥0, ∃ g : Ω → ℝ, Integrable g P ∧ ∀ᵐ ω ∂P, ∀ s ≤ U, ‖f s ω‖ ≤ g ω) :
    Continuous (fun s : ℝ≥0 ↦ ∫ ω, f s ω ∂P) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨g, hg_int, hg_ae⟩ := hbdd (t + 1)
  have hcontOn : ContinuousOn (fun s : ℝ≥0 ↦ ∫ ω, f s ω ∂P) (Set.Icc 0 (t + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := g) (fun s ↦ hm s.1)
      (fun s ↦ hg_ae.mono fun ω hω ↦ hω s.1 s.2.2) hg_int
      (hc.mono fun ω hω ↦ hω.comp continuous_subtype_val)
  exact hcontOn.continuousAt
    (mem_of_superset (Iic_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨zero_le, hs⟩)

end EnergyBalanceHelpers

section EnergyBalance

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
  {m M ζ T : Fin N → ℝ} {lam : Fin N → Fin N → ℝ} {κ : ℝ}
  {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N}

private lemma memLp_pairPotential_eval
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j l : Fin N) (t : ℝ≥0) :
    MemLp (fun ω ↦ pairPotential lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l)) 2 P := by
  have hqm := ((hφ.isMultiItoProcess_posCoord j).memLp_X t).aestronglyMeasurable.sub
    ((hφ.isMultiItoProcess_posCoord l).memLp_X t).aestronglyMeasurable
  have hcont : Continuous (fun r : ℝ ↦ pairPotential lam κ j l r) := by
    simp only [pairPotential_def]; fun_prop
  refine MemLp.of_bound (hcont.comp_aestronglyMeasurable hqm) (|lam j l| * 2)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, pairPotential_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  calc |1| + |Real.cos _| ≤ 1 + 1 := add_le_add (by norm_num) (Real.abs_cos_le_one _)
    _ = 2 := by norm_num

private lemma memLp_pairForce_eval
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j l : Fin N) (t : ℝ≥0) :
    MemLp (fun ω ↦ pairForce lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l)) 2 P := by
  have hqm := ((hφ.isMultiItoProcess_posCoord j).memLp_X t).aestronglyMeasurable.sub
    ((hφ.isMultiItoProcess_posCoord l).memLp_X t).aestronglyMeasurable
  have hcont : Continuous (fun r : ℝ ↦ pairForce lam κ j l r) := by
    simp only [pairForce_def]; fun_prop
  refine MemLp.of_bound (hcont.comp_aestronglyMeasurable hqm) |lam j l * κ|
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_pairForce_le lam κ j l _

private lemma memLp_pairForce_timeMeasure
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j l : Fin N) (t : ℝ≥0) :
    MemLp (Function.uncurry fun s ω ↦
        pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l))
      2 ((timeMeasure t).prod P) := by
  have hqj := ((hφ.isMultiItoProcess_posCoord j).brownianIntegrable hW_cont).memLp_timeMeasure t
  have hql := ((hφ.isMultiItoProcess_posCoord l).brownianIntegrable hW_cont).memLp_timeMeasure t
  have hcont : Continuous (fun r : ℝ ↦ pairForce lam κ j l r) := by
    simp only [pairForce_def]; fun_prop
  refine MemLp.of_bound
    (hcont.comp_aestronglyMeasurable (hqj.aestronglyMeasurable.sub hql.aestronglyMeasurable))
    |lam j l * κ| (.of_forall fun p ↦ ?_)
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
  exact abs_pairForce_le lam κ j l _

private lemma integrable_halfPairFluxSum
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) (S : Finset (Fin N)) (a b : Fin N → Fin N) (t : ℝ≥0) :
    Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ l ∈ S,
      pairForce lam κ (a l) (b l) (posCoord (φ t ω) (a l) - posCoord (φ t ω) (b l)) *
        (momCoord (φ t ω) j / m j + momCoord (φ t ω) l / m l)) P := by
  refine (integrable_finsetSum S fun l _ ↦ ?_).const_mul (1 / 2 : ℝ)
  exact (memLp_pairForce_eval hφ (a l) (b l) t).integrable_mul
    ((memLp_div_const ((hφ.isMultiItoProcess_momCoord j).memLp_X t) (m j)).add
      (memLp_div_const ((hφ.isMultiItoProcess_momCoord l).memLp_X t) (m l)))

private lemma continuous_integral_halfPairFluxSum
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) (S : Finset (Fin N)) (a b : Fin N → Fin N) :
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, (1 / 2 : ℝ) * ∑ l ∈ S,
      pairForce lam κ (a l) (b l) (posCoord (φ t ω) (a l) - posCoord (φ t ω) (b l)) *
        (momCoord (φ t ω) j / m j + momCoord (φ t ω) l / m l) ∂P) := by
  refine continuous_expectation_of_dominated
    (fun s ↦ (integrable_halfPairFluxSum hφ j S a b s).aestronglyMeasurable) ?_ fun U ↦ ?_
  · have hq := ae_all_iff.mpr fun k : Fin N ↦ (hφ.isMultiItoProcess_posCoord k).ae_continuous_X
    have hp := ae_all_iff.mpr fun k : Fin N ↦ (hφ.isMultiItoProcess_momCoord k).ae_continuous_X
    filter_upwards [hq, hp] with ω hωq hωp
    refine continuous_const.mul (continuous_finsetSum S fun l _ ↦ ?_)
    have hpf : Continuous (fun r : ℝ ↦ pairForce lam κ (a l) (b l) r) := by
      simp only [pairForce_def]; fun_prop
    exact (hpf.comp ((hωq (a l)).sub (hωq (b l)))).mul
      (((hωp j).div_const _).add ((hωp l).div_const _))
  · let Sp (k : Fin N) (ω : Ω) : ℝ :=
      sSup ((fun s ↦ |momCoord (φ s ω) k|) '' Set.Icc 0 U)
    have hSp (k : Fin N) : MemLp (Sp k) 2 P :=
      (hφ.isMultiItoProcess_momCoord k).memLp_sSup_abs_Icc hW_cont U
    let g (ω : Ω) : ℝ := (1 / 2 : ℝ) * ∑ l ∈ S,
      |lam (a l) (b l) * κ| * (Sp j ω / |m j| + Sp l ω / |m l|)
    have hg : Integrable g P :=
      (integrable_finsetSum S fun l _ ↦
        (((hSp j).integrable one_le_two).div_const _ |>.add
          (((hSp l).integrable one_le_two).div_const _)).const_mul _).const_mul _
    refine ⟨g, hg, ?_⟩
    filter_upwards [ae_all_iff.mpr fun k : Fin N ↦
      (hφ.isMultiItoProcess_momCoord k).ae_continuous_X] with ω hωp s hs
    have hbp (k : Fin N) : |momCoord (φ s ω) k| ≤ Sp k ω :=
      le_csSup (isCompact_Icc.image (hωp k).abs).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [abs_mul]
    refine mul_le_mul (abs_pairForce_le lam κ (a l) (b l) _) ?_ (abs_nonneg _) (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div]; exact div_le_div_of_nonneg_right (hbp j) (abs_nonneg _)
    · rw [abs_div]; exact div_le_div_of_nonneg_right (hbp l) (abs_nonneg _)

/-- Fixed-time integrability of the local site energy `siteEnergy ... j`. -/
theorem integrable_siteEnergy
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) (t : ℝ≥0) :
    Integrable (fun ω ↦
      siteEnergy m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j) P := by
  simp only [siteEnergy_apply]
  have hkin : Integrable (fun ω ↦ momCoord (φ t ω) j ^ 2 / (2 * m j)) P :=
    ((hφ.isMultiItoProcess_momCoord j).memLp_X t).integrable_sq.div_const (2 * m j)
  have hpin : Integrable (fun ω ↦ (1 / 2 : ℝ) * M j * posCoord (φ t ω) j ^ 2) P :=
    ((hφ.isMultiItoProcess_posCoord j).memLp_X t).integrable_sq.const_mul ((1 / 2 : ℝ) * M j)
  have hpair : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
      pairPotential lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l)) P :=
    (integrable_finsetSum (Finset.univ.erase j) fun l _ ↦
      (memLp_pairPotential_eval hφ j l t).integrable one_le_two).const_mul (1 / 2 : ℝ)
  exact (hkin.add hpin).add hpair

/-- Fixed-time integrability of the total Hamiltonian `hamiltonian`. -/
theorem integrable_hamiltonian
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (t : ℝ≥0) :
    Integrable (fun ω ↦
      hamiltonian m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω))) P := by
  have hrew : (fun ω ↦ hamiltonian m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω))) =
      fun ω ↦ ∑ j : Fin N,
        siteEnergy m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j := by
    ext ω; exact (sum_siteEnergy_eq_hamiltonian m M lam κ _ _).symm
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_siteEnergy hφ j t

/-- Fixed-time integrability of the bath exchange rate `bathExchange ... j`. -/
theorem integrable_bathExchange
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) (t : ℝ≥0) :
    Integrable (fun ω ↦ bathExchange m ζ T (momCoord (φ t ω)) j) P := by
  simp only [bathExchange_apply]
  exact ((integrable_const (T j)).sub
    (((hφ.isMultiItoProcess_momCoord j).memLp_X t).integrable_sq.div_const (m j))).const_mul (ζ j)

/-- Fixed-time integrability of the left heat flux `leftHeatFlux ... j`. -/
theorem integrable_leftHeatFlux
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) (t : ℝ≥0) :
    Integrable (fun ω ↦
      leftHeatFlux m lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j) P := by
  simp only [leftHeatFlux_apply]
  exact integrable_halfPairFluxSum hφ j (Finset.univ.filter (· < j)) id (fun _ ↦ j) t

/-- Fixed-time integrability of the right heat flux `rightHeatFlux ... j`. -/
theorem integrable_rightHeatFlux
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) (t : ℝ≥0) :
    Integrable (fun ω ↦
      rightHeatFlux m lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j) P := by
  simp only [rightHeatFlux_apply]
  exact integrable_halfPairFluxSum hφ j (Finset.univ.filter (j < ·)) (fun _ ↦ j) id t

/-- Time continuity of expected site energy `t ↦ ∫ ω, siteEnergy ... t ω ∂P`. -/
theorem continuous_integral_siteEnergy
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    Continuous (fun t : ℝ≥0 ↦
      ∫ ω, siteEnergy m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j ∂P) := by
  refine continuous_expectation_of_dominated
    (fun s ↦ (integrable_siteEnergy hφ j s).aestronglyMeasurable) ?_ fun U ↦ ?_
  · have hq := ae_all_iff.mpr fun k : Fin N ↦ (hφ.isMultiItoProcess_posCoord k).ae_continuous_X
    filter_upwards [hq, (hφ.isMultiItoProcess_momCoord j).ae_continuous_X] with ω hωq hωp
    simp only [siteEnergy_apply]
    refine (((hωp.pow 2).div_const _).add (continuous_const.mul ((hωq j).pow 2))).add ?_
    refine continuous_const.mul (continuous_finsetSum _ fun l _ ↦ ?_)
    have hcp : Continuous (fun r : ℝ ↦ pairPotential lam κ j l r) := by
      simp only [pairPotential_def]; fun_prop
    exact hcp.comp ((hωq j).sub (hωq l))
  · let Sp (ω : Ω) : ℝ := sSup ((fun s ↦ |momCoord (φ s ω) j|) '' Set.Icc 0 U)
    let Sq (ω : Ω) : ℝ := sSup ((fun s ↦ |posCoord (φ s ω) j|) '' Set.Icc 0 U)
    have hSp : MemLp Sp 2 P := (hφ.isMultiItoProcess_momCoord j).memLp_sSup_abs_Icc hW_cont U
    have hSq : MemLp Sq 2 P := (hφ.isMultiItoProcess_posCoord j).memLp_sSup_abs_Icc hW_cont U
    let g (ω : Ω) : ℝ := Sp ω ^ 2 / |2 * m j| + |(1 / 2 : ℝ) * M j| * Sq ω ^ 2 +
      (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j, |lam j l| * 2
    have hg : Integrable g P :=
      ((hSp.integrable_sq.div_const _).add (hSq.integrable_sq.const_mul _)).add
        (integrable_const _)
    refine ⟨g, hg, ?_⟩
    filter_upwards [(hφ.isMultiItoProcess_momCoord j).ae_continuous_X,
      (hφ.isMultiItoProcess_posCoord j).ae_continuous_X] with ω hωp hωq s hs
    have hbp : |momCoord (φ s ω) j| ≤ Sp ω :=
      le_csSup (isCompact_Icc.image hωp.abs).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
    have hbq : |posCoord (φ s ω) j| ≤ Sq ω :=
      le_csSup (isCompact_Icc.image hωq.abs).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
    rw [Real.norm_eq_abs, siteEnergy_apply]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_div, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbp 2) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg (posCoord (φ s ω) j)), ← sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbq 2) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [pairPotential_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
        calc |1| + |Real.cos _| ≤ 1 + 1 := add_le_add (by norm_num) (Real.abs_cos_le_one _)
          _ = 2 := by norm_num)) (abs_nonneg _)

/-- Time continuity of expected reservoir exchange `t ↦ ∫ ω, bathExchange ... t ω j ∂P`. -/
theorem continuous_integral_bathExchange
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, bathExchange m ζ T (momCoord (φ t ω)) j ∂P) := by
  refine continuous_expectation_of_dominated
    (fun s ↦ (integrable_bathExchange hφ j s).aestronglyMeasurable) ?_ fun U ↦ ?_
  · filter_upwards [(hφ.isMultiItoProcess_momCoord j).ae_continuous_X] with ω hωp
    simp only [bathExchange_apply]
    exact continuous_const.mul (continuous_const.sub ((hωp.pow 2).div_const _))
  · let Sp (ω : Ω) : ℝ := sSup ((fun s ↦ |momCoord (φ s ω) j|) '' Set.Icc 0 U)
    have hSp : MemLp Sp 2 P := (hφ.isMultiItoProcess_momCoord j).memLp_sSup_abs_Icc hW_cont U
    let g (ω : Ω) : ℝ := |ζ j| * (|T j| + Sp ω ^ 2 / |m j|)
    have hg : Integrable g P :=
      ((integrable_const _).add (hSp.integrable_sq.div_const _)).const_mul _
    refine ⟨g, hg, ?_⟩
    filter_upwards [(hφ.isMultiItoProcess_momCoord j).ae_continuous_X] with ω hωp s hs
    have hbp : |momCoord (φ s ω) j| ≤ Sp ω :=
      le_csSup (isCompact_Icc.image hωp.abs).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
    rw [Real.norm_eq_abs, bathExchange_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
    rw [abs_div, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbp 2) (abs_nonneg _)

/-- Time continuity of expected left heat flux `t ↦ ∫ ω, leftHeatFlux ... t ω j ∂P`. -/
theorem continuous_integral_leftHeatFlux
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    Continuous (fun t : ℝ≥0 ↦
      ∫ ω, leftHeatFlux m lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j ∂P) := by
  simp only [leftHeatFlux_apply]
  exact continuous_integral_halfPairFluxSum hW_cont hφ j (Finset.univ.filter (· < j)) id
    (fun _ ↦ j)

/-- Time continuity of expected right heat flux `t ↦ ∫ ω, rightHeatFlux ... t ω j ∂P`. -/
theorem continuous_integral_rightHeatFlux
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    Continuous (fun t : ℝ≥0 ↦
      ∫ ω, rightHeatFlux m lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j ∂P) := by
  simp only [rightHeatFlux_apply]
  exact continuous_integral_halfPairFluxSum hW_cont hφ j (Finset.univ.filter (j < ·))
    (fun _ ↦ j) id

/-- Pathwise fundamental integral equation for positions:
`q_j(t) = q_j(0) + ∫_0^t (p_j(s) / m_j) ds` simultaneously for all `t : ℝ≥0`, `P`-a.s. -/
theorem posCoord_eq_init_add_integral
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      posCoord (φ t ω) j =
        posCoord (φ₀ ω) j + ∫ s in Set.Ioc 0 t, momCoord (φ s ω) j / m j ∂nnvolume := by
  have hq := hφ.isMultiItoProcess_posCoord j
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦
      posCoord (φ₀ ω) j + ∫ s in Set.Ioc 0 t, momCoord (φ s ω) j / m j ∂nnvolume) := by
    filter_upwards [ae_continuous_setIntegral_Ioc_of_bi hq.brownianIntegrable_drift] with ω hω
    exact continuous_const.add hω
  refine (indist_iff_forall_ae_eq hq.ae_continuous_X hY_cont).mpr fun t ↦ ?_
  have hzero (k : Fin N) := ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t
  filter_upwards [hq.ae_eq t, ae_all_iff.mpr hzero] with ω h1 h2
  have hsum : ∑ k : Fin N, (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 :=
    Finset.sum_eq_zero fun k _ ↦ h2 k
  rw [h1, hsum, add_zero]

/-- Pathwise fundamental theorem of calculus for pairwise interparticle potentials:
`U^{(2)}_{j,l}(q_j(t) - q_l(t)) - U^{(2)}_{j,l}(q_j(0) - q_l(0)) =
∫_0^t U'^{(2)}_{j,l}(q_j(s) - q_l(s)) * (p_j(s)/m_j - p_l(s)/m_l) ds` a.s. for all `t : ℝ≥0`. -/
theorem pairPotential_sub_eq_integral
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j l : Fin N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      pairPotential lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l) -
          pairPotential lam κ j l (posCoord (φ 0 ω) j - posCoord (φ 0 ω) l) =
        ∫ s in Set.Ioc 0 t,
          pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l) *
            (momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l) ∂nnvolume := by
  filter_upwards [posCoord_eq_init_add_integral hW_cont hφ j,
    posCoord_eq_init_add_integral hW_cont hφ l,
    (hφ.isMultiItoProcess_momCoord j).ae_continuous_X,
    (hφ.isMultiItoProcess_momCoord l).ae_continuous_X] with ω hqj hql hcpj hcpl t
  let Vj (r : ℝ) : ℝ := momCoord (φ r.toNNReal ω) j / m j
  let Vl (r : ℝ) : ℝ := momCoord (φ r.toNNReal ω) l / m l
  have hVj_c : Continuous Vj := (hcpj.div_const _).comp continuous_real_toNNReal
  have hVl_c : Continuous Vl := (hcpl.div_const _).comp continuous_real_toNNReal
  let Fj (r : ℝ) : ℝ := posCoord (φ₀ ω) j + ∫ x in (0 : ℝ)..r, Vj x
  let Fl (r : ℝ) : ℝ := posCoord (φ₀ ω) l + ∫ x in (0 : ℝ)..r, Vl x
  have hFj_eq {r : ℝ} (hr : 0 ≤ r) : Fj r = posCoord (φ r.toNNReal ω) j := by
    dsimp only [Fj, Vj]
    rw [← Real.coe_toNNReal r hr, ← setIntegral_Ioc_coe_nnvolume
      (fun s ↦ momCoord (φ s.toNNReal ω) j / m j) r.toNNReal]
    simp only [Real.toNNReal_coe]
    exact (hqj r.toNNReal).symm
  have hFl_eq {r : ℝ} (hr : 0 ≤ r) : Fl r = posCoord (φ r.toNNReal ω) l := by
    dsimp only [Fl, Vl]
    rw [← Real.coe_toNNReal r hr, ← setIntegral_Ioc_coe_nnvolume
      (fun s ↦ momCoord (φ s.toNNReal ω) l / m l) r.toNNReal]
    simp only [Real.toNNReal_coe]
    exact (hql r.toNNReal).symm
  have hFj_d (r : ℝ) : HasDerivAt Fj (Vj r) r := by
    simpa only [Fj, zero_add] using (intervalIntegral.integral_hasDerivAt_right
      (hVj_c.intervalIntegrable 0 r) (hVj_c.stronglyMeasurableAtFilter volume (𝓝 r))
      hVj_c.continuousAt).const_add (posCoord (φ₀ ω) j)
  have hFl_d (r : ℝ) : HasDerivAt Fl (Vl r) r := by
    simpa only [Fl, zero_add] using (intervalIntegral.integral_hasDerivAt_right
      (hVl_c.intervalIntegrable 0 r) (hVl_c.stronglyMeasurableAtFilter volume (𝓝 r))
      hVl_c.continuousAt).const_add (posCoord (φ₀ ω) l)
  have hcomp_d (r : ℝ) : HasDerivAt (fun x : ℝ ↦ pairPotential lam κ j l (Fj x - Fl x))
      (pairForce lam κ j l (Fj r - Fl r) * (Vj r - Vl r)) r :=
    (hasDerivAt_pairPotential lam κ j l (Fj r - Fl r)).comp r ((hFj_d r).sub (hFl_d r))
  have hF_c : Continuous (fun r : ℝ ↦ pairForce lam κ j l (Fj r - Fl r) * (Vj r - Vl r)) := by
    have hpf : Continuous (fun r : ℝ ↦ pairForce lam κ j l r) := by
      simp only [pairForce_def]; fun_prop
    have hFj_c : Continuous Fj :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ ↦
        hVj_c.intervalIntegrable _ _) 0)
    have hFl_c : Continuous Fl :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ ↦
        hVl_c.intervalIntegrable _ _) 0)
    exact (hpf.comp (hFj_c.sub hFl_c)).mul (hVj_c.sub hVl_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hcomp_d r) (hF_c.intervalIntegrable 0 (t : ℝ))
  have hlhs : pairPotential lam κ j l (Fj (t : ℝ) - Fl (t : ℝ)) -
      pairPotential lam κ j l (Fj 0 - Fl 0) =
      pairPotential lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l) -
        pairPotential lam κ j l (posCoord (φ 0 ω) j - posCoord (φ 0 ω) l) := by
    rw [hFj_eq t.coe_nonneg, hFl_eq t.coe_nonneg, hFj_eq le_rfl, hFl_eq le_rfl,
      Real.toNNReal_coe, Real.toNNReal_zero]
  have hrhs : ∫ r in (0 : ℝ)..(t : ℝ), pairForce lam κ j l (Fj r - Fl r) * (Vj r - Vl r) =
      ∫ s in Set.Ioc 0 t, pairForce lam κ j l (posCoord (φ s ω) j - posCoord (φ s ω) l) *
        (momCoord (φ s ω) j / m j - momCoord (φ s ω) l / m l) ∂nnvolume := by
    have hcongr : ∫ r in (0 : ℝ)..(t : ℝ), pairForce lam κ j l (Fj r - Fl r) * (Vj r - Vl r) =
        ∫ r in (0 : ℝ)..(t : ℝ),
          pairForce lam κ j l (posCoord (φ r.toNNReal ω) j - posCoord (φ r.toNNReal ω) l) *
            (Vj r - Vl r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hr
      rw [hFj_eq hr.1, hFl_eq hr.1]
    rw [hcongr, ← setIntegral_Ioc_coe_nnvolume (fun r ↦
      pairForce lam κ j l (posCoord (φ r.toNNReal ω) j - posCoord (φ r.toNNReal ω) l) *
        (momCoord (φ r.toNNReal ω) j / m j - momCoord (φ r.toNNReal ω) l / m l)) t]
    simp only [Real.toNNReal_coe]
  rw [← hlhs, ← hrhs, hftc]

private lemma integral_flux_sub_add_bath_eq
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) (s : ℝ≥0) :
    ∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j +
        bathExchange m ζ T (momCoord (φ s ω)) j) ∂P =
      (∫ ω, leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j ∂P) -
      (∫ ω, rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j ∂P) +
      (∫ ω, bathExchange m ζ T (momCoord (φ s ω)) j ∂P) := by
  have hL := integrable_leftHeatFlux hφ j s
  have hR := integrable_rightHeatFlux hφ j s
  have hLR : Integrable (fun ω ↦
      leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
      rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j) P := hL.sub hR
  have h1 := integral_add hLR (integrable_bathExchange hφ j s)
  have h2 := integral_sub hL hR
  rw [h1, h2]

private lemma continuous_integral_flux_sub_add_bath
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (j : Fin N) :
    Continuous (fun s : ℝ≥0 ↦
      ∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j +
        bathExchange m ζ T (momCoord (φ s ω)) j) ∂P) := by
  have heq : (fun s : ℝ≥0 ↦ ∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω))
      (momCoord (φ s ω)) j - rightHeatFlux m lam κ (posCoord (φ s ω))
      (momCoord (φ s ω)) j + bathExchange m ζ T (momCoord (φ s ω)) j) ∂P) = fun s ↦
      (∫ ω, leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j ∂P) -
      (∫ ω, rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j ∂P) +
      (∫ ω, bathExchange m ζ T (momCoord (φ s ω)) j ∂P) := by
    ext s; exact integral_flux_sub_add_bath_eq hφ j s
  rw [heq]
  exact ((continuous_integral_leftHeatFlux hW_cont hφ j).sub
    (continuous_integral_rightHeatFlux hW_cont hφ j)).add
    (continuous_integral_bathExchange hW_cont hφ j)

private lemma sum_integral_flux_sub_eq_zero
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (s : ℝ≥0) :
    ∑ j : Fin N, (∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j) ∂P) = 0 := by
  have hint (j : Fin N) : Integrable (fun ω ↦
      leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
      rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j) P :=
    (integrable_leftHeatFlux hφ j s).sub (integrable_rightHeatFlux hφ j s)
  have hsum : ∑ j : Fin N, ∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j) ∂P =
      ∫ ω, ∑ j : Fin N, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j) ∂P :=
    (integral_finsetSum Finset.univ fun j _ ↦ hint j).symm
  rw [hsum]
  simp_rw [sum_leftHeatFlux_sub_rightHeatFlux_eq_zero]
  simp only [integral_zero]

/-- **Itô local energy balance (integral form)**: for symmetric couplings
`lam j l = lam l j` and nonzero masses `m j ≠ 0`,
`E[H_j(t)] - E[H_j(0)] = ∫_0^t E[F_{→ j}(s) - F_{j →}(s) + R_j(s)] ds`. -/
theorem integral_siteEnergy_sub_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hm : ∀ j : Fin N, m j ≠ 0) (h_nonneg : ∀ j : Fin N, 0 ≤ 2 * m j * ζ j * T j)
    (hlam : ∀ j l : Fin N, lam j l = lam l j)
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) (t : ℝ≥0) :
    (∫ ω, siteEnergy m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j ∂P) -
        (∫ ω, siteEnergy m M lam κ (posCoord (φ 0 ω)) (momCoord (φ 0 ω)) j ∂P) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
          rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j +
          bathExchange m ζ T (momCoord (φ s ω)) j) ∂P) ∂nnvolume := by
  let μ := (timeMeasure t).prod P
  have hp := hφ.isMultiItoProcess_momCoord j
  have hq := hφ.isMultiItoProcess_posCoord j
  have hp_tm (k : Fin N) : MemLp (Function.uncurry fun s ω ↦ momCoord (φ s ω) k) 2 μ :=
    (hφ.isMultiItoProcess_momCoord k).memLp_timeMeasure hW_cont t
  have hq_tm (k : Fin N) : MemLp (Function.uncurry fun s ω ↦ posCoord (φ s ω) k) 2 μ :=
    (hφ.isMultiItoProcess_posCoord k).memLp_timeMeasure hW_cont t
  have hkin_raw := hp.integral_mul_sub_eq hW_cont hW_orth hp t
  have hp0_sq : ∫ ω, momCoord (φ₀ ω) j * momCoord (φ₀ ω) j ∂P =
      ∫ ω, momCoord (φ 0 ω) j * momCoord (φ 0 ω) j ∂P :=
    integral_congr_ae ((hp.zero_ae_eq hW_cont).symm.mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω])
  have hkin_clean :
      (∫ ω, momCoord (φ t ω) j ^ 2 / (2 * m j) ∂P) -
        (∫ ω, momCoord (φ 0 ω) j ^ 2 / (2 * m j) ∂P) =
      ∫ p, (-M j * posCoord (φ p.1 p.2) j * (momCoord (φ p.1 p.2) j / m j) -
        (∑ l ∈ Finset.univ.erase j,
          pairForce lam κ j l (posCoord (φ p.1 p.2) j - posCoord (φ p.1 p.2) l)) *
          (momCoord (φ p.1 p.2) j / m j) +
        bathExchange m ζ T (momCoord (φ p.1 p.2)) j) ∂μ := by
    have hdiv :
        (∫ ω, momCoord (φ t ω) j ^ 2 / (2 * m j) ∂P) -
          (∫ ω, momCoord (φ 0 ω) j ^ 2 / (2 * m j) ∂P) =
        ((∫ ω, momCoord (φ t ω) j * momCoord (φ t ω) j ∂P) -
          (∫ ω, momCoord (φ₀ ω) j * momCoord (φ₀ ω) j ∂P)) / (2 * m j) := by
      simp_rw [sq, integral_div, hp0_sq, sub_div]
    rw [hdiv, hkin_raw, ← integral_div]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hdiff_sum :
        (∑ k : Fin N, (if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0) *
          (if k = j then Real.sqrt (2 * m j * ζ j * T j) else 0)) = 2 * m j * ζ j * T j := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Real.mul_self_sqrt (h_nonneg j)]
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    dsimp only; rw [hdiff_sum, bathExchange_apply]
    have hm_ne : m j ≠ 0 := hm j
    field_simp [hm_ne]; ring
  have hpin_raw := hq.integral_mul_sub_eq hW_cont hW_orth hq t
  have hq0_sq : ∫ ω, posCoord (φ₀ ω) j * posCoord (φ₀ ω) j ∂P =
      ∫ ω, posCoord (φ 0 ω) j * posCoord (φ 0 ω) j ∂P :=
    integral_congr_ae ((hq.zero_ae_eq hW_cont).symm.mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω])
  have hpin_clean :
      (∫ ω, (1 / 2 : ℝ) * M j * posCoord (φ t ω) j ^ 2 ∂P) -
        (∫ ω, (1 / 2 : ℝ) * M j * posCoord (φ 0 ω) j ^ 2 ∂P) =
      ∫ p, (M j * posCoord (φ p.1 p.2) j * (momCoord (φ p.1 p.2) j / m j)) ∂μ := by
    have hmul :
        (∫ ω, (1 / 2 : ℝ) * M j * posCoord (φ t ω) j ^ 2 ∂P) -
          (∫ ω, (1 / 2 : ℝ) * M j * posCoord (φ 0 ω) j ^ 2 ∂P) =
        ((1 / 2 : ℝ) * M j) * ((∫ ω, posCoord (φ t ω) j * posCoord (φ t ω) j ∂P) -
          (∫ ω, posCoord (φ₀ ω) j * posCoord (φ₀ ω) j ∂P)) := by
      simp_rw [sq, integral_const_mul, hq0_sq]; ring
    rw [hmul, hpin_raw, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; simp only [mul_zero, Finset.sum_const_zero, add_zero]; ring
  have hpf_int (l : Fin N) : Integrable (fun p : ℝ≥0 × Ω ↦
      pairForce lam κ j l (posCoord (φ p.1 p.2) j - posCoord (φ p.1 p.2) l) *
        (momCoord (φ p.1 p.2) j / m j - momCoord (φ p.1 p.2) l / m l)) μ :=
    (memLp_pairForce_timeMeasure hW_cont hφ j l t).integrable_mul
      ((memLp_div_const (hp_tm j) (m j)).sub (memLp_div_const (hp_tm l) (m l)))
  have hpair_each (l : Fin N) :
      (∫ ω, pairPotential lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l) ∂P) -
        (∫ ω, pairPotential lam κ j l (posCoord (φ 0 ω) j - posCoord (φ 0 ω) l) ∂P) =
      ∫ p, pairForce lam κ j l (posCoord (φ p.1 p.2) j - posCoord (φ p.1 p.2) l) *
        (momCoord (φ p.1 p.2) j / m j - momCoord (φ p.1 p.2) l / m l) ∂μ := by
    rw [← integral_sub ((memLp_pairPotential_eval hφ j l t).integrable one_le_two)
        ((memLp_pairPotential_eval hφ j l 0).integrable one_le_two),
      integral_prod_symm _ (hpf_int l)]
    refine integral_congr_ae ?_
    filter_upwards [pairPotential_sub_eq_integral hW_cont hφ j l] with ω hω
    simpa only [μ, timeMeasure_eq_nnvolume_restrict] using hω t
  have hpair_clean :
      (∫ ω, (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
          pairPotential lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l) ∂P) -
        (∫ ω, (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
          pairPotential lam κ j l (posCoord (φ 0 ω) j - posCoord (φ 0 ω) l) ∂P) =
      ∫ p, (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
        pairForce lam κ j l (posCoord (φ p.1 p.2) j - posCoord (φ p.1 p.2) l) *
          (momCoord (φ p.1 p.2) j / m j - momCoord (φ p.1 p.2) l / m l) ∂μ := by
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum (Finset.univ.erase j) (fun l _ ↦
        (memLp_pairPotential_eval hφ j l t).integrable one_le_two),
      integral_finsetSum (Finset.univ.erase j) (fun l _ ↦
        (memLp_pairPotential_eval hφ j l 0).integrable one_le_two),
      ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hpair_each, ← integral_finsetSum (Finset.univ.erase j) fun l _ ↦ hpf_int l,
      ← integral_const_mul]
  have hsite_split (u : ℝ≥0) :
      ∫ ω, siteEnergy m M lam κ (posCoord (φ u ω)) (momCoord (φ u ω)) j ∂P =
        (∫ ω, momCoord (φ u ω) j ^ 2 / (2 * m j) ∂P) +
        (∫ ω, (1 / 2 : ℝ) * M j * posCoord (φ u ω) j ^ 2 ∂P) +
        (∫ ω, (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
          pairPotential lam κ j l (posCoord (φ u ω) j - posCoord (φ u ω) l) ∂P) := by
    have h1 : Integrable (fun ω ↦ momCoord (φ u ω) j ^ 2 / (2 * m j)) P :=
      (hp.memLp_X u).integrable_sq.div_const (2 * m j)
    have h2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * M j * posCoord (φ u ω) j ^ 2) P :=
      (hq.memLp_X u).integrable_sq.const_mul ((1 / 2 : ℝ) * M j)
    have h3 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
        pairPotential lam κ j l (posCoord (φ u ω) j - posCoord (φ u ω) l)) P :=
      (integrable_finsetSum (Finset.univ.erase j) fun l _ ↦
        (memLp_pairPotential_eval hφ j l u).integrable one_le_two).const_mul (1 / 2 : ℝ)
    have ha1 := integral_add (h1.add h2) h3
    have ha2 := integral_add h1 h2
    dsimp only [Pi.add_apply] at ha1 ha2
    simp only [siteEnergy_apply]
    rw [ha1, ha2]
  have hint1 : Integrable (fun p : ℝ≥0 × Ω ↦
      -M j * posCoord (φ p.1 p.2) j * (momCoord (φ p.1 p.2) j / m j) -
        (∑ l ∈ Finset.univ.erase j,
          pairForce lam κ j l (posCoord (φ p.1 p.2) j - posCoord (φ p.1 p.2) l)) *
          (momCoord (φ p.1 p.2) j / m j) +
        bathExchange m ζ T (momCoord (φ p.1 p.2)) j) μ := by
    have ha := ((hq_tm j).const_mul (-M j)).integrable_mul (memLp_div_const (hp_tm j) (m j))
    have hb := (memLp_finsetSum (Finset.univ.erase j) fun l _ ↦
      memLp_pairForce_timeMeasure hW_cont hφ j l t).integrable_mul
      (memLp_div_const (hp_tm j) (m j))
    have hc : Integrable (fun p : ℝ≥0 × Ω ↦ bathExchange m ζ T (momCoord (φ p.1 p.2)) j) μ := by
      simp only [bathExchange_apply]
      exact ((integrable_const (T j)).sub ((hp_tm j).integrable_sq.div_const (m j))).const_mul _
    exact (ha.sub hb).add hc
  have hint2 : Integrable (fun p : ℝ≥0 × Ω ↦
      M j * posCoord (φ p.1 p.2) j * (momCoord (φ p.1 p.2) j / m j)) μ :=
    ((hq_tm j).const_mul (M j)).integrable_mul (memLp_div_const (hp_tm j) (m j))
  have hint3 : Integrable (fun p : ℝ≥0 × Ω ↦
      (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
        pairForce lam κ j l (posCoord (φ p.1 p.2) j - posCoord (φ p.1 p.2) l) *
          (momCoord (φ p.1 p.2) j / m j - momCoord (φ p.1 p.2) l / m l)) μ :=
    (integrable_finsetSum (Finset.univ.erase j) fun l _ ↦ hpf_int l).const_mul _
  have hint_flux : Integrable (fun p : ℝ≥0 × Ω ↦
      leftHeatFlux m lam κ (posCoord (φ p.1 p.2)) (momCoord (φ p.1 p.2)) j -
        rightHeatFlux m lam κ (posCoord (φ p.1 p.2)) (momCoord (φ p.1 p.2)) j +
        bathExchange m ζ T (momCoord (φ p.1 p.2)) j) μ :=
    ((hint1.add hint2).add hint3).congr (.of_forall fun p ↦ by
      dsimp only [Pi.add_apply]
      have hsplit := flux_force_split_eq m hlam κ (posCoord (φ p.1 p.2)) (momCoord (φ p.1 p.2)) j
      linarith)
  calc
    (∫ ω, siteEnergy m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) j ∂P) -
        (∫ ω, siteEnergy m M lam κ (posCoord (φ 0 ω)) (momCoord (φ 0 ω)) j ∂P)
      = ((∫ ω, momCoord (φ t ω) j ^ 2 / (2 * m j) ∂P) -
            (∫ ω, momCoord (φ 0 ω) j ^ 2 / (2 * m j) ∂P)) +
          ((∫ ω, (1 / 2 : ℝ) * M j * posCoord (φ t ω) j ^ 2 ∂P) -
            (∫ ω, (1 / 2 : ℝ) * M j * posCoord (φ 0 ω) j ^ 2 ∂P)) +
          ((∫ ω, (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
              pairPotential lam κ j l (posCoord (φ t ω) j - posCoord (φ t ω) l) ∂P) -
            (∫ ω, (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase j,
              pairPotential lam κ j l (posCoord (φ 0 ω) j - posCoord (φ 0 ω) l) ∂P)) := by
          rw [hsite_split t, hsite_split 0]; ring
    _ = ∫ p, (leftHeatFlux m lam κ (posCoord (φ p.1 p.2)) (momCoord (φ p.1 p.2)) j -
          rightHeatFlux m lam κ (posCoord (φ p.1 p.2)) (momCoord (φ p.1 p.2)) j +
          bathExchange m ζ T (momCoord (φ p.1 p.2)) j) ∂μ := by
          have ha1 := integral_add hint1 hint2
          have ha2 := integral_add (hint1.add hint2) hint3
          dsimp only [Pi.add_apply] at ha1 ha2
          rw [hkin_clean, hpin_clean, hpair_clean, ← ha1, ← ha2]
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only
          have hsplit := flux_force_split_eq m hlam κ (posCoord (φ p.1 p.2))
            (momCoord (φ p.1 p.2)) j
          linarith
    _ = ∫ s in Set.Ioc 0 t,
          (∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
            rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j +
            bathExchange m ζ T (momCoord (φ s ω)) j) ∂P) ∂nnvolume := by
          rw [integral_prod _ hint_flux, timeMeasure_eq_nnvolume_restrict]

/-- **Itô local energy balance (right-derivative form on `[0, ∞)`)**. -/
theorem hasDerivWithinAt_integral_siteEnergy
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hm : ∀ j : Fin N, m j ≠ 0) (h_nonneg : ∀ j : Fin N, 0 ≤ 2 * m j * ζ j * T j)
    (hlam : ∀ j l : Fin N, lam j l = lam l j)
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun r : ℝ ↦
        ∫ ω, siteEnergy m M lam κ (posCoord (φ r.toNNReal ω)) (momCoord (φ r.toNNReal ω)) j ∂P)
      (∫ ω, (leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j -
        rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j +
        bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j) ∂P)
      (Set.Ici (0 : ℝ)) t := by
  let g (s : ℝ≥0) : ℝ :=
    ∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
      rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j +
      bathExchange m ζ T (momCoord (φ s ω)) j) ∂P
  have hg_cont : Continuous g := continuous_integral_flux_sub_add_bath hW_cont hφ j
  let G (r : ℝ) : ℝ := g r.toNNReal
  have hG_cont : Continuous G := hg_cont.comp continuous_real_toNNReal
  let F (r : ℝ) : ℝ :=
    (∫ ω, siteEnergy m M lam κ (posCoord (φ 0 ω)) (momCoord (φ 0 ω)) j ∂P) +
      ∫ x in (0 : ℝ)..r, G x
  have hF_deriv (r : ℝ) : HasDerivAt F (G r) r := by
    simpa only [F, zero_add] using (intervalIntegral.integral_hasDerivAt_right
      (hG_cont.intervalIntegrable 0 r) (hG_cont.stronglyMeasurableAtFilter volume (𝓝 r))
      hG_cont.continuousAt).const_add _
  have hF_eq : ∀ r ∈ Set.Ici (0 : ℝ),
      (∫ ω, siteEnergy m M lam κ (posCoord (φ r.toNNReal ω)) (momCoord (φ r.toNNReal ω)) j ∂P) =
        F r := fun r (hr : 0 ≤ r) ↦ by
    have hbal := integral_siteEnergy_sub_eq hW_cont hW_orth hm h_nonneg hlam hφ j r.toNNReal
    have hint : ∫ s in Set.Ioc 0 r.toNNReal, g s ∂nnvolume = ∫ x in (0 : ℝ)..r, G x := by
      have hrew : (fun s : ℝ≥0 ↦ g s) = fun s : ℝ≥0 ↦ G (s : ℝ) := by
        ext s; simp only [G, Real.toNNReal_coe]
      rw [hrew, setIntegral_Ioc_coe_nnvolume G r.toNNReal, Real.coe_toNNReal r hr]
    dsimp only [F, g] at hbal hint ⊢
    linarith
  exact (hF_deriv t).hasDerivWithinAt.congr hF_eq (hF_eq t ht)

/-- **Itô local energy balance (derivative form on `(0, ∞)`)**. -/
theorem hasDerivAt_integral_siteEnergy
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hm : ∀ j : Fin N, m j ≠ 0) (h_nonneg : ∀ j : Fin N, 0 ≤ 2 * m j * ζ j * T j)
    (hlam : ∀ j l : Fin N, lam j l = lam l j)
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun r : ℝ ↦
        ∫ ω, siteEnergy m M lam κ (posCoord (φ r.toNNReal ω)) (momCoord (φ r.toNNReal ω)) j ∂P)
      (∫ ω, (leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j -
        rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j +
        bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j) ∂P)
      t :=
  (hasDerivWithinAt_integral_siteEnergy hW_cont hW_orth hm h_nonneg hlam hφ j ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- **Total Hamiltonian energy balance**:
`E[H(t)] - E[H(0)] = ∫_0^t ∑ j, E[R_j(s)] ds`. -/
theorem integral_hamiltonian_sub_eq
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hm : ∀ j : Fin N, m j ≠ 0) (h_nonneg : ∀ j : Fin N, 0 ≤ 2 * m j * ζ j * T j)
    (hlam : ∀ j l : Fin N, lam j l = lam l j)
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ) (t : ℝ≥0) :
    (∫ ω, hamiltonian m M lam κ (posCoord (φ t ω)) (momCoord (φ t ω)) ∂P) -
        (∫ ω, hamiltonian m M lam κ (posCoord (φ 0 ω)) (momCoord (φ 0 ω)) ∂P) =
      ∫ s in Set.Ioc 0 t,
        (∑ j : Fin N, ∫ ω, bathExchange m ζ T (momCoord (φ s ω)) j ∂P) ∂nnvolume := by
  have hsum (u : ℝ≥0) :
      (fun ω ↦ hamiltonian m M lam κ (posCoord (φ u ω)) (momCoord (φ u ω))) =
        fun ω ↦ ∑ j : Fin N, siteEnergy m M lam κ (posCoord (φ u ω)) (momCoord (φ u ω)) j := by
    ext ω; exact (sum_siteEnergy_eq_hamiltonian m M lam κ _ _).symm
  rw [hsum t, hsum 0,
    integral_finsetSum Finset.univ (fun j _ ↦ integrable_siteEnergy hφ j t),
    integral_finsetSum Finset.univ (fun j _ ↦ integrable_siteEnergy hφ j 0),
    ← Finset.sum_sub_distrib]
  simp_rw [integral_siteEnergy_sub_eq hW_cont hW_orth hm h_nonneg hlam hφ]
  have hint_j (j : Fin N) : Integrable (fun s : ℝ≥0 ↦
      ∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j +
        bathExchange m ζ T (momCoord (φ s ω)) j) ∂P) (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ((continuous_integral_flux_sub_add_bath hW_cont hφ j).continuousOn.integrableOn_Icc
      ).mono_set Set.Ioc_subset_Icc_self
  simp_rw [← timeMeasure_eq_nnvolume_restrict]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j, timeMeasure_eq_nnvolume_restrict]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hsplit (j : Fin N) :
      ∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j +
        bathExchange m ζ T (momCoord (φ s ω)) j) ∂P =
      (∫ ω, (leftHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j -
        rightHeatFlux m lam κ (posCoord (φ s ω)) (momCoord (φ s ω)) j) ∂P) +
      (∫ ω, bathExchange m ζ T (momCoord (φ s ω)) j ∂P) :=
    integral_add ((integrable_leftHeatFlux hφ j s).sub (integrable_rightHeatFlux hφ j s))
      (integrable_bathExchange hφ j s)
  simp_rw [hsplit, Finset.sum_add_distrib, sum_integral_flux_sub_eq_zero hφ s, zero_add]

/-- **NESS single-site heat-flux conservation**: at any stationary site-energy point
`d/dr E[H_j(r)]|_{r=t} = 0` (`t > 0`) satisfying bath self-consistency `E[R_j(t)] = 0`,
incoming and outgoing heat fluxes balance: `E[F_{→ j}(t)] = E[F_{j →}(t)]`. -/
theorem ness_flux_conservation
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hm : ∀ j : Fin N, m j ≠ 0) (h_nonneg : ∀ j : Fin N, 0 ≤ 2 * m j * ζ j * T j)
    (hlam : ∀ j l : Fin N, lam j l = lam l j)
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    (j : Fin N) {t : ℝ} (ht : 0 < t)
    (hstat : HasDerivAt
      (fun r : ℝ ↦
        ∫ ω, siteEnergy m M lam κ (posCoord (φ r.toNNReal ω)) (momCoord (φ r.toNNReal ω)) j ∂P)
      0 t)
    (hbath : ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j ∂P = 0) :
    ∫ ω, leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j ∂P =
      ∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
        (momCoord (φ t.toNNReal ω)) j ∂P := by
  have heq :=
    (hasDerivAt_integral_siteEnergy hW_cont hW_orth hm h_nonneg hlam hφ j ht).unique hstat
  rw [integral_flux_sub_add_bath_eq hφ j t.toNNReal, hbath, add_zero, sub_eq_zero] at heq
  exact heq

/-- **NESS inner-site flux conservation** for all interior sites
(`0 < j.1` and `j.1 + 1 < N`). -/
theorem ness_flux_conservation_inner
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hm : ∀ j : Fin N, m j ≠ 0) (h_nonneg : ∀ j : Fin N, 0 ≤ 2 * m j * ζ j * T j)
    (hlam : ∀ j l : Fin N, lam j l = lam l j)
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    {t : ℝ} (ht : 0 < t)
    (hstat : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N → HasDerivAt
      (fun r : ℝ ↦
        ∫ ω, siteEnergy m M lam κ (posCoord (φ r.toNNReal ω)) (momCoord (φ r.toNNReal ω)) j ∂P)
      0 t)
    (hbath : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j ∂P = 0) :
    ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∫ ω, leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j ∂P =
        ∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
          (momCoord (φ t.toNNReal ω)) j ∂P :=
  fun j hj0 hjN ↦ ness_flux_conservation hW_cont hW_orth hm h_nonneg hlam hφ j ht
    (hstat j hj0 hjN) (hbath j hj0 hjN)

/-- **NESS boundary-to-boundary flux equality**: for a chain of length `2 ≤ N` under
stationary site energies and inner bath self-consistency (`E[R_j] = 0` for `0 < j.1 < N - 1`),
the left-boundary outgoing flux, left-boundary bath injection, negated right-boundary bath
injection, and right-boundary incoming flux are all equal. -/
theorem ness_boundary_flux_eq
    (hN : 2 ≤ N)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (hm : ∀ j : Fin N, m j ≠ 0) (h_nonneg : ∀ j : Fin N, 0 ≤ 2 * m j * ζ j * T j)
    (hlam : ∀ j l : Fin N, lam j l = lam l j)
    (hφ : IsRotorLangevinSolution ℱ W P hW m M ζ T lam κ φ₀ φ)
    {t : ℝ} (ht : 0 < t)
    (hstat : ∀ j : Fin N, HasDerivAt
      (fun r : ℝ ↦
        ∫ ω, siteEnergy m M lam κ (posCoord (φ r.toNNReal ω)) (momCoord (φ r.toNNReal ω)) j ∂P)
      0 t)
    (hbath : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j ∂P = 0) :
    let jL : Fin N := ⟨0, by omega⟩
    let jR : Fin N := ⟨N - 1, by omega⟩
    (∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) jL ∂P =
        ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jL ∂P) ∧
      (∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jL ∂P =
        -∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jR ∂P) ∧
      (∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) jL ∂P =
        ∫ ω, leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
          (momCoord (φ t.toNNReal ω)) jR ∂P) := by
  intro jL jR
  have hL0 (q p : Fin N → ℝ) : leftHeatFlux m lam κ q p jL = 0 := by
    simp only [leftHeatFlux_apply, jL]
    have hem : Finset.univ.filter (· < (⟨0, by omega⟩ : Fin N)) = ∅ := by
      ext l; simp [Fin.lt_def]
    rw [hem, Finset.sum_empty, mul_zero]
  have hR0 (q p : Fin N → ℝ) : rightHeatFlux m lam κ q p jR = 0 := by
    simp only [rightHeatFlux_apply, jR]
    have hem : Finset.univ.filter ((⟨N - 1, by omega⟩ : Fin N) < ·) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Finset.notMem_empty, iff_false, not_lt]; omega
    rw [hem, Finset.sum_empty, mul_zero]
  have heq_j (j : Fin N) :
      (∫ ω, leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j ∂P) -
        (∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
          (momCoord (φ t.toNNReal ω)) j ∂P) +
        (∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j ∂P) = 0 := by
    have hd := (hasDerivAt_integral_siteEnergy hW_cont hW_orth hm h_nonneg hlam hφ j ht).unique
      (hstat j)
    rwa [integral_flux_sub_add_bath_eq hφ j t.toNNReal] at hd
  have heqL :
      ∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) jL ∂P =
        ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jL ∂P := by
    have h0 := heq_j jL
    simp_rw [hL0] at h0
    rw [integral_zero, zero_sub] at h0
    linarith
  have heqR :
      ∫ ω, leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) jR ∂P =
        -∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jR ∂P := by
    have h0 := heq_j jR
    simp_rw [hR0] at h0
    rw [integral_zero, sub_zero] at h0
    linarith
  have hsum_bath : ∑ j : Fin N, ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j ∂P = 0 := by
    have hsum0 := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ heq_j j
    have hflux0 : ∑ j : Fin N,
        ((∫ ω, leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
            (momCoord (φ t.toNNReal ω)) j ∂P) -
          (∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
            (momCoord (φ t.toNNReal ω)) j ∂P)) = 0 := by
      have hsub (j : Fin N) :
          (∫ ω, leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
              (momCoord (φ t.toNNReal ω)) j ∂P) -
            (∫ ω, rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
              (momCoord (φ t.toNNReal ω)) j ∂P) =
          ∫ ω, (leftHeatFlux m lam κ (posCoord (φ t.toNNReal ω)) (momCoord (φ t.toNNReal ω)) j -
            rightHeatFlux m lam κ (posCoord (φ t.toNNReal ω))
              (momCoord (φ t.toNNReal ω)) j) ∂P :=
        (integral_sub (integrable_leftHeatFlux hφ j t.toNNReal)
          (integrable_rightHeatFlux hφ j t.toNNReal)).symm
      simp_rw [hsub]
      exact sum_integral_flux_sub_eq_zero hφ t.toNNReal
    rw [Finset.sum_add_distrib, hflux0, zero_add] at hsum0
    exact hsum0
  have hneLR : jL ≠ jR := by
    intro h; have hval := congrArg Fin.val h; dsimp only [jL, jR] at hval; omega
  have hsum_two : ∑ j : Fin N, ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) j ∂P =
      (∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jL ∂P) +
        (∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jR ∂P) := by
    rw [Finset.sum_eq_add jL jR hneLR]
    · rintro k - ⟨hkL, hkR⟩
      exact hbath k (Nat.pos_of_ne_zero fun h0 ↦ hkL (Fin.ext (by dsimp [jL]; exact h0)))
        (Nat.lt_of_le_of_ne (by omega) fun hN1 ↦ hkR (Fin.ext (by dsimp [jR]; omega)))
    · intro h; exact absurd (Finset.mem_univ jL) h
    · intro h; exact absurd (Finset.mem_univ jR) h
  have hLR : ∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jL ∂P =
      -∫ ω, bathExchange m ζ T (momCoord (φ t.toNNReal ω)) jR ∂P := by
    linarith [hsum_bath, hsum_two]
  exact ⟨heqL, hLR, by linarith⟩

end EnergyBalance

end

end Papers.arxiv_2309_03328
