module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import PaperLib.Analysis.PDE.PeriodicStokesEigen
public import PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzRates
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Canonical Spaces, Neural Network Class, and Encoders for `arXiv:2306.10685`

This module defines the foundational Hilbert spaces, feedforward ReLU network class,
encoders/decoders, assumptions, and projection/empirical error functionals for Dixi Wang and
Cheng Yu, *"Learning operators for identifying weak solutions to the Navier-Stokes equations"*
(`arXiv:2306.10685`).

## Main declarations

* `Papers.«arxiv-2306.10685».H`, `V`, `timeMeasure`, `Y`: periodic divergence-free zero-mean
  spaces $H$, $V$ on $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$ and $Y = L^2(0, T; V)$,
  together with `instSeparableSpaceY`, `not_finiteDimensional_Y`, and the orthonormal Hilbert
  basis `yBasis` indexed by `ℕ`.
* `Papers.«arxiv-2306.10685».FNNClass`: ReLU feedforward neural network class on $[-M, M]^n$
  bridged to `NeuralNetwork.ANN`.
* `Papers.«arxiv-2306.10685».encoderH`, `decoderH`, `projH`, `encoderY`, `decoderY`, `projY`,
  `encoderYLiteral`, `decoderYLiteral`, and Lemma 2.3 (`lipschitzWith_encoderH`,
  `lipschitzWith_decoderH`, `lipschitzWith_encoderY`, `lipschitzWith_decoderY`).
* `Papers.«arxiv-2306.10685».SatisfiesEnergyBound` (Assumption 2.4), `IsLowDimInit`
  (Assumption 2.5), `projErrH`, `empProjErrH`, `projErrY`, `empProjErrY`, `psiReduced`,
  `psiApprox`, `psiNN`, and `radialBallProj`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Canonical Hilbert Spaces `H`, `V`, `Y = L²(0, T; V)` and Bases -/

section SpacesAndBases

/-- Positivity fact for the $2\pi$ periodic torus length `L = 2 * π`, scoped to this paper. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- Solenoidal zero-mean $L^2(\mathbb{T}^d; \mathbb{R}^d)$ space $H$ with period $2\pi$. -/
abbrev H (d : ℕ) : Type := UnitAddTorus.PeriodicSolenoidalL2 d (2 * Real.pi)

/-- Solenoidal zero-mean $H^1(\mathbb{T}^d; \mathbb{R}^d)$ space $V$ with homogeneous gradient
norm and period $2\pi$. -/
abbrev V (d : ℕ) : Type := UnitAddTorus.PeriodicSolenoidalH1 d (2 * Real.pi)

/-- Lebesgue measure restricted to $(0, T]$ for the Bochner solution space $L^2(0, T; V)$. -/
def timeMeasure (T : ℝ) : Measure ℝ := Measure.restrict volume (Set.Ioc 0 T)

/-- Definitional unfolding of `timeMeasure`. -/
theorem timeMeasure_def (T : ℝ) :
    timeMeasure T = Measure.restrict volume (Set.Ioc 0 T) := by rfl

/-- `timeMeasure T` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureTimeMeasure (T : ℝ) : IsFiniteMeasure (timeMeasure T) := by
  rw [timeMeasure_def]; infer_instance

/-- Solution output Hilbert space $Y = L^2(0, T; V)$. -/
abbrev Y (d : ℕ) (T : ℝ) : Type := Lp (V d) 2 (timeMeasure T)

/-- `Y d T` is separable for every spatial dimension `d` and horizon `T`. -/
instance instSeparableSpaceY (d : ℕ) (T : ℝ) : TopologicalSpace.SeparableSpace (Y d T) := by
  have _ : TopologicalSpace.SeparableSpace (V d) :=
    UnitAddTorus.instSeparableSpacePeriodicSolenoidalH1 d (2 * Real.pi)
  have _ : SecondCountableTopology (V d) := inferInstance
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : IsSeparable (timeMeasure T) := by
    rw [timeMeasure_def]; infer_instance
  have _ : SecondCountableTopology (Y d T) := inferInstance
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- `Y d T` is infinite-dimensional whenever `2 ≤ d` and `0 < T`. -/
theorem not_finiteDimensional_Y (d : ℕ) (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) :
    ¬ FiniteDimensional ℝ (Y d T) := by
  intro _
  let N : ℕ := Module.finrank ℝ (Y d T) + 1
  let e₀ : V d := UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hnorm := UnitAddTorus.norm_sq_stokesEigenbasisH1 d hd (2 * Real.pi) 0
    have hpos := UnitAddTorus.stokesEigenvalue_pos d hd (by positivity : (2 * Real.pi) ≠ 0) 0
    rw [show UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0 = e₀ from rfl, h0, norm_zero,
      zero_pow (by norm_num)] at hnorm
    linarith
  let I : ℕ → Set ℝ := fun n ↦ Set.Ioc (T / (2 : ℝ) ^ (n + 1)) (T / (2 : ℝ) ^ n)
  have hI_meas (n : ℕ) : MeasurableSet (I n) := measurableSet_Ioc
  have hI_lt (n : ℕ) : timeMeasure T (I n) < ∞ := measure_lt_top (timeMeasure T) (I n)
  have hI_sub (n : ℕ) : I n ⊆ Set.Ioc 0 T := fun t ht ↦ by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact ⟨lt_trans (div_pos hT (by positivity)) ht.1, ht.2.trans (div_le_self hT.le hge1)⟩
  have hI_disj : Pairwise fun m n : ℕ ↦ Disjoint (I m) (I n) := by
    intro m n hmn
    have hstep {a b : ℕ} (hab : a < b) : Disjoint (I a) (I b) :=
      Set.disjoint_left.2 fun t ha hb ↦ by
        have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hle := div_le_div_of_nonneg_left hT.le (by positivity) hpow
        linarith [ha.1, hb.2]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hstep hlt
    · exact absurd rfl hmn
    · exact (hstep hgt).symm
  let c (n : ℕ) : ℝ := ‖e₀‖⁻¹ * (Real.sqrt ((timeMeasure T).real (I n)))⁻¹
  have hvol_pos (n : ℕ) : 0 < (timeMeasure T).real (I n) := by
    have hlen : T / (2 : ℝ) ^ (n + 1) < T / (2 : ℝ) ^ n := by
      have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      exact div_lt_div_of_pos_left hT (by positivity) h2
    have heq : (timeMeasure T) (I n) = volume (I n) := by
      rw [timeMeasure_def, Measure.restrict_apply (hI_meas n),
        Set.inter_eq_left.2 (hI_sub n)]
    rw [Measure.real_def, heq, Real.volume_Ioc]
    have hsub : 0 < T / (2 : ℝ) ^ n - T / (2 : ℝ) ^ (n + 1) := sub_pos.2 hlen
    rwa [ENNReal.toReal_ofReal hsub.le]
  let f : Fin N → Y d T := fun k ↦
    indicatorConstLp 2 (hI_meas k.1) (hI_lt k.1).ne (c k.1 • e₀)
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro j k
    change ⟪indicatorConstLp 2 (hI_meas j.1) (hI_lt j.1).ne (c j.1 • e₀),
      indicatorConstLp 2 (hI_meas k.1) (hI_lt k.1).ne (c k.1 • e₀)⟫_ℝ = _
    rw [L2.inner_indicatorConstLp_indicatorConstLp (hI_meas j.1) (hI_meas k.1)
      (hI_lt j.1).ne (hI_lt k.1).ne]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Set.inter_self, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, smul_eq_mul]
      have hvp := hvol_pos j.1
      have hno : ‖e₀‖ ≠ 0 := norm_ne_zero_iff.2 he₀_ne
      have hsq : Real.sqrt ((timeMeasure T).real (I j.1)) ≠ 0 := (Real.sqrt_pos.2 hvp).ne'
      calc (timeMeasure T).real (I j.1) * (c j.1 * (c j.1 * ‖e₀‖ ^ 2))
          = (‖e₀‖⁻¹ ^ 2 * ‖e₀‖ ^ 2) *
              ((Real.sqrt ((timeMeasure T).real (I j.1)))⁻¹ ^ 2 *
                (timeMeasure T).real (I j.1)) := by dsimp [c]; ring
        _ = 1 := by
              rw [inv_pow, inv_pow, Real.sq_sqrt hvp.le]
              field_simp [hno, hvp.ne']
    · have hdj : I j.1 ∩ I k.1 = ∅ :=
        (hI_disj (fun h ↦ hjk (Fin.ext h))).inter_eq
      simp [hjk, hdj]
  have hcard := horth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Canonical orthonormal Hilbert basis of `Y d T = L^2(0, T; V)` indexed by `ℕ`, obtained for
`2 ≤ d` and `0 < T` from separability and infinite dimensionality of `Y d T`. -/
def yBasis (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) : HilbertBasis ℕ ℝ (Y d T) :=
  Classical.choice (ContinuousLinearMap.exists_hilbertBasis_nat_of_separable_infinite
    (not_finiteDimensional_Y d hd hT))

end SpacesAndBases

/-! ### 2. ReLU Network Class and Hilbert-Basis Encoders/Decoders (Section 2.2–2.3) -/

section LearningFramework

/-- Feedforward ReLU neural network class $\mathcal{F}_{NN}(n, n', L, r, M)$ (`lop83.tex:633`)
of maps `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n')` whose restriction to `[-M, M]^n`
equals coordinate-wise `NeuralNetwork.ANN` realizations with depth `≤ L` and parameters `≤ r`. -/
def FNNClass (n n' L r : ℕ) (M : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n')) :=
  { Γ | ∃ Φ : Fin n' → NeuralNetwork.ANN,
    ∃ (hin : ∀ j, (Φ j).inDim = n) (hout : ∀ j, (Φ j).outDim = 1),
      (∀ j, (Φ j).HasPosDims) ∧
      (∀ j, (Φ j).length ≤ L) ∧
      (∀ j, (Φ j).paramCount ≤ r) ∧
      ∀ x ∈ NeuralNetwork.closedEuclidBox n M,
        Γ x = WithLp.toLp 2 fun j ↦
          (Φ j).realizeAt NeuralNetwork.relu (hin j) (hout j) x.ofLp 0 }

/-- Membership characterization for `FNNClass`. -/
theorem mem_fnnClass_iff {n n' L r : ℕ} {M : ℝ}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n')} :
    Γ ∈ FNNClass n n' L r M ↔
      ∃ Φ : Fin n' → NeuralNetwork.ANN,
      ∃ (hin : ∀ j, (Φ j).inDim = n) (hout : ∀ j, (Φ j).outDim = 1),
        (∀ j, (Φ j).HasPosDims) ∧
        (∀ j, (Φ j).length ≤ L) ∧
        (∀ j, (Φ j).paramCount ≤ r) ∧
        ∀ x ∈ NeuralNetwork.closedEuclidBox n M,
          Γ x = WithLp.toLp 2 fun j ↦
            (Φ j).realizeAt NeuralNetwork.relu (hin j) (hout j) x.ofLp 0 := by
  rfl

/-- Input encoder $\mathcal{E}^{d_H} : H \to \mathbb{R}^{d_H}$ (`lop83.tex:654`) projecting onto the
first $d_H$ Stokes eigenmodes. -/
def encoderH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) : EuclideanSpace ℝ (Fin dH) :=
  WithLp.toLp 2 fun i ↦ ⟪x, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1⟫_ℝ

/-- Coordinate formula for `encoderH`. -/
@[simp, grind =]
theorem encoderH_apply (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) (i : Fin dH) :
    encoderH d hd dH x i = ⟪x, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1⟫_ℝ := by rfl

/-- Input decoder $\mathcal{D}^{d_H} : \mathbb{R}^{d_H} \to H$ (`lop83.tex:660`). -/
def decoderH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (a : EuclideanSpace ℝ (Fin dH)) : H d :=
  ∑ i : Fin dH, a i • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1

/-- Definitional unfolding of `decoderH`. -/
theorem decoderH_def (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (a : EuclideanSpace ℝ (Fin dH)) :
    decoderH d hd dH a =
      ∑ i : Fin dH, a i • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1 := by rfl

/-- Input projection $\Pi_{d_H} = \mathcal{D}^{d_H} \circ \mathcal{E}^{d_H}$ (`lop83.tex:662`). -/
def projH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) : H d :=
  decoderH d hd dH (encoderH d hd dH x)

/-- Definitional unfolding of `projH`. -/
theorem projH_def (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) :
    projH d hd dH x = decoderH d hd dH (encoderH d hd dH x) := by rfl

/-- `projH` coincides with `UnitAddTorus.galerkinProj d hd (2 * Real.pi) dH`. -/
theorem projH_eq_galerkinProj (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) :
    projH d hd dH x = UnitAddTorus.galerkinProj d hd (2 * Real.pi) dH x := by
  rw [projH_def, decoderH_def, UnitAddTorus.galerkinProj_apply]
  have hsum : (∑ i : Fin dH, (encoderH d hd dH x).ofLp i •
      UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1) =
    ∑ i : Fin dH, ⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1, x⟫_ℝ •
      UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [encoderH_apply, real_inner_comm]
  rw [hsum]
  exact Fin.sum_univ_eq_sum_range
    (fun n ↦ ⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) n, x⟫_ℝ •
      UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) n) dH

/-- Left-inverse property $\mathcal{E}^{d_H} \circ \mathcal{D}^{d_H} = \mathrm{Id}$
(`lop83.tex:664`). -/
@[simp]
theorem encoderH_decoderH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (a : EuclideanSpace ℝ (Fin dH)) :
    encoderH d hd dH (decoderH d hd dH a) = a := by
  ext i
  rw [encoderH_apply, decoderH_def, sum_inner]
  have horth := (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal
  have hterm (j : Fin dH) :
      ⟪a j • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) j.1,
          UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1⟫_ℝ =
        if j = i then a i else 0 := by
    rw [inner_smul_left, (orthonormal_iff_ite.1 horth) j.1 i.1]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Output encoder $\mathcal{P}^{d_Y} : Y \to \mathbb{R}^{d_Y}$ (`lop83.tex:671` repaired on
the orthonormal Hilbert basis `yBasis` of `Y`). -/
def encoderY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (y : Y d T) :
    EuclideanSpace ℝ (Fin dY) :=
  WithLp.toLp 2 fun i ↦ ⟪y, yBasis d hd T hT i.1⟫_ℝ

/-- Coordinate formula for `encoderY`. -/
@[simp, grind =]
theorem encoderY_apply (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (y : Y d T)
    (i : Fin dY) : encoderY d hd T hT dY y i = ⟪y, yBasis d hd T hT i.1⟫_ℝ := by rfl

/-- Output decoder $\mathcal{R}^{d_Y} : \mathbb{R}^{d_Y} \to Y$ (`lop83.tex:672` repaired on
`yBasis`). -/
def decoderY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ)
    (b : EuclideanSpace ℝ (Fin dY)) : Y d T :=
  ∑ i : Fin dY, b i • yBasis d hd T hT i.1

/-- Definitional unfolding of `decoderY`. -/
theorem decoderY_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ)
    (b : EuclideanSpace ℝ (Fin dY)) :
    decoderY d hd T hT dY b = ∑ i : Fin dY, b i • yBasis d hd T hT i.1 := by rfl

/-- Output projection $\Pi_{d_Y} = \mathcal{R}^{d_Y} \circ \mathcal{P}^{d_Y}$. -/
def projY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (y : Y d T) : Y d T :=
  decoderY d hd T hT dY (encoderY d hd T hT dY y)

/-- Definitional unfolding of `projY`. -/
theorem projY_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (y : Y d T) :
    projY d hd T hT dY y = decoderY d hd T hT dY (encoderY d hd T hT dY y) := by rfl

/-- Left-inverse property $\mathcal{P}^{d_Y} \circ \mathcal{R}^{d_Y} = \mathrm{Id}$
(`lop83.tex:677`). -/
@[simp]
theorem encoderY_decoderY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ)
    (b : EuclideanSpace ℝ (Fin dY)) :
    encoderY d hd T hT dY (decoderY d hd T hT dY b) = b := by
  ext i
  rw [encoderY_apply, decoderY_def, sum_inner]
  have horth := (yBasis d hd T hT).orthonormal
  have hterm (j : Fin dY) :
      ⟪b j • yBasis d hd T hT j.1, yBasis d hd T hT i.1⟫_ℝ = if j = i then b i else 0 := by
    rw [inner_smul_left, (orthonormal_iff_ite.1 horth) j.1 i.1]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Embed a spatial vector `v : V d` as a constant-in-time element of `Y d T`. -/
def constTimeY (d : ℕ) (T : ℝ) (v : V d) : Y d T :=
  indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) T))
    (measure_lt_top (timeMeasure T) (Set.Ioc 0 T)).ne v

/-- Definitional unfolding of `constTimeY`. -/
theorem constTimeY_def (d : ℕ) (T : ℝ) (v : V d) :
    constTimeY d T v =
      indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) T))
        (measure_lt_top (timeMeasure T) (Set.Ioc 0 T)).ne v := by rfl

/-- Literal output encoder `lop83.tex:671` using constant-in-time spatial Stokes eigenfunctions. -/
def encoderYLiteral (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (dY : ℕ) (y : Y d T) :
    EuclideanSpace ℝ (Fin dY) :=
  WithLp.toLp 2 fun i ↦
    ⟪y, constTimeY d T (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1)⟫_ℝ

/-- Coordinate formula for `encoderYLiteral`. -/
@[simp]
theorem encoderYLiteral_apply (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (dY : ℕ) (y : Y d T) (i : Fin dY) :
    encoderYLiteral d hd T dY y i =
      ⟪y, constTimeY d T (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1)⟫_ℝ := by rfl

/-- Literal output decoder `lop83.tex:672` using constant-in-time spatial Stokes eigenfunctions. -/
def decoderYLiteral (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (dY : ℕ)
    (b : EuclideanSpace ℝ (Fin dY)) : Y d T :=
  ∑ i : Fin dY,
    b i • constTimeY d T (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1)

/-- Definitional unfolding of `decoderYLiteral`. -/
theorem decoderYLiteral_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (dY : ℕ)
    (b : EuclideanSpace ℝ (Fin dY)) :
    decoderYLiteral d hd T dY b =
      ∑ i : Fin dY,
        b i • constTimeY d T (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1) := by rfl

/-- Norm bound `‖encoderH d hd dH x‖ ≤ ‖x‖` by Bessel's inequality. -/
theorem norm_encoderH_le (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) :
    ‖encoderH d hd dH x‖ ≤ ‖x‖ := by
  have hsq : ‖encoderH d hd dH x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hparseval :=
      HilbertBasis.hasSum_norm_sq_inner (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)) x
    have hfun : (fun i : Fin dH ↦ ‖(encoderH d hd dH x) i‖ ^ 2) =
        fun i : Fin dH ↦ ‖⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1, x⟫_ℝ‖ ^ 2 := by
      funext i; rw [encoderH_apply, real_inner_comm]
    have hsum : (∑ i : Fin dH, ‖(encoderH d hd dH x).ofLp i‖ ^ 2) =
        ∑ i ∈ Finset.range dH,
          ‖⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i, x⟫_ℝ‖ ^ 2 := by
      rw [show (∑ i : Fin dH, ‖(encoderH d hd dH x).ofLp i‖ ^ 2) =
        ∑ i : Fin dH, ‖⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1, x⟫_ℝ‖ ^ 2 from
        congrArg Finset.univ.sum hfun]
      exact Fin.sum_univ_eq_sum_range
        (fun i ↦ ‖⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i, x⟫_ℝ‖ ^ 2) dH
    rw [hsum, ← hparseval.tsum_eq]
    exact hparseval.summable.sum_le_tsum (Finset.range dH) fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (encoderH d hd dH x), norm_nonneg x]

/-- Lemma 2.3 (part 1): `encoderH` is 1-Lipschitz (`lop83.tex:683`). -/
theorem lipschitzWith_encoderH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) :
    LipschitzWith 1 (encoderH d hd dH) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hlin : encoderH d hd dH x - encoderH d hd dH y = encoderH d hd dH (x - y) := by
    ext i; simp [encoderH_apply, inner_sub_left]
  rw [hlin]
  exact norm_encoderH_le d hd dH (x - y)

/-- `decoderH` is an isometry: `‖decoderH d hd dH a‖ = ‖a‖`. -/
theorem norm_decoderH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (a : EuclideanSpace ℝ (Fin dH)) :
    ‖decoderH d hd dH a‖ = ‖a‖ := by
  have hsq : ‖decoderH d hd dH a‖ ^ 2 = ‖a‖ ^ 2 := by
    have horth := (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal
    have hlin : ∀ i j : Fin dH,
        ⟪a i • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1,
          a j • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) j.1⟫_ℝ =
          if i = j then a i ^ 2 else 0 := fun i j ↦ by
      rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.1 horth) i.1 j.1]
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp [hij, Fin.val_ne_of_ne hij]
    rw [decoderH_def, ← real_inner_self_eq_norm_sq, sum_inner, PiLp.norm_sq_eq_of_L2]
    simp_rw [inner_sum, hlin, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (decoderH d hd dH a), norm_nonneg a]

/-- Lemma 2.3 (part 2): `decoderH` is 1-Lipschitz (`lop83.tex:683`). -/
theorem lipschitzWith_decoderH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) :
    LipschitzWith 1 (decoderH d hd dH) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hlin : decoderH d hd dH a - decoderH d hd dH b = decoderH d hd dH (a - b) := by
    simp [decoderH_def, Finset.sum_sub_distrib, sub_smul]
  rw [hlin, norm_decoderH]

/-- Norm bound `‖encoderY d hd T hT dY y‖ ≤ ‖y‖` by Bessel's inequality. -/
theorem norm_encoderY_le (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (y : Y d T) :
    ‖encoderY d hd T hT dY y‖ ≤ ‖y‖ := by
  have hsq : ‖encoderY d hd T hT dY y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hparseval := HilbertBasis.hasSum_norm_sq_inner (yBasis d hd T hT) y
    have hfun : (fun i : Fin dY ↦ ‖(encoderY d hd T hT dY y) i‖ ^ 2) =
        fun i : Fin dY ↦ ‖⟪yBasis d hd T hT i.1, y⟫_ℝ‖ ^ 2 := by
      funext i; rw [encoderY_apply, real_inner_comm]
    have hsum : (∑ i : Fin dY, ‖(encoderY d hd T hT dY y).ofLp i‖ ^ 2) =
        ∑ i ∈ Finset.range dY, ‖⟪yBasis d hd T hT i, y⟫_ℝ‖ ^ 2 := by
      rw [show (∑ i : Fin dY, ‖(encoderY d hd T hT dY y).ofLp i‖ ^ 2) =
        ∑ i : Fin dY, ‖⟪yBasis d hd T hT i.1, y⟫_ℝ‖ ^ 2 from congrArg Finset.univ.sum hfun]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ ‖⟪yBasis d hd T hT i, y⟫_ℝ‖ ^ 2) dY
    rw [hsum, ← hparseval.tsum_eq]
    exact hparseval.summable.sum_le_tsum (Finset.range dY) fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (encoderY d hd T hT dY y), norm_nonneg y]

/-- Lemma 2.3 (part 3): `encoderY` is 1-Lipschitz (`lop83.tex:683`). -/
theorem lipschitzWith_encoderY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) :
    LipschitzWith 1 (encoderY d hd T hT dY) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hlin : encoderY d hd T hT dY x - encoderY d hd T hT dY y =
      encoderY d hd T hT dY (x - y) := by
    ext i; simp [encoderY_apply, inner_sub_left]
  rw [hlin]
  exact norm_encoderY_le d hd T hT dY (x - y)

/-- `decoderY` is an isometry: `‖decoderY d hd T hT dY b‖ = ‖b‖`. -/
theorem norm_decoderY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ)
    (b : EuclideanSpace ℝ (Fin dY)) : ‖decoderY d hd T hT dY b‖ = ‖b‖ := by
  have hsq : ‖decoderY d hd T hT dY b‖ ^ 2 = ‖b‖ ^ 2 := by
    have horth := (yBasis d hd T hT).orthonormal
    have hlin : ∀ i j : Fin dY,
        ⟪b i • yBasis d hd T hT i.1, b j • yBasis d hd T hT j.1⟫_ℝ =
          if i = j then b i ^ 2 else 0 := fun i j ↦ by
      rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.1 horth) i.1 j.1]
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp [hij, Fin.val_ne_of_ne hij]
    rw [decoderY_def, ← real_inner_self_eq_norm_sq, sum_inner, PiLp.norm_sq_eq_of_L2]
    simp_rw [inner_sum, hlin, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (decoderY d hd T hT dY b), norm_nonneg b]

/-- Lemma 2.3 (part 4): `decoderY` is 1-Lipschitz (`lop83.tex:683`). -/
theorem lipschitzWith_decoderY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) :
    LipschitzWith 1 (decoderY d hd T hT dY) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hlin : decoderY d hd T hT dY a - decoderY d hd T hT dY b =
      decoderY d hd T hT dY (a - b) := by
    simp [decoderY_def, Finset.sum_sub_distrib, sub_smul]
  rw [hlin, norm_decoderY]

/-- `encoderH` maps `B_R(H)` into `[-R, R]^{d_H}` (`NeuralNetwork.closedEuclidBox dH R`). -/
theorem mem_closedEuclidBox_encoderH {d : ℕ} (hd : 2 ≤ d) (dH : ℕ) {R : ℝ} {x : H d}
    (hx : ‖x‖ ≤ R) : encoderH d hd dH x ∈ NeuralNetwork.closedEuclidBox dH R := by
  rw [NeuralNetwork.mem_closedEuclidBox_iff]
  intro i
  have h1 : |encoderH d hd dH x i| ≤ ‖encoderH d hd dH x‖ :=
    PiLp.norm_apply_le (encoderH d hd dH x) i
  have h2 := h1.trans ((norm_encoderH_le d hd dH x).trans hx)
  exact abs_le.1 h2

/-- `encoderH x` lies in the Euclidean closed ball `closedBall 0 R` when `‖x‖ ≤ R`. -/
theorem encoderH_mem_closedBall {d : ℕ} (hd : 2 ≤ d) (dH : ℕ) {R : ℝ} {x : H d}
    (hx : ‖x‖ ≤ R) :
    encoderH d hd dH x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dH)) R := by
  rw [mem_closedBall, dist_zero_right]
  exact (norm_encoderH_le d hd dH x).trans hx

/-- Projection contraction `‖projH d hd dH x‖ ≤ ‖x‖`. -/
theorem norm_projH_le (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) :
    ‖projH d hd dH x‖ ≤ ‖x‖ := by
  rw [projH_eq_galerkinProj]
  exact UnitAddTorus.norm_galerkinProj_le d hd (2 * Real.pi) dH x

/-- Orthogonal projection residual norm on `H`: `‖x - projH d hd dH x‖ ≤ ‖x‖`. -/
theorem norm_sub_projH_le (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) (x : H d) :
    ‖x - projH d hd dH x‖ ≤ ‖x‖ := by
  have hsq : ‖x - projH d hd dH x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have horth := (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal
    have hsub (i : Fin dH) :
        ∑ j : Fin dH,
          ⟪x, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) j.1⟫_ℝ *
            ⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1,
              UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) j.1⟫_ℝ =
          ⟪x, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1⟫_ℝ := by
      have hterm (j : Fin dH) :
          ⟪x, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) j.1⟫_ℝ *
            ⟪UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1,
              UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) j.1⟫_ℝ =
            if j = i then
              ⟪x, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) i.1⟫_ℝ
            else 0 := by
        rw [(orthonormal_iff_ite.1 horth) i.1 j.1]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Fin.val_ne_of_ne (Ne.symm hij)]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hinn : ⟪x - projH d hd dH x, projH d hd dH x⟫_ℝ = 0 := by
      rw [inner_sub_left, projH_def, decoderH_def, inner_sum, sum_inner]
      simp_rw [inner_smul_right, inner_smul_left, conj_trivial, encoderH_apply, inner_sum,
        inner_smul_right, hsub]
      ring
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinn
    rw [sub_add_cancel] at hpyth
    linarith [sq_nonneg ‖projH d hd dH x‖]
  nlinarith [norm_nonneg (x - projH d hd dH x), norm_nonneg x]

/-- Orthogonal projection residual norm on `Y`: `‖y - projY d hd T hT dY y‖ ≤ ‖y‖`. -/
theorem norm_sub_projY_le (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (y : Y d T) :
    ‖y - projY d hd T hT dY y‖ ≤ ‖y‖ := by
  have hsq : ‖y - projY d hd T hT dY y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have horth := (yBasis d hd T hT).orthonormal
    have hsub (i : Fin dY) :
        ∑ j : Fin dY,
          ⟪y, yBasis d hd T hT j.1⟫_ℝ * ⟪yBasis d hd T hT i.1, yBasis d hd T hT j.1⟫_ℝ =
          ⟪y, yBasis d hd T hT i.1⟫_ℝ := by
      have hterm (j : Fin dY) :
          ⟪y, yBasis d hd T hT j.1⟫_ℝ * ⟪yBasis d hd T hT i.1, yBasis d hd T hT j.1⟫_ℝ =
            if j = i then ⟪y, yBasis d hd T hT i.1⟫_ℝ else 0 := by
        rw [(orthonormal_iff_ite.1 horth) i.1 j.1]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Fin.val_ne_of_ne (Ne.symm hij)]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hinn : ⟪y - projY d hd T hT dY y, projY d hd T hT dY y⟫_ℝ = 0 := by
      rw [inner_sub_left, projY_def, decoderY_def, inner_sum, sum_inner]
      simp_rw [inner_smul_right, inner_smul_left, conj_trivial, encoderY_apply, inner_sum,
        inner_smul_right, hsub]
      ring
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinn
    rw [sub_add_cancel] at hpyth
    linarith [sq_nonneg ‖projY d hd T hT dY y‖]
  nlinarith [norm_nonneg (y - projY d hd T hT dY y), norm_nonneg y]

/-- Strong convergence `projH d hd dH x → x` as `dH → ∞`. -/
theorem tendsto_projH (d : ℕ) (hd : 2 ≤ d) (x : H d) :
    Tendsto (fun dH ↦ projH d hd dH x) atTop (𝓝 x) := by
  simp_rw [projH_eq_galerkinProj]
  exact UnitAddTorus.tendsto_galerkinProj d hd (2 * Real.pi) x

/-- Strong convergence `projY d hd T hT dY y → y` as `dY → ∞`. -/
theorem tendsto_projY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (y : Y d T) :
    Tendsto (fun dY ↦ projY d hd T hT dY y) atTop (𝓝 y) := by
  have hrep := (yBasis d hd T hT).hasSum_repr y
  have heq : (fun dY ↦ projY d hd T hT dY y) =
      fun dY ↦ ∑ n ∈ Finset.range dY, (yBasis d hd T hT).repr y n • yBasis d hd T hT n := by
    funext dY
    rw [projY_def, decoderY_def]
    have hsum : (∑ i : Fin dY, (encoderY d hd T hT dY y).ofLp i • yBasis d hd T hT i.1) =
        ∑ i : Fin dY, (yBasis d hd T hT).repr y i.1 • yBasis d hd T hT i.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [encoderY_apply, real_inner_comm, ← HilbertBasis.repr_apply_apply]
    rw [hsum]
    exact Fin.sum_univ_eq_sum_range
      (fun n ↦ (yBasis d hd T hT).repr y n • yBasis d hd T hT n) dY
  rw [heq]
  exact hrep.tendsto_sum_nat

end LearningFramework

/-! ### 3. Assumptions, Projection Errors, Reduced Operators, and Radial Projection -/

section AssumptionsAndErrors

/-- Assumption 2.4 (`lop83.tex:726`): initial-data energy bound `‖u₀‖_H ≤ R`. -/
def SatisfiesEnergyBound (d : ℕ) (R : ℝ) (u₀ : H d) : Prop :=
  ‖u₀‖ ≤ R

/-- Definitional unfolding of `SatisfiesEnergyBound`. -/
theorem satisfiesEnergyBound_def (d : ℕ) (R : ℝ) (u₀ : H d) :
    SatisfiesEnergyBound d R u₀ ↔ ‖u₀‖ ≤ R := by rfl

/-- Assumption 2.5 (`lop83.tex:734`): low-dimensional initial data
`u₀ ∈ span{w₀, ..., w_{D-1}}`. -/
def IsLowDimInit (d : ℕ) (hd : 2 ≤ d) (D : ℕ) (u₀ : H d) : Prop :=
  u₀ ∈ UnitAddTorus.galerkinSubspace d hd (2 * Real.pi) D

/-- Definitional unfolding of `IsLowDimInit`. -/
theorem isLowDimInit_def (d : ℕ) (hd : 2 ≤ d) (D : ℕ) (u₀ : H d) :
    IsLowDimInit d hd D u₀ ↔
      u₀ ∈ UnitAddTorus.galerkinSubspace d hd (2 * Real.pi) D := by rfl

/-- Characterization `IsLowDimInit d hd D u₀ ↔ projH d hd D u₀ = u₀`. -/
theorem isLowDimInit_iff_projH_eq (d : ℕ) (hd : 2 ≤ d) (D : ℕ) (u₀ : H d) :
    IsLowDimInit d hd D u₀ ↔ projH d hd D u₀ = u₀ := by
  rw [isLowDimInit_def, projH_eq_galerkinProj,
    UnitAddTorus.galerkinProj_eq_starProjection,
    Submodule.starProjection_eq_self_iff]

/-- Population projection error `Pr = 𝔼_{x ~ P} ‖x - Π_{d_H} x‖_H²` (`lop83.tex:1041`). -/
def projErrH (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) [MeasurableSpace (H d)] (P : Measure (H d)) : ℝ :=
  ∫ x, ‖x - projH d hd dH x‖ ^ 2 ∂P

/-- Definitional unfolding of `projErrH`. -/
theorem projErrH_def (d : ℕ) (hd : 2 ≤ d) (dH : ℕ) [MeasurableSpace (H d)]
    (P : Measure (H d)) :
    projErrH d hd dH P = ∫ x, ‖x - projH d hd dH x‖ ^ 2 ∂P := by rfl

/-- Empirical projection error `Pr(N) = (1/N) ∑_j ‖x_j - Π_{d_H} x_j‖_H²` (`lop83.tex:1046`). -/
def empProjErrH (d : ℕ) (hd : 2 ≤ d) (dH N : ℕ) (x : Fin N → H d) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j - projH d hd dH (x j)‖ ^ 2

/-- Definitional unfolding of `empProjErrH`. -/
theorem empProjErrH_def (d : ℕ) (hd : 2 ≤ d) (dH N : ℕ) (x : Fin N → H d) :
    empProjErrH d hd dH N x = (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j - projH d hd dH (x j)‖ ^ 2 := by
  rfl

/-- Population output projection error `Pr^{Ψ_# P} = 𝔼_{x ~ P} ‖Ψ(x) - Π_{d_Y} Ψ(x)‖_Y²`
(`lop83.tex:1042`). -/
def projErrY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (Ψ : H d → Y d T)
    [MeasurableSpace (H d)] (P : Measure (H d)) : ℝ :=
  ∫ x, ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 ∂P

/-- Definitional unfolding of `projErrY`. -/
theorem projErrY_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (Ψ : H d → Y d T)
    [MeasurableSpace (H d)] (P : Measure (H d)) :
    projErrY d hd T hT dY Ψ P = ∫ x, ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 ∂P := by rfl

/-- Empirical output projection error `Pr^{Ψ_# P}(N)` (`lop83.tex:1047`). -/
def empProjErrY (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY N : ℕ)
    (y : Fin N → Y d T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ‖y j - projY d hd T hT dY (y j)‖ ^ 2

/-- Definitional unfolding of `empProjErrY`. -/
theorem empProjErrY_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY N : ℕ)
    (y : Fin N → Y d T) :
    empProjErrY d hd T hT dY N y =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ‖y j - projY d hd T hT dY (y j)‖ ^ 2 := by rfl

/-- Finite-dimensional reduced target map `ψ = P^{d_Y} ∘ Ψ ∘ D^{d_H}` (`lop83.tex:1105`). -/
def psiReduced (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ) (Ψ : H d → Y d T)
    (a : EuclideanSpace ℝ (Fin dH)) : EuclideanSpace ℝ (Fin dY) :=
  encoderY d hd T hT dY (Ψ (decoderH d hd dH a))

/-- Definitional unfolding of `psiReduced`. -/
theorem psiReduced_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ)
    (Ψ : H d → Y d T) (a : EuclideanSpace ℝ (Fin dH)) :
    psiReduced d hd T hT dH dY Ψ a = encoderY d hd T hT dY (Ψ (decoderH d hd dH a)) := by rfl

/-- Encoded-decoded reference operator `Ψ_Δ = R^{d_Y} ∘ ψ ∘ E^{d_H}` (`lop83.tex:1110`). -/
def psiApprox (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ) (Ψ : H d → Y d T)
    (x : H d) : Y d T :=
  decoderY d hd T hT dY (psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x))

/-- Definitional unfolding of `psiApprox`. -/
theorem psiApprox_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ) (Ψ : H d → Y d T)
    (x : H d) :
    psiApprox d hd T hT dH dY Ψ x =
      decoderY d hd T hT dY (psiReduced d hd T hT dH dY Ψ (encoderH d hd dH x)) := by rfl

/-- Learned neural operator `Ψ_{NN} = R^{d_Y} ∘ Γ ∘ E^{d_H}` (`lop83.tex:1111`). -/
def psiNN (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ)
    (Γ : EuclideanSpace ℝ (Fin dH) → EuclideanSpace ℝ (Fin dY)) (x : H d) : Y d T :=
  decoderY d hd T hT dY (Γ (encoderH d hd dH x))

/-- Definitional unfolding of `psiNN`. -/
theorem psiNN_def (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ)
    (Γ : EuclideanSpace ℝ (Fin dH) → EuclideanSpace ℝ (Fin dY)) (x : H d) :
    psiNN d hd T hT dH dY Γ x = decoderY d hd T hT dY (Γ (encoderH d hd dH x)) := by rfl

/-- If `Ψ` is `L`-Lipschitz on `H d`, then `psiReduced` is `L`-Lipschitz on `ℝ^{d_H}`. -/
theorem lipschitzWith_psiReduced (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dH dY : ℕ)
    {Ψ : H d → Y d T} {L : ℝ≥0} (hΨ : LipschitzWith L Ψ) :
    LipschitzWith L (psiReduced d hd T hT dH dY Ψ) := by
  have heq : psiReduced d hd T hT dH dY Ψ =
      encoderY d hd T hT dY ∘ Ψ ∘ decoderH d hd dH := by
    funext a; exact psiReduced_def d hd T hT dH dY Ψ a
  rw [heq]
  have h1 :=
    (lipschitzWith_encoderY d hd T hT dY).comp (hΨ.comp (lipschitzWith_decoderH d hd dH))
  simpa using h1

/-- If `Ψ` is `L`-Lipschitz on `closedBall 0 R ⊆ H d`, then `psiReduced` is `L`-Lipschitz on
`closedBall 0 R ⊆ ℝ^{d_H}`. -/
theorem lipschitzOnWith_psiReduced_closedBall (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T)
    (dH dY : ℕ) {R : ℝ} {Ψ : H d → Y d T} {L : ℝ≥0}
    (hΨ : LipschitzOnWith L Ψ (Metric.closedBall (0 : H d) R)) :
    LipschitzOnWith L (psiReduced d hd T hT dH dY Ψ)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin dH)) R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have ha' : decoderH d hd dH a ∈ Metric.closedBall (0 : H d) R := by
    rw [mem_closedBall, dist_zero_right, norm_decoderH]
    simpa [mem_closedBall, dist_zero_right] using ha
  have hb' : decoderH d hd dH b ∈ Metric.closedBall (0 : H d) R := by
    rw [mem_closedBall, dist_zero_right, norm_decoderH]
    simpa [mem_closedBall, dist_zero_right] using hb
  simp only [psiReduced_def]
  calc dist (encoderY d hd T hT dY (Ψ (decoderH d hd dH a)))
        (encoderY d hd T hT dY (Ψ (decoderH d hd dH b)))
      ≤ dist (Ψ (decoderH d hd dH a)) (Ψ (decoderH d hd dH b)) := by
        simpa using (lipschitzWith_encoderY d hd T hT dY).dist_le_mul _ _
    _ ≤ L * dist (decoderH d hd dH a) (decoderH d hd dH b) := hΨ.dist_le_mul _ ha' _ hb'
    _ = L * dist a b := by
        rw [dist_eq_norm, dist_eq_norm]
        have hlin : decoderH d hd dH a - decoderH d hd dH b = decoderH d hd dH (a - b) := by
          simp [decoderH_def, Finset.sum_sub_distrib, sub_smul]
        rw [hlin, norm_decoderH]

/-- Radial retraction onto the Euclidean closed ball `closedBall 0 R`, extending a Lipschitz map
from `closedBall 0 R` to `closedEuclidBox dH R` without inflating its Lipschitz constant. -/
def radialBallProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding of `radialBallProj`. -/
theorem radialBallProj_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) :
    radialBallProj R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rfl

/-- Identity of `radialBallProj R` on `closedBall 0 R`. -/
@[simp]
theorem radialBallProj_of_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : x ∈ Metric.closedBall (0 : E) R) :
    radialBallProj R x = x := by
  rw [mem_closedBall, dist_zero_right] at hx
  simp [radialBallProj_def, hx]

/-- `radialBallProj R x` always lands in `closedBall 0 R` when `0 ≤ R`. -/
theorem radialBallProj_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) :
    radialBallProj R x ∈ Metric.closedBall (0 : E) R := by
  rw [mem_closedBall, dist_zero_right, radialBallProj_def]
  split_ifs with h
  · exact h
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hxpos.le), div_mul_cancel₀ _ hxpos.ne']

/-- `radialBallProj R` is 1-Lipschitz on any real inner product space for `0 ≤ R`. -/
theorem lipschitzWith_radialBallProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 1 (radialBallProj (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖radialBallProj R a - radialBallProj R b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
    have hcase : ∀ x y : E, ‖x‖ ≤ R → R < ‖y‖ →
        ‖x - (R / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := fun x y hx hy ↦ by
      have hypos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
      let c : ℝ := R / ‖y‖
      have hc0 : 0 ≤ c := div_nonneg hR hypos.le
      have hc1 : c < 1 := (div_lt_one hypos).2 hy
      have hcy : c * ‖y‖ = R := div_mul_cancel₀ _ hypos.ne'
      have hxy : ⟪x, y⟫_ℝ ≤ c * ‖y‖ ^ 2 := by
        have hcs := real_inner_le_norm x y
        calc ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := hcs
          _ ≤ R * ‖y‖ := mul_le_mul_of_nonneg_right hx hypos.le
          _ = c * ‖y‖ ^ 2 := by rw [sq, ← mul_assoc, hcy]
      have hdiff : ‖x - y‖ ^ 2 - ‖x - c • y‖ ^ 2 =
          (1 - c) * ((1 + c) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) := by
        rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc0,
          inner_smul_right]
        ring
      have hlin2 : 0 ≤ (1 + c) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ := by
        calc 0 ≤ (1 - c) * ‖y‖ ^ 2 := mul_nonneg (sub_nonneg.2 hc1.le) (sq_nonneg ‖y‖)
          _ = (1 + c) * ‖y‖ ^ 2 - 2 * (c * ‖y‖ ^ 2) := by ring
          _ ≤ (1 + c) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ := by linarith
      have hge : 0 ≤ (1 - c) * ((1 + c) * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ) :=
        mul_nonneg (sub_nonneg.2 hc1.le) hlin2
      linarith
    simp only [radialBallProj_def]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact hcase a b ha (lt_of_not_ge hb)
    · simpa only [norm_sub_rev] using hcase b a hb (lt_of_not_ge ha)
    · have ha_lt : R < ‖a‖ := lt_of_not_ge ha
      have hb_lt : R < ‖b‖ := lt_of_not_ge hb
      have hapos : 0 < ‖a‖ := lt_of_le_of_lt hR ha_lt
      have hbpos : 0 < ‖b‖ := lt_of_le_of_lt hR hb_lt
      let ca : ℝ := R / ‖a‖
      let cb : ℝ := R / ‖b‖
      have hca : ca * ‖a‖ = R := div_mul_cancel₀ _ hapos.ne'
      have hcb : cb * ‖b‖ = R := div_mul_cancel₀ _ hbpos.ne'
      have hca0 : 0 ≤ ca := div_nonneg hR hapos.le
      have hcb0 : 0 ≤ cb := div_nonneg hR hbpos.le
      have hca_lt : ca < 1 := (div_lt_one hapos).2 ha_lt
      have hcb_le : cb ≤ 1 := (div_le_one hbpos).2 hb_lt.le
      have hca_cb_lt : ca * cb < 1 :=
        calc ca * cb ≤ ca * 1 := mul_le_mul_of_nonneg_left hcb_le hca0
          _ < 1 := by linarith
      have hdiff : ‖a - b‖ ^ 2 - ‖ca • a - cb • b‖ ^ 2 =
          (‖a‖ - ‖b‖) ^ 2 + 2 * (1 - ca * cb) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) := by
        rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg hca0, Real.norm_of_nonneg hcb0, inner_smul_left, inner_smul_right]
        calc ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 -
              ((ca * ‖a‖) ^ 2 - 2 * (ca * (cb * ⟪a, b⟫_ℝ)) + (cb * ‖b‖) ^ 2)
            = (‖a‖ - ‖b‖) ^ 2 + 2 * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) -
                2 * (ca * cb) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) := by
              rw [hca, hcb]
              have hcab : ca * cb * (‖a‖ * ‖b‖) = R ^ 2 := by
                calc ca * cb * (‖a‖ * ‖b‖) = (ca * ‖a‖) * (cb * ‖b‖) := by ring
                  _ = R ^ 2 := by rw [hca, hcb, sq]
              linarith
          _ = (‖a‖ - ‖b‖) ^ 2 + 2 * (1 - ca * cb) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) := by ring
      have hge : 0 ≤ (‖a‖ - ‖b‖) ^ 2 + 2 * (1 - ca * cb) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) :=
        add_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hca_cb_lt.le))
            (sub_nonneg.2 (real_inner_le_norm a b)))
      linarith
  nlinarith [norm_nonneg (radialBallProj R a - radialBallProj R b), norm_nonneg (a - b)]

end AssumptionsAndErrors

end Papers.arxiv_2306_10685
