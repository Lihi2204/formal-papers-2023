module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagnik Chatterjee, Vyacheslav Kungurtsev,
   "Quantum Solutions to the Privacy vs. Utility Tradeoff", arXiv:2307.03118,
   https://arxiv.org/abs/2307.03118. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03118.BasisConstruction
public import Papers.arxiv_2307_03118.PhaseConstructions
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# PRS Security Transfer, PRU-to-PRS Reduction, Remark 1 Analysis, and Concrete Witnesses

Formalization of the cryptographic security guarantees and Haar-measure invariance arguments
from Sections 2--3 of `arXiv:2307.03118` (*Quantum Solutions to the Privacy vs. Utility Tradeoff*
by Sagnik Chatterjee and Vyacheslav Kungurtsev; `main.tex:296-365`):

* **Haar state ensemble** (`main.tex:297`): pushing forward a left-invariant probability measure
  (Haar measure) on `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ` along unitary action on a base unit
  state produces a unitarily invariant probability measure on `QubitState n`.
* **Unitary invariance of PRS & Constructions 1--2 security** (`main.tex:331, 341, 343-352`):
  any `ε`-PRS ensemble remains `ε`-PRS under left application of a fixed unitary `W` against
  distinguisher classes closed under pre-composition by `W`. Combined with diagonal commutation
  (`peprsState_eq_zTwirl_phaseState`, `ppeprsState_eq_rzTwirl_phaseState`), both Construction 1
  (`cons:PEPRS`) and Construction 2 (`cons:PPEPRS`) preserve PRS security and yield
  `2ε`-indistinguishable single encrypted states across arbitrary pairs of inputs `(x, x')`.
* **PRU-to-PRS transfer for Construction 3** (`main.tex:353-365`): if an ensemble of unitary
  operators is `ε`-indistinguishable from Haar-random unitaries (an `ε`-PRU), applying it to any
  unit state yields an `ε`-PRS and `2ε`-indistinguishable single encrypted states.
* **Remark 1 / same-key SWAP-test boundary** (`main.tex:311-324`): while single encrypted states
  hide the plaintext (`2ε`-indistinguishable), any same-key unitary encryption preserves the
  SWAP-test probability `(1 + |⟨ψ | φ⟩|²) / 2` with exact gap `1 / 2` between identical and
  distinct computational-basis inputs, explaining why Remark 1 restricts the discriminator to
  the encrypted pair without a same-key chosen-plaintext encryption oracle.
* **Non-degenerate 2-qubit witnesses**: concrete unconditional `n = 2`, `T = 2` witnesses
  exhibiting all three constructions, exact QTF inversion, fractional Construction-2 fidelity
  `3 / 8`, SWAP-test gap `1 / 2`, and non-vacuity of the Haar-invariant PRS security hypotheses.

## Main definitions

* `Papers.arxiv_2307_03118.IsUnitarilyInvariantMeasure`: invariance of a state measure under
  all unitary operators on `QubitState n`.
* `Papers.arxiv_2307_03118.haarStateMeasure`: Haar-induced state distribution obtained by
  pushing forward a measure on `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`.
* `Papers.arxiv_2307_03118.distinguishAdvantage`,
  `Papers.arxiv_2307_03118.IsIndistinguishable`, `Papers.arxiv_2307_03118.IsClosedUnderPrecomp`,
  `Papers.arxiv_2307_03118.IsPRS`, `Papers.arxiv_2307_03118.IsPRU`: computational
  indistinguishability, pseudorandom state (PRS), and pseudorandom unitary (PRU) predicates.

## Main results

* `Papers.arxiv_2307_03118.isUnitarilyInvariantMeasure_haarStateMeasure`: left-invariant
  measures on $U(2^n)$ push forward to unitarily invariant state measures on $\mathbb{C}^{2^n}$.
* `Papers.arxiv_2307_03118.isPRS_map_unitary`: unitary invariance of PRS ensembles.
* `Papers.arxiv_2307_03118.peprs_isPRS_of_base_isPRS`,
  `Papers.arxiv_2307_03118.ppeprs_isPRS_of_base_isPRS`: PRS security of Constructions 1 and 2.
* `Papers.arxiv_2307_03118.peprs_single_state_indistinguishable`,
  `Papers.arxiv_2307_03118.ppeprs_single_state_indistinguishable`: single-state message hiding.
* `Papers.arxiv_2307_03118.isPRS_of_isPRU`: PRU-to-PRS reduction underlying Construction 3.
* `Papers.arxiv_2307_03118.same_key_swapTest_gap`: exact SWAP-test boundary for Remark 1.
* `Papers.arxiv_2307_03118.witness_two_qubit_all_constructions`,
  `Papers.arxiv_2307_03118.witness_prs_security_nonvacuity`: unconditional non-degenerate
  2-qubit joint-hypothesis witnesses.
-/

public section

noncomputable section

open Complex Finset MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2307_03118

/-! ### 1. Unitarily invariant state measures and Haar-random quantum states -/

/-- A Borel measure `μ` on `QubitState n` is unitarily invariant if pushing it forward along
every unitary operator `U : QubitState n ≃ₗᵢ[ℂ] QubitState n` leaves `μ` unchanged
(`main.tex:297, 341`). -/
def IsUnitarilyInvariantMeasure {n : ℕ} (μ : Measure (QubitState n)) : Prop :=
  ∀ U : QubitState n ≃ₗᵢ[ℂ] QubitState n, μ.map U = μ

/-- Evaluation map applying a unitary matrix `U ∈ U(2^n)` to a fixed base state `ψ₀`. -/
def applyUnitaryMatrix {n : ℕ} (ψ₀ : QubitState n)
    (U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) : QubitState n :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv U ψ₀

private lemma continuous_applyUnitaryMatrix {n : ℕ} (ψ₀ : QubitState n) :
    Continuous (applyUnitaryMatrix ψ₀) := by
  have hcomp :
      applyUnitaryMatrix ψ₀ =
        fun U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ ↦
          WithLp.toLp 2 (Matrix.mulVec (U : Matrix (Fin n → ZMod 2) (Fin n →
            ZMod 2) ℂ) ψ₀.ofLp) := by
    funext U
    change Matrix.UnitaryGroup.toLinearIsometryEquiv U ψ₀ = _
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hcomp]
  have hsub : Continuous fun U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ ↦
      (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := continuous_subtype_val
  exact (PiLp.continuous_toLp 2 _).comp (hsub.matrix_mulVec continuous_const)

private lemma applyUnitaryMatrix_mul {n : ℕ} (ψ₀ : QubitState n)
    (V U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
    applyUnitaryMatrix ψ₀ (V * U) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv V (applyUnitaryMatrix ψ₀ U) := by
  ext y
  change (Matrix.UnitaryGroup.toLinearIsometryEquiv (V * U) ψ₀).ofLp y =
    (Matrix.UnitaryGroup.toLinearIsometryEquiv V
      (Matrix.UnitaryGroup.toLinearIsometryEquiv U ψ₀)).ofLp y
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  change Matrix.mulVec ((V : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) *
      (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)) ψ₀.ofLp y =
    Matrix.mulVec (V : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
      (Matrix.mulVec (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) ψ₀.ofLp) y
  rw [Matrix.mulVec_mulVec]

/-- State measure on `QubitState n` induced by pushing forward a measure `μU` on the unitary
group `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ` along `U ↦ U ψ₀` (`main.tex:297`). -/
def haarStateMeasure {n : ℕ}
    (μU : Measure (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) (ψ₀ : QubitState n) :
    Measure (QubitState n) :=
  μU.map (applyUnitaryMatrix ψ₀)

/-- Pushing forward a probability measure on $U(2^n)$ produces a probability measure on
`QubitState n`. -/
theorem isProbabilityMeasure_haarStateMeasure {n : ℕ}
    (μU : Measure (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) [IsProbabilityMeasure μU]
    (ψ₀ : QubitState n) :
    IsProbabilityMeasure (haarStateMeasure μU ψ₀) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_applyUnitaryMatrix ψ₀).measurable.aemeasurable).mpr inferInstance

/-- Pushing forward any left-invariant measure on $U(2^n)$ (such as Haar measure) yields a
unitarily invariant measure on `QubitState n` (`main.tex:297, 341`). -/
theorem isUnitarilyInvariantMeasure_haarStateMeasure {n : ℕ}
    (μU : Measure (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) [Measure.IsMulLeftInvariant μU]
    (ψ₀ : QubitState n) :
    IsUnitarilyInvariantMeasure (haarStateMeasure μU ψ₀) := by
  intro W
  obtain ⟨V, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective W
  rw [haarStateMeasure, Measure.map_map
    (Matrix.UnitaryGroup.toLinearIsometryEquiv V).continuous.measurable
    (continuous_applyUnitaryMatrix ψ₀).measurable]
  have hcomp :
      (⇑(Matrix.UnitaryGroup.toLinearIsometryEquiv V) ∘ applyUnitaryMatrix ψ₀) =
        applyUnitaryMatrix ψ₀ ∘ (V * ·) := by
    funext U
    exact (applyUnitaryMatrix_mul ψ₀ V U).symm
  have hmul_cont : Continuous fun U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ ↦ V * U :=
    continuous_const.mul continuous_id
  rw [hcomp, ← Measure.map_map (continuous_applyUnitaryMatrix ψ₀).measurable hmul_cont.measurable,
    map_mul_left_eq_self]

/-! ### 2. Computational indistinguishability, PRS invariance, and Constructions 1--2 security -/

/-- Distinguishing advantage `|∫ A dμ - ∫ A dν|` of a real-valued observable / distinguisher
`A : QubitState n → ℝ` between two state distributions `μ` and `ν`. -/
def distinguishAdvantage {n : ℕ} (A : QubitState n → ℝ)
    (μ ν : Measure (QubitState n)) : ℝ :=
  |(∫ ψ, A ψ ∂μ) - (∫ ψ, A ψ ∂ν)|

/-- Two state distributions `μ` and `ν` are `ε`-indistinguishable against a class of
distinguishers `𝒜` if every `A ∈ 𝒜` has distinguishing advantage at most `ε`. -/
def IsIndistinguishable {n : ℕ} (𝒜 : Set (QubitState n → ℝ)) (ε : ℝ)
    (μ ν : Measure (QubitState n)) : Prop :=
  ∀ A ∈ 𝒜, distinguishAdvantage A μ ν ≤ ε

/-- A distinguisher class `𝒜` is closed under pre-composition with a unitary `W` if applying `W`
before any distinguisher `A ∈ 𝒜` remains in `𝒜`. -/
def IsClosedUnderPrecomp {n : ℕ} (𝒜 : Set (QubitState n → ℝ))
    (W : QubitState n ≃ₗᵢ[ℂ] QubitState n) : Prop :=
  ∀ A ∈ 𝒜, (fun ψ ↦ A (W ψ)) ∈ 𝒜

/-- Pseudorandom Quantum State (PRS) security predicate (`main.tex:303-304`): a state
distribution `ν` is an `ε`-PRS relative to reference Haar measure `μHaar` and distinguisher
class `𝒜` if `ν` and `μHaar` are `ε`-indistinguishable against `𝒜`. -/
def IsPRS {n : ℕ} (𝒜 : Set (QubitState n → ℝ)) (μHaar : Measure (QubitState n)) (ε : ℝ)
    (ν : Measure (QubitState n)) : Prop :=
  IsIndistinguishable 𝒜 ε ν μHaar

/-- **Unitary invariance of PRS ensembles** (`main.tex:341`): if `μHaar` is unitarily invariant,
`𝒜` consists of measurable distinguishers closed under pre-composition by `W`, and `ν` is an
`ε`-PRS, then the unitarily transformed ensemble `ν.map W` is also an `ε`-PRS. -/
theorem isPRS_map_unitary {n : ℕ} {𝒜 : Set (QubitState n → ℝ)}
    {μHaar ν : Measure (QubitState n)} {ε : ℝ}
    (W : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    (hHaar : IsUnitarilyInvariantMeasure μHaar)
    (hMeas : ∀ A ∈ 𝒜, Measurable A)
    (hClosed : IsClosedUnderPrecomp 𝒜 W)
    (hPRS : IsPRS 𝒜 μHaar ε ν) :
    IsPRS 𝒜 μHaar ε (ν.map W) := by
  intro A hA
  have hAW : (fun ψ ↦ A (W ψ)) ∈ 𝒜 := hClosed A hA
  have hWmeas : Measurable (⇑W) := W.continuous.measurable
  have hAmeas : Measurable A := hMeas A hA
  have h1 : (∫ ψ, A ψ ∂(ν.map W)) = ∫ ψ, A (W ψ) ∂ν :=
    integral_map hWmeas.aemeasurable hAmeas.aestronglyMeasurable
  have h2 : (∫ ψ, A ψ ∂μHaar) = ∫ ψ, A (W ψ) ∂μHaar := by
    calc (∫ ψ, A ψ ∂μHaar) = ∫ ψ, A ψ ∂(μHaar.map W) := by rw [hHaar W]
      _ = ∫ ψ, A (W ψ) ∂μHaar := integral_map hWmeas.aemeasurable hAmeas.aestronglyMeasurable
  rw [distinguishAdvantage, h1, h2]
  exact hPRS (fun ψ ↦ A (W ψ)) hAW

/-- **Triangle inequality for PRS indistinguishability**: if two state ensembles `ν₁` and `ν₂`
are both `ε`-PRS relative to the same `μHaar`, then `ν₁` and `ν₂` are `2ε`-indistinguishable. -/
theorem indistinguishable_of_isPRS {n : ℕ} {𝒜 : Set (QubitState n → ℝ)}
    {μHaar ν₁ ν₂ : Measure (QubitState n)} {ε : ℝ}
    (h₁ : IsPRS 𝒜 μHaar ε ν₁) (h₂ : IsPRS 𝒜 μHaar ε ν₂) :
    IsIndistinguishable 𝒜 (2 * ε) ν₁ ν₂ := by
  intro A hA
  have ha1 : |(∫ ψ, A ψ ∂ν₁) - (∫ ψ, A ψ ∂μHaar)| ≤ ε := h₁ A hA
  have ha2 : |(∫ ψ, A ψ ∂ν₂) - (∫ ψ, A ψ ∂μHaar)| ≤ ε := h₂ A hA
  have htri :
      |(∫ ψ, A ψ ∂ν₁) - (∫ ψ, A ψ ∂ν₂)| ≤
        |(∫ ψ, A ψ ∂ν₁) - (∫ ψ, A ψ ∂μHaar)| + |(∫ ψ, A ψ ∂μHaar) - (∫ ψ, A ψ ∂ν₂)| :=
    abs_sub_le _ _ _
  rw [distinguishAdvantage]
  rw [abs_sub_comm (∫ ψ, A ψ ∂μHaar) (∫ ψ, A ψ ∂ν₂)] at htri
  linarith

/-- **PRS security of Construction 1 (`cons:PEPRS`, `main.tex:331, 341`)**: if the key-sampled
base phase state `k ↦ phaseState (f k)` is an `ε`-PRS against a distinguisher class `𝒜` closed
under `zTwirl x`, then the encrypted state `k ↦ peprsState (f k) x` is also an `ε`-PRS. -/
theorem peprs_isPRS_of_base_isPRS {n : ℕ} {K : Type*} [MeasurableSpace K]
    (μK : Measure K) (f : K → (Fin n → ZMod 2) → ZMod 2)
    (hf : Measurable fun k ↦ phaseState (f k))
    {𝒜 : Set (QubitState n → ℝ)} {μHaar : Measure (QubitState n)} {ε : ℝ}
    (x : Fin n → ZMod 2)
    (hHaar : IsUnitarilyInvariantMeasure μHaar)
    (hMeas : ∀ A ∈ 𝒜, Measurable A)
    (hClosed : IsClosedUnderPrecomp 𝒜 (zTwirl x))
    (hBase : IsPRS 𝒜 μHaar ε (μK.map fun k ↦ phaseState (f k))) :
    IsPRS 𝒜 μHaar ε (μK.map fun k ↦ peprsState (f k) x) := by
  have hmap :
      (μK.map fun k ↦ peprsState (f k) x) =
        (μK.map fun k ↦ phaseState (f k)).map (zTwirl x) := by
    rw [Measure.map_map (zTwirl x).continuous.measurable hf]
    congr 1
    funext k
    exact peprsState_eq_zTwirl_phaseState (f k) x
  rw [hmap]
  exact isPRS_map_unitary (zTwirl x) hHaar hMeas hClosed hBase

/-- **Single-state message hiding for Construction 1 (`cons:PEPRS`, `main.tex:304, 341`)**: for
any two inputs `x, x' ∈ 𝔽₂ⁿ`, the single-state encrypted distributions under Construction 1 are
`2ε`-indistinguishable whenever the base phase state is an `ε`-PRS. -/
theorem peprs_single_state_indistinguishable {n : ℕ} {K : Type*} [MeasurableSpace K]
    (μK : Measure K) (f : K → (Fin n → ZMod 2) → ZMod 2)
    (hf : Measurable fun k ↦ phaseState (f k))
    {𝒜 : Set (QubitState n → ℝ)} {μHaar : Measure (QubitState n)} {ε : ℝ}
    (x x' : Fin n → ZMod 2)
    (hHaar : IsUnitarilyInvariantMeasure μHaar)
    (hMeas : ∀ A ∈ 𝒜, Measurable A)
    (hClosed : IsClosedUnderPrecomp 𝒜 (zTwirl x))
    (hClosed' : IsClosedUnderPrecomp 𝒜 (zTwirl x'))
    (hBase : IsPRS 𝒜 μHaar ε (μK.map fun k ↦ phaseState (f k))) :
    IsIndistinguishable 𝒜 (2 * ε)
      (μK.map fun k ↦ peprsState (f k) x)
      (μK.map fun k ↦ peprsState (f k) x') :=
  indistinguishable_of_isPRS
    (peprs_isPRS_of_base_isPRS μK f hf x hHaar hMeas hClosed hBase)
    (peprs_isPRS_of_base_isPRS μK f hf x' hHaar hMeas hClosed' hBase)

/-- **PRS security of Construction 2 (`cons:PPEPRS`, `main.tex:343-352`)**: if the key-sampled
base phase state `k ↦ phaseState (f k)` is an `ε`-PRS against `𝒜` closed under `rzTwirl θ x`,
then `k ↦ ppeprsState (f k) θ x` is also an `ε`-PRS. -/
theorem ppeprs_isPRS_of_base_isPRS {n : ℕ} {K : Type*} [MeasurableSpace K]
    (μK : Measure K) (f : K → (Fin n → ZMod 2) → ZMod 2)
    (hf : Measurable fun k ↦ phaseState (f k))
    {𝒜 : Set (QubitState n → ℝ)} {μHaar : Measure (QubitState n)} {ε : ℝ}
    (θ : Fin n → ℝ) (x : Fin n → ZMod 2)
    (hHaar : IsUnitarilyInvariantMeasure μHaar)
    (hMeas : ∀ A ∈ 𝒜, Measurable A)
    (hClosed : IsClosedUnderPrecomp 𝒜 (rzTwirl θ x))
    (hBase : IsPRS 𝒜 μHaar ε (μK.map fun k ↦ phaseState (f k))) :
    IsPRS 𝒜 μHaar ε (μK.map fun k ↦ ppeprsState (f k) θ x) := by
  have hmap :
      (μK.map fun k ↦ ppeprsState (f k) θ x) =
        (μK.map fun k ↦ phaseState (f k)).map (rzTwirl θ x) := by
    rw [Measure.map_map (rzTwirl θ x).continuous.measurable hf]
    congr 1
    funext k
    exact ppeprsState_eq_rzTwirl_phaseState (f k) θ x
  rw [hmap]
  exact isPRS_map_unitary (rzTwirl θ x) hHaar hMeas hClosed hBase

/-- **Single-state message hiding for Construction 2 (`cons:PPEPRS`, `main.tex:343-352`)**: for
any two inputs `x, x' ∈ 𝔽₂ⁿ` and feature weights `θ`, the single-state encrypted distributions
under Construction 2 are `2ε`-indistinguishable whenever the base phase state is an `ε`-PRS. -/
theorem ppeprs_single_state_indistinguishable {n : ℕ} {K : Type*} [MeasurableSpace K]
    (μK : Measure K) (f : K → (Fin n → ZMod 2) → ZMod 2)
    (hf : Measurable fun k ↦ phaseState (f k))
    {𝒜 : Set (QubitState n → ℝ)} {μHaar : Measure (QubitState n)} {ε : ℝ}
    (θ : Fin n → ℝ) (x x' : Fin n → ZMod 2)
    (hHaar : IsUnitarilyInvariantMeasure μHaar)
    (hMeas : ∀ A ∈ 𝒜, Measurable A)
    (hClosed : IsClosedUnderPrecomp 𝒜 (rzTwirl θ x))
    (hClosed' : IsClosedUnderPrecomp 𝒜 (rzTwirl θ x'))
    (hBase : IsPRS 𝒜 μHaar ε (μK.map fun k ↦ phaseState (f k))) :
    IsIndistinguishable 𝒜 (2 * ε)
      (μK.map fun k ↦ ppeprsState (f k) θ x)
      (μK.map fun k ↦ ppeprsState (f k) θ x') :=
  indistinguishable_of_isPRS
    (ppeprs_isPRS_of_base_isPRS μK f hf θ x hHaar hMeas hClosed hBase)
    (ppeprs_isPRS_of_base_isPRS μK f hf θ x' hHaar hMeas hClosed' hBase)

/-! ### 3. Pseudorandom Unitaries (PRUs) and Construction 3 (`cons:BEPRS`) security transfer -/

/-- Pseudorandom Unitary (PRU) predicate (`main.tex:306, 353`): a unitary distribution `μV` on
$U(2^n)$ is an `ε`-PRU relative to reference Haar measure `μU` on $U(2^n)$ and unitary
distinguisher class `ℬ` if every `B ∈ ℬ` has distinguishing advantage at most `ε`. -/
def IsPRU {n : ℕ}
    (ℬ : Set (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ → ℝ))
    (μU : Measure (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) (ε : ℝ)
    (μV : Measure (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)) : Prop :=
  ∀ B ∈ ℬ, |(∫ W, B W ∂μV) - (∫ W, B W ∂μU)| ≤ ε

/-- **PRU-to-PRS reduction** (`main.tex:306, 353-365`): applying any `ε`-PRU distribution `μV`
to an arbitrary fixed input state `φ` yields an `ε`-PRS relative to `haarStateMeasure μU φ`,
for every state distinguisher class `𝒜` whose pullbacks `W ↦ A (W φ)` belong to `ℬ`. -/
theorem isPRS_of_isPRU {n : ℕ}
    {𝒜 : Set (QubitState n → ℝ)}
    {ℬ : Set (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ → ℝ)}
    {μU μV : Measure (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)} {ε : ℝ}
    (φ : QubitState n)
    (hMeas : ∀ A ∈ 𝒜, Measurable A)
    (hPull : ∀ A ∈ 𝒜, (fun W ↦ A (applyUnitaryMatrix φ W)) ∈ ℬ)
    (hPRU : IsPRU ℬ μU ε μV) :
    IsPRS 𝒜 (haarStateMeasure μU φ) ε (μV.map (applyUnitaryMatrix φ)) := by
  intro A hA
  have hAmeas : Measurable A := hMeas A hA
  have hEvalMeas : Measurable (applyUnitaryMatrix φ) :=
    (continuous_applyUnitaryMatrix φ).measurable
  have h1 : (∫ ψ, A ψ ∂(μV.map (applyUnitaryMatrix φ))) =
      ∫ W, A (applyUnitaryMatrix φ W) ∂μV :=
    integral_map hEvalMeas.aemeasurable hAmeas.aestronglyMeasurable
  have h2 : (∫ ψ, A ψ ∂(haarStateMeasure μU φ)) =
      ∫ W, A (applyUnitaryMatrix φ W) ∂μU :=
    integral_map hEvalMeas.aemeasurable hAmeas.aestronglyMeasurable
  rw [distinguishAdvantage, h1, h2]
  exact hPRU _ (hPull A hA)

/-! ### 4. Remark 1 precision: SWAP-test gap under same-key unitary encryption -/

/-- **Same-key SWAP-test gap** (`main.tex:311-324`, Remark 1): for any unitary encryption
operator `U` and any two distinct classical bitstrings `x₀ ≠ x₁ ∈ 𝔽₂ⁿ`, the SWAP-test
acceptance probability on the same-key encrypted pair equals `1` on identical inputs and `1 / 2`
on distinct inputs, giving an exact distinguishing gap of `1 / 2` independent of `n`.
This clarifies why Remark 1 restricts the discriminator to the encrypted tuple without a
same-key chosen-plaintext encryption oracle. -/
theorem same_key_swapTest_gap {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    {x₀ x₁ : Fin n → ZMod 2} (hne : x₀ ≠ x₁) :
    swapTestProb (U (ket x₀)) (U (ket x₀)) = 1 ∧
      swapTestProb (U (ket x₀)) (U (ket x₁)) = 1 / 2 ∧
      |swapTestProb (U (ket x₀)) (U (ket x₀)) - swapTestProb (U (ket x₀)) (U (ket x₁))| =
        1 / 2 := by
  have hsame : swapTestProb (U (ket x₀)) (U (ket x₀)) = 1 := by
    rw [swapTestProb_unitary, swapTestProb_self (norm_ket x₀)]
  have hdiff : swapTestProb (U (ket x₀)) (U (ket x₁)) = 1 / 2 := by
    simp only [swapTestProb_unitary, swapTestProb_ket_ket, hne, ↓reduceIte]
  refine ⟨hsame, hdiff, ?_⟩
  rw [hsame, hdiff]
  norm_num

/-- Construction 1 (`cons:PEPRS`) achieves exact SWAP-test acceptance probability `1` on
identical inputs and `1 / 2` on distinct inputs under the same key `f_k`. -/
theorem peprs_same_key_swapTest_gap {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2)
    {x₀ x₁ : Fin n → ZMod 2} (hne : x₀ ≠ x₁) :
    swapTestProb (peprsState f_k x₀) (peprsState f_k x₀) = 1 ∧
      swapTestProb (peprsState f_k x₀) (peprsState f_k x₁) = 1 / 2 ∧
      |swapTestProb (peprsState f_k x₀) (peprsState f_k x₀) -
        swapTestProb (peprsState f_k x₀) (peprsState f_k x₁)| = 1 / 2 := by
  have hcomp : ∀ x : Fin n → ZMod 2,
      peprsState f_k x = ((hadamardOp n).trans (phaseOracle f_k)) (ket x) := fun x ↦ by
    rw [peprsState_eq_phaseOracle_hadamard]
    rfl
  simp_rw [hcomp]
  exact same_key_swapTest_gap ((hadamardOp n).trans (phaseOracle f_k)) hne

/-- Construction 3 (`cons:BEPRS`) achieves exact SWAP-test acceptance probability `1` on
identical inputs and `1 / 2` on distinct inputs under the same key `(U, k)`. -/
theorem beprs_same_key_swapTest_gap {n : ℕ} (U : QubitState n ≃ₗᵢ[ℂ] QubitState n)
    {T : ℕ} (k : Fin T → Fin 4) {x₀ x₁ : Fin n → ZMod 2} (hne : x₀ ≠ x₁) :
    swapTestProb (beprsBasisState U k x₀) (beprsBasisState U k x₀) = 1 ∧
      swapTestProb (beprsBasisState U k x₀) (beprsBasisState U k x₁) = 1 / 2 ∧
      |swapTestProb (beprsBasisState U k x₀) (beprsBasisState U k x₀) -
        swapTestProb (beprsBasisState U k x₀) (beprsBasisState U k x₁)| = 1 / 2 := by
  simp_rw [beprsBasisState_eq]
  exact same_key_swapTest_gap (beprsUnitary U T k) hne

/-! ### 5. Unconditional non-degenerate 2-qubit joint-hypothesis witnesses -/

/-- Concrete 2-qubit input string `x₀ = (0, 1) ∈ 𝔽₂²`. -/
def witnessX0 : Fin 2 → ZMod 2 := ![0, 1]

/-- Concrete 2-qubit input string `x₁ = (1, 0) ∈ 𝔽₂²`. -/
def witnessX1 : Fin 2 → ZMod 2 := ![1, 0]

/-- Concrete nonlinear Boolean function `f(y₀, y₁) = y₀ · y₁` on `𝔽₂²`. -/
def witnessPhaseFn : (Fin 2 → ZMod 2) → ZMod 2 := fun y ↦ y 0 * y 1

/-- Concrete nontrivial feature-weight vector `θ = (π/2, π/3)` for Construction 2. -/
def witnessTheta : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 3]

/-- Concrete 2-round Pauli key schedule `(X₂, Y₂)` for Construction 3 (`T = 2`). -/
def witnessPauliKey : Fin 2 → Fin 4 := ![1, 2]

/-- **Unconditional non-degenerate 2-qubit witness** jointly instantiating Definition 1 (QTF),
Construction 1 (`cons:PEPRS`), Construction 2 (`cons:PPEPRS`, with exact fractional fidelity
`3 / 8`), Construction 3 (`cons:BEPRS`, `T = 2`), and the same-key SWAP-test gap `1 / 2` on
the 4-dimensional Hilbert space `QubitState 2`. -/
theorem witness_two_qubit_all_constructions :
    witnessX0 ≠ witnessX1 ∧
      IsQuantumState (phaseState witnessPhaseFn) ∧
      (qprfQTF () (fun _ ↦ witnessPhaseFn)).invert ()
        ((qprfQTF () (fun _ ↦ witnessPhaseFn)).eval
          ((qprfQTF () (fun _ ↦ witnessPhaseFn)).genEV ()) witnessX0) = ket witnessX0 ∧
      peprsState witnessPhaseFn witnessX0 = zTwirl witnessX0 (phaseState witnessPhaseFn) ∧
      pureFidelity (peprsState witnessPhaseFn witnessX0) (peprsState witnessPhaseFn witnessX1) = 0 ∧
      pureTraceDistance (peprsState witnessPhaseFn witnessX0)
        (peprsState witnessPhaseFn witnessX1) = 1 ∧
      pureFidelity (ppeprsState witnessPhaseFn witnessTheta witnessX0)
        (ppeprsState witnessPhaseFn witnessTheta witnessX1) = 3 / 8 ∧
      IsQuantumState (beprsBasisState (hadamardOp 2) witnessPauliKey witnessX0) ∧
      pureFidelity (beprsBasisState (hadamardOp 2) witnessPauliKey witnessX0)
        (beprsBasisState (hadamardOp 2) witnessPauliKey witnessX1) = 0 ∧
      |swapTestProb (peprsState witnessPhaseFn witnessX0) (peprsState witnessPhaseFn witnessX0) -
        swapTestProb (peprsState witnessPhaseFn witnessX0) (peprsState witnessPhaseFn witnessX1)| =
        1 / 2 := by
  have hne : witnessX0 ≠ witnessX1 := by
    intro h
    have h0 : witnessX0 0 = witnessX1 0 := congrFun h 0
    simp only [witnessX0, witnessX1, Matrix.cons_val_zero] at h0
    exact (by decide : (0 : ZMod 2) ≠ 1) h0
  have hpeprs_fid :
      pureFidelity (peprsState witnessPhaseFn witnessX0) (peprsState witnessPhaseFn witnessX1) =
        0 := by
    simp only [pureFidelity_peprsState, pureFidelity_ket_ket, hne, ↓reduceIte]
  have hpeprs_tr :
      pureTraceDistance (peprsState witnessPhaseFn witnessX0)
        (peprsState witnessPhaseFn witnessX1) = 1 := by
    rw [pureTraceDistance_eq_sqrt, hpeprs_fid]
    norm_num
  have hppeprs_fid :
      pureFidelity (ppeprsState witnessPhaseFn witnessTheta witnessX0)
        (ppeprsState witnessPhaseFn witnessTheta witnessX1) = 3 / 8 := by
    rw [pureFidelity_ppeprsState, Fin.prod_univ_two]
    have h0 : witnessX0 0 ≠ witnessX1 0 := by
      simp only [witnessX0, witnessX1, Matrix.cons_val_zero]; decide
    have h1 : witnessX0 1 ≠ witnessX1 1 := by
      simp only [witnessX0, witnessX1, Matrix.cons_val_one]; decide
    simp only [h0, h1, ↓reduceIte, witnessTheta, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc4 : Real.cos (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hc6 : Real.cos (Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
      rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
    rw [hc4, hc6, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hbeprs_fid :
      pureFidelity (beprsBasisState (hadamardOp 2) witnessPauliKey witnessX0)
        (beprsBasisState (hadamardOp 2) witnessPauliKey witnessX1) = 0 := by
    simp only [pureFidelity_beprsBasisState, pureFidelity_ket_ket, hne, ↓reduceIte]
  exact ⟨hne,
    isQuantumState_phaseState witnessPhaseFn,
    (qprfQTF () (fun _ ↦ witnessPhaseFn)).invert_eval () witnessX0,
    peprsState_eq_zTwirl_phaseState witnessPhaseFn witnessX0,
    hpeprs_fid,
    hpeprs_tr,
    hppeprs_fid,
    isQuantumState_beprsBasisState (hadamardOp 2) witnessPauliKey witnessX0,
    hbeprs_fid,
    (peprs_same_key_swapTest_gap witnessPhaseFn hne).2.2⟩

/-- **Unconditional non-vacuity witness for Haar-invariant PRS security**: on `QubitState 2`
(4-dimensional complex Hilbert space), the Haar probability measure on $U(4)$ pushes forward to
a genuine unitarily invariant probability measure `μHaar`, and for the class `𝒜` of all measurable
real-valued observables, `IsUnitarilyInvariantMeasure μHaar`, `IsClosedUnderPrecomp 𝒜 (zTwirl x)`,
`IsClosedUnderPrecomp 𝒜 (rzTwirl θ x)`, and `IsPRS 𝒜 μHaar 0 μHaar` hold simultaneously. -/
theorem witness_prs_security_nonvacuity :
    ∃ (μHaar : Measure (QubitState 2)) (𝒜 : Set (QubitState 2 → ℝ)),
      IsProbabilityMeasure μHaar ∧
      IsUnitarilyInvariantMeasure μHaar ∧
      (∀ A ∈ 𝒜, Measurable A) ∧
      IsClosedUnderPrecomp 𝒜 (zTwirl witnessX0) ∧
      IsClosedUnderPrecomp 𝒜 (rzTwirl witnessTheta witnessX0) ∧
      IsPRS 𝒜 μHaar 0 μHaar ∧
      IsPRS 𝒜 μHaar 0 (μHaar.map (zTwirl witnessX0)) := by
  let K : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μU : Measure (Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) := Measure.haarMeasure K
  have hProbU : IsProbabilityMeasure μU :=
    ⟨by simpa [μU, K] using Measure.haarMeasure_self (K₀ := K)⟩
  let μHaar : Measure (QubitState 2) := haarStateMeasure μU (ket witnessX0)
  let 𝒜 : Set (QubitState 2 → ℝ) := {A | Measurable A}
  have hProb : IsProbabilityMeasure μHaar :=
    isProbabilityMeasure_haarStateMeasure μU (ket witnessX0)
  have hInv : IsUnitarilyInvariantMeasure μHaar :=
    isUnitarilyInvariantMeasure_haarStateMeasure μU (ket witnessX0)
  have hMeas : ∀ A ∈ 𝒜, Measurable A := fun _ hA ↦ hA
  have hClosedZ : IsClosedUnderPrecomp 𝒜 (zTwirl witnessX0) := fun A hA ↦
    hA.comp (zTwirl witnessX0).continuous.measurable
  have hClosedRZ : IsClosedUnderPrecomp 𝒜 (rzTwirl witnessTheta witnessX0) := fun A hA ↦
    hA.comp (rzTwirl witnessTheta witnessX0).continuous.measurable
  have hPRS0 : IsPRS 𝒜 μHaar 0 μHaar := fun A _ ↦ by
    simp [distinguishAdvantage]
  exact ⟨μHaar, 𝒜, hProb, hInv, hMeas, hClosedZ, hClosedRZ, hPRS0,
    isPRS_map_unitary (zTwirl witnessX0) hInv hMeas hClosedZ hPRS0⟩

end Papers.arxiv_2307_03118
