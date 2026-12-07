module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabgyun Jeong, "Sample-size-reduction of
   quantum states for the noisy linear problem", arXiv:2301.02988v1,
   https://arxiv.org/abs/2301.02988v1, DOI: https://doi.org/10.1016/j.aop.2022.169215. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Core Definitions for Sample-Size-Reduction of Quantum States for the Noisy Linear Problem

This module introduces the core quantum-information definitions used throughout the formalization
of Kabgyun Jeong's paper *Sample-size-reduction of quantum states for the noisy linear problem*
(`arXiv:2301.02988`), reusing canonical upstream carriers from `Mathlib`, `TauCeti`,
`CslibFrontier`, and `PaperLib`:

- Density matrices (`Cslib.Quantum.IsDensityMatrix`) and pure states (`Cslib.Quantum.pureState`).
- The unitary group `Matrix.unitaryGroup (Fin d) ℂ` with its unique Borel probability Haar measure.
- Schatten `p`-norms (`Matrix.OrderedSVD.schattenNorm`) and spectral/nuclear norms.
- Maximally mixed state `1_d / d`, random unitary channels `Λ(ρ) = (1/m) ∑ U_j ρ U_jᴴ`,
  `ε`-randomizing maps with respect to the Schatten `p`-norm, and pure-state `ε`-nets.
-/

public section

namespace Papers.arxiv_2301_02988

open scoped BigOperators ComplexOrder Matrix NNReal ENNReal
open Cslib.Quantum Matrix Matrix.OrderedSVD MeasureTheory

/-- The `d`-dimensional maximally mixed state `𝟙_d / d` (`main.tex:116`). -/
noncomputable def maximallyMixedState (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- A random unitary channel `Λ(ρ) = (1/m) ∑_{j=1}^m U_j ρ U_jᴴ` (`main.tex:123`, Eq. (6)). -/
noncomputable def randomUnitaryChannel {d m : ℕ}
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((m : ℂ)⁻¹) • ∑ j : Fin m,
    (U j : Matrix (Fin d) (Fin d) ℂ) * ρ * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ

/-- A map `Λ : B(ℂ^d) → B(ℂ^d)` is completely positive and trace-preserving (CPT)
(`main.tex:111-118`): it is `ℂ`-linear, trace-preserving (`tr(Λ(A)) = tr(A)`), and completely
positive (`(id_k ⊗ Λ)(M)` is positive semidefinite for every `k : ℕ` and positive semidefinite
block matrix `M`). -/
structure IsCPT {d : ℕ} (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop where
  map_add : ∀ A B : Matrix (Fin d) (Fin d) ℂ, Λ (A + B) = Λ A + Λ B
  map_smul : ∀ (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ), Λ (c • A) = c • Λ A
  trace_preserving : ∀ A : Matrix (Fin d) (Fin d) ℂ, (Λ A).trace = A.trace
  completely_positive : ∀ (k : ℕ) (M : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ),
    M.PosSemidef →
    Matrix.PosSemidef (fun (p q : Fin k × Fin d) =>
      Λ (fun a b => M (p.1, a) (q.1, b)) p.2 q.2)

/-- A map `Λ : B(ℂ^d) → B(ℂ^d)` is `ε`-randomizing with respect to the Schatten `p`-norm if it is
a CPT map and `‖Λ(ρ) - 𝟙_d / d‖_p ≤ ε / d^((p - 1)/p)` for every quantum state `ρ`
(`main.tex:114-118`, Eq. (5)). -/
def IsEpsRandomizing (p ε : ℝ) {d : ℕ}
    (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsCPT Λ ∧
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
    schattenNorm p (Λ ρ - maximallyMixedState d) ≤ ε / (d : ℝ) ^ ((p - 1) / p)

/-- A finite set `N` of unit vectors in `ℂ^d` is an `ε`-net of pure states with respect to the
trace (Schatten `1`) norm (`main.tex:148-153`, Lemma 2). -/
def IsPureStateEpsNet (d : ℕ) (ε : ℝ) (N : Finset (EuclideanSpace ℂ (Fin d))) : Prop :=
  (∀ φ ∈ N, ‖φ‖ = 1) ∧
    ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
      ∃ φ ∈ N, schattenNorm 1 (pureState ψ - pureState φ) ≤ ε

/-- The normalized probability Haar measure on the compact unitary group `U(d)`
(`main.tex:128-131`, Eq. (7)). -/
noncomputable def unitaryHaarMeasure (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  ((Measure.haar (G := Matrix.unitaryGroup (Fin d) ℂ) Set.univ)⁻¹) •
    Measure.haar (G := Matrix.unitaryGroup (Fin d) ℂ)

/-- The random variable `Y_[ψ](U) = ‖Λ_U(ψ) - 𝟙_d / d‖_p` (`main.tex:301`, Lemma 6). -/
noncomputable def randomizingDeviation (p : ℝ) {d m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d))
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  schattenNorm p (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d)

/-! ### Basic properties of `unitaryHaarMeasure` -/

theorem unitaryHaarMeasure_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (unitaryHaarMeasure d) := by
  have hne : Measure.haar (G := Matrix.unitaryGroup (Fin d) ℂ) Set.univ ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty
  have htop : Measure.haar (G := Matrix.unitaryGroup (Fin d) ℂ) Set.univ ≠ ⊤ :=
    isCompact_univ.measure_lt_top.ne
  refine ⟨?_⟩
  simp only [unitaryHaarMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne htop

theorem unitaryHaarMeasure_isHaarMeasure (d : ℕ) :
    Measure.IsHaarMeasure (unitaryHaarMeasure d) := by
  have hne : Measure.haar (G := Matrix.unitaryGroup (Fin d) ℂ) Set.univ ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty
  have htop : Measure.haar (G := Matrix.unitaryGroup (Fin d) ℂ) Set.univ ≠ ⊤ :=
    isCompact_univ.measure_lt_top.ne
  exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hne)

theorem unitaryHaarMeasure_isMulLeftInvariant (d : ℕ) :
    (unitaryHaarMeasure d).IsMulLeftInvariant :=
  have := unitaryHaarMeasure_isHaarMeasure d
  inferInstance

theorem unitaryHaarMeasure_isMulRightInvariant (d : ℕ) :
    (unitaryHaarMeasure d).IsMulRightInvariant := by
  have := unitaryHaarMeasure_isHaarMeasure d
  have := unitaryHaarMeasure_isProbabilityMeasure d
  exact Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaarMeasure d)

/-! ### Basic properties of `maximallyMixedState` and `randomUnitaryChannel` -/

theorem maximallyMixedState_apply (d : ℕ) (i j : Fin d) :
    maximallyMixedState d i j = if i = j then (d : ℂ)⁻¹ else 0 := by
  simp [maximallyMixedState, Matrix.one_apply]

theorem maximallyMixedState_eq_smul_one (d : ℕ) :
    maximallyMixedState d = ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by rfl

theorem randomUnitaryChannel_eq {d m : ℕ}
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    randomUnitaryChannel U ρ =
      ((m : ℂ)⁻¹) • ∑ j : Fin m,
        (U j : Matrix (Fin d) (Fin d) ℂ) * ρ * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ := by rfl

theorem isEpsRandomizing_iff (p ε : ℝ) {d : ℕ}
    (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    IsEpsRandomizing p ε Λ ↔
      IsCPT Λ ∧
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
        schattenNorm p (Λ ρ - maximallyMixedState d) ≤ ε / (d : ℝ) ^ ((p - 1) / p) := by
  exact Iff.rfl

theorem IsCPT.posSemidef {d : ℕ}
    {Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ} (hΛ : IsCPT Λ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (Λ ρ).PosSemidef := by
  let M : Matrix (Fin 1 × Fin d) (Fin 1 × Fin d) ℂ := ρ.submatrix Prod.snd Prod.snd
  have hM : M.PosSemidef := hρ.submatrix Prod.snd
  have hcp := hΛ.completely_positive 1 M hM
  let M' : Matrix (Fin 1 × Fin d) (Fin 1 × Fin d) ℂ :=
    fun p q => Λ (fun a b => M (p.1, a) (q.1, b)) p.2 q.2
  have hsub : (M'.submatrix (fun a : Fin d => ((0 : Fin 1), a))
      (fun a : Fin d => ((0 : Fin 1), a))).PosSemidef :=
    hcp.submatrix (fun a : Fin d => ((0 : Fin 1), a))
  have heq : M'.submatrix (fun a : Fin d => ((0 : Fin 1), a))
      (fun a : Fin d => ((0 : Fin 1), a)) = Λ ρ := by
    ext a b
    rfl
  rwa [heq] at hsub

theorem IsCPT.isDensityMatrix {d : ℕ}
    {Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ} (hΛ : IsCPT Λ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Λ ρ) :=
  ⟨hΛ.posSemidef hρ.posSemidef, (hΛ.trace_preserving ρ).trans hρ.trace_eq_one⟩

theorem IsEpsRandomizing.cpt {p ε : ℝ} {d : ℕ}
    {Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hΛ : IsEpsRandomizing p ε Λ) : IsCPT Λ :=
  hΛ.1

theorem IsEpsRandomizing.schattenNorm_le {p ε : ℝ} {d : ℕ}
    {Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hΛ : IsEpsRandomizing p ε Λ) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    schattenNorm p (Λ ρ - maximallyMixedState d) ≤ ε / (d : ℝ) ^ ((p - 1) / p) :=
  hΛ.2 ρ hρ

theorem isPureStateEpsNet_iff (d : ℕ) (ε : ℝ) (N : Finset (EuclideanSpace ℂ (Fin d))) :
    IsPureStateEpsNet d ε N ↔
      (∀ φ ∈ N, ‖φ‖ = 1) ∧
        ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
          ∃ φ ∈ N, schattenNorm 1 (pureState ψ - pureState φ) ≤ ε := by
  exact Iff.rfl

theorem randomizingDeviation_eq (p : ℝ) {d m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d))
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    randomizingDeviation p ψ U =
      schattenNorm p (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) := by rfl

theorem isHermitian_maximallyMixedState (d : ℕ) :
    (maximallyMixedState d).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, maximallyMixedState_apply, h, eq_comm]

theorem posSemidef_maximallyMixedState (d : ℕ) :
    (maximallyMixedState d).PosSemidef := by
  have hnonneg : (0 : ℝ) ≤ ((d : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg d)
  have heq : maximallyMixedState d = ((d : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    simp [maximallyMixedState, Complex.real_smul]
  rw [heq]
  exact (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).smul hnonneg

theorem trace_maximallyMixedState {d : ℕ} (hd : 0 < d) :
    (maximallyMixedState d).trace = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp [maximallyMixedState, Matrix.trace_smul, Matrix.trace_one, inv_mul_cancel₀ hd0]

theorem isDensityMatrix_maximallyMixedState {d : ℕ} (hd : 0 < d) :
    IsDensityMatrix (maximallyMixedState d) :=
  ⟨posSemidef_maximallyMixedState d, trace_maximallyMixedState hd⟩

theorem randomUnitaryChannel_add {d m : ℕ} (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    randomUnitaryChannel U (A + B) = randomUnitaryChannel U A + randomUnitaryChannel U B := by
  simp only [randomUnitaryChannel, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib,
    smul_add]

theorem randomUnitaryChannel_sub {d m : ℕ} (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    randomUnitaryChannel U (A - B) = randomUnitaryChannel U A - randomUnitaryChannel U B := by
  simp only [randomUnitaryChannel, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib,
    smul_sub]

theorem randomUnitaryChannel_smul {d m : ℕ} (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    randomUnitaryChannel U (c • A) = c • randomUnitaryChannel U A := by
  rw [randomUnitaryChannel, randomUnitaryChannel]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  rw [smul_comm]

theorem randomUnitaryChannel_sum {ι : Type*} {d m : ℕ}
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    randomUnitaryChannel U (∑ i ∈ s, f i) = ∑ i ∈ s, randomUnitaryChannel U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [randomUnitaryChannel]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, randomUnitaryChannel_add, ih, Finset.sum_insert ha]

theorem randomUnitaryChannel_one {d m : ℕ} (hm : 0 < m)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    randomUnitaryChannel U (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul : ∀ j : Fin m,
      (U j : Matrix (Fin d) (Fin d) ℂ) * 1 * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := fun j => by
    rw [Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp (U j).property
  rw [randomUnitaryChannel]
  simp_rw [hmul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij, inv_mul_cancel₀ hm0]

theorem randomUnitaryChannel_maximallyMixedState {d m : ℕ} (hm : 0 < m)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    randomUnitaryChannel U (maximallyMixedState d) = maximallyMixedState d := by
  rw [maximallyMixedState, randomUnitaryChannel_smul, randomUnitaryChannel_one hm]

theorem isDensityMatrix_randomUnitaryChannel {d m : ℕ} (hm : 0 < m)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (randomUnitaryChannel U ρ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ j : Fin m,
      IsDensityMatrix ((U j : Matrix (Fin d) (Fin d) ℂ) * ρ *
        (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ) :=
    fun j => hρ.conj_unitary (U j).property
  constructor
  · have hnonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
    have hsum : (∑ j : Fin m,
        (U j : Matrix (Fin d) (Fin d) ℂ) * ρ * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ).PosSemidef := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
      · simpa using Matrix.PosSemidef.zero (n := Fin d) (R := ℂ)
      · intro a s ha ih
        rw [Finset.sum_insert ha]
        exact (hterm a).posSemidef.add ih
    have heq : randomUnitaryChannel U ρ =
        ((m : ℝ)⁻¹ : ℝ) • ∑ j : Fin m,
          (U j : Matrix (Fin d) (Fin d) ℂ) * ρ * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
      ext i j
      simp [randomUnitaryChannel, Complex.real_smul]
    rw [heq]
    exact hsum.smul hnonneg
  · simp only [randomUnitaryChannel, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr : ∀ j : Fin m,
        ((U j : Matrix (Fin d) (Fin d) ℂ) * ρ * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace = 1 :=
      fun j => (hterm j).trace_eq_one
    simp [htr, inv_mul_cancel₀ hm0]

/-- Every nonempty random unitary channel (`0 < m`) is a completely positive and
trace-preserving (CPT) map (`main.tex:111-125`). -/
theorem isCPT_randomUnitaryChannel {d m : ℕ} (hm : 0 < m)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    IsCPT (randomUnitaryChannel U) where
  map_add := randomUnitaryChannel_add U
  map_smul := randomUnitaryChannel_smul U
  trace_preserving A := by
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [randomUnitaryChannel, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr : ∀ j : Fin m,
        ((U j : Matrix (Fin d) (Fin d) ℂ) * A *
          (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace = A.trace := fun j => by
      rw [Matrix.trace_mul_cycle]
      have hunit : (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U j : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (U j).property
      rw [hunit, Matrix.one_mul]
    simp only [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  completely_positive k M hM := by
    let V : Fin m → Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ := fun j p q =>
      if p.1 = q.1 then (U j : Matrix (Fin d) (Fin d) ℂ) p.2 q.2 else 0
    have hterm : ∀ j : Fin m, (V j * M * (V j)ᴴ).PosSemidef :=
      fun j => hM.mul_mul_conjTranspose_same (V j)
    have hsum : (∑ j : Fin m, V j * M * (V j)ᴴ).PosSemidef := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
      · simpa using Matrix.PosSemidef.zero (n := Fin k × Fin d) (R := ℂ)
      · intro a s ha ih
        rw [Finset.sum_insert ha]
        exact (hterm a).add ih
    have heq : (fun p q : Fin k × Fin d =>
        randomUnitaryChannel U (fun a b => M (p.1, a) (q.1, b)) p.2 q.2) =
        ((m : ℝ)⁻¹ : ℝ) • ∑ j : Fin m, V j * M * (V j)ᴴ := by
      ext p q
      rcases p with ⟨i, a⟩
      rcases q with ⟨i', a'⟩
      simp only [randomUnitaryChannel, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
        smul_eq_mul]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hLHS : ((U j : Matrix (Fin d) (Fin d) ℂ) *
            (Matrix.of fun a b => M (i, a) (i', b)) *
            (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ) a a' =
            ∑ b : Fin d, (∑ y : Fin d, (U j : Matrix (Fin d) (Fin d) ℂ) a y * M (i, y) (i', b)) *
              star ((U j : Matrix (Fin d) (Fin d) ℂ) a' b) := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hRHS : (V j * M * (V j)ᴴ) (i, a) (i', a') =
            ∑ b : Fin d, (∑ y : Fin d, (U j : Matrix (Fin d) (Fin d) ℂ) a y * M (i, y) (i', b)) *
              star ((U j : Matrix (Fin d) (Fin d) ℂ) a' b) := by
          simp_rw [Matrix.mul_apply]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hx : ∀ x : Fin k,
              (∑ x₀ : Fin k, ∑ y : Fin d,
                V j (i, a) (x₀, y) * M (x₀, y) (x, b)) =
              ∑ y : Fin d, (U j : Matrix (Fin d) (Fin d) ℂ) a y * M (i, y) (x, b) := fun x => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [V]
          simp_rw [hx]
          have hct : ∀ x : Fin k, (V j)ᴴ (x, b) (i', a') =
              if i' = x then star ((U j : Matrix (Fin d) (Fin d) ℂ) a' b) else 0 := fun x => by
            rw [Matrix.conjTranspose_apply]
            by_cases h : i' = x <;> simp [V, h]
          simp_rw [hct]
          simp
        exact hLHS.trans hRHS.symm
    rw [heq]
    exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg m))

/-! ### Schatten norm API and convexity reduction to pure states -/

theorem schattenNorm_sum_le {ι : Type*} {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, schattenNorm p (f i) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction s using Finset.induction_on with
  | empty => simp [schattenNorm_zero hp0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (schattenNorm_add_le hp _ _) (add_le_add (le_refl _) ih)

theorem schattenNorm_sub_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm p (A - B) ≤ schattenNorm p A + schattenNorm p B := by
  have hneg : schattenNorm p (-B) = schattenNorm p B := by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    simpa using schattenNorm_smul hp0 (-1 : ℂ) B
  rw [sub_eq_add_neg]
  exact le_trans (schattenNorm_add_le hp A (-B)) (by rw [hneg])

theorem abs_schattenNorm_sub_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    |schattenNorm p A - schattenNorm p B| ≤ schattenNorm p (A - B) := by
  have hneg : schattenNorm p (B - A) = schattenNorm p (A - B) := by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have h1 : B - A = (-1 : ℂ) • (A - B) := by ext i j; simp
    rw [h1, schattenNorm_smul hp0]
    simp
  rw [abs_sub_le_iff]
  constructor
  · have h := schattenNorm_add_le hp (A - B) B
    rw [sub_add_cancel] at h
    linarith
  · have h := schattenNorm_add_le hp (B - A) A
    rw [sub_add_cancel, hneg] at h
    linarith

theorem schattenNorm_randomUnitaryChannel_le {d m : ℕ} {p : ℝ} (hp : 1 ≤ p) (hm : 0 < m)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm p (randomUnitaryChannel U A) ≤ schattenNorm p A := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [randomUnitaryChannel, schattenNorm_smul hp0]
  have hsum : schattenNorm p (∑ j : Fin m,
      (U j : Matrix (Fin d) (Fin d) ℂ) * A * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ) ≤
      (m : ℝ) * schattenNorm p A := by
    calc schattenNorm p (∑ j : Fin m,
          (U j : Matrix (Fin d) (Fin d) ℂ) * A * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        ≤ ∑ j : Fin m, schattenNorm p ((U j : Matrix (Fin d) (Fin d) ℂ) * A *
            (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ) := schattenNorm_sum_le hp _ _
      _ = ∑ _j : Fin m, schattenNorm p A := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hinv : (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ =
              ((U j)⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) := rfl
          rw [hinv]
          exact schattenNorm_unitary_mul_mul_unitary p A (U j) (U j)⁻¹
      _ = (m : ℝ) * schattenNorm p A := by simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnorm : ‖((m : ℂ)⁻¹)‖ = (m : ℝ)⁻¹ := by simp
  rw [hnorm]
  calc (m : ℝ)⁻¹ * schattenNorm p (∑ j : Fin m,
        (U j : Matrix (Fin d) (Fin d) ℂ) * A * (U j : Matrix (Fin d) (Fin d) ℂ)ᴴ)
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * schattenNorm p A) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    _ = schattenNorm p A := by field_simp

/-- Spectral decomposition of a density matrix into a convex combination of pure states. -/
theorem densityMatrix_eq_convex_pureStates {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∃ (lam : Fin d → ℝ) (v : Fin d → EuclideanSpace ℂ (Fin d)),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ i, ‖v i‖ = 1) ∧
        ρ = ∑ i, (lam i : ℂ) • pureState (v i) := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  refine ⟨hH.eigenvalues, fun i => hH.eigenvectorBasis i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hρ.posSemidef.eigenvalues_nonneg i
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  · intro i
    exact hH.eigenvectorBasis.orthonormal.1 i
  · ext a b
    rw [hH.apply_eq_sum_eigenvalues a b]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      mul_assoc]
    rfl

/-- Checking the `ε`-randomizing condition for a random unitary channel on pure states implies it
for all density matrices (`main.tex:114-125`). -/
theorem isEpsRandomizing_randomUnitaryChannel_of_pureStates {d m : ℕ} {p ε : ℝ}
    (hp : 1 ≤ p) (hm : 0 < m) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (hpure : ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
      schattenNorm p (randomUnitaryChannel U (pureState ψ) - maximallyMixedState d) ≤
        ε / (d : ℝ) ^ ((p - 1) / p)) :
    IsEpsRandomizing p ε (randomUnitaryChannel U) := by
  refine ⟨isCPT_randomUnitaryChannel hm U, fun ρ hρ => ?_⟩
  obtain ⟨lam, v, hlam_nonneg, hlam_sum, hv_norm, rfl⟩ := densityMatrix_eq_convex_pureStates hρ
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hdecomp :
      randomUnitaryChannel U (∑ i, (lam i : ℂ) • pureState (v i)) - maximallyMixedState d =
        ∑ i, (lam i : ℂ) •
          (randomUnitaryChannel U (pureState (v i)) - maximallyMixedState d) := by
    rw [randomUnitaryChannel_sum]
    have h1 : maximallyMixedState d = ∑ i : Fin d, (lam i : ℂ) • maximallyMixedState d := by
      rw [← Finset.sum_smul]
      have hc : (∑ i : Fin d, (lam i : ℂ)) = 1 := by exact_mod_cast hlam_sum
      rw [hc, one_smul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [randomUnitaryChannel_smul, smul_sub]
  rw [hdecomp]
  calc schattenNorm p (∑ i, (lam i : ℂ) •
          (randomUnitaryChannel U (pureState (v i)) - maximallyMixedState d))
      ≤ ∑ i, schattenNorm p ((lam i : ℂ) •
          (randomUnitaryChannel U (pureState (v i)) - maximallyMixedState d)) :=
        schattenNorm_sum_le hp _ _
    _ = ∑ i, lam i *
          schattenNorm p (randomUnitaryChannel U (pureState (v i)) - maximallyMixedState d) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [schattenNorm_smul hp0, Complex.norm_real, Real.norm_of_nonneg (hlam_nonneg i)]
    _ ≤ ∑ i, lam i * (ε / (d : ℝ) ^ ((p - 1) / p)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hpure (v i) (hv_norm i)) (hlam_nonneg i)
    _ = ε / (d : ℝ) ^ ((p - 1) / p) := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]

/-- Schatten `p`-norm interpolation between `p = 1` and `p = ∞` (`spectralOpNorm`):
`‖A‖_p ≤ ‖A‖_1^(1/p) * ‖A‖_∞^((p - 1)/p)` for `1 ≤ p`. -/
theorem schattenNorm_le_one_rpow_mul_spectralOpNorm_rpow {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm p A ≤
      schattenNorm 1 A ^ (1 / p) * spectralOpNorm A ^ ((p - 1) / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hsub : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hsum :
      ∑ k : Fin (min d d), singVal A k ^ p ≤
        (∑ k : Fin (min d d), singVal A k) * spectralOpNorm A ^ (p - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hs : 0 ≤ singVal A k := singVal_nonneg A k
    have hle : singVal A k ≤ spectralOpNorm A := singVal_le_spectralOpNorm A k
    have hsplit : singVal A k ^ p = singVal A k * singVal A k ^ (p - 1) := by
      by_cases h0 : singVal A k = 0
      · simp [h0, Real.zero_rpow hp0.ne']
      · conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add (lt_of_le_of_ne hs (Ne.symm h0)), Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hle hsub) hs
  have h1_nonneg : 0 ≤ ∑ k : Fin (min d d), singVal A k :=
    Finset.sum_nonneg fun k _ => singVal_nonneg A k
  have hinf_nonneg : 0 ≤ spectralOpNorm A := spectralOpNorm_nonneg A
  rw [schattenNorm_def, schattenNorm_one, nuclearNorm_def]
  calc (∑ k : Fin (min d d), singVal A k ^ p) ^ (1 / p)
      ≤ ((∑ k : Fin (min d d), singVal A k) * spectralOpNorm A ^ (p - 1)) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) p)
          hsum (by positivity)
    _ = (∑ k : Fin (min d d), singVal A k) ^ (1 / p) *
          (spectralOpNorm A ^ (p - 1)) ^ (1 / p) :=
        Real.mul_rpow h1_nonneg (Real.rpow_nonneg hinf_nonneg (p - 1))
    _ = (∑ k : Fin (min d d), singVal A k) ^ (1 / p) * spectralOpNorm A ^ ((p - 1) / p) := by
        rw [← Real.rpow_mul hinf_nonneg, mul_one_div]

/-- Dimension bound `‖A‖_p ≤ d^(1/p) * ‖A‖_∞` for `1 ≤ p`. -/
theorem schattenNorm_le_dim_rpow_mul_spectralOpNorm {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm p A ≤ (d : ℝ) ^ (1 / p) * spectralOpNorm A := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinf : 0 ≤ spectralOpNorm A := spectralOpNorm_nonneg A
  have hsum :
      ∑ k : Fin (min d d), singVal A k ^ p ≤ (d : ℝ) * spectralOpNorm A ^ p := by
    calc ∑ k : Fin (min d d), singVal A k ^ p
        ≤ ∑ _k : Fin (min d d), spectralOpNorm A ^ p :=
          Finset.sum_le_sum fun k _ =>
            Real.rpow_le_rpow (singVal_nonneg A k) (singVal_le_spectralOpNorm A k) hp0.le
      _ = (d : ℝ) * spectralOpNorm A ^ p := by simp
  rw [schattenNorm_def]
  calc (∑ k : Fin (min d d), singVal A k ^ p) ^ (1 / p)
      ≤ ((d : ℝ) * spectralOpNorm A ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) p)
          hsum (by positivity)
    _ = (d : ℝ) ^ (1 / p) * (spectralOpNorm A ^ p) ^ (1 / p) :=
        Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg hinf p)
    _ = (d : ℝ) ^ (1 / p) * spectralOpNorm A := by
        rw [← Real.rpow_mul hinf, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Monotonicity of Schatten norms: `‖A‖_r ≤ ‖A‖_p` for `1 ≤ p ≤ r`. -/
theorem schattenNorm_le_of_le {d : ℕ} {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    schattenNorm r A ≤ schattenNorm p A := by
  have hr : 0 < r := lt_of_lt_of_le hp hpr
  by_cases hA : A = 0
  · subst hA; rw [schattenNorm_zero hr, schattenNorm_zero hp]
  have hpos : 0 < schattenNorm p A :=
    lt_of_le_of_ne (schattenNorm_nonneg p A) (Ne.symm ((schattenNorm_eq_zero_iff hp A).not.mpr hA))
  have hdiv : ∀ k : Fin (min d d), singVal A k / schattenNorm p A ≤ 1 := by
    intro k
    rw [div_le_one hpos, schattenNorm_def]
    have hle : (singVal A k ^ p) ^ (1 / p) ≤ (∑ j : Fin (min d d), singVal A j ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (singVal_nonneg A k) p)
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (singVal_nonneg A j) p)
          (Finset.mem_univ k)) (by positivity)
    rw [← Real.rpow_mul (singVal_nonneg A k), mul_one_div_cancel hp.ne', Real.rpow_one] at hle
    exact hle
  have hsum_le :
      ∑ k : Fin (min d d), (singVal A k / schattenNorm p A) ^ r ≤ 1 := by
    calc ∑ k : Fin (min d d), (singVal A k / schattenNorm p A) ^ r
        ≤ ∑ k : Fin (min d d), (singVal A k / schattenNorm p A) ^ p := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : singVal A k = 0
          · simp [hk, Real.zero_rpow hr.ne', Real.zero_rpow hp.ne']
          · have hpos_k : 0 < singVal A k / schattenNorm p A :=
              div_pos (lt_of_le_of_ne (singVal_nonneg A k) (Ne.symm hk)) hpos
            exact Real.rpow_le_rpow_of_exponent_ge hpos_k (hdiv k) hpr
      _ = (∑ k : Fin (min d d), singVal A k ^ p) / schattenNorm p A ^ p := by
          simp_rw [Real.div_rpow (singVal_nonneg A _) hpos.le, ← Finset.sum_div]
      _ = 1 := by
          have hp_eq : schattenNorm p A ^ p = ∑ k : Fin (min d d), singVal A k ^ p := by
            rw [schattenNorm_def, ← Real.rpow_mul
              (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) p),
              one_div_mul_cancel hp.ne', Real.rpow_one]
          rw [← hp_eq, div_self (Real.rpow_pos_of_pos hpos p).ne']
  have hscaled : schattenNorm r A / schattenNorm p A ≤ 1 := by
    have h1 : schattenNorm r A / schattenNorm p A =
        (∑ k : Fin (min d d), (singVal A k / schattenNorm p A) ^ r) ^ (1 / r) := by
      simp_rw [Real.div_rpow (singVal_nonneg A _) hpos.le, ← Finset.sum_div,
        Real.div_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singVal_nonneg A k) r)
          (Real.rpow_nonneg hpos.le r), ← Real.rpow_mul hpos.le,
        mul_one_div_cancel hr.ne', Real.rpow_one]
      rw [schattenNorm_def]
    rw [h1]
    exact Real.rpow_le_one (Finset.sum_nonneg fun k _ =>
      Real.rpow_nonneg (div_nonneg (singVal_nonneg A k) hpos.le) r) hsum_le (by positivity)
  exact (div_le_one hpos).mp hscaled

end Papers.arxiv_2301_02988
