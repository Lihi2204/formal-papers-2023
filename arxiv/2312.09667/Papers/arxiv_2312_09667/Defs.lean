module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v1), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Shared Carriers for One-Dimensional Subwavelength Resonator Chains

This module defines the shared geometric, differential, algebraic, and spectral carriers for
arXiv:2312.09667v1 under standard Lean axioms:

- Section 2: finite chains of identically sized subwavelength resonators, material contrast
  parameters, the coupled one-dimensional Helmholtz boundary-value problem with transmission and
  Sommerfeld radiation conditions, subwavelength resonances, piecewise-linear hat functions,
  general capacitance matrices, and periodic/defect dimer chains.
- Section 3: corner-perturbed tridiagonal `2`-Toeplitz matrices, scaled Chebyshev polynomials in
  `ℝ[X]`, auxiliary Chebyshev-type recurrences, and explicit candidate eigenvector profiles.
- Section 4: the `2 × 2` Floquet–Bloch dimer symbol, asymptotic spectral bulk and band gap, and
  exponentially localised interface eigenmodes and eigenvectors.
-/

public section

namespace Papers.arxiv_2312_09667

open Filter Matrix Polynomial Topology
open scoped BigOperators

/-! ## Section 2: Resonator Chain Geometry and Coupled 1D Helmholtz System -/

/-- Geometry of a one-dimensional chain of `N` identically sized resonators of length `ell > 0`
separated by positive spacings `spacing i > 0`, anchored at `0` at the left endpoint of the
first resonator. -/
@[ext]
structure ResonatorChain (N : ℕ) where
  /-- Common length of every resonator in the chain. -/
  ell : ℝ
  /-- Positivity of the resonator length. -/
  hell : 0 < ell
  /-- Spacing between consecutive resonators. -/
  spacing : Fin (N - 1) → ℝ
  /-- Positivity of every inter-resonator spacing. -/
  hspacing : ∀ i, 0 < spacing i

/-- Left endpoint of the `i`-th resonator, anchored at `0` for `i = 0`. -/
noncomputable def ResonatorChain.xL {N : ℕ} (c : ResonatorChain N) (i : Fin N) : ℝ :=
  (i.1 : ℝ) * c.ell + ∑ j : Fin (N - 1), if j.1 < i.1 then c.spacing j else 0

/-- Right endpoint of the `i`-th resonator. -/
noncomputable def ResonatorChain.xR {N : ℕ} (c : ResonatorChain N) (i : Fin N) : ℝ :=
  c.xL i + c.ell

theorem ResonatorChain.xL_def {N : ℕ} (c : ResonatorChain N) :
    c.xL = fun i ↦ (i.1 : ℝ) * c.ell +
      ∑ j : Fin (N - 1), if j.1 < i.1 then c.spacing j else 0 := by rfl

theorem ResonatorChain.xR_def {N : ℕ} (c : ResonatorChain N) :
    c.xR = fun i ↦ c.xL i + c.ell := by rfl

theorem ResonatorChain.xL_apply {N : ℕ} (c : ResonatorChain N) (i : Fin N) :
    c.xL i = (i.1 : ℝ) * c.ell +
      ∑ j : Fin (N - 1), if j.1 < i.1 then c.spacing j else 0 := by rfl

theorem ResonatorChain.xR_apply {N : ℕ} (c : ResonatorChain N) (i : Fin N) :
    c.xR i = c.xL i + c.ell := by rfl

@[simp]
theorem ResonatorChain.xL_zero {N : ℕ} (c : ResonatorChain N) (hN : 0 < N) :
    c.xL ⟨0, hN⟩ = 0 := by
  simp [ResonatorChain.xL_apply]

@[simp]
theorem ResonatorChain.xR_sub_xL {N : ℕ} (c : ResonatorChain N) (i : Fin N) :
    c.xR i - c.xL i = c.ell := by
  simp [ResonatorChain.xR_apply]

@[simp]
theorem ResonatorChain.xL_succ_sub_xR {N : ℕ} (c : ResonatorChain N) (i : Fin (N - 1)) :
    c.xL ⟨i.1 + 1, by have := i.2; omega⟩ -
      c.xR ⟨i.1, by have := i.2; omega⟩ = c.spacing i := by
  have hsum :
      (∑ j : Fin (N - 1), if j.1 < i.1 + 1 then c.spacing j else 0) -
        (∑ j : Fin (N - 1), if j.1 < i.1 then c.spacing j else 0) =
      ∑ j : Fin (N - 1), if j = i then c.spacing i else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp
    · have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
      have hiff : j.1 < i.1 + 1 ↔ j.1 < i.1 := by omega
      simp [hj, hiff]
  simp only [ResonatorChain.xR_apply, ResonatorChain.xL_apply, Nat.cast_add, Nat.cast_one]
  linarith [hsum, Fintype.sum_ite_eq' i (fun _ ↦ c.spacing i)]

theorem ResonatorChain.xL_lt_xR {N : ℕ} (c : ResonatorChain N) (i : Fin N) :
    c.xL i < c.xR i := by
  linarith [c.hell, c.xR_apply i]

theorem ResonatorChain.xR_lt_xL_succ {N : ℕ} (c : ResonatorChain N) (i : Fin (N - 1)) :
    c.xR ⟨i.1, by have := i.2; omega⟩ < c.xL ⟨i.1 + 1, by have := i.2; omega⟩ := by
  linarith [c.hspacing i, c.xL_succ_sub_xR i]

theorem ResonatorChain.xR_lt_xL_of_lt {N : ℕ} (c : ResonatorChain N) {i j : Fin N}
    (hij : i < j) : c.xR i < c.xL j := by
  have hij_lt : i.1 < j.1 := hij
  have hjN : j.1 < N := j.2
  let i₀ : Fin (N - 1) := ⟨i.1, by omega⟩
  have hle_ell : 0 ≤ ((j.1 : ℝ) - (i.1 : ℝ) - 1) * c.ell := by
    have h1 : (0 : ℝ) ≤ (j.1 : ℝ) - (i.1 : ℝ) - 1 := by
      have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij_lt
      linarith
    exact mul_nonneg h1 c.hell.le
  have hsum_diff :
      (∑ k : Fin (N - 1), if k.1 < j.1 then c.spacing k else 0) -
        (∑ k : Fin (N - 1), if k.1 < i.1 then c.spacing k else 0) =
      ∑ k : Fin (N - 1), if i.1 ≤ k.1 ∧ k.1 < j.1 then c.spacing k else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hkj hki hmid <;> first | omega | ring
  have hsum_pos :
      c.spacing i₀ ≤ ∑ k : Fin (N - 1), if i.1 ≤ k.1 ∧ k.1 < j.1 then c.spacing k else 0 := by
    have hterm : (if i.1 ≤ i₀.1 ∧ i₀.1 < j.1 then c.spacing i₀ else 0) = c.spacing i₀ := by
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨le_rfl, hij_lt⟩
    rw [← hterm]
    refine Finset.single_le_sum
      (f := fun k : Fin (N - 1) ↦ if i.1 ≤ k.1 ∧ k.1 < j.1 then c.spacing k else 0)
      (fun k _ ↦ ?_) (Finset.mem_univ i₀)
    split_ifs
    · exact (c.hspacing k).le
    · exact le_rfl
  have hsub : c.xL j - c.xR i = ((j.1 : ℝ) - (i.1 : ℝ) - 1) * c.ell +
      ((∑ k : Fin (N - 1), if k.1 < j.1 then c.spacing k else 0) -
        (∑ k : Fin (N - 1), if k.1 < i.1 then c.spacing k else 0)) := by
    simp only [ResonatorChain.xR_apply, ResonatorChain.xL_apply]
    ring
  linarith [c.hspacing i₀]

/-- Open interval occupied by the `i`-th resonator. -/
noncomputable def ResonatorChain.resonatorInterval {N : ℕ} (c : ResonatorChain N)
    (i : Fin N) : Set ℝ :=
  Set.Ioo (c.xL i) (c.xR i)

theorem ResonatorChain.resonatorInterval_def {N : ℕ} (c : ResonatorChain N) :
    c.resonatorInterval = fun i ↦ Set.Ioo (c.xL i) (c.xR i) := by rfl

@[simp]
theorem ResonatorChain.resonatorInterval_apply {N : ℕ} (c : ResonatorChain N) (i : Fin N) :
    c.resonatorInterval i = Set.Ioo (c.xL i) (c.xR i) := by rfl

theorem ResonatorChain.pairwise_disjoint_resonatorInterval {N : ℕ} (c : ResonatorChain N) :
    Pairwise (Function.onFun Disjoint c.resonatorInterval) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hxi.2, hxj.1, c.xR_lt_xL_of_lt hlt]
  · exact hij rfl
  · linarith [hxj.2, hxi.1, c.xR_lt_xL_of_lt hgt]

/-- Union of the open resonator intervals. -/
noncomputable def ResonatorChain.resonatorSet {N : ℕ} (c : ResonatorChain N) : Set ℝ :=
  ⋃ i : Fin N, Set.Ioo (c.xL i) (c.xR i)

/-- Open exterior complement of the closed resonators. -/
noncomputable def ResonatorChain.exteriorSet {N : ℕ} (c : ResonatorChain N) : Set ℝ :=
  (⋃ i : Fin N, Set.Icc (c.xL i) (c.xR i))ᶜ

theorem ResonatorChain.resonatorSet_def {N : ℕ} (c : ResonatorChain N) :
    c.resonatorSet = ⋃ i : Fin N, Set.Ioo (c.xL i) (c.xR i) := by rfl

theorem ResonatorChain.exteriorSet_def {N : ℕ} (c : ResonatorChain N) :
    c.exteriorSet = (⋃ i : Fin N, Set.Icc (c.xL i) (c.xR i))ᶜ := by rfl

/-- Positive bulk moduli and densities inside the resonators and in the background medium. -/
@[ext]
structure MaterialParams where
  /-- Bulk modulus inside the resonators. -/
  kappaB : ℝ
  /-- Density inside the resonators. -/
  rhoB : ℝ
  /-- Bulk modulus in the background medium. -/
  kappa : ℝ
  /-- Density in the background medium. -/
  rho : ℝ
  /-- Positivity of resonator bulk modulus. -/
  hkappaB : 0 < kappaB
  /-- Positivity of resonator density. -/
  hrhoB : 0 < rhoB
  /-- Positivity of background bulk modulus. -/
  hkappa : 0 < kappa
  /-- Positivity of background density. -/
  hrho : 0 < rho

/-- Wave speed inside the resonators. -/
noncomputable def MaterialParams.waveSpeedB (m : MaterialParams) : ℝ :=
  Real.sqrt (m.kappaB / m.rhoB)

/-- Wave speed in the background medium. -/
noncomputable def MaterialParams.waveSpeed (m : MaterialParams) : ℝ :=
  Real.sqrt (m.kappa / m.rho)

/-- High-contrast density ratio `δ = ρ_b / ρ`. -/
noncomputable def MaterialParams.densityContrast (m : MaterialParams) : ℝ :=
  m.rhoB / m.rho

/-- Piecewise-constant bulk modulus field `κ(x)`. -/
noncomputable def MaterialParams.kappaField {N : ℕ} (m : MaterialParams)
    (c : ResonatorChain N) (x : ℝ) : ℝ :=
  @ite _ (x ∈ c.resonatorSet) (Classical.propDecidable _) m.kappaB m.kappa

/-- Piecewise-constant density field `ρ(x)`. -/
noncomputable def MaterialParams.rhoField {N : ℕ} (m : MaterialParams)
    (c : ResonatorChain N) (x : ℝ) : ℝ :=
  @ite _ (x ∈ c.resonatorSet) (Classical.propDecidable _) m.rhoB m.rho

@[simp]
theorem MaterialParams.kappaField_of_mem {N : ℕ} (m : MaterialParams) (c : ResonatorChain N)
    {x : ℝ} (hx : x ∈ c.resonatorSet) : m.kappaField c x = m.kappaB := by
  dsimp only [MaterialParams.kappaField]
  split_ifs
  rfl

@[simp]
theorem MaterialParams.kappaField_of_not_mem {N : ℕ} (m : MaterialParams) (c : ResonatorChain N)
    {x : ℝ} (hx : x ∉ c.resonatorSet) : m.kappaField c x = m.kappa := by
  dsimp only [MaterialParams.kappaField]
  split_ifs
  rfl

@[simp]
theorem MaterialParams.rhoField_of_mem {N : ℕ} (m : MaterialParams) (c : ResonatorChain N)
    {x : ℝ} (hx : x ∈ c.resonatorSet) : m.rhoField c x = m.rhoB := by
  dsimp only [MaterialParams.rhoField]
  split_ifs
  rfl

@[simp]
theorem MaterialParams.rhoField_of_not_mem {N : ℕ} (m : MaterialParams) (c : ResonatorChain N)
    {x : ℝ} (hx : x ∉ c.resonatorSet) : m.rhoField c x = m.rho := by
  dsimp only [MaterialParams.rhoField]
  split_ifs
  rfl

@[simp]
theorem MaterialParams.waveSpeedB_apply (m : MaterialParams) :
    m.waveSpeedB = Real.sqrt (m.kappaB / m.rhoB) := by rfl

@[simp]
theorem MaterialParams.waveSpeed_apply (m : MaterialParams) :
    m.waveSpeed = Real.sqrt (m.kappa / m.rho) := by rfl

@[simp]
theorem MaterialParams.densityContrast_apply (m : MaterialParams) :
    m.densityContrast = m.rhoB / m.rho := by rfl

theorem MaterialParams.waveSpeedB_pos (m : MaterialParams) : 0 < m.waveSpeedB :=
  Real.sqrt_pos.mpr (div_pos m.hkappaB m.hrhoB)

theorem MaterialParams.waveSpeed_pos (m : MaterialParams) : 0 < m.waveSpeed :=
  Real.sqrt_pos.mpr (div_pos m.hkappa m.hrho)

theorem MaterialParams.densityContrast_pos (m : MaterialParams) : 0 < m.densityContrast :=
  div_pos m.hrhoB m.hrho

/-- Classical solution of the coupled one-dimensional Helmholtz system with continuity,
high-contrast flux transmission across resonator boundaries, and outgoing Sommerfeld radiation
conditions on the two exterior half-lines. -/
def IsHelmholtzSolution {N : ℕ} (c : ResonatorChain N) (v vB δ : ℝ) (ω : ℂ)
    (u : ℝ → ℂ) : Prop :=
  (∀ x ∈ c.exteriorSet, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      deriv (deriv u) x + (ω / (v : ℂ)) ^ 2 * u x = 0) ∧
  (∀ x ∈ c.resonatorSet, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      deriv (deriv u) x + (ω / (vB : ℂ)) ^ 2 * u x = 0) ∧
  Continuous u ∧
  (∀ i : Fin N, ∃ dL dR : ℂ,
      Tendsto (deriv u) (nhdsWithin (c.xL i) (Set.Iio (c.xL i))) (nhds dL) ∧
      Tendsto (deriv u) (nhdsWithin (c.xL i) (Set.Ioi (c.xL i))) (nhds dR) ∧
      dR - (δ : ℂ) * dL = 0) ∧
  (∀ i : Fin N, ∃ dL dR : ℂ,
      Tendsto (deriv u) (nhdsWithin (c.xR i) (Set.Iio (c.xR i))) (nhds dL) ∧
      Tendsto (deriv u) (nhdsWithin (c.xR i) (Set.Ioi (c.xR i))) (nhds dR) ∧
      (δ : ℂ) * dR - dL = 0) ∧
  (∀ hN : 0 < N,
      (∀ x < c.xL ⟨0, hN⟩, -deriv u x - Complex.I * (ω / (v : ℂ)) * u x = 0) ∧
      (∀ x > c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
        deriv u x - Complex.I * (ω / (v : ℂ)) * u x = 0))

theorem IsHelmholtzSolution.def {N : ℕ} (c : ResonatorChain N) (v vB δ : ℝ) (ω : ℂ)
    (u : ℝ → ℂ) :
    IsHelmholtzSolution c v vB δ ω u =
      ((∀ x ∈ c.exteriorSet, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          deriv (deriv u) x + (ω / (v : ℂ)) ^ 2 * u x = 0) ∧
      (∀ x ∈ c.resonatorSet, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          deriv (deriv u) x + (ω / (vB : ℂ)) ^ 2 * u x = 0) ∧
      Continuous u ∧
      (∀ i : Fin N, ∃ dL dR : ℂ,
          Tendsto (deriv u) (nhdsWithin (c.xL i) (Set.Iio (c.xL i))) (nhds dL) ∧
          Tendsto (deriv u) (nhdsWithin (c.xL i) (Set.Ioi (c.xL i))) (nhds dR) ∧
          dR - (δ : ℂ) * dL = 0) ∧
      (∀ i : Fin N, ∃ dL dR : ℂ,
          Tendsto (deriv u) (nhdsWithin (c.xR i) (Set.Iio (c.xR i))) (nhds dL) ∧
          Tendsto (deriv u) (nhdsWithin (c.xR i) (Set.Ioi (c.xR i))) (nhds dR) ∧
          (δ : ℂ) * dR - dL = 0) ∧
      (∀ hN : 0 < N,
          (∀ x < c.xL ⟨0, hN⟩, -deriv u x - Complex.I * (ω / (v : ℂ)) * u x = 0) ∧
          (∀ x > c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
            deriv u x - Complex.I * (ω / (v : ℂ)) * u x = 0))) := by rfl

@[simp]
theorem isHelmholtzSolution_iff {N : ℕ} (c : ResonatorChain N) (v vB δ : ℝ) (ω : ℂ)
    (u : ℝ → ℂ) :
    IsHelmholtzSolution c v vB δ ω u ↔
      (∀ x ∈ c.exteriorSet, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          deriv (deriv u) x + (ω / (v : ℂ)) ^ 2 * u x = 0) ∧
      (∀ x ∈ c.resonatorSet, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          deriv (deriv u) x + (ω / (vB : ℂ)) ^ 2 * u x = 0) ∧
      Continuous u ∧
      (∀ i : Fin N, ∃ dL dR : ℂ,
          Tendsto (deriv u) (nhdsWithin (c.xL i) (Set.Iio (c.xL i))) (nhds dL) ∧
          Tendsto (deriv u) (nhdsWithin (c.xL i) (Set.Ioi (c.xL i))) (nhds dR) ∧
          dR - (δ : ℂ) * dL = 0) ∧
      (∀ i : Fin N, ∃ dL dR : ℂ,
          Tendsto (deriv u) (nhdsWithin (c.xR i) (Set.Iio (c.xR i))) (nhds dL) ∧
          Tendsto (deriv u) (nhdsWithin (c.xR i) (Set.Ioi (c.xR i))) (nhds dR) ∧
          (δ : ℂ) * dR - dL = 0) ∧
      (∀ hN : 0 < N,
          (∀ x < c.xL ⟨0, hN⟩, -deriv u x - Complex.I * (ω / (v : ℂ)) * u x = 0) ∧
          (∀ x > c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
            deriv u x - Complex.I * (ω / (v : ℂ)) * u x = 0)) := by rfl

/-- A frequency family `δ ↦ ω(δ)` is a subwavelength resonance if for small `δ > 0` it admits a
non-trivial coupled Helmholtz mode and satisfies `ω(δ) → 0` as `δ → 0⁺`. -/
def IsSubwavelengthResonance {N : ℕ} (c : ResonatorChain N) (mat : MaterialParams)
    (ω : ℝ → ℂ) : Prop :=
  (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
    ∃ u : ℝ → ℂ, u ≠ 0 ∧ IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) u) ∧
  Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

@[simp]
theorem isSubwavelengthResonance_iff {N : ℕ} (c : ResonatorChain N) (mat : MaterialParams)
    (ω : ℝ → ℂ) :
    IsSubwavelengthResonance c mat ω ↔
      (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        ∃ u : ℝ → ℂ, u ≠ 0 ∧ IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) u) ∧
      Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Compactly supported piecewise-linear hat function equal to `1` on the `j`-th resonator and
interpolating linearly across the adjacent spacing intervals. -/
noncomputable def hatBasis {N : ℕ} (c : ResonatorChain N) (j : Fin N) (x : ℝ) : ℝ :=
  if c.xL j ≤ x ∧ x ≤ c.xR j then 1
  else if hjL : 0 < j.1 then
    if c.xR ⟨j.1 - 1, by omega⟩ < x ∧ x < c.xL j then
      (x - c.xR ⟨j.1 - 1, by omega⟩) / c.spacing ⟨j.1 - 1, by omega⟩
    else if hjR : j.1 + 1 < N then
      if c.xR j < x ∧ x < c.xL ⟨j.1 + 1, hjR⟩ then
        (c.xL ⟨j.1 + 1, hjR⟩ - x) / c.spacing ⟨j.1, by omega⟩
      else 0
    else 0
  else if hjR : j.1 + 1 < N then
    if c.xR j < x ∧ x < c.xL ⟨j.1 + 1, hjR⟩ then
      (c.xL ⟨j.1 + 1, hjR⟩ - x) / c.spacing ⟨j.1, by omega⟩
    else 0
  else 0

/-- Extended piecewise-linear capacitance potential agreeing with `hatBasis` between the first
and last resonators and constant `1` on the exterior half-line adjacent to an endpoint
resonator. -/
noncomputable def extendedHatBasis {N : ℕ} (c : ResonatorChain N) (j : Fin N) (x : ℝ) : ℝ :=
  if j.1 = 0 ∧ x < c.xL j then 1
  else if j.1 + 1 = N ∧ c.xR j < x then 1
  else hatBasis c j x

theorem hatBasis_apply {N : ℕ} (c : ResonatorChain N) (j : Fin N) (x : ℝ) :
    hatBasis c j x =
      if c.xL j ≤ x ∧ x ≤ c.xR j then 1
      else if hjL : 0 < j.1 then
        if c.xR ⟨j.1 - 1, by have := j.2; omega⟩ < x ∧ x < c.xL j then
          (x - c.xR ⟨j.1 - 1, by have := j.2; omega⟩) / c.spacing ⟨j.1 - 1, by have := j.2; omega⟩
        else if hjR : j.1 + 1 < N then
          if c.xR j < x ∧ x < c.xL ⟨j.1 + 1, hjR⟩ then
            (c.xL ⟨j.1 + 1, hjR⟩ - x) / c.spacing ⟨j.1, by omega⟩
          else 0
        else 0
      else if hjR : j.1 + 1 < N then
        if c.xR j < x ∧ x < c.xL ⟨j.1 + 1, hjR⟩ then
          (c.xL ⟨j.1 + 1, hjR⟩ - x) / c.spacing ⟨j.1, by omega⟩
        else 0
      else 0 := by rfl

theorem extendedHatBasis_apply {N : ℕ} (c : ResonatorChain N) (j : Fin N) (x : ℝ) :
    extendedHatBasis c j x =
      if j.1 = 0 ∧ x < c.xL j then 1
      else if j.1 + 1 = N ∧ c.xR j < x then 1
      else hatBasis c j x := by rfl

theorem hatBasis_of_mem_Icc {N : ℕ} (c : ResonatorChain N) (j : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (c.xL j) (c.xR j)) : hatBasis c j x = 1 := by
  dsimp only [hatBasis]
  split_ifs with h
  · rfl
  all_goals exact (h ⟨hx.1, hx.2⟩).elim

theorem extendedHatBasis_of_mem_Icc {N : ℕ} (c : ResonatorChain N) (j : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (c.xL j) (c.xR j)) : extendedHatBasis c j x = 1 := by
  dsimp only [extendedHatBasis]
  split_ifs with hL hR
  · linarith [hx.1, hL.2]
  · linarith [hx.2, hR.2]
  · exact hatBasis_of_mem_Icc c j hx

/-! ## Section 2: General, Periodic, and Defect Capacitance Matrices -/

/-- General `N × N` tridiagonal capacitance matrix associated with spacings `s`. -/
noncomputable def capacitanceMatrix {N : ℕ} (s : Fin (N - 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (if h1 : 0 < i.1 then (s ⟨i.1 - 1, by omega⟩)⁻¹ else 0) +
      (if h2 : i.1 < N - 1 then (s ⟨i.1, h2⟩)⁻¹ else 0)
    else if h12 : i.1 + 1 = j.1 then
      -(s ⟨i.1, by omega⟩)⁻¹
    else if h21 : j.1 + 1 = i.1 then
      -(s ⟨j.1, by omega⟩)⁻¹
    else 0

theorem capacitanceMatrix_def {N : ℕ} (s : Fin (N - 1) → ℝ) :
    capacitanceMatrix s = Matrix.of fun i j ↦
      if i = j then
        (if h1 : 0 < i.1 then (s ⟨i.1 - 1, by omega⟩)⁻¹ else 0) +
        (if h2 : i.1 < N - 1 then (s ⟨i.1, h2⟩)⁻¹ else 0)
      else if h12 : i.1 + 1 = j.1 then
        -(s ⟨i.1, by omega⟩)⁻¹
      else if h21 : j.1 + 1 = i.1 then
        -(s ⟨j.1, by omega⟩)⁻¹
      else 0 := by rfl

@[simp]
theorem capacitanceMatrix_apply {N : ℕ} (s : Fin (N - 1) → ℝ) (i j : Fin N) :
    capacitanceMatrix s i j =
      if i = j then
        (if h1 : 0 < i.1 then (s ⟨i.1 - 1, by omega⟩)⁻¹ else 0) +
        (if h2 : i.1 < N - 1 then (s ⟨i.1, h2⟩)⁻¹ else 0)
      else if h12 : i.1 + 1 = j.1 then
        -(s ⟨i.1, by omega⟩)⁻¹
      else if h21 : j.1 + 1 = i.1 then
        -(s ⟨j.1, by omega⟩)⁻¹
      else 0 := by rfl

theorem capacitanceMatrix_diag {N : ℕ} (s : Fin (N - 1) → ℝ) (i : Fin N) :
    capacitanceMatrix s i i =
      (if h1 : 0 < i.1 then (s ⟨i.1 - 1, by omega⟩)⁻¹ else 0) +
      (if h2 : i.1 < N - 1 then (s ⟨i.1, h2⟩)⁻¹ else 0) := by
  simp [capacitanceMatrix_apply]

theorem capacitanceMatrix_superdiag {N : ℕ} (s : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    capacitanceMatrix s ⟨i.1, by have := i.2; omega⟩ ⟨i.1 + 1, by have := i.2; omega⟩ =
      -(s i)⁻¹ := by
  have hi := i.2
  have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + 1, by omega⟩ := by
    intro h
    have hval : i.1 = i.1 + 1 := congrArg Fin.val h
    omega
  simp [capacitanceMatrix_apply, hne]

theorem capacitanceMatrix_subdiag {N : ℕ} (s : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    capacitanceMatrix s ⟨i.1 + 1, by have := i.2; omega⟩ ⟨i.1, by have := i.2; omega⟩ =
      -(s i)⁻¹ := by
  have hi := i.2
  have hne : (⟨i.1 + 1, by omega⟩ : Fin N) ≠ ⟨i.1, by omega⟩ := by
    intro h
    have hval : i.1 + 1 = i.1 := congrArg Fin.val h
    omega
  have hnot : ¬ (i.1 + 1 + 1 = i.1) := by omega
  simp [capacitanceMatrix_apply, hne, hnot]

theorem capacitanceMatrix_eq_zero_of_dist {N : ℕ} (s : Fin (N - 1) → ℝ) {i j : Fin N}
    (h1 : i ≠ j) (h2 : i.1 + 1 ≠ j.1) (h3 : j.1 + 1 ≠ i.1) :
    capacitanceMatrix s i j = 0 := by
  simp [capacitanceMatrix_apply, h1, h2, h3]

private def edgeDiffVec {N : ℕ} (e : Fin (N - 1)) (i : Fin N) : ℝ :=
  (if i.1 = e.1 then 1 else 0) - (if i.1 = e.1 + 1 then 1 else 0)

private theorem edgeDiffVec_dotProduct {N : ℕ} (e : Fin (N - 1)) (v : Fin N → ℝ) :
    edgeDiffVec e ⬝ᵥ v = v ⟨e.1, by have := e.2; omega⟩ - v ⟨e.1 + 1, by have := e.2; omega⟩ := by
  have he := e.2
  simp only [dotProduct, edgeDiffVec, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  congr 1
  · refine (Finset.sum_eq_single (⟨e.1, by omega⟩ : Fin N) (fun b _ hb ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
    split_ifs with h
    · exfalso; exact hb (Fin.ext h)
    · rfl
  · refine (Finset.sum_eq_single (⟨e.1 + 1, by omega⟩ : Fin N) (fun b _ hb ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
    split_ifs with h
    · exfalso; exact hb (Fin.ext h)
    · rfl

private theorem capacitanceMatrix_eq_sum_vecMulVec {N : ℕ} (s : Fin (N - 1) → ℝ) :
    capacitanceMatrix s =
      ∑ e : Fin (N - 1), (s e)⁻¹ • Matrix.vecMulVec (edgeDiffVec e) (edgeDiffVec e) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [capacitanceMatrix_diag]
    have hsq : ∀ e : Fin (N - 1),
        (s e)⁻¹ * (edgeDiffVec e i * edgeDiffVec e i) =
          (if e.1 + 1 = i.1 then (s e)⁻¹ else 0) + (if e.1 = i.1 then (s e)⁻¹ else 0) := by
      intro e
      simp only [edgeDiffVec]
      split_ifs <;> first | omega | ring
    simp_rw [hsq, Finset.sum_add_distrib]
    congr 1
    · split_ifs with h1
      · symm
        refine (Finset.sum_eq_single (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (N - 1))
          (fun e _ he ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
        · split_ifs with h
          · exfalso; exact he (Fin.ext (by dsimp; omega))
          · rfl
        · split_ifs with h
          · rfl
          · exfalso; dsimp at h; omega
      · symm
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        split_ifs with h
        · omega
        · rfl
    · split_ifs with h2
      · symm
        refine (Finset.sum_eq_single (⟨i.1, h2⟩ : Fin (N - 1))
          (fun e _ he ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
        · split_ifs with h
          · exfalso; exact he (Fin.ext h)
          · rfl
        · simp
      · symm
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        split_ifs with h
        · exfalso; have := e.2; omega
        · rfl
  · by_cases h12 : i.1 + 1 = j.1
    · have hi : i.1 < N - 1 := by have := j.2; omega
      rw [capacitanceMatrix_apply]
      split_ifs
      symm
      refine (Finset.sum_eq_single (⟨i.1, hi⟩ : Fin (N - 1)) (fun e _ he ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      · have heval : e.1 ≠ i.1 := fun h ↦ he (Fin.ext h)
        simp only [edgeDiffVec]
        split_ifs <;> first | omega | ring
      · simp only [edgeDiffVec]
        split_ifs <;> first | omega | ring
    · by_cases h21 : j.1 + 1 = i.1
      · have hj : j.1 < N - 1 := by have := i.2; omega
        rw [capacitanceMatrix_apply]
        split_ifs
        symm
        refine (Finset.sum_eq_single (⟨j.1, hj⟩ : Fin (N - 1)) (fun e _ he ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
        · have heval : e.1 ≠ j.1 := fun h ↦ he (Fin.ext h)
          simp only [edgeDiffVec]
          split_ifs <;> first | omega | ring
        · simp only [edgeDiffVec]
          split_ifs <;> first | omega | ring
      · rw [capacitanceMatrix_eq_zero_of_dist s hij h12 h21]
        symm
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hne_ij : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp only [edgeDiffVec]
        split_ifs <;> first | omega | ring

theorem isSymm_capacitanceMatrix {N : ℕ} (s : Fin (N - 1) → ℝ) :
    (capacitanceMatrix s).IsSymm := by
  rw [capacitanceMatrix_eq_sum_vecMulVec]
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

theorem isHermitian_capacitanceMatrix {N : ℕ} (s : Fin (N - 1) → ℝ) :
    (capacitanceMatrix s).IsHermitian := by
  ext i j
  simpa using congrArg (fun M ↦ M i j) (isSymm_capacitanceMatrix s)

@[simp]
theorem capacitanceMatrix_mulVec_one {N : ℕ} (s : Fin (N - 1) → ℝ) :
    capacitanceMatrix s *ᵥ 1 = 0 := by
  rw [capacitanceMatrix_eq_sum_vecMulVec, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, edgeDiffVec_dotProduct]
  simp

theorem dotProduct_capacitanceMatrix_mulVec {N : ℕ} (s : Fin (N - 1) → ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ (capacitanceMatrix s *ᵥ v) =
      ∑ i : Fin (N - 1),
        (s i)⁻¹ * (v ⟨i.1, by have := i.2; omega⟩ - v ⟨i.1 + 1, by have := i.2; omega⟩) ^ 2 := by
  rw [capacitanceMatrix_eq_sum_vecMulVec, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_comm v (edgeDiffVec e), edgeDiffVec_dotProduct]
  simp [sq, smul_eq_mul]

theorem posSemidef_capacitanceMatrix {N : ℕ} {s : Fin (N - 1) → ℝ} (hs : ∀ i, 0 < s i) :
    (capacitanceMatrix s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_capacitanceMatrix s)
    fun x ↦ ?_
  simp only [star_trivial, dotProduct_capacitanceMatrix_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hs i).le) (sq_nonneg _)

/-- Intra-dimer coupling parameter `β₁ = -s₁⁻¹`. -/
noncomputable def beta1 (s₁ : ℝ) : ℝ := -s₁⁻¹

/-- Inter-dimer coupling parameter `β₂ = -s₂⁻¹`. -/
noncomputable def beta2 (s₂ : ℝ) : ℝ := -s₂⁻¹

/-- Interior diagonal capacitance entry `α = s₁⁻¹ + s₂⁻¹`. -/
noncomputable def alphaParam (s₁ s₂ : ℝ) : ℝ := s₁⁻¹ + s₂⁻¹

/-- Defect-site diagonal capacitance entry `η = 2 s₂⁻¹`. -/
noncomputable def etaParam (s₂ : ℝ) : ℝ := 2 * s₂⁻¹

/-- Boundary diagonal capacitance entry `α̃ = s₁⁻¹`. -/
noncomputable def alphaTilde (s₁ : ℝ) : ℝ := s₁⁻¹

@[simp] theorem beta1_apply (s₁ : ℝ) : beta1 s₁ = -s₁⁻¹ := by rfl
@[simp] theorem beta2_apply (s₂ : ℝ) : beta2 s₂ = -s₂⁻¹ := by rfl
@[simp] theorem alphaParam_apply (s₁ s₂ : ℝ) : alphaParam s₁ s₂ = s₁⁻¹ + s₂⁻¹ := by rfl
@[simp] theorem etaParam_apply (s₂ : ℝ) : etaParam s₂ = 2 * s₂⁻¹ := by rfl
@[simp] theorem alphaTilde_apply (s₁ : ℝ) : alphaTilde s₁ = s₁⁻¹ := by rfl

/-- Spacings of the SSH-like dimer chain with a central geometric defect (`4m` spacings for
`4m + 1` resonators). -/
def defectDimerSpacings (m : ℕ) (s₁ s₂ : ℝ) (i : Fin (4 * m)) : ℝ :=
  if i.1 < 2 * m then
    if Even i.1 then s₁ else s₂
  else
    if Even i.1 then s₂ else s₁

theorem defectDimerSpacings_def (m : ℕ) (s₁ s₂ : ℝ) :
    defectDimerSpacings m s₁ s₂ = fun i ↦
      if i.1 < 2 * m then (if Even i.1 then s₁ else s₂)
      else (if Even i.1 then s₂ else s₁) := by rfl

@[simp]
theorem defectDimerSpacings_apply (m : ℕ) (s₁ s₂ : ℝ) (i : Fin (4 * m)) :
    defectDimerSpacings m s₁ s₂ i =
      if i.1 < 2 * m then (if Even i.1 then s₁ else s₂)
      else (if Even i.1 then s₂ else s₁) := by rfl

theorem defectDimerSpacings_pos {m : ℕ} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (i : Fin (4 * m)) : 0 < defectDimerSpacings m s₁ s₂ i := by
  simp only [defectDimerSpacings_apply]
  split_ifs <;> assumption

theorem defectDimerSpacings_rev (m : ℕ) (s₁ s₂ : ℝ) (i : Fin (4 * m)) :
    defectDimerSpacings m s₁ s₂ i.rev = defectDimerSpacings m s₁ s₂ i := by
  simp only [defectDimerSpacings_apply, Fin.val_rev]
  have hi : i.1 < 4 * m := i.2
  have heven : Even (4 * m - (i.1 + 1)) ↔ ¬ Even i.1 := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  by_cases hlt : i.1 < 2 * m
  · have hge : ¬ (4 * m - (i.1 + 1) < 2 * m) := by omega
    by_cases he : Even i.1 <;> simp [hlt, hge, he, heven]
  · have hlt' : 4 * m - (i.1 + 1) < 2 * m := by omega
    by_cases he : Even i.1 <;> simp [hlt, hlt', he, heven]

/-- Capacitance matrix `(4m + 1) × (4m + 1)` of the dimer chain with a central defect. -/
noncomputable def defectCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ) :
    Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ :=
  capacitanceMatrix (defectDimerSpacings m s₁ s₂)

theorem defectCapacitanceMatrix_def (m : ℕ) (s₁ s₂ : ℝ) :
    defectCapacitanceMatrix m s₁ s₂ = capacitanceMatrix (defectDimerSpacings m s₁ s₂) := by rfl

/-- Alternating spacings `(s₁, s₂, s₁, ...)` of a defectless periodic dimer chain of `2m`
resonators. -/
def periodicDimerSpacings (m : ℕ) (s₁ s₂ : ℝ) (i : Fin (2 * m - 1)) : ℝ :=
  if Even i.1 then s₁ else s₂

theorem periodicDimerSpacings_def (m : ℕ) (s₁ s₂ : ℝ) :
    periodicDimerSpacings m s₁ s₂ = fun i ↦ if Even i.1 then s₁ else s₂ := by rfl

@[simp]
theorem periodicDimerSpacings_apply (m : ℕ) (s₁ s₂ : ℝ) (i : Fin (2 * m - 1)) :
    periodicDimerSpacings m s₁ s₂ i = if Even i.1 then s₁ else s₂ := by rfl

/-- Capacitance matrix `2m × 2m` of a defectless periodic dimer chain. -/
noncomputable def periodicCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  capacitanceMatrix (periodicDimerSpacings m s₁ s₂)

theorem periodicCapacitanceMatrix_def (m : ℕ) (s₁ s₂ : ℝ) :
    periodicCapacitanceMatrix m s₁ s₂ =
      capacitanceMatrix (periodicDimerSpacings m s₁ s₂) := by rfl

/-- Antidiagonal reversal matrix `S` with `(S v)_i = v_{n - 1 - i}`. -/
def antiDiagMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = i.rev then 1 else 0

theorem antiDiagMatrix_def (n : ℕ) :
    antiDiagMatrix n = Matrix.of fun i j ↦ if j = i.rev then 1 else 0 := by rfl

@[simp]
theorem antiDiagMatrix_apply (n : ℕ) (i j : Fin n) :
    antiDiagMatrix n i j = if j = i.rev then 1 else 0 := by rfl

theorem antiDiagMatrix_apply_add (n : ℕ) (i j : Fin n) :
    antiDiagMatrix n i j = if i.1 + j.1 + 1 = n then 1 else 0 := by
  have hiff : j = i.rev ↔ i.1 + j.1 + 1 = n := by
    rw [Fin.ext_iff, Fin.val_rev]
    have := i.2
    omega
  simp [antiDiagMatrix_apply, hiff]

theorem isSymm_antiDiagMatrix (n : ℕ) : (antiDiagMatrix n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, antiDiagMatrix_apply_add]
  have : j.1 + i.1 + 1 = i.1 + j.1 + 1 := by omega
  rw [this]

@[simp]
theorem antiDiagMatrix_mulVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (antiDiagMatrix n *ᵥ v) i = v i.rev := by
  simp [Matrix.mulVec, dotProduct, antiDiagMatrix_apply]

theorem antiDiagMatrix_mul_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    antiDiagMatrix n * A * antiDiagMatrix n = A.submatrix Fin.rev Fin.rev := by
  ext i j
  have hleft : ∀ k : Fin n, (antiDiagMatrix n * A) i k = A i.rev k := fun k ↦ by
    simp [Matrix.mul_apply, antiDiagMatrix_apply]
  simp only [Matrix.mul_apply, hleft, antiDiagMatrix_apply, mul_ite, mul_one, mul_zero,
    Matrix.submatrix_apply]
  have hiff : ∀ k : Fin n, (j = k.rev) ↔ (k = j.rev) :=
    fun k ↦ ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp [hiff]

@[simp]
theorem antiDiagMatrix_mul_self (n : ℕ) :
    antiDiagMatrix n * antiDiagMatrix n = 1 := by
  have h := antiDiagMatrix_mul_mul (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [mul_one] at h
  rw [h]
  ext i j
  simp [Matrix.one_apply, Fin.rev_inj]

theorem capacitanceMatrix_submatrix_rev {N : ℕ} (s : Fin (N - 1) → ℝ) :
    (capacitanceMatrix s).submatrix Fin.rev Fin.rev = capacitanceMatrix (s ∘ Fin.rev) := by
  ext i j
  have hiN := i.2
  have hjN := j.2
  rw [Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [capacitanceMatrix_diag, capacitanceMatrix_diag, add_comm]
    congr 1
    · split_ifs with h2 h1
      · congr 1
        dsimp only [Function.comp_apply]
        congr 1
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      · rw [Fin.val_rev] at h2; omega
      · rw [Fin.val_rev] at h2; omega
      · rfl
    · split_ifs with h1 h2
      · congr 1
        dsimp only [Function.comp_apply]
        congr 1
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      · rw [Fin.val_rev] at h1; omega
      · rw [Fin.val_rev] at h1; omega
      · rfl
  · have hij' : i.rev ≠ j.rev := mt Fin.rev_inj.mp hij
    by_cases h12 : i.1 + 1 = j.1
    · let e₁ : Fin (N - 1) := ⟨i.1, by omega⟩
      let e₂ : Fin (N - 1) := ⟨(j.rev).1, by rw [Fin.val_rev]; omega⟩
      have hL : capacitanceMatrix s i.rev j.rev = -(s e₂)⁻¹ :=
        (congrArg₂ (capacitanceMatrix s)
          (Fin.ext (by simp only [e₂, Fin.val_rev]; omega)) (Fin.ext rfl)).trans
          (capacitanceMatrix_subdiag s e₂)
      have hR : capacitanceMatrix (s ∘ Fin.rev) i j = -((s ∘ Fin.rev) e₁)⁻¹ :=
        (congrArg₂ (capacitanceMatrix (s ∘ Fin.rev))
          (Fin.ext rfl) (Fin.ext h12.symm)).trans
          (capacitanceMatrix_superdiag (s ∘ Fin.rev) e₁)
      have he_eq : e₂ = e₁.rev := Fin.ext (by simp only [e₁, e₂, Fin.val_rev]; omega)
      rw [hL, hR]
      dsimp only [Function.comp_apply]
      rw [he_eq]
    · by_cases h21 : j.1 + 1 = i.1
      · let e₁ : Fin (N - 1) := ⟨j.1, by omega⟩
        let e₂ : Fin (N - 1) := ⟨(i.rev).1, by rw [Fin.val_rev]; omega⟩
        have hL : capacitanceMatrix s i.rev j.rev = -(s e₂)⁻¹ :=
          (congrArg₂ (capacitanceMatrix s)
            (Fin.ext rfl) (Fin.ext (by simp only [e₂, Fin.val_rev]; omega))).trans
            (capacitanceMatrix_superdiag s e₂)
        have hR : capacitanceMatrix (s ∘ Fin.rev) i j = -((s ∘ Fin.rev) e₁)⁻¹ :=
          (congrArg₂ (capacitanceMatrix (s ∘ Fin.rev))
            (Fin.ext h21.symm) (Fin.ext rfl)).trans
            (capacitanceMatrix_subdiag (s ∘ Fin.rev) e₁)
        have he_eq : e₂ = e₁.rev := Fin.ext (by simp only [e₁, e₂, Fin.val_rev]; omega)
        rw [hL, hR]
        dsimp only [Function.comp_apply]
        rw [he_eq]
      · have h12' : (i.rev).1 + 1 ≠ (j.rev).1 := by simp only [Fin.val_rev]; omega
        have h21' : (j.rev).1 + 1 ≠ (i.rev).1 := by simp only [Fin.val_rev]; omega
        rw [capacitanceMatrix_eq_zero_of_dist s hij' h12' h21',
          capacitanceMatrix_eq_zero_of_dist _ hij h12 h21]

@[simp]
theorem antiDiagMatrix_conj_defectCapacitanceMatrix (m : ℕ) (s₁ s₂ : ℝ) :
    antiDiagMatrix (4 * m + 1) * defectCapacitanceMatrix m s₁ s₂ * antiDiagMatrix (4 * m + 1) =
      defectCapacitanceMatrix m s₁ s₂ := by
  rw [antiDiagMatrix_mul_mul, defectCapacitanceMatrix_def, capacitanceMatrix_submatrix_rev]
  congr 1
  ext i
  exact defectDimerSpacings_rev m s₁ s₂ i

/-! ## Section 3: Corner-Perturbed 2-Toeplitz Matrices, Polynomials, and Candidate Eigenvectors -/

/-- Odd-size `(2k + 1) × (2k + 1)` corner-perturbed symmetric tridiagonal `2`-Toeplitz matrix. -/
def oddTwoToeplitz (k : ℕ) (a b α β₁ β₂ : ℝ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      α + (if i.1 = 0 then a else 0) + (if i.1 = 2 * k then b else 0)
    else if i.1 + 1 = j.1 then
      if Even i.1 then β₁ else β₂
    else if j.1 + 1 = i.1 then
      if Even j.1 then β₁ else β₂
    else 0

/-- Even-size `2k × 2k` corner-perturbed symmetric tridiagonal `2`-Toeplitz matrix. -/
def evenTwoToeplitz (k : ℕ) (a b α β₁ β₂ : ℝ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = 2 * k then b else 0)
    else if i.1 + 1 = j.1 then
      if Even i.1 then β₁ else β₂
    else if j.1 + 1 = i.1 then
      if Even j.1 then β₁ else β₂
    else 0

theorem oddTwoToeplitz_def (k : ℕ) (a b α β₁ β₂ : ℝ) :
    oddTwoToeplitz k a b α β₁ β₂ = Matrix.of fun i j ↦
      if i = j then α + (if i.1 = 0 then a else 0) + (if i.1 = 2 * k then b else 0)
      else if i.1 + 1 = j.1 then (if Even i.1 then β₁ else β₂)
      else if j.1 + 1 = i.1 then (if Even j.1 then β₁ else β₂)
      else 0 := by rfl

theorem evenTwoToeplitz_def (k : ℕ) (a b α β₁ β₂ : ℝ) :
    evenTwoToeplitz k a b α β₁ β₂ = Matrix.of fun i j ↦
      if i = j then α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = 2 * k then b else 0)
      else if i.1 + 1 = j.1 then (if Even i.1 then β₁ else β₂)
      else if j.1 + 1 = i.1 then (if Even j.1 then β₁ else β₂)
      else 0 := by rfl

@[simp]
theorem oddTwoToeplitz_apply (k : ℕ) (a b α β₁ β₂ : ℝ) (i j : Fin (2 * k + 1)) :
    oddTwoToeplitz k a b α β₁ β₂ i j =
      if i = j then α + (if i.1 = 0 then a else 0) + (if i.1 = 2 * k then b else 0)
      else if i.1 + 1 = j.1 then (if Even i.1 then β₁ else β₂)
      else if j.1 + 1 = i.1 then (if Even j.1 then β₁ else β₂)
      else 0 := by rfl

@[simp]
theorem evenTwoToeplitz_apply (k : ℕ) (a b α β₁ β₂ : ℝ) (i j : Fin (2 * k)) :
    evenTwoToeplitz k a b α β₁ β₂ i j =
      if i = j then α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = 2 * k then b else 0)
      else if i.1 + 1 = j.1 then (if Even i.1 then β₁ else β₂)
      else if j.1 + 1 = i.1 then (if Even j.1 then β₁ else β₂)
      else 0 := by rfl

theorem isSymm_oddTwoToeplitz (k : ℕ) (a b α β₁ β₂ : ℝ) :
    (oddTwoToeplitz k a b α β₁ β₂).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    by_cases h12 : i.1 + 1 = j.1
    · have h21 : ¬ (j.1 + 1 = i.1) := by omega
      simp [oddTwoToeplitz_apply, hij, hji, h12, h21]
    · by_cases h21 : j.1 + 1 = i.1
      · simp [oddTwoToeplitz_apply, hij, hji, h12, h21]
      · simp [oddTwoToeplitz_apply, hij, hji, h12, h21]

theorem isSymm_evenTwoToeplitz (k : ℕ) (a b α β₁ β₂ : ℝ) :
    (evenTwoToeplitz k a b α β₁ β₂).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    by_cases h12 : i.1 + 1 = j.1
    · have h21 : ¬ (j.1 + 1 = i.1) := by omega
      simp [evenTwoToeplitz_apply, hij, hji, h12, h21]
    · by_cases h21 : j.1 + 1 = i.1
      · simp [evenTwoToeplitz_apply, hij, hji, h12, h21]
      · simp [evenTwoToeplitz_apply, hij, hji, h12, h21]

theorem periodicCapacitanceMatrix_eq_evenTwoToeplitz {m : ℕ} (hm : 1 ≤ m) (s₁ s₂ : ℝ) :
    periodicCapacitanceMatrix m s₁ s₂ =
      evenTwoToeplitz m (beta2 s₂) (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [periodicCapacitanceMatrix_def, capacitanceMatrix_diag, periodicDimerSpacings_apply,
      evenTwoToeplitz_apply, ↓reduceIte, alphaParam_apply, beta2_apply]
    have hi : i.1 < 2 * m := i.2
    by_cases h0 : i.1 = 0
    · have h1lt : 1 < 2 * m := by omega
      have hlt0 : 0 < 2 * m - 1 := by omega
      simp [h0, hlt0, h1lt.ne]
    · have hpos : 0 < i.1 := by omega
      by_cases hlast : i.1 + 1 = 2 * m
      · have hnlt : ¬ (i.1 < 2 * m - 1) := by omega
        have hev : Even (i.1 - 1) := by rw [Nat.even_iff]; omega
        simp [h0, hpos, hlast, hnlt, hev]
      · have hlt : i.1 < 2 * m - 1 := by omega
        have hpar : Even (i.1 - 1) ↔ ¬ Even i.1 := by
          rw [Nat.even_iff, Nat.even_iff]; omega
        by_cases he : Even i.1
        · simp [h0, hpos, hlast, hlt, he, hpar]; ring
        · simp [h0, hpos, hlast, hlt, he, hpar]
  · simp only [periodicCapacitanceMatrix_def, capacitanceMatrix_apply,
      periodicDimerSpacings_apply, evenTwoToeplitz_apply, hij, ↓reduceIte, beta1_apply,
      beta2_apply]
    by_cases h12 : i.1 + 1 = j.1
    · by_cases he : Even i.1 <;> simp [h12, he]
    · by_cases h21 : j.1 + 1 = i.1
      · by_cases he : Even j.1 <;> simp [h12, h21, he]
      · simp [h12, h21]

/-- Spectral shift `z(x) = x - α`. -/
def zShift (α x : ℝ) : ℝ := x - α

/-- Quadratic Chebyshev argument map `y(z) = (z² - β₁² - β₂²) / (2 β₁ β₂)`. -/
noncomputable def yMap (β₁ β₂ z : ℝ) : ℝ := (z ^ 2 - β₁ ^ 2 - β₂ ^ 2) / (2 * β₁ * β₂)

theorem zShift_def (α : ℝ) : zShift α = fun x ↦ x - α := by rfl
theorem yMap_def (β₁ β₂ : ℝ) :
    yMap β₁ β₂ = fun z ↦ (z ^ 2 - β₁ ^ 2 - β₂ ^ 2) / (2 * β₁ * β₂) := by rfl

@[simp] theorem zShift_apply (α x : ℝ) : zShift α x = x - α := by rfl
@[simp]
theorem yMap_apply (β₁ β₂ z : ℝ) :
    yMap β₁ β₂ z = (z ^ 2 - β₁ ^ 2 - β₂ ^ 2) / (2 * β₁ * β₂) := by rfl

private noncomputable def scaledChebyshevPolyNat (α β₁ β₂ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => (X - C α) ^ 2 - C (β₁ ^ 2 + β₂ ^ 2)
  | n + 2 =>
      ((X - C α) ^ 2 - C (β₁ ^ 2 + β₂ ^ 2)) * scaledChebyshevPolyNat α β₁ β₂ (n + 1) -
        C (β₁ ^ 2 * β₂ ^ 2) * scaledChebyshevPolyNat α β₁ β₂ n

/-- Scaled Chebyshev polynomial `P_k^*(x) ∈ ℝ[X]` defined for all `k : ℤ` (with `P_k^* = 0` for
`k < 0`) so characteristic polynomial identities hold over `ℝ[X]` without denominators. -/
noncomputable def scaledChebyshevPoly (k : ℤ) (α β₁ β₂ : ℝ) : ℝ[X] :=
  if 0 ≤ k then scaledChebyshevPolyNat α β₁ β₂ k.toNat else 0

@[simp]
theorem scaledChebyshevPoly_of_lt_zero {k : ℤ} (hk : k < 0) (α β₁ β₂ : ℝ) :
    scaledChebyshevPoly k α β₁ β₂ = 0 := by
  simp [scaledChebyshevPoly, not_le.mpr hk]

theorem scaledChebyshevPoly_neg_one (α β₁ β₂ : ℝ) :
    scaledChebyshevPoly (-1) α β₁ β₂ = 0 := by
  simp [scaledChebyshevPoly]

@[simp]
theorem scaledChebyshevPoly_zero (α β₁ β₂ : ℝ) :
    scaledChebyshevPoly 0 α β₁ β₂ = 1 := by
  simp [scaledChebyshevPoly, scaledChebyshevPolyNat]

@[simp]
theorem scaledChebyshevPoly_one (α β₁ β₂ : ℝ) :
    scaledChebyshevPoly 1 α β₁ β₂ = (X - C α) ^ 2 - C (β₁ ^ 2 + β₂ ^ 2) := by
  simp [scaledChebyshevPoly, scaledChebyshevPolyNat]

theorem scaledChebyshevPoly_add_two {k : ℤ} (hk : -1 ≤ k) (α β₁ β₂ : ℝ) :
    scaledChebyshevPoly (k + 2) α β₁ β₂ =
      ((X - C α) ^ 2 - C (β₁ ^ 2 + β₂ ^ 2)) * scaledChebyshevPoly (k + 1) α β₁ β₂ -
        C (β₁ ^ 2 * β₂ ^ 2) * scaledChebyshevPoly k α β₁ β₂ := by
  rcases eq_or_lt_of_le hk with rfl | hk0
  · simp
  · have hk_nonneg : 0 ≤ k := by omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
    have h1 : 0 ≤ (n : ℤ) + 1 := by omega
    have h2 : 0 ≤ (n : ℤ) + 2 := by omega
    have ht1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have ht2 : ((n : ℤ) + 2).toNat = n + 2 := by omega
    simp [scaledChebyshevPoly, hk_nonneg, h1, h2, ht1, ht2, scaledChebyshevPolyNat]

/-- First Chebyshev-type auxiliary recurrence `p̂_k^{(ξ_p, ξ_q)}(μ)` with parameter
`β = β₂ / β₁`. -/
noncomputable def pHat (ξp ξq β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => ξp
  | 1, μ => 2 * μ * ξp + (ξp - ξq) / β
  | k + 2, μ => 2 * μ * pHat ξp ξq β (k + 1) μ - pHat ξp ξq β k μ

/-- Second Chebyshev-type auxiliary recurrence `q̂_k^{(ξ_p, ξ_q)}(μ)` with parameter
`β = β₂ / β₁`. -/
noncomputable def qHat (ξp ξq β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => ξq
  | 1, μ => (2 * μ + β) * ξp + (ξp - ξq) / β
  | k + 2, μ => 2 * μ * qHat ξp ξq β (k + 1) μ - qHat ξp ξq β k μ

@[simp] theorem pHat_zero (ξp ξq β μ : ℝ) : pHat ξp ξq β 0 μ = ξp := by rfl
@[simp]
theorem pHat_one (ξp ξq β μ : ℝ) :
    pHat ξp ξq β 1 μ = 2 * μ * ξp + (ξp - ξq) / β := by rfl
@[simp]
theorem pHat_add_two (ξp ξq β : ℝ) (k : ℕ) (μ : ℝ) :
    pHat ξp ξq β (k + 2) μ = 2 * μ * pHat ξp ξq β (k + 1) μ - pHat ξp ξq β k μ := by rfl

@[simp] theorem qHat_zero (ξp ξq β μ : ℝ) : qHat ξp ξq β 0 μ = ξq := by rfl
@[simp]
theorem qHat_one (ξp ξq β μ : ℝ) :
    qHat ξp ξq β 1 μ = (2 * μ + β) * ξp + (ξp - ξq) / β := by rfl
@[simp]
theorem qHat_add_two (ξp ξq β : ℝ) (k : ℕ) (μ : ℝ) :
    qHat ξp ξq β (k + 2) μ = 2 * μ * qHat ξp ξq β (k + 1) μ - qHat ξp ξq β k μ := by rfl

/-- Explicit candidate eigenvector profile in `ℝ^{2k + 1}` for `oddTwoToeplitz`. -/
noncomputable def oddTwoToeplitzVec (k : ℕ) (a α β₁ β₂ lam : ℝ) (j : Fin (2 * k + 1)) : ℝ :=
  let μ := yMap β₁ β₂ (lam - α)
  let β := β₂ / β₁
  let ξq := α - lam
  let ξp := α + a - lam
  if Even j.1 then qHat ξp ξq β (j.1 / 2) μ
  else -((α - lam) / β₁) * pHat ξp ξq β (j.1 / 2) μ

/-- Explicit candidate eigenvector profile in `ℝ^{2k}` for `evenTwoToeplitz`. -/
noncomputable def evenTwoToeplitzVec (k : ℕ) (a α β₁ β₂ lam : ℝ) (j : Fin (2 * k)) : ℝ :=
  let μ := yMap β₁ β₂ (lam - α)
  let β := β₂ / β₁
  let ξq := α - lam
  let ξp := α + a - lam
  if Even j.1 then qHat ξp ξq β (j.1 / 2) μ
  else -((α - lam) / β₁) * pHat ξp ξq β (j.1 / 2) μ

theorem oddTwoToeplitzVec_def (k : ℕ) (a α β₁ β₂ lam : ℝ) :
    oddTwoToeplitzVec k a α β₁ β₂ lam = fun j ↦
      if Even j.1 then
        qHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α))
      else
        -((α - lam) / β₁) *
          pHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α)) := by rfl

theorem evenTwoToeplitzVec_def (k : ℕ) (a α β₁ β₂ lam : ℝ) :
    evenTwoToeplitzVec k a α β₁ β₂ lam = fun j ↦
      if Even j.1 then
        qHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α))
      else
        -((α - lam) / β₁) *
          pHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α)) := by rfl

@[simp]
theorem oddTwoToeplitzVec_apply (k : ℕ) (a α β₁ β₂ lam : ℝ) (j : Fin (2 * k + 1)) :
    oddTwoToeplitzVec k a α β₁ β₂ lam j =
      if Even j.1 then
        qHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α))
      else
        -((α - lam) / β₁) *
          pHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α)) := by rfl

@[simp]
theorem evenTwoToeplitzVec_apply (k : ℕ) (a α β₁ β₂ lam : ℝ) (j : Fin (2 * k)) :
    evenTwoToeplitzVec k a α β₁ β₂ lam j =
      if Even j.1 then
        qHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α))
      else
        -((α - lam) / β₁) *
          pHat (α + a - lam) (α - lam) (β₂ / β₁) (j.1 / 2) (yMap β₁ β₂ (lam - α)) := by rfl

/-- Symmetric/antisymmetric `(4m + 1)`-dimensional candidate eigenvector profile of the defect
capacitance matrix glued from `oddTwoToeplitzVec` with parity index `σ`. -/
noncomputable def defectEigenvectorProfile (m : ℕ) (s₁ s₂ lam : ℝ) (σ : ℕ)
    (i : Fin (4 * m + 1)) : ℝ :=
  let x := oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) lam
  if h : i.1 ≤ 2 * m then x ⟨i.1, by omega⟩
  else (-1 : ℝ) ^ σ * x ⟨4 * m - i.1, by omega⟩

theorem defectEigenvectorProfile_def (m : ℕ) (s₁ s₂ lam : ℝ) (σ : ℕ) :
    defectEigenvectorProfile m s₁ s₂ lam σ = fun i ↦
      if h : i.1 ≤ 2 * m then
        oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) lam
          ⟨i.1, by omega⟩
      else
        (-1 : ℝ) ^ σ *
          oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) lam
            ⟨4 * m - i.1, by omega⟩ := by rfl

@[simp]
theorem defectEigenvectorProfile_apply (m : ℕ) (s₁ s₂ lam : ℝ) (σ : ℕ) (i : Fin (4 * m + 1)) :
    defectEigenvectorProfile m s₁ s₂ lam σ i =
      if h : i.1 ≤ 2 * m then
        oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) lam
          ⟨i.1, by omega⟩
      else
        (-1 : ℝ) ^ σ *
          oddTwoToeplitzVec m (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) lam
            ⟨4 * m - i.1, by omega⟩ := by rfl

/-! ## Section 4: Floquet–Bloch Dimer Symbol, Spectral Bulk/Gap, and Localised Modes -/

/-- Quasiperiodic `2 × 2` Floquet–Bloch capacitance matrix of the infinite periodic dimer chain at
quasimomentum `θ ∈ [-π, π]`. -/
noncomputable def blochDimerMatrix (s₁ s₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(alphaParam s₁ s₂ : ℂ),
      (beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))],
    ![(beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))),
      (alphaParam s₁ s₂ : ℂ)]]

theorem blochDimerMatrix_def (s₁ s₂ θ : ℝ) :
    blochDimerMatrix s₁ s₂ θ =
      Matrix.of ![![(alphaParam s₁ s₂ : ℂ),
          (beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))],
        ![(beta1 s₁ : ℂ) + (beta2 s₂ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))),
          (alphaParam s₁ s₂ : ℂ)]] := by rfl

theorem isHermitian_blochDimerMatrix (s₁ s₂ θ : ℝ) :
    (blochDimerMatrix s₁ s₂ θ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochDimerMatrix_def, Matrix.conjTranspose_apply, ← Complex.exp_conj]

/-- Asymptotic spectral bulk `Σ` of the periodic dimer system, defined via the Floquet–Bloch band
union over the Brillouin zone `[-π, π]`. -/
def asymptoticSpectralBulk (s₁ s₂ : ℝ) : Set ℝ :=
  {lam : ℝ | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, (lam : ℂ) ∈ spectrum ℂ (blochDimerMatrix s₁ s₂ θ)}

/-- Asymptotic spectral band gap `Γ` of the periodic dimer system, defined as the interior gap
between the spectral bands of the infinite periodic system. -/
def asymptoticSpectralGap (s₁ s₂ : ℝ) : Set ℝ :=
  convexHull ℝ (asymptoticSpectralBulk s₁ s₂) \ asymptoticSpectralBulk s₁ s₂

theorem asymptoticSpectralBulk_def (s₁ s₂ : ℝ) :
    asymptoticSpectralBulk s₁ s₂ =
      {lam : ℝ |
        ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
          (lam : ℂ) ∈ spectrum ℂ (blochDimerMatrix s₁ s₂ θ)} := by rfl

theorem asymptoticSpectralGap_def (s₁ s₂ : ℝ) :
    asymptoticSpectralGap s₁ s₂ =
      convexHull ℝ (asymptoticSpectralBulk s₁ s₂) \ asymptoticSpectralBulk s₁ s₂ := by rfl

@[simp]
theorem mem_asymptoticSpectralBulk_iff (s₁ s₂ lam : ℝ) :
    lam ∈ asymptoticSpectralBulk s₁ s₂ ↔
      ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, (lam : ℂ) ∈ spectrum ℂ (blochDimerMatrix s₁ s₂ θ) := by
  rfl

@[simp]
theorem mem_asymptoticSpectralGap_iff (s₁ s₂ lam : ℝ) :
    lam ∈ asymptoticSpectralGap s₁ s₂ ↔
      lam ∈ convexHull ℝ (asymptoticSpectralBulk s₁ s₂) ∧ lam ∉ asymptoticSpectralBulk s₁ s₂ := by
  rfl

/-- A family of defect-chain vectors `v m ∈ ℝ^{4m + 1}` is exponentially localised at the central
interface index `2m` if it is eventually non-zero and decays exponentially away from `2m` in both
directions with positive rate and prefactor independent of the chain size `m`. -/
def IsLocalisedInterfaceEigenvector (v : ∀ m : ℕ, Fin (4 * m + 1) → ℝ) : Prop :=
  ∃ m₀ : ℕ, ∃ C > 0, ∃ γ > 0, ∀ m ≥ m₀, v m ≠ 0 ∧
    ∀ i : Fin (4 * m + 1),
      |v m i| ≤ C * Real.exp (-γ * |(i.1 : ℝ) - (2 * m : ℝ)|) * ‖v m‖

/-- A family of eigenmodes `u m : ℝ → ℂ` on resonator chains `c m` is an exponentially localised
interface mode around interface coordinates `x₀ m` if on the resonator set it eventually decays
exponentially away from `x₀ m` in both directions with rate and prefactor independent of `m`. -/
def IsLocalisedInterfaceMode (c : ∀ m : ℕ, ResonatorChain (4 * m + 1)) (x₀ : ℕ → ℝ)
    (u : ℕ → ℝ → ℂ) : Prop :=
  ∃ m₀ : ℕ, ∃ C > 0, ∃ γ > 0, ∀ m ≥ m₀,
    ∃ M > 0, (∃ x ∈ (c m).resonatorSet, M ≤ ‖u m x‖) ∧
      ∀ x ∈ (c m).resonatorSet, ‖u m x‖ ≤ C * Real.exp (-γ * |x - x₀ m|) * M

@[simp]
theorem isLocalisedInterfaceEigenvector_iff (v : ∀ m : ℕ, Fin (4 * m + 1) → ℝ) :
    IsLocalisedInterfaceEigenvector v ↔
      ∃ m₀ : ℕ, ∃ C > 0, ∃ γ > 0, ∀ m ≥ m₀, v m ≠ 0 ∧
        ∀ i : Fin (4 * m + 1),
          |v m i| ≤ C * Real.exp (-γ * |(i.1 : ℝ) - (2 * m : ℝ)|) * ‖v m‖ := by rfl

@[simp]
theorem isLocalisedInterfaceMode_iff (c : ∀ m : ℕ, ResonatorChain (4 * m + 1)) (x₀ : ℕ → ℝ)
    (u : ℕ → ℝ → ℂ) :
    IsLocalisedInterfaceMode c x₀ u ↔
      ∃ m₀ : ℕ, ∃ C > 0, ∃ γ > 0, ∀ m ≥ m₀,
        ∃ M > 0, (∃ x ∈ (c m).resonatorSet, M ≤ ‖u m x‖) ∧
          ∀ x ∈ (c m).resonatorSet, ‖u m x‖ ≤ C * Real.exp (-γ * |x - x₀ m|) * M := by rfl

end Papers.arxiv_2312_09667
