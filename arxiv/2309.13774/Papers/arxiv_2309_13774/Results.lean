module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.Defs
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# SU(N) Hubbard Hamiltonian and Dlog-Padé Singularity Reconstruction

Formalizes Eq. (`\label{eq:Hubbard}`, `main.tex:57-60`) for the fermionic `SU(N)` Hubbard
Hamiltonian on an arbitrary finite lattice graph, the interaction spin-tensor contraction around
fermionic loops (`main.tex:60`), and Section 3 (`Results`, `main.tex:139-162`) on Dlog-Padé
singularity and critical-exponent reconstruction for formal power series.

## Main declarations

- `Papers.arxiv_2309_13774.hubbardNumberOp`, `hubbardTotalNumber`, `hubbardKinetic`,
  `hubbardInteraction`, `hubbardChemPot`, `hubbardHamiltonian`: Fermionic Fock-space operators on
  `Finset (Lex (Fin L × Fin N)) → K` realizing Eq. (1).
- `Papers.arxiv_2309_13774.hubbardNumberOp_sq`, `hubbardNumberOp_comm`,
  `hubbardInteraction_eq_spinSymmetric_sub`, `commute_hubbardHamiltonian_hubbardTotalNumber`:
  Idempotence, mutual commutativity, same-spin interaction extension (`main.tex:95`), and total
  particle-number conservation.
- `Papers.arxiv_2309_13774.fockSpinEquiv`, `fockSpinEquiv_conj_hubbardHamiltonian`:
  Discrete `S_N` spin-permutation representation preserving `hubbardHamiltonian`.
- `Papers.arxiv_2309_13774.hubbardInteractionTensor`, `hubbardInteractionTensor_loop_sum`:
  Interaction tensor `V` and its contraction `U^n * spinMultiplicity` around fermionic loops.
- `Papers.arxiv_2309_13774.dlogSeries`, `HasSimpleAlgSingularity`, `algSingularitySeries`,
  `algSingularitySeries_hasSimpleAlgSingularity`, `dlogSeries_eq_of_hasSimpleAlgSingularity`,
  `isBakerPadeApprox_dlogSeries_of_algSingularity`, `padeDenPoly_dlogSeries_root_eq`,
  `dlogSeries_meromorphic_perturbation`: Dlog-Padé singularity and exponent reconstruction.

## Source correspondence

- `main.tex` (`\label{eq:Hubbard}`, lines 56-60, 95, 139-162)
- `Fig_graphs.pdf` (panel a), `Fig_partial_sum.pdf`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

open scoped Polynomial PowerSeries

/-! ### Part A: The `SU(N)` Hubbard Hamiltonian (`\label{eq:Hubbard}`, `main.tex:57-60`) -/

section HubbardHamiltonian

/-- Number operator `n_{iσ} = c†_{iσ} c_{iσ}` on `Finset (Lex (Fin L × Fin N)) → R`. -/
noncomputable def hubbardNumberOp {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M) (i : Fin L) (σ : Fin N) :
    Module.End R (Finset (Lex (Fin L × Fin N)) → R) :=
  b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (i, σ))

theorem hubbardNumberOp_def {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Lex (Fin L × Fin N)) R M) (i : Fin L) (σ : Fin N) :
    hubbardNumberOp b i σ =
      b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (i, σ)) := by rfl

@[simp]
theorem hubbardNumberOp_apply {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Lex (Fin L × Fin N)) R M) (i : Fin L) (σ : Fin N)
    (φ : Finset (Lex (Fin L × Fin N)) → R) (s : Finset (Lex (Fin L × Fin N))) :
    hubbardNumberOp b i σ φ s = if toLex (i, σ) ∈ s then φ s else 0 := by
  rw [hubbardNumberOp_def]
  exact b.exteriorCreation_mul_exteriorContraction_self_apply (toLex (i, σ)) φ s

/-- Fermionic number operators are idempotent: `n_{iσ}^2 = n_{iσ}`. -/
theorem hubbardNumberOp_sq {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Lex (Fin L × Fin N)) R M) (i : Fin L) (σ : Fin N) :
    hubbardNumberOp b i σ * hubbardNumberOp b i σ = hubbardNumberOp b i σ := by
  refine LinearMap.ext fun φ ↦ funext fun s ↦ ?_
  simp only [mul_apply_eq_comp, hubbardNumberOp_apply]; split_ifs <;> simp

/-- Fermionic number operators commute with one another: `[n_{i₁ σ₁}, n_{i₂ σ₂}] = 0`. -/
theorem hubbardNumberOp_comm {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Lex (Fin L × Fin N)) R M) (i₁ i₂ : Fin L) (σ₁ σ₂ : Fin N) :
    Commute (hubbardNumberOp b i₁ σ₁) (hubbardNumberOp b i₂ σ₂) := by
  refine LinearMap.ext fun φ ↦ funext fun s ↦ ?_
  simp only [mul_apply_eq_comp, hubbardNumberOp_apply]
  by_cases h1 : toLex (i₁, σ₁) ∈ s <;> by_cases h2 : toLex (i₂, σ₂) ∈ s <;> simp [h1, h2]

/-- Total particle number operator `∑_{i, σ} n_{iσ}`. -/
noncomputable def hubbardTotalNumber {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M) :
    Module.End R (Finset (Lex (Fin L × Fin N)) → R) :=
  ∑ i : Fin L, ∑ σ : Fin N, hubbardNumberOp b i σ

theorem hubbardTotalNumber_def {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M) :
    hubbardTotalNumber b = ∑ i : Fin L, ∑ σ : Fin N, hubbardNumberOp b i σ := by rfl

@[simp]
theorem hubbardTotalNumber_apply {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M)
    (φ : Finset (Lex (Fin L × Fin N)) → R) (s : Finset (Lex (Fin L × Fin N))) :
    hubbardTotalNumber b φ s = (s.card : R) * φ s := by
  classical
  rw [hubbardTotalNumber_def]
  simp only [LinearMap.sum_apply, Finset.sum_apply, hubbardNumberOp_apply]
  have h1 : (∑ i : Fin L, ∑ σ : Fin N, if toLex (i, σ) ∈ s then φ s else 0) =
      ∑ x : Lex (Fin L × Fin N), if x ∈ s then φ s else 0 := by
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_bij (fun p _ ↦ toLex p) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using h) (fun x _ ↦ ⟨ofLex x, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, ← Finset.sum_filter,
    show Finset.univ.filter (fun x : Lex (Fin L × Fin N) ↦ x ∈ s) = s by ext x; simp,
    Finset.sum_const, nsmul_eq_mul]

/-- Nearest-neighbor hopping kinetic operator `-t ∑_{(i,j) ∈ E, σ} c†_{iσ} c_{jσ}` on a
symmetric simple graph `adj`. -/
noncomputable def hubbardKinetic {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M)
    (adj : SimpleGraph (Fin L)) [DecidableRel adj.Adj] (t : R) :
    Module.End R (Finset (Lex (Fin L × Fin N)) → R) :=
  (-t) • ∑ i : Fin L, ∑ j : Fin L, if adj.Adj i j then
    ∑ σ : Fin N, b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (j, σ))
    else 0

theorem hubbardKinetic_def {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Lex (Fin L × Fin N)) R M) (adj : SimpleGraph (Fin L))
    [DecidableRel adj.Adj] (t : R) :
    hubbardKinetic b adj t = (-t) • ∑ i : Fin L, ∑ j : Fin L, if adj.Adj i j then
      ∑ σ : Fin N, b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (j, σ))
      else 0 := by rfl

private lemma creation_contraction_pairing {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [LinearOrder I] [Fintype I] (b : Module.Basis I R M) (x y : I)
    (φ ψ : Finset I → R) :
    ∑ s, (b.exteriorCreation x * b.exteriorContraction y) φ s * ψ s =
      ∑ s, φ s * (b.exteriorCreation y * b.exteriorContraction x) ψ s := by
  simp only [mul_apply_eq_comp]
  calc ∑ s, b.exteriorCreation x (b.exteriorContraction y φ) s * ψ s
      = ∑ s, b.exteriorContraction y φ s * b.exteriorContraction x ψ s :=
        b.sum_exteriorCreation_apply_mul _ _ _
    _ = ∑ s, b.exteriorContraction x ψ s * b.exteriorContraction y φ s :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ s, b.exteriorCreation y (b.exteriorContraction x ψ) s * φ s :=
        (b.sum_exteriorCreation_apply_mul _ _ _).symm
    _ = ∑ s, φ s * b.exteriorCreation y (b.exteriorContraction x ψ) s :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `hubbardKinetic` is formally symmetric for the Fock coordinate pairing `∑ s, φ s * ψ s`. -/
theorem hubbardKinetic_selfAdjoint_pairing {L N : ℕ} {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M)
    (adj : SimpleGraph (Fin L)) [DecidableRel adj.Adj] (t : R)
    (φ ψ : Finset (Lex (Fin L × Fin N)) → R) :
    ∑ s, hubbardKinetic b adj t φ s * ψ s = ∑ s, φ s * hubbardKinetic b adj t ψ s := by
  rw [hubbardKinetic_def]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ s, φ s * (-t * (∑ i : Fin L, ∑ j : Fin L, if adj.Adj i j then ∑ σ : Fin N,
      (b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (j, σ))) else 0) ψ s)) =
      -t * ∑ s, φ s * (∑ i : Fin L, ∑ j : Fin L, if adj.Adj i j then ∑ σ : Fin N,
      (b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (j, σ))) else 0) ψ s by
    simp_rw [mul_left_comm (φ _), ← Finset.mul_sum]]
  congr 1
  simp only [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  have swap3 : ∀ (F : Finset (Lex (Fin L × Fin N)) → Fin L → Fin L → R),
      (∑ s, ∑ i, ∑ j, F s i j) = ∑ i, ∑ j, ∑ s, F s i j := fun F ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [swap3 (fun s i j ↦ (if adj.Adj i j then ∑ σ : Fin N, (b.exteriorCreation (toLex (i, σ)) *
      b.exteriorContraction (toLex (j, σ))) else 0) φ s * ψ s),
    swap3 (fun s i j ↦ φ s * (if adj.Adj i j then ∑ σ : Fin N,
      (b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (j, σ))) else 0) ψ s)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : adj.Adj i j
  · have hji : adj.Adj j i := (adj.adj_comm i j).mp hij
    simp only [hij, hji, ↓reduceIte, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ creation_contraction_pairing b _ _ φ ψ
  · have hji : ¬ adj.Adj j i := fun h ↦ hij ((adj.adj_comm i j).mpr h)
    simp [hij, hji]

/-- On-site `SU(N)` Hubbard interaction `(U / 2) ∑_{i, σ₁ ≠ σ₂} n_{i σ₁} n_{i σ₂}`. -/
noncomputable def hubbardInteraction {L N : ℕ} {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (b : Module.Basis (Lex (Fin L × Fin N)) K M) (U : K) :
    Module.End K (Finset (Lex (Fin L × Fin N)) → K) :=
  (U / 2) • ∑ i : Fin L, ∑ σ₁ : Fin N, ∑ σ₂ : Fin N,
    if σ₁ ≠ σ₂ then hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ else 0

theorem hubbardInteraction_def {L N : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Module.Basis (Lex (Fin L × Fin N)) K M) (U : K) :
    hubbardInteraction b U = (U / 2) • ∑ i : Fin L, ∑ σ₁ : Fin N, ∑ σ₂ : Fin N,
      if σ₁ ≠ σ₂ then hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ else 0 := by rfl

/-- Connection between Eq. (1) and the spin-symmetric extension (`main.tex:95`):
allowing same-spin interactions shifts `hubbardInteraction` by `(U / 2) ∑_{i, σ} n_{iσ}`. -/
theorem hubbardInteraction_eq_spinSymmetric_sub {L N : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (b : Module.Basis (Lex (Fin L × Fin N)) K M) (U : K) :
    hubbardInteraction b U =
      (U / 2) • ∑ i : Fin L, ∑ σ₁ : Fin N, ∑ σ₂ : Fin N,
          hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ -
        (U / 2) • ∑ i : Fin L, ∑ σ : Fin N, hubbardNumberOp b i σ := by
  rw [hubbardInteraction_def, ← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((U / 2) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  have hid : ∀ σ₂ : Fin N, hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ =
      (if σ₁ ≠ σ₂ then hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ else 0) +
        (if σ₁ = σ₂ then hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ else 0) :=
    fun σ₂ ↦ by by_cases h : σ₁ = σ₂ <;> simp [h]
  have hsplit : (∑ σ₂ : Fin N, hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂) =
      (∑ σ₂ : Fin N, if σ₁ ≠ σ₂ then hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ else 0) +
        hubbardNumberOp b i σ₁ := by
    rw [Finset.sum_congr rfl fun σ₂ _ ↦ hid σ₂, Finset.sum_add_distrib]
    congr 1; simp [Finset.sum_ite_eq, hubbardNumberOp_sq]
  rw [hsplit, add_sub_cancel_right]

/-- Chemical potential operator `-μ ∑_{i, σ} n_{iσ}`. -/
noncomputable def hubbardChemPot {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M) (μ : R) :
    Module.End R (Finset (Lex (Fin L × Fin N)) → R) :=
  (-μ) • hubbardTotalNumber b

theorem hubbardChemPot_def {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Lex (Fin L × Fin N)) R M) (μ : R) :
    hubbardChemPot b μ = (-μ) • ∑ i : Fin L, ∑ σ : Fin N, hubbardNumberOp b i σ := by rfl

/-- Full `SU(N)` Hubbard Hamiltonian of Eq. (`\label{eq:Hubbard}`, `main.tex:58`). -/
noncomputable def hubbardHamiltonian {L N : ℕ} {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (b : Module.Basis (Lex (Fin L × Fin N)) K M) (adj : SimpleGraph (Fin L))
    [DecidableRel adj.Adj] (t U μ : K) :
    Module.End K (Finset (Lex (Fin L × Fin N)) → K) :=
  hubbardKinetic b adj t + hubbardInteraction b U + hubbardChemPot b μ

theorem hubbardHamiltonian_def {L N : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (b : Module.Basis (Lex (Fin L × Fin N)) K M) (adj : SimpleGraph (Fin L))
    [DecidableRel adj.Adj] (t U μ : K) :
    hubbardHamiltonian b adj t U μ =
      hubbardKinetic b adj t + hubbardInteraction b U + hubbardChemPot b μ := by rfl

private theorem commute_creation_contraction_hubbardTotalNumber {L N : ℕ} {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Lex (Fin L × Fin N)) R M) (x y : Lex (Fin L × Fin N)) :
    Commute (b.exteriorCreation x * b.exteriorContraction y) (hubbardTotalNumber b) := by
  classical
  refine LinearMap.ext fun φ ↦ funext fun s ↦ ?_
  simp only [mul_apply_eq_comp]
  rw [hubbardTotalNumber_apply, b.exteriorCreation_apply, b.exteriorCreation_apply]
  split_ifs with hx
  · rw [b.exteriorContraction_apply, b.exteriorContraction_apply]
    split_ifs with hy
    · simp
    · rw [hubbardTotalNumber_apply]
      have hcard : (insert y (s.erase x)).card = s.card := by
        rw [Finset.card_insert_of_notMem hy, Finset.card_erase_add_one hx]
      rw [hcard]; simp only [Units.smul_def, zsmul_eq_mul]; ring
  · simp

/-- Total particle number commutes with the `SU(N)` Hubbard Hamiltonian. -/
theorem commute_hubbardHamiltonian_hubbardTotalNumber {L N : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (b : Module.Basis (Lex (Fin L × Fin N)) K M)
    (adj : SimpleGraph (Fin L)) [DecidableRel adj.Adj] (t U μ : K) :
    Commute (hubbardHamiltonian b adj t U μ) (hubbardTotalNumber b) := by
  have hK : Commute (hubbardKinetic b adj t) (hubbardTotalNumber b) := by
    rw [hubbardKinetic_def]
    refine Commute.smul_left (Commute.sum_left Finset.univ _ _ fun i _ ↦ ?_) (-t)
    refine Commute.sum_left Finset.univ _ _ fun j _ ↦ ?_
    split_ifs
    · exact Commute.sum_left Finset.univ _ _ fun σ _ ↦
        commute_creation_contraction_hubbardTotalNumber b _ _
    · exact Commute.zero_left _
  have hU : Commute (hubbardInteraction b U) (hubbardTotalNumber b) := by
    rw [hubbardInteraction_def]
    refine Commute.smul_left (Commute.sum_left Finset.univ _ _ fun i _ ↦ ?_) (U / 2)
    refine Commute.sum_left Finset.univ _ _ fun σ₁ _ ↦
      Commute.sum_left Finset.univ _ _ fun σ₂ _ ↦ ?_
    split_ifs
    · exact (commute_creation_contraction_hubbardTotalNumber b _ _).mul_left
        (commute_creation_contraction_hubbardTotalNumber b _ _)
    · exact Commute.zero_left _
  rw [hubbardHamiltonian_def, hubbardChemPot]
  exact (hK.add_left hU).add_left ((Commute.refl (hubbardTotalNumber b)).smul_left (-μ))

/-! ### Discrete `S_N` spin-permutation invariance on Fock space -/

/-- Index permutation on `Lex (Fin L × Fin N)` induced by `π : Equiv.Perm (Fin N)`. -/
def spinPermLex {L N : ℕ} (π : Equiv.Perm (Fin N)) :
    Lex (Fin L × Fin N) ≃ Lex (Fin L × Fin N) where
  toFun x := toLex ((ofLex x).1, π (ofLex x).2)
  invFun x := toLex ((ofLex x).1, π.symm (ofLex x).2)
  left_inv x := by simp
  right_inv x := by simp

@[simp]
theorem spinPermLex_apply {L N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin L) (σ : Fin N) :
    spinPermLex π (toLex (i, σ)) = toLex (i, π σ) := by rfl

/-- Exterior-algebra automorphism induced by a spin permutation `π : Equiv.Perm (Fin N)`. -/
noncomputable def extSpinEquiv {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M) (π : Equiv.Perm (Fin N)) :
    ExteriorAlgebra R M ≃ₗ[R] ExteriorAlgebra R M where
  toLinearMap := (ExteriorAlgebra.map (b.equiv b (spinPermLex π) : M →ₗ[R] M)).toLinearMap
  invFun := ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M)
  left_inv x := by
    have hcomp : ((b.equiv b (spinPermLex π.symm) : M →ₗ[R] M).comp
        (b.equiv b (spinPermLex π) : M →ₗ[R] M)) = LinearMap.id :=
      b.ext fun idx ↦ by simp [Module.Basis.equiv_apply, spinPermLex]
    have halg := congrArg (fun f ↦ f x) (ExteriorAlgebra.map_comp_map
      (b.equiv b (spinPermLex π) : M →ₗ[R] M) (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M))
    change ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M)
        (ExteriorAlgebra.map (b.equiv b (spinPermLex π) : M →ₗ[R] M) x) = x
    rw [← AlgHom.comp_apply, halg, hcomp, ExteriorAlgebra.map_id, AlgHom.id_apply]
  right_inv x := by
    have hcomp : ((b.equiv b (spinPermLex π) : M →ₗ[R] M).comp
        (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M)) = LinearMap.id :=
      b.ext fun idx ↦ by simp [Module.Basis.equiv_apply, spinPermLex]
    have halg := congrArg (fun f ↦ f x) (ExteriorAlgebra.map_comp_map
      (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M) (b.equiv b (spinPermLex π) : M →ₗ[R] M))
    change ExteriorAlgebra.map (b.equiv b (spinPermLex π) : M →ₗ[R] M)
        (ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M) x) = x
    rw [← AlgHom.comp_apply, halg, hcomp, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- Fock-space `S_N` representation acting on `Finset (Lex (Fin L × Fin N)) → R`. -/
noncomputable def fockSpinEquiv {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M) (π : Equiv.Perm (Fin N)) :
    (Finset (Lex (Fin L × Fin N)) → R) ≃ₗ[R] (Finset (Lex (Fin L × Fin N)) → R) :=
  b.ExteriorAlgebra.equivFun.symm.trans ((extSpinEquiv b π).trans b.ExteriorAlgebra.equivFun)

private lemma fockSpinEquiv_conj_mul {L N : ℕ} {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M) (π : Equiv.Perm (Fin N))
    (A B : Module.End R (Finset (Lex (Fin L × Fin N)) → R)) :
    (fockSpinEquiv b π).conj (A * B) =
      (fockSpinEquiv b π).conj A * (fockSpinEquiv b π).conj B := by
  change (fockSpinEquiv b π).conjAlgEquiv R (A * B) =
    (fockSpinEquiv b π).conjAlgEquiv R A * (fockSpinEquiv b π).conjAlgEquiv R B
  exact map_mul _ A B

theorem fockSpinEquiv_conj_exteriorCreation {L N : ℕ} {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M)
    (π : Equiv.Perm (Fin N)) (i : Fin L) (σ : Fin N) :
    (fockSpinEquiv b π).conj (b.exteriorCreation (toLex (i, σ))) =
      b.exteriorCreation (toLex (i, π σ)) := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective φ
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe]
  dsimp only [fockSpinEquiv]
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, b.ExteriorAlgebra.equivFun.symm_apply_apply]
  have h1 : (extSpinEquiv b π).symm x =
      ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M) x := rfl
  have h2 : ∀ y, extSpinEquiv b π y =
      ExteriorAlgebra.map (b.equiv b (spinPermLex π) : M →ₗ[R] M) y := fun _ ↦ rfl
  rw [h1, b.exteriorCreation_equivFun, b.ExteriorAlgebra.equivFun.symm_apply_apply, h2, map_mul,
    ExteriorAlgebra.map_apply_ι, LinearEquiv.coe_coe, Module.Basis.equiv_apply, spinPermLex_apply]
  have hid : ExteriorAlgebra.map (b.equiv b (spinPermLex π) : M →ₗ[R] M)
      (ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M) x) = x :=
    (extSpinEquiv b π).right_inv x
  rw [hid, b.exteriorCreation_equivFun]

theorem fockSpinEquiv_conj_exteriorContraction {L N : ℕ} {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M)
    (π : Equiv.Perm (Fin N)) (i : Fin L) (σ : Fin N) :
    (fockSpinEquiv b π).conj (b.exteriorContraction (toLex (i, σ))) =
      b.exteriorContraction (toLex (i, π σ)) := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective φ
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe]
  dsimp only [fockSpinEquiv]
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, b.ExteriorAlgebra.equivFun.symm_apply_apply]
  have hcoord : (b.coord (toLex (i, π σ))).comp (b.equiv b (spinPermLex π) : M →ₗ[R] M) =
      b.coord (toLex (i, σ)) := by
    refine b.ext fun idx ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    have heq : spinPermLex π idx = toLex (i, π σ) ↔ idx = toLex (i, σ) :=
      (spinPermLex π).injective.eq_iff' rfl
    simp only [Finsupp.single_apply, heq]
  have hmap := ExteriorAlgebra.contractLeft_map
    (b.equiv b (spinPermLex π) : M →ₗ[R] M) (b.coord (toLex (i, π σ)))
    (ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M) x)
  have hid : ExteriorAlgebra.map (b.equiv b (spinPermLex π) : M →ₗ[R] M)
      (ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M) x) = x :=
    (extSpinEquiv b π).right_inv x
  rw [hid, hcoord] at hmap
  have h1 : (extSpinEquiv b π).symm x =
      ExteriorAlgebra.map (b.equiv b (spinPermLex π.symm) : M →ₗ[R] M) x := rfl
  have h2 : ∀ y, extSpinEquiv b π y =
      ExteriorAlgebra.map (b.equiv b (spinPermLex π) : M →ₗ[R] M) y := fun _ ↦ rfl
  rw [h1, b.exteriorContraction_equivFun, b.ExteriorAlgebra.equivFun.symm_apply_apply, h2,
    ← hmap, b.exteriorContraction_equivFun]

theorem fockSpinEquiv_conj_hubbardNumberOp {L N : ℕ} {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (b : Module.Basis (Lex (Fin L × Fin N)) R M)
    (π : Equiv.Perm (Fin N)) (i : Fin L) (σ : Fin N) :
    (fockSpinEquiv b π).conj (hubbardNumberOp b i σ) = hubbardNumberOp b i (π σ) := by
  rw [hubbardNumberOp_def, hubbardNumberOp_def, fockSpinEquiv_conj_mul,
    fockSpinEquiv_conj_exteriorCreation, fockSpinEquiv_conj_exteriorContraction]

/-- Discrete `S_N` spin-permutation invariance of the Hubbard Hamiltonian: conjugating by
`fockSpinEquiv b π` fixes `hubbardHamiltonian b adj t U μ`. -/
theorem fockSpinEquiv_conj_hubbardHamiltonian {L N : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (b : Module.Basis (Lex (Fin L × Fin N)) K M)
    (adj : SimpleGraph (Fin L)) [DecidableRel adj.Adj] (t U μ : K) (π : Equiv.Perm (Fin N)) :
    (fockSpinEquiv b π).conj (hubbardHamiltonian b adj t U μ) =
      hubbardHamiltonian b adj t U μ := by
  rw [hubbardHamiltonian_def]
  simp only [map_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [hubbardKinetic_def, map_smul, map_sum]
    refine congrArg ((-t) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : adj.Adj i j
    · simp only [hij, ↓reduceIte, map_sum, fockSpinEquiv_conj_mul,
        fockSpinEquiv_conj_exteriorCreation, fockSpinEquiv_conj_exteriorContraction]
      exact Equiv.sum_comp π
        (fun σ ↦ b.exteriorCreation (toLex (i, σ)) * b.exteriorContraction (toLex (j, σ)))
    · simp [hij]
  · rw [hubbardInteraction_def, map_smul, map_sum]
    refine congrArg ((U / 2) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hterm : ∀ σ₁ σ₂ : Fin N, (fockSpinEquiv b π).conj
        (if σ₁ ≠ σ₂ then hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ else 0) =
        if π σ₁ ≠ π σ₂ then
          hubbardNumberOp b i (π σ₁) * hubbardNumberOp b i (π σ₂) else 0 := by
      intro σ₁ σ₂
      split_ifs with h1 h2 h2
      · rw [fockSpinEquiv_conj_mul, fockSpinEquiv_conj_hubbardNumberOp,
          fockSpinEquiv_conj_hubbardNumberOp]
      · exact absurd (fun h ↦ h1 (π.injective h)) h2
      · exact absurd (fun h ↦ h2 (congrArg π h)) h1
      · exact map_zero _
    simp_rw [map_sum, hterm]
    have hinner : ∀ σ₁ : Fin N,
        (∑ σ₂ : Fin N, if π σ₁ ≠ π σ₂ then
          hubbardNumberOp b i (π σ₁) * hubbardNumberOp b i (π σ₂) else 0) =
          ∑ σ₂ : Fin N, if π σ₁ ≠ σ₂ then
            hubbardNumberOp b i (π σ₁) * hubbardNumberOp b i σ₂ else 0 :=
      fun σ₁ ↦ Equiv.sum_comp π
        (fun σ₂ ↦ if π σ₁ ≠ σ₂ then hubbardNumberOp b i (π σ₁) * hubbardNumberOp b i σ₂ else 0)
    simp_rw [hinner]
    exact Equiv.sum_comp π (fun σ₁ ↦ ∑ σ₂ : Fin N,
      if σ₁ ≠ σ₂ then hubbardNumberOp b i σ₁ * hubbardNumberOp b i σ₂ else 0)
  · rw [hubbardChemPot_def, map_smul, map_sum]
    refine congrArg ((-μ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_sum]; simp_rw [fockSpinEquiv_conj_hubbardNumberOp]
    exact Equiv.sum_comp π (fun σ ↦ hubbardNumberOp b i σ)

/-- Intertwining form of `S_N` spin-permutation invariance: `fockSpinEquiv b π` commutes with
`hubbardHamiltonian`. -/
theorem fockSpinEquiv_comp_hubbardHamiltonian {L N : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (b : Module.Basis (Lex (Fin L × Fin N)) K M)
    (adj : SimpleGraph (Fin L)) [DecidableRel adj.Adj] (t U μ : K) (π : Equiv.Perm (Fin N)) :
    (fockSpinEquiv b π : (Finset (Lex (Fin L × Fin N)) → K) →ₗ[K] _) ∘ₗ
        hubbardHamiltonian b adj t U μ =
      hubbardHamiltonian b adj t U μ ∘ₗ
        (fockSpinEquiv b π : (Finset (Lex (Fin L × Fin N)) → K) →ₗ[K] _) := by
  have h := fockSpinEquiv_conj_hubbardHamiltonian b adj t U μ π
  refine LinearMap.ext fun φ ↦ ?_
  simpa [LinearEquiv.conj_apply] using LinearMap.congr_fun h (fockSpinEquiv b π φ)

end HubbardHamiltonian

/-! ### Part A (continued): Interaction spin-site tensor contraction (`main.tex:60`) -/

section InteractionContraction

/-- Hubbard interaction vertex tensor (`main.tex:60`) at equal imaginary time:
`(U/2) δ_{i_α, i_β} δ_{σ_α, σ'_α} δ_{σ_β, σ'_β} (1 - δ_{σ_α, σ_β})`. -/
def hubbardInteractionTensor {L N : ℕ} {K : Type*} [Field K] (U : K) (iα iβ : Fin L)
    (σα σα' σβ σβ' : Fin N) : K :=
  if iα = iβ ∧ σα = σα' ∧ σβ = σβ' ∧ σα ≠ σβ then U / 2 else 0

theorem hubbardInteractionTensor_def {L N : ℕ} {K : Type*} [Field K] (U : K) (iα iβ : Fin L)
    (σα σα' σβ σβ' : Fin N) :
    hubbardInteractionTensor U iα iβ σα σα' σβ σβ' =
      if iα = iβ ∧ σα = σα' ∧ σβ = σβ' ∧ σα ≠ σβ then U / 2 else 0 := by rfl

@[simp]
theorem hubbardInteractionTensor_apply_diag {L N : ℕ} {K : Type*} [Field K] (U : K) (i : Fin L)
    (σα σβ : Fin N) :
    hubbardInteractionTensor U i i σα σα σβ σβ = if σα ≠ σβ then U / 2 else 0 := by
  rw [hubbardInteractionTensor_def]; simp

private lemma ratCast_spinMultiplicity {K : Type*} [Field K] [NeZero (2 : K)]
    (N m : ℕ) (edges : List (Fin m × Fin m)) :
    (spinMultiplicity N m edges : K) =
      (spinColorings N m edges : K) / (2 : K) ^ edges.length := by
  rw [spinMultiplicity_def]
  have hpden : (((spinColorings N m edges : ℚ)).den : K) ≠ 0 := by simp
  have hqnum : ((((2 : ℚ) ^ edges.length).num : ℤ) : K) ≠ 0 := by
    have h2 : (2 : ℚ) ^ edges.length = (((2 ^ edges.length : ℕ) : ℤ) : ℚ) := by norm_cast
    rw [h2, Rat.num_intCast]; push_cast; exact pow_ne_zero _ (NeZero.ne (2 : K))
  rw [Rat.cast_div_of_ne_zero hpden hqnum]; norm_cast

/-- Contracting `hubbardInteractionTensor` around `m` fermionic loops and `edges.length`
interaction lines at sites `sites k` yields `U ^ edges.length * (spinMultiplicity N m edges : K)`.
-/
theorem hubbardInteractionTensor_loop_sum_diag {L N m : ℕ} {K : Type*} [Field K]
    [NeZero (2 : K)] (U : K) (edges : List (Fin m × Fin m))
    (sites : Fin edges.length → Fin L) :
    ∑ σ : Fin m → Fin N,
      ∏ k : Fin edges.length,
        hubbardInteractionTensor U (sites k) (sites k)
          (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2) =
      U ^ edges.length * (spinMultiplicity N m edges : K) := by
  classical
  have hterm : ∀ σ : Fin m → Fin N,
      (∏ k : Fin edges.length, hubbardInteractionTensor U (sites k) (sites k)
        (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2)) =
        if ∀ e ∈ edges, σ e.1 ≠ σ e.2 then (U / 2) ^ edges.length else 0 := by
    intro σ
    by_cases hvalid : ∀ e ∈ edges, σ e.1 ≠ σ e.2
    · have hconst : ∀ k : Fin edges.length, hubbardInteractionTensor U (sites k) (sites k)
          (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2) = U / 2 := by
        intro k; rw [hubbardInteractionTensor_apply_diag]
        simp [hvalid _ (List.getElem_mem k.isLt)]
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ite_eq_left_iff.mpr (fun h ↦ absurd hvalid h)).symm
    · have hneg : ∃ e ∈ edges, σ e.1 = σ e.2 := by push Not at hvalid; exact hvalid
      obtain ⟨e, he, heq⟩ := hneg
      obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
      have hzero : (∏ k : Fin edges.length, hubbardInteractionTensor U (sites k) (sites k)
          (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : Fin edges.length)) ?_
        rw [hubbardInteractionTensor_apply_diag]; simp [hke, heq]
      rw [hzero]
      exact (ite_eq_right_iff.mpr (fun h ↦ absurd h hvalid)).symm
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, ← spinColorings_def, ratCast_spinMultiplicity, div_pow]
  have h2pow : (2 : K) ^ edges.length ≠ 0 := pow_ne_zero _ (NeZero.ne (2 : K))
  field_simp [h2pow]

/-- Full site-and-spin contraction of `hubbardInteractionTensor` around a diagram with `m`
fermionic loops and `edges.length` interaction lines, summing over `i_β` and `σ`. -/
theorem hubbardInteractionTensor_loop_sum {L N m : ℕ} {K : Type*} [Field K] [NeZero (2 : K)]
    (U : K) (edges : List (Fin m × Fin m)) (iα : Fin edges.length → Fin L) :
    ∑ iβ : Fin edges.length → Fin L, ∑ σ : Fin m → Fin N,
      ∏ k : Fin edges.length,
        hubbardInteractionTensor U (iα k) (iβ k)
          (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2) =
      U ^ edges.length * (spinMultiplicity N m edges : K) := by
  classical
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Fin m → Fin N,
      (∑ iβ : Fin edges.length → Fin L, ∏ k : Fin edges.length,
        hubbardInteractionTensor U (iα k) (iβ k)
          (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2)) =
        ∏ k : Fin edges.length, hubbardInteractionTensor U (iα k) (iα k)
          (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2) := by
    intro σ
    rw [← Fintype.prod_sum (fun k x ↦ hubbardInteractionTensor U (iα k) x
      (σ (edges[k]).1) (σ (edges[k]).1) (σ (edges[k]).2) (σ (edges[k]).2))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    refine Finset.sum_eq_single_of_mem (iα k) (Finset.mem_univ _) fun x _ hne ↦ ?_
    simp [hubbardInteractionTensor_def, hne.symm]
  simp_rw [hinner]
  exact hubbardInteractionTensor_loop_sum_diag U edges iα

end InteractionContraction

/-! ### Part B: Dlog-Padé singularity reconstruction (`main.tex:139-162`) -/

section DlogPade

/-- Logarithmic derivative of a formal power series: `Dlog(f) = f' * f⁻¹`. -/
noncomputable def dlogSeries {K : Type*} [Field K] (f : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.derivative f * f⁻¹

theorem dlogSeries_def {K : Type*} [Field K] (f : K⟦X⟧) :
    dlogSeries f = PowerSeries.derivative f * f⁻¹ := by rfl

/-- Scale invariance of `dlogSeries` under nonzero scalar multiplication. -/
theorem dlogSeries_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (f : K⟦X⟧) :
    dlogSeries (c • f) = dlogSeries f := by
  rw [dlogSeries_def, PowerSeries.smul_eq_C_mul, Derivation.leibniz, PowerSeries.derivative_C,
    smul_zero, add_zero, smul_eq_mul, PowerSeries.mul_inv_rev, PowerSeries.C_inv]
  calc (PowerSeries.C c * PowerSeries.derivative f) * (f⁻¹ * PowerSeries.C c⁻¹)
      = (PowerSeries.C c * PowerSeries.C c⁻¹) * (PowerSeries.derivative f * f⁻¹) := by ring
    _ = dlogSeries f := by rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, dlogSeries_def]

/-- Product rule for `dlogSeries` on series with nonzero constant terms:
`Dlog(g * h) = Dlog(g) + Dlog(h)`. -/
theorem dlogSeries_mul {K : Type*} [Field K] {g h : K⟦X⟧} (hg : g.constantCoeff ≠ 0)
    (hh : h.constantCoeff ≠ 0) :
    dlogSeries (g * h) = dlogSeries g + dlogSeries h := by
  rw [dlogSeries_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev,
    add_mul]
  have hg_inv : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg
  have hh_inv : h * h⁻¹ = 1 := PowerSeries.mul_inv_cancel h hh
  calc g * PowerSeries.derivative h * (h⁻¹ * g⁻¹) + h * PowerSeries.derivative g * (h⁻¹ * g⁻¹)
      = (g * g⁻¹) * (PowerSeries.derivative h * h⁻¹) +
          (h * h⁻¹) * (PowerSeries.derivative g * g⁻¹) := by ring
    _ = dlogSeries g + dlogSeries h := by
          rw [hg_inv, hh_inv, one_mul, one_mul, add_comm, dlogSeries_def, dlogSeries_def]

/-- Simple algebraic singularity `(1 - X / Uc)^{-γ}` at `Uc` with critical exponent `γ`:
`f(0) ≠ 0` and `(Uc - X) * f'(X) = γ * f(X)`. -/
def HasSimpleAlgSingularity {K : Type*} [Field K] (f : K⟦X⟧) (Uc γ : K) : Prop :=
  f.constantCoeff ≠ 0 ∧
    (PowerSeries.C Uc - PowerSeries.X) * PowerSeries.derivative f = PowerSeries.C γ * f

theorem hasSimpleAlgSingularity_def {K : Type*} [Field K] (f : K⟦X⟧) (Uc γ : K) :
    HasSimpleAlgSingularity f Uc γ =
      (f.constantCoeff ≠ 0 ∧
        (PowerSeries.C Uc - PowerSeries.X) * PowerSeries.derivative f = PowerSeries.C γ * f) := by
  rfl

@[simp, grind =]
theorem hasSimpleAlgSingularity_iff {K : Type*} [Field K] (f : K⟦X⟧) (Uc γ : K) :
    HasSimpleAlgSingularity f Uc γ ↔
      f.constantCoeff ≠ 0 ∧
        (PowerSeries.C Uc - PowerSeries.X) * PowerSeries.derivative f = PowerSeries.C γ * f := by
  rfl

/-- Taylor coefficients of `(1 - X / Uc)^{-γ}`: `a₀ = 1`, `a_{k+1} = a_k (γ + k) / ((k+1) Uc)`. -/
def algSingularityCoeff {K : Type*} [Field K] (Uc γ : K) : ℕ → K
  | 0 => 1
  | k + 1 => algSingularityCoeff Uc γ k * (γ + (k : K)) / (((k : K) + 1) * Uc)

@[simp]
theorem algSingularityCoeff_zero {K : Type*} [Field K] (Uc γ : K) :
    algSingularityCoeff Uc γ 0 = 1 := by rfl

@[simp]
theorem algSingularityCoeff_succ {K : Type*} [Field K] (Uc γ : K) (k : ℕ) :
    algSingularityCoeff Uc γ (k + 1) =
      algSingularityCoeff Uc γ k * (γ + (k : K)) / (((k : K) + 1) * Uc) := by rfl

/-- Explicit power series witness `(1 - X / Uc)^{-γ}` in `K⟦X⟧`. -/
noncomputable def algSingularitySeries {K : Type*} [Field K] (Uc γ : K) : K⟦X⟧ :=
  PowerSeries.mk (algSingularityCoeff Uc γ)

@[simp]
theorem coeff_algSingularitySeries {K : Type*} [Field K] (Uc γ : K) (k : ℕ) :
    (algSingularitySeries Uc γ).coeff k = algSingularityCoeff Uc γ k := by
  rw [algSingularitySeries, PowerSeries.coeff_mk]

/-- Non-vacuity of `HasSimpleAlgSingularity`: for `Uc ≠ 0` over `[CharZero K]`,
`algSingularitySeries Uc γ` has a simple algebraic singularity at `Uc` with exponent `γ`. -/
theorem algSingularitySeries_hasSimpleAlgSingularity {K : Type*} [Field K] [CharZero K]
    {Uc γ : K} (hUc : Uc ≠ 0) :
    HasSimpleAlgSingularity (algSingularitySeries Uc γ) Uc γ := by
  refine ⟨?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_algSingularitySeries,
      algSingularityCoeff_zero]
    exact one_ne_zero
  · ext k
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      coeff_algSingularitySeries, PowerSeries.coeff_C_mul, coeff_algSingularitySeries,
      ← pow_one (PowerSeries.X : K⟦X⟧), PowerSeries.coeff_X_pow_mul']
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_add, mul_one, algSingularityCoeff_succ,
        algSingularityCoeff_zero, add_zero, one_mul]
      simp; field_simp [hUc]
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_derivative,
        coeff_algSingularitySeries, algSingularityCoeff_succ, Nat.cast_add, Nat.cast_one]
      have hk1 : (k : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      field_simp [hUc, hk1]; ring

/-- Exact logarithmic derivative of a series with a simple algebraic singularity at `Uc`:
`Dlog(f) = (γ / Uc) * (1 - X / Uc)⁻¹`. -/
theorem dlogSeries_eq_of_hasSimpleAlgSingularity {K : Type*} [Field K] {f : K⟦X⟧} {Uc γ : K}
    (hUc : Uc ≠ 0) (hf : HasSimpleAlgSingularity f Uc γ) :
    dlogSeries f = PowerSeries.C (γ / Uc) * (1 - PowerSeries.C Uc⁻¹ * PowerSeries.X)⁻¹ := by
  have hg_const : (1 - PowerSeries.C Uc⁻¹ * PowerSeries.X : K⟦X⟧).constantCoeff ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hg_const, dlogSeries_def, mul_right_comm, eq_comm,
    PowerSeries.eq_mul_inv_iff_mul_eq hf.1, eq_comm]
  have hfac : (1 - PowerSeries.C Uc⁻¹ * PowerSeries.X : K⟦X⟧) =
      PowerSeries.C Uc⁻¹ * (PowerSeries.C Uc - PowerSeries.X) := by
    rw [mul_sub, ← map_mul, inv_mul_cancel₀ hUc, map_one]
  rw [hfac]
  calc PowerSeries.derivative f * (PowerSeries.C Uc⁻¹ * (PowerSeries.C Uc - PowerSeries.X))
      = PowerSeries.C Uc⁻¹ * ((PowerSeries.C Uc - PowerSeries.X) * PowerSeries.derivative f) := by
        ring
    _ = PowerSeries.C Uc⁻¹ * (PowerSeries.C γ * f) := by rw [hf.2]
    _ = PowerSeries.C (γ / Uc) * f := by rw [← mul_assoc, ← map_mul, div_eq_inv_mul]

/-- Exact `[m/n]` Baker Padé approximant to `dlogSeries f` for `n ≥ 1`, exhibiting `Uc` as the
exact denominator root and `γ` as the critical-exponent residue (`main.tex:154`). -/
theorem isBakerPadeApprox_dlogSeries_of_algSingularity {K : Type*} [Field K] {f : K⟦X⟧}
    {Uc γ : K} (hUc : Uc ≠ 0) (hf : HasSimpleAlgSingularity f Uc γ) (m : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    let P : K[X] := Polynomial.C (γ / Uc)
    let Q : K[X] := 1 - Polynomial.C Uc⁻¹ * Polynomial.X
    PowerSeries.IsBakerPadeApprox (dlogSeries f) m n P Q ∧
      Q.eval Uc = 0 ∧ -P.eval Uc / Q.derivative.eval Uc = γ := by
  intro P Q
  have hQ_coe : (Q : K⟦X⟧) = 1 - PowerSeries.C Uc⁻¹ * PowerSeries.X := by simp [Q]
  have hQ_const : (Q : K⟦X⟧).constantCoeff ≠ 0 := by rw [hQ_coe]; simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [P]
  · refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
    exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hn
  · simp [Q]
  · intro k _
    rw [dlogSeries_eq_of_hasSimpleAlgSingularity hUc hf, ← hQ_coe, mul_left_comm (Q : K⟦X⟧),
      PowerSeries.mul_inv_cancel (Q : K⟦X⟧) hQ_const, mul_one]
    simp [P]
  · simp [Q, inv_mul_cancel₀ hUc]
  · have hQd : Q.derivative = -Polynomial.C Uc⁻¹ := by simp [Q]
    rw [hQd]; simp only [P, Polynomial.eval_neg, Polynomial.eval_C]; field_simp [hUc]

/-- Cramer–Toeplitz `[m/1]` Padé denominator of `dlogSeries f` equals `1 - X / Uc` whenever
`det A_m^{(1)} ≠ 0`. -/
theorem padeDenPoly_dlogSeries_eq {K : Type*} [Field K] {f : K⟦X⟧} {Uc γ : K}
    (hUc : Uc ≠ 0) (hf : HasSimpleAlgSingularity f Uc γ) (m : ℕ)
    (hA : (PowerSeries.padeAMatrix (fun k ↦ (dlogSeries f).coeff k) m 1).det ≠ 0) :
    PowerSeries.padeDenPoly (fun k ↦ (dlogSeries f).coeff k) m 1 =
      1 - Polynomial.C Uc⁻¹ * Polynomial.X := by
  have hb := (isBakerPadeApprox_dlogSeries_of_algSingularity hUc hf m le_rfl).1
  have hmk : PowerSeries.mk (fun k ↦ (dlogSeries f).coeff k) = dlogSeries f :=
    PowerSeries.ext fun k ↦ PowerSeries.coeff_mk k _
  have hfrob : PowerSeries.IsFrobeniusPadeApprox
      (PowerSeries.mk fun k ↦ (dlogSeries f).coeff k) m 1
      (Polynomial.C (γ / Uc)) (1 - Polynomial.C Uc⁻¹ * Polynomial.X) := by
    rw [hmk]; exact hb.isFrobeniusPadeApprox
  have heq := PowerSeries.eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA hfrob
  have hQ0 : (1 - Polynomial.C Uc⁻¹ * Polynomial.X : K[X]).eval 0 = 1 := by simp
  rw [hQ0, one_smul] at heq
  exact heq.symm

/-- Exact Cramer–Toeplitz pole reconstruction: when `det A_m^{(1)} ≠ 0`, `padeDenPoly` has `Uc`
as its exact root. -/
theorem padeDenPoly_dlogSeries_root_eq {K : Type*} [Field K] {f : K⟦X⟧} {Uc γ : K}
    (hUc : Uc ≠ 0) (hf : HasSimpleAlgSingularity f Uc γ) (m : ℕ)
    (hA : (PowerSeries.padeAMatrix (fun k ↦ (dlogSeries f).coeff k) m 1).det ≠ 0) :
    (PowerSeries.padeDenPoly (fun k ↦ (dlogSeries f).coeff k) m 1).eval Uc = 0 := by
  rw [padeDenPoly_dlogSeries_eq hUc hf m hA]; simp [inv_mul_cancel₀ hUc]

/-- Nonvanishing of `det A_m^{(1)}` whenever `γ ≠ 0` and `Uc ≠ 0`. -/
theorem padeAMatrix_dlogSeries_det_ne_zero {K : Type*} [Field K] {f : K⟦X⟧} {Uc γ : K}
    (hUc : Uc ≠ 0) (hγ : γ ≠ 0) (hf : HasSimpleAlgSingularity f Uc γ) (m : ℕ) :
    (PowerSeries.padeAMatrix (fun k ↦ (dlogSeries f).coeff k) m 1).det ≠ 0 := by
  have hinv : (1 - PowerSeries.C Uc⁻¹ * PowerSeries.X : K⟦X⟧)⁻¹ =
      PowerSeries.mk (fun j ↦ (Uc⁻¹) ^ j) := by
    refine (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr ?_
    ext j
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (PowerSeries.mk _), mul_assoc, map_sub,
      PowerSeries.coeff_C_mul, ← pow_one (PowerSeries.X : K⟦X⟧), PowerSeries.coeff_mul_X_pow']
    rcases j with _ | j
    · simp
    · simp [pow_succ']; ring
  rw [Matrix.det_fin_one, PowerSeries.padeAMatrix_apply, Fin.val_zero]
  simp only [Nat.cast_zero, add_zero, sub_zero, PowerSeries.seqCoeff_ofNat,
    dlogSeries_eq_of_hasSimpleAlgSingularity hUc hf, hinv, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  exact mul_ne_zero (div_ne_zero hγ hUc) (pow_ne_zero m (inv_ne_zero hUc))

/-- Meromorphic perturbation (`main.tex:154`): when `f = g * h` with `g` having a simple algebraic
singularity at `Uc` of exponent `γ` and `h` regular at `0` (`h.constantCoeff ≠ 0`), `Dlog(f)`
splits into the simple pole at `Uc` plus `Dlog(h)`. -/
theorem dlogSeries_meromorphic_perturbation {K : Type*} [Field K] {f g h : K⟦X⟧} {Uc γ : K}
    (hUc : Uc ≠ 0) (hf : f = g * h) (hg : HasSimpleAlgSingularity g Uc γ)
    (hh : h.constantCoeff ≠ 0) :
    dlogSeries f =
      PowerSeries.C (γ / Uc) * (1 - PowerSeries.C Uc⁻¹ * PowerSeries.X)⁻¹ + dlogSeries h := by
  subst hf; rw [dlogSeries_mul hg.1 hh, dlogSeries_eq_of_hasSimpleAlgSingularity hUc hg]

end DlogPade

end

end Papers.arxiv_2309_13774
