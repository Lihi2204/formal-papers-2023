module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohdai Kuroiwa, Yuya O. Nakagawa,
   "Averaging gate approximation error and performance of Unitary Coupled Cluster ansatz in
   Pre-FTQC Era", arXiv:2301.04150, https://arxiv.org/abs/2301.04150, DOI:
   https://doi.org/10.22331/q-2025-07-21-1800. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04150.ErrorAveraging

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Averaged and Naive Circuit Approximation Error Bounds

Formalizes Section 5.1 (`\label{subsec:SK_error_UCC}`, `main.tex:471-645`) and Remark
`\label{remark:triangle}` of Kuroiwa and Nakagawa (`arXiv:2301.04150`).

## Main definitions

- `unitaryChannel`: unitary conjugation channel `ρ ↦ U ρ Uᴴ`.
- `depolStep`: noisy layer `ℰ_i ∘ 𝒰_i(ρ) = (1 - p) U_i ρ U_iᴴ + p Δ_i(U_i ρ U_iᴴ)`.
- `idealCircuit`: ideal `L`-layer unitary circuit `𝒰_L ∘ ⋯ ∘ 𝒰_1(ρ₀)` (`main.tex:487`).
- `noisyCircuit`: averaged noisy circuit `ℰ_L ∘ 𝒰_L ∘ ⋯ ∘ ℰ_1 ∘ 𝒰_1(ρ₀)` (`main.tex:478`).
- `depolarizedBranch`: intermediate error-branch state `ρ_i` (`main.tex:510`).
- `circuitUnitary`: composed unitary `U_L ⋯ U_1` (`main.tex:562`).
- `prefixState`: prefix state `ρ̃_i` for the triangle-inequality telescoping bound (`main.tex:589`).
- `liftSingleQubit` and `localCompletelyDepol`: concrete `n`-qubit embedding of single-qubit
  operators and the single-qubit completely depolarizing channel `Δ_q`.

## Main results

- `noisyCircuit_eq_convex_comb`: exact expansion
  `𝒩(ρ₀) = (1 - p)^L 𝒰(ρ₀) + ∑_{i=1}^L p (1 - p)^{i-1} ρ_i` (`main.tex:505`).
- `traceNorm_noisyCircuit_sub_idealCircuit_le`: trace-norm bound
  `‖𝒩(ρ₀) - 𝒰(ρ₀)‖₁ ≤ 2 (1 - (1 - p)^L)` (`\label{eq:eps_tot}`, `main.tex:520`).
- `norm_energy_noisyCircuit_sub_idealCircuit_le`: energy error bound
  `|Tr(𝒩(ρ₀) H) - Tr(𝒰(ρ₀) H)| ≤ 2 ‖H‖ (1 - (1 - p)^L)` (`\label{eq:SK_energy}`,
  `main.tex:545`).
- `traceNorm_noisyCircuit_errorAngle_isBigO_sq` and
  `norm_energy_noisyCircuit_errorAngle_isBigO_sq`: quadratic `O(ε²)` total circuit and energy
  error scaling under Haar averaging (`main.tex:521`, `545`).
- `traceNorm_idealCircuit_sub_le_sum`, `traceNorm_naive_circuit_le`, and
  `norm_energy_naive_circuit_le`: naive triangle-inequality bounds `2 L ε` and `2 ‖H‖ L ε`
  (Remark `\label{remark:triangle}`, `main.tex:598`, `628`, `642`).
-/

public section

namespace Papers.arxiv_2301_04150

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator Topology
open Filter

section DepolarizingCircuitBounds

variable {d : Type*} [Fintype d]

/-- Unitary conjugation channel `𝒰(ρ) = U ρ Uᴴ`. -/
def unitaryChannel (U ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  U * ρ * Uᴴ

/-- Single noisy circuit layer `ℰ ∘ 𝒰(ρ) = (1 - p) U ρ Uᴴ + p Δ(U ρ Uᴴ)` (`main.tex:478`,
`495`). -/
def depolStep (p : ℝ) (Δ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U ρ : Matrix d d ℂ) :
    Matrix d d ℂ :=
  ((1 - p : ℝ) : ℂ) • unitaryChannel U ρ + (p : ℂ) • Δ (unitaryChannel U ρ)

/-- Ideal `L`-layer unitary circuit `𝒰_L ∘ ⋯ ∘ 𝒰_1(ρ₀)` (`main.tex:487`). -/
def idealCircuit : ∀ {L : ℕ}, (Fin L → Matrix d d ℂ) → Matrix d d ℂ → Matrix d d ℂ
  | 0, _, ρ => ρ
  | L + 1, U, ρ =>
      unitaryChannel (U (Fin.last L)) (idealCircuit (fun j => U j.castSucc) ρ)

/-- Noisy `L`-layer circuit `ℰ_L ∘ 𝒰_L ∘ ⋯ ∘ ℰ_1 ∘ 𝒰_1(ρ₀)` (`main.tex:478`). -/
def noisyCircuit : ∀ {L : ℕ} (_p : ℝ),
    (Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) → (Fin L → Matrix d d ℂ) →
    Matrix d d ℂ → Matrix d d ℂ
  | 0, _, _, _, ρ => ρ
  | L + 1, p, Δ, U, ρ =>
      depolStep p (Δ (Fin.last L)) (U (Fin.last L))
        (noisyCircuit p (fun j => Δ j.castSucc) (fun j => U j.castSucc) ρ)

/-- Intermediate depolarized branch state `ρ_i` (`main.tex:510`):
`(ℰ_L ∘ 𝒰_L) ∘ ⋯ ∘ (ℰ_{i+1} ∘ 𝒰_{i+1}) ∘ Δ_i ∘ 𝒰_i ∘ ⋯ ∘ 𝒰_1(ρ₀)`. -/
def depolarizedBranch : ∀ {L : ℕ} (_p : ℝ),
    (Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) → (Fin L → Matrix d d ℂ) →
    Matrix d d ℂ → Fin L → Matrix d d ℂ
  | 0, _, _, _, _, i => Fin.elim0 i
  | L + 1, p, Δ, U, ρ, i =>
      Fin.lastCases
        (Δ (Fin.last L) (idealCircuit U ρ))
        (fun j => depolStep p (Δ (Fin.last L)) (U (Fin.last L))
          (depolarizedBranch p (fun k => Δ k.castSucc) (fun k => U k.castSucc) ρ j))
        i

private theorem unitaryChannel_add (U A B : Matrix d d ℂ) :
    unitaryChannel U (A + B) = unitaryChannel U A + unitaryChannel U B := by
  simp [unitaryChannel, mul_add, add_mul]

private theorem unitaryChannel_smul (U : Matrix d d ℂ) (c : ℂ) (A : Matrix d d ℂ) :
    unitaryChannel U (c • A) = c • unitaryChannel U A := by
  simp [unitaryChannel]

private theorem depolStep_add (p : ℝ) (Δ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (U A B : Matrix d d ℂ) :
    depolStep p Δ U (A + B) = depolStep p Δ U A + depolStep p Δ U B := by
  simp only [depolStep, unitaryChannel_add, map_add, smul_add]
  abel

private theorem depolStep_smul (p : ℝ) (Δ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (U : Matrix d d ℂ) (c : ℂ) (A : Matrix d d ℂ) :
    depolStep p Δ U (c • A) = c • depolStep p Δ U A := by
  rw [depolStep, depolStep, unitaryChannel_smul, map_smul, smul_add, smul_comm c, smul_comm c]

private theorem depolStep_sum {ι : Type*} (s : Finset ι) (p : ℝ)
    (Δ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U : Matrix d d ℂ) (f : ι → Matrix d d ℂ) :
    depolStep p Δ U (∑ i ∈ s, f i) = ∑ i ∈ s, depolStep p Δ U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [depolStep, unitaryChannel]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, depolStep_add, ih, Finset.sum_insert ha]

/-- Exact convex-combination expansion of the noisy circuit (`main.tex:505`):
`𝒩_UCC(ρ₀) = (1 - p)^L 𝒰_UCC(ρ₀) + ∑_{i=0}^{L-1} p (1 - p)^i ρ_i`. -/
theorem noisyCircuit_eq_convex_comb {L : ℕ} (p : ℝ)
    (Δ : Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (U : Fin L → Matrix d d ℂ)
    (ρ : Matrix d d ℂ) :
    noisyCircuit p Δ U ρ =
      (((1 - p) ^ L : ℝ) : ℂ) • idealCircuit U ρ +
        ∑ i : Fin L, ((p * (1 - p) ^ i.val : ℝ) : ℂ) • depolarizedBranch p Δ U ρ i := by
  induction L with
  | zero =>
      simp [noisyCircuit, idealCircuit]
  | succ L ih =>
      simp only [noisyCircuit]
      rw [ih (fun j => Δ j.castSucc) (fun j => U j.castSucc)]
      rw [depolStep_add, depolStep_smul, depolStep_sum]
      simp only [depolStep_smul]
      have hfirst :
          (((1 - p) ^ L : ℝ) : ℂ) •
            depolStep p (Δ (Fin.last L)) (U (Fin.last L))
              (idealCircuit (fun j => U j.castSucc) ρ) =
          (((1 - p) ^ (L + 1) : ℝ) : ℂ) • idealCircuit U ρ +
            ((p * (1 - p) ^ L : ℝ) : ℂ) • depolarizedBranch p Δ U ρ (Fin.last L) := by
        simp only [depolStep, idealCircuit, depolarizedBranch, Fin.lastCases_last, smul_add,
          smul_smul]
        congr 1
        · congr 1
          push_cast
          ring
        · congr 1
          push_cast
          ring
      rw [hfirst, Fin.sum_univ_castSucc]
      have hsum :
          ∑ x : Fin L, ((p * (1 - p) ^ x.val : ℝ) : ℂ) •
            depolStep p (Δ (Fin.last L)) (U (Fin.last L))
              (depolarizedBranch p (fun j => Δ j.castSucc) (fun j => U j.castSucc) ρ x) =
          ∑ x : Fin L, ((p * (1 - p) ^ x.castSucc.val : ℝ) : ℂ) •
            depolarizedBranch p Δ U ρ x.castSucc := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [depolarizedBranch, Fin.lastCases_castSucc, Fin.val_castSucc]
      rw [hsum]
      simp only [Fin.val_last]
      abel

/-- Convex combination of two density matrices is a density matrix. -/
private theorem isDensityMatrix_convex_comb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ σ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    Cslib.Quantum.IsDensityMatrix (((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • σ) := by
  have hsm : ∀ (c : ℝ) (M : Matrix d d ℂ), (c : ℂ) • M = c • M := fun c M => by
    ext i j; simp [Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [hsm, hsm]
    exact (hρ.posSemidef.smul (by linarith)).add (hσ.posSemidef.smul hp0)
  · simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hρ.trace_eq_one, hσ.trace_eq_one,
      mul_one]
    push_cast
    ring

/-- The ideal unitary circuit preserves density matrices. -/
theorem isDensityMatrix_idealCircuit [DecidableEq d] {L : ℕ} {U : Fin L → Matrix d d ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ) {ρ : Matrix d d ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (idealCircuit U ρ) := by
  induction L with
  | zero => exact hρ
  | succ L ih =>
      exact (ih (fun j => hU j.castSucc)).conj_unitary (hU (Fin.last L))

/-- A single depolarizing layer preserves density matrices when `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_depolStep [DecidableEq d] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΔ : ∀ σ, Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ σ))
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (depolStep p Δ U ρ) := by
  have hUρ : Cslib.Quantum.IsDensityMatrix (unitaryChannel U ρ) := hρ.conj_unitary hU
  exact isDensityMatrix_convex_comb hp0 hp1 hUρ (hΔ _ hUρ)

/-- The noisy circuit preserves density matrices when `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_noisyCircuit [DecidableEq d] {L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΔ : ∀ i σ, Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ i σ))
    {U : Fin L → Matrix d d ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (noisyCircuit p Δ U ρ) := by
  induction L with
  | zero => exact hρ
  | succ L ih =>
      exact isDensityMatrix_depolStep hp0 hp1 (hΔ (Fin.last L)) (hU (Fin.last L))
        (ih (fun j => hΔ j.castSucc) (fun j => hU j.castSucc))

/-- Every depolarized branch state `ρ_i` is a valid density matrix (`main.tex:508-511`). -/
theorem isDensityMatrix_depolarizedBranch [DecidableEq d] {L : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {Δ : Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΔ : ∀ i σ, Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ i σ))
    {U : Fin L → Matrix d d ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i : Fin L) :
    Cslib.Quantum.IsDensityMatrix (depolarizedBranch p Δ U ρ i) := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
      refine Fin.lastCases ?_ ?_ i
      · simp only [depolarizedBranch, Fin.lastCases_last]
        exact hΔ (Fin.last L) _ (isDensityMatrix_idealCircuit hU hρ)
      · intro j
        simp only [depolarizedBranch, Fin.lastCases_castSucc]
        exact isDensityMatrix_depolStep hp0 hp1 (hΔ (Fin.last L)) (hU (Fin.last L))
          (ih (fun k => hΔ k.castSucc) (fun k => hU k.castSucc) j)

/-- Geometric series identity `∑_{i=0}^{L-1} p (1 - p)^i = 1 - (1 - p)^L` (`main.tex:519-520`). -/
theorem sum_geom_depol (L : ℕ) (p : ℝ) :
    ∑ i : Fin L, p * (1 - p) ^ i.val = 1 - (1 - p) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring

private theorem traceNorm_sum_le [DecidableEq d] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix d d ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Total trace-norm error bound under averaged depolarizing noise
(`\label{eq:eps_tot}`, `main.tex:520`):
`‖𝒩_UCC(ρ₀) - 𝒰_UCC(ρ₀)‖₁ ≤ 2 (1 - (1 - p)^L)`. -/
theorem traceNorm_noisyCircuit_sub_idealCircuit_le [DecidableEq d] {L : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΔ : ∀ i σ, Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ i σ))
    {U : Fin L → Matrix d d ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (noisyCircuit p Δ U ρ - idealCircuit U ρ).traceNorm ≤ 2 * (1 - (1 - p) ^ L) := by
  have hdiff : noisyCircuit p Δ U ρ - idealCircuit U ρ =
      (((1 - p) ^ L - 1 : ℝ) : ℂ) • idealCircuit U ρ +
        ∑ i : Fin L, ((p * (1 - p) ^ i.val : ℝ) : ℂ) • depolarizedBranch p Δ U ρ i := by
    rw [noisyCircuit_eq_convex_comb p Δ U ρ]
    have hcoeff : (((1 - p) ^ L - 1 : ℝ) : ℂ) • idealCircuit U ρ =
        (((1 - p) ^ L : ℝ) : ℂ) • idealCircuit U ρ - idealCircuit U ρ := by
      push_cast
      rw [sub_smul, one_smul]
    rw [hcoeff]
    abel
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have hpow_le : (1 - p) ^ L ≤ 1 := pow_le_one₀ h1p_nonneg (by linarith)
  have htr_ideal : (idealCircuit U ρ).traceNorm = 1 :=
    traceNorm_eq_one_of_isDensityMatrix (isDensityMatrix_idealCircuit hU hρ)
  have htr_branch : ∀ i : Fin L, (depolarizedBranch p Δ U ρ i).traceNorm = 1 := fun i =>
    traceNorm_eq_one_of_isDensityMatrix (isDensityMatrix_depolarizedBranch hp0 hp1 hΔ hU hρ i)
  rw [hdiff]
  calc
    ((((1 - p) ^ L - 1 : ℝ) : ℂ) • idealCircuit U ρ +
        ∑ i : Fin L, ((p * (1 - p) ^ i.val : ℝ) : ℂ) • depolarizedBranch p Δ U ρ i).traceNorm
      ≤ ((((1 - p) ^ L - 1 : ℝ) : ℂ) • idealCircuit U ρ).traceNorm +
          (∑ i : Fin L, ((p * (1 - p) ^ i.val : ℝ) : ℂ) •
            depolarizedBranch p Δ U ρ i).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ (1 - (1 - p) ^ L) + ∑ i : Fin L, p * (1 - p) ^ i.val := by
        refine add_le_add ?_ ?_
        · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, htr_ideal, mul_one,
            abs_of_nonpos (by linarith)]
          ring_nf
          exact le_rfl
        · refine (traceNorm_sum_le Finset.univ _).trans ?_
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, htr_branch i, mul_one,
            abs_of_nonneg (mul_nonneg hp0 (pow_nonneg h1p_nonneg _))]
    _ = 2 * (1 - (1 - p) ^ L) := by
        rw [sum_geom_depol L p]
        ring

/-- Elementary Bernoulli linearization bound: `2 (1 - (1 - p)^L) ≤ 2 L p` for `p ≤ 1`
(`main.tex:521`). -/
theorem two_mul_one_sub_pow_le_two_mul_mul (L : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    2 * (1 - (1 - p) ^ L) ≤ 2 * (L : ℝ) * p := by
  have h : 1 - (L : ℝ) * p ≤ (1 - p) ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
        push_cast
        have h1p : 0 ≤ 1 - p := by linarith
        calc
          1 - ((L : ℝ) + 1) * p ≤ (1 - (L : ℝ) * p) * (1 - p) := by
            have : 0 ≤ (L : ℝ) * p ^ 2 := by positivity
            nlinarith
          _ ≤ (1 - p) ^ L * (1 - p) := mul_le_mul_of_nonneg_right ih h1p
          _ = (1 - p) ^ (L + 1) := by rw [pow_succ]
  linarith

/-- Observable / Hamiltonian energy expectation error bound under averaged depolarizing noise
(`\label{eq:SK_energy}`, `main.tex:542-545`):
`|Tr(𝒩_UCC(ρ₀) H) - Tr(𝒰_UCC(ρ₀) H)| ≤ 2 ‖H‖ (1 - (1 - p)^L)`. -/
theorem norm_energy_noisyCircuit_sub_idealCircuit_le [DecidableEq d] {L : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΔ : ∀ i σ, Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ i σ))
    {U : Fin L → Matrix d d ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (H : Matrix d d ℂ) :
    ‖(noisyCircuit p Δ U ρ * H).trace - (idealCircuit U ρ * H).trace‖ ≤
      2 * ‖H‖ * (1 - (1 - p) ^ L) := by
  have htr : (noisyCircuit p Δ U ρ * H).trace - (idealCircuit U ρ * H).trace =
      ((noisyCircuit p Δ U ρ - idealCircuit U ρ) * H).trace := by
    rw [sub_mul, Matrix.trace_sub]
  rw [htr]
  calc
    ‖((noisyCircuit p Δ U ρ - idealCircuit U ρ) * H).trace‖
      ≤ (noisyCircuit p Δ U ρ - idealCircuit U ρ).traceNorm * ‖H‖ :=
        norm_trace_mul_le_traceNorm_mul_l2_opNorm _ _
    _ ≤ (2 * (1 - (1 - p) ^ L)) * ‖H‖ :=
        mul_le_mul_of_nonneg_right
          (traceNorm_noisyCircuit_sub_idealCircuit_le hp0 hp1 hΔ hU hρ) (norm_nonneg H)
    _ = 2 * ‖H‖ * (1 - (1 - p) ^ L) := by ring

/-- Quadratic `O(ε²)` total circuit error scaling combining the Haar-averaged depolarizing
probability `exactDepolProb (errorAngle ε)` with `traceNorm_noisyCircuit_sub_idealCircuit_le`
(`main.tex:521`, `526`). -/
theorem traceNorm_noisyCircuit_errorAngle_isBigO_sq [DecidableEq d] {L : ℕ}
    {Δ : Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΔ : ∀ i σ, Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ i σ))
    {U : Fin L → Matrix d d ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (fun ε : ℝ =>
        (noisyCircuit (exactDepolProb (errorAngle ε)) Δ U ρ -
          idealCircuit U ρ).traceNorm) =O[𝓝[≥] 0]
      (fun ε : ℝ => ε ^ 2) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp exactDepolProb_errorAngle_isBigO_sq
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  set K : ℝ := max C 0
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (L : ℝ) * K, ?_⟩
  have hr_pos : 0 < min (1 : ℝ) (1 / Real.sqrt (K + 1)) := by
    refine lt_min zero_lt_one ?_
    exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  filter_upwards [hC, Icc_mem_nhdsGE hr_pos] with ε hεC ⟨hε0, hεr⟩
  have hε1 : ε ≤ 1 := hεr.trans (min_le_left _ _)
  have hεK : ε ≤ 1 / Real.sqrt (K + 1) := hεr.trans (min_le_right _ _)
  have hp_bound : |exactDepolProb (errorAngle ε)| ≤ K * ε ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)] at hεC
    exact hεC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg ε))
  have hp_nonneg : 0 ≤ exactDepolProb (errorAngle ε) := by
    by_cases h0 : ε = 0
    · subst h0
      have h0' : |exactDepolProb (errorAngle 0)| ≤ 0 := by simpa using hp_bound
      have h0eq : exactDepolProb (errorAngle 0) = 0 := abs_nonpos_iff.mp h0'
      linarith
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm h0)
      have hδ_pos : 0 < errorAngle ε := by
        have hcos := one_sub_cos_errorAngle hε0 (by linarith)
        by_contra hle
        push Not at hle
        have hδ0 : errorAngle ε = 0 := le_antisymm hle (errorAngle_nonneg ε)
        rw [hδ0, Real.cos_zero] at hcos
        nlinarith
      exact (exactDepolProb_bounds hδ_pos).1
  have hp_le_one : exactDepolProb (errorAngle ε) ≤ 1 := by
    have hsq : ε ^ 2 ≤ 1 / (K + 1) := by
      have h1 : ε ^ 2 ≤ (1 / Real.sqrt (K + 1)) ^ 2 := pow_le_pow_left₀ hε0 hεK 2
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h1
      exact h1
    have hle : exactDepolProb (errorAngle ε) ≤ K * (1 / (K + 1)) := by
      have := (le_abs_self _).trans hp_bound
      exact this.trans (mul_le_mul_of_nonneg_left hsq hC0)
    have hK1 : K * (1 / (K + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    exact hle.trans hK1
  have htr_le := traceNorm_noisyCircuit_sub_idealCircuit_le hp_nonneg hp_le_one hΔ hU hρ
  have hlin := two_mul_one_sub_pow_le_two_mul_mul L hp_le_one
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Matrix.traceNorm_nonneg _), abs_of_nonneg (sq_nonneg ε)]
  calc
    (noisyCircuit (exactDepolProb (errorAngle ε)) Δ U ρ - idealCircuit U ρ).traceNorm
      ≤ 2 * (L : ℝ) * exactDepolProb (errorAngle ε) := htr_le.trans hlin
    _ ≤ 2 * (L : ℝ) * (K * ε ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (le_abs_self _).trans hp_bound
    _ = 2 * (L : ℝ) * K * ε ^ 2 := by ring

/-- Quadratic `O(ε²)` Hamiltonian energy error scaling under Haar averaging
(`\label{eq:SK_energy}`, `main.tex:545`). -/
theorem norm_energy_noisyCircuit_errorAngle_isBigO_sq [DecidableEq d] {L : ℕ}
    {Δ : Fin L → Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hΔ : ∀ i σ, Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ i σ))
    {U : Fin L → Matrix d d ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (H : Matrix d d ℂ) :
    (fun ε : ℝ =>
        ‖(noisyCircuit (exactDepolProb (errorAngle ε)) Δ U ρ * H).trace -
          (idealCircuit U ρ * H).trace‖) =O[𝓝[≥] 0]
      (fun ε : ℝ => ε ^ 2) := by
  have h1 := (traceNorm_noisyCircuit_errorAngle_isBigO_sq hΔ hU hρ).const_mul_left ‖H‖
  refine Asymptotics.IsBigO.trans ?_ h1
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun ε => ?_⟩
  have htr : (noisyCircuit (exactDepolProb (errorAngle ε)) Δ U ρ * H).trace -
      (idealCircuit U ρ * H).trace =
      ((noisyCircuit (exactDepolProb (errorAngle ε)) Δ U ρ - idealCircuit U ρ) * H).trace := by
    rw [sub_mul, Matrix.trace_sub]
  rw [htr, norm_norm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg H) (Matrix.traceNorm_nonneg _)), one_mul, mul_comm]
  exact norm_trace_mul_le_traceNorm_mul_l2_opNorm _ _

end DepolarizingCircuitBounds

section LocalMultiQubitDepolarizing

/-- Computational basis of an `n`-qubit system (`Fin n → Fin 2`). -/
abbrev QubitBasis (n : ℕ) := Fin n → Fin 2

/-- Lift of a single-qubit `2 × 2` operator `M` onto qubit `q` of an `n`-qubit system. -/
def liftSingleQubit (n : ℕ) (q : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.of fun x y => if ∀ j : Fin n, j ≠ q → x j = y j then M (x q) (y q) else 0

/-- Lifting the identity matrix gives the `n`-qubit identity matrix. -/
theorem liftSingleQubit_one (n : ℕ) (q : Fin n) :
    liftSingleQubit n q 1 = 1 := by
  ext x y
  simp only [liftSingleQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
    by_cases hall : ∀ j : Fin n, j ≠ q → x j = y j
    · have hxq : x q ≠ y q := by
        intro hq
        apply hxy
        funext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact hall j hj
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_right_of_eq_false _ _ (eq_false hxq)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]

/-- Entrywise evaluation of `liftSingleQubit` when all spectator qubits agree. -/
theorem liftSingleQubit_apply_of_eq (n : ℕ) (q : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {x y : QubitBasis n} (h : ∀ j : Fin n, j ≠ q → x j = y j) :
    liftSingleQubit n q M x y = M (x q) (y q) := by
  simp only [liftSingleQubit, Matrix.of_apply]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Entrywise evaluation of `liftSingleQubit` when some spectator qubit differs. -/
theorem liftSingleQubit_apply_of_ne (n : ℕ) (q : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {x y : QubitBasis n} (h : ¬ ∀ j : Fin n, j ≠ q → x j = y j) :
    liftSingleQubit n q M x y = 0 := by
  simp only [liftSingleQubit, Matrix.of_apply]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Lifting is additive in the single-qubit operator. -/
theorem liftSingleQubit_add (n : ℕ) (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSingleQubit n q (A + B) = liftSingleQubit n q A + liftSingleQubit n q B := by
  ext x y
  by_cases h : ∀ j : Fin n, j ≠ q → x j = y j
  · simp [liftSingleQubit_apply_of_eq n q _ h]
  · simp [liftSingleQubit_apply_of_ne n q _ h]

/-- Lifting is homogeneous in the single-qubit operator. -/
theorem liftSingleQubit_smul (n : ℕ) (q : Fin n) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSingleQubit n q (c • A) = c • liftSingleQubit n q A := by
  ext x y
  by_cases h : ∀ j : Fin n, j ≠ q → x j = y j
  · simp [liftSingleQubit_apply_of_eq n q _ h]
  · simp [liftSingleQubit_apply_of_ne n q _ h]

/-- Lifting commutes with matrix multiplication on the same qubit `q`. -/
theorem liftSingleQubit_mul (n : ℕ) (q : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSingleQubit n q (A * B) = liftSingleQubit n q A * liftSingleQubit n q B := by
  ext x y
  simp only [liftSingleQubit, Matrix.of_apply, Matrix.mul_apply]
  by_cases hxy : ∀ j : Fin n, j ≠ q → x j = y j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]
    have hsum :
        (∑ z : QubitBasis n,
          (if ∀ j, j ≠ q → x j = z j then A (x q) (z q) else 0) *
          (if ∀ j, j ≠ q → z j = y j then B (z q) (y q) else 0)) =
        ∑ b : Fin 2, A (x q) b * B b (y q) := by
      let f : Fin 2 → QubitBasis n := fun b => Function.update x q b
      have hfinj : Function.Injective f := fun b₁ b₂ h => by
        have := congrFun h q
        simpa [f] using this
      have hsupp : ∀ z : QubitBasis n, z ∉ Finset.univ.image f →
          (if ∀ j, j ≠ q → x j = z j then A (x q) (z q) else 0) *
          (if ∀ j, j ≠ q → z j = y j then B (z q) (y q) else 0) = 0 := by
        intro z hz
        have hnot : ¬ ∀ j, j ≠ q → x j = z j := by
          intro hall
          apply hz
          rw [Finset.mem_image]
          refine ⟨z q, Finset.mem_univ _, ?_⟩
          funext j
          by_cases hj : j = q
          · subst hj; simp [f]
          · simp [f, hj, hall j hj]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
          (fun z _ hz => hsupp z hz),
        Finset.sum_image (fun a _ b _ h => hfinj h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : ∀ j, j ≠ q → x j = f b j := fun j hj => by simp [f, hj]
      have h2 : ∀ j, j ≠ q → f b j = y j := fun j hj => by simp [f, hj, hxy j hj]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      simp [f]
    exact hsum.symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ j, j ≠ q → x j = z j
    · have h2 : ¬ ∀ j, j ≠ q → z j = y j := fun h2 =>
        hxy fun j hj => (h1 j hj).trans (h2 j hj)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

/-- Lifting commutes with conjugate transpose. -/
theorem liftSingleQubit_conjTranspose (n : ℕ) (q : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftSingleQubit n q A)ᴴ = liftSingleQubit n q Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftSingleQubit, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ q → x j = y j
  · have h' : ∀ j, j ≠ q → y j = x j := fun j hj => (h j hj).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  · have h' : ¬ ∀ j, j ≠ q → y j = x j := fun h' => h fun j hj => (h' j hj).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      star_zero]

/-- Lifting a single-qubit unitary yields an `n`-qubit unitary. -/
theorem liftSingleQubit_mem_unitaryGroup (n : ℕ) (q : Fin n) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    liftSingleQubit n q U ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftSingleQubit_conjTranspose,
    ← liftSingleQubit_mul, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hU, liftSingleQubit_one]

/-- Operators lifted onto distinct qubits commute. -/
theorem liftSingleQubit_comm_of_ne (n : ℕ) {q₁ q₂ : Fin n} (hq : q₁ ≠ q₂)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSingleQubit n q₁ A * liftSingleQubit n q₂ B =
      liftSingleQubit n q₂ B * liftSingleQubit n q₁ A := by
  ext x y
  simp only [liftSingleQubit, Matrix.of_apply, Matrix.mul_apply]
  by_cases hrest : ∀ j : Fin n, j ≠ q₁ → j ≠ q₂ → x j = y j
  · let zL : QubitBasis n := Function.update x q₁ (y q₁)
    let zR : QubitBasis n := Function.update x q₂ (y q₂)
    have hL :
        (∑ z : QubitBasis n,
          (if ∀ j, j ≠ q₁ → x j = z j then A (x q₁) (z q₁) else 0) *
          (if ∀ j, j ≠ q₂ → z j = y j then B (z q₂) (y q₂) else 0)) =
        A (x q₁) (y q₁) * B (x q₂) (y q₂) := by
      rw [Finset.sum_eq_single zL]
      · have h1 : ∀ j, j ≠ q₁ → x j = zL j := fun j hj => by simp [zL, hj]
        have h2 : ∀ j, j ≠ q₂ → zL j = y j := fun j hj => by
          by_cases hj1 : j = q₁
          · subst hj1; simp [zL]
          · simp [zL, hj1, hrest j hj1 hj]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        simp [zL, hq.symm]
      · intro z _ hz
        by_cases h1 : ∀ j, j ≠ q₁ → x j = z j
        · by_cases h2 : ∀ j, j ≠ q₂ → z j = y j
          · exfalso
            apply hz
            funext j
            by_cases hj1 : j = q₁
            · subst hj1; simp [zL, h2 j hq]
            · simp [zL, hj1, (h1 j hj1).symm]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ zL) h
    have hR :
        (∑ z : QubitBasis n,
          (if ∀ j, j ≠ q₂ → x j = z j then B (x q₂) (z q₂) else 0) *
          (if ∀ j, j ≠ q₁ → z j = y j then A (z q₁) (y q₁) else 0)) =
        B (x q₂) (y q₂) * A (x q₁) (y q₁) := by
      rw [Finset.sum_eq_single zR]
      · have h1 : ∀ j, j ≠ q₂ → x j = zR j := fun j hj => by simp [zR, hj]
        have h2 : ∀ j, j ≠ q₁ → zR j = y j := fun j hj => by
          by_cases hj2 : j = q₂
          · subst hj2; simp [zR]
          · simp [zR, hj2, hrest j hj hj2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        simp [zR, hq]
      · intro z _ hz
        by_cases h1 : ∀ j, j ≠ q₂ → x j = z j
        · by_cases h2 : ∀ j, j ≠ q₁ → z j = y j
          · exfalso
            apply hz
            funext j
            by_cases hj2 : j = q₂
            · subst hj2; simp [zR, h2 j hq.symm]
            · simp [zR, hj2, (h1 j hj2).symm]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ zR) h
    rw [hL, hR, mul_comm]
  · have hzero1 :
        (∑ z : QubitBasis n,
          (if ∀ j, j ≠ q₁ → x j = z j then A (x q₁) (z q₁) else 0) *
          (if ∀ j, j ≠ q₂ → z j = y j then B (z q₂) (y q₂) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ j, j ≠ q₁ → x j = z j
      · have h2 : ¬ ∀ j, j ≠ q₂ → z j = y j := fun h2 =>
          hrest fun j hj1 hj2 => (h1 j hj1).trans (h2 j hj2)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
    have hzero2 :
        (∑ z : QubitBasis n,
          (if ∀ j, j ≠ q₂ → x j = z j then B (x q₂) (z q₂) else 0) *
          (if ∀ j, j ≠ q₁ → z j = y j then A (z q₁) (y q₁) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ j, j ≠ q₂ → x j = z j
      · have h2 : ¬ ∀ j, j ≠ q₁ → z j = y j := fun h2 =>
          hrest fun j hj1 hj2 => (h1 j hj2).trans (h2 j hj1)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
    rw [hzero1, hzero2]

/-- Concrete single-qubit completely depolarizing channel `Δ_q` acting on qubit `q` of an
`n`-qubit system via the Pauli twirl `(1/4) (ρ + X_q ρ X_q + Y_q ρ Y_q + Z_q ρ Z_q)`
(`main.tex:480`, `512`). -/
noncomputable def localCompletelyDepol (n : ℕ) (q : Fin n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ] Matrix (QubitBasis n) (QubitBasis n) ℂ where
  toFun ρ :=
    (4⁻¹ : ℂ) • (ρ +
      liftSingleQubit n q pauliX * ρ * liftSingleQubit n q pauliX +
      liftSingleQubit n q pauliY * ρ * liftSingleQubit n q pauliY +
      liftSingleQubit n q pauliZ * ρ * liftSingleQubit n q pauliZ)
  map_add' ρ σ := by
    simp only [mul_add, add_mul, smul_add]
    abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [← smul_add, ← smul_add, ← smul_add, smul_comm]

/-- `localCompletelyDepol n q` preserves density matrices. -/
theorem isDensityMatrix_localCompletelyDepol (n : ℕ) (q : Fin n)
    {ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (localCompletelyDepol n q ρ) := by
  have hX : Cslib.Quantum.IsDensityMatrix
      (liftSingleQubit n q pauliX * ρ * liftSingleQubit n q pauliX) := by
    have hU : liftSingleQubit n q pauliX ∈ Matrix.unitaryGroup (QubitBasis n) ℂ :=
      liftSingleQubit_mem_unitaryGroup n q pauliX_mem_unitaryGroup
    have h := hρ.conj_unitary hU
    rwa [liftSingleQubit_conjTranspose, pauliX_isHermitian.eq] at h
  have hY : Cslib.Quantum.IsDensityMatrix
      (liftSingleQubit n q pauliY * ρ * liftSingleQubit n q pauliY) := by
    have hU : liftSingleQubit n q pauliY ∈ Matrix.unitaryGroup (QubitBasis n) ℂ :=
      liftSingleQubit_mem_unitaryGroup n q pauliY_mem_unitaryGroup
    have h := hρ.conj_unitary hU
    rwa [liftSingleQubit_conjTranspose, pauliY_isHermitian.eq] at h
  have hZ : Cslib.Quantum.IsDensityMatrix
      (liftSingleQubit n q pauliZ * ρ * liftSingleQubit n q pauliZ) := by
    have hU : liftSingleQubit n q pauliZ ∈ Matrix.unitaryGroup (QubitBasis n) ℂ :=
      liftSingleQubit_mem_unitaryGroup n q pauliZ_mem_unitaryGroup
    have h := hρ.conj_unitary hU
    rwa [liftSingleQubit_conjTranspose, pauliZ_isHermitian.eq] at h
  have h12 := isDensityMatrix_convex_comb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hρ hX
  have h34 := isDensityMatrix_convex_comb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hY hZ
  have hall := isDensityMatrix_convex_comb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) h12 h34
  have heq : (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) •
      (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • ρ + ((1 / 2 : ℝ) : ℂ) •
        (liftSingleQubit n q pauliX * ρ * liftSingleQubit n q pauliX)) +
      ((1 / 2 : ℝ) : ℂ) •
      (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) •
        (liftSingleQubit n q pauliY * ρ * liftSingleQubit n q pauliY) +
      ((1 / 2 : ℝ) : ℂ) •
        (liftSingleQubit n q pauliZ * ρ * liftSingleQubit n q pauliZ))) =
      localCompletelyDepol n q ρ := by
    ext i j
    simp only [localCompletelyDepol, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    norm_num
    ring
  rwa [heq] at hall

end LocalMultiQubitDepolarizing

section NaiveTriangleBound

/-- Prefix state `ρ̃_i` applying the first `i` layers of `U` to `ρ₀` (`main.tex:589-594`). -/
def prefixState {d : Type*} [Fintype d] {L : ℕ} (U : Fin L → Matrix d d ℂ) (ρ : Matrix d d ℂ)
    (i : Fin L) : Matrix d d ℂ :=
  idealCircuit (fun j : Fin i.val => U ⟨j.val, lt_trans j.isLt i.isLt⟩) ρ

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Composed circuit unitary `U_L ⋯ U_2 U_1` (`main.tex:562`). -/
def circuitUnitary : ∀ {L : ℕ}, (Fin L → Matrix d d ℂ) → Matrix d d ℂ
  | 0, _ => 1
  | L + 1, U => U (Fin.last L) * circuitUnitary (fun j => U j.castSucc)

/-- `idealCircuit U ρ` equals unitary conjugation by `circuitUnitary U`. -/
theorem idealCircuit_eq_unitaryChannel_circuitUnitary {L : ℕ} (U : Fin L → Matrix d d ℂ)
    (ρ : Matrix d d ℂ) :
    idealCircuit U ρ = unitaryChannel (circuitUnitary U) ρ := by
  induction L with
  | zero => simp [idealCircuit, circuitUnitary, unitaryChannel]
  | succ L ih =>
      simp only [idealCircuit, circuitUnitary, unitaryChannel, ih, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]

/-- The composed circuit unitary is unitary whenever every layer is unitary. -/
theorem circuitUnitary_mem_unitaryGroup {L : ℕ} {U : Fin L → Matrix d d ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ) :
    circuitUnitary U ∈ Matrix.unitaryGroup d ℂ := by
  induction L with
  | zero => exact Submonoid.one_mem _
  | succ L ih => exact Submonoid.mul_mem _ (hU (Fin.last L)) (ih (fun j => hU j.castSucc))

/-- Single-layer unitary conjugation error bound (`main.tex:602-608`):
`‖Ũ ρ Ũᴴ - U ρ Uᴴ‖₁ ≤ 2 ‖Ũ - U‖`. -/
theorem traceNorm_unitaryChannel_sub_le [Nonempty d] {U Utilde ρ : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (hUtilde : Utilde ∈ Matrix.unitaryGroup d ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (unitaryChannel Utilde ρ - unitaryChannel U ρ).traceNorm ≤ 2 * ‖Utilde - U‖ := by
  have hsplit : unitaryChannel Utilde ρ - unitaryChannel U ρ =
      (Utilde - U) * ρ * Utildeᴴ + U * ρ * (Utildeᴴ - Uᴴ) := by
    simp only [unitaryChannel, sub_mul, mul_sub]
    abel
  have hU_norm : ‖U‖ = 1 := l2_opNorm_eq_one_of_mem_unitaryGroup hU
  have hUtildeH_norm : ‖Utildeᴴ‖ = 1 := by
    rw [Matrix.l2_opNorm_conjTranspose, l2_opNorm_eq_one_of_mem_unitaryGroup hUtilde]
  have hρ_tr : ρ.traceNorm = 1 := traceNorm_eq_one_of_isDensityMatrix hρ
  have hdiffH : ‖Utildeᴴ - Uᴴ‖ = ‖Utilde - U‖ := by
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  rw [hsplit]
  calc
    ((Utilde - U) * ρ * Utildeᴴ + U * ρ * (Utildeᴴ - Uᴴ)).traceNorm
      ≤ ((Utilde - U) * ρ * Utildeᴴ).traceNorm + (U * ρ * (Utildeᴴ - Uᴴ)).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ ≤ ‖Utilde - U‖ * ρ.traceNorm * ‖Utildeᴴ‖ + ‖U‖ * ρ.traceNorm * ‖Utildeᴴ - Uᴴ‖ :=
        add_le_add (traceNorm_mul_mul_le _ _ _) (traceNorm_mul_mul_le _ _ _)
    _ = 2 * ‖Utilde - U‖ := by
        rw [hρ_tr, hUtildeH_norm, hU_norm, hdiffH]
        ring

/-- Telescoping triangle-inequality upper bound for unitary circuits
(`\label{eq:error_upper_bound_rewrite}`, `main.tex:598`):
`‖Ũ_UCC ρ₀ Ũ_UCCᴴ - U_UCC ρ₀ U_UCCᴴ‖₁ ≤
  ∑_{i=0}^{L-1} ‖Ũ_{i+1} ρ̃_i Ũ_{i+1}ᴴ - U_{i+1} ρ̃_i U_{i+1}ᴴ‖₁`. -/
theorem traceNorm_idealCircuit_sub_le_sum {L : ℕ} {U Utilde : Fin L → Matrix d d ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ) (ρ : Matrix d d ℂ) :
    (idealCircuit Utilde ρ - idealCircuit U ρ).traceNorm ≤
      ∑ i : Fin L,
        (unitaryChannel (Utilde i) (prefixState Utilde ρ i) -
          unitaryChannel (U i) (prefixState Utilde ρ i)).traceNorm := by
  induction L with
  | zero => simp [idealCircuit, Matrix.traceNorm_zero]
  | succ L ih =>
      let U' : Fin L → Matrix d d ℂ := fun j => U j.castSucc
      let Utilde' : Fin L → Matrix d d ℂ := fun j => Utilde j.castSucc
      have hsplit : idealCircuit Utilde ρ - idealCircuit U ρ =
          (unitaryChannel (Utilde (Fin.last L)) (idealCircuit Utilde' ρ) -
            unitaryChannel (U (Fin.last L)) (idealCircuit Utilde' ρ)) +
          unitaryChannel (U (Fin.last L)) (idealCircuit Utilde' ρ - idealCircuit U' ρ) := by
        simp only [idealCircuit, U', Utilde', unitaryChannel, mul_sub, sub_mul]
        abel
      have hconj_norm :
          (unitaryChannel (U (Fin.last L)) (idealCircuit Utilde' ρ - idealCircuit U' ρ)).traceNorm =
            (idealCircuit Utilde' ρ - idealCircuit U' ρ).traceNorm :=
        Matrix.traceNorm_isometry_conj ((Matrix.mem_unitaryGroup_iff').mp (hU (Fin.last L))) _
      have hlast_prefix : prefixState Utilde ρ (Fin.last L) = idealCircuit Utilde' ρ := by
        rfl
      have hcast_prefix : ∀ j : Fin L,
          prefixState Utilde ρ j.castSucc = prefixState Utilde' ρ j := fun _ => rfl
      rw [hsplit, Fin.sum_univ_castSucc]
      calc
        ((unitaryChannel (Utilde (Fin.last L)) (idealCircuit Utilde' ρ) -
            unitaryChannel (U (Fin.last L)) (idealCircuit Utilde' ρ)) +
          unitaryChannel (U (Fin.last L)) (idealCircuit Utilde' ρ - idealCircuit U' ρ)).traceNorm
          ≤ (unitaryChannel (Utilde (Fin.last L)) (idealCircuit Utilde' ρ) -
              unitaryChannel (U (Fin.last L)) (idealCircuit Utilde' ρ)).traceNorm +
            (unitaryChannel (U (Fin.last L))
              (idealCircuit Utilde' ρ - idealCircuit U' ρ)).traceNorm := Matrix.traceNorm_add_le _ _
        _ = (unitaryChannel (Utilde (Fin.last L)) (prefixState Utilde ρ (Fin.last L)) -
              unitaryChannel (U (Fin.last L)) (prefixState Utilde ρ (Fin.last L))).traceNorm +
            (idealCircuit Utilde' ρ - idealCircuit U' ρ).traceNorm := by
            rw [hconj_norm, hlast_prefix]
        _ ≤ (unitaryChannel (Utilde (Fin.last L)) (prefixState Utilde ρ (Fin.last L)) -
              unitaryChannel (U (Fin.last L)) (prefixState Utilde ρ (Fin.last L))).traceNorm +
            ∑ j : Fin L,
              (unitaryChannel (Utilde' j) (prefixState Utilde' ρ j) -
                unitaryChannel (U' j) (prefixState Utilde' ρ j)).traceNorm :=
            add_le_add le_rfl (ih (fun j => hU j.castSucc))
        _ = (∑ j : Fin L,
              (unitaryChannel (Utilde j.castSucc) (prefixState Utilde ρ j.castSucc) -
                unitaryChannel (U j.castSucc) (prefixState Utilde ρ j.castSucc)).traceNorm) +
            (unitaryChannel (Utilde (Fin.last L)) (prefixState Utilde ρ (Fin.last L)) -
              unitaryChannel (U (Fin.last L)) (prefixState Utilde ρ (Fin.last L))).traceNorm := by
            simp only [U', Utilde', hcast_prefix, add_comm]

/-- Naive linear circuit trace-norm upper bound by triangle inequality
(Remark `\label{remark:triangle}`, `main.tex:628`):
`‖Ũ_UCC ρ₀ Ũ_UCCᴴ - U_UCC ρ₀ U_UCCᴴ‖₁ ≤ 2 L ε`. -/
theorem traceNorm_naive_circuit_le [Nonempty d] {L : ℕ} {ε : ℝ}
    {U Utilde : Fin L → Matrix d d ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    (hUtilde : ∀ i, Utilde i ∈ Matrix.unitaryGroup d ℂ)
    (happrox : ∀ i, ‖Utilde i - U i‖ ≤ ε)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (idealCircuit Utilde ρ - idealCircuit U ρ).traceNorm ≤ 2 * (L : ℝ) * ε := by
  calc
    (idealCircuit Utilde ρ - idealCircuit U ρ).traceNorm
      ≤ ∑ i : Fin L,
          (unitaryChannel (Utilde i) (prefixState Utilde ρ i) -
            unitaryChannel (U i) (prefixState Utilde ρ i)).traceNorm :=
        traceNorm_idealCircuit_sub_le_sum hU ρ
    _ ≤ ∑ _i : Fin L, (2 * ε) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hρi : Cslib.Quantum.IsDensityMatrix (prefixState Utilde ρ i) :=
          isDensityMatrix_idealCircuit (fun j => hUtilde ⟨j.val, lt_trans j.isLt i.isLt⟩) hρ
        exact (traceNorm_unitaryChannel_sub_le (hU i) (hUtilde i) hρi).trans
          (mul_le_mul_of_nonneg_left (happrox i) (by norm_num))
    _ = 2 * (L : ℝ) * ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Naive linear energy expectation error bound by triangle inequality
(Remark `\label{remark:triangle}`, `main.tex:642`):
`|Tr(Ũ_UCC ρ₀ Ũ_UCCᴴ H) - Tr(U_UCC ρ₀ U_UCCᴴ H)| ≤ 2 ‖H‖ L ε`. -/
theorem norm_energy_naive_circuit_le [Nonempty d] {L : ℕ} {ε : ℝ}
    {U Utilde : Fin L → Matrix d d ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup d ℂ)
    (hUtilde : ∀ i, Utilde i ∈ Matrix.unitaryGroup d ℂ)
    (happrox : ∀ i, ‖Utilde i - U i‖ ≤ ε)
    {ρ : Matrix d d ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (H : Matrix d d ℂ) :
    ‖(idealCircuit Utilde ρ * H).trace - (idealCircuit U ρ * H).trace‖ ≤
      2 * ‖H‖ * (L : ℝ) * ε := by
  have htr : (idealCircuit Utilde ρ * H).trace - (idealCircuit U ρ * H).trace =
      ((idealCircuit Utilde ρ - idealCircuit U ρ) * H).trace := by
    rw [sub_mul, Matrix.trace_sub]
  rw [htr]
  calc
    ‖((idealCircuit Utilde ρ - idealCircuit U ρ) * H).trace‖
      ≤ (idealCircuit Utilde ρ - idealCircuit U ρ).traceNorm * ‖H‖ :=
        norm_trace_mul_le_traceNorm_mul_l2_opNorm _ _
    _ ≤ (2 * (L : ℝ) * ε) * ‖H‖ :=
        mul_le_mul_of_nonneg_right (traceNorm_naive_circuit_le hU hUtilde happrox hρ)
          (norm_nonneg H)
    _ = 2 * ‖H‖ * (L : ℝ) * ε := by ring

end NaiveTriangleBound

end Papers.arxiv_2301_04150
