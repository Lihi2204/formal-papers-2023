module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.Channels
public import Papers.arxiv_2307_02059.OrderedProd

import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Finite-Group Dynamical Decoupling and Superoperator Convergence

Deterministic finite-group dynamical decoupling for `arXiv:2307.02059v1`:

* Cycle step `ddCycleStep ρ e A h i` (`gᵢ† exp(h A) gᵢ`), exponential conjugation identity
  `ddCycleStep_eq_exp_conj`, and unitary membership `ddCycleStep_mem_unitary`.
* Cycle propagator `ddCycleOp ρ e A h`, periodicity `(ddCycleOp ρ e A h)^N = orderedProd ...`,
  and operator-norm convergence `tendsto_ddCycleOp_pow` (Sec. 3.1, `main.tex:185–201`,
  Eqs. `(20)–(22)`).
* Superoperator norm and trace-norm convergence on `TraceClassEnd H` via
  `TauCeti.norm_unitaryConjCLM_sub_le`.

## Main declarations

* `Papers.arxiv_2307_02059.ddCycleStep`, `ddCycleOp`
* `Papers.arxiv_2307_02059.tendsto_ddCycleOp_pow`
* `Papers.arxiv_2307_02059.tendsto_ddCycleOp_pow_one_of_groupAverage_zero`
* `Papers.arxiv_2307_02059.tendsto_unitaryConjCLM_ddCycleOp_pow`
* `Papers.arxiv_2307_02059.tendsto_unitaryConjCLM_ddCycleOp_pow_id_of_groupAverage_zero`
* `Papers.arxiv_2307_02059.tendsto_unitaryConjCLM_ddCycleOp_pow_apply_of_groupAverage_zero`

## Source correspondence

* `sec:DD` (`main.tex:185–201`, Eqs. `(20)–(22)`): `ddCycleStep`, `ddCycleOp`,
  `tendsto_ddCycleOp_pow`, `tendsto_ddCycleOp_pow_one_of_groupAverage_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open Filter Topology ContinuousLinearMap TauCeti
open Compat
open scoped InnerProductSpace

section FiniteGroupDD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type*} [Fintype G] [Nonempty G]

/-- Single step `gᵢ† exp(h A) gᵢ` of a finite-group dynamical decoupling cycle. -/
def ddCycleStep (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    (A : H →L[ℂ] H) (h : ℂ) (i : Fin (Fintype.card G)) : H →L[ℂ] H :=
  equivToCLM (ρ (e i)).symm * NormedSpace.exp (h • A) * equivToCLM (ρ (e i))

omit [Nonempty G] in
theorem ddCycleStep_def (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    (A : H →L[ℂ] H) (h : ℂ) (i : Fin (Fintype.card G)) :
    ddCycleStep ρ e A h i =
      equivToCLM (ρ (e i)).symm * NormedSpace.exp (h • A) * equivToCLM (ρ (e i)) :=
  ddCycleStep.eq_1 ρ e A h i

omit [CompleteSpace H] in
private lemma equivToCLM_mul_symm (U : H ≃ₗᵢ[ℂ] H) :
    equivToCLM U * equivToCLM U.symm = 1 := by
  rw [ContinuousLinearMap.mul_def, ← equivToCLM_trans, LinearIsometryEquiv.symm_trans_self,
    equivToCLM_refl]

omit [CompleteSpace H] in
private lemma equivToCLM_symm_mul (U : H ≃ₗᵢ[ℂ] H) :
    equivToCLM U.symm * equivToCLM U = 1 := by
  rw [ContinuousLinearMap.mul_def, ← equivToCLM_trans, LinearIsometryEquiv.self_trans_symm,
    equivToCLM_refl]

omit [Nonempty G] in
/-- Conjugation by the control unitary pushes inside the exponential:
`gᵢ† exp(h A) gᵢ = exp(h • (gᵢ† A gᵢ))`. -/
theorem ddCycleStep_eq_exp_conj (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    (A : H →L[ℂ] H) (h : ℂ) (i : Fin (Fintype.card G)) :
    ddCycleStep ρ e A h i =
      NormedSpace.exp (h • (equivToCLM (ρ (e i)).symm * A * equivToCLM (ρ (e i)))) := by
  let U := ρ (e i)
  let u : (H →L[ℂ] H)ˣ :=
    ⟨equivToCLM U.symm, equivToCLM U, equivToCLM_symm_mul U, equivToCLM_mul_symm U⟩
  let instQ := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hu := @NormedSpace.exp_units_conj _ _ instQ _ u (h • A)
  have hux : (u : H →L[ℂ] H) = equivToCLM U.symm := rfl
  have hux_inv : ((u⁻¹ : _) : H →L[ℂ] H) = equivToCLM U := rfl
  rw [hux, hux_inv, mul_smul_comm, smul_mul_assoc] at hu
  rw [ddCycleStep_def, hu]

/-- Full `|G|`-step dynamical decoupling cycle propagator `∏ᵢ gᵢ† exp(h A) gᵢ`. -/
def ddCycleOp (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    (A : H →L[ℂ] H) (h : ℂ) : H →L[ℂ] H :=
  orderedProd (Fintype.card G)
    (fun i ↦ ddCycleStep ρ e A h ⟨i % Fintype.card G, Nat.mod_lt i Fintype.card_pos⟩)

theorem ddCycleOp_def (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    (A : H →L[ℂ] H) (h : ℂ) :
    ddCycleOp ρ e A h = orderedProd (Fintype.card G)
      (fun i ↦ ddCycleStep ρ e A h ⟨i % Fintype.card G, Nat.mod_lt i Fintype.card_pos⟩) :=
  ddCycleOp.eq_1 ρ e A h

theorem ddCycleOp_pow_eq_orderedProd (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    (A : H →L[ℂ] H) (h : ℂ) (N : ℕ) :
    (ddCycleOp ρ e A h) ^ N = orderedProd (N * Fintype.card G)
      (fun k ↦ ddCycleStep ρ e A h ⟨k % Fintype.card G, Nat.mod_lt k Fintype.card_pos⟩) := by
  rw [ddCycleOp_def]
  refine (orderedProd_mul_periodic N (Fintype.card G)
    (fun k ↦ ddCycleStep ρ e A h ⟨k % Fintype.card G, Nat.mod_lt k Fintype.card_pos⟩) ?_).symm
  intro k
  congr 1
  exact Fin.ext (Nat.add_mod_right k (Fintype.card G))

omit [Nonempty G] in
theorem ddCycleStep_mem_unitary (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {A : H →L[ℂ] H} (hA : ContinuousLinearMap.adjoint A = -A) (t : ℝ)
    (i : Fin (Fintype.card G)) :
    ddCycleStep ρ e A (t : ℂ) i ∈ unitary (H →L[ℂ] H) := by
  rw [ddCycleStep_def]
  have hskew : ((t : ℂ) • A) ∈ skewAdjoint (H →L[ℂ] H) := by
    rw [skewAdjoint.mem_iff]
    change ContinuousLinearMap.adjoint ((t : ℂ) • A) = -((t : ℂ) • A)
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      hA, smul_neg, Complex.star_def, Complex.conj_ofReal]
  let instQ := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hexp : NormedSpace.exp ((t : ℂ) • A) ∈ unitary (H →L[ℂ] H) :=
    @NormedSpace.exp_mem_unitary_of_mem_skewAdjoint _ _ instQ _ _ _ _ hskew
  exact Submonoid.mul_mem (unitary (H →L[ℂ] H))
    (Submonoid.mul_mem (unitary (H →L[ℂ] H)) (equivToCLM_mem_unitary _) hexp)
    (equivToCLM_mem_unitary _)

theorem ddCycleOp_mem_unitary (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {A : H →L[ℂ] H} (hA : ContinuousLinearMap.adjoint A = -A) (t : ℝ) :
    ddCycleOp ρ e A (t : ℂ) ∈ unitary (H →L[ℂ] H) := by
  rw [ddCycleOp_def]
  exact orderedProd_mem_unitary _ _ fun k _ ↦ ddCycleStep_mem_unitary ρ e hA t _

theorem norm_le_one_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h1 : (star U * U) x = x := by
    rw [(Unitary.mem_iff.mp hU).1]
    rfl
  have hinner : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    calc
      ⟪U x, U x⟫_ℂ = ⟪x, (ContinuousLinearMap.adjoint U) (U x)⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪x, (star U * U) x⟫_ℂ := rfl
      _ = ⟪x, x⟫_ℂ := by rw [h1]
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hre := congrArg Complex.re hinner
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  nlinarith [norm_nonneg (U x), norm_nonneg x]

theorem norm_equivToCLM_conj_le (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) :
    ‖equivToCLM U.symm * A * equivToCLM U‖ ≤ ‖A‖ := by
  have h1 : ‖equivToCLM U.symm‖ ≤ 1 := norm_le_one_of_mem_unitary (equivToCLM_mem_unitary _)
  have h2 : ‖equivToCLM U‖ ≤ 1 := norm_le_one_of_mem_unitary (equivToCLM_mem_unitary _)
  calc
    ‖equivToCLM U.symm * A * equivToCLM U‖
        ≤ ‖equivToCLM U.symm * A‖ * ‖equivToCLM U‖ := norm_mul_le _ _
    _ ≤ (‖equivToCLM U.symm‖ * ‖A‖) * ‖equivToCLM U‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
          (by positivity)
    _ = ‖A‖ := by ring

end FiniteGroupDD

section FiniteGroupAvg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Type*} [Fintype G]

theorem groupAverageOp_eq_fin_sum (ρ : G → (H ≃ₗᵢ[ℂ] H))
    (e : Fin (Fintype.card G) ≃ G) (A : H →L[ℂ] H) :
    groupAverageOp ρ A = ((Fintype.card G : ℂ)⁻¹) •
      ∑ i : Fin (Fintype.card G), equivToCLM (ρ (e i)).symm * A * equivToCLM (ρ (e i)) := by
  rw [groupAverageOp_def]
  congr 1
  exact (Equiv.sum_comp e fun g ↦
    (equivToCLM (ρ g).symm).comp (A.comp (equivToCLM (ρ g)))).symm

end FiniteGroupAvg

section FiniteGroupDD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type*} [Fintype G] [Nonempty G]

private lemma norm_groupAverageOp_le (ρ : G → (H ≃ₗᵢ[ℂ] H)) (A : H →L[ℂ] H) :
    ‖groupAverageOp ρ A‖ ≤ ‖A‖ := by
  rw [groupAverageOp_eq_fin_sum ρ (Fintype.equivFin G).symm A, norm_smul, norm_inv,
    Complex.norm_natCast]
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Fintype.card G : ℝ)⁻¹ * ‖∑ i : Fin (Fintype.card G),
        equivToCLM (ρ ((Fintype.equivFin G).symm i)).symm * A *
          equivToCLM (ρ ((Fintype.equivFin G).symm i))‖
        ≤ (Fintype.card G : ℝ)⁻¹ * ∑ i : Fin (Fintype.card G),
            ‖equivToCLM (ρ ((Fintype.equivFin G).symm i)).symm * A *
              equivToCLM (ρ ((Fintype.equivFin G).symm i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _i : Fin (Fintype.card G), ‖A‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ norm_equivToCLM_conj_le _ A) (by positivity)
    _ = ‖A‖ := by simp [hcard.ne']

/-- Deterministic finite-group dynamical decoupling theorem
(Sec. 3.1, `main.tex:185–196`, Eqs. `(20)–(21)`):
repeating `N` cycles of length `|G|` with step size `τ / (N |G|)` converges in operator norm
to `exp(τ • groupAverageOp ρ A)`. -/
theorem tendsto_ddCycleOp_pow (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    (A : H →L[ℂ] H) (τ : ℂ) :
    Tendsto (fun N : ℕ ↦ (ddCycleOp ρ e A (τ / ((N : ℂ) * (Fintype.card G : ℂ)))) ^ N)
      atTop (𝓝 (NormedSpace.exp (τ • groupAverageOp ρ A))) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  let M : ℕ := Fintype.card G
  have hM_pos : 0 < M := Fintype.card_pos
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let B : H →L[ℂ] H := groupAverageOp ρ A
  let X : ℕ → H →L[ℂ] H :=
    fun k ↦ equivToCLM (ρ (e ⟨k % M, Nat.mod_lt k hM_pos⟩)).symm * A *
      equivToCLM (ρ (e ⟨k % M, Nat.mod_lt k hM_pos⟩))
  have hX_sum : ∑ k ∈ Finset.range M, X k = (M : ℂ) • B := by
    have h1 : ∑ k ∈ Finset.range M, X k =
        ∑ i : Fin M, equivToCLM (ρ (e i)).symm * A * equivToCLM (ρ (e i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (⟨(i : ℕ) % M, Nat.mod_lt (i : ℕ) hM_pos⟩ : Fin M) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      dsimp only [X]
      rw [hi]
    rw [h1]
    have hB := groupAverageOp_eq_fin_sum ρ e A
    change B = ((M : ℂ)⁻¹) • ∑ i : Fin M, equivToCLM (ρ (e i)).symm * A * equivToCLM (ρ (e i))
      at hB
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    calc
      ∑ i : Fin M, equivToCLM (ρ (e i)).symm * A * equivToCLM (ρ (e i))
          = (M : ℂ) • (((M : ℂ)⁻¹) •
              ∑ i : Fin M, equivToCLM (ρ (e i)).symm * A * equivToCLM (ρ (e i))) := by
            rw [smul_smul, mul_inv_cancel₀ hMc, one_smul]
      _ = (M : ℂ) • B := by rw [← hB]
  have hX_norm : ∀ k, ‖X k‖ ≤ ‖A‖ := fun k ↦ norm_equivToCLM_conj_le _ A
  have hB_norm : ‖B‖ ≤ ‖A‖ := norm_groupAverageOp_le ρ A
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  let K : ℝ := Real.exp (‖τ‖ * ‖A‖)
  have hK_ge : 1 ≤ K := Real.one_le_exp (mul_nonneg (norm_nonneg τ) (norm_nonneg A))
  let C : ℝ := 2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 + (‖τ‖ * ‖A‖) ^ 2 * K
  have h_step_diff : ∀ N : ℕ, 1 ≤ N →
      ‖ddCycleOp ρ e A (τ / ((N : ℂ) * (M : ℂ))) - NormedSpace.exp ((τ / (N : ℂ)) • B)‖ ≤
        C / (N : ℝ) ^ 2 := by
    intro N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    let h : ℂ := τ / ((N : ℂ) * (M : ℂ))
    let f : ℕ → H →L[ℂ] H := fun k ↦ NormedSpace.exp (h • X k)
    let P : ℕ → H →L[ℂ] H := fun k ↦ orderedProd k f
    have hdd_eq : ddCycleOp ρ e A h = P M := by
      rw [ddCycleOp_def]
      refine orderedProd_congr fun k _ ↦ ?_
      exact ddCycleStep_eq_exp_conj ρ e A h ⟨k % M, Nat.mod_lt k hM_pos⟩
    have hh_norm : ‖h‖ = ‖τ‖ / ((N : ℝ) * M) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h_hx_le : ∀ k : ℕ, ‖h • X k‖ ≤ ‖τ‖ * ‖A‖ / (N * M) := fun k ↦ by
      rw [norm_smul, hh_norm]
      calc
        ‖τ‖ / ((N : ℝ) * M) * ‖X k‖ ≤ (‖τ‖ / ((N : ℝ) * M)) * ‖A‖ :=
          mul_le_mul_of_nonneg_left (hX_norm k) (by positivity)
        _ = ‖τ‖ * ‖A‖ / (N * M) := by ring
    have h_hx_tauA : ∀ k : ℕ, ‖h • X k‖ ≤ ‖τ‖ * ‖A‖ := fun k ↦ by
      have hNM1 : (1 : ℝ) ≤ N * M :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN1) (by exact_mod_cast hM_pos)
      exact (h_hx_le k).trans (div_le_self (by positivity) hNM1)
    have hf_le : ∀ k : ℕ, ‖f k‖ ≤ Real.exp (‖τ‖ * ‖A‖ / (N * M)) := fun k ↦
      (TauCeti.norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr (h_hx_le k))
    have hP_le : ∀ k ≤ M, ‖P k‖ ≤ K := fun k hk ↦ by
      have hk1 : ‖P k‖ ≤ (Real.exp (‖τ‖ * ‖A‖ / (N * M))) ^ k :=
        norm_orderedProd_le_pow_of_norm_one_le h1 fun j _ ↦ hf_le j
      have hpow1 : (Real.exp (‖τ‖ * ‖A‖ / (N * M))) ^ k ≤
          (Real.exp (‖τ‖ * ‖A‖ / (N * M))) ^ M :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hk
      have hpow2 : (Real.exp (‖τ‖ * ‖A‖ / (N * M))) ^ M = Real.exp (‖τ‖ * ‖A‖ / N) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hM_real.ne']
      have hle_K : Real.exp (‖τ‖ * ‖A‖ / N) ≤ K :=
        Real.exp_le_exp.mpr (div_le_self (by positivity) (by exact_mod_cast hN1))
      exact hk1.trans (hpow1.trans (hpow2 ▸ hle_K))
    have hf_sub1 : ∀ k : ℕ, ‖f k - 1‖ ≤ (‖τ‖ * ‖A‖ / (N * M)) * K := fun k ↦
      (norm_exp_sub_one_le _).trans
        (mul_le_mul (h_hx_le k) (Real.exp_le_exp.mpr (h_hx_tauA k))
          (Real.exp_pos _).le (by positivity))
    have hP_sub1 : ∀ k ≤ M, ‖P k - 1‖ ≤ (‖τ‖ * ‖A‖ / N) * K ^ 2 := fun k hk ↦ by
      rw [orderedProd_sub_one_eq_sum]
      calc
        ‖∑ j ∈ Finset.range k, (f j - 1) * P j‖
            ≤ ∑ j ∈ Finset.range k, ‖(f j - 1) * P j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range k, ‖f j - 1‖ * ‖P j‖ :=
            Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
        _ ≤ ∑ _j ∈ Finset.range k, ((‖τ‖ * ‖A‖ / (N * M)) * K) * K := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact mul_le_mul (hf_sub1 j)
              (hP_le j ((Finset.mem_range.mp hj).le.trans hk)) (norm_nonneg _) (by positivity)
        _ = (k : ℝ) * (((‖τ‖ * ‖A‖ / (N * M)) * K) * K) := by simp
        _ ≤ (M : ℝ) * (((‖τ‖ * ‖A‖ / (N * M)) * K) * K) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
        _ = (‖τ‖ * ‖A‖ / N) * K ^ 2 := by
            field_simp [hM_real.ne']
    have h_lin : P M - 1 - (τ / (N : ℂ)) • B =
        ∑ k ∈ Finset.range M, ((f k - 1 - h • X k) * P k + (h • X k) * (P k - 1)) := by
      have h_sum_hx : ∑ k ∈ Finset.range M, h • X k = (τ / (N : ℂ)) • B := by
        rw [← Finset.smul_sum, hX_sum, smul_smul]
        congr 1
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        dsimp only [h]
        field_simp [hMc]
      rw [← h_sum_hx, orderedProd_sub_one_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      noncomm_ring
    have h_PM_lin : ‖P M - 1 - (τ / (N : ℂ)) • B‖ ≤
        2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / (N : ℝ) ^ 2 := by
      rw [h_lin]
      have h_each : ∀ k ∈ Finset.range M,
          ‖(f k - 1 - h • X k) * P k + (h • X k) * (P k - 1)‖ ≤
            2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) := by
        intro k hk
        have hkM : k ≤ M := (Finset.mem_range.mp hk).le
        have h1_term : ‖(f k - 1 - h • X k) * P k‖ ≤
            (‖τ‖ * ‖A‖ / (N * M)) ^ 2 * K * K := by
          have hr := (norm_exp_sub_one_sub_le (h • X k)).trans
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h_hx_le k) 2)
              (Real.exp_le_exp.mpr (h_hx_tauA k)) (Real.exp_pos _).le (by positivity))
          exact (norm_mul_le _ _).trans (mul_le_mul hr (hP_le k hkM) (norm_nonneg _)
            (by positivity))
        have h1_le : (‖τ‖ * ‖A‖ / (N * M)) ^ 2 * K * K ≤
            (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) := by
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
          have hsq : ((M : ℝ)) ≤ (M : ℝ) ^ 2 := by nlinarith
          calc
            (‖τ‖ * ‖A‖ / (N * M)) ^ 2 * K * K
                = (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M ^ 2) := by ring
            _ ≤ (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) := by gcongr
        have h2_term : ‖(h • X k) * (P k - 1)‖ ≤
            (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) := by
          calc
            ‖(h • X k) * (P k - 1)‖ ≤ ‖h • X k‖ * ‖P k - 1‖ := norm_mul_le _ _
            _ ≤ (‖τ‖ * ‖A‖ / (N * M)) * ((‖τ‖ * ‖A‖ / N) * K ^ 2) :=
                mul_le_mul (h_hx_le k) (hP_sub1 k hkM) (norm_nonneg _) (by positivity)
            _ = (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) := by ring
        calc
          ‖(f k - 1 - h • X k) * P k + (h • X k) * (P k - 1)‖
              ≤ ‖(f k - 1 - h • X k) * P k‖ + ‖(h • X k) * (P k - 1)‖ := norm_add_le _ _
          _ ≤ (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) +
                (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) :=
              add_le_add (h1_term.trans h1_le) h2_term
          _ = 2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) := by ring
      calc
        ‖∑ k ∈ Finset.range M, ((f k - 1 - h • X k) * P k + (h • X k) * (P k - 1))‖
            ≤ ∑ k ∈ Finset.range M, ‖(f k - 1 - h • X k) * P k + (h • X k) * (P k - 1)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range M, 2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M) :=
              Finset.sum_le_sum h_each
        _ = (M : ℝ) * (2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / ((N : ℝ) ^ 2 * M)) := by simp
        _ = 2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / (N : ℝ) ^ 2 := by
              field_simp [hM_real.ne']
    have h_exp_lin : ‖NormedSpace.exp ((τ / (N : ℂ)) • B) - 1 - (τ / (N : ℂ)) • B‖ ≤
        (‖τ‖ * ‖A‖) ^ 2 * K / (N : ℝ) ^ 2 := by
      have htb : ‖(τ / (N : ℂ)) • B‖ ≤ ‖τ‖ * ‖A‖ / N := by
        rw [norm_smul, norm_div, Complex.norm_natCast]
        calc
          ‖τ‖ / (N : ℝ) * ‖B‖ ≤ (‖τ‖ / (N : ℝ)) * ‖A‖ :=
            mul_le_mul_of_nonneg_left hB_norm (by positivity)
          _ = ‖τ‖ * ‖A‖ / N := by ring
      have htb2 : ‖(τ / (N : ℂ)) • B‖ ≤ ‖τ‖ * ‖A‖ :=
        htb.trans (div_le_self (by positivity) (by exact_mod_cast hN1))
      calc
        ‖NormedSpace.exp ((τ / (N : ℂ)) • B) - 1 - (τ / (N : ℂ)) • B‖
            ≤ ‖(τ / (N : ℂ)) • B‖ ^ 2 * Real.exp ‖(τ / (N : ℂ)) • B‖ :=
              norm_exp_sub_one_sub_le _
        _ ≤ (‖τ‖ * ‖A‖ / N) ^ 2 * K :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) htb 2) (Real.exp_le_exp.mpr htb2)
              (Real.exp_pos _).le (by positivity)
        _ = (‖τ‖ * ‖A‖) ^ 2 * K / (N : ℝ) ^ 2 := by ring
    rw [hdd_eq]
    calc
      ‖P M - NormedSpace.exp ((τ / (N : ℂ)) • B)‖
          = ‖(P M - 1 - (τ / (N : ℂ)) • B) -
              (NormedSpace.exp ((τ / (N : ℂ)) • B) - 1 - (τ / (N : ℂ)) • B)‖ := by
            congr 1; abel
      _ ≤ ‖P M - 1 - (τ / (N : ℂ)) • B‖ +
            ‖NormedSpace.exp ((τ / (N : ℂ)) • B) - 1 - (τ / (N : ℂ)) • B‖ := norm_sub_le _ _
      _ ≤ 2 * (‖τ‖ * ‖A‖) ^ 2 * K ^ 2 / (N : ℝ) ^ 2 +
            (‖τ‖ * ‖A‖) ^ 2 * K / (N : ℝ) ^ 2 := add_le_add h_PM_lin h_exp_lin
      _ = C / (N : ℝ) ^ 2 := by simp [C]; ring
  have h_pow_diff : ∀ N : ℕ, 1 ≤ N →
      ‖(ddCycleOp ρ e A (τ / ((N : ℂ) * (M : ℂ)))) ^ N - NormedSpace.exp (τ • B)‖ ≤
        K * C * (N : ℝ)⁻¹ := by
    intro N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h_exp_pow : (NormedSpace.exp ((τ / (N : ℂ)) • B)) ^ N = NormedSpace.exp (τ • B) := by
      let instQ := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
      rw [← @NormedSpace.exp_nsmul _ _ instQ _ N ((τ / (N : ℂ)) • B),
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 2
      field_simp [hNc]
    have hdd_norm : ‖ddCycleOp ρ e A (τ / ((N : ℂ) * (M : ℂ)))‖ ≤
        Real.exp (‖τ‖ * ‖A‖ / N) := by
      rw [ddCycleOp_def]
      have h1_step : ∀ k : ℕ,
          ‖ddCycleStep ρ e A (τ / ((N : ℂ) * (M : ℂ))) ⟨k % M, Nat.mod_lt k hM_pos⟩‖ ≤
            Real.exp (‖τ‖ * ‖A‖ / (N * M)) := fun k ↦ by
        rw [ddCycleStep_eq_exp_conj]
        refine (TauCeti.norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_smul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        calc
          ‖τ‖ / ((N : ℝ) * M) *
              ‖equivToCLM (ρ (e ⟨k % M, _⟩)).symm * A * equivToCLM (ρ (e ⟨k % M, _⟩))‖
              ≤ ‖τ‖ / ((N : ℝ) * M) * ‖A‖ :=
                mul_le_mul_of_nonneg_left (norm_equivToCLM_conj_le _ A) (by positivity)
          _ = ‖τ‖ * ‖A‖ / (N * M) := by ring
      calc
        ‖orderedProd M (fun k ↦ ddCycleStep ρ e A (τ / ((N : ℂ) * (M : ℂ)))
            ⟨k % M, Nat.mod_lt k hM_pos⟩)‖
            ≤ (Real.exp (‖τ‖ * ‖A‖ / (N * M))) ^ M :=
              norm_orderedProd_le_pow_of_norm_one_le h1 fun k _ ↦ h1_step k
        _ = Real.exp (‖τ‖ * ‖A‖ / N) := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp [hM_real.ne']
    have hexp_norm : ‖NormedSpace.exp ((τ / (N : ℂ)) • B)‖ ≤ Real.exp (‖τ‖ * ‖A‖ / N) := by
      refine (TauCeti.norm_exp_le_exp_norm h1 _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, norm_div, Complex.norm_natCast]
      calc
        ‖τ‖ / (N : ℝ) * ‖B‖ ≤ ‖τ‖ / (N : ℝ) * ‖A‖ :=
          mul_le_mul_of_nonneg_left hB_norm (by positivity)
        _ = ‖τ‖ * ‖A‖ / N := by ring
    rw [← h_exp_pow, ← orderedProd_const N (ddCycleOp ρ e A (τ / ((N : ℂ) * (M : ℂ)))),
      ← orderedProd_const N (NormedSpace.exp ((τ / (N : ℂ)) • B))]
    have hdiff := norm_orderedProd_sub_orderedProd_le_of_norm_one_le h1 N
      (fun _ ↦ ddCycleOp ρ e A (τ / ((N : ℂ) * (M : ℂ))))
      (fun _ ↦ NormedSpace.exp ((τ / (N : ℂ)) • B))
      (fun _ _ ↦ hdd_norm) (fun _ _ ↦ hexp_norm)
    have hpow_le_K : (Real.exp (‖τ‖ * ‖A‖ / N)) ^ (N - 1) ≤ K := by
      have hle_N : (Real.exp (‖τ‖ * ‖A‖ / N)) ^ (N - 1) ≤ (Real.exp (‖τ‖ * ‖A‖ / N)) ^ N :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.sub_le N 1)
      have heq_N : (Real.exp (‖τ‖ * ‖A‖ / N)) ^ N = K := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hN_pos.ne']
      exact hle_N.trans_eq heq_N
    calc
      ‖orderedProd N (fun _ ↦ ddCycleOp ρ e A (τ / ((N : ℂ) * (M : ℂ)))) -
          orderedProd N (fun _ ↦ NormedSpace.exp ((τ / (N : ℂ)) • B))‖
          ≤ (Real.exp (‖τ‖ * ‖A‖ / N)) ^ (N - 1) *
              ∑ _k ∈ Finset.range N,
                ‖ddCycleOp ρ e A (τ / ((N : ℂ) * (M : ℂ))) - NormedSpace.exp ((τ / (N : ℂ)) • B)‖ :=
            hdiff
      _ ≤ K * ((N : ℝ) * (C / (N : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact mul_le_mul hpow_le_K (mul_le_mul_of_nonneg_left (h_step_diff N hN1)
              (Nat.cast_nonneg N)) (by positivity) (by positivity)
      _ = K * C * (N : ℝ)⁻¹ := by
            field_simp [hN_pos.ne']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (K * C))
  filter_upwards [eventually_ge_atTop 1] with N hN1
  exact h_pow_diff N hN1

/-- Finite-group decoupling to identity when the group average vanishes
(Sec. 3.1, `main.tex:200–202`, Eq. `(22)`). -/
theorem tendsto_ddCycleOp_pow_one_of_groupAverage_zero
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {A : H →L[ℂ] H} (havg : groupAverageOp ρ A = 0) (τ : ℂ) :
    Tendsto (fun N : ℕ ↦ (ddCycleOp ρ e A (τ / ((N : ℂ) * (Fintype.card G : ℂ)))) ^ N)
      atTop (𝓝 1) := by
  simpa [havg, smul_zero, NormedSpace.exp_zero] using tendsto_ddCycleOp_pow ρ e A τ

omit [Nonempty G] in
private lemma adjoint_groupAverageOp_skew (ρ : G → (H ≃ₗᵢ[ℂ] H))
    {A : H →L[ℂ] H} (hA : ContinuousLinearMap.adjoint A = -A) :
    ContinuousLinearMap.adjoint (groupAverageOp ρ A) = -(groupAverageOp ρ A) := by
  rw [groupAverageOp_def]
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul,
    ContinuousLinearMap.star_eq_adjoint, Complex.star_def, Complex.conj_inv,
    Complex.conj_natCast, map_sum, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hA, adjoint_equivToCLM,
    adjoint_equivToCLM, LinearIsometryEquiv.symm_symm, comp_neg, neg_comp, comp_assoc]

/-- Trace-class CPTP superoperator convergence for anti-Hermitian finite-group dynamical
decoupling via `TauCeti.norm_unitaryConjCLM_sub_le`. -/
theorem tendsto_unitaryConjCLM_ddCycleOp_pow
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {A : H →L[ℂ] H} (hA : ContinuousLinearMap.adjoint A = -A) (τ : ℝ) :
    Tendsto (fun N : ℕ ↦
        TauCeti.unitaryConjCLM
          ((ddCycleOp ρ e A ((τ / ((N : ℝ) * (Fintype.card G : ℝ)) : ℝ) : ℂ)) ^ N))
      atTop (𝓝 (TauCeti.unitaryConjCLM (NormedSpace.exp ((τ : ℂ) • groupAverageOp ρ A)))) := by
  have hskew : ((τ : ℂ) • groupAverageOp ρ A) ∈ skewAdjoint (H →L[ℂ] H) := by
    rw [skewAdjoint.mem_iff]
    change ContinuousLinearMap.adjoint ((τ : ℂ) • groupAverageOp ρ A) =
      -((τ : ℂ) • groupAverageOp ρ A)
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      adjoint_groupAverageOp_skew ρ hA, smul_neg, Complex.star_def, Complex.conj_ofReal]
  let instQ := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hexp_mem : NormedSpace.exp ((τ : ℂ) • groupAverageOp ρ A) ∈ unitary (H →L[ℂ] H) :=
    @NormedSpace.exp_mem_unitary_of_mem_skewAdjoint _ _ instQ _ _ _ _ hskew
  have hV : ‖NormedSpace.exp ((τ : ℂ) • groupAverageOp ρ A)‖ ≤ 1 :=
    norm_le_one_of_mem_unitary hexp_mem
  have h_eq : ∀ N : ℕ, ((τ / ((N : ℝ) * (Fintype.card G : ℝ)) : ℝ) : ℂ) =
      (τ : ℂ) / ((N : ℂ) * (Fintype.card G : ℂ)) := fun N ↦ by
    push_cast; rfl
  simp_rw [h_eq]
  have htend_op : Tendsto (fun N : ℕ ↦
      (ddCycleOp ρ e A ((τ : ℂ) / ((N : ℂ) * (Fintype.card G : ℂ)))) ^ N)
      atTop (𝓝 (NormedSpace.exp ((τ : ℂ) • groupAverageOp ρ A))) :=
    tendsto_ddCycleOp_pow ρ e A (τ : ℂ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htend_op).const_mul 2)
  have hU_mem : (ddCycleOp ρ e A ((τ : ℂ) / ((N : ℂ) * (Fintype.card G : ℂ)))) ^ N ∈
      unitary (H →L[ℂ] H) := by
    rw [← h_eq N]
    exact (unitary (H →L[ℂ] H)).pow_mem (ddCycleOp_mem_unitary ρ e hA _) N
  exact TauCeti.norm_unitaryConjCLM_sub_le (norm_le_one_of_mem_unitary hU_mem) hV

/-- When `groupAverageOp ρ A = 0`, the unitary conjugation CPTP channel converges in superoperator
norm to `id` on `TraceClassEnd H`. -/
theorem tendsto_unitaryConjCLM_ddCycleOp_pow_id_of_groupAverage_zero
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {A : H →L[ℂ] H} (hA : ContinuousLinearMap.adjoint A = -A)
    (havg : groupAverageOp ρ A = 0) (τ : ℝ) :
    Tendsto (fun N : ℕ ↦
        TauCeti.unitaryConjCLM
          ((ddCycleOp ρ e A ((τ / ((N : ℝ) * (Fintype.card G : ℝ)) : ℝ) : ℂ)) ^ N))
      atTop (𝓝 (ContinuousLinearMap.id ℂ (TraceClassEnd H))) := by
  have hid :
      TauCeti.unitaryConjCLM (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ (TraceClassEnd H) := by
    rw [TauCeti.unitaryConjCLM_def, ← ContinuousLinearMap.star_eq_adjoint, star_one,
      TauCeti.sandwichCLM_one_one]
  simpa [havg, smul_zero, NormedSpace.exp_zero, hid] using
    tendsto_unitaryConjCLM_ddCycleOp_pow ρ e hA τ

/-- Trace-norm convergence `‖ℰ_N(σ) - σ‖₁ → 0` for any initial trace-class operator `σ`. -/
theorem tendsto_unitaryConjCLM_ddCycleOp_pow_apply_of_groupAverage_zero
    (ρ : G → (H ≃ₗᵢ[ℂ] H)) (e : Fin (Fintype.card G) ≃ G)
    {A : H →L[ℂ] H} (hA : ContinuousLinearMap.adjoint A = -A)
    (havg : groupAverageOp ρ A = 0) (τ : ℝ) (σ : TraceClassEnd H) :
    Tendsto (fun N : ℕ ↦
        TauCeti.unitaryConjCLM
          ((ddCycleOp ρ e A ((τ / ((N : ℝ) * (Fintype.card G : ℝ)) : ℝ) : ℂ)) ^ N) σ)
      atTop (𝓝 σ) := by
  have h := (ContinuousLinearMap.apply ℂ (TraceClassEnd H) σ).continuous.continuousAt.tendsto.comp
    (tendsto_unitaryConjCLM_ddCycleOp_pow_id_of_groupAverage_zero ρ e hA havg τ)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.id_apply] using h

end FiniteGroupDD

end Papers.arxiv_2307_02059
