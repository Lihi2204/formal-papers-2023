module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, Filippo
   Zanetti, "A regularized Interior Point Method for sparse Optimal Transport on Graphs",
   arXiv:2307.05186, https://arxiv.org/abs/2307.05186v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05186.PolynomialComplexity

/-!
# Concrete `Fin 2` Non-Vacuity Witnesses for Polynomial Complexity and Iterate Sequences

Explicit finite-dimensional non-vacuity witnesses for Section 3.1 of `arXiv:2307.05186v1`:

1. **Single-step polynomial complexity witness** (`exists_poly_complexity_witness_fin_two`):
   jointly inhabits `primalSchurH` positive definiteness, the Sherman–Morrison–Woodbury identity,
   `poly_newton_direction_bound`, and `poly_stepsize_preserves_nbhd` on `Fin 2`.
2. **Infinite `IsIPMIterateSeq` trajectory witness** (`exists_isIPMIterateSeq_fin_two`):
   constructs an explicit infinite unit-step iterate sequence on `Fin 2` jointly realizing
   `IsIPMIterateSeq`, global convergence (`ipm_convergence_solution`), and `O(n² ln(1/ε))`
   iteration complexity (`psipm_poly_iteration_complexity`).

## Main declarations

- `Papers.arxiv_2307_05186.exists_poly_complexity_witness_fin_two`,
  `Papers.arxiv_2307_05186.exists_isIPMIterateSeq_fin_two`.

## Source correspondence

Supports non-vacuity verification for `arXiv:2307.05186v1`, Section 3
and Section 3.1 (, Theorem 4, Theorem 5).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint

section Witness

/-- Concrete non-vacuity witness on `Fin 2` jointly inhabiting `primalSchurH` positive
definiteness, the exact Sherman–Morrison–Woodbury identity, `poly_newton_direction_bound`, and
`poly_stepsize_preserves_nbhd`. -/
theorem exists_poly_complexity_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c xk yk x y s ζ dx dy ds : Fin 2 → ℝ)
      (ρ δ γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ),
      0 < ρ ∧ 0 < δ ∧ 1 < γBar ∧ 0 < γUnder ∧ γUnder < 1 ∧ 0 < γP ∧ 0 < γD ∧
      0 < σ ∧ σ < σBar ∧ σBar < 1 ∧ 0 ≤ cInexact ∧ γP * cInexact < σ ∧ 0 < μ₀ ∧
      (primalSchurH A ρ δ x s).PosDef ∧
      (primalSchurH A ρ δ x s)⁻¹ =
        regDiag ρ x s -
          δ⁻¹ • (regDiag ρ x s * Aᵀ *
            (1 + δ⁻¹ • (A * regDiag ρ x s * Aᵀ))⁻¹ * A * regDiag ρ x s) ∧
      InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s ∧
      compMeasure x s ≤ μ₀ ∧
      IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds ∧
      vecNorm ζ ≤ cInexact * (x ⬝ᵥ s) ∧
      stackedNorm3 dx dy ds ≤
        polyNewtonConst ‖A.toEuclideanLin.toContinuousLinearMap‖
          ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀ *
          (Fintype.card (Fin 2) : ℝ) * Real.sqrt (compMeasure x s) ∧
      let C7 := polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
        ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀
      let αTilde := polyMinStepsize C7 γBar γUnder γP σ σBar cInexact (Fintype.card (Fin 2) : ℝ)
      0 < αTilde ∧
      InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD
        (x + αTilde • dx) (y + αTilde • dy) (s + αTilde • ds) ∧
      (x + αTilde • dx) ⬝ᵥ (s + αTilde • ds) ≤ (1 - (1 - σBar) * αTilde) * (x ⬝ᵥ s) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let xk : Fin 2 → ℝ := fun _ ↦ 1
  let yk : Fin 2 → ℝ := 0
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := 0
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let ζ : Fin 2 → ℝ := 0
  let dx : Fin 2 → ℝ := fun _ ↦ -(1 / 6 : ℝ)
  let dy : Fin 2 → ℝ := fun _ ↦ (1 / 6 : ℝ)
  let ds : Fin 2 → ℝ := fun _ ↦ -(1 / 3 : ℝ)
  refine ⟨A, b, c, xk, yk, x, y, s, ζ, dx, dy, ds,
    1, 1, 2, 1 / 2, 1, 1, 1 / 2, 3 / 4, 1 / 4, 1, ?_⟩
  have hxs : ∀ i : Fin 2, 0 < x i ∧ 0 < s i := fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩
  have hprimal : ppmPrimalResidual A b 1 yk x y = 0 := by
    ext i; simp [ppmPrimalResidual_apply, A, b, x, y, yk]
  have hdual : ppmDualResidual A c 1 xk x y s = 0 := by
    ext i; simp [ppmDualResidual_apply, A, c, x, xk, y, s]
  have hdot : x ⬝ᵥ s = 2 := by simp [x, s, dotProduct]
  have hcomp : compMeasure x s = 1 := by rw [compMeasure_eq_div, hdot]; norm_num
  have hnbhd : InInfeasibleNbhd A b c 1 1 xk yk 2 (1 / 2) 1 1 x y s := by
    rw [inInfeasibleNbhd_iff, hprimal, hdual, vecNorm_zero, hcomp, hdot]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ ?_, by norm_num, by norm_num⟩
    simp only [x, s]; norm_num
  have hstep : IsInexactNewtonStep A b c 1 1 xk yk x y s (1 / 2) ζ dx dy ds := by
    rw [isInexactNewtonStep_iff, rhsDual_def, rhsPrimal_def, hdual, hprimal, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · ext i; simp [A, dx, dy, ds]; norm_num
    · ext i; simp [A, dx, dy, ζ]
    · intro i; simp only [x, s, dx, ds, rhsComp_apply, hcomp]; norm_num
  have hζ : vecNorm ζ ≤ (1 / 4 : ℝ) * (x ⬝ᵥ s) := by
    rw [show ζ = 0 from rfl, vecNorm_zero, hdot]; norm_num
  have hpd := posDef_primalSchurH A zero_lt_one zero_lt_one hxs
  have hwood := primalSchurH_inv_woodbury A zero_lt_one zero_lt_one hxs
  have hμle : compMeasure x s ≤ 1 := by rw [hcomp]
  have hnewton := poly_newton_direction_bound zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) zero_lt_one hnbhd hμle hstep hζ
  have hC7_pos : 0 < polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ 1 1 2 (1 / 2) 1 1 (1 / 2) (1 / 4) 1 :=
    polyQuadConst_pos (norm_nonneg _) (norm_nonneg _) zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one
  have hα_pos : 0 < polyMinStepsize
      (polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
        ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ 1 1 2 (1 / 2) 1 1 (1 / 2) (1 / 4) 1)
      2 (1 / 2) 1 (1 / 2) (3 / 4) (1 / 4) (Fintype.card (Fin 2) : ℝ) :=
    polyMinStepsize_pos hC7_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hpres := poly_stepsize_preserves_nbhd zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) * (1 / 4) < 1 / 2)
    zero_lt_one hnbhd hμle hstep hζ _ hα_pos.le le_rfl
  exact ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one,
    hpd, hwood, hnbhd, hμle, hstep, hζ, hnewton.2.2.2, hα_pos, hpres.1, hpres.2⟩

private def witnessMu (a b : ℝ) : ℝ :=
  a + a ^ 2 + b + b ^ 2

private noncomputable def witnessNext (t μ : ℝ) : ℝ :=
  ((1 / 4 : ℝ) * μ + 2 * t ^ 2) / (2 + 4 * t)

private noncomputable def witnessPair : ℕ → ℝ × ℝ
  | 0 => (1 / 40, 3 / 80)
  | j + 1 =>
    let p := witnessPair j
    let μ := witnessMu p.1 p.2
    (witnessNext p.1 μ, witnessNext p.2 μ)

private def witnessXVec (p : ℝ × ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 + p.1 else p.2

private def witnessYVec (p : ℝ × ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -p.1 else -p.2

private def witnessSVec (p : ℝ × ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 2 * p.1 else 2 + 2 * p.2

private noncomputable def witnessDxVec (p : ℝ × ℝ) : Fin 2 → ℝ :=
  let μ := witnessMu p.1 p.2
  fun i ↦ if i = 0 then witnessNext p.1 μ - p.1 else witnessNext p.2 μ - p.2

private lemma witnessXVec_zero (p : ℝ × ℝ) : witnessXVec p 0 = 1 + p.1 := rfl
private lemma witnessXVec_one (p : ℝ × ℝ) : witnessXVec p 1 = p.2 := rfl
private lemma witnessYVec_zero (p : ℝ × ℝ) : witnessYVec p 0 = -p.1 := rfl
private lemma witnessYVec_one (p : ℝ × ℝ) : witnessYVec p 1 = -p.2 := rfl
private lemma witnessSVec_zero (p : ℝ × ℝ) : witnessSVec p 0 = 2 * p.1 := rfl
private lemma witnessSVec_one (p : ℝ × ℝ) : witnessSVec p 1 = 2 + 2 * p.2 := rfl
private lemma witnessDxVec_zero (p : ℝ × ℝ) :
    witnessDxVec p 0 = witnessNext p.1 (witnessMu p.1 p.2) - p.1 := rfl
private lemma witnessDxVec_one (p : ℝ × ℝ) :
    witnessDxVec p 1 = witnessNext p.2 (witnessMu p.1 p.2) - p.2 := rfl

private lemma witnessPair_step_lt {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hba : b ≤ 2 * a) (ha_cap : 2 * a ≤ 1 / 10) :
    let μ := witnessMu a b
    let a' := witnessNext a μ
    let b' := witnessNext b μ
    0 < a' ∧ a' < a ∧ b' < b ∧ a' < b' ∧ b' ≤ 2 * a' ∧ 2 * a' ≤ 1 / 10 := by
  dsimp only
  set μ := witnessMu a b
  set a' := witnessNext a μ
  set b' := witnessNext b μ
  have hb_cap : b ≤ 1 / 10 := by linarith
  have hda : 0 < 2 + 4 * a := by linarith
  have hdb : 0 < 2 + 4 * b := by linarith
  have hμ_pos : 0 < μ := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab]
  have hμ_le_a : μ ≤ 3 * a + 5 * a ^ 2 := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab, hba]
  have hμ_le_b : μ ≤ 2 * b + 2 * b ^ 2 := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab]
  have hμ_le_lin : μ ≤ 2 * (a + b) := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab, ha_cap, hb_cap]
  have ha'_pos : 0 < a' := by
    rw [show a' = ((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) from rfl]
    exact div_pos (by nlinarith only [hμ_pos]) hda
  have ha'_lt : a' < a := by
    rw [show a' = ((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) from rfl, div_lt_iff₀ hda]
    nlinarith only [ha0, hμ_le_a]
  have hb'_lt : b' < b := by
    rw [show b' = ((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) from rfl, div_lt_iff₀ hdb]
    nlinarith only [ha0, hab, hμ_le_b]
  have ha'_lt_b' : a' < b' := by
    rw [show a' = ((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) from rfl,
      show b' = ((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) from rfl,
      div_lt_div_iff₀ hda hdb]
    have h1 : 0 < a + b + 2 * a * b - (1 / 4 : ℝ) * μ := by
      nlinarith only [ha0, hab, hμ_le_lin]
    have hnum : 0 < 4 * (b - a) * (a + b + 2 * a * b - (1 / 4 : ℝ) * μ) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) h1
    linarith only [hnum]
  have hb'_le : b' ≤ 2 * a' := by
    rw [show b' = ((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) from rfl,
      show a' = ((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) from rfl,
      ← mul_div_assoc, div_le_div_iff₀ hdb hda]
    have hμ_low : 2 * a ≤ μ := by
      rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
      nlinarith only [ha0, hab]
    have hlow : a ≤ (1 / 4 : ℝ) * μ * (2 + 8 * b - 4 * a) := by
      nlinarith only [ha0, hab, hμ_low]
    have h1 : 4 * b ^ 2 ≤ 16 * a ^ 2 := by nlinarith only [ha0, hab, hba]
    have h2 : 0 ≤ 8 * a * b * (2 * a - b) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0.le) (ha0.trans hab).le)
        (sub_nonneg.mpr hba)
    have hquad : 0 ≤ (8 * a ^ 2 - 4 * b ^ 2) + 8 * a * b * (2 * a - b) + a := by
      nlinarith only [ha0, ha_cap, h1, h2]
    nlinarith only [hlow, hquad]
  exact ⟨ha'_pos, ha'_lt, hb'_lt, ha'_lt_b', hb'_le, by linarith only [ha'_lt, ha_cap]⟩

private lemma witnessPair_inv (j : ℕ) :
    0 < (witnessPair j).1 ∧ (witnessPair j).1 < (witnessPair j).2 ∧
      (witnessPair j).2 ≤ 2 * (witnessPair j).1 ∧ 2 * (witnessPair j).1 ≤ 1 / 10 := by
  induction j with
  | zero =>
    change 0 < (1 / 40 : ℝ) ∧ (1 / 40 : ℝ) < 3 / 80 ∧ (3 / 80 : ℝ) ≤ 2 * (1 / 40) ∧
      2 * (1 / 40 : ℝ) ≤ 1 / 10
    norm_num
  | succ k ih =>
    obtain ⟨ha0, hab, hba, ha_cap⟩ := ih
    obtain ⟨ha', _, _, ha'b', hb'a', ha'_cap⟩ := witnessPair_step_lt ha0 hab hba ha_cap
    exact ⟨ha', ha'b', hb'a', ha'_cap⟩

private lemma witness_nbhd_of_inv {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hba : b ≤ 2 * a) (ha_cap : 2 * a ≤ 1 / 10) :
    InInfeasibleNbhd (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 2] 1 1 ![2, 0] 0
      10 (1 / 10) 1 1 (witnessXVec (a, b)) (witnessYVec (a, b)) (witnessSVec (a, b)) := by
  set x := witnessXVec (a, b)
  set y := witnessYVec (a, b)
  set s := witnessSVec (a, b)
  set μ := witnessMu a b
  have hprimal : ppmPrimalResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] 1 0 x y = 0 := by
    ext i; fin_cases i <;> simp [ppmPrimalResidual_apply, x, y, witnessXVec, witnessYVec]
  have hdual : ppmDualResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2] 1 ![2, 0] x y s = 0 := by
    ext i
    fin_cases i <;>
      simp [ppmDualResidual_apply, x, y, s, witnessXVec, witnessYVec, witnessSVec] <;>
      ring
  have hdot : x ⬝ᵥ s = 2 * μ := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [x, s, witnessXVec_zero, witnessXVec_one, witnessSVec_zero, witnessSVec_one,
      μ, witnessMu]
    ring
  have hcomp : compMeasure x s = μ := by
    rw [compMeasure_eq_div, hdot]; norm_num
  have hμ_le : μ ≤ 4 * a := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab, hba, ha_cap]
  have hμ_ge : a ≤ μ := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab]
  have hμ_ge_b : b ≤ μ := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab]
  have hμ_le_b : μ ≤ 2 * b + 2 * b ^ 2 := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab]
  rw [inInfeasibleNbhd_iff, hprimal, hdual, vecNorm_zero, hcomp, hdot]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show x 0 = 1 + a from witnessXVec_zero (a, b)]; linarith only [ha0]
  · rw [show x 1 = b from witnessXVec_one (a, b)]; linarith only [ha0, hab]
  · rw [show s 0 = 2 * a from witnessSVec_zero (a, b)]; linarith only [ha0]
  · rw [show s 1 = 2 + 2 * b from witnessSVec_one (a, b)]; linarith only [ha0, hab]
  · rw [show x 0 = 1 + a from witnessXVec_zero (a, b),
      show s 0 = 2 * a from witnessSVec_zero (a, b)]
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    constructor <;> nlinarith only [ha0, ha_cap, hμ_le, hμ_ge, ha2]
  · rw [show x 1 = b from witnessXVec_one (a, b),
      show s 1 = 2 + 2 * b from witnessSVec_one (a, b)]
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    have hb_pos : 0 < b := ha0.trans hab
    have hμ_pos : 0 < μ := ha0.trans_le hμ_ge
    constructor <;> nlinarith only [ha0, hab, hba, ha_cap, hb_pos, hμ_le_b, hμ_ge_b, hμ_pos, hb2]
  · rw [mul_zero]; linarith only [ha0, hμ_ge]
  · rw [mul_zero]; linarith only [ha0, hμ_ge]

private lemma witness_step_admissible {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hba : b ≤ 2 * a) (ha_cap : 2 * a ≤ 1 / 10) :
    let p := (a, b)
    let x := witnessXVec p
    let y := witnessYVec p
    let s := witnessSVec p
    let dx := witnessDxVec p
    let dy := -dx
    let ds := (2 : ℝ) • dx
    IsInexactNewtonStep (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 2] 1 1 ![2, 0] 0
      x y s (1 / 4) 0 dx dy ds ∧
    NotBoundaryPPMSolution (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 2] 1 1 ![2, 0] 0
      x y s dx dy ds ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsStepAdmissible (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 2] 1 1 ![2, 0] 0
        10 (1 / 10) 1 1 (3 / 4) x y s dx dy ds t) := by
  dsimp only
  set x := witnessXVec (a, b)
  set y := witnessYVec (a, b)
  set s := witnessSVec (a, b)
  set dx := witnessDxVec (a, b)
  set dy := -dx
  set ds := (2 : ℝ) • dx
  set μ := witnessMu a b
  set a' := witnessNext a μ
  set b' := witnessNext b μ
  obtain ⟨ha'_pos, ha'_lt, hb'_lt, ha'_lt_b', hb'_le, ha'_cap⟩ :=
    witnessPair_step_lt ha0 hab hba ha_cap
  have hda : 0 < 2 + 4 * a := by linarith only [ha0]
  have hdb : 0 < 2 + 4 * b := by linarith only [ha0, hab]
  have hdot : x ⬝ᵥ s = 2 * μ := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [x, s, witnessXVec_zero, witnessXVec_one, witnessSVec_zero, witnessSVec_one,
      μ, witnessMu]
    ring
  have hcomp : compMeasure x s = μ := by
    rw [compMeasure_eq_div, hdot]; norm_num
  have hprimal : ppmPrimalResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] 1 0 x y = 0 := by
    ext i; fin_cases i <;> simp [ppmPrimalResidual_apply, x, y, witnessXVec, witnessYVec]
  have hdual : ppmDualResidual (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 2] 1 ![2, 0] x y s = 0 := by
    ext i
    fin_cases i <;>
      simp [ppmDualResidual_apply, x, y, s, witnessXVec, witnessYVec, witnessSVec] <;>
      ring
  have hdx0_val : dx 0 = a' - a := witnessDxVec_zero (a, b)
  have hdx1_val : dx 1 = b' - b := witnessDxVec_one (a, b)
  have hstep : IsInexactNewtonStep (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 2] 1 1 ![2, 0] 0
      x y s (1 / 4) 0 dx dy ds := by
    rw [isInexactNewtonStep_iff, rhsDual_def, rhsPrimal_def, hdual, hprimal, neg_zero]
    refine ⟨?_, ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · ext i; simp only [Matrix.transpose_one, Matrix.one_mulVec, one_smul, dy, ds]
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    · ext i; simp only [Matrix.one_mulVec, one_smul, dy, add_zero]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
      ring
    · simp only [rhsComp_apply, hcomp, ds, Pi.smul_apply, smul_eq_mul]
      rw [show s 0 = 2 * a from witnessSVec_zero (a, b),
        show x 0 = 1 + a from witnessXVec_zero (a, b), hdx0_val]
      have hlin : 2 * a * (a' - a) + (1 + a) * (2 * (a' - a)) = (2 + 4 * a) * (a' - a) := by
        ring
      have heq : a' - a = ((1 / 4 : ℝ) * μ - (2 * a + 2 * a ^ 2)) / (2 + 4 * a) := by
        rw [show a' = ((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) from rfl,
          sub_eq_iff_eq_add, div_add' _ _ _ hda.ne']
        congr 1; ring
      rw [hlin, heq, mul_div_cancel₀ _ hda.ne']; ring
    · simp only [rhsComp_apply, hcomp, ds, Pi.smul_apply, smul_eq_mul]
      rw [show s 1 = 2 + 2 * b from witnessSVec_one (a, b),
        show x 1 = b from witnessXVec_one (a, b), hdx1_val]
      have hlin : (2 + 2 * b) * (b' - b) + b * (2 * (b' - b)) = (2 + 4 * b) * (b' - b) := by
        ring
      have heq : b' - b = ((1 / 4 : ℝ) * μ - (2 * b + 2 * b ^ 2)) / (2 + 4 * b) := by
        rw [show b' = ((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) from rfl,
          sub_eq_iff_eq_add, div_add' _ _ _ hdb.ne']
        congr 1; ring
      rw [hlin, heq, mul_div_cancel₀ _ hdb.ne']; ring
  have hcross_lt : b * (-dx 0) < a * (-dx 1) := by
    rw [hdx0_val, hdx1_val, show a' = ((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) from rfl,
      show b' = ((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) from rfl]
    have hμ_ge : a + b ≤ μ := by
      rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
      nlinarith only [ha0, hab]
    have h1 : a < (2 + 4 * (a + b)) * ((1 / 4 : ℝ) * μ) := by nlinarith only [ha0, hab, hμ_ge]
    have h2 : 4 * a * b < a := by nlinarith only [ha0, hba, ha_cap]
    have hdiff_num : 0 < (b - a) * ((2 + 4 * (a + b)) * ((1 / 4 : ℝ) * μ) - 4 * a * b) :=
      mul_pos (sub_pos.mpr hab) (by linarith only [h1, h2])
    have hclear : (a * -(((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) - b) -
        b * -(((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) - a)) *
        ((2 + 4 * a) * (2 + 4 * b)) =
        (b - a) * ((2 + 4 * (a + b)) * ((1 / 4 : ℝ) * μ) - 4 * a * b) := by
      have ha_m : (((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) - a) * (2 + 4 * a) =
          (1 / 4 : ℝ) * μ + 2 * a ^ 2 - a * (2 + 4 * a) := by
        rw [sub_mul, div_mul_cancel₀ _ hda.ne']
      have hb_m : (((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) - b) * (2 + 4 * b) =
          (1 / 4 : ℝ) * μ + 2 * b ^ 2 - b * (2 + 4 * b) := by
        rw [sub_mul, div_mul_cancel₀ _ hdb.ne']
      calc (a * -(((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) - b) -
            b * -(((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) - a)) *
            ((2 + 4 * a) * (2 + 4 * b))
          = -(a * (2 + 4 * a) * ((((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) - b) *
              (2 + 4 * b))) +
            b * (2 + 4 * b) * ((((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) - a) *
              (2 + 4 * a)) := by ring
        _ = -(a * (2 + 4 * a) * ((1 / 4 : ℝ) * μ + 2 * b ^ 2 - b * (2 + 4 * b))) +
            b * (2 + 4 * b) * ((1 / 4 : ℝ) * μ + 2 * a ^ 2 - a * (2 + 4 * a)) := by
            rw [ha_m, hb_m]
        _ = (b - a) * ((2 + 4 * (a + b)) * ((1 / 4 : ℝ) * μ) - 4 * a * b) := by ring
    have hpos := div_pos hdiff_num (mul_pos hda hdb)
    have hid : a * -(((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) - b) -
        b * -(((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) - a) =
        ((b - a) * ((2 + 4 * (a + b)) * ((1 / 4 : ℝ) * μ) - 4 * a * b)) /
          ((2 + 4 * a) * (2 + 4 * b)) :=
      eq_div_of_mul_eq (mul_pos hda hdb).ne' hclear
    linarith only [hid, hpos]
  have hnot : NotBoundaryPPMSolution (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ![1, 2] 1 1 ![2, 0] 0
      x y s dx dy ds := by
    rw [notBoundaryPPMSolution_iff]
    rintro αStar hαpos hxnn hsnn ⟨i, hi⟩ hsol
    have hx0 : 0 ≤ 1 + a + αStar * dx 0 := by
      have h := hxnn 0; rwa [show x 0 = 1 + a from witnessXVec_zero (a, b)] at h
    have hs0 : 0 ≤ 2 * a + 2 * αStar * dx 0 := by
      have h := hsnn 0
      simp only [ds, Pi.smul_apply, smul_eq_mul] at h
      rw [show s 0 = 2 * a from witnessSVec_zero (a, b)] at h
      linarith only [h]
    have hx1 : 0 ≤ b + αStar * dx 1 := by
      have h := hxnn 1; rwa [show x 1 = b from witnessXVec_one (a, b)] at h
    have hs1 : 0 ≤ 2 + 2 * b + 2 * αStar * dx 1 := by
      have h := hsnn 1
      simp only [ds, Pi.smul_apply, smul_eq_mul] at h
      rw [show s 1 = 2 + 2 * b from witnessSVec_one (a, b)] at h
      linarith only [h]
    have hmul_lt : b * (αStar * (-dx 0)) < a * (αStar * (-dx 1)) := by
      have h := mul_lt_mul_of_pos_left hcross_lt hαpos
      linarith only [h]
    have hi' : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi' with rfl | rfl
    · rcases hi with hx0_eq | hs0_eq
      · rw [show x 0 = 1 + a from witnessXVec_zero (a, b)] at hx0_eq
        linarith only [hx0_eq, hs0]
      · simp only [ds, Pi.smul_apply, smul_eq_mul] at hs0_eq
        rw [show s 0 = 2 * a from witnessSVec_zero (a, b)] at hs0_eq
        have h0_eq : αStar * (-dx 0) = a := by linarith only [hs0_eq]
        have h1_le : a * (αStar * (-dx 1)) ≤ a * b := by nlinarith only [ha0, hx1]
        rw [h0_eq] at hmul_lt
        linarith only [hmul_lt, h1_le]
    · rcases hi with hx1_eq | hs1_eq
      · rw [show x 1 = b from witnessXVec_one (a, b)] at hx1_eq
        have ha_lt : αStar * (-dx 0) < a := by nlinarith only [ha0, hab, hx1_eq, hmul_lt]
        have h0_pos : 0 < (x + αStar • dx) 0 * (s + αStar • ds) 0 := by
          simp only [ds, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [show x 0 = 1 + a from witnessXVec_zero (a, b),
            show s 0 = 2 * a from witnessSVec_zero (a, b)]
          nlinarith only [ha_lt, hx0]
        have h1_nn : 0 ≤ (x + αStar • dx) 1 * (s + αStar • ds) 1 :=
          mul_nonneg (hxnn 1) (hsnn 1)
        have hdot0 := hsol.dotProduct_eq_zero
        rw [dotProduct, Fin.sum_univ_two] at hdot0
        linarith only [h0_pos, h1_nn, hdot0]
      · simp only [ds, Pi.smul_apply, smul_eq_mul] at hs1_eq
        rw [show s 1 = 2 + 2 * b from witnessSVec_one (a, b)] at hs1_eq
        linarith only [hx1, hs1_eq]
  refine ⟨hstep, hnot, fun t ht0 ht1 ↦ ?_⟩
  rw [isStepAdmissible_iff]
  set at_ := (1 - t) * a + t * a'
  set bt_ := (1 - t) * b + t * b'
  have hat_pos : 0 < at_ := by
    dsimp only [at_, a', μ]
    have h1 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha'_lt.le)
    linarith only [h1, ha'_pos]
  have hat_lt : at_ < bt_ := by
    dsimp only [at_, bt_, a', b', μ]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hab
    · have h1 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hab.le)
      have h2 := mul_pos ht_pos (sub_pos.mpr ha'_lt_b')
      linarith only [h1, h2]
  have hbt_le : bt_ ≤ 2 * at_ := by
    dsimp only [at_, bt_, a', b', μ]
    have h1 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hba)
    have h2 := mul_nonneg ht0 (sub_nonneg.mpr hb'_le)
    linarith only [h1, h2]
  have hat_cap : 2 * at_ ≤ 1 / 10 := by
    dsimp only [at_, a', μ]
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr ha'_lt.le)
    linarith only [h1, ha_cap]
  have hnbhd_t := witness_nbhd_of_inv hat_pos hat_lt hbt_le hat_cap
  have hx_eq : x + t • dx = witnessXVec (at_, bt_) := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show x 0 = 1 + a from witnessXVec_zero (a, b), hdx0_val, witnessXVec_zero]
      simp only [at_]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show x 1 = b from witnessXVec_one (a, b), hdx1_val, witnessXVec_one]
      simp only [bt_]; ring
  have hy_eq : y + t • dy = witnessYVec (at_, bt_) := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [dy, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      rw [show y 0 = -a from witnessYVec_zero (a, b), hdx0_val, witnessYVec_zero]
      simp only [at_]; ring
    · simp only [dy, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      rw [show y 1 = -b from witnessYVec_one (a, b), hdx1_val, witnessYVec_one]
      simp only [bt_]; ring
  have hs_eq : s + t • ds = witnessSVec (at_, bt_) := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [ds, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show s 0 = 2 * a from witnessSVec_zero (a, b), hdx0_val, witnessSVec_zero]
      simp only [at_]; ring
    · simp only [ds, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show s 1 = 2 + 2 * b from witnessSVec_one (a, b), hdx1_val, witnessSVec_one]
      simp only [bt_]; ring
  rw [hx_eq, hy_eq, hs_eq]
  refine ⟨hnbhd_t, ?_⟩
  rw [← hx_eq, ← hs_eq, dotProduct_step_quad hstep t]
  have hμ_nn : 0 ≤ μ := by
    rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
    nlinarith only [ha0, hab]
  have hdx0_neg : dx 0 < 0 := by linarith only [hdx0_val, ha'_lt]
  have hdx1_neg : dx 1 < 0 := by linarith only [hdx1_val, hb'_lt]
  have hdx0_sq : dx 0 ^ 2 ≤ 4 * a ^ 2 := by
    have hlow : -(a + a ^ 2) ≤ dx 0 := by
      rw [hdx0_val, show a' = ((1 / 4 : ℝ) * μ + 2 * a ^ 2) / (2 + 4 * a) from rfl,
        le_sub_iff_add_le, le_div_iff₀ hda]
      nlinarith only [ha0, hμ_nn]
    have ha2_le : a ^ 2 ≤ a := by nlinarith only [ha0, ha_cap]
    have h2a : -(2 * a) ≤ dx 0 := by linarith only [hlow, ha2_le]
    nlinarith only [hdx0_neg, h2a]
  have hdx1_sq : dx 1 ^ 2 ≤ 4 * b ^ 2 := by
    have hlow : -(b + b ^ 2) ≤ dx 1 := by
      rw [hdx1_val, show b' = ((1 / 4 : ℝ) * μ + 2 * b ^ 2) / (2 + 4 * b) from rfl,
        le_sub_iff_add_le, le_div_iff₀ hdb]
      nlinarith only [ha0, hab, hμ_nn]
    have hb2_le : b ^ 2 ≤ b := by nlinarith only [ha0, hab, hba, ha_cap]
    have h2b : -(2 * b) ≤ dx 1 := by linarith only [hlow, hb2_le]
    nlinarith only [hdx1_neg, h2b]
  have hdxds_le : dx ⬝ᵥ ds ≤ (1 / 2 : ℝ) * (x ⬝ᵥ s) := by
    have hval : dx ⬝ᵥ ds = 2 * (dx 0 ^ 2 + dx 1 ^ 2) := by
      simp only [ds, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      ring
    have hμ_ge_ab : a + b ≤ μ := by
      rw [show μ = a + a ^ 2 + b + b ^ 2 from rfl]
      nlinarith only [ha0, hab]
    have h8a : 8 * a ^ 2 ≤ a := by nlinarith only [ha0, ha_cap]
    have h8b : 8 * b ^ 2 ≤ b := by nlinarith only [ha0, hab, hba, ha_cap]
    rw [hval, hdot]
    linarith only [hdx0_sq, hdx1_sq, h8a, h8b, hμ_ge_ab]
  have ht_sq : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
  have hdxds_nn : 0 ≤ dx ⬝ᵥ ds := by
    simp only [ds, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    nlinarith only [hdx0_neg, hdx1_neg]
  have h1 : t ^ 2 * (dx ⬝ᵥ ds) ≤ t * ((1 / 2 : ℝ) * (x ⬝ᵥ s)) := by
    calc t ^ 2 * (dx ⬝ᵥ ds) ≤ t * (dx ⬝ᵥ ds) := mul_le_mul_of_nonneg_right ht_sq hdxds_nn
      _ ≤ t * ((1 / 2 : ℝ) * (x ⬝ᵥ s)) := mul_le_mul_of_nonneg_left hdxds_le ht0
  linarith only [h1]

/-- Infinite `Fin 2` non-vacuity witness jointly realizing `IsIPMIterateSeq`,
`ipm_convergence_solution`, and `psipm_poly_iteration_complexity`: the explicit unit-step sequence
converges globally to the unique PPM solution `(![1, 0], 0, ![0, 2])` and achieves every
tolerance `ε > 0` within the `O(n² ln(1 / ε))` polynomial iteration bound. -/
theorem exists_isIPMIterateSeq_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c xk yk : Fin 2 → ℝ)
      (ρ δ γBar γUnder γP γD σ σBar cInexact μ₀ : ℝ)
      (x s dx ds : ℕ → Fin 2 → ℝ) (y dy ζ : ℕ → Fin 2 → ℝ) (α : ℕ → ℝ),
      0 < ρ ∧ 0 < δ ∧ 1 < γBar ∧ 0 < γUnder ∧ γUnder < 1 ∧ 0 < γP ∧ 0 < γD ∧
      0 < σ ∧ σ < σBar ∧ σBar < 1 ∧ 0 ≤ cInexact ∧ γP * cInexact < σ ∧ 0 < μ₀ ∧
      compMeasure (x 0) (s 0) ≤ μ₀ ∧
      IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
        x s dx ds y dy ζ α ∧
      IsPPMSolution A b c ρ δ xk yk ![1, 0] 0 ![0, 2] ∧
      Filter.Tendsto x Filter.atTop (nhds ![1, 0]) ∧
      Filter.Tendsto y Filter.atTop (nhds 0) ∧
      Filter.Tendsto s Filter.atTop (nhds ![0, 2]) ∧
      (∀ ε : ℝ, 0 < ε →
        let C7 := polyQuadConst ‖A.toEuclideanLin.toContinuousLinearMap‖
          ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ρ δ γBar γUnder γP γD σ cInexact μ₀
        let C8 := polyStepsizeConst C7 γBar γUnder γP σ σBar cInexact
        let K : ℕ :=
          Nat.ceil ((Fintype.card (Fin 2) : ℝ) ^ 2 / ((1 - σBar) * C8) *
            max 0 (Real.log (μ₀ / ε)))
        ∀ j, K ≤ j →
          compMeasure (x j) (s j) ≤ ε ∧
          vecNorm (ppmPrimalResidual A b δ yk (x j) (y j)) ≤
            (Fintype.card (Fin 2) : ℝ) * ε / γP ∧
          vecNorm (ppmDualResidual A c ρ xk (x j) (y j) (s j)) ≤
            (Fintype.card (Fin 2) : ℝ) * ε / γD) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![1, 0]
  let c : Fin 2 → ℝ := ![1, 2]
  let xk : Fin 2 → ℝ := ![2, 0]
  let yk : Fin 2 → ℝ := 0
  let x : ℕ → Fin 2 → ℝ := fun j ↦ witnessXVec (witnessPair j)
  let y : ℕ → Fin 2 → ℝ := fun j ↦ witnessYVec (witnessPair j)
  let s : ℕ → Fin 2 → ℝ := fun j ↦ witnessSVec (witnessPair j)
  let dx : ℕ → Fin 2 → ℝ := fun j ↦ witnessDxVec (witnessPair j)
  let dy : ℕ → Fin 2 → ℝ := fun j ↦ -dx j
  let ds : ℕ → Fin 2 → ℝ := fun j ↦ (2 : ℝ) • dx j
  let ζ : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ 1
  have hinit_nbhd : InInfeasibleNbhd A b c 1 1 xk yk 10 (1 / 10) 1 1 (x 0) (y 0) (s 0) := by
    obtain ⟨ha0, hab, hba, ha_cap⟩ := witnessPair_inv 0
    exact witness_nbhd_of_inv ha0 hab hba ha_cap
  have hinit_μ : compMeasure (x 0) (s 0) ≤ 1 := by
    rw [compMeasure_eq_div, dotProduct, Fin.sum_univ_two]
    simp only [x, s, witnessXVec_zero, witnessXVec_one, witnessSVec_zero, witnessSVec_one,
      witnessPair, Fintype.card_fin]
    norm_num
  have hseq : IsIPMIterateSeq A b c 1 1 xk yk 10 (1 / 10) 1 1 (1 / 4) (3 / 4) 0
      x s dx ds y dy ζ α := by
    rw [isIPMIterateSeq_iff]
    refine ⟨hinit_nbhd, fun j ↦ ?_⟩
    obtain ⟨ha0, hab, hba, ha_cap⟩ := witnessPair_inv j
    obtain ⟨hstep_j, hnot_j, hadm_j⟩ := witness_step_admissible ha0 hab hba ha_cap
    have hζ_j : vecNorm (ζ j) ≤ 0 * (x j ⬝ᵥ s j) := by
      rw [show ζ j = 0 from rfl, vecNorm_zero, zero_mul]
    have hx_next : x (j + 1) = x j + α j • dx j := by
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [x, dx, α, witnessXVec_zero, witnessDxVec_zero, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, witnessPair]
        ring
      · simp only [x, dx, α, witnessXVec_one, witnessDxVec_one, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, witnessPair]
        ring
    have hy_next : y (j + 1) = y j + α j • dy j := by
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [y, dy, dx, α, witnessYVec_zero, witnessDxVec_zero, Pi.add_apply, Pi.smul_apply,
          Pi.neg_apply, smul_eq_mul, one_mul, witnessPair]
        ring
      · simp only [y, dy, dx, α, witnessYVec_one, witnessDxVec_one, Pi.add_apply, Pi.smul_apply,
          Pi.neg_apply, smul_eq_mul, one_mul, witnessPair]
        ring
    have hs_next : s (j + 1) = s j + α j • ds j := by
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [s, ds, dx, α, witnessSVec_zero, witnessDxVec_zero, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, witnessPair]
        ring
      · simp only [s, ds, dx, α, witnessSVec_one, witnessDxVec_one, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, witnessPair]
        ring
    exact ⟨hstep_j, hζ_j, hnot_j, zero_le_one, le_rfl, hadm_j, fun a _ ha1 _ ↦ ha1,
      hx_next, hy_next, hs_next⟩
  have hsol_star : IsPPMSolution A b c 1 1 xk yk ![1, 0] 0 ![0, 2] := by
    rw [isPPMSolution_iff]
    refine ⟨?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext i; fin_cases i <;> simp [ppmPrimalResidual_apply, A, b, yk]
    · ext i; fin_cases i <;> simp [ppmDualResidual_apply, A, c, xk]; norm_num
    · simp [dotProduct]
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
  obtain ⟨sol, ⟨hsol_ipm, hx_t, hy_t, hs_t⟩, _⟩ := ipm_convergence_solution
    zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) < 1) zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (1 : ℝ) * 0 < 1 / 4) hseq
  obtain ⟨_, _, huniq_ppm⟩ := existsUnique_isPPMSolution A b c zero_lt_one zero_lt_one xk yk
  have hsol_eq : sol = (![1, 0], (0 : Fin 2 → ℝ), ![0, 2]) :=
    (huniq_ppm sol hsol_ipm).trans (huniq_ppm _ hsol_star).symm
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds ![1, 0]) := by
    simpa only [hsol_eq] using hx_t
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds 0) := by
    simpa only [hsol_eq] using hy_t
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds ![0, 2]) := by
    simpa only [hsol_eq] using hs_t
  refine ⟨A, b, c, xk, yk, 1, 1, 10, 1 / 10, 1, 1, 1 / 4, 3 / 4, 0, 1,
    x, s, dx, ds, y, dy, ζ, α,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, zero_lt_one,
    hinit_μ, hseq, hsol_star, hx_lim, hy_lim, hs_lim, fun ε hε ↦ ?_⟩
  exact psipm_poly_iteration_complexity zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1) le_rfl (by norm_num : (1 : ℝ) * 0 < 1 / 4)
    zero_lt_one hε hinit_μ hseq

end Witness

end Papers.arxiv_2307_05186
