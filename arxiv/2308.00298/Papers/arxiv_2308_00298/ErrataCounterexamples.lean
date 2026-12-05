module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunjoong Kim, Yoichiro Mori, Joshua B
   Plotkin, "Finite population effects on optimal communication for social foragers",
   arXiv:2308.00298 (v1), https://arxiv.org/abs/2308.00298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00298.LinearStability
public import Papers.arxiv_2308_00298.QuasiSteadyState

/-!
# Source Discrepancy Counterexamples (`arXiv:2308.00298v1`)

Machine-checked counterexamples verifying the five typographical and boundary-condition
discrepancies documented in `README.md#formalization-notes` for `arXiv:2308.00298v1`.

## Main declarations

- `erratum1_symmLinearization_not_negSemidef`: counterexample to the prose label "negative
  semi-definite" before `(263)` (`A - α αᵀ` has strictly positive quadratic form).
- `erratum2_unnormalized_redistribution_sum_ne_one`: counterexample showing `U_{i,n} / R_n` in
  `(414)` violates probability normalization `∑_i q_{i,n} = 1` when `0 < R_n < ξ`.
- `erratum3_printed_binom_sum_ne_one`: counterexample showing `∑_{y=0}^x C(x,y) p^y (1-p)^y ≠ 1`
  in `(443)`.
- `erratum4_psi_minimized_at_richest_corner`: verification that `ψ(e_0) < ψ(e_1)` when `K_0 > K_1`
  in `(582)` (so `ψ(u)^{-ξ}` is maximized at `e_0` by minimizing `ψ(u)`).
- `erratum5_lemma_alphabeta_fails_one_site`: counterexample showing `α_* = β_*` when `m = 1` in
  Lemma `\label{alphabeta}` (`(724)`).
-/

namespace Papers.arxiv_2308_00298

open scoped Matrix

public section

/-- Discrepancy 1 (`(259)`): for `m = 2`, `σ = (1/2, 1/4)`, and `ν = (1/2, 1/2)`, the symmetrized
matrix `A - α αᵀ` is positive semi-definite (not negative semi-definite), with strictly positive
quadratic form `x ⬝ᵥ (A - α αᵀ) *ᵥ x > 0` at `x = (1, 0)`. -/
theorem erratum1_symmLinearization_not_negSemidef :
    let σ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x : Fin 2 → ℝ := ![1, 0]
    0 < dotProduct x (symmLinearization σ ν *ᵥ x) := by
  intro σ ν x
  have hq : dotProduct x (symmLinearization σ ν *ᵥ x) = 1 / 4 := by
    simp only [symmLinearization_apply, symmAlpha_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, x, σ, ν, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsq : Real.sqrt (1 / 2 * (1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  linarith

/-- Discrepancy 2 (`(414)`): for `m = 2`, `ξ = 2`, `ρ = 1`, `U = (1, 1)`, and `R = 1` (`0 < R < ξ`),
using `ρ * (U_i / R) + (1 - ρ) / m` gives total redistribution weight `2 ≠ 1`, whereas using the
successful-forager counts `y = (1, 0)` gives total weight `1`. -/
theorem erratum2_unnormalized_redistribution_sum_ne_one :
    let U : Fin 2 → ℕ := ![1, 1]
    let y : Fin 2 → ℕ := ![1, 0]
    (∑ i : Fin 2, ((1 : ℝ) * ((U i : ℝ) / 1) + (1 - 1) / 2)) ≠ 1 ∧
      ∑ i : Fin 2, redistributionProb 1 2 y i = 1 := by
  intro U y
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_two, U]
  · exact sum_redistributionProb (by omega) 1 y

/-- Discrepancy 3 (`(443)`): for `x = 1` and `p = 1/3`, the printed formula
`∑_{y=0}^1 C(1, y) p^y (1 - p)^y = 11/9 ≠ 1`, whereas `∑_{y=0}^1 binomProb 1 y p = 1`. -/
theorem erratum3_printed_binom_sum_ne_one :
    (∑ y ∈ Finset.range 2,
      ((Nat.choose 1 y : ℝ) * (1 / 3 : ℝ) ^ y * (1 - 1 / 3 : ℝ) ^ y)) ≠ 1 ∧
      ∑ y ∈ Finset.Iic 1, binomProb 1 y (1 / 3 : ℝ) = 1 := by
  refine ⟨?_, sum_binomProb 1 (1 / 3 : ℝ)⟩
  simp [Finset.sum_range_succ]
  norm_num

/-- Discrepancy 4 (`(582)`): for `m = 2` with `K = (2, 1)`, `ψ(e_0) = 1/3 < 1/2 = ψ(e_1)`, so
the most resource-abundant corner `e_0` minimizes `ψ` and therefore maximizes `τ_esc = ψ^{-ξ}`. -/
theorem erratum4_psi_minimized_at_richest_corner :
    let K : Fin 2 → ℝ := ![2, 1]
    escapeBase K (Pi.single 0 1) < escapeBase K (Pi.single 1 1) := by
  intro K
  have hK : ∀ i : Fin 2, 0 < K i := by
    intro i; fin_cases i <;> simp [K]
  rw [escapeBase_single hK 0, escapeBase_single hK 1]
  simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Discrepancy 5 (Lemma `\label{alphabeta}`, `(724)`): when `m = 1` and `K_0 = 1`, the simplex
`probSimplex 1` is the singleton `{fun _ ↦ 1}`, so `α_* = 1/2 = β_*` and strict inequality
`α_* < β_*` fails without `2 ≤ m`. -/
theorem erratum5_lemma_alphabeta_fails_one_site :
    let K : Fin 1 → ℝ := ![1]
    alphaStar K zero_lt_one = 1 / 2 ∧ betaStar K zero_lt_one = 1 / 2 := by
  intro K
  have hα : alphaStar K zero_lt_one = 1 / 2 := by
    rw [alphaStar_def]
    have hinf : Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp zero_lt_one)) K = 1 := by
      simp [K]
    rw [hinf]
    norm_num
  refine ⟨hα, ?_⟩
  rw [betaStar_def]
  have himg : simplexMaxG K zero_lt_one '' probSimplex 1 = {1 / 2} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_probSimplex_iff] at hu
      have hu0 : u 0 = 1 := by simpa using hu.2
      rw [simplexMaxG_def]
      simp [simplexBaseG_apply, hu0, K]
      norm_num
    · rintro rfl
      refine ⟨fun _ ↦ 1, mem_probSimplex_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩, ?_⟩
      rw [simplexMaxG_def]
      simp [simplexBaseG_apply, K]
      norm_num
  rw [himg, csInf_singleton]

end

end Papers.arxiv_2308_00298
