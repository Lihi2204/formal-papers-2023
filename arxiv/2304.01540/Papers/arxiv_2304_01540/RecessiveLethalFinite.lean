module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01540.RecessiveLethalZeroSet

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recessive-Lethal Type `(2, 1)` Algebras: Trajectories with Finite Zero-`x₂` Set

Formalization of Section 5.2, lines 1639–1815 (Theorem 4) of U. A. Rozikov, S. K. Shoyimardonov,
and R. Varro, *Gonosomal algebras and associated discrete-time dynamical systems*
(`arXiv:2304.01540v1`).

For a stochastic recessive-lethal algebra `RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂` with finite
`zeroX2Set z₀` and `∀ t, y^{(t)} ≠ 0`, we define `postZeroTime hfin`, prove `W^[t](z₀) → 0`
whenever `‖z₀‖₁ < 4` on `ℝ^3` (hence on `S^2`), reduce `V^[t₀ + m + 1](z₀)` to the `2 × 2` female
matrix `[[γ₁, δ₁], [γ₂, δ₂]]`, and classify the limit of `V^[t](z₀)` on `S^2`.

## Main declarations
- `Papers.arxiv_2304_01540.postZeroTime`, `Papers.arxiv_2304_01540.femaleMatVec`,
  `Papers.arxiv_2304_01540.iterate_normalizedOp_postZeroTime_eq`.
- `Papers.arxiv_2304_01540.four_mul_l1Norm_gonosomalOp_le_sq`,
  `Papers.arxiv_2304_01540.tendsto_gonosomalOp_zero_of_l1Norm_lt_four`,
  `Papers.arxiv_2304_01540.tendsto_gonosomalOp_zero_of_mem_simplex`.
- `Papers.arxiv_2304_01540.gamma1_mem_Ioo_of_disc_eq_zero`,
  `Papers.arxiv_2304_01540.tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_zero`,
  `Papers.arxiv_2304_01540.tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_ne_zero`,
  `Papers.arxiv_2304_01540.tendsto_normalizedOp_of_disc_eq_zero_gamma2_ne_zero_delta1_zero`.
- `Papers.arxiv_2304_01540.recessiveLethalDisc`, `Papers.arxiv_2304_01540.recessiveLethalEig1`,
  `Papers.arxiv_2304_01540.recessiveLethalEig2`,
  `Papers.arxiv_2304_01540.recessiveLethalRatioU`,
  `Papers.arxiv_2304_01540.recessiveLethalDenomU`,
  `Papers.arxiv_2304_01540.tendsto_normalizedOp_of_disc_pos`,
  `Papers.arxiv_2304_01540.tendsto_normalizedOp_of_disc_pos_of_denom_eq_zero`,
  `Papers.arxiv_2304_01540.iterate_normalizedOp_of_gamma1_eq_zero_of_delta2_eq_zero`.

## Source correspondence
- `main.tex` (`arXiv:2304.01540v1`): lines 1646, 1661, 1666,
  1688–1709 (`PostZeroAndContraction`, `MatrixReduction`); Theorem 4(a), lines 1644–1661 and
  1712–1794 (`DiscZero`); Theorem 4(b), lines 1663–1683 and 1796–1815 (`DiscPos`).

## Formalization Notes
1. Theorem 4(a)–(b) (`main.tex` lines 1646, 1666, 1722–1723, 1804–1805, `arXiv:2304.01540v1`):
   `ℝ^3` admits non-zero fixed points at `‖z₀‖₁ = 4` (`γ₁ = δ₂ = 1/2, γ₂ = δ₁ = 0` at `(1, 1, 2)`
   and `γ₁ = 1/4, δ₂ = 1/2, γ₂ = δ₁ = 0` at `(0, 2, 2)`; lines 1722–1723 and 1804–1805 wrote
   `y^{(t₀)}` for `∏_{k=0}^{m-1} y^{(t₀+k)}`). Convergence `W^[t](z₀) → 0` holds when `‖z₀‖₁ < 4`.
2. Theorem 4(a) (`main.tex` lines 1654, 1656, 1793, `arXiv:2304.01540v1`): the display transposed
   the off-diagonal limits (`γ₂ = 0, δ₁ ≠ 0` gives `(γ₁, 0, γ)` and `γ₂ ≠ 0, δ₁ = 0` gives
   `(0, δ₂, δ)`); line 1793 (`x₁^{(t₀)} = 0, δ₁ = 0`) gives `(0, δ₂, δ)` rather than `(0, 1, 0)`;
   and `t₀ = 0` when `zeroX2Set z₀ = ∅`.
3. Theorem 4(b) (`main.tex` lines 1672–1680, 1812, `arXiv:2304.01540v1`): under stochasticity,
   `|λ₁| ≤ |λ₂|` with `|λ₁| < |λ₂| ↔ 0 < γ₁ + δ₂` (at `γ₁ = δ₂ = 0`, `V` has period `2` on `S^2`);
   when `(γ₁ - λ₁) x₁^{(t₀)} + δ₁ x₂^{(t₀)} = 0` (`δ₁ = 0`), `V^[t](z₀) → (0, δ₂, 1 - δ₂)`; and
   `|λ₂| < 1` in line 1812 requires `γ₁ < 1` and `δ₂ < 1`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

/-! ### 1. Post-zero threshold `postZeroTime` and `ℓ¹`-contraction of `gonosomalOp` -/

section PostZeroAndContraction

variable {γ₁ γ₂ δ₁ δ₂ : ℝ} {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}

private lemma tendsto_two_pow_atTop_nat :
    Filter.Tendsto (fun t : ℕ ↦ 2 ^ t) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id

/-- First time index strictly past every element of a finite `zeroX2Set z₀` (`0` when empty). -/
noncomputable def postZeroTime (hfin : (zeroX2Set z₀).Finite) : ℕ := by
  classical exact if h : hfin.toFinset.Nonempty then hfin.toFinset.max' h + 1 else 0
theorem postZeroTime_def (hfin : (zeroX2Set z₀).Finite) : postZeroTime hfin =
    by classical exact if h : hfin.toFinset.Nonempty then hfin.toFinset.max' h + 1 else 0 := rfl
theorem postZeroTime_eq_add_one_of_nonempty (hfin : (zeroX2Set z₀).Finite)
    (hne : hfin.toFinset.Nonempty) : postZeroTime hfin = hfin.toFinset.max' hne + 1 := by
  classical simp [postZeroTime_def, hne]
theorem postZeroTime_eq_zero_of_empty (hfin : (zeroX2Set z₀).Finite)
    (hemp : hfin.toFinset = ∅) : postZeroTime hfin = 0 := by classical simp [postZeroTime_def, hemp]

/-- For every `t ≥ postZeroTime hfin`, the second female coordinate `x₂^{(t)}` is non-zero. -/
theorem x2Coord_ne_zero_of_postZeroTime_le (hfin : (zeroX2Set z₀).Finite) {t : ℕ}
    (ht : postZeroTime hfin ≤ t) : x2Coord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0 := by
  classical intro hx0; have hmem : t ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx0
  have hmax := Finset.le_max' _ _ hmem
  rw [postZeroTime_eq_add_one_of_nonempty hfin ⟨t, hmem⟩] at ht; omega

/-- Sharp quadratic `ℓ¹`-bound `4 ‖W(z)‖₁ ≤ ‖z‖₁^2` on `ℝ^3` for any stochastic recessive-lethal
algebra. -/
theorem four_mul_l1Norm_gonosomalOp_le_sq (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (z : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂) :
    4 * (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm (gonosomalOp (K := ℝ) z) ≤
      (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm z ^ 2 := by
  obtain ⟨hγ1, hγ2, hδ1, hδ2, hγ_le, hδ_le⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  simp only [l1Norm_recessiveLethalBasis, x1Coord_gonosomalOp, x2Coord_gonosomalOp,
    yCoord_gonosomalOp, abs_mul]
  have h1 := (abs_add_le (γ₁ * x1Coord z) (δ₁ * x2Coord z)).trans
    (by rw [abs_mul, abs_mul, abs_of_nonneg hγ1, abs_of_nonneg hδ1])
  have h2 := (abs_add_le (γ₂ * x1Coord z) (δ₂ * x2Coord z)).trans
    (by rw [abs_mul, abs_mul, abs_of_nonneg hγ2, abs_of_nonneg hδ2])
  have h3 := (abs_add_le ((1 - γ₁ - γ₂) * x1Coord z) ((1 - δ₁ - δ₂) * x2Coord z)).trans (by
    rw [abs_mul, abs_mul, abs_of_nonneg (a := 1 - γ₁ - γ₂) (by linarith),
      abs_of_nonneg (a := 1 - δ₁ - δ₂) (by linarith)])
  have hsum := mul_le_mul_of_nonneg_right (show |γ₁ * x1Coord z + δ₁ * x2Coord z| +
      |γ₂ * x1Coord z + δ₂ * x2Coord z| +
      |(1 - γ₁ - γ₂) * x1Coord z + (1 - δ₁ - δ₂) * x2Coord z| ≤ |x1Coord z| + |x2Coord z| by
    linarith) (abs_nonneg (yCoord z))
  nlinarith [sq_nonneg (|x1Coord z| + |x2Coord z| - |yCoord z|)]

/-- Contraction `W^[t](z₀) → 0` for any `z₀ ∈ ℝ^3` with `‖z₀‖₁ < 4` on a stochastic
recessive-lethal algebra. -/
theorem tendsto_gonosomalOp_zero_of_l1Norm_lt_four
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hlt : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).l1Norm z₀ < 4) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds 0) := by
  set B := recessiveLethalBasis γ₁ γ₂ δ₁ δ₂
  have hbound : ∀ t : ℕ, B.l1Norm ((gonosomalOp (K := ℝ))^[t] z₀) / 4 ≤
      (B.l1Norm z₀ / 4) ^ (2 ^ t) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_mul]
      exact (show B.l1Norm (gonosomalOp (K := ℝ) ((gonosomalOp (K := ℝ))^[t] z₀)) / 4 ≤
          (B.l1Norm ((gonosomalOp (K := ℝ))^[t] z₀) / 4) ^ 2 by
        linarith [four_mul_l1Norm_gonosomalOp_le_sq hst ((gonosomalOp (K := ℝ))^[t] z₀)]).trans
        (pow_le_pow_left₀ (div_nonneg (B.l1Norm_nonneg _) (by norm_num)) ih 2)
  have hr0 : Filter.Tendsto (fun t : ℕ ↦ (B.l1Norm z₀ / 4) ^ (2 ^ t)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (B.l1Norm_nonneg z₀) (by norm_num))
      (by linarith)).comp tendsto_two_pow_atTop_nat
  have hl1 : Filter.Tendsto (fun t ↦ B.l1Norm ((gonosomalOp (K := ℝ))^[t] z₀))
      Filter.atTop (nhds 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hr0.const_mul 4) (fun _ ↦ B.l1Norm_nonneg _)
    (fun t ↦ by linarith [hbound t])
  rw [tendsto_recessiveLethalAlgebra_iff]; simp only [x1Coord_zero, x2Coord_zero, yCoord_zero]
  have hc (f : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂ → ℝ) (hf : ∀ z, |f z| ≤ B.l1Norm z) :
      Filter.Tendsto (fun t ↦ f ((gonosomalOp (K := ℝ))^[t] z₀)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ by simpa using hf _) hl1)
  refine ⟨hc x1Coord fun z ↦ ?_, hc x2Coord fun z ↦ ?_, hc yCoord fun z ↦ ?_⟩ <;>
    · simp only [B, l1Norm_recessiveLethalBasis]
      linarith [abs_nonneg (x1Coord z), abs_nonneg (x2Coord z), abs_nonneg (yCoord z)]

/-- On `ℝ₊^3`, `ϖ(z₀) < 4` implies `W^[t](z₀) → 0`. -/
theorem tendsto_gonosomalOp_zero_of_mem_nonnegCone_of_weight_lt_four
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).nonnegCone)
    (hlt : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).weight z₀ < 4) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds 0) :=
  hst.tendsto_gonosomalOp_zero_of_weight_lt_four hz₀ hlt

/-- Every trajectory starting in the simplex `S^2` satisfies `W^[t](z₀) → 0`. -/
theorem tendsto_gonosomalOp_zero_of_mem_simplex
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z₀) Filter.atTop (nhds 0) :=
  hst.tendsto_gonosomalOp_zero_of_weight_lt_four hz₀.1 (by linarith [hz₀.2])

end PostZeroAndContraction

/-! ### 2. Reduction of `normalizedOp` past `postZeroTime` to the `2 × 2` female matrix -/

/-- `m`-th iterate `M^m (x₁, x₂)` of the `2 × 2` female transition matrix `[[γ₁, δ₁], [γ₂, δ₂]]`. -/
def femaleMatVec (γ₁ γ₂ δ₁ δ₂ x₁ x₂ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₁, x₂)
  | m + 1 =>
    let v := femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m
    (γ₁ * v.1 + δ₁ * v.2, γ₂ * v.1 + δ₂ * v.2)

@[simp] theorem femaleMatVec_zero (γ₁ γ₂ δ₁ δ₂ x₁ x₂ : ℝ) :
    femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ 0 = (x₁, x₂) := rfl

@[simp] theorem femaleMatVec_succ (γ₁ γ₂ δ₁ δ₂ x₁ x₂ : ℝ) (m : ℕ) :
    femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ (m + 1) =
      (γ₁ * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).1 + δ₁ * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).2,
       γ₂ * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).1 + δ₂ * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).2) := rfl

section MatrixReduction

variable {γ₁ γ₂ δ₁ δ₂ : ℝ} {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}

private lemma exists_pos_coords_postZeroTime_add_eq
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).nonnegCone)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (t₀ m : ℕ) :
    let v := femaleMatVec γ₁ γ₂ δ₁ δ₂
      (x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) (x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) m
    ∃ p : ℝ, 0 < p ∧ x1Coord ((gonosomalOp (K := ℝ))^[t₀ + m] z₀) = p * v.1 ∧
      x2Coord ((gonosomalOp (K := ℝ))^[t₀ + m] z₀) = p * v.2 := by
  induction m with
  | zero => exact ⟨1, one_pos, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨p, hp, hx1, hx2⟩ := ih
    have hy_pos : 0 < yCoord ((gonosomalOp (K := ℝ))^[t₀ + m] z₀) :=
      lt_of_le_of_ne (mem_nonnegCone_recessiveLethalBasis_iff.mp
        (hst.iterate_mem_nonnegCone hz₀ (t₀ + m))).2.2 (hy (t₀ + m)).symm
    refine ⟨p * yCoord ((gonosomalOp (K := ℝ))^[t₀ + m] z₀), mul_pos hp hy_pos, ?_, ?_⟩ <;>
      · simp only [Nat.add_succ, Function.iterate_succ_apply', x1Coord_gonosomalOp,
          x2Coord_gonosomalOp, hx1, hx2, femaleMatVec_succ]; ring

/-- On `ℝ₊^3` with `∀ t, y^{(t)} ≠ 0` and finite `zeroX2Set z₀`, `femaleMatVec` has non-negative
first entry and strictly positive second entry at every step `m : ℕ`. -/
theorem femaleMatVec_nonneg_and_pos (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).nonnegCone)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (m : ℕ) :
    let t₀ := postZeroTime hfin
    let v := femaleMatVec γ₁ γ₂ δ₁ δ₂
      (x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) (x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) m
    0 ≤ v.1 ∧ 0 < v.2 := by
  set t₀ := postZeroTime hfin
  obtain ⟨p, hp, hx1, hx2⟩ := exists_pos_coords_postZeroTime_add_eq hst hz₀ hy t₀ m
  obtain ⟨hx1_nn, hx2_nn, _⟩ :=
    mem_nonnegCone_recessiveLethalBasis_iff.mp (hst.iterate_mem_nonnegCone hz₀ (t₀ + m))
  have hx2_pos :=
    lt_of_le_of_ne hx2_nn (x2Coord_ne_zero_of_postZeroTime_le hfin (Nat.le_add_right t₀ m)).symm
  rw [hx1] at hx1_nn; rw [hx2] at hx2_pos
  exact ⟨nonneg_of_mul_nonneg_right hx1_nn hp, pos_of_mul_pos_right hx2_pos hp.le⟩

/-- Exact representation of `V^[t₀ + m + 1](z₀)` in terms of `femaleMatVec` for any `z₀ ∈ ℝ₊^3`
with `∀ t, y^{(t)} ≠ 0` and finite `zeroX2Set z₀`. -/
theorem iterate_normalizedOp_postZeroTime_eq
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).nonnegCone)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (m : ℕ) :
    let t₀ := postZeroTime hfin
    let v := femaleMatVec γ₁ γ₂ δ₁ δ₂
      (x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) (x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) m
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t₀ + m + 1] z₀ =
      recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((γ₁ * v.1 + δ₁ * v.2) / (v.1 + v.2))
        ((γ₂ * v.1 + δ₂ * v.2) / (v.1 + v.2))
        (((1 - γ₁ - γ₂) * v.1 + (1 - δ₁ - δ₂) * v.2) / (v.1 + v.2)) := by
  set B := recessiveLethalBasis γ₁ γ₂ δ₁ δ₂; set t₀ := postZeroTime hfin; dsimp only
  have hstep : B.normalizedOp^[t₀ + m + 1] z₀ =
      B.normalizedOp ((gonosomalOp (K := ℝ))^[t₀ + m] z₀) := by
    rcases Nat.eq_zero_or_pos (t₀ + m) with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨h1_nn, h2_nn, hy_nn⟩ :=
        mem_nonnegCone_recessiveLethalBasis_iff.mp (hst.iterate_mem_nonnegCone hz₀ (t₀ + m))
      have hy_pos := lt_of_le_of_ne hy_nn (hy (t₀ + m)).symm
      have hwt_ne : B.weight ((gonosomalOp (K := ℝ))^[t₀ + m] z₀) ≠ 0 := by
        rw [weight_recessiveLethalBasis]; linarith
      rw [Function.iterate_succ_apply', hst.iterate_normalizedOp_eq_of_pos hz₀ hpos hwt_ne,
        B.normalizedOp_smul (inv_ne_zero hwt_ne)]
  obtain ⟨hv1_nn, hv2_pos⟩ := femaleMatVec_nonneg_and_pos hst hz₀ hy hfin m
  obtain ⟨p, hp, hx1, hx2⟩ := exists_pos_coords_postZeroTime_add_eq hst hz₀ hy t₀ m
  have hp_ne : p ≠ 0 := hp.ne'
  set v := femaleMatVec γ₁ γ₂ δ₁ δ₂ (x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀))
    (x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) m
  have hv_ne : v.1 + v.2 ≠ 0 := by dsimp [v] at hv1_nn hv2_pos; linarith
  have hx_sum_ne : x1Coord ((gonosomalOp (K := ℝ))^[t₀ + m] z₀) +
      x2Coord ((gonosomalOp (K := ℝ))^[t₀ + m] z₀) ≠ 0 := by
    rw [hx1, hx2, ← mul_add]; exact mul_ne_zero hp_ne hv_ne
  rw [hstep, normalizedOp_recessiveLethalBasis_eq hx_sum_ne (hy (t₀ + m)),
    recessiveLethalPt_eq_iff, hx1, hx2]
  exact ⟨by field_simp, by field_simp, by field_simp⟩

private lemma tendsto_normalizedOp_of_scaled_matVec
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).nonnegCone)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (off : ℕ) {s : ℕ → ℝ} {A B : ℝ} (hs : ∀ m, s m ≠ 0)
    (ha : Filter.Tendsto (fun m ↦ s m * (femaleMatVec γ₁ γ₂ δ₁ δ₂
      (x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀))
      (x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)) (m + off)).1) Filter.atTop (nhds A))
    (hb : Filter.Tendsto (fun m ↦ s m * (femaleMatVec γ₁ γ₂ δ₁ δ₂
      (x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀))
      (x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)) (m + off)).2) Filter.atTop (nhds B))
    (hAB : A + B ≠ 0) :
    Filter.Tendsto (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t] z₀) Filter.atTop
      (nhds (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((γ₁ * A + δ₁ * B) / (A + B))
        ((γ₂ * A + δ₂ * B) / (A + B))
        (((1 - γ₁ - γ₂) * A + (1 - δ₁ - δ₂) * B) / (A + B)))) := by
  set x₁ := x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  set x₂ := x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  have hrat (c₁ c₂ : ℝ) : Filter.Tendsto (fun m ↦
      (c₁ * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ (m + off)).1 +
       c₂ * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ (m + off)).2) /
      ((femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ (m + off)).1 +
       (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ (m + off)).2))
      Filter.atTop (nhds ((c₁ * A + c₂ * B) / (A + B))) := by
    refine (((ha.const_mul c₁).add (hb.const_mul c₂)).div (ha.add hb) hAB).congr fun m ↦ ?_
    dsimp only [Pi.div_apply]; set v := femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ (m + off)
    rw [show c₁ * (s m * v.1) + c₂ * (s m * v.2) = s m * (c₁ * v.1 + c₂ * v.2) by ring,
      show s m * v.1 + s m * v.2 = s m * (v.1 + v.2) by ring, mul_div_mul_left _ _ (hs m)]
  rw [← Filter.tendsto_add_atTop_iff_nat (postZeroTime hfin + off + 1)]
  simp_rw [show ∀ m, m + (postZeroTime hfin + off + 1) = postZeroTime hfin + (m + off) + 1 by
      intro m; omega,
    iterate_normalizedOp_postZeroTime_eq hst hz₀ hy hfin, tendsto_recessiveLethalAlgebra_iff]
  simp only [x1Coord_recessiveLethalPt, x2Coord_recessiveLethalPt, yCoord_recessiveLethalPt]
  exact ⟨hrat γ₁ δ₁, hrat γ₂ δ₂, hrat (1 - γ₁ - γ₂) (1 - δ₁ - δ₂)⟩

private lemma tendsto_normalizedOp_of_x1_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ 0 δ₂).IsStochastic) {z₀ : RecessiveLethalAlgebra γ₁ γ₂ 0 δ₂}
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ 0 δ₂).nonnegCone)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hfin : (zeroX2Set z₀).Finite)
    (hx1 : x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀) = 0) :
    Filter.Tendsto (fun t ↦ (recessiveLethalBasis γ₁ γ₂ 0 δ₂).normalizedOp^[t] z₀) Filter.atTop
      (nhds (recessiveLethalPt γ₁ γ₂ 0 δ₂ 0 δ₂ (1 - 0 - δ₂))) := by
  have hv1 : ∀ m : ℕ, (femaleMatVec γ₁ γ₂ 0 δ₂
      (x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀))
      (x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)) m).1 = 0 := fun m ↦ by
    induction m with
    | zero => simp [hx1]
    | succ m ih => rw [femaleMatVec_succ, ih]; ring
  rw [← Filter.tendsto_add_atTop_iff_nat (postZeroTime hfin + 1)]
  refine tendsto_const_nhds.congr fun m ↦ ?_
  rw [show m + (postZeroTime hfin + 1) = postZeroTime hfin + m + 1 by omega,
    iterate_normalizedOp_postZeroTime_eq hst hz₀ hy hfin m, hv1 m, recessiveLethalPt_eq_iff]
  have hv2_ne := (femaleMatVec_nonneg_and_pos hst hz₀ hy hfin m).2.ne'
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  exact ⟨by ring, by field_simp, by field_simp⟩

end MatrixReduction

/-! ### 3. Zero-discriminant regime (`γ₁ = δ₂ ∧ γ₂ * δ₁ = 0`) -/

section DiscZero

variable {γ₁ γ₂ δ₁ δ₂ : ℝ} {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}

private lemma tendsto_jordan_scale {r : ℝ} (hr : r ≠ 0) (A B : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) / r ^ m) * (r ^ m * (A + (m + 1 : ℝ) * B)))
      Filter.atTop (nhds B) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A).add
    (tendsto_const_nhds (x := B))
  rw [mul_zero, zero_add] at h
  refine h.congr fun m ↦ ?_
  have hp : r ^ m ≠ 0 := pow_ne_zero m hr; have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- When `γ₁ = δ₂`, `γ₂ * δ₁ = 0`, `∀ t, y^{(t)} ≠ 0`, and `zeroX2Set z₀` is finite on a
stochastic recessive-lethal algebra, `0 < γ₁ < 1`. -/
theorem gamma1_mem_Ioo_of_disc_eq_zero (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (hgd : γ₁ = δ₂) (hprod : γ₂ * δ₁ = 0) :
    0 < γ₁ ∧ γ₁ < 1 := by
  obtain ⟨hγ1_nn, hγ2_nn, hδ1_nn, _, hγ_le, hδ_le⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  have hγ1_ne : γ₁ ≠ 0 := fun h0 ↦ by
    have hδ2_0 : δ₂ = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hγ2_0 | hδ1_0
    · exact hfin.not_infinite ((zeroX2Set_infinite_iff_one_mem_of_gamma2_eq_zero hγ2_0 hy).mpr
        (by simp [mem_zeroX2Set_iff, hγ2_0, hδ2_0]))
    · have hx1_1 : x1Coord ((gonosomalOp (K := ℝ))^[1] z₀) = 0 := by simp [h0, hδ1_0]
      have hx1_2 : x1Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0 := by
        rw [Function.iterate_succ_apply' _ 1, x1Coord_gonosomalOp, h0, hδ1_0]; ring
      have hx2_2 : x2Coord ((gonosomalOp (K := ℝ))^[2] z₀) = 0 := by
        rw [Function.iterate_succ_apply' _ 1, x2Coord_gonosomalOp, hx1_1, hδ2_0]; ring
      exact hy 3 (by rw [Function.iterate_succ_apply' _ 2, yCoord_gonosomalOp, hx1_2, hx2_2]; ring)
  refine ⟨lt_of_le_of_ne hγ1_nn hγ1_ne.symm, lt_of_le_of_ne (by linarith) fun h1 ↦ hy 1 ?_⟩
  simp [h1, show γ₂ = 0 by linarith, show δ₂ = 1 by linarith, show δ₁ = 0 by linarith]

/-- Closed-form Jordan-block iterate `M^{m + 1} (x₁, x₂)` when `γ₁ = δ₂` and `γ₂ * δ₁ = 0`. -/
theorem femaleMatVec_of_disc_eq_zero (hgd : γ₁ = δ₂) (hprod : γ₂ * δ₁ = 0) (x₁ x₂ : ℝ) (m : ℕ) :
    femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ (m + 1) =
      (γ₁ ^ m * (γ₁ * x₁ + (m + 1 : ℝ) * δ₁ * x₂),
       γ₁ ^ m * ((m + 1 : ℝ) * γ₂ * x₁ + γ₁ * x₂)) := by
  subst hgd; induction m with
  | zero => simp
  | succ m ih =>
    rw [femaleMatVec_succ, ih]; push_cast
    exact Prod.ext (by linear_combination (m + 1 : ℝ) * γ₁ ^ m * x₁ * hprod)
      (by linear_combination (m + 1 : ℝ) * γ₁ ^ m * x₂ * hprod)

/-- Diagonal zero-discriminant subcase (`γ₁ = δ₂`, `γ₂ = 0`, `δ₁ = 0`): for `z₀ ∈ S^2`,
`V^[t](z₀)` stabilizes at step `t₀ + 1` and converges to the weighted ratio of `z^{(t₀)}`. -/
theorem tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (hgd : γ₁ = δ₂) (hγ2 : γ₂ = 0) (hδ1 : δ₁ = 0) :
    let t₀ := postZeroTime hfin; let x₁ := x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)
    let x₂ := x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)
    Filter.Tendsto (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t] z₀) Filter.atTop
      (nhds (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (γ₁ * x₁ / (x₁ + x₂)) (δ₂ * x₂ / (x₁ + x₂))
        (((1 - γ₁ - γ₂) * x₁ + (1 - δ₁ - δ₂) * x₂) / (x₁ + x₂)))) := by
  subst hgd; subst hγ2; subst hδ1; dsimp only
  obtain ⟨hγ1_pos, _⟩ := gamma1_mem_Ioo_of_disc_eq_zero hst hy hfin rfl (by ring)
  set x₁ := x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  set x₂ := x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  obtain ⟨hx1_nn, hx2_pos⟩ := femaleMatVec_nonneg_and_pos hst hz₀.1 hy hfin 0
  dsimp only [femaleMatVec_zero] at hx1_nn hx2_pos
  have ha : Filter.Tendsto (fun m ↦ (γ₁ ^ (m + 1))⁻¹ *
      (femaleMatVec γ₁ 0 0 γ₁ x₁ x₂ (m + 1)).1) Filter.atTop (nhds x₁) :=
    tendsto_const_nhds.congr fun m ↦ by
      rw [femaleMatVec_of_disc_eq_zero rfl (by ring) x₁ x₂ m]
      have := pow_ne_zero m hγ1_pos.ne'; have := hγ1_pos.ne'; rw [pow_succ]; field_simp; ring
  have hb : Filter.Tendsto (fun m ↦ (γ₁ ^ (m + 1))⁻¹ *
      (femaleMatVec γ₁ 0 0 γ₁ x₁ x₂ (m + 1)).2) Filter.atTop (nhds x₂) :=
    tendsto_const_nhds.congr fun m ↦ by
      rw [femaleMatVec_of_disc_eq_zero rfl (by ring) x₁ x₂ m]
      have := pow_ne_zero m hγ1_pos.ne'; have := hγ1_pos.ne'; rw [pow_succ]; field_simp; ring
  convert tendsto_normalizedOp_of_scaled_matVec hst hz₀.1 hy hfin 1
    (fun m ↦ inv_ne_zero (pow_ne_zero (m + 1) hγ1_pos.ne')) ha hb (by linarith) using 2
  rw [recessiveLethalPt_eq_iff]; exact ⟨by ring, by ring, by ring⟩

/-- Upper-triangular zero-discriminant subcase (`γ₁ = δ₂`, `γ₂ = 0`, `δ₁ ≠ 0`): for `z₀ ∈ S^2`,
`V^[t](z₀) → (γ₁, 0, 1 - γ₁ - γ₂)`. -/
theorem tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_ne_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (hgd : γ₁ = δ₂) (hγ2 : γ₂ = 0) (hδ1 : δ₁ ≠ 0) :
    Filter.Tendsto (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t] z₀) Filter.atTop
      (nhds (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ γ₁ 0 (1 - γ₁ - γ₂))) := by
  subst hγ2; obtain ⟨hγ1_pos, _⟩ := gamma1_mem_Ioo_of_disc_eq_zero hst hy hfin hgd (by ring)
  set x₁ := x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  set x₂ := x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  obtain ⟨_, hx2_pos⟩ := femaleMatVec_nonneg_and_pos hst hz₀.1 hy hfin 0
  dsimp only [femaleMatVec_zero] at hx2_pos
  have hx2_ne : x₂ ≠ 0 := hx2_pos.ne'; have hdx : δ₁ * x₂ ≠ 0 := mul_ne_zero hδ1 hx2_ne
  have hs_ne : ∀ m : ℕ, 1 / ((m : ℝ) + 1) / γ₁ ^ m ≠ 0 :=
    fun m ↦ div_ne_zero (one_div_ne_zero (by positivity)) (pow_ne_zero m hγ1_pos.ne')
  have ha : Filter.Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) / γ₁ ^ m) *
      (femaleMatVec γ₁ 0 δ₁ δ₂ x₁ x₂ (m + 1)).1) Filter.atTop (nhds (δ₁ * x₂)) :=
    (tendsto_jordan_scale hγ1_pos.ne' (γ₁ * x₁) (δ₁ * x₂)).congr fun m ↦ by
      rw [femaleMatVec_of_disc_eq_zero hgd (by ring) x₁ x₂ m]; ring
  have hb : Filter.Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) / γ₁ ^ m) *
      (femaleMatVec γ₁ 0 δ₁ δ₂ x₁ x₂ (m + 1)).2) Filter.atTop (nhds 0) :=
    (tendsto_jordan_scale hγ1_pos.ne' (γ₁ * x₂) 0).congr fun m ↦ by
      rw [femaleMatVec_of_disc_eq_zero hgd (by ring) x₁ x₂ m]; ring
  convert tendsto_normalizedOp_of_scaled_matVec hst hz₀.1 hy hfin 1 hs_ne ha hb
    (by simpa using hdx) using 2
  rw [recessiveLethalPt_eq_iff, add_zero]; exact ⟨by field_simp; ring, by simp, by field_simp; ring⟩

/-- Lower-triangular zero-discriminant subcase (`γ₁ = δ₂`, `γ₂ ≠ 0`, `δ₁ = 0`): for every
`z₀ ∈ S^2`, `V^[t](z₀) → (0, δ₂, 1 - δ₁ - δ₂)`. -/
theorem tendsto_normalizedOp_of_disc_eq_zero_gamma2_ne_zero_delta1_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (hgd : γ₁ = δ₂) (hγ2 : γ₂ ≠ 0) (hδ1 : δ₁ = 0) :
    Filter.Tendsto (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t] z₀) Filter.atTop
      (nhds (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 δ₂ (1 - δ₁ - δ₂))) := by
  subst hδ1; obtain ⟨hγ1_pos, _⟩ := gamma1_mem_Ioo_of_disc_eq_zero hst hy hfin hgd (by ring)
  set x₁ := x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  set x₂ := x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  obtain ⟨hx1_nn, _⟩ := femaleMatVec_nonneg_and_pos hst hz₀.1 hy hfin 0
  dsimp only [femaleMatVec_zero] at hx1_nn
  rcases eq_or_lt_of_le hx1_nn with hx1_0 | hx1_pos
  · exact tendsto_normalizedOp_of_x1_zero hst hz₀.1 hy hfin hx1_0.symm
  · have hx1_ne : x₁ ≠ 0 := hx1_pos.ne'; have hgx : γ₂ * x₁ ≠ 0 := mul_ne_zero hγ2 hx1_ne
    have hs_ne : ∀ m : ℕ, 1 / ((m : ℝ) + 1) / γ₁ ^ m ≠ 0 :=
      fun m ↦ div_ne_zero (one_div_ne_zero (by positivity)) (pow_ne_zero m hγ1_pos.ne')
    have ha : Filter.Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) / γ₁ ^ m) *
        (femaleMatVec γ₁ γ₂ 0 δ₂ x₁ x₂ (m + 1)).1) Filter.atTop (nhds 0) :=
      (tendsto_jordan_scale hγ1_pos.ne' (γ₁ * x₁) 0).congr fun m ↦ by
        rw [femaleMatVec_of_disc_eq_zero hgd (by ring) x₁ x₂ m]; ring
    have hb : Filter.Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1) / γ₁ ^ m) *
        (femaleMatVec γ₁ γ₂ 0 δ₂ x₁ x₂ (m + 1)).2) Filter.atTop (nhds (γ₂ * x₁)) :=
      (tendsto_jordan_scale hγ1_pos.ne' (γ₁ * x₂) (γ₂ * x₁)).congr fun m ↦ by
        rw [femaleMatVec_of_disc_eq_zero hgd (by ring) x₁ x₂ m]; ring
    convert tendsto_normalizedOp_of_scaled_matVec hst hz₀.1 hy hfin 1 hs_ne ha hb
      (by simpa using hgx) using 2
    rw [recessiveLethalPt_eq_iff, zero_add]
    exact ⟨by simp, by field_simp; ring, by field_simp; ring⟩

end DiscZero

/-! ### 4. Positive-discriminant regime (`γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0`) -/

/-- Characteristic discriminant `Δ = (γ₁ - δ₂)^2 + 4 γ₂ δ₁` of `[[γ₁, δ₁], [γ₂, δ₂]]`. -/
def recessiveLethalDisc (γ₁ γ₂ δ₁ δ₂ : ℝ) : ℝ := (γ₁ - δ₂) ^ 2 + 4 * γ₂ * δ₁
theorem recessiveLethalDisc_def (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    recessiveLethalDisc γ₁ γ₂ δ₁ δ₂ = (γ₁ - δ₂) ^ 2 + 4 * γ₂ * δ₁ := rfl
/-- Smaller eigenvalue `λ₁ = (γ₁ + δ₂ - √Δ) / 2` of `[[γ₁, δ₁], [γ₂, δ₂]]`. -/
noncomputable def recessiveLethalEig1 (γ₁ γ₂ δ₁ δ₂ : ℝ) : ℝ :=
  (γ₁ + δ₂ - Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂)) / 2
theorem recessiveLethalEig1_def (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂ =
      (γ₁ + δ₂ - Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂)) / 2 := rfl
/-- Larger eigenvalue `λ₂ = (γ₁ + δ₂ + √Δ) / 2` of `[[γ₁, δ₁], [γ₂, δ₂]]`. -/
noncomputable def recessiveLethalEig2 (γ₁ γ₂ δ₁ δ₂ : ℝ) : ℝ :=
  (γ₁ + δ₂ + Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂)) / 2
theorem recessiveLethalEig2_def (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂ =
      (γ₁ + δ₂ + Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂)) / 2 := rfl
/-- Eigenvector slope ratio `u(λ) = (γ₂ x₁ + (δ₂ - λ) x₂) / ((γ₁ - λ) x₁ + δ₁ x₂)`. -/
noncomputable def recessiveLethalRatioU (γ₁ γ₂ δ₁ δ₂ x₁ x₂ eig : ℝ) : ℝ :=
  (γ₂ * x₁ + (δ₂ - eig) * x₂) / ((γ₁ - eig) * x₁ + δ₁ * x₂)
theorem recessiveLethalRatioU_def (γ₁ γ₂ δ₁ δ₂ x₁ x₂ eig : ℝ) :
    recessiveLethalRatioU γ₁ γ₂ δ₁ δ₂ x₁ x₂ eig =
      (γ₂ * x₁ + (δ₂ - eig) * x₂) / ((γ₁ - eig) * x₁ + δ₁ * x₂) := rfl
/-- Normalization polynomial `U(u)` for the positive-discriminant limit of `normalizedOp`. -/
def recessiveLethalDenomU (γ₁ γ₂ δ₁ δ₂ u : ℝ) : ℝ :=
  δ₁ * u ^ 2 + ((1 - δ₁ - δ₂) + δ₁ + γ₁) * u + ((1 - γ₁ - γ₂) + γ₁)
theorem recessiveLethalDenomU_def (γ₁ γ₂ δ₁ δ₂ u : ℝ) :
    recessiveLethalDenomU γ₁ γ₂ δ₁ δ₂ u =
      δ₁ * u ^ 2 + ((1 - δ₁ - δ₂) + δ₁ + γ₁) * u + ((1 - γ₁ - γ₂) + γ₁) := rfl

section DiscPos

variable {γ₁ γ₂ δ₁ δ₂ : ℝ} {z₀ : RecessiveLethalAlgebra γ₁ γ₂ δ₁ δ₂}

/-- Under stochasticity, `0 < recessiveLethalDisc γ₁ γ₂ δ₁ δ₂` iff `γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0`. -/
theorem recessiveLethalDisc_pos_iff (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) :
    0 < recessiveLethalDisc γ₁ γ₂ δ₁ δ₂ ↔ γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0 := by
  obtain ⟨_, hγ2_nn, hδ1_nn, _, _, _⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  rw [recessiveLethalDisc_def]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    linarith [show (γ₁ - δ₂) ^ 2 + 4 * γ₂ * δ₁ = 0 by
      rw [sub_eq_zero.mpr hc.1, show 4 * γ₂ * δ₁ = 4 * (γ₂ * δ₁) by ring, hc.2]; ring]
  · rcases h with hne | hne
    · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), mul_nonneg hγ2_nn hδ1_nn]
    · linarith [sq_nonneg (γ₁ - δ₂), lt_of_le_of_ne (mul_nonneg hγ2_nn hδ1_nn) hne.symm]

private lemma eig_relations (hΔ : 0 ≤ recessiveLethalDisc γ₁ γ₂ δ₁ δ₂) :
    recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂ + recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂ = γ₁ + δ₂ ∧
      recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂ - recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂ =
        Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂) ∧
      recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂ * recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂ =
        γ₁ * δ₂ - γ₂ * δ₁ := by
  rw [recessiveLethalEig1_def, recessiveLethalEig2_def]; refine ⟨by ring, by ring, ?_⟩
  linear_combination -((Real.sq_sqrt hΔ).trans (recessiveLethalDisc_def _ _ _ _)) / 4

/-- Under stochasticity and `0 < Δ`, `|λ₁| ≤ |λ₂|`, with `|λ₁| < |λ₂|` iff `0 < γ₁ + δ₂`. -/
theorem abs_recessiveLethalEig1_lt_iff
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hdisc : γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0) :
    |recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂| ≤ |recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂| ∧
      (|recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂| < |recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂| ↔
        0 < γ₁ + δ₂) := by
  obtain ⟨hγ1_nn, _, _, hδ2_nn, _, _⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  have hΔ : 0 < recessiveLethalDisc γ₁ γ₂ δ₁ δ₂ := (recessiveLethalDisc_pos_iff hst).mpr hdisc
  obtain ⟨hsum, hdiff, _⟩ := eig_relations hΔ.le
  have hs_pos : 0 < Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂) := Real.sqrt_pos.mpr hΔ
  set lam₁ := recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂; set lam₂ := recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂
  have hdiff_sq : lam₂ ^ 2 - lam₁ ^ 2 =
      Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂) * (γ₁ + δ₂) := by
    rw [show lam₂ ^ 2 - lam₁ ^ 2 = (lam₂ - lam₁) * (lam₁ + lam₂) by ring, hdiff, hsum]
  have hle_sq : |lam₁| ^ 2 ≤ |lam₂| ^ 2 := by
    rw [sq_abs, sq_abs]; nlinarith [mul_nonneg hs_pos.le (add_nonneg hγ1_nn hδ2_nn)]
  refine ⟨by nlinarith [abs_nonneg lam₁, abs_nonneg lam₂], ⟨fun hlt ↦ ?_, fun hpos ↦ ?_⟩⟩
  · have hlt_sq : lam₁ ^ 2 < lam₂ ^ 2 := by
      rw [← sq_abs lam₁, ← sq_abs lam₂]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide)
    nlinarith
  · have hlt_sq : |lam₁| ^ 2 < |lam₂| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith [mul_pos hs_pos hpos]
    nlinarith [abs_nonneg lam₁, abs_nonneg lam₂]

/-- Spectral radius bound `|λ₁| < 1 ∧ |λ₂| < 1` when `γ₁ < 1`, `δ₂ < 1`, and `y^{(1)} ≠ 0`. -/
theorem abs_recessiveLethalEig_lt_one (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hy1 : yCoord ((gonosomalOp (K := ℝ))^[1] z₀) ≠ 0) (hγ1_lt : γ₁ < 1) (hδ2_lt : δ₂ < 1) :
    |recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂| < 1 ∧ |recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂| < 1 := by
  obtain ⟨_, hγ2_nn, hδ1_nn, _, hγ_le, hδ_le⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  have hnot_both : ¬(γ₁ + γ₂ = 1 ∧ δ₁ + δ₂ = 1) := fun ⟨h1, h2⟩ ↦
    hy1 (by simp [show 1 - γ₁ - γ₂ = 0 by linarith, show 1 - δ₁ - δ₂ = 0 by linarith])
  have hprod_lt : γ₂ * δ₁ < (1 - γ₁) * (1 - δ₂) :=
    lt_of_le_of_ne (mul_le_mul (by linarith) (by linarith) hδ1_nn (by linarith))
      fun heq ↦ hnot_both ⟨by nlinarith, by nlinarith⟩
  have hsqrt_lt : Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂) < 2 - γ₁ - δ₂ :=
    (Real.sqrt_lt' (by linarith)).mpr (by rw [recessiveLethalDisc_def]; nlinarith)
  have hsqrt_nn : 0 ≤ Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂) := Real.sqrt_nonneg _
  rw [recessiveLethalEig1_def, recessiveLethalEig2_def]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Spectral decomposition of `femaleMatVec` when `0 ≤ recessiveLethalDisc γ₁ γ₂ δ₁ δ₂`. -/
theorem femaleMatVec_of_disc_nonneg (hΔ : 0 ≤ recessiveLethalDisc γ₁ γ₂ δ₁ δ₂)
    (x₁ x₂ : ℝ) (m : ℕ) :
    let lam₁ := recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂; let lam₂ := recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂
    let p₁ := ((lam₂ - γ₁) * x₁ - δ₁ * x₂, -γ₂ * x₁ + (lam₂ - δ₂) * x₂)
    let p₂ := ((γ₁ - lam₁) * x₁ + δ₁ * x₂, γ₂ * x₁ + (δ₂ - lam₁) * x₂)
    ((lam₂ - lam₁) * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).1,
     (lam₂ - lam₁) * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).2) =
      (lam₁ ^ m * p₁.1 + lam₂ ^ m * p₂.1, lam₁ ^ m * p₁.2 + lam₂ ^ m * p₂.2) := by
  obtain ⟨hsum, _, hprod⟩ := eig_relations hΔ
  set lam₁ := recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂; set lam₂ := recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂
  set p₁ := ((lam₂ - γ₁) * x₁ - δ₁ * x₂, -γ₂ * x₁ + (lam₂ - δ₂) * x₂)
  set p₂ := ((γ₁ - lam₁) * x₁ + δ₁ * x₂, γ₂ * x₁ + (δ₂ - lam₁) * x₂)
  have hp11 : γ₁ * p₁.1 + δ₁ * p₁.2 = lam₁ * p₁.1 := by
    dsimp [p₁]; linear_combination (γ₁ * x₁ + δ₁ * x₂) * hsum - x₁ * hprod
  have hp21 : γ₁ * p₂.1 + δ₁ * p₂.2 = lam₂ * p₂.1 := by
    dsimp [p₂]; linear_combination -(γ₁ * x₁ + δ₁ * x₂) * hsum + x₁ * hprod
  have hp12 : γ₂ * p₁.1 + δ₂ * p₁.2 = lam₁ * p₁.2 := by
    dsimp [p₁]; linear_combination (γ₂ * x₁ + δ₂ * x₂) * hsum - x₂ * hprod
  have hp22 : γ₂ * p₂.1 + δ₂ * p₂.2 = lam₂ * p₂.2 := by
    dsimp [p₂]; linear_combination -(γ₂ * x₁ + δ₂ * x₂) * hsum + x₂ * hprod
  induction m with
  | zero => dsimp [p₁, p₂]; ext <;> simp <;> ring
  | succ m ih =>
    have ih1 := congrArg Prod.fst ih; have ih2 := congrArg Prod.snd ih
    dsimp only at ih1 ih2 ⊢; rw [femaleMatVec_succ]
    exact Prod.ext (by linear_combination γ₁ * ih1 + δ₁ * ih2 + lam₁ ^ m * hp11 + lam₂ ^ m * hp21)
      (by linear_combination γ₂ * ih1 + δ₂ * ih2 + lam₁ ^ m * hp12 + lam₂ ^ m * hp22)

private lemma tendsto_scaled_femaleMatVec
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic) (hdisc : γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0)
    (hl : |recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂| < |recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂|) (x₁ x₂ : ℝ) :
    let lam₁ := recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂; let lam₂ := recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂
    let s : ℕ → ℝ := fun m ↦ (lam₂ - lam₁) / lam₂ ^ m
    (∀ m, 0 < s m) ∧
      Filter.Tendsto (fun m ↦ s m * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).1) Filter.atTop
        (nhds ((γ₁ - lam₁) * x₁ + δ₁ * x₂)) ∧
      Filter.Tendsto (fun m ↦ s m * (femaleMatVec γ₁ γ₂ δ₁ δ₂ x₁ x₂ m).2) Filter.atTop
        (nhds (γ₂ * x₁ + (δ₂ - lam₁) * x₂)) := by
  have hΔ : 0 < recessiveLethalDisc γ₁ γ₂ δ₁ δ₂ := (recessiveLethalDisc_pos_iff hst).mpr hdisc
  obtain ⟨hsum, hdiff, _⟩ := eig_relations hΔ.le
  set lam₁ := recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂; set lam₂ := recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂
  have hdiff_pos : 0 < lam₂ - lam₁ := hdiff ▸ Real.sqrt_pos.mpr hΔ
  have hlam2_pos : 0 < lam₂ := by linarith [((abs_recessiveLethalEig1_lt_iff hst hdisc).2).mp hl]
  have hq0 : Filter.Tendsto (fun m : ℕ ↦ (lam₁ / lam₂) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_div, abs_of_pos hlam2_pos]
      exact (div_lt_one hlam2_pos).mpr (by rwa [abs_of_pos hlam2_pos] at hl))
  have hlim (f : ℕ → ℝ) (a b : ℝ) (hf : ∀ m, (lam₂ - lam₁) * f m = lam₁ ^ m * a + lam₂ ^ m * b) :
      Filter.Tendsto (fun m ↦ (lam₂ - lam₁) / lam₂ ^ m * f m) Filter.atTop (nhds b) := by
    have h := (hq0.mul_const a).add (tendsto_const_nhds (x := b)); rw [zero_mul, zero_add] at h
    refine h.congr fun m ↦ ?_; have hp : lam₂ ^ m ≠ 0 := pow_ne_zero m hlam2_pos.ne'
    calc (lam₁ / lam₂) ^ m * a + b = (lam₁ ^ m * a + lam₂ ^ m * b) / lam₂ ^ m := by
          rw [div_pow]; field_simp
      _ = (lam₂ - lam₁) / lam₂ ^ m * f m := by rw [← hf m]; ring
  exact ⟨fun m ↦ div_pos hdiff_pos (pow_pos hlam2_pos m),
    hlim _ _ _ fun m ↦ congrArg Prod.fst (femaleMatVec_of_disc_nonneg hΔ.le x₁ x₂ m),
    hlim _ _ _ fun m ↦ congrArg Prod.snd (femaleMatVec_of_disc_nonneg hΔ.le x₁ x₂ m)⟩

/-- Main positive-discriminant limit (`γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0`, `|λ₁| < |λ₂|`, and non-vanishing
`u(λ₁)` denominator `(γ₁ - λ₁) x₁^{(t₀)} + δ₁ x₂^{(t₀)} ≠ 0`): for `z₀ ∈ S^2`, `0 < U(u(λ₁))`
and `V^[t](z₀)` converges to `((γ₁ + δ₁ u)/U, u(γ₁ + δ₁ u)/U, (γ + δ u)/U)` with `u = u(λ₁)`. -/
theorem tendsto_normalizedOp_of_disc_pos (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hfin : (zeroX2Set z₀).Finite)
    (hdisc : γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0)
    (hl : |recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂| < |recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂|)
    (hden : (γ₁ - recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂) *
        x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀) +
      δ₁ * x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀) ≠ 0) :
    let t₀ := postZeroTime hfin; let eig₁ := recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂
    let u := recessiveLethalRatioU γ₁ γ₂ δ₁ δ₂
      (x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) (x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)) eig₁
    let U := recessiveLethalDenomU γ₁ γ₂ δ₁ δ₂ u
    0 < U ∧ Filter.Tendsto (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t] z₀)
      Filter.atTop (nhds (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ ((γ₁ + δ₁ * u) / U)
        (u * (γ₁ + δ₁ * u) / U) (((1 - γ₁ - γ₂) + (1 - δ₁ - δ₂) * u) / U))) := by
  dsimp only
  have hΔ : 0 < recessiveLethalDisc γ₁ γ₂ δ₁ δ₂ := (recessiveLethalDisc_pos_iff hst).mpr hdisc
  obtain ⟨hsum, _, hprod⟩ := eig_relations hΔ.le
  set x₁ := x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  set x₂ := x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  set lam₁ := recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂
  obtain ⟨hs_pos, ha, hb⟩ := tendsto_scaled_femaleMatVec hst hdisc hl x₁ x₂
  set p₂₁ := (γ₁ - lam₁) * x₁ + δ₁ * x₂; set p₂₂ := γ₂ * x₁ + (δ₂ - lam₁) * x₂
  set u := recessiveLethalRatioU γ₁ γ₂ δ₁ δ₂ x₁ x₂ lam₁; have hu_eq : u = p₂₂ / p₂₁ := rfl
  have hp21_pos : 0 < p₂₁ := lt_of_le_of_ne (ge_of_tendsto' ha fun m ↦
    mul_nonneg (hs_pos m).le (femaleMatVec_nonneg_and_pos hst hz₀.1 hy hfin m).1) (Ne.symm hden)
  have hp22_nn : 0 ≤ p₂₂ := ge_of_tendsto' hb fun m ↦
    mul_nonneg (hs_pos m).le (femaleMatVec_nonneg_and_pos hst hz₀.1 hy hfin m).2.le
  have hp21_ne : p₂₁ ≠ 0 := hden
  have hchi : lam₁ ^ 2 - (γ₁ + δ₂) * lam₁ + (γ₁ * δ₂ - γ₂ * δ₁) = 0 := by
    linear_combination lam₁ * hsum - hprod
  have hp2_eig : u * (γ₁ + δ₁ * u) = γ₂ + δ₂ * u := by
    rw [hu_eq]; field_simp; dsimp only [p₂₁, p₂₂]; linear_combination (x₂ * p₂₁ - x₁ * p₂₂) * hchi
  have hU_eq : recessiveLethalDenomU γ₁ γ₂ δ₁ δ₂ u = 1 + u := by
    rw [recessiveLethalDenomU_def]; linear_combination hp2_eig
  have hu_nn : 0 ≤ u := div_nonneg hp22_nn hp21_pos.le
  have hAB_ne : p₂₁ + p₂₂ ≠ 0 := (by linarith : 0 < p₂₁ + p₂₂).ne'
  have h1u_ne : 1 + u ≠ 0 := by linarith
  refine ⟨by linarith, ?_⟩
  convert tendsto_normalizedOp_of_scaled_matVec hst hz₀.1 hy hfin 0 (fun m ↦ (hs_pos m).ne')
    (by simpa using ha) (by simpa using hb) hAB_ne using 2
  rw [recessiveLethalPt_eq_iff, hU_eq, hp2_eig, hu_eq]
  exact ⟨by field_simp, by field_simp, by field_simp⟩

/-- Vertical-axis boundary of the positive-discriminant regime
(`(γ₁ - λ₁) x₁^{(t₀)} + δ₁ x₂^{(t₀)} = 0` under `|λ₁| < |λ₂|`): `δ₁ = 0` and
`V^[t](z₀) → (0, δ₂, 1 - δ₁ - δ₂)`. -/
theorem tendsto_normalizedOp_of_disc_pos_of_denom_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0) (hfin : (zeroX2Set z₀).Finite)
    (hdisc : γ₁ ≠ δ₂ ∨ γ₂ * δ₁ ≠ 0)
    (hl : |recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂| < |recessiveLethalEig2 γ₁ γ₂ δ₁ δ₂|)
    (hden : (γ₁ - recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂) *
        x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀) +
      δ₁ * x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀) = 0) :
    δ₁ = 0 ∧ Filter.Tendsto (fun t ↦ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t] z₀)
      Filter.atTop (nhds (recessiveLethalPt γ₁ γ₂ δ₁ δ₂ 0 δ₂ (1 - δ₁ - δ₂))) := by
  obtain ⟨_, hγ2_nn, hδ1_nn, _, _, _⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  set x₁ := x1Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  set x₂ := x2Coord ((gonosomalOp (K := ℝ))^[postZeroTime hfin] z₀)
  obtain ⟨hx1_nn, hx2_pos⟩ := femaleMatVec_nonneg_and_pos hst hz₀.1 hy hfin 0
  dsimp only [femaleMatVec_zero] at hx1_nn hx2_pos
  have hsqrt_ge : |γ₁ - δ₂| ≤ Real.sqrt (recessiveLethalDisc γ₁ γ₂ δ₁ δ₂) := by
    rw [← Real.sqrt_sq_eq_abs, recessiveLethalDisc_def]
    exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hγ2_nn hδ1_nn])
  have hg_ge : 0 ≤ γ₁ - recessiveLethalEig1 γ₁ γ₂ δ₁ δ₂ := by
    rw [recessiveLethalEig1_def]; linarith [neg_abs_le (γ₁ - δ₂)]
  have hδ1_0 : δ₁ = 0 := (mul_eq_zero.mp (by
    linarith [mul_nonneg hg_ge hx1_nn, mul_nonneg hδ1_nn hx2_pos.le] : δ₁ * x₂ = 0)).resolve_right
    hx2_pos.ne'
  refine ⟨hδ1_0, ?_⟩; subst hδ1_0
  rcases lt_or_gt_of_ne (hdisc.resolve_right (by simp)) with hlt | hgt
  · have hlam1 : recessiveLethalEig1 γ₁ γ₂ 0 δ₂ = γ₁ := by
      rw [recessiveLethalEig1_def, recessiveLethalDisc_def, mul_zero, add_zero,
        Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]; ring
    obtain ⟨hs_pos, ha, hb⟩ := tendsto_scaled_femaleMatVec hst hdisc hl x₁ x₂
    dsimp only at hs_pos ha hb; rw [hden] at ha
    set p₂₂ := γ₂ * x₁ + (δ₂ - recessiveLethalEig1 γ₁ γ₂ 0 δ₂) * x₂
    have hp22_ne : p₂₂ ≠ 0 := (by
      dsimp only [p₂₂]; rw [hlam1]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hγ2_nn hx1_nn) (mul_pos (by linarith) hx2_pos) :
      0 < p₂₂).ne'
    convert tendsto_normalizedOp_of_scaled_matVec hst hz₀.1 hy hfin 0 (fun m ↦ (hs_pos m).ne')
      (by simpa using ha) (by simpa using hb) (by simpa using hp22_ne) using 2
    rw [recessiveLethalPt_eq_iff, zero_add]
    exact ⟨by simp, by field_simp; ring, by field_simp; ring⟩
  · have hlam1 : recessiveLethalEig1 γ₁ γ₂ 0 δ₂ = δ₂ := by
      rw [recessiveLethalEig1_def, recessiveLethalDisc_def, mul_zero, add_zero,
        Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]; ring
    rw [hlam1, zero_mul, add_zero] at hden
    exact tendsto_normalizedOp_of_x1_zero hst hz₀.1 hy hfin
      ((mul_eq_zero.mp hden).resolve_left (by linarith))

/-- Boundary `|λ₁| = |λ₂|` (`γ₁ = 0 ∧ δ₂ = 0`, `γ₂ * δ₁ ≠ 0`): for `z₀ ∈ S^2`, `V` enters a
two-step cycle from step `t₀ + 1` onward. -/
theorem iterate_normalizedOp_of_gamma1_eq_zero_of_delta2_eq_zero
    (hst : (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).IsStochastic)
    (hz₀ : z₀ ∈ (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).simplex)
    (hy : ∀ t : ℕ, yCoord ((gonosomalOp (K := ℝ))^[t] z₀) ≠ 0)
    (hfin : (zeroX2Set z₀).Finite) (hγ1 : γ₁ = 0) (hδ2 : δ₂ = 0) (hprod : γ₂ * δ₁ ≠ 0) (k : ℕ) :
    let t₀ := postZeroTime hfin; let x₁ := x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)
    let x₂ := x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)
    (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t₀ + 2 * k + 1] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ * x₂ / (x₁ + x₂)) (γ₂ * x₁ / (x₁ + x₂))
          (((1 - γ₁ - γ₂) * x₁ + (1 - δ₁ - δ₂) * x₂) / (x₁ + x₂)) ∧
      (recessiveLethalBasis γ₁ γ₂ δ₁ δ₂).normalizedOp^[t₀ + 2 * k + 2] z₀ =
        recessiveLethalPt γ₁ γ₂ δ₁ δ₂ (δ₁ * γ₂ * x₁ / (δ₁ * x₂ + γ₂ * x₁))
          (γ₂ * δ₁ * x₂ / (δ₁ * x₂ + γ₂ * x₁))
          (((1 - γ₁ - γ₂) * δ₁ * x₂ + (1 - δ₁ - δ₂) * γ₂ * x₁) / (δ₁ * x₂ + γ₂ * x₁)) := by
  subst hγ1; subst hδ2; dsimp only
  obtain ⟨_, hγ2_nn, hδ1_nn, _, _, _⟩ := isStochastic_recessiveLethalBasis_iff.mp hst
  have hδ1_pos : 0 < δ₁ := lt_of_le_of_ne hδ1_nn (right_ne_zero_of_mul hprod).symm
  set t₀ := postZeroTime hfin; set x₁ := x1Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)
  set x₂ := x2Coord ((gonosomalOp (K := ℝ))^[t₀] z₀)
  obtain ⟨hx1_nn, hx2_pos⟩ := femaleMatVec_nonneg_and_pos hst hz₀.1 hy hfin 0
  dsimp only [femaleMatVec_zero] at hx1_nn hx2_pos
  have hv : ∀ j : ℕ,
      femaleMatVec 0 γ₂ δ₁ 0 x₁ x₂ (2 * j) = ((γ₂ * δ₁) ^ j * x₁, (γ₂ * δ₁) ^ j * x₂) ∧
      femaleMatVec 0 γ₂ δ₁ 0 x₁ x₂ (2 * j + 1) =
        ((γ₂ * δ₁) ^ j * (δ₁ * x₂), (γ₂ * δ₁) ^ j * (γ₂ * x₁)) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hev : femaleMatVec 0 γ₂ δ₁ 0 x₁ x₂ (2 * (j + 1)) =
          ((γ₂ * δ₁) ^ (j + 1) * x₁, (γ₂ * δ₁) ^ (j + 1) * x₂) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, femaleMatVec_succ, ih.2]
        ext <;> simp [pow_succ] <;> ring
      exact ⟨hev, by rw [femaleMatVec_succ, hev]; ext <;> simp <;> ring⟩
  have hp_ne : (γ₂ * δ₁) ^ k ≠ 0 := pow_ne_zero k hprod; have hsum1_ne : x₁ + x₂ ≠ 0 := by linarith
  have hsum2_ne : δ₁ * x₂ + γ₂ * x₁ ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos hδ1_pos hx2_pos) (mul_nonneg hγ2_nn hx1_nn)).ne'
  have hd1 : (γ₂ * δ₁) ^ k * x₁ + (γ₂ * δ₁) ^ k * x₂ ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero hp_ne hsum1_ne
  have hd2 : (γ₂ * δ₁) ^ k * (δ₁ * x₂) + (γ₂ * δ₁) ^ k * (γ₂ * x₁) ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero hp_ne hsum2_ne
  refine ⟨?_, ?_⟩
  · rw [iterate_normalizedOp_postZeroTime_eq hst hz₀.1 hy hfin (2 * k), (hv k).1,
      recessiveLethalPt_eq_iff]
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp⟩
  · rw [show t₀ + 2 * k + 2 = t₀ + (2 * k + 1) + 1 by omega,
      iterate_normalizedOp_postZeroTime_eq hst hz₀.1 hy hfin (2 * k + 1), (hv k).2,
      recessiveLethalPt_eq_iff]
    exact ⟨by field_simp; ring, by field_simp; ring, by field_simp⟩

end DiscPos

end Papers.arxiv_2304_01540

end
