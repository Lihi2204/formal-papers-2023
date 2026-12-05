module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.DiagonalOperators
public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Data.Nat.Nth

/-!
# Pilot Sample Cones and Weighted Sequence Spaces (`sec:cone_simple`)

Formalization of Section 4.3.1 (`sec:cone_simple`, `L1351-1421`) from David Krieg and Peter
Kritzer, *Homogeneous algorithms and solvable problems on cones* (`arXiv:2311.15767`):

1. **Sequence norms and Hölder inequality**: `seqEnorm`, `seqEnorm_holder`, and `tailNorm` for
   exponents `1 ≤ τ ≤ ρ ≤ ∞` and `1 / ρ + 1 / ρ' = 1 / τ`.
2. **Pilot sample cone setting (`L1353-1421`)**: `PilotSampleData`, upper complexity bound
   `PilotSampleData.infoComp_le_of_tailNorm_le`, lower bound `PilotSampleData.tailNorm_le_of_alg`
   for arbitrary adaptive algorithms querying coordinate functionals, exact complexity formula
   `eq_comp_Hick_et_al` (`eq:comp_Hick_et_al`), uniform solvability
   `PilotSampleData.isUniformlySolvable_of_tendsto_tailNorm`, and the pilot-sample adaptive cost
   bound `PilotSampleData.adaptive_cost_bound` (`L1393-1400`) via `varAlg_of_explicit_hom_algs`.
3. **Concrete `WeightedSeqSpace` instantiation (`L1355-1406`)**: `WeightedSeqSpace`
   instantiated via `SequenceSpace.WeightedLp` with inverse weights `(weights k)⁻¹`,
   unconditional Schauder basis `WeightedSeqSpace.basis`, bounded diagonal inclusion
   `WeightedSeqSpace.inclusionCLM`, and `WeightedSeqSpace.pilotSampleData`.

## Main declarations

* `Papers.«arxiv-2311.15767».seqEnorm`,
  `Papers.«arxiv-2311.15767».seqEnorm_holder`,
  `Papers.«arxiv-2311.15767».tailNorm`.
* `Papers.«arxiv-2311.15767».PilotSampleData`,
  `Papers.«arxiv-2311.15767».eq_comp_Hick_et_al`,
  `Papers.«arxiv-2311.15767».PilotSampleData.isUniformlySolvable_of_tendsto_tailNorm`,
  `Papers.«arxiv-2311.15767».PilotSampleData.adaptive_cost_bound`.
* `Papers.«arxiv-2311.15767».WeightedSeqSpace`,
  `Papers.«arxiv-2311.15767».WeightedSeqSpace.basis`,
  `Papers.«arxiv-2311.15767».WeightedSeqSpace.inclusionCLM`,
  `Papers.«arxiv-2311.15767».WeightedSeqSpace.pilotSampleData`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 4.3.1 (`L1351-1421`): `PilotSampleData`, `eq_comp_Hick_et_al`,
    `PilotSampleData.adaptive_cost_bound`, and `WeightedSeqSpace`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open scoped ENNReal Topology

/-! ### 1. Sequence Norms, Hölder Inequality, and Tail Norms -/

section SequenceNorms

/-- Extended `ℓ^p` sequence norm `‖x‖_p` in `ℝ≥0∞` for `x : ℕ → ℝ≥0∞`. -/
def seqEnorm (p : ℝ≥0∞) (x : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then ⨆ k : ℕ, x k else (∑' k : ℕ, x k ^ p.toReal) ^ (1 / p.toReal)

theorem seqEnorm_def (p : ℝ≥0∞) (x : ℕ → ℝ≥0∞) :
    seqEnorm p x = if p = ∞ then ⨆ k : ℕ, x k else (∑' k : ℕ, x k ^ p.toReal) ^ (1 / p.toReal) := by
  dsimp only [seqEnorm]

@[simp]
theorem seqEnorm_top (x : ℕ → ℝ≥0∞) : seqEnorm ∞ x = ⨆ k : ℕ, x k := by
  rw [seqEnorm_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem seqEnorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ∞) (x : ℕ → ℝ≥0∞) :
    seqEnorm p x = (∑' k : ℕ, x k ^ p.toReal) ^ (1 / p.toReal) := by
  rw [seqEnorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

theorem seqEnorm_mono {p : ℝ≥0∞} (hp : 0 < p) {x y : ℕ → ℝ≥0∞} (h : ∀ k, x k ≤ y k) :
    seqEnorm p x ≤ seqEnorm p y := by
  by_cases hp_top : p = ∞
  · subst hp_top
    simp only [seqEnorm_top]
    exact iSup_mono h
  · simp only [seqEnorm_of_ne_top hp_top]
    have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ ?_) (by positivity)
    exact ENNReal.rpow_le_rpow (h k) hp_real.le

theorem seqEnorm_const_mul {p : ℝ≥0∞} (hp : 0 < p) (c : ℝ≥0∞) (x : ℕ → ℝ≥0∞) :
    seqEnorm p (fun k ↦ c * x k) = c * seqEnorm p x := by
  by_cases hp_top : p = ∞
  · subst hp_top
    simp only [seqEnorm_top, ENNReal.mul_iSup]
  · simp only [seqEnorm_of_ne_top hp_top]
    have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hmul : (fun k : ℕ ↦ (c * x k) ^ p.toReal) =
        fun k : ℕ ↦ c ^ p.toReal * x k ^ p.toReal :=
      funext fun k ↦ ENNReal.mul_rpow_of_nonneg c (x k) hp_real.le
    rw [hmul, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_real.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_real.ne', ENNReal.rpow_one]

@[simp]
theorem seqEnorm_single {p : ℝ≥0∞} (hp : 0 < p) (k₀ : ℕ) (a : ℝ≥0∞) :
    seqEnorm p (fun k ↦ if k = k₀ then a else 0) = a := by
  by_cases hp_top : p = ∞
  · subst hp_top
    simp only [seqEnorm_top]
    refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le k₀ (by simp))
    split_ifs <;> simp
  · simp only [seqEnorm_of_ne_top hp_top]
    have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hterm : (fun k : ℕ ↦ (if k = k₀ then a else 0) ^ p.toReal) =
        fun k : ℕ ↦ if k = k₀ then a ^ p.toReal else 0 := by
      ext k; split_ifs with h
      · rfl
      · simp [ENNReal.zero_rpow_of_pos hp_real]
    rw [hterm, tsum_ite_eq, ← ENNReal.rpow_mul, mul_one_div_cancel hp_real.ne', ENNReal.rpow_one]

/-- Generalized Hölder inequality on `ℝ≥0∞` sequences for `1 ≤ τ ≤ ρ ≤ ∞` and
`ENNReal.HolderTriple ρ ρ' τ`. -/
theorem seqEnorm_holder {ρ ρ' τ : ℝ≥0∞} (hτ : 1 ≤ τ) (hτρ : τ ≤ ρ)
    [htr : ENNReal.HolderTriple ρ ρ' τ] (a b : ℕ → ℝ≥0∞) :
    seqEnorm τ (fun k ↦ a k * b k) ≤ seqEnorm ρ a * seqEnorm ρ' b := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hρ_pos : 0 < ρ := hτ_pos.trans_le hτρ
  have hρ'_pos : 0 < ρ' := by
    by_contra h0
    have h0' : ρ' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hinv := htr.inv_add_inv_eq_inv
    rw [h0', ENNReal.inv_zero, add_top] at hinv
    exact hτ_pos.ne' (ENNReal.inv_eq_top.mp hinv.symm)
  rcases eq_or_ne τ ∞ with rfl | hτ_top
  · have hρ_top : ρ = ∞ := top_unique hτρ
    subst hρ_top
    have hinv := htr.inv_add_inv_eq_inv
    simp only [ENNReal.inv_top, zero_add] at hinv
    have hρ'_top : ρ' = ∞ := ENNReal.inv_eq_zero.mp hinv
    subst hρ'_top
    simp only [seqEnorm_top]
    exact iSup_le fun k ↦ mul_le_mul' (le_iSup a k) (le_iSup b k)
  · rcases eq_or_ne ρ ∞ with rfl | hρ_top
    · have hinv := htr.inv_add_inv_eq_inv
      rw [ENNReal.inv_top, zero_add] at hinv
      have hρ'_eq : ρ' = τ := inv_inj.mp hinv
      subst ρ'
      calc seqEnorm τ (fun k ↦ a k * b k)
          ≤ seqEnorm τ (fun k ↦ (⨆ j, a j) * b k) :=
            seqEnorm_mono hτ_pos fun k ↦ mul_le_mul_of_nonneg_right (le_iSup a k) zero_le
        _ = seqEnorm ∞ a * seqEnorm τ b := by
            rw [seqEnorm_const_mul hτ_pos, seqEnorm_top]
    · rcases eq_or_ne ρ' ∞ with rfl | hρ'_top
      · have hinv := htr.inv_add_inv_eq_inv
        rw [ENNReal.inv_top, add_zero] at hinv
        have hρ_eq : ρ = τ := inv_inj.mp hinv
        subst ρ
        calc seqEnorm τ (fun k ↦ a k * b k)
            ≤ seqEnorm τ (fun k ↦ a k * ⨆ j, b j) :=
              seqEnorm_mono hτ_pos fun k ↦ mul_le_mul_of_nonneg_left (le_iSup b k) zero_le
          _ = seqEnorm τ a * seqEnorm ∞ b := by
              simp_rw [mul_comm (a _) (⨆ j, b j)]
              rw [seqEnorm_const_mul hτ_pos, mul_comm, seqEnorm_top]
      · have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_top
        have hρr : 0 < ρ.toReal := ENNReal.toReal_pos hρ_pos.ne' hρ_top
        have hρ'r : 0 < ρ'.toReal := ENNReal.toReal_pos hρ'_pos.ne' hρ'_top
        have hinv_real : (ρ.toReal)⁻¹ + (ρ'.toReal)⁻¹ = (τ.toReal)⁻¹ := by
          have hinv := htr.inv_add_inv_eq_inv
          have h1 : (ρ⁻¹).toReal + (ρ'⁻¹).toReal = (τ⁻¹).toReal := by
            rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hρ_pos.ne')
              (ENNReal.inv_ne_top.mpr hρ'_pos.ne'), hinv]
          simpa [ENNReal.toReal_inv] using h1
        let htriple : Real.HolderTriple ρ.toReal ρ'.toReal τ.toReal :=
          ⟨hinv_real, hρr, hρ'r⟩
        let hpq : (ρ.toReal / τ.toReal).HolderConjugate (ρ'.toReal / τ.toReal) :=
          htriple.holderConjugate_div_div
        have hsum_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, (a k * b k) ^ τ.toReal ≤
            (∑' k, a k ^ ρ.toReal) ^ (τ.toReal / ρ.toReal) *
              (∑' k, b k ^ ρ'.toReal) ^ (τ.toReal / ρ'.toReal) := by
          intro M
          have hh := ENNReal.inner_le_Lp_mul_Lq (Finset.range M)
            (fun k ↦ a k ^ τ.toReal) (fun k ↦ b k ^ τ.toReal) hpq
          have hL : ∑ k ∈ Finset.range M, a k ^ τ.toReal * b k ^ τ.toReal =
              ∑ k ∈ Finset.range M, (a k * b k) ^ τ.toReal :=
            Finset.sum_congr rfl fun k _ ↦ (ENNReal.mul_rpow_of_nonneg (a k) (b k) hτr.le).symm
          have hA : (∑ k ∈ Finset.range M, (a k ^ τ.toReal) ^ (ρ.toReal / τ.toReal)) ^
              (1 / (ρ.toReal / τ.toReal)) ≤ (∑' k, a k ^ ρ.toReal) ^ (τ.toReal / ρ.toReal) := by
            have hpow : ∀ k, (a k ^ τ.toReal) ^ (ρ.toReal / τ.toReal) = a k ^ ρ.toReal := by
              intro k; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hτr.ne']
            simp_rw [hpow, one_div_div]
            exact ENNReal.rpow_le_rpow
              (sum_le_tsum (Finset.range M)) (by positivity)
          have hB : (∑ k ∈ Finset.range M, (b k ^ τ.toReal) ^ (ρ'.toReal / τ.toReal)) ^
              (1 / (ρ'.toReal / τ.toReal)) ≤ (∑' k, b k ^ ρ'.toReal) ^ (τ.toReal / ρ'.toReal) := by
            have hpow : ∀ k, (b k ^ τ.toReal) ^ (ρ'.toReal / τ.toReal) = b k ^ ρ'.toReal := by
              intro k; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hτr.ne']
            simp_rw [hpow, one_div_div]
            exact ENNReal.rpow_le_rpow
              (sum_le_tsum (Finset.range M)) (by positivity)
          rw [← hL]
          exact hh.trans (mul_le_mul' hA hB)
        have htsum : ∑' k : ℕ, (a k * b k) ^ τ.toReal ≤
            (∑' k, a k ^ ρ.toReal) ^ (τ.toReal / ρ.toReal) *
              (∑' k, b k ^ ρ'.toReal) ^ (τ.toReal / ρ'.toReal) := by
          rw [ENNReal.tsum_eq_iSup_nat]
          exact iSup_le hsum_le
        simp only [seqEnorm_of_ne_top hτ_top, seqEnorm_of_ne_top hρ_top,
          seqEnorm_of_ne_top hρ'_top]
        calc (∑' k : ℕ, (a k * b k) ^ τ.toReal) ^ (1 / τ.toReal)
            ≤ ((∑' k, a k ^ ρ.toReal) ^ (τ.toReal / ρ.toReal) *
                (∑' k, b k ^ ρ'.toReal) ^ (τ.toReal / ρ'.toReal)) ^ (1 / τ.toReal) :=
              ENNReal.rpow_le_rpow htsum (by positivity)
          _ = (∑' k, a k ^ ρ.toReal) ^ (1 / ρ.toReal) *
                (∑' k, b k ^ ρ'.toReal) ^ (1 / ρ'.toReal) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul]
              congr 2 <;> field_simp [hτr.ne', hρr.ne', hρ'r.ne']

/-- Tail `ℓ_{p}` norm `‖(weights k)_{k ≥ n}‖_p` in `ℝ≥0∞` (`L1405`). -/
def tailNorm (p : ℝ≥0∞) (weights : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  seqEnorm p (fun k ↦ ENNReal.ofReal |weights (n + k)|)

theorem tailNorm_def (p : ℝ≥0∞) (weights : ℕ → ℝ) (n : ℕ) :
    tailNorm p weights n = seqEnorm p (fun k ↦ ENNReal.ofReal |weights (n + k)|) := by
  dsimp only [tailNorm]

theorem tailNorm_antitone {p : ℝ≥0∞} (hp : 0 < p) {weights : ℕ → ℝ}
    (hw_nonneg : ∀ k, 0 ≤ weights k) (hw_anti : Antitone weights) :
    Antitone (tailNorm p weights) := by
  intro m n hmn
  refine seqEnorm_mono hp fun k ↦ ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (hw_nonneg _), abs_of_nonneg (hw_nonneg _)]
  exact hw_anti (Nat.add_le_add_right hmn k)

theorem tailNorm_top {weights : ℕ → ℝ} (hw_nonneg : ∀ k, 0 ≤ weights k)
    (hw_anti : Antitone weights) (n : ℕ) :
    tailNorm ∞ weights n = ENNReal.ofReal (weights n) := by
  simp only [tailNorm_def, seqEnorm_top]
  refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [abs_of_nonneg (hw_nonneg _)]
    exact hw_anti (Nat.le_add_right n k)
  · refine le_iSup_of_le 0 ?_
    rw [add_zero, abs_of_nonneg (hw_nonneg _)]

theorem tailNorm_pos {p : ℝ≥0∞} (hp : 0 < p) {weights : ℕ → ℝ}
    (hw_pos : ∀ k, 0 < weights k) (n : ℕ) :
    0 < tailNorm p weights n := by
  have hw0 : 0 < ENNReal.ofReal |weights (n + 0)| :=
    ENNReal.ofReal_pos.mpr (abs_pos.mpr (hw_pos _).ne')
  have hsingle : ENNReal.ofReal |weights (n + 0)| ≤ tailNorm p weights n := by
    calc ENNReal.ofReal |weights (n + 0)|
        = seqEnorm p (fun k ↦ if k = 0 then ENNReal.ofReal |weights (n + 0)| else 0) :=
          (seqEnorm_single hp 0 _).symm
      _ ≤ tailNorm p weights n := seqEnorm_mono hp fun k ↦ by split_ifs with h <;> simp [h]
  exact hw0.trans_le hsingle

end SequenceNorms

/-! ### 2. Pilot Sample Cones (`sec:cone_simple`, `L1351-1421`) -/

section PilotSampleCones

/-- Setting of Section 4.3.1 (`L1353-1365`): diagonal operator `S : ℱ →L[𝕂] 𝒢` on `ℕ`-indexed
unconditional Schauder bases `u, v` with positive nonincreasing weights `λ`, exponents
`1 ≤ τ ≤ ρ ≤ ∞`, `1 / ρ + 1 / ρ' = 1 / τ`, `‖f‖_ℱ = ‖(u.coord k f / λ k)‖_ρ`, and
`‖g‖_𝒢 = ‖(v.coord k g)‖_τ`. -/
structure PilotSampleData (𝕂 : Type*) [RCLike 𝕂] {ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    extends DiagonalOperatorData 𝕂 (I := ℕ) (ℱ := ℱ) (𝒢 := 𝒢) where
  /-- Positive nonincreasing sequence of weights `λ_k`. -/
  weights : ℕ → ℝ
  /-- Positivity of weights `λ_k > 0`. -/
  weights_pos : ∀ k : ℕ, 0 < weights k
  /-- Monotone decreasing ordering `λ_0 ≥ λ_1 ≥ ...`. -/
  weights_antitone : Antitone weights
  /-- Domain sequence exponent `ρ ∈ [1, ∞]`. -/
  ρ : ℝ≥0∞
  /-- Target sequence exponent `τ ∈ [1, ρ]`. -/
  τ : ℝ≥0∞
  /-- Tail exponent `ρ'` satisfying `1 / ρ + 1 / ρ' = 1 / τ`. -/
  ρ' : ℝ≥0∞
  /-- `1 ≤ τ`. -/
  one_le_τ : 1 ≤ τ
  /-- `τ ≤ ρ`. -/
  τ_le_ρ : τ ≤ ρ
  /-- Hölder triple relation `1 / ρ + 1 / ρ' = 1 / τ`. -/
  holderTriple : ENNReal.HolderTriple ρ ρ' τ
  /-- Domain norm identity `‖f‖_ℱ = ‖(u.coord k f / λ k)_k‖_ρ`. -/
  norm_domain_eq : ∀ f : ℱ, (‖f‖₊ : ℝ≥0∞) =
    seqEnorm ρ (fun k ↦ (‖u.coord k f‖₊ : ℝ≥0∞) / ENNReal.ofReal (weights k))
  /-- Target norm identity `‖g‖_𝒢 = ‖(v.coord k g)_k‖_τ`. -/
  norm_target_eq : ∀ g : 𝒢, (‖g‖₊ : ℝ≥0∞) = seqEnorm τ (fun k ↦ (‖v.coord k g‖₊ : ℝ≥0∞))

private lemma coord_basis_eq_ite {𝕂 ℱ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis ℕ 𝕂 ℱ) (i j : ℕ) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  rw [b.ortho]
  simp [Pi.single, Function.update]

namespace PilotSampleData

variable {𝕂 : Type*} [RCLike 𝕂] {ℱ 𝒢 : Type*}
variable [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
variable [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
variable (p : PilotSampleData 𝕂 (ℱ := ℱ) (𝒢 := 𝒢))

private lemma one_le_ρ' : 1 ≤ p.ρ' := by
  rcases eq_or_ne p.τ ∞ with hτ_top | hτ_top
  · have hinv := p.holderTriple.inv_add_inv_eq_inv
    rw [hτ_top, ENNReal.inv_top] at hinv
    have h0 : p.ρ'⁻¹ = 0 := (add_eq_zero.mp hinv).2
    rw [ENNReal.inv_eq_zero.mp h0]
    exact le_top
  · have hinv_le : p.ρ'⁻¹ ≤ 1 := by
      have hinv := p.holderTriple.inv_add_inv_eq_inv
      have h1 : p.ρ'⁻¹ ≤ p.τ⁻¹ := hinv ▸ le_add_self
      exact h1.trans (ENNReal.inv_le_one.mpr p.one_le_τ)
    exact ENNReal.inv_le_one.mp hinv_le

/-- Upper bound on `infoComp δ S B_ℱ Λ` whenever `Λ` contains all coordinate functionals
`u.coord k` (`L1403-1406`). -/
theorem infoComp_le_of_tailNorm_le {Λ : Set (ℱ → 𝕂)}
    (hΛ_sub : Set.range (fun k : ℕ ↦ (p.u.coord k : ℱ → 𝕂)) ⊆ Λ) (δ : ℝ) :
    infoComp δ p.S (Metric.closedBall (0 : ℱ) 1) Λ ≤
      ⨅ (n : ℕ) (_ : tailNorm p.ρ' p.weights n ≤ ENNReal.ofReal δ), (n : ℕ∞) := by
  refine le_iInf₂ fun n hn ↦ ?_
  let N_n : InfoMapping n 𝕂 ℱ Λ :=
    InfoMapping.nonAdaptive (fun j : Fin n ↦ (p.u.coord j.1 : ℱ → 𝕂))
      (fun j ↦ hΛ_sub ⟨j.1, rfl⟩)
  let A_n : Alg n 𝕂 ℱ 𝒢 Λ :=
    Alg.mk N_n (fun y ↦ ∑ j : Fin n, y j • p.v j.1)
  refine infoComp_le_coe_of_exists ⟨A_n, ?_⟩
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hAe : A_n.eval f = ∑ k ∈ Finset.range n, p.u.coord k f • p.v k := by
    simp only [A_n, N_n, Alg.eval_apply, InfoMapping.nonAdaptive_eval]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ p.u.coord k f • p.v k) n]
  have hcoord_diff : ∀ j : ℕ, p.v.coord j (p.S f - A_n.eval f) =
      if j < n then 0 else p.u.coord j f := by
    intro j
    rw [map_sub, p.coord_map_eq, hAe, map_sum]
    simp only [map_smul, smul_eq_mul, coord_basis_eq_ite]
    split_ifs with hj
    · rw [Finset.sum_eq_single j
        (fun x _ hx ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx, mul_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr hj) h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, sub_self]
    · rw [Finset.sum_eq_zero fun x hx ↦ by
        rw [ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hj (Finset.mem_range.mp hx))),
          mul_zero],
        sub_zero]
  have hnorm_diff : (‖p.S f - A_n.eval f‖₊ : ℝ≥0∞) =
      seqEnorm p.τ (fun k ↦ (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞)) := by
    rw [p.norm_target_eq]
    have hfun : (fun j ↦ (‖p.v.coord j (p.S f - A_n.eval f)‖₊ : ℝ≥0∞)) =
        fun j ↦ if j < n then 0 else (‖p.u.coord j f‖₊ : ℝ≥0∞) := by
      ext j
      rw [hcoord_diff j]
      split_ifs <;> simp
    rw [hfun]
    rcases eq_or_ne p.τ ∞ with hτ_top | hτ_top
    · rw [hτ_top, seqEnorm_top, seqEnorm_top]
      refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun k ↦ ?_)
      · by_cases hj : j < n
        · simp [hj]
        · obtain ⟨k, rfl⟩ : ∃ k, j = n + k := ⟨j - n, by omega⟩
          rw [ite_eq_right_iff.mpr (by omega)]
          exact le_iSup (fun k ↦ (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞)) k
      · exact le_iSup_of_le (n + k) (by rw [ite_eq_right_iff.mpr (by omega)])
    · rw [seqEnorm_of_ne_top hτ_top, seqEnorm_of_ne_top hτ_top]
      have hτ_pos : 0 < p.τ.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le p.one_le_τ).ne' hτ_top
      have htsum : (∑' j : ℕ, (if j < n then (0 : ℝ≥0∞) else (‖p.u.coord j f‖₊ : ℝ≥0∞)) ^
            p.τ.toReal) =
          ∑' k : ℕ, (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞) ^ p.τ.toReal := by
        let g : ℕ → ℝ≥0∞ := fun j ↦
          (if j < n then (0 : ℝ≥0∞) else (‖p.u.coord j f‖₊ : ℝ≥0∞)) ^ p.τ.toReal
        have hhead : ∀ j < n, g j = 0 := fun j hj ↦ by
          simp [g, hj, ENNReal.zero_rpow_of_pos hτ_pos]
        have htail : ∀ k : ℕ, g (n + k) = (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞) ^ p.τ.toReal :=
          fun k ↦ by simp [g, show ¬(n + k < n) by omega]
        simp_rw [← htail]
        change ∑' j : ℕ, g j = ∑' k : ℕ, g (n + k)
        rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
        refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun M ↦ ?_)
        · have h1 : ∑ j ∈ Finset.range N, g j ≤ ∑ j ∈ Finset.range (n + N), g j :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N n))
          have h2 : ∑ j ∈ Finset.range (n + N), g j = ∑ k ∈ Finset.range N, g (n + k) := by
            rw [Finset.sum_range_add,
              Finset.sum_eq_zero fun j hj ↦ hhead j (Finset.mem_range.mp hj), zero_add]
          exact (h1.trans_eq h2).trans (le_iSup (fun M ↦ ∑ k ∈ Finset.range M, g (n + k)) N)
        · have h2 : ∑ k ∈ Finset.range M, g (n + k) = ∑ j ∈ Finset.range (n + M), g j := by
            rw [Finset.sum_range_add,
              Finset.sum_eq_zero fun j hj ↦ hhead j (Finset.mem_range.mp hj), zero_add]
          exact h2 ▸ le_iSup (fun N ↦ ∑ j ∈ Finset.range N, g j) (n + M)
      rw [htsum]
  have hf1 : (‖f‖₊ : ℝ≥0∞) ≤ 1 := by
    simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] using
      ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp hf)
  have hprod : (fun k : ℕ ↦ (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞)) =
      fun k : ℕ ↦
        ((‖p.u.coord (n + k) f‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights (n + k))) *
          ENNReal.ofReal |p.weights (n + k)| := by
    ext k
    rw [abs_of_pos (p.weights_pos (n + k)), ENNReal.div_mul_cancel]
    · exact (ENNReal.ofReal_pos.mpr (p.weights_pos (n + k))).ne'
    · exact ENNReal.ofReal_ne_top
  have : ENNReal.HolderTriple p.ρ p.ρ' p.τ := p.holderTriple
  have ha_le : seqEnorm p.ρ
      (fun k ↦ (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights (n + k))) ≤
      (‖f‖₊ : ℝ≥0∞) := by
    rw [p.norm_domain_eq f]
    rcases eq_or_ne p.ρ ∞ with hρ_top | hρ_top
    · rw [hρ_top, seqEnorm_top, seqEnorm_top]
      exact iSup_le fun k ↦ le_iSup
        (fun j ↦ (‖p.u.coord j f‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights j)) (n + k)
    · rw [seqEnorm_of_ne_top hρ_top, seqEnorm_of_ne_top hρ_top]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      let g : ℕ → ℝ≥0∞ := fun j ↦
        ((‖p.u.coord j f‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights j)) ^ p.ρ.toReal
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun M ↦ ?_
      have h1 : ∑ k ∈ Finset.range M, g (n + k) ≤ ∑ j ∈ Finset.range (n + M), g j := by
        rw [Finset.sum_range_add]
        exact le_add_self
      exact h1.trans (sum_le_tsum (Finset.range (n + M)))
  calc (‖p.S f - A_n.eval f‖₊ : ℝ≥0∞)
      = seqEnorm p.τ (fun k ↦ (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞)) := hnorm_diff
    _ = seqEnorm p.τ (fun k ↦
          ((‖p.u.coord (n + k) f‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights (n + k))) *
            ENNReal.ofReal |p.weights (n + k)|) := by rw [← hprod]
    _ ≤ seqEnorm p.ρ (fun k ↦
            (‖p.u.coord (n + k) f‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights (n + k))) *
          tailNorm p.ρ' p.weights n := seqEnorm_holder p.one_le_τ p.τ_le_ρ _ _
    _ ≤ (‖f‖₊ : ℝ≥0∞) * tailNorm p.ρ' p.weights n := mul_le_mul' ha_le le_rfl
    _ ≤ 1 * ENNReal.ofReal δ := mul_le_mul' hf1 hn
    _ = ENNReal.ofReal δ := one_mul _

private lemma norm_sum_u_eq {s : Finset ℕ} (c : ℕ → 𝕂) :
    (‖∑ k ∈ s, c k • p.u k‖₊ : ℝ≥0∞) =
      seqEnorm p.ρ (fun j ↦ if j ∈ s then (‖c j‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights j)
        else 0) := by
  classical
  rw [p.norm_domain_eq]
  congr 1; ext j
  simp only [map_sum, map_smul, smul_eq_mul, coord_basis_eq_ite]
  split_ifs with hj
  · rw [Finset.sum_eq_single j
      (fun x _ hx ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx, mul_zero])
      (fun h ↦ absurd hj h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  · rw [Finset.sum_eq_zero fun x hx ↦ by
      rw [ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hj hx)), mul_zero],
      nnNorm_zero, ENNReal.coe_zero, ENNReal.zero_div]

private lemma norm_S_sum_u_eq {s : Finset ℕ} (c : ℕ → 𝕂) :
    (‖p.S (∑ k ∈ s, c k • p.u k)‖₊ : ℝ≥0∞) =
      seqEnorm p.τ (fun j ↦ if j ∈ s then (‖c j‖₊ : ℝ≥0∞) else 0) := by
  classical
  rw [p.norm_target_eq]
  congr 1; ext j
  simp only [p.coord_map_eq, map_sum, map_smul, smul_eq_mul, coord_basis_eq_ite]
  split_ifs with hj
  · rw [Finset.sum_eq_single j
      (fun x _ hx ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx, mul_zero])
      (fun h ↦ absurd hj h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  · rw [Finset.sum_eq_zero fun x hx ↦ by
      rw [ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hj hx)), mul_zero],
      nnNorm_zero, ENNReal.coe_zero]

private lemma infinite_not_mem_finset (J : Finset ℕ) :
    (Set.ofPred (fun m : ℕ ↦ m ∉ J)).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  refine ⟨max (b + 1) (J.sup id + 1), ?_, Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (le_max_left _ _)⟩
  change max (b + 1) (J.sup id + 1) ∉ J
  intro hmem
  have hle := Finset.le_sup (f := id) hmem
  dsimp only [id] at hle
  omega

private lemma nth_not_mem_finset_le (J : Finset ℕ) (k : ℕ) :
    Nat.nth (· ∉ J) k ≤ k + J.card := by
  let φ : ℕ → ℕ := Nat.nth (· ∉ J)
  have hinf := infinite_not_mem_finset J
  have hrange : Set.range φ = {m : ℕ | m ∉ J} := Nat.range_nth_of_infinite hinf
  let s := Finset.range (φ k + 1)
  have hfilt : s.filter (fun x ↦ ¬x ∉ J) = s.filter (· ∈ J) := by
    ext x; simp
  have hpart : s.card = (s.filter (· ∉ J)).card + (s.filter (· ∈ J)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := s) (p := (· ∉ J)), hfilt]
  have hsub1 : s.filter (· ∉ J) ⊆ (Finset.range (k + 1)).image φ := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨i, rfl⟩ : m ∈ Set.range φ := by rw [hrange]; exact hm.2
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    exact Nat.lt_succ_iff.mpr ((Nat.nth_le_nth hinf).mp (Nat.lt_succ_iff.mp hm.1))
  have hc1 : (s.filter (· ∉ J)).card ≤ k + 1 :=
    (Finset.card_le_card hsub1).trans ((Finset.card_image_le).trans_eq (Finset.card_range (k + 1)))
  have hc2 : (s.filter (· ∈ J)).card ≤ J.card :=
    Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
  have htot : φ k + 1 ≤ (k + 1) + J.card := by
    rw [← Finset.card_range (φ k + 1)]
    exact hpart ▸ add_le_add hc1 hc2
  dsimp only [φ] at htot
  omega

/-- Lower bound for arbitrary adaptive algorithms using coordinate functionals from `Λ`:
if `worstCaseErr A.eval S B_ℱ ≤ ENNReal.ofReal δ`, then `tailNorm ρ' λ n ≤ ENNReal.ofReal δ`
(`L1403-1406`). -/
theorem tailNorm_le_of_alg {Λ : Set (ℱ → 𝕂)}
    (hΛ_sub : Λ ⊆ Set.range (fun k : ℕ ↦ (p.u.coord k : ℱ → 𝕂)))
    {n : ℕ} (A : Alg n 𝕂 ℱ 𝒢 Λ) {δ : ℝ}
    (hA : worstCaseErr A.eval p.S (Metric.closedBall (0 : ℱ) 1) ≤ ENNReal.ofReal δ) :
    tailNorm p.ρ' p.weights n ≤ ENNReal.ofReal δ := by
  classical
  let idx : Fin n → ℕ := fun j ↦
    (hΛ_sub (A.info.mem_pool j (fun i : Fin j.1 ↦ A.info.eval 0 ⟨i.1, i.2.trans j.2⟩))).choose
  have hidx : ∀ j : Fin n,
      (p.u.coord (idx j) : ℱ → 𝕂) =
        A.info.selector j (fun i : Fin j.1 ↦ A.info.eval 0 ⟨i.1, i.2.trans j.2⟩) :=
    fun j ↦ (hΛ_sub (A.info.mem_pool j _)).choose_spec
  let J : Finset ℕ := Finset.univ.image idx
  have hJ_card : J.card ≤ n := (Finset.card_image_le).trans_eq (Finset.card_fin n)
  let φ : ℕ → ℕ := Nat.nth (· ∉ J)
  have hinf := infinite_not_mem_finset J
  have hφ_inj : Function.Injective φ := Nat.nth_injective hinf
  have hφ_not_mem : ∀ k : ℕ, φ k ∉ J := Nat.nth_mem_of_infinite hinf
  have hφ_le : ∀ k : ℕ, p.weights (n + k) ≤ p.weights (φ k) := fun k ↦
    p.weights_antitone ((nth_not_mem_finset_le J k).trans (by omega))
  have hker_bound : ∀ f : ℱ, (‖f‖₊ : ℝ≥0∞) ≤ 1 → (∀ j ∈ J, p.u.coord j f = 0) →
      (‖p.S f‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
    intro f hf1 hfJ
    have hfB : f ∈ Metric.closedBall (0 : ℱ) 1 := by
      rw [mem_closedBall_zero_iff]
      exact ENNReal.coe_le_coe.mp hf1
    have hnegB : -f ∈ Metric.closedBall (0 : ℱ) 1 := by
      simpa [mem_closedBall_zero_iff] using hfB
    have hN_eval : ∀ x : ℱ, (∀ j ∈ J, p.u.coord j x = 0) → A.info.eval x = A.info.eval 0 := by
      intro x hxJ
      have hcoord : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → A.info.eval x j = A.info.eval 0 j := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
            intro j hj
            have hprev : (fun i : Fin j.1 ↦ A.info.eval x ⟨i.1, i.2.trans j.2⟩) =
                (fun i : Fin j.1 ↦ A.info.eval 0 ⟨i.1, i.2.trans j.2⟩) :=
              funext fun i ↦ ih i.1 (hj ▸ i.2) ⟨i.1, i.2.trans j.2⟩ rfl
            rw [A.info.eval_apply x j, A.info.eval_apply 0 j, hprev, ← hidx j]
            have hx0 : p.u.coord (idx j) x = 0 :=
              hxJ (idx j) (Finset.mem_image_of_mem idx (Finset.mem_univ j))
            simp [hx0]
      exact funext fun j ↦ hcoord j.1 j rfl
    have hAf : A.eval f = A.eval (-f) := by
      simp only [Alg.eval_apply, hN_eval f hfJ,
        hN_eval (-f) fun j hj ↦ by rw [map_neg, hfJ j hj, neg_zero]]
    have h2S : ‖(2 : ℕ) • p.S f‖ ≤ ‖p.S f - A.eval f‖ + ‖p.S (-f) - A.eval (-f)‖ := by
      have hdiff : (2 : ℕ) • p.S f = (p.S f - A.eval f) - (p.S (-f) - A.eval (-f)) := by
        rw [hAf, sub_sub_sub_cancel_right, map_neg, sub_neg_eq_add, two_nsmul]
      rw [hdiff]
      exact norm_sub_le _ _
    have h2S' : 2 * ‖p.S f‖ ≤ ‖p.S f - A.eval f‖ + ‖p.S (-f) - A.eval (-f)‖ := by
      rwa [← Nat.cast_smul_eq_nsmul 𝕂 2 (p.S f), norm_smul, RCLike.norm_natCast,
        Nat.cast_ofNat] at h2S
    have h2enn : (2 : ℝ≥0∞) * (‖p.S f‖₊ : ℝ≥0∞) ≤
        (‖p.S f - A.eval f‖₊ : ℝ≥0∞) + (‖p.S (-f) - A.eval (-f)‖₊ : ℝ≥0∞) := by
      have h1 := ENNReal.ofReal_le_ofReal h2S'
      rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← coe_nnNorm, ← coe_nnNorm, ← coe_nnNorm,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h1
    have hf_enn : (‖p.S f - A.eval f‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal δ :=
      (by rw [worstCaseErr_def]; exact le_iSup₂_of_le f hfB le_rfl :
        _ ≤ worstCaseErr A.eval p.S (Metric.closedBall (0 : ℱ) 1)).trans hA
    have hneg_enn : (‖p.S (-f) - A.eval (-f)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal δ :=
      (by rw [worstCaseErr_def]; exact le_iSup₂_of_le (-f) hnegB le_rfl :
        _ ≤ worstCaseErr A.eval p.S (Metric.closedBall (0 : ℱ) 1)).trans hA
    have h2mul : (2 : ℝ≥0∞) * (‖p.S f‖₊ : ℝ≥0∞) ≤ 2 * ENNReal.ofReal δ := by
      calc (2 : ℝ≥0∞) * (‖p.S f‖₊ : ℝ≥0∞)
          ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := h2enn.trans (add_le_add hf_enn hneg_enn)
        _ = 2 * ENNReal.ofReal δ := (two_mul _).symm
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2mul
  have hsum_J : ∀ (sM : Finset ℕ) (c : ℕ → 𝕂),
      (∀ i ∈ sM, ∃ k, φ k = i) → ∀ j ∈ J, p.u.coord j (∑ i ∈ sM, c i • p.u i) = 0 := by
    intro sM c hsM j hj
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, smul_eq_mul, coord_basis_eq_ite]
    obtain ⟨k, rfl⟩ := hsM i hi
    rw [ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hφ_not_mem k hj)), mul_zero]
  rcases eq_or_ne p.ρ' ∞ with hρ'_top | hρ'_top
  · rw [hρ'_top, tailNorm_top (fun k ↦ (p.weights_pos k).le) p.weights_antitone n]
    let f₀ : ℱ := ((p.weights (φ 0) : ℝ) : 𝕂) • p.u (φ 0)
    have hf₀_norm : (‖f₀‖₊ : ℝ≥0∞) ≤ 1 := by
      have hsum : f₀ = ∑ k ∈ ({φ 0} : Finset ℕ), ((p.weights (φ 0) : ℝ) : 𝕂) • p.u k := by
        simp [f₀]
      rw [hsum, p.norm_sum_u_eq]
      have hsingle : (fun j : ℕ ↦ if j ∈ ({φ 0} : Finset ℕ) then
          (‖((p.weights (φ 0) : ℝ) : 𝕂)‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights j) else 0) =
          fun j : ℕ ↦ if j = φ 0 then 1 else 0 := by
        ext j; simp only [Finset.mem_singleton]; split_ifs with h
        · subst h
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, RCLike.norm_ofReal,
            abs_of_pos (p.weights_pos _), ENNReal.div_self
            (ENNReal.ofReal_pos.mpr (p.weights_pos _)).ne' ENNReal.ofReal_ne_top]
        · rfl
      rw [hsingle, seqEnorm_single (zero_lt_one.trans_le (p.one_le_τ.trans p.τ_le_ρ))]
    have hf₀J : ∀ j ∈ J, p.u.coord j f₀ = 0 := fun j hj ↦ by
      rw [map_smul, smul_eq_mul, coord_basis_eq_ite,
        ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hφ_not_mem 0 hj)), mul_zero]
    have hSf₀ : (‖p.S f₀‖₊ : ℝ≥0∞) = ENNReal.ofReal (p.weights (φ 0)) := by
      have hsum : f₀ = ∑ k ∈ ({φ 0} : Finset ℕ), ((p.weights (φ 0) : ℝ) : 𝕂) • p.u k := by
        simp [f₀]
      rw [hsum, p.norm_S_sum_u_eq]
      have hsingle : (fun j : ℕ ↦ if j ∈ ({φ 0} : Finset ℕ) then
          (‖((p.weights (φ 0) : ℝ) : 𝕂)‖₊ : ℝ≥0∞) else 0) =
          fun j : ℕ ↦ if j = φ 0 then ENNReal.ofReal (p.weights (φ 0)) else 0 := by
        ext j; simp only [Finset.mem_singleton]; split_ifs with h
        · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, RCLike.norm_ofReal,
            abs_of_pos (p.weights_pos _)]
        · rfl
      rw [hsingle, seqEnorm_single (zero_lt_one.trans_le p.one_le_τ)]
    calc ENNReal.ofReal (p.weights n)
        ≤ ENNReal.ofReal (p.weights (φ 0)) := ENNReal.ofReal_le_ofReal (by simpa using hφ_le 0)
      _ = (‖p.S f₀‖₊ : ℝ≥0∞) := hSf₀.symm
      _ ≤ ENNReal.ofReal δ := hker_bound f₀ hf₀_norm hf₀J
  · have hρ'_pos : 0 < p.ρ' := zero_lt_one.trans_le p.one_le_ρ'
    have hρ'r : 0 < p.ρ'.toReal := ENNReal.toReal_pos hρ'_pos.ne' hρ'_top
    have hτ_top : p.τ ≠ ∞ := by
      intro hτ_eq
      have hρ_top : p.ρ = ∞ := top_unique (hτ_eq ▸ p.τ_le_ρ)
      have hinv := p.holderTriple.inv_add_inv_eq_inv
      rw [hρ_top, hτ_eq, ENNReal.inv_top, zero_add] at hinv
      exact hρ'_top (ENNReal.inv_eq_zero.mp hinv)
    have hτ_pos : 0 < p.τ := zero_lt_one.trans_le p.one_le_τ
    have hτr : 0 < p.τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_top
    have hpartial : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, (ENNReal.ofReal (p.weights (n + k))) ^ p.ρ'.toReal ≤
          (ENNReal.ofReal δ) ^ p.ρ'.toReal := by
      intro M
      rcases M with _ | M
      · simp
      let M' := M + 1
      let sM : Finset ℕ := (Finset.range M').image φ
      have hsM_img : ∀ i ∈ sM, ∃ k, φ k = i := fun i hi ↦
        let ⟨k, _, hk⟩ := Finset.mem_image.mp hi; ⟨k, hk⟩
      rcases eq_or_ne p.ρ ∞ with hρ_top | hρ_top
      · have hρ'_eq : p.ρ' = p.τ := by
          have hinv := p.holderTriple.inv_add_inv_eq_inv
          rw [hρ_top, ENNReal.inv_top, zero_add] at hinv
          exact inv_inj.mp hinv
        let c : ℕ → 𝕂 := fun j ↦ (p.weights j : 𝕂)
        let fM : ℱ := ∑ j ∈ sM, c j • p.u j
        have hfM_norm : (‖fM‖₊ : ℝ≥0∞) ≤ 1 := by
          rw [p.norm_sum_u_eq, hρ_top, seqEnorm_top]
          refine iSup_le fun j ↦ ?_
          split_ifs with hj
          · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
            simp only [c, RCLike.norm_ofReal, abs_of_pos (p.weights_pos j)]
            rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr (p.weights_pos j)).ne'
              ENNReal.ofReal_ne_top]
          · simp
        have hSfM : (‖p.S fM‖₊ : ℝ≥0∞) =
            (ENNReal.ofReal (∑ k ∈ Finset.range M', (p.weights (φ k)) ^ p.ρ'.toReal)) ^
              (1 / p.ρ'.toReal) := by
          rw [p.norm_S_sum_u_eq, seqEnorm_of_ne_top hτ_top]
          have htsum_eq : (∑' j : ℕ, (if j ∈ sM then (‖c j‖₊ : ℝ≥0∞) else 0) ^ p.τ.toReal) =
              ENNReal.ofReal (∑ k ∈ Finset.range M', (p.weights (φ k)) ^ p.ρ'.toReal) := by
            have hterm : (fun j : ℕ ↦ (if j ∈ sM then (‖c j‖₊ : ℝ≥0∞) else 0) ^ p.τ.toReal) =
                fun j : ℕ ↦ if j ∈ sM then
                  ENNReal.ofReal ((p.weights j) ^ p.ρ'.toReal) else 0 := by
              ext j; split_ifs with h
              · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
                simp only [c, RCLike.norm_ofReal, abs_of_pos (p.weights_pos j)]
                rw [ENNReal.ofReal_rpow_of_pos (p.weights_pos j), hρ'_eq]
              · simp [ENNReal.zero_rpow_of_pos hτr]
            rw [hterm, tsum_eq_sum (s := sM) (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj),
              Finset.sum_congr rfl (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h),
              Finset.sum_image (fun a _ b _ h ↦ hφ_inj h),
              ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (p.weights_pos _).le _]
          rw [htsum_eq, hρ'_eq]
        have hbd := hSfM ▸ hker_bound fM hfM_norm (hsum_J sM c hsM_img)
        have hpow := ENNReal.rpow_le_rpow hbd hρ'r.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hρ'r.ne', ENNReal.rpow_one,
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (p.weights_pos _).le _] at hpow
        calc ∑ k ∈ Finset.range M', (ENNReal.ofReal (p.weights (n + k))) ^ p.ρ'.toReal
            ≤ ∑ k ∈ Finset.range M', ENNReal.ofReal ((p.weights (φ k)) ^ p.ρ'.toReal) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [ENNReal.ofReal_rpow_of_pos (p.weights_pos _)]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (p.weights_pos _).le
                (hφ_le k) hρ'r.le)
          _ ≤ (ENNReal.ofReal δ) ^ p.ρ'.toReal := hpow
      · have hρ_pos : 0 < p.ρ := hτ_pos.trans_le p.τ_le_ρ
        have hρr : 0 < p.ρ.toReal := ENNReal.toReal_pos hρ_pos.ne' hρ_top
        have hinv_real : (p.ρ.toReal)⁻¹ + (p.ρ'.toReal)⁻¹ = (p.τ.toReal)⁻¹ := by
          have h1 : (p.ρ⁻¹).toReal + (p.ρ'⁻¹).toReal = (p.τ⁻¹).toReal := by
            rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hρ_pos.ne')
              (ENNReal.inv_ne_top.mpr hρ'_pos.ne'), p.holderTriple.inv_add_inv_eq_inv]
          simpa [ENNReal.toReal_inv] using h1
        let S_M : ℝ := ∑ k ∈ Finset.range M', (p.weights (φ k)) ^ p.ρ'.toReal
        have hSM_pos : 0 < S_M :=
          Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (p.weights_pos _) _)
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        let scale : ℝ := S_M ^ (-(1 / p.ρ.toReal))
        have hscale_pos : 0 < scale := Real.rpow_pos_of_pos hSM_pos _
        let α : ℝ := 1 + p.ρ'.toReal / p.ρ.toReal
        have hα_sub : p.ρ.toReal * (α - 1) = p.ρ'.toReal := by
          dsimp only [α]; field_simp [hρr.ne']; ring
        have hα_mul : p.τ.toReal * α = p.ρ'.toReal := by
          dsimp only [α]
          have h0 : (p.ρ.toReal)⁻¹ + (p.ρ'.toReal)⁻¹ = (p.τ.toReal)⁻¹ := hinv_real
          field_simp [hρr.ne', hρ'r.ne', hτr.ne'] at h0 ⊢
          linarith
        let c : ℕ → 𝕂 := fun j ↦ ((scale * (p.weights j) ^ α : ℝ) : 𝕂)
        let fM : ℱ := ∑ j ∈ sM, c j • p.u j
        have hfM_norm : (‖fM‖₊ : ℝ≥0∞) ≤ 1 := by
          rw [p.norm_sum_u_eq, seqEnorm_of_ne_top hρ_top]
          have htsum_eq :
              (∑' j : ℕ, (if j ∈ sM then (‖c j‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights j)
                else 0) ^ p.ρ.toReal) = 1 := by
            have hterm : (fun j : ℕ ↦
                (if j ∈ sM then (‖c j‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights j)
                  else 0) ^ p.ρ.toReal) =
                fun j : ℕ ↦ if j ∈ sM then
                  ENNReal.ofReal (S_M⁻¹ * (p.weights j) ^ p.ρ'.toReal) else 0 := by
              ext j; split_ifs with h
              · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
                have hcj : ‖c j‖ = scale * (p.weights j) ^ α := by
                  simp only [c, RCLike.norm_ofReal, abs_of_pos
                    (mul_pos hscale_pos (Real.rpow_pos_of_pos (p.weights_pos j) _))]
                rw [hcj, ← ENNReal.ofReal_div_of_pos (p.weights_pos j),
                  ENNReal.ofReal_rpow_of_nonneg
                    (div_nonneg (mul_nonneg hscale_pos.le
                      (Real.rpow_nonneg (p.weights_pos j).le _))
                      (p.weights_pos j).le) hρr.le]
                congr 1
                have hdiv : scale * (p.weights j) ^ α / p.weights j =
                    scale * (p.weights j) ^ (α - 1) := by
                  rw [mul_div_assoc, Real.rpow_sub (p.weights_pos j), Real.rpow_one]
                rw [hdiv, Real.mul_rpow hscale_pos.le (Real.rpow_nonneg (p.weights_pos j).le _),
                  ← Real.rpow_mul (p.weights_pos j).le, mul_comm (α - 1) p.ρ.toReal, hα_sub]
                congr 1
                dsimp only [scale]
                rw [← Real.rpow_mul hSM_pos.le, neg_mul, one_div_mul_cancel hρr.ne',
                  Real.rpow_neg_one]
              · simp [ENNReal.zero_rpow_of_pos hρr]
            rw [hterm, tsum_eq_sum (s := sM) (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj),
              Finset.sum_congr rfl (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h),
              Finset.sum_image (fun a _ b _ h ↦ hφ_inj h),
              ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
                mul_nonneg (inv_nonneg.mpr hSM_pos.le)
                  (Real.rpow_nonneg (p.weights_pos _).le _)),
              ← Finset.mul_sum]
            change ENNReal.ofReal (S_M⁻¹ * S_M) = 1
            rw [inv_mul_cancel₀ hSM_pos.ne', ENNReal.ofReal_one]
          rw [htsum_eq, ENNReal.one_rpow]
        have hSfM : (‖p.S fM‖₊ : ℝ≥0∞) = ENNReal.ofReal (S_M ^ (1 / p.ρ'.toReal)) := by
          rw [p.norm_S_sum_u_eq, seqEnorm_of_ne_top hτ_top]
          have htsum_eq : (∑' j : ℕ, (if j ∈ sM then (‖c j‖₊ : ℝ≥0∞) else 0) ^ p.τ.toReal) =
              ENNReal.ofReal (S_M ^ (1 - p.τ.toReal / p.ρ.toReal)) := by
            have hterm : (fun j : ℕ ↦ (if j ∈ sM then (‖c j‖₊ : ℝ≥0∞) else 0) ^ p.τ.toReal) =
                fun j : ℕ ↦ if j ∈ sM then
                  ENNReal.ofReal (S_M ^ (-(p.τ.toReal / p.ρ.toReal)) *
                    (p.weights j) ^ p.ρ'.toReal) else 0 := by
              ext j; split_ifs with h
              · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
                have hcj : ‖c j‖ = scale * (p.weights j) ^ α := by
                  simp only [c, RCLike.norm_ofReal, abs_of_pos
                    (mul_pos hscale_pos (Real.rpow_pos_of_pos (p.weights_pos j) _))]
                rw [hcj, ENNReal.ofReal_rpow_of_nonneg
                  (mul_nonneg hscale_pos.le (Real.rpow_nonneg (p.weights_pos j).le _)) hτr.le]
                congr 1
                rw [Real.mul_rpow hscale_pos.le (Real.rpow_nonneg (p.weights_pos j).le _),
                  ← Real.rpow_mul (p.weights_pos j).le, mul_comm α p.τ.toReal, hα_mul]
                congr 1
                dsimp only [scale]
                rw [← Real.rpow_mul hSM_pos.le]
                congr 1; ring
              · simp [ENNReal.zero_rpow_of_pos hτr]
            rw [hterm, tsum_eq_sum (s := sM) (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj),
              Finset.sum_congr rfl (fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h),
              Finset.sum_image (fun a _ b _ h ↦ hφ_inj h),
              ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
                mul_nonneg (Real.rpow_nonneg hSM_pos.le _)
                  (Real.rpow_nonneg (p.weights_pos _).le _)),
              ← Finset.mul_sum]
            change ENNReal.ofReal (S_M ^ (-(p.τ.toReal / p.ρ.toReal)) * S_M) = _
            congr 1
            conv_lhs => rhs; rw [← Real.rpow_one S_M]
            rw [← Real.rpow_add hSM_pos, neg_add_eq_sub, sub_eq_add_neg, add_comm]
          rw [htsum_eq, ← ENNReal.ofReal_rpow_of_pos hSM_pos, ← ENNReal.rpow_mul]
          have hexp : (1 - p.τ.toReal / p.ρ.toReal) * (1 / p.τ.toReal) = 1 / p.ρ'.toReal := by
            have h0 : (p.ρ.toReal)⁻¹ + (p.ρ'.toReal)⁻¹ = (p.τ.toReal)⁻¹ := hinv_real
            field_simp [hρr.ne', hρ'r.ne', hτr.ne'] at h0 ⊢
            linarith
          rw [hexp, ENNReal.ofReal_rpow_of_pos hSM_pos]
        have hbd := hSfM ▸ hker_bound fM hfM_norm (hsum_J sM c hsM_img)
        have hpow := ENNReal.rpow_le_rpow hbd hρ'r.le
        rw [← ENNReal.ofReal_rpow_of_pos hSM_pos, ← ENNReal.rpow_mul,
          one_div_mul_cancel hρ'r.ne', ENNReal.rpow_one,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (p.weights_pos _).le _] at hpow
        calc ∑ k ∈ Finset.range M', (ENNReal.ofReal (p.weights (n + k))) ^ p.ρ'.toReal
            ≤ ∑ k ∈ Finset.range M', ENNReal.ofReal ((p.weights (φ k)) ^ p.ρ'.toReal) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [ENNReal.ofReal_rpow_of_pos (p.weights_pos _)]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (p.weights_pos _).le
                (hφ_le k) hρ'r.le)
          _ ≤ (ENNReal.ofReal δ) ^ p.ρ'.toReal := hpow
    rw [tailNorm_def, seqEnorm_of_ne_top hρ'_top]
    have htsum_le : ∑' k : ℕ, (ENNReal.ofReal |p.weights (n + k)|) ^ p.ρ'.toReal ≤
        (ENNReal.ofReal δ) ^ p.ρ'.toReal := by
      have hterm : (fun k : ℕ ↦ (ENNReal.ofReal |p.weights (n + k)|) ^ p.ρ'.toReal) =
          fun k : ℕ ↦ (ENNReal.ofReal (p.weights (n + k))) ^ p.ρ'.toReal := by
        ext k; rw [abs_of_pos (p.weights_pos _)]
      rw [hterm, ENNReal.tsum_eq_iSup_nat]
      exact iSup_le hpartial
    calc (∑' k : ℕ, (ENNReal.ofReal |p.weights (n + k)|) ^ p.ρ'.toReal) ^ (1 / p.ρ'.toReal)
        ≤ ((ENNReal.ofReal δ) ^ p.ρ'.toReal) ^ (1 / p.ρ'.toReal) :=
          ENNReal.rpow_le_rpow htsum_le (by positivity)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hρ'r.ne', ENNReal.rpow_one]

/-- If `tailNorm ρ' weights n → 0` as `n → ∞` and `Λ` contains all coordinate functionals, then
`(S, B_ℱ, Λ)` is uniformly solvable. -/
theorem isUniformlySolvable_of_tendsto_tailNorm {Λ : Set (ℱ → 𝕂)}
    (hΛ_sub : Set.range (fun k : ℕ ↦ (p.u.coord k : ℱ → 𝕂)) ⊆ Λ)
    (htend : Filter.Tendsto (tailNorm p.ρ' p.weights) Filter.atTop (𝓝 0)) :
    IsUniformlySolvable p.S (Metric.closedBall (0 : ℱ) 1) Λ := by
  intro ε hε
  have hev : ∀ᶠ n : ℕ in Filter.atTop, tailNorm p.ρ' p.weights n ≤ ENNReal.ofReal ε :=
    (ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨n, hn⟩ := hev.exists
  have hlt : infoComp ε p.S (Metric.closedBall (0 : ℱ) 1) Λ < ⊤ :=
    lt_of_le_of_lt ((p.infoComp_le_of_tailNorm_le hΛ_sub ε).trans (iInf₂_le n hn))
      (ENat.natCast_lt_top n)
  obtain ⟨m, A, _, hA⟩ := exists_alg_of_infoComp_lt_top hlt
  exact ⟨m, A, hA⟩

/-- Pilot-sample adaptive cost bound (`L1393-1400`): choosing `Q_m = T` (`m = n₁`) in
`varAlg_of_explicit_hom_algs` (`rem:explicit-algorithms`) yields an `ε`-approximating algorithm
`A_ε` on `𝒞_t = inflationCone T t` with
`cost(A_ε, f) ≤ n₁ + comp(ε / (7 * t * ‖T f‖), S, B_ℱ, Λ)` for all `f ∈ 𝒞_t` with
`T f ≠ 0`. -/
theorem adaptive_cost_bound (n₁ : ℕ) {Λ : Set (ℱ → 𝕂)}
    (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L)
    (hΛ_sub : Set.range (fun k : ℕ ↦ (p.u.coord k : ℱ → 𝕂)) ⊆ Λ)
    {t : ℝ} (ht : 0 < t)
    (hS : IsUniformlySolvable p.S (Metric.closedBall (0 : ℱ) 1) Λ)
    {ε : ℝ} (hε : 0 < ε) :
    let T := p.basisProj (Finset.range n₁)
    ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t),
      IsEpsApprox A p.S ε ∧
      (∀ f ∈ inflationCone T t, T f = 0 → A.cost f = n₁ ∧ A.eval f = 0) ∧
      ∀ f ∈ inflationCone T t, T f ≠ 0 →
        (A.cost f : ℕ∞) ≤ (n₁ : ℕ∞) +
          infoComp (ε / (7 * t * ‖T f‖)) p.S (Metric.closedBall (0 : ℱ) 1) Λ := by
  classical
  intro T
  have hΛ_ne : Λ.Nonempty := ⟨(p.u.coord 0 : ℱ → 𝕂), hΛ_sub ⟨0, rfl⟩⟩
  have hAss : GeneralConeAss 𝕂 p.S T Λ t :=
    ⟨ht, p.S.toLinearMap.isLinear, T.toLinearMap.isLinear, hΛ⟩
  let Q : Alg n₁ 𝕂 ℱ ℱ Λ :=
    Alg.mk (InfoMapping.nonAdaptive (fun j : Fin n₁ ↦ (p.u.coord j.1 : ℱ → 𝕂))
        (fun j ↦ hΛ_sub ⟨j.1, rfl⟩))
      (fun y ↦ ∑ j : Fin n₁, y j • p.u j.1)
  have hQ_eval : ∀ f : ℱ, Q.eval f = T f := fun f ↦ by
    simp only [Q, Alg.eval_apply, InfoMapping.nonAdaptive_eval]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ p.u.coord k f • p.u k) n₁]
    exact (p.basisProj_apply (Finset.range n₁) f).symm
  have hQ_hom : IsPosHomogeneous 𝕂 Q.eval := fun r _ f ↦ by
    simp only [hQ_eval, map_smul]
  have hQ_err : worstCaseErr Q.eval T (Metric.closedBall (0 : ℱ) 1) ≤
      ENNReal.ofReal (1 / (2 * t)) := by
    rw [worstCaseErr_def]
    refine iSup₂_le fun f _ ↦ ?_
    rw [hQ_eval f, sub_self, nnNorm_zero, ENNReal.coe_zero]
    exact zero_le
  have hstep2 : ∀ q : ℱ,
      ∃ (k : ℕ) (Ak : Alg k 𝕂 ℱ 𝒢 Λ),
        (q ≠ 0 →
          (k : ℕ∞) = infoComp (ε / (5 * t * ‖q‖)) p.S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          IsPosHomogeneous 𝕂 Ak.eval ∧
          worstCaseErr Ak.eval p.S (Metric.closedBall (0 : ℱ) 1) ≤
            ENNReal.ofReal (ε / (2 * t * ‖q‖))) := by
    intro q
    by_cases hq : q = 0
    · exact ⟨0, ⟨nonempty_infoMapping_zero.some, fun _ ↦ 0⟩, fun h ↦ absurd hq h⟩
    · have hR : 0 < ε / (5 * t * ‖q‖) :=
        div_pos hε (mul_pos (mul_pos (by norm_num) ht) (norm_pos_iff.mpr hq))
      obtain ⟨k, Ak₀, hk_eq, hAk₀_err⟩ := exists_alg_of_infoComp_lt_top
        (infoComp_lt_top_of_uniformlySolvable hS hR)
      obtain ⟨Ak, hAk_hom, hAk_err⟩ := exists_homNonAdap_alg_of_err_le
        (isLinearProblem_closedBall hAss.linear_sol hAss.linear_meas) Ak₀ hAk₀_err
        (by norm_num : (0 : ℝ) < 1 / 2)
      refine ⟨k, Ak, fun _ ↦ ⟨hk_eq.symm, hAk_hom.2.isPosHomogeneous, ?_⟩⟩
      refine hAk_err.trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; field_simp [ht.ne', (norm_pos_iff.mpr hq).ne']; ring
  let kFn : ℱ → ℕ := fun q ↦ (hstep2 q).choose
  let AFn : (q : ℱ) → Alg (kFn q) 𝕂 ℱ 𝒢 Λ := fun q ↦ (hstep2 q).choose_spec.choose
  have hAFn_hom : ∀ q ≠ 0, IsPosHomogeneous 𝕂 (AFn q).eval :=
    fun q hq ↦ ((hstep2 q).choose_spec.choose_spec hq).2.1
  have hAFn_err : ∀ q ≠ 0,
      worstCaseErr (AFn q).eval p.S (Metric.closedBall (0 : ℱ) 1) ≤
        ENNReal.ofReal (ε / (2 * t * ‖q‖)) :=
    fun q hq ↦ ((hstep2 q).choose_spec.choose_spec hq).2.2
  obtain ⟨A, hA_eps, hA_cost0, hA_cost_ne, hA_eval0, _⟩ := varAlg_of_explicit_hom_algs
    hAss hΛ_ne hε Q hQ_hom hQ_err kFn AFn hAFn_hom hAFn_err
  refine ⟨A, hA_eps, fun f hf hTf ↦ ?_, fun f hf hTf ↦ ?_⟩
  · have hq0 : Q.eval f = 0 := (hQ_eval f).trans hTf
    exact ⟨hA_cost0 f hf hq0, hA_eval0 f hq0⟩
  · have hq0 : Q.eval f ≠ 0 := by rw [hQ_eval f]; exact hTf
    have harg_le : ε / (7 * t * ‖T f‖) ≤ ε / (5 * t * ‖T f‖) := by
      have hT_pos : 0 < ‖T f‖ := norm_pos_iff.mpr hTf
      exact div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith)
    rw [hA_cost_ne f hf hq0, Nat.cast_add,
      ((hstep2 (Q.eval f)).choose_spec.choose_spec hq0).1, hQ_eval f]
    exact add_le_add le_rfl (infoComp_anti p.S _ Λ harg_le)

/-- Pilot-sample norm of `T f` (`L1369`, `L1413`). -/
theorem norm_basisProj_range_eq (n₁ : ℕ) (f : ℱ) :
    (‖p.basisProj (Finset.range n₁) f‖₊ : ℝ≥0∞) =
      seqEnorm p.ρ (fun k ↦ if k < n₁ then
        (‖p.u.coord k f‖₊ : ℝ≥0∞) / ENNReal.ofReal (p.weights k) else 0) := by
  rw [p.basisProj_apply, p.norm_sum_u_eq]
  congr 1; ext k
  simp [Finset.mem_range]

/-- Product form of the pilot-sample threshold (`L1408-1415`): for `T f ≠ 0`,
`tailNorm ρ' λ n ≤ ENNReal.ofReal (ε / (7 * t * ‖T f‖))` iff
`‖T f‖_ℱ * tailNorm ρ' λ n ≤ ENNReal.ofReal (ε / (7 * t))`. -/
theorem tailNorm_le_div_iff (n₁ n : ℕ) {t ε : ℝ} {f : ℱ}
    (hTf : p.basisProj (Finset.range n₁) f ≠ 0) :
    tailNorm p.ρ' p.weights n ≤
        ENNReal.ofReal (ε / (7 * t * ‖p.basisProj (Finset.range n₁) f‖)) ↔
      (‖p.basisProj (Finset.range n₁) f‖₊ : ℝ≥0∞) * tailNorm p.ρ' p.weights n ≤
        ENNReal.ofReal (ε / (7 * t)) := by
  let T := p.basisProj (Finset.range n₁)
  have hT_pos : 0 < ‖T f‖ := norm_pos_iff.mpr hTf
  have hT_enn_pos : (‖T f‖₊ : ℝ≥0∞) ≠ 0 := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact (ENNReal.ofReal_pos.mpr hT_pos).ne'
  have hdiv : ENNReal.ofReal (ε / (7 * t * ‖T f‖)) =
      ENNReal.ofReal (ε / (7 * t)) / (‖T f‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_div_of_pos hT_pos,
      div_div]
  rw [hdiv, ENNReal.le_div_iff_mul_le (Or.inl hT_enn_pos) (Or.inl ENNReal.coe_ne_top), mul_comm]

end PilotSampleData

/-- Exact complexity formula (`eq:comp_Hick_et_al`, `L1403-1406`): when
`Λ = Set.range (fun k : ℕ ↦ (u.coord k : ℱ → 𝕂))`,
`comp(δ, S, B_ℱ, Λ) = min { n : ℕ | tailNorm ρ' λ n ≤ ENNReal.ofReal δ }`. -/
theorem eq_comp_Hick_et_al {𝕂 : Type*} [RCLike 𝕂] {ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (p : PilotSampleData 𝕂 (ℱ := ℱ) (𝒢 := 𝒢)) (δ : ℝ) :
    let Λ : Set (ℱ → 𝕂) := Set.range (fun k : ℕ ↦ (p.u.coord k : ℱ → 𝕂))
    infoComp δ p.S (Metric.closedBall (0 : ℱ) 1) Λ =
      ⨅ (n : ℕ) (_ : tailNorm p.ρ' p.weights n ≤ ENNReal.ofReal δ), (n : ℕ∞) := by
  intro Λ
  refine le_antisymm (p.infoComp_le_of_tailNorm_le le_rfl δ) ?_
  rw [infoComp_def]
  refine le_iInf₂ fun n ⟨A, hA⟩ ↦ ?_
  exact iInf₂_le n (p.tailNorm_le_of_alg le_rfl A hA)

end PilotSampleCones

/-! ### 3. Concrete `WeightedSeqSpace` via `SequenceSpace.WeightedLp` (`L1355-1406`) -/

section WeightedSeqSpace

/-- Weighted `ℓ^p` Banach sequence space `{ f : ℕ → 𝕂 | (f k / weights k)_k ∈ ℓ^p }`,
realized via `SequenceSpace.WeightedLp` with inverse weights `k ↦ (weights k)⁻¹` (`L1356`). -/
abbrev WeightedSeqSpace (𝕂 : Type*) [RCLike 𝕂] (weights : ℕ → ℝ)
    (hw_pos : ∀ k, 0 < weights k) (p : ℝ≥0∞) : Type _ :=
  SequenceSpace.WeightedLp p (fun k ↦ (weights k)⁻¹) (fun k ↦ inv_pos.mpr (hw_pos k)) 𝕂

namespace WeightedSeqSpace

/-- Standard unconditional Schauder basis of `lp (fun _ : ℕ ↦ 𝕂) p` for `1 ≤ p < ∞`. -/
def lpBasis (𝕂 : Type*) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    UnconditionalSchauderBasis ℕ 𝕂 (lp (fun _ : ℕ ↦ 𝕂) p) where
  basis k := lp.single (E := fun _ : ℕ ↦ 𝕂) p k (1 : 𝕂)
  coord k := lp.evalCLM 𝕂 (fun _ : ℕ ↦ 𝕂) p k
  ortho i j := by
    rw [show (lp.evalCLM 𝕂 (fun _ : ℕ ↦ 𝕂) p i) (lp.single (E := fun _ : ℕ ↦ 𝕂) p j (1 : 𝕂)) =
      (lp.single (E := fun _ : ℕ ↦ 𝕂) p j (1 : 𝕂)) i from rfl, lp.single_apply]
    simp [Pi.single, Function.update]
  expansion x := by
    have hsum := lp.hasSum_single (E := fun _ : ℕ ↦ 𝕂) hp_top x
    have hfun : (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕂) p k (x k)) =
        fun k : ℕ ↦ (lp.evalCLM 𝕂 (fun _ : ℕ ↦ 𝕂) p k x) •
          lp.single (E := fun _ : ℕ ↦ 𝕂) p k (1 : 𝕂) := by
      funext k
      change lp.single (E := fun _ : ℕ ↦ 𝕂) p k (x k) =
        x k • lp.single (E := fun _ : ℕ ↦ 𝕂) p k (1 : 𝕂)
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    exact hfun ▸ hsum

@[simp]
theorem lpBasis_basis {𝕂 : Type*} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (k : ℕ) :
    lpBasis 𝕂 p hp_top k = lp.single (E := fun _ : ℕ ↦ 𝕂) p k (1 : 𝕂) := by
  dsimp only [lpBasis]

@[simp]
theorem lpBasis_coord {𝕂 : Type*} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕂) p) :
    (lpBasis 𝕂 p hp_top).coord k x = x k := by
  dsimp only [lpBasis]; rfl

variable {𝕂 : Type*} [RCLike 𝕂] {weights : ℕ → ℝ} {p : ℝ≥0∞}

/-- Unconditional Schauder basis `u_k = single p k 1` (with `‖u_k‖ = (weights k)⁻¹`) of
`WeightedSeqSpace 𝕂 weights hw_pos p` for `1 ≤ p < ∞` and positive weights. -/
def basis [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hw_pos : ∀ k, 0 < weights k) :
    UnconditionalSchauderBasis ℕ 𝕂 (WeightedSeqSpace 𝕂 weights hw_pos p) where
  basis k := SequenceSpace.WeightedLp.single p k (1 : 𝕂)
  coord k := SequenceSpace.WeightedLp.evalCLM 𝕂 k
  ortho i j := by
    rw [SequenceSpace.WeightedLp.evalCLM_apply, SequenceSpace.WeightedLp.single_apply]
    simp [Pi.single, Function.update]
  expansion f := by
    let equiv := SequenceSpace.WeightedLp.toLpEquiv 𝕂 (p := p)
      (w := fun k ↦ (weights k)⁻¹) (hw := fun k ↦ inv_pos.mpr (hw_pos k)) (X := 𝕂)
    have hsum := equiv.symm.toLinearIsometry.toContinuousLinearMap.hasSum
      (lp.hasSum_single hp_top (equiv f))
    have he_f : equiv.symm.toLinearIsometry.toContinuousLinearMap (equiv f) = f := rfl
    rw [he_f] at hsum
    have hfun : (fun k : ℕ ↦
        equiv.symm (lp.single (E := fun i ↦ SequenceSpace.ScaledNorm (weights i)⁻¹
          (inv_pos.mpr (hw_pos i)) 𝕂) p k ((equiv f) k))) =
        fun k : ℕ ↦ (SequenceSpace.WeightedLp.evalCLM 𝕂 k f) •
          (SequenceSpace.WeightedLp.single p k (1 : 𝕂) :
            WeightedSeqSpace 𝕂 weights hw_pos p) := by
      funext k
      apply SequenceSpace.WeightedLp.ext
      intro j
      change (lp.single (E := fun i ↦ SequenceSpace.ScaledNorm (weights i)⁻¹
          (inv_pos.mpr (hw_pos i)) 𝕂) p k ((equiv f) k) j).val =
        ((SequenceSpace.WeightedLp.evalCLM 𝕂 k f) •
          (SequenceSpace.WeightedLp.single p k (1 : 𝕂) :
            WeightedSeqSpace 𝕂 weights hw_pos p)) j
      rw [SequenceSpace.WeightedLp.smul_apply, SequenceSpace.WeightedLp.evalCLM_apply,
        SequenceSpace.WeightedLp.single_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk
        rw [lp.single_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
        rfl
      · rw [lp.single_apply, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk,
          SequenceSpace.ScaledNorm.val_zero, mul_zero]
    exact hfun ▸ hsum

@[simp]
theorem basis_basis [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hw_pos : ∀ k, 0 < weights k) (k : ℕ) :
    basis (𝕂 := 𝕂) hp_top hw_pos k =
      (SequenceSpace.WeightedLp.single p k (1 : 𝕂) :
        WeightedSeqSpace 𝕂 weights hw_pos p) := by
  dsimp only [basis]

@[simp]
theorem basis_coord [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hw_pos : ∀ k, 0 < weights k)
    (k : ℕ) (f : WeightedSeqSpace 𝕂 weights hw_pos p) :
    (basis hp_top hw_pos).coord k f = f k := by
  dsimp only [basis]
  exact SequenceSpace.WeightedLp.evalCLM_apply 𝕂 k f

/-- Exact norm `‖basis hp_top hw_pos k‖ = (weights k)⁻¹` for the Schauder basis vectors. -/
theorem norm_basis [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hw_pos : ∀ k, 0 < weights k) (k : ℕ) :
    ‖basis (𝕂 := 𝕂) hp_top hw_pos k‖ = (weights k)⁻¹ := by
  rw [basis_basis, SequenceSpace.WeightedLp.norm_single (zero_lt_one.trans_le Fact.out),
    norm_one, mul_one]

private lemma lp_nnnorm_eq_seqEnorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ 𝕂) p) :
    (‖x‖₊ : ℝ≥0∞) = seqEnorm p (fun k ↦ (‖x k‖₊ : ℝ≥0∞)) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [seqEnorm_top, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, lp.norm_eq_ciSup]
    refine le_antisymm ?_ ?_
    · rw [ENNReal.ofReal_le_iff_le_toReal]
      · refine ciSup_le fun k ↦ ?_
        have hk : (‖x k‖₊ : ℝ≥0∞) ≤ ⨆ j, (‖x j‖₊ : ℝ≥0∞) :=
          le_iSup (fun j ↦ (‖x j‖₊ : ℝ≥0∞)) k
        have htop : (⨆ j, (‖x j‖₊ : ℝ≥0∞)) ≠ ⊤ := by
          obtain ⟨C, hC⟩ := (lp.memℓp x).bddAbove
          refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun j ↦ ?_)
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (hC ⟨j, rfl⟩)
        simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] using ENNReal.toReal_mono htop hk
      · obtain ⟨C, hC⟩ := (lp.memℓp x).bddAbove
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun j ↦ ?_)
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (hC ⟨j, rfl⟩)
    · refine iSup_le fun k ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero x k)
  · have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
    have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp_top
    rw [seqEnorm_of_ne_top hp_top]
    have hhas : HasSum (fun k : ℕ ↦ ‖x k‖₊ ^ p.toReal) (‖x‖₊ ^ p.toReal) := by
      rw [← NNReal.hasSum_coe]
      simpa only [NNReal.coe_rpow, coe_nnNorm] using lp.hasSum_norm hp_real x
    have htsum_nn : (∑' k : ℕ, ‖x k‖₊ ^ p.toReal) = ‖x‖₊ ^ p.toReal := hhas.tsum_eq
    have htsum_enn : ∑' k : ℕ, (‖x k‖₊ : ℝ≥0∞) ^ p.toReal = (‖x‖₊ : ℝ≥0∞) ^ p.toReal := by
      calc ∑' k : ℕ, (‖x k‖₊ : ℝ≥0∞) ^ p.toReal
          = ∑' k : ℕ, ((‖x k‖₊ ^ p.toReal : NNReal) : ℝ≥0∞) := by
              congr 1; ext k; rw [ENNReal.coe_rpow_of_nonneg _ hp_real.le]
        _ = ((∑' k : ℕ, ‖x k‖₊ ^ p.toReal : NNReal) : ℝ≥0∞) :=
            (ENNReal.coe_tsum hhas.summable).symm
        _ = ((‖x‖₊ ^ p.toReal : NNReal) : ℝ≥0∞) := by rw [htsum_nn]
        _ = (‖x‖₊ : ℝ≥0∞) ^ p.toReal := ENNReal.coe_rpow_of_nonneg _ hp_real.le
    rw [htsum_enn, ← ENNReal.rpow_mul, mul_one_div_cancel hp_real.ne', ENNReal.rpow_one]

private lemma weightedLp_nnnorm_eq_seqEnorm {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℕ → ℝ}
    {hw : ∀ k, 0 < w k} (f : SequenceSpace.WeightedLp p w hw 𝕂) :
    (‖f‖₊ : ℝ≥0∞) = seqEnorm p (fun k ↦ ENNReal.ofReal (w k * ‖f k‖)) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [seqEnorm_top, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
    have hbd : ∀ k, w k * ‖f k‖ ≤ ‖f‖ :=
      SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f
    have htop : (⨆ k, ENNReal.ofReal (w k * ‖f k‖)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hbd k))
    refine le_antisymm ?_ ?_
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      refine ciSup_le fun k ↦ ?_
      have hk : ENNReal.ofReal (w k * ‖f k‖) ≤ ⨆ j, ENNReal.ofReal (w j * ‖f j‖) :=
        le_iSup (fun j ↦ ENNReal.ofReal (w j * ‖f j‖)) k
      have hk' := ENNReal.toReal_mono htop hk
      rwa [ENNReal.toReal_ofReal (mul_nonneg (hw k).le (norm_nonneg _))] at hk'
    · refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
      simpa only [SequenceSpace.WeightedLp.norm_eq_ciSup_mul] using hbd k
  · have hp_pos : 0 < p := zero_lt_one.trans_le Fact.out
    have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp_top
    rw [seqEnorm_of_ne_top hp_top]
    let term : ℕ → NNReal := fun k ↦ ⟨w k * ‖f k‖, mul_nonneg (hw k).le (norm_nonneg _)⟩
    have hhas : HasSum (fun k : ℕ ↦ term k ^ p.toReal) (‖f‖₊ ^ p.toReal) := by
      rw [← NNReal.hasSum_coe]
      simp_rw [NNReal.coe_rpow, coe_nnNorm]
      exact SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hp_real f
    have htsum_nn : (∑' k : ℕ, term k ^ p.toReal) = ‖f‖₊ ^ p.toReal := hhas.tsum_eq
    have htsum_enn : ∑' k : ℕ, (ENNReal.ofReal (w k * ‖f k‖)) ^ p.toReal =
        (‖f‖₊ : ℝ≥0∞) ^ p.toReal := by
      calc ∑' k : ℕ, (ENNReal.ofReal (w k * ‖f k‖)) ^ p.toReal
          = ∑' k : ℕ, ((term k ^ p.toReal : NNReal) : ℝ≥0∞) := by
              congr 1; ext k
              rw [ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (hw k).le (norm_nonneg _)),
                ENNReal.coe_rpow_of_nonneg _ hp_real.le]
              rfl
        _ = ((∑' k : ℕ, term k ^ p.toReal : NNReal) : ℝ≥0∞) :=
            (ENNReal.coe_tsum hhas.summable).symm
        _ = ((‖f‖₊ ^ p.toReal : NNReal) : ℝ≥0∞) := by rw [htsum_nn]
        _ = (‖f‖₊ : ℝ≥0∞) ^ p.toReal := ENNReal.coe_rpow_of_nonneg _ hp_real.le
    rw [htsum_enn, ← ENNReal.rpow_mul, mul_one_div_cancel hp_real.ne', ENNReal.rpow_one]

/-- Canonical bounded linear inclusion
`S : WeightedSeqSpace 𝕂 weights hw_pos ρ →L[𝕂] lp (fun _ ↦ 𝕂) τ` mapping `(f_k) ↦ (f_k)`
whenever `tailNorm ρ' weights 0 < ⊤` (`L1356-1365`). -/
def inclusionCLM {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    {hw_pos : ∀ k, 0 < weights k} (hτ_le : τ ≤ ρ) (hτ_top : τ ≠ ∞)
    [ENNReal.HolderTriple ρ ρ' τ] (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    WeightedSeqSpace 𝕂 weights hw_pos ρ →L[𝕂] lp (fun _ : ℕ ↦ 𝕂) τ :=
  let hpt : ∀ (f : WeightedSeqSpace 𝕂 weights hw_pos ρ) (k : ℕ),
      (‖f k‖₊ : ℝ≥0∞) =
        ENNReal.ofReal ((weights k)⁻¹ * ‖f k‖) * ENNReal.ofReal |weights (0 + k)| := fun f k ↦ by
    rw [zero_add, abs_of_pos (hw_pos k),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (hw_pos k).le) (norm_nonneg _)),
      mul_right_comm, inv_mul_cancel₀ (hw_pos k).ne', one_mul,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  let hmem : ∀ f : WeightedSeqSpace 𝕂 weights hw_pos ρ, Memℓp (fun k : ℕ ↦ f k) τ := fun f ↦ by
    have hτ_pos : 0 < τ := zero_lt_one.trans_le Fact.out
    have hτ_real : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_top
    rw [memℓp_gen_iff hτ_real]
    have hbd : seqEnorm τ (fun k ↦ (‖f k‖₊ : ℝ≥0∞)) < ⊤ :=
      calc seqEnorm τ (fun k ↦ (‖f k‖₊ : ℝ≥0∞))
        _ = seqEnorm τ (fun k ↦
              ENNReal.ofReal ((weights k)⁻¹ * ‖f k‖) * ENNReal.ofReal |weights (0 + k)|) := by
              congr 1; funext k; exact hpt f k
        _ ≤ seqEnorm ρ (fun k ↦ ENNReal.ofReal ((weights k)⁻¹ * ‖f k‖)) *
              tailNorm ρ' weights 0 := seqEnorm_holder Fact.out hτ_le _ _
        _ = (‖f‖₊ : ℝ≥0∞) * tailNorm ρ' weights 0 := by rw [weightedLp_nnnorm_eq_seqEnorm]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hw_mem
    have htsum_lt : ∑' k : ℕ, (‖f k‖₊ : ℝ≥0∞) ^ τ.toReal < ⊤ := by
      have h1 := (ENNReal.rpow_lt_top_iff_of_pos hτ_real).mpr hbd
      rw [seqEnorm_of_ne_top hτ_top, ← ENNReal.rpow_mul,
        one_div_mul_cancel hτ_real.ne', ENNReal.rpow_one] at h1
      exact h1
    have hsum_bd : ∀ s : Finset ℕ,
        ∑ k ∈ s, ‖f k‖ ^ τ.toReal ≤
          ((∑' k : ℕ, (‖f k‖₊ : ℝ≥0∞) ^ τ.toReal)).toReal := by
      intro s
      have hle : (∑ k ∈ s, (‖f k‖₊ : ℝ≥0∞) ^ τ.toReal) ≤
          ∑' k : ℕ, (‖f k‖₊ : ℝ≥0∞) ^ τ.toReal := sum_le_tsum s
      have hle' := ENNReal.toReal_mono htsum_lt.ne hle
      rw [ENNReal.toReal_sum fun _ _ ↦
        ENNReal.rpow_ne_top_of_nonneg hτ_real.le ENNReal.coe_ne_top] at hle'
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) hle'
      rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnNorm]
    exact (memℓp_gen' hsum_bd).summable hτ_real
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ f k, hmem f⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    (tailNorm ρ' weights 0).toReal
    (fun f ↦ by
      have hle : (‖(⟨fun k ↦ f k, hmem f⟩ : lp (fun _ : ℕ ↦ 𝕂) τ)‖₊ : ℝ≥0∞) ≤
          tailNorm ρ' weights 0 * (‖f‖₊ : ℝ≥0∞) := by
        rw [lp_nnnorm_eq_seqEnorm]
        calc seqEnorm τ (fun k ↦ (‖f k‖₊ : ℝ≥0∞))
            = seqEnorm τ (fun k ↦
                ENNReal.ofReal ((weights k)⁻¹ * ‖f k‖) * ENNReal.ofReal |weights (0 + k)|) := by
                congr 1; funext k; exact hpt f k
          _ ≤ seqEnorm ρ (fun k ↦ ENNReal.ofReal ((weights k)⁻¹ * ‖f k‖)) *
                tailNorm ρ' weights 0 := seqEnorm_holder Fact.out hτ_le _ _
          _ = tailNorm ρ' weights 0 * (‖f‖₊ : ℝ≥0∞) := by
                rw [mul_comm, ← weightedLp_nnnorm_eq_seqEnorm]
      have hle_real := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hw_mem.ne ENNReal.coe_ne_top) hle
      simpa [ENNReal.toReal_mul] using hle_real)

@[simp]
theorem inclusionCLM_apply {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    {hw_pos : ∀ k, 0 < weights k} (hτ_le : τ ≤ ρ) (hτ_top : τ ≠ ∞)
    [ENNReal.HolderTriple ρ ρ' τ] (hw_mem : tailNorm ρ' weights 0 < ⊤)
    (f : WeightedSeqSpace 𝕂 weights hw_pos ρ) (k : ℕ) :
    inclusionCLM hτ_le hτ_top hw_mem f k = f k := by
  dsimp only [inclusionCLM]
  rfl

/-- Canonical `PilotSampleData` instantiation on `ℱ = WeightedSeqSpace 𝕂 weights hw_pos ρ` and
`𝒢 = lp (fun _ : ℕ ↦ 𝕂) τ` for `1 ≤ τ ≤ ρ < ∞` and `tailNorm ρ' weights 0 < ⊤` (`L1355-1406`). -/
def pilotSampleData {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [htr : ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    PilotSampleData 𝕂 (ℱ := WeightedSeqSpace 𝕂 weights hw_pos ρ)
      (𝒢 := lp (fun _ : ℕ ↦ 𝕂) τ) where
  u := basis hρ_top hw_pos
  v := lpBasis 𝕂 τ (hτ_le.trans_lt (lt_top_iff_ne_top.mpr hρ_top)).ne
  S := inclusionCLM hτ_le (hτ_le.trans_lt (lt_top_iff_ne_top.mpr hρ_top)).ne hw_mem
  diag k := by
    ext j
    simp only [inclusionCLM_apply, basis_basis, lpBasis_basis,
      SequenceSpace.WeightedLp.single_apply, lp.single_apply]
  weights := weights
  weights_pos := hw_pos
  weights_antitone := hw_anti
  ρ := ρ
  τ := τ
  ρ' := ρ'
  one_le_τ := Fact.out
  τ_le_ρ := hτ_le
  holderTriple := htr
  norm_domain_eq f := by
    rw [weightedLp_nnnorm_eq_seqEnorm]
    congr 1; funext k
    simp only [basis_coord]
    rw [inv_mul_eq_div, ENNReal.ofReal_div_of_pos (hw_pos k),
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  norm_target_eq g := lp_nnnorm_eq_seqEnorm g

@[simp]
theorem pilotSampleData_u {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    (pilotSampleData (𝕂 := 𝕂) hρ_top hτ_le hw_pos hw_anti hw_mem).u = basis hρ_top hw_pos := by
  dsimp only [pilotSampleData]

@[simp]
theorem pilotSampleData_v {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    (pilotSampleData (𝕂 := 𝕂) hρ_top hτ_le hw_pos hw_anti hw_mem).v =
      lpBasis 𝕂 τ (hτ_le.trans_lt (lt_top_iff_ne_top.mpr hρ_top)).ne := by
  dsimp only [pilotSampleData]

@[simp]
theorem pilotSampleData_S {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    (pilotSampleData (𝕂 := 𝕂) hρ_top hτ_le hw_pos hw_anti hw_mem).S =
      inclusionCLM hτ_le (hτ_le.trans_lt (lt_top_iff_ne_top.mpr hρ_top)).ne hw_mem := by
  dsimp only [pilotSampleData]

@[simp]
theorem pilotSampleData_weights {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    (pilotSampleData (𝕂 := 𝕂) hρ_top hτ_le hw_pos hw_anti hw_mem).weights = weights := by
  dsimp only [pilotSampleData]

@[simp]
theorem pilotSampleData_ρ {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    (pilotSampleData (𝕂 := 𝕂) hρ_top hτ_le hw_pos hw_anti hw_mem).ρ = ρ := by
  dsimp only [pilotSampleData]

@[simp]
theorem pilotSampleData_τ {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    (pilotSampleData (𝕂 := 𝕂) hρ_top hτ_le hw_pos hw_anti hw_mem).τ = τ := by
  dsimp only [pilotSampleData]

@[simp]
theorem pilotSampleData_ρ' {ρ τ ρ' : ℝ≥0∞} [Fact (1 ≤ ρ)] [Fact (1 ≤ τ)]
    (hρ_top : ρ ≠ ∞) (hτ_le : τ ≤ ρ) [ENNReal.HolderTriple ρ ρ' τ]
    (hw_pos : ∀ k, 0 < weights k) (hw_anti : Antitone weights)
    (hw_mem : tailNorm ρ' weights 0 < ⊤) :
    (pilotSampleData (𝕂 := 𝕂) hρ_top hτ_le hw_pos hw_anti hw_mem).ρ' = ρ' := by
  dsimp only [pilotSampleData]

end WeightedSeqSpace

end WeightedSeqSpace

section JointWitness

/-- Unconditional, non-degenerate joint-hypothesis witness inhabiting
`WeightedSeqSpace.pilotSampleData` with `ρ = 2`, `τ = 1`, `ρ' = 2` (`1 ≤ τ < ρ < ∞`),
strictly decreasing positive weights `weights k = (2⁻¹ : ℝ) ^ k`, finite initial tail norm,
`tailNorm 2 weights n → 0`, `eq_comp_Hick_et_al`, `isUniformlySolvable_of_tendsto_tailNorm`,
`adaptive_cost_bound`, and a nontrivial cone element with `T f ≠ 0`. -/
theorem pilotSampleData_joint_witness :
    let weights : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k
    let hw_pos : ∀ k : ℕ, 0 < weights k := fun k ↦ pow_pos (by norm_num) k
    let hw_anti : Antitone weights :=
      antitone_nat_of_succ_le fun k ↦ by
        dsimp only [weights]
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
    ∃ (hw_mem : tailNorm 2 weights 0 < ⊤),
      let p := WeightedSeqSpace.pilotSampleData (𝕂 := ℝ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        hw_pos hw_anti hw_mem
      let Λ : Set (WeightedSeqSpace ℝ weights hw_pos 2 → ℝ) :=
        Set.range (fun k : ℕ ↦ (p.u.coord k : _ → ℝ))
      Filter.Tendsto (tailNorm 2 weights) Filter.atTop (𝓝 0) ∧
        (∀ δ : ℝ, infoComp δ p.S (Metric.closedBall 0 1) Λ =
          ⨅ (n : ℕ) (_ : tailNorm 2 weights n ≤ ENNReal.ofReal δ), (n : ℕ∞)) ∧
        IsUniformlySolvable p.S (Metric.closedBall 0 1) Λ ∧
        (∀ (n₁ : ℕ) {t ε : ℝ}, 0 < t → 0 < ε →
          let T := p.basisProj (Finset.range n₁)
          ∃ A : VarAlg ℝ (WeightedSeqSpace ℝ weights hw_pos 2)
              (lp (fun _ : ℕ ↦ ℝ) 1) Λ (inflationCone T t),
            IsEpsApprox A p.S ε ∧
            (∀ f ∈ inflationCone T t, T f = 0 → A.cost f = n₁ ∧ A.eval f = 0) ∧
            ∀ f ∈ inflationCone T t, T f ≠ 0 →
              (A.cost f : ℕ∞) ≤ (n₁ : ℕ∞) +
                infoComp (ε / (7 * t * ‖T f‖)) p.S (Metric.closedBall 0 1) Λ) ∧
        (∃ f ∈ inflationCone (p.basisProj (Finset.range 1)) 2,
          p.basisProj (Finset.range 1) f ≠ 0) := by
  intro weights hw_pos hw_anti
  have hw_ofReal : ∀ k : ℕ, ENNReal.ofReal |weights k| = (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    rw [abs_of_pos (hw_pos k)]
    dsimp only [weights]
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have htail0_eq : tailNorm 2 weights 0 = ((1 - (4⁻¹ : ℝ≥0∞))⁻¹) ^ (1 / (2 : ℝ)) := by
    rw [tailNorm_def, seqEnorm_of_ne_top (by norm_num)]
    have hterm : (fun k : ℕ ↦ (ENNReal.ofReal |weights (0 + k)|) ^ (2 : ℝ≥0∞).toReal) =
        fun k : ℕ ↦ (4⁻¹ : ℝ≥0∞) ^ k := by
      ext k
      rw [zero_add, hw_ofReal k, show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← pow_mul, mul_comm k 2, pow_mul]
      congr 1; rw [← ENNReal.inv_pow]; norm_num
    rw [hterm, ENNReal.tsum_geometric, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hw_mem : tailNorm 2 weights 0 < ⊤ := by
    rw [htail0_eq]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr (by norm_num : (4⁻¹ : ℝ≥0∞) < 1)).ne'
  refine ⟨hw_mem, ?_⟩
  intro p Λ
  have htail_n : ∀ n : ℕ, tailNorm 2 weights n = (2⁻¹ : ℝ≥0∞) ^ n * tailNorm 2 weights 0 := by
    intro n
    rw [tailNorm_def, tailNorm_def, ← seqEnorm_const_mul (by norm_num : (0 : ℝ≥0∞) < 2)]
    congr 1; ext k
    rw [zero_add, hw_ofReal (n + k), hw_ofReal k, pow_add]
  have htend : Filter.Tendsto (tailNorm 2 weights) Filter.atTop (𝓝 0) := by
    rw [show tailNorm 2 weights = fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n * tailNorm 2 weights 0 from
      funext htail_n]
    have ht := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
      (Or.inr hw_mem.ne)
    rwa [zero_mul] at ht
  have hS : IsUniformlySolvable p.S (Metric.closedBall (0 : _) 1) Λ :=
    p.isUniformlySolvable_of_tendsto_tailNorm le_rfl htend
  refine ⟨htend, fun δ ↦ eq_comp_Hick_et_al p δ, hS, fun n₁ t ε ht hε ↦ ?_, ?_⟩
  · exact p.adaptive_cost_bound n₁ (Λ := Λ)
      (fun L ⟨k, hk⟩ ↦ hk ▸ (p.u.coord k).toLinearMap.isLinear) le_rfl ht hS hε
  · have hproj0 : p.basisProj (Finset.range 1) (p.u 0) = p.u 0 := by
      rw [DiagonalOperatorData.basisProj_def, GeneralSchauderBasis.proj_apply_basis_mem]
      simp
    refine ⟨p.u 0, ?_, ?_⟩
    · rw [inflationCone_def, Set.mem_ofPred_eq, hproj0]
      exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
    · rw [hproj0]
      intro h0
      have h1 : p.u.coord 0 (p.u 0) = 1 := by
        simp [coord_basis_eq_ite]
      rw [h0, map_zero] at h1
      exact one_ne_zero h1.symm

end JointWitness

end

end Papers.arxiv_2311_15767
