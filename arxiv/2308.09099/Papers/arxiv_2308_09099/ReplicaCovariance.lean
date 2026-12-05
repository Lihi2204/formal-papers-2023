module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.SmoothTruncation

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.LinearCombination

/-!
# Replica Covariance Differences and Centered Spin Vanishing Identities

This module formalizes the replica covariance differences arising along the Gaussian smart-path
interpolation for centered spin fields in the multi-species Sherrington--Kirkpatrick (MSK) model,
proves replica cancellation whenever a replica index appears once, bounds $(2k)$-th moments of
replica covariance differences by two-replica overlap moments, and computes the Gaussian covariance
of probe linear forms, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09099.replicaCovDiff`: diagonal and off-diagonal covariance differences
  $T_{\ell_1, \ell_2}$ between the quenched spin-probe linear form and independent limit Gaussians.
- `Papers.arxiv_2308_09099.pairOccCount`: number of occurrences of a replica index $\ell$ across a
  tuple of replica pairs $I : \mathrm{Fin}\, p \to \mathrm{Fin}\, n \times \mathrm{Fin}\, n$.
- `Papers.arxiv_2308_09099.sum_replica_offDiag_vanish`: Gibbs replica expectation of
  $\prod_{r=1}^p T_{I_r}$ vanishes whenever some replica index $\ell_0$ has `pairOccCount I ℓ₀ = 1`.
- `Papers.arxiv_2308_09099.replicaCovDiff_pow_gibbs_le`: bounds the $n$-replica Gibbs average of
  $T_{\ell_1, \ell_2}^{2k}$ by $4^{2k+1} \langle ((\Delta^2 \Lambda (\mathbf{R}_{12} -
  \mathbf{q}))_s)^{2k} \rangle$.
- `Papers.arxiv_2308_09099.probe_spin_linear_cov`,
  `Papers.arxiv_2308_09099.limitGaussVec_gaussian_props`,
  `Papers.arxiv_2308_09099.quenchedProbeVec_joint_props`: Gaussian laws, zero means, independence,
  and covariance differences on `smartPathJointMeasure`.

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Section 2):
- Covariance differences $T_{\ell, \ell}$ and $T_{\ell_1, \ell_2}$ (`main.tex:319-330`,
  `main.tex:369-386`): `replicaCovDiff`, `replicaCovDiff_pow_gibbs_le`, `probe_spin_linear_cov`,
  `quenchedProbeVec_joint_props`.
- Vanishing at $r = 0$ for derivative orders $< 2k$ (`main.tex:336-354`): `pairOccCount`,
  `exists_pairOccCount_le_one_of_lt`, `sum_replica_offDiag_vanish`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-! ### 1. Replica Covariance Differences and Occurrence Counts -/

section ReplicaCovDefs

/-- Diagonal ($\ell_1 = \ell_2$) and off-diagonal ($\ell_1 \ne \ell_2$) covariance differences
$T_{\ell_1, \ell_2}$ between the quenched spin-probe linear forms and independent limit Gaussians
of variance $(\Delta^2 \Lambda_N (\mathbf{1} - \mathbf{q}))_s$. -/
noncomputable def replicaCovDiff {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (species : Fin N → Fin m) (s : Fin m) (β h : ℝ) (q : Fin m → ℝ)
    (g : Fin N → Fin N → ℝ) {n : ℕ} (σs : Fin n → Fin N → Bool) (ℓ₁ ℓ₂ : Fin n) : ℝ :=
  if ℓ₁ = ℓ₂ then
    (1 / (N : ℝ)) * (∑ j : Fin N, Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j ^ 2) -
      (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
  else
    (1 / (N : ℝ)) * ∑ j : Fin N,
      Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j * centeredSpin β h g (σs ℓ₂) j

/-- Definitional unfolding of `replicaCovDiff`. -/
theorem replicaCovDiff_def {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (species : Fin N → Fin m) (s : Fin m) (β h : ℝ) (q : Fin m → ℝ)
    (g : Fin N → Fin N → ℝ) {n : ℕ} (σs : Fin n → Fin N → Bool) (ℓ₁ ℓ₂ : Fin n) :
    replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₂ =
      if ℓ₁ = ℓ₂ then
        (1 / (N : ℝ)) * (∑ j : Fin N, Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j ^ 2) -
          (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
      else
        (1 / (N : ℝ)) * ∑ j : Fin N,
          Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j * centeredSpin β h g (σs ℓ₂) j := by rfl

/-- Symmetry `T_{ℓ₁, ℓ₂} = T_{ℓ₂, ℓ₁}` of `replicaCovDiff`. -/
theorem replicaCovDiff_symm {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (species : Fin N → Fin m) (s : Fin m) (β h : ℝ) (q : Fin m → ℝ)
    (g : Fin N → Fin N → ℝ) {n : ℕ} (σs : Fin n → Fin N → Bool) (ℓ₁ ℓ₂ : Fin n) :
    replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₂ =
      replicaCovDiff Δ2 species s β h q g σs ℓ₂ ℓ₁ := by
  by_cases h12 : ℓ₁ = ℓ₂
  · subst h12; rfl
  · have h21 : ℓ₂ ≠ ℓ₁ := Ne.symm h12
    simp only [replicaCovDiff_def, h12, h21, ↓reduceIte]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Measurability of `ω ↦ replicaCovDiff Δ2 species s β h q (g ω) σs ℓ₁ ℓ₂` when all entries of
`g` are measurable. -/
theorem measurable_replicaCovDiff {m N n : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (species : Fin N → Fin m) (s : Fin m)
    (β h : ℝ) (q : Fin m → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin N → Fin N → ℝ} (hmeas_g : ∀ i j, Measurable (fun ω ↦ g ω i j))
    (σs : Fin n → Fin N → Bool) (ℓ₁ ℓ₂ : Fin n) :
    Measurable (fun ω ↦ replicaCovDiff Δ2 species s β h q (g ω) σs ℓ₁ ℓ₂) := by
  have hmf : Measurable (fun ω : Ω ↦ mskField β N (g ω)) := by
    refine Measurable.of_eval fun σ ↦ ?_
    simp only [mskField_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ((hmeas_g i j).mul_const _).mul_const _)
  have hcs : ∀ (σ : Fin N → Bool) (j : Fin N),
      Measurable (fun ω : Ω ↦ centeredSpin β h (g ω) σ j) := by
    intro σ j
    simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
    refine measurable_const.sub (Finset.measurable_sum _ fun τ _ ↦ ?_)
    have hcw : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x τ) := by
      simp only [replicaWeight_def, replicaPartition_def]
      fun_prop (disch := intro _; exact
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact (hcw.measurable.comp hmf).mul_const _
  by_cases h12 : ℓ₁ = ℓ₂
  · simp only [replicaCovDiff_def, h12, ↓reduceIte]
    exact (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((hcs _ j).pow_const 2))).sub measurable_const
  · simp only [replicaCovDiff_def, h12, ↓reduceIte]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_const.mul (hcs _ j)).mul (hcs _ j))

/-- Uniform deterministic bound `|replicaCovDiff| ≤ 5 * ∑_t Δ2 s t` for `q ∈ [0, 1]^m`. -/
theorem abs_replicaCovDiff_le {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    (species : Fin N → Fin m) (s : Fin m) (β h : ℝ)
    {q : Fin m → ℝ} (hq : q ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (g : Fin N → Fin N → ℝ) {n : ℕ} (σs : Fin n → Fin N → Bool) (ℓ₁ ℓ₂ : Fin n) :
    |replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₂| ≤ 5 * ∑ t : Fin m, Δ2 s t := by
  let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
  have hD_le : ∀ t : Fin m, Δ2 s t ≤ Dsum :=
    fun t ↦ Finset.single_le_sum (fun r _ ↦ hΔ2 s r) (Finset.mem_univ t)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases h12 : ℓ₁ = ℓ₂
  · subst h12
    simp only [replicaCovDiff_def, ↓reduceIte]
    have h1 : |(1 / (N : ℝ)) *
        ∑ j : Fin N, Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j ^ 2| ≤ 4 * Dsum := by
      have hnn : 0 ≤ (1 / (N : ℝ)) *
          ∑ j : Fin N, Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j ^ 2 :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΔ2 _ _) (sq_nonneg _))
      rw [abs_of_nonneg hnn, one_div_mul_eq_div, div_le_iff₀ hN_pos]
      calc ∑ j : Fin N, Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j ^ 2
          ≤ ∑ _j : Fin N, Dsum * 4 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hcs : centeredSpin β h g (σs ℓ₁) j ^ 2 ≤ 4 := by
              have hb := abs_centeredSpin_le_two β h g (σs ℓ₁) j
              nlinarith [sq_abs (centeredSpin β h g (σs ℓ₁) j),
                abs_nonneg (centeredSpin β h g (σs ℓ₁) j)]
            exact mul_le_mul (hD_le (species j)) hcs (sq_nonneg _)
              (Finset.sum_nonneg fun r _ ↦ hΔ2 s r)
        _ = 4 * Dsum * (N : ℝ) := by simp [nsmul_eq_mul]; ring
    have h2 : |(Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s| ≤ Dsum := by
      have hmv_nn : 0 ≤ (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
        exact Finset.sum_nonneg fun t _ ↦
          mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (sub_nonneg.mpr (hq.2 t))
      rw [abs_of_nonneg hmv_nn]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hlam1 : lamN N species t ≤ 1 := lamN_le_one N species t
      have hq0 : 0 ≤ q t := hq.1 t
      have hq1 : 1 - q t ≤ 1 := by linarith
      calc Δ2 s t * lamN N species t * (1 - q t)
          ≤ Δ2 s t * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlam1 (hΔ2 s t)) hq1
              (sub_nonneg.mpr (hq.2 t)) (mul_nonneg (hΔ2 s t) zero_le_one)
        _ = Δ2 s t := by ring
    linarith [abs_sub
      ((1 / (N : ℝ)) * ∑ j : Fin N, Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j ^ 2)
      ((Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s)]
  · simp only [replicaCovDiff_def, h12, ↓reduceIte, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
    rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]
    calc |∑ j : Fin N, Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j *
            centeredSpin β h g (σs ℓ₂) j|
        ≤ ∑ j : Fin N, |Δ2 s (species j) * centeredSpin β h g (σs ℓ₁) j *
            centeredSpin β h g (σs ℓ₂) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, Dsum * 4 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hΔ2 s (species j))]
          have hb1 := abs_centeredSpin_le_two β h g (σs ℓ₁) j
          have hb2 := abs_centeredSpin_le_two β h g (σs ℓ₂) j
          have hp : |centeredSpin β h g (σs ℓ₁) j| * |centeredSpin β h g (σs ℓ₂) j| ≤ 4 := by
            nlinarith [abs_nonneg (centeredSpin β h g (σs ℓ₁) j),
              abs_nonneg (centeredSpin β h g (σs ℓ₂) j)]
          calc Δ2 s (species j) * |centeredSpin β h g (σs ℓ₁) j| *
                |centeredSpin β h g (σs ℓ₂) j|
              = Δ2 s (species j) *
                  (|centeredSpin β h g (σs ℓ₁) j| * |centeredSpin β h g (σs ℓ₂) j|) := by ring
            _ ≤ Dsum * 4 := mul_le_mul (hD_le (species j)) hp (by positivity)
                (Finset.sum_nonneg fun r _ ↦ hΔ2 s r)
      _ = 4 * Dsum * (N : ℝ) := by simp [nsmul_eq_mul]; ring
      _ ≤ 5 * Dsum * (N : ℝ) := by
          nlinarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ hΔ2 s r]

/-- Total occurrence count of replica index `ℓ` across `p` pairs `I : Fin p → Fin n × Fin n`. -/
def pairOccCount {p n : ℕ} (I : Fin p → Fin n × Fin n) (ℓ : Fin n) : ℕ :=
  ∑ r : Fin p, ((if (I r).1 = ℓ then 1 else 0) + (if (I r).2 = ℓ then 1 else 0))

/-- Definitional unfolding of `pairOccCount`. -/
theorem pairOccCount_def {p n : ℕ} (I : Fin p → Fin n × Fin n) (ℓ : Fin n) :
    pairOccCount I ℓ =
      ∑ r : Fin p, ((if (I r).1 = ℓ then 1 else 0) + (if (I r).2 = ℓ then 1 else 0)) := by rfl

/-- At `p = 0`, every replica occurrence count is `0`. -/
@[simp]
theorem pairOccCount_zero {n : ℕ} (I : Fin 0 → Fin n × Fin n) :
    pairOccCount I = fun _ ↦ 0 := by
  ext ℓ; simp [pairOccCount_def]

/-- Appending `(i, j)` via `Fin.snoc` increments `pairOccCount` at `i` and `j`. -/
theorem pairOccCount_snoc {p n : ℕ} (I : Fin p → Fin n × Fin n) (i j : Fin n) :
    pairOccCount (Fin.snoc I (i, j)) =
      fun ℓ ↦ pairOccCount I ℓ + ((if ℓ = i then 1 else 0) + (if ℓ = j then 1 else 0)) := by
  ext ℓ
  simp only [pairOccCount_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  by_cases hi : i = ℓ <;> by_cases hj : j = ℓ <;> simp [hi, hj, eq_comm]

private lemma sum_pairOccCount {p n : ℕ} (I : Fin p → Fin n × Fin n) :
    ∑ ℓ : Fin n, pairOccCount I ℓ = 2 * p := by
  simp only [pairOccCount_def]
  rw [Finset.sum_comm]
  have hpair : ∀ r : Fin p,
      (∑ ℓ : Fin n, ((if (I r).1 = ℓ then 1 else 0) + (if (I r).2 = ℓ then 1 else 0))) = 2 :=
    fun r ↦ by simp [Finset.sum_add_distrib]
  simp_rw [hpair]
  simp [Nat.mul_comm]

/-- Every single coordinate's occurrence count is at most `2 * p`. -/
theorem pairOccCount_le_two_mul {p n : ℕ} (I : Fin p → Fin n × Fin n) (ℓ : Fin n) :
    pairOccCount I ℓ ≤ 2 * p := by
  calc pairOccCount I ℓ ≤ ∑ j : Fin n, pairOccCount I j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)
    _ = 2 * p := sum_pairOccCount I

/-- Pigeonhole principle: if `p < 2 * k`, at least one replica `ℓ₀ : Fin (2 * k)` occurs at most
once in `I`. -/
theorem exists_pairOccCount_le_one_of_lt {p k : ℕ} (hp : p < 2 * k)
    (I : Fin p → Fin (2 * k) × Fin (2 * k)) :
    ∃ ℓ₀ : Fin (2 * k), pairOccCount I ℓ₀ ≤ 1 := by
  by_contra hnot
  push Not at hnot
  have hge : ∑ _ℓ : Fin (2 * k), 2 ≤ ∑ ℓ : Fin (2 * k), pairOccCount I ℓ :=
    Finset.sum_le_sum fun ℓ _ ↦ hnot ℓ
  rw [sum_pairOccCount] at hge
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
  omega

/-- If replica `ℓ₀` appears_once across `I` (`pairOccCount I ℓ₀ = 1`), then it belongs to a single
off-diagonal factor `T_{ℓ₀, other}` (`other ≠ ℓ₀`) and the `n`-replica Gibbs average vanishes
identically because `⟨centeredSpin⟩ = 0`. -/
theorem sum_replica_offDiag_vanish {m N n p : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (species : Fin N → Fin m) (s : Fin m)
    (β h : ℝ) (q : Fin m → ℝ) (g : Fin N → Fin N → ℝ)
    (I : Fin p → Fin n × Fin n) {ℓ₀ : Fin n} (hocc : pairOccCount I ℓ₀ = 1) :
    ∑ σs : Fin n → Fin N → Bool,
      (∏ ℓ : Fin n, replicaWeight h (mskField β N g) (σs ℓ)) *
        (∏ r : Fin p, replicaCovDiff Δ2 species s β h q g σs (I r).1 (I r).2) = 0 := by
  let term : Fin p → ℕ := fun r ↦
    (if (I r).1 = ℓ₀ then 1 else 0) + (if (I r).2 = ℓ₀ then 1 else 0)
  have hsum_one : ∑ r : Fin p, term r = 1 := hocc
  have hex_r₀ : ∃ r₀ : Fin p, term r₀ = 1 ∧ ∀ r, r ≠ r₀ → term r = 0 := by
    have hne0 : ∃ r₀ ∈ (Finset.univ : Finset (Fin p)), term r₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero hall; omega
    obtain ⟨r₀, _, hr₀_ne⟩ := hne0
    have hsp := Finset.add_sum_erase Finset.univ term (Finset.mem_univ r₀)
    have hrest : ∑ r ∈ Finset.univ.erase r₀, term r = 0 := by omega
    refine ⟨r₀, by omega, fun r hr ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hrest r
      (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  obtain ⟨r₀, hr₀_one, hr_zero⟩ := hex_r₀
  let other : Fin n := if (I r₀).1 = ℓ₀ then (I r₀).2 else (I r₀).1
  have hother_ne : other ≠ ℓ₀ := by
    dsimp only [term] at hr₀_one; dsimp only [other]
    by_cases h1 : (I r₀).1 = ℓ₀
    · simp only [h1, ↓reduceIte] at hr₀_one ⊢
      intro h2; simp [h2] at hr₀_one
    · simp only [h1, ↓reduceIte]; exact h1
  have hr₀_val : ∀ σs : Fin n → Fin N → Bool,
      replicaCovDiff Δ2 species s β h q g σs (I r₀).1 (I r₀).2 =
        replicaCovDiff Δ2 species s β h q g σs ℓ₀ other := by
    intro σs; dsimp only [term] at hr₀_one; dsimp only [other]
    by_cases h1 : (I r₀).1 = ℓ₀
    · simp only [h1, ↓reduceIte]
    · have h2 : (I r₀).2 = ℓ₀ := by
        by_cases h2 : (I r₀).2 = ℓ₀
        · exact h2
        · exfalso; simp [h1, h2] at hr₀_one
      simp only [h1, ↓reduceIte]; rw [h2, replicaCovDiff_symm]
  have hr_indep : ∀ (r : Fin p), r ≠ r₀ → ∀ (σs : Fin n → Fin N → Bool) (τ : Fin N → Bool),
      replicaCovDiff Δ2 species s β h q g (Function.update σs ℓ₀ τ) (I r).1 (I r).2 =
        replicaCovDiff Δ2 species s β h q g σs (I r).1 (I r).2 := by
    intro r hr σs τ
    have hz := hr_zero r hr; dsimp only [term] at hz
    have h1 : (I r).1 ≠ ℓ₀ := by intro he; simp [he] at hz
    have h2 : (I r).2 ≠ ℓ₀ := by intro he; simp [he] at hz
    simp only [replicaCovDiff_def, Function.update_of_ne h1, Function.update_of_ne h2]
  let e : ((Fin N → Bool) × ({ℓ : Fin n // ℓ ≠ ℓ₀} → Fin N → Bool)) ≃
      (Fin n → Fin N → Bool) :=
    { toFun := fun p ℓ ↦ if hℓ : ℓ = ℓ₀ then p.1 else p.2 ⟨ℓ, hℓ⟩
      invFun := fun σs ↦ (σs ℓ₀, fun k ↦ σs k.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by simp [r.2])
      right_inv := fun σs ↦ by ext ℓ; by_cases hℓ : ℓ = ℓ₀ <;> simp [hℓ] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun rest _ ↦ ?_
  let base : Fin n → Fin N → Bool := e (fun _ ↦ false, rest)
  have he_upd : ∀ τ : Fin N → Bool, e (τ, rest) = Function.update base ℓ₀ τ := by
    intro τ; ext ℓ; by_cases hℓ : ℓ = ℓ₀ <;> simp [e, base, hℓ]
  simp_rw [he_upd]
  have hsplit : ∀ τ : Fin N → Bool,
      (∏ ℓ : Fin n, replicaWeight h (mskField β N g) (Function.update base ℓ₀ τ ℓ)) *
        (∏ r : Fin p,
          replicaCovDiff Δ2 species s β h q g (Function.update base ℓ₀ τ) (I r).1 (I r).2) =
      ((∏ ℓ ∈ Finset.univ.erase ℓ₀, replicaWeight h (mskField β N g) (base ℓ)) *
        (∏ r ∈ Finset.univ.erase r₀, replicaCovDiff Δ2 species s β h q g base (I r).1 (I r).2)) *
        (replicaWeight h (mskField β N g) τ *
          replicaCovDiff Δ2 species s β h q g (Function.update base ℓ₀ τ) ℓ₀ other) := by
    intro τ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    simp only [Function.update_self]
    have hp1 : (∏ ℓ ∈ Finset.univ.erase ℓ₀,
        replicaWeight h (mskField β N g) (Function.update base ℓ₀ τ ℓ)) =
        ∏ ℓ ∈ Finset.univ.erase ℓ₀, replicaWeight h (mskField β N g) (base ℓ) :=
      Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
    have hp2 : (∏ r ∈ Finset.univ.erase r₀,
        replicaCovDiff Δ2 species s β h q g (Function.update base ℓ₀ τ) (I r).1 (I r).2) =
        ∏ r ∈ Finset.univ.erase r₀, replicaCovDiff Δ2 species s β h q g base (I r).1 (I r).2 :=
      Finset.prod_congr rfl fun r hr ↦ hr_indep r (Finset.ne_of_mem_erase hr) base τ
    rw [hp1, hp2, hr₀_val]; ring
  simp_rw [hsplit, ← Finset.mul_sum]
  suffices h0 : (∑ τ : Fin N → Bool, replicaWeight h (mskField β N g) τ *
      replicaCovDiff Δ2 species s β h q g (Function.update base ℓ₀ τ) ℓ₀ other) = 0 by
    rw [h0, mul_zero]
  have hcov_off : ∀ τ : Fin N → Bool,
      replicaWeight h (mskField β N g) τ *
        replicaCovDiff Δ2 species s β h q g (Function.update base ℓ₀ τ) ℓ₀ other =
      (1 / (N : ℝ)) * ∑ j : Fin N,
        (Δ2 s (species j) * centeredSpin β h g (base other) j) *
          (replicaWeight h (mskField β N g) τ * centeredSpin β h g τ j) := by
    intro τ
    simp only [replicaCovDiff_def, hother_ne.symm, ↓reduceIte, Function.update_self,
      Function.update_of_ne hother_ne]
    rw [← mul_assoc, mul_comm (replicaWeight h (mskField β N g) τ) (1 / (N : ℝ)), mul_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hcov_off, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  suffices hsum_j : (∑ j : Fin N, ∑ τ : Fin N → Bool,
      (Δ2 s (species j) * centeredSpin β h g (base other) j) *
        (replicaWeight h (mskField β N g) τ * centeredSpin β h g τ j)) = 0 by
    rw [hsum_j, mul_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_replicaWeight_centeredSpin_eq_zero, mul_zero]

end ReplicaCovDefs

/-! ### 2. Overlap Decomposition and $(2k)$-th Moment Bounds for `replicaCovDiff` -/

section ReplicaCovMomentBounds

private lemma discrete_jensen_even_pow {α : Type*} [Fintype α]
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (f : α → ℝ) (k : ℕ) :
    (∑ a : α, w a * f a) ^ (2 * k) ≤ ∑ a : α, w a * (f a) ^ (2 * k) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ (2 * k)) :=
    Even.convexOn_pow ⟨k, by ring⟩
  simpa only [smul_eq_mul] using
    hconv.map_sum_le (fun a _ ↦ hw a) hw_sum (fun a _ ↦ Set.mem_univ (f a))

private lemma sum_nonneg_pow_le_card {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    (∑ i : ι, a i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i : ι, a i ^ m := by
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hsum_le : ∑ i : ι, a i ≤ (Fintype.card ι : ℝ) * a i₀ := by
    calc ∑ i : ι, a i ≤ ∑ _i : ι, a i₀ :=
          Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
      _ = (Fintype.card ι : ℝ) * a i₀ := by simp [nsmul_eq_mul]
  calc (∑ i : ι, a i) ^ m
      ≤ ((Fintype.card ι : ℝ) * a i₀) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ ha i) hsum_le m
    _ = (Fintype.card ι : ℝ) ^ m * a i₀ ^ m := mul_pow _ _ m
    _ ≤ (Fintype.card ι : ℝ) ^ m * ∑ i : ι, a i ^ m :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ pow_nonneg (ha i) m) hi₀_mem) (by positivity)

private lemma sum_centered_overlap_eq_mulVec {m N : ℕ} (hN : 0 < N)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) {species : Fin N → Fin m}
    (hlamN : ∀ t, 0 < lamN N species t) (s : Fin m) (q : Fin m → ℝ)
    (σ₁ σ₂ : Fin N → Bool) :
    (1 / (N : ℝ)) * (∑ j : Fin N,
        Δ2 s (species j) * (isingSpin (σ₁ j) * isingSpin (σ₂ j) - q (species j))) =
      (Δ2 * Matrix.diagonal (lamN N species)).mulVec
        (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s := by
  have hpart : (∑ j : Fin N,
      Δ2 s (species j) * (isingSpin (σ₁ j) * isingSpin (σ₂ j) - q (species j))) =
      ∑ t : Fin m, ∑ j ∈ speciesSet species t,
        Δ2 s (species j) * (isingSpin (σ₁ j) * isingSpin (σ₂ j) - q (species j)) := by
    rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ speciesSet_disjoint species hab),
      biUnion_speciesSet]
  rw [hpart, one_div, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcard_pos : 0 < ((speciesSet species t).card : ℝ) := by
    have hp := hlamN t; rw [lamN_def] at hp
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hN)).mp hp
  have hblock : (∑ j ∈ speciesSet species t,
      Δ2 s (species j) * (isingSpin (σ₁ j) * isingSpin (σ₂ j) - q (species j))) =
      Δ2 s t * ((speciesSet species t).card : ℝ) *
        (speciesOverlap species σ₁ σ₂ t - q t) := by
    have hrew : ∀ j ∈ speciesSet species t,
        Δ2 s (species j) * (isingSpin (σ₁ j) * isingSpin (σ₂ j) - q (species j)) =
          Δ2 s t * (isingSpin (σ₁ j) * isingSpin (σ₂ j) - q t) := by
      intro j hj; rw [mem_speciesSet_iff.mp hj]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, speciesOverlap_def]
    field_simp [hcard_pos.ne']
  rw [hblock, lamN_def]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp [hN_ne]

private lemma replicaCovDiff_diag_eq_qbar {m N n : ℕ} (hN : 0 < N)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) {species : Fin N → Fin m}
    (hlamN : ∀ t, 0 < lamN N species t) (s : Fin m) (β h : ℝ) (q : Fin m → ℝ)
    (g : Fin N → Fin N → ℝ) (σs : Fin n → Fin N → Bool) (ℓ : Fin n) :
    let w := replicaWeight h (mskField β N g)
    let Qbar : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
      (Δ2 * Matrix.diagonal (lamN N species)).mulVec
        (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s
    replicaCovDiff Δ2 species s β h q g σs ℓ ℓ =
      -2 * (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ) τ) +
        ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ * Qbar τ₁ τ₂ := by
  intro w Qbar
  obtain ⟨_, _, hw_sum⟩ := replicaWeight_bounds h (mskField β N g)
  have hws : ∑ τ : Fin N → Bool, w τ = 1 := hw_sum
  have hmag : ∀ j : Fin N,
      mskExpect β h N g (fun τ ↦ isingSpin (τ j)) = ∑ τ : Fin N → Bool, w τ * isingSpin (τ j) :=
    fun j ↦ mskExpect_eq_sum_replicaWeight β h g _
  simp only [replicaCovDiff_def, ↓reduceIte, centeredSpin_def, hmag]
  have h1 : (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s =
      (1 / (N : ℝ)) * ∑ j : Fin N, Δ2 s (species j) * (1 - q (species j)) := by
    have hself := sum_centered_overlap_eq_mulVec hN Δ2 hlamN s q (σs ℓ) (σs ℓ)
    have hspin_sq : ∀ j : Fin N, isingSpin (σs ℓ j) * isingSpin (σs ℓ j) = 1 := fun j ↦ by
      cases σs ℓ j <;> norm_num
    have hov1 : (fun t ↦ speciesOverlap species (σs ℓ) (σs ℓ) t - q t) = 1 - q := by
      ext t
      have hp := hlamN t; rw [lamN_def] at hp
      have hc : 0 < (speciesSet species t).card :=
        Nat.cast_pos.mp ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hN)).mp hp)
      simp [speciesOverlap_self species (σs ℓ) (Finset.card_pos.mp hc)]
    simp_rw [hspin_sq, hov1] at hself
    exact hself.symm
  rw [h1, ← mul_sub]
  have hterm : ∀ j : Fin N,
      Δ2 s (species j) * (isingSpin (σs ℓ j) - ∑ τ : Fin N → Bool, w τ * isingSpin (τ j)) ^ 2 -
        Δ2 s (species j) * (1 - q (species j)) =
      -2 * (∑ τ : Fin N → Bool, w τ *
          (Δ2 s (species j) * (isingSpin (σs ℓ j) * isingSpin (τ j) - q (species j)))) +
        ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ *
          (Δ2 s (species j) * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j))) := by
    intro j
    have hsq1 : isingSpin (σs ℓ j) ^ 2 = 1 := by cases σs ℓ j <;> norm_num
    have hlin1 : ∑ τ : Fin N → Bool, w τ *
        (Δ2 s (species j) * (isingSpin (σs ℓ j) * isingSpin (τ j) - q (species j))) =
        Δ2 s (species j) * isingSpin (σs ℓ j) * (∑ τ : Fin N → Bool, w τ * isingSpin (τ j)) -
          Δ2 s (species j) * q (species j) := by
      have hr1 : ∀ τ : Fin N → Bool,
          w τ * (Δ2 s (species j) * (isingSpin (σs ℓ j) * isingSpin (τ j) - q (species j))) =
          (Δ2 s (species j) * isingSpin (σs ℓ j)) * (w τ * isingSpin (τ j)) -
            (Δ2 s (species j) * q (species j)) * w τ := fun _ ↦ by ring
      simp_rw [hr1, Finset.sum_sub_distrib, ← Finset.mul_sum, hws]
      ring
    have hlin2 : ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ *
        (Δ2 s (species j) * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j))) =
        Δ2 s (species j) * (∑ τ : Fin N → Bool, w τ * isingSpin (τ j)) ^ 2 -
          Δ2 s (species j) * q (species j) := by
      set d : ℝ := Δ2 s (species j)
      set c : ℝ := d * q (species j)
      have hsub2 : ∀ τ₁ τ₂ : Fin N → Bool,
          w τ₁ * w τ₂ * (d * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j))) =
          d * ((w τ₁ * isingSpin (τ₁ j)) * (w τ₂ * isingSpin (τ₂ j))) -
            c * (w τ₁ * w τ₂) := fun _ _ ↦ by dsimp [c]; ring
      simp_rw [hsub2, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [← Finset.sum_mul, hws, mul_one, ← sq]
    rw [hlin1, hlin2]
    linear_combination Δ2 s (species j) * hsq1
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ ↦ hterm j),
    Finset.sum_add_distrib, mul_add]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  congr 1
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have heq1 : ∀ τ : Fin N → Bool,
        (∑ j : Fin N, w τ *
          (Δ2 s (species j) * (isingSpin (σs ℓ j) * isingSpin (τ j) - q (species j)))) =
        (N : ℝ) * (w τ * Qbar (σs ℓ) τ) := fun τ ↦ by
      have hs := sum_centered_overlap_eq_mulVec hN Δ2 hlamN s q (σs ℓ) τ
      have hs' : ∑ j : Fin N,
          Δ2 s (species j) * (isingSpin (σs ℓ j) * isingSpin (τ j) - q (species j)) =
          (N : ℝ) * Qbar (σs ℓ) τ := by
        dsimp only [Qbar]; rw [← hs]; field_simp [hN_ne]
      rw [← Finset.mul_sum, hs']; ring
    simp_rw [heq1, ← Finset.mul_sum]; field_simp [hN_ne]
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext τ₁; rw [Finset.sum_comm]
    have heq2 : ∀ τ₁ τ₂ : Fin N → Bool,
        (∑ j : Fin N, w τ₁ * w τ₂ *
          (Δ2 s (species j) * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j)))) =
        (N : ℝ) * (w τ₁ * w τ₂ * Qbar τ₁ τ₂) := fun τ₁ τ₂ ↦ by
      have hs := sum_centered_overlap_eq_mulVec hN Δ2 hlamN s q τ₁ τ₂
      have hs' : ∑ j : Fin N,
          Δ2 s (species j) * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j)) =
          (N : ℝ) * Qbar τ₁ τ₂ := by
        dsimp only [Qbar]; rw [← hs]; field_simp [hN_ne]
      rw [← Finset.mul_sum, hs']; ring
    simp_rw [heq2, ← Finset.mul_sum]; field_simp [hN_ne]

private lemma replicaCovDiff_offDiag_eq_qbar {m N n : ℕ} (hN : 0 < N)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) {species : Fin N → Fin m}
    (hlamN : ∀ t, 0 < lamN N species t) (s : Fin m) (β h : ℝ) (q : Fin m → ℝ)
    (g : Fin N → Fin N → ℝ) (σs : Fin n → Fin N → Bool) {ℓ₁ ℓ₂ : Fin n} (h12 : ℓ₁ ≠ ℓ₂) :
    let w := replicaWeight h (mskField β N g)
    let Qbar : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
      (Δ2 * Matrix.diagonal (lamN N species)).mulVec
        (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s
    replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₂ =
      Qbar (σs ℓ₁) (σs ℓ₂) - (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ) -
        (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₂) τ) +
        ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ * Qbar τ₁ τ₂ := by
  intro w Qbar
  obtain ⟨_, _, hw_sum⟩ := replicaWeight_bounds h (mskField β N g)
  have hws : ∑ τ : Fin N → Bool, w τ = 1 := hw_sum
  have hmag : ∀ j : Fin N,
      mskExpect β h N g (fun τ ↦ isingSpin (τ j)) = ∑ τ : Fin N → Bool, w τ * isingSpin (τ j) :=
    fun j ↦ mskExpect_eq_sum_replicaWeight β h g _
  simp only [replicaCovDiff_def, h12, ↓reduceIte, centeredSpin_def, hmag]
  have hterm : ∀ j : Fin N,
      Δ2 s (species j) *
          (isingSpin (σs ℓ₁ j) - ∑ τ : Fin N → Bool, w τ * isingSpin (τ j)) *
          (isingSpin (σs ℓ₂ j) - ∑ τ : Fin N → Bool, w τ * isingSpin (τ j)) =
      Δ2 s (species j) * (isingSpin (σs ℓ₁ j) * isingSpin (σs ℓ₂ j) - q (species j)) -
        (∑ τ : Fin N → Bool, w τ *
          (Δ2 s (species j) * (isingSpin (σs ℓ₁ j) * isingSpin (τ j) - q (species j)))) -
        (∑ τ : Fin N → Bool, w τ *
          (Δ2 s (species j) * (isingSpin (σs ℓ₂ j) * isingSpin (τ j) - q (species j)))) +
        ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ *
          (Δ2 s (species j) * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j))) := by
    intro j
    have hlin : ∀ b : ℝ, ∑ τ : Fin N → Bool, w τ *
        (Δ2 s (species j) * (b * isingSpin (τ j) - q (species j))) =
        Δ2 s (species j) * b * (∑ τ : Fin N → Bool, w τ * isingSpin (τ j)) -
          Δ2 s (species j) * q (species j) := fun b ↦ by
      have hr1 : ∀ τ : Fin N → Bool,
          w τ * (Δ2 s (species j) * (b * isingSpin (τ j) - q (species j))) =
          (Δ2 s (species j) * b) * (w τ * isingSpin (τ j)) -
            (Δ2 s (species j) * q (species j)) * w τ := fun _ ↦ by ring
      simp_rw [hr1, Finset.sum_sub_distrib, ← Finset.mul_sum, hws]
      ring
    have hlin2 : ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ *
        (Δ2 s (species j) * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j))) =
        Δ2 s (species j) * (∑ τ : Fin N → Bool, w τ * isingSpin (τ j)) ^ 2 -
          Δ2 s (species j) * q (species j) := by
      set d : ℝ := Δ2 s (species j)
      set c : ℝ := d * q (species j)
      have hsub2 : ∀ τ₁ τ₂ : Fin N → Bool,
          w τ₁ * w τ₂ * (d * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j))) =
          d * ((w τ₁ * isingSpin (τ₁ j)) * (w τ₂ * isingSpin (τ₂ j))) -
            c * (w τ₁ * w τ₂) := fun _ _ ↦ by dsimp [c]; ring
      simp_rw [hsub2, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [← Finset.sum_mul, hws, mul_one, ← sq]
    rw [hlin (isingSpin (σs ℓ₁ j)), hlin (isingSpin (σs ℓ₂ j)), hlin2]; ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub, mul_sub]
  have hA : (1 / (N : ℝ)) * ∑ j : Fin N,
      Δ2 s (species j) * (isingSpin (σs ℓ₁ j) * isingSpin (σs ℓ₂ j) - q (species j)) =
      Qbar (σs ℓ₁) (σs ℓ₂) := sum_centered_overlap_eq_mulVec hN Δ2 hlamN s q (σs ℓ₁) (σs ℓ₂)
  have hB : ∀ b : Fin N → Bool,
      (1 / (N : ℝ)) * (∑ j : Fin N, ∑ τ : Fin N → Bool, w τ *
        (Δ2 s (species j) * (isingSpin (b j) * isingSpin (τ j) - q (species j)))) =
      ∑ τ : Fin N → Bool, w τ * Qbar b τ := fun b ↦ by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1; exact sum_centered_overlap_eq_mulVec hN Δ2 hlamN s q b τ
  have hC : (1 / (N : ℝ)) * (∑ j : Fin N, ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
      w τ₁ * w τ₂ *
        (Δ2 s (species j) * (isingSpin (τ₁ j) * isingSpin (τ₂ j) - q (species j)))) =
      ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ * Qbar τ₁ τ₂ := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext τ₁; rw [Finset.sum_comm]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1; exact sum_centered_overlap_eq_mulVec hN Δ2 hlamN s q τ₁ τ₂
  rw [hA, hB (σs ℓ₁), hB (σs ℓ₂), hC]

private lemma sum_prod_weight_proj1 {N n : ℕ} {w : (Fin N → Bool) → ℝ}
    (hw_sum : ∑ σ : Fin N → Bool, w σ = 1) (ℓ : Fin n) (f : (Fin N → Bool) → ℝ) :
    (∑ σs : Fin n → Fin N → Bool, (∏ r : Fin n, w (σs r)) * f (σs ℓ)) =
      ∑ σ : Fin N → Bool, w σ * f σ := by
  let e : ((Fin N → Bool) × ({r : Fin n // r ≠ ℓ} → Fin N → Bool)) ≃
      (Fin n → Fin N → Bool) :=
    { toFun := fun p r ↦ if hr : r = ℓ then p.1 else p.2 ⟨r, hr⟩
      invFun := fun σs ↦ (σs ℓ, fun k ↦ σs k.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by simp [r.2])
      right_inv := fun σs ↦ by ext r; by_cases hr : r = ℓ <;> simp [hr] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hinner : ∀ rest : {r : Fin n // r ≠ ℓ} → Fin N → Bool,
      (∏ r : Fin n, w (e (σ, rest) r)) * f (e (σ, rest) ℓ) =
        (w σ * f σ) * ∏ r : {r : Fin n // r ≠ ℓ}, w (rest r) := by
    intro rest
    have hel : e (σ, rest) ℓ = σ := by simp [e]
    rw [hel, ← Finset.mul_prod_erase Finset.univ (fun r ↦ w (e (σ, rest) r)) (Finset.mem_univ ℓ),
      hel]
    have hsub : (∏ r ∈ Finset.univ.erase ℓ, w (e (σ, rest) r)) =
        ∏ r : {r : Fin n // r ≠ ℓ}, w (rest r) :=
      Finset.prod_bij (fun r hr ↦ ⟨r, Finset.ne_of_mem_erase hr⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by injection h)
        (fun ⟨r, hr⟩ _ ↦ ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩, rfl⟩)
        (fun r hr ↦ by simp [e, Finset.ne_of_mem_erase hr])
    rw [hsub]; ring
  simp_rw [hinner, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (_ : {r : Fin n // r ≠ ℓ}) (τ : Fin N → Bool) ↦ w τ)]
  simp only [Finset.prod_const, hw_sum, one_pow, mul_one]

private lemma sum_prod_weight_proj2 {N n : ℕ} {w : (Fin N → Bool) → ℝ}
    (hw_sum : ∑ σ : Fin N → Bool, w σ = 1) {ℓ₁ ℓ₂ : Fin n} (h12 : ℓ₁ ≠ ℓ₂)
    (F : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    (∑ σs : Fin n → Fin N → Bool, (∏ r : Fin n, w (σs r)) * F (σs ℓ₁) (σs ℓ₂)) =
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * F σ₁ σ₂ := by
  let e2 : ((Fin N → Bool) × (Fin N → Bool) ×
      ({r : Fin n // r ≠ ℓ₁ ∧ r ≠ ℓ₂} → Fin N → Bool)) ≃ (Fin n → Fin N → Bool) :=
    { toFun := fun p r ↦
        if hr1 : r = ℓ₁ then p.1 else if hr2 : r = ℓ₂ then p.2.1 else p.2.2 ⟨r, ⟨hr1, hr2⟩⟩
      invFun := fun σs ↦ (σs ℓ₁, σs ℓ₂, fun k ↦ σs k.1)
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (by simp)
        (Prod.ext (by simp [Ne.symm h12]) (funext fun r ↦ by simp [r.2.1, r.2.2]))
      right_inv := fun σs ↦ by
        ext r
        by_cases hr1 : r = ℓ₁
        · subst hr1; simp
        · by_cases hr2 : r = ℓ₂
          · subst hr2; simp [hr1]
          · simp [hr1, hr2] }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  have hinner : ∀ rest : {r : Fin n // r ≠ ℓ₁ ∧ r ≠ ℓ₂} → Fin N → Bool,
      (∏ r : Fin n, w (e2 (σ₁, σ₂, rest) r)) * F (e2 (σ₁, σ₂, rest) ℓ₁) (e2 (σ₁, σ₂, rest) ℓ₂) =
        (w σ₁ * w σ₂ * F σ₁ σ₂) * ∏ r : {r : Fin n // r ≠ ℓ₁ ∧ r ≠ ℓ₂}, w (rest r) := by
    intro rest
    have he1 : e2 (σ₁, σ₂, rest) ℓ₁ = σ₁ := by simp [e2]
    have he2 : e2 (σ₁, σ₂, rest) ℓ₂ = σ₂ := by simp [e2, Ne.symm h12]
    rw [he1, he2,
      ← Finset.mul_prod_erase Finset.univ
        (fun r ↦ w (e2 (σ₁, σ₂, rest) r)) (Finset.mem_univ ℓ₁),
      ← Finset.mul_prod_erase (Finset.univ.erase ℓ₁)
        (fun r ↦ w (e2 (σ₁, σ₂, rest) r))
        (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ ℓ₂⟩),
      he1, he2]
    have hsub : (∏ r ∈ (Finset.univ.erase ℓ₁).erase ℓ₂, w (e2 (σ₁, σ₂, rest) r)) =
        ∏ r : {r : Fin n // r ≠ ℓ₁ ∧ r ≠ ℓ₂}, w (rest r) :=
      Finset.prod_bij
        (fun r hr ↦ ⟨r, ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr),
          Finset.ne_of_mem_erase hr⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by injection h)
        (fun ⟨r, hr1, hr2⟩ _ ↦ ⟨r, Finset.mem_erase.mpr
          ⟨hr2, Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ r⟩⟩, rfl⟩)
        (fun r hr ↦ by
          have hr2 := Finset.ne_of_mem_erase hr
          have hr1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [e2, hr1, hr2])
    rw [hsub]; ring
  simp_rw [hinner, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (_ : {r : Fin n // r ≠ ℓ₁ ∧ r ≠ ℓ₂}) (τ : Fin N → Bool) ↦ w τ)]
  simp only [Finset.prod_const, hw_sum, one_pow, mul_one]

/-- Quenched $n$-replica Gibbs bound for $(T_{\ell_1, \ell_2})^{2k}$ in terms of the two-replica
centered overlap moment $\langle ((\Delta^2 \Lambda_N (\mathbf{R}_{12} - \mathbf{q}))_s)^{2k}
\rangle$. -/
theorem replicaCovDiff_pow_gibbs_le {m N n : ℕ} (hN : 0 < N)
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) {species : Fin N → Fin m}
    (hlamN : ∀ t, 0 < lamN N species t) (s : Fin m) (β h : ℝ) (q : Fin m → ℝ)
    (g : Fin N → Fin N → ℝ) (k : ℕ) (ℓ₁ ℓ₂ : Fin n) :
    let w := replicaWeight h (mskField β N g)
    let Qbar : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
      (Δ2 * Matrix.diagonal (lamN N species)).mulVec
        (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s
    ∑ σs : Fin n → Fin N → Bool,
      (∏ r : Fin n, w (σs r)) *
        (replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₂) ^ (2 * k) ≤
      (4 : ℝ) ^ (2 * k + 1) *
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Qbar σ₁ σ₂ ^ (2 * k) := by
  intro w Qbar
  obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β N g)
  have hws : ∑ σ : Fin N → Bool, w σ = 1 := hw_sum
  let M₂ : ℝ := ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Qbar σ₁ σ₂ ^ (2 * k)
  have hM₂_nn : (0 : ℝ) ≤ M₂ :=
    Finset.sum_nonneg (s := Finset.univ) fun σ₁ _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun σ₂ _ ↦
        mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂))
          (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  have hw_prod_nn : ∀ σs : Fin n → Fin N → Bool, 0 ≤ ∏ r : Fin n, w (σs r) :=
    fun σs ↦ Finset.prod_nonneg fun r _ ↦ hw_nn (σs r)
  have hw_prod_sum : ∑ σs : Fin n → Fin N → Bool, ∏ r : Fin n, w (σs r) = 1 := by
    rw [← Fintype.prod_sum (fun (_r : Fin n) (σ : Fin N → Bool) ↦ w σ)]
    simp only [Finset.prod_const, hws, one_pow]
  have hQ_double_jensen :
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ * Qbar τ₁ τ₂) ^ (2 * k) ≤ M₂ := by
    let wp : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦ w p.1 * w p.2
    have hwp_nn : ∀ p, 0 ≤ wp p := fun p ↦ mul_nonneg (hw_nn p.1) (hw_nn p.2)
    have hwp_sum : ∑ p : (Fin N → Bool) × (Fin N → Bool), wp p = 1 := by
      rw [Fintype.sum_prod_type]; simp_rw [wp, ← Finset.mul_sum, hws, mul_one]; exact hws
    have hj := discrete_jensen_even_pow hwp_nn hwp_sum (fun p ↦ Qbar p.1 p.2) k
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hj
    exact hj
  have hQ_single_jensen : ∀ σ : Fin N → Bool,
      (∑ τ : Fin N → Bool, w τ * Qbar σ τ) ^ (2 * k) ≤
        ∑ τ : Fin N → Bool, w τ * Qbar σ τ ^ (2 * k) :=
    fun σ ↦ discrete_jensen_even_pow hw_nn hws (fun τ ↦ Qbar σ τ) k
  have hpow_abs : ∀ z : ℝ, |z| ^ (2 * k) = z ^ (2 * k) := fun z ↦ by
    rw [pow_mul, sq_abs, ← pow_mul]
  have hm1 : ∀ ℓ : Fin n,
      (∑ σs : Fin n → Fin N → Bool, (∏ r : Fin n, w (σs r)) *
        (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ) τ ^ (2 * k))) = M₂ := fun ℓ ↦ by
    rw [sum_prod_weight_proj1 hws ℓ (fun σ ↦ ∑ τ : Fin N → Bool, w τ * Qbar σ τ ^ (2 * k))]
    dsimp only [M₂]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ₂ _ ↦ by ring
  by_cases h12 : ℓ₁ = ℓ₂
  · subst h12
    have hpt_diag : ∀ σs : Fin n → Fin N → Bool,
        (replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₁) ^ (2 * k) ≤
          (4 : ℝ) ^ (2 * k) *
            ((∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ ^ (2 * k)) + M₂) := by
      intro σs
      rw [replicaCovDiff_diag_eq_qbar hN Δ2 hlamN s β h q g σs ℓ₁]
      set A := ∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ
      set B := ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ * Qbar τ₁ τ₂
      have habs : |-2 * A + B| ≤ 2 * |A| + |B| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg, Nat.abs_ofNat])
      let pair : Fin 2 → ℝ := ![2 * |A|, |B|]
      have hp2 := sum_nonneg_pow_le_card pair
        (fun i ↦ by fin_cases i <;> dsimp [pair] <;> positivity) (2 * k)
      simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, pair, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_pow, hpow_abs] at hp2
      rw [← hpow_abs (-2 * A + B)]
      refine (pow_le_pow_left₀ (abs_nonneg _) habs (2 * k)).trans (hp2.trans ?_)
      have h2pow : (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ (2 * k) := by
        rw [← mul_pow]; norm_num
      have hle24 : (2 : ℝ) ^ (2 * k) ≤ (4 : ℝ) ^ (2 * k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * k)
      have hB2k_nn : 0 ≤ B ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg B) k
      calc (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) * A ^ (2 * k) + B ^ (2 * k))
          = (4 : ℝ) ^ (2 * k) * A ^ (2 * k) + (2 : ℝ) ^ (2 * k) * B ^ (2 * k) := by
            rw [mul_add, ← mul_assoc, h2pow]
        _ ≤ (4 : ℝ) ^ (2 * k) * (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ ^ (2 * k)) +
              (4 : ℝ) ^ (2 * k) * M₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (hQ_single_jensen (σs ℓ₁)) (by positivity))
              (mul_le_mul hle24 hQ_double_jensen hB2k_nn (by positivity))
        _ = (4 : ℝ) ^ (2 * k) * ((∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ ^ (2 * k)) + M₂) := by
            ring
    calc ∑ σs : Fin n → Fin N → Bool,
          (∏ r : Fin n, w (σs r)) * (replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₁) ^ (2 * k)
        ≤ ∑ σs : Fin n → Fin N → Bool, (∏ r : Fin n, w (σs r)) *
            ((4 : ℝ) ^ (2 * k) * ((∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ ^ (2 * k)) + M₂)) :=
          Finset.sum_le_sum fun σs _ ↦ mul_le_mul_of_nonneg_left (hpt_diag σs) (hw_prod_nn σs)
      _ = (4 : ℝ) ^ (2 * k) * (2 * M₂) := by
          have hpull : ∀ f : (Fin n → Fin N → Bool) → ℝ,
              (∑ σs : Fin n → Fin N → Bool,
                (∏ r : Fin n, w (σs r)) * ((4 : ℝ) ^ (2 * k) * f σs)) =
              (4 : ℝ) ^ (2 * k) * ∑ σs : Fin n → Fin N → Bool, (∏ r : Fin n, w (σs r)) * f σs :=
            fun f ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull]
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hm1 ℓ₁, ← Finset.sum_mul, hw_prod_sum, one_mul]; ring
      _ ≤ (4 : ℝ) ^ (2 * k + 1) * M₂ := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (2 * k)]
  · have hpt_off : ∀ σs : Fin n → Fin N → Bool,
        (replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₂) ^ (2 * k) ≤
          (4 : ℝ) ^ (2 * k) *
            (Qbar (σs ℓ₁) (σs ℓ₂) ^ (2 * k) +
              (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ ^ (2 * k)) +
              (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₂) τ ^ (2 * k)) + M₂) := by
      intro σs
      rw [replicaCovDiff_offDiag_eq_qbar hN Δ2 hlamN s β h q g σs h12]
      set t1 := Qbar (σs ℓ₁) (σs ℓ₂)
      set t2 := ∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ
      set t3 := ∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₂) τ
      set t4 := ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, w τ₁ * w τ₂ * Qbar τ₁ τ₂
      have habs : |t1 - t2 - t3 + t4| ≤ |t1| + |t2| + |t3| + |t4| :=
        (abs_add_le _ _).trans (add_le_add_left
          ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
      let quad : Fin 4 → ℝ := ![|t1|, |t2|, |t3|, |t4|]
      have hp4 := sum_nonneg_pow_le_card quad
        (fun i ↦ by fin_cases i <;> dsimp [quad] <;> positivity) (2 * k)
      have hsum4 : ∑ i : Fin 4, quad i = |t1| + |t2| + |t3| + |t4| := by
        simp [Fin.sum_univ_four, quad]
      have hsum4_pow : ∑ i : Fin 4, quad i ^ (2 * k) =
          t1 ^ (2 * k) + t2 ^ (2 * k) + t3 ^ (2 * k) + t4 ^ (2 * k) := by
        simp [Fin.sum_univ_four, quad, hpow_abs]
      rw [Fintype.card_fin, Nat.cast_ofNat, hsum4, hsum4_pow] at hp4
      rw [← hpow_abs (t1 - t2 - t3 + t4)]
      refine (pow_le_pow_left₀ (abs_nonneg _) habs (2 * k)).trans (hp4.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add le_rfl (hQ_single_jensen (σs ℓ₁)))
          (hQ_single_jensen (σs ℓ₂))) hQ_double_jensen) (by positivity)
    calc ∑ σs : Fin n → Fin N → Bool,
          (∏ r : Fin n, w (σs r)) * (replicaCovDiff Δ2 species s β h q g σs ℓ₁ ℓ₂) ^ (2 * k)
        ≤ ∑ σs : Fin n → Fin N → Bool, (∏ r : Fin n, w (σs r)) *
            ((4 : ℝ) ^ (2 * k) *
              (Qbar (σs ℓ₁) (σs ℓ₂) ^ (2 * k) +
                (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₁) τ ^ (2 * k)) +
                (∑ τ : Fin N → Bool, w τ * Qbar (σs ℓ₂) τ ^ (2 * k)) + M₂)) :=
          Finset.sum_le_sum fun σs _ ↦ mul_le_mul_of_nonneg_left (hpt_off σs) (hw_prod_nn σs)
      _ = (4 : ℝ) ^ (2 * k + 1) * M₂ := by
          have hpull : ∀ f : (Fin n → Fin N → Bool) → ℝ,
              (∑ σs : Fin n → Fin N → Bool,
                (∏ r : Fin n, w (σs r)) * ((4 : ℝ) ^ (2 * k) * f σs)) =
              (4 : ℝ) ^ (2 * k) * ∑ σs : Fin n → Fin N → Bool, (∏ r : Fin n, w (σs r)) * f σs :=
            fun f ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hpull]
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [sum_prod_weight_proj2 hws h12 (fun σ₁ σ₂ ↦ Qbar σ₁ σ₂ ^ (2 * k)),
            hm1 ℓ₁, hm1 ℓ₂, ← Finset.sum_mul, hw_prod_sum, one_mul, pow_succ]
          dsimp only [M₂]; ring

end ReplicaCovMomentBounds

/-! ### 3. Gaussian Law and Covariance of Quenched Probe-Spin Linear Forms -/

section ProbeSpinLinearCov

/-- Under the marginal law `P.map η` of an `IsMskProbe`, the quenched linear form
`y ↦ (ℓ ↦ N^{-1/2} ∑_j y_j * centeredSpin β h g₀ (σs ℓ) j)` is a centered Gaussian vector with
covariance `N⁻¹ ∑_j Δ2 s (species j) * centeredSpin(σs ℓ₁)_j * centeredSpin(σs ℓ₂)_j`. -/
theorem probe_spin_linear_cov {m N n : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    [IsProbabilityMeasure P] (hprobe : IsMskProbe Δ2 species s P g η)
    (β h : ℝ) (g₀ : Fin N → Fin N → ℝ) (σs : Fin n → Fin N → Bool) :
    let P_η := P.map η
    let u_fn : (Fin N → ℝ) → (Fin n → ℝ) := fun y ℓ ↦
      (1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β h g₀ (σs ℓ) j
    HasGaussianLaw u_fn P_η ∧
      (∀ ℓ : Fin n, ∫ y, u_fn y ℓ ∂P_η = 0) ∧
      (∀ ℓ₁ ℓ₂ : Fin n, ∫ y, u_fn y ℓ₁ * u_fn y ℓ₂ ∂P_η =
        (1 / (N : ℝ)) * ∑ j : Fin N,
          Δ2 s (species j) * centeredSpin β h g₀ (σs ℓ₁) j * centeredSpin β h g₀ (σs ℓ₂) j) := by
  intro P_η u_fn
  obtain ⟨hmeas_η, hind_η, hlaw_η, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  have hη_meas : Measurable η := Measurable.of_eval hmeas_η
  have hη_gauss : HasGaussianLaw η P :=
    hind_η.hasGaussianLaw fun j ↦ (hlaw_η j).hasGaussianLaw
  have hid_gauss : HasGaussianLaw (id : (Fin N → ℝ) → (Fin N → ℝ)) P_η :=
    ⟨aemeasurable_id, by rw [Measure.map_id]; exact hη_gauss.isGaussian_map⟩
  let L : (Fin N → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toLinearMap :=
        { toFun := u_fn
          map_add' := fun x y ↦ by
            ext ℓ; simp only [u_fn, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
          map_smul' := fun c x ↦ by
            ext ℓ; simp only [u_fn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring }
      cont := by
        refine continuous_pi fun ℓ ↦ continuous_const.mul ?_
        fun_prop }
  have hu_gauss : HasGaussianLaw u_fn P_η := hid_gauss.map_fun L
  have hint_j : ∀ j : Fin N, Integrable (fun ω ↦ η ω j) P :=
    fun j ↦ (hlaw_η j).hasGaussianLaw.integrable
  have hmean_j : ∀ j : Fin N, ∫ ω, η ω j ∂P = 0 := fun j ↦ by
    rw [(hlaw_η j).integral_eq, integral_id_gaussianReal]
  have hsq_j : ∀ j : Fin N, ∫ ω, (η ω j) ^ 2 ∂P = Δ2 s (species j) := fun j ↦ by
    have hmap : ∫ ω, (η ω j) ^ 2 ∂P =
        ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (Real.toNNReal (Δ2 s (species j))) := by
      rw [← (hlaw_η j).map_eq, integral_map (hlaw_η j).aemeasurable (by fun_prop)]
    rw [hmap, integral_sq_gaussianReal_zero, Real.coe_toNNReal _ (hΔ2 _ _)]
  have hprod_ij : ∀ i j : Fin N, Integrable (fun ω ↦ η ω i * η ω j) P := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have heq : (fun ω ↦ η ω i * η ω i) = fun ω ↦ (η ω i) ^ 2 := by ext ω; ring
      rw [heq]
      exact (((hlaw_η i).hasGaussianLaw).memLp (p := (2 : ℝ≥0∞))
        (by simp)).integrable_norm_pow' |>.congr (ae_of_all _ fun _ ↦ by simp)
    · exact (hind_η.indepFun hij).integrable_mul (hint_j i) (hint_j j)
  have hcov_ij : ∀ i j : Fin N,
      ∫ ω, η ω i * η ω j ∂P = if i = j then Δ2 s (species j) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]; exact hsq_j i
    · simp only [hij, ↓reduceIte]
      rw [(hind_η.indepFun hij).integral_fun_mul_eq_mul_integral
        (hint_j i).aestronglyMeasurable (hint_j j).aestronglyMeasurable,
        hmean_j i, hmean_j j, mul_zero]
  refine ⟨hu_gauss, fun ℓ ↦ ?_, fun ℓ₁ ℓ₂ ↦ ?_⟩
  · dsimp only [P_η]
    have hcont_ℓ : Continuous (fun y : Fin N → ℝ ↦ u_fn y ℓ) :=
      (continuous_apply ℓ).comp L.continuous
    rw [integral_map hη_meas.aemeasurable hcont_ℓ.aestronglyMeasurable]
    dsimp only [u_fn]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hint_j j).mul_const _]
    have hz : ∑ j : Fin N, ∫ ω, η ω j * centeredSpin β h g₀ (σs ℓ) j ∂P = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [integral_mul_const, hmean_j j, zero_mul]
    rw [hz, mul_zero]
  · dsimp only [P_η]
    have hcont_prod : Continuous (fun y : Fin N → ℝ ↦ u_fn y ℓ₁ * u_fn y ℓ₂) :=
      ((continuous_apply ℓ₁).comp L.continuous).mul ((continuous_apply ℓ₂).comp L.continuous)
    rw [integral_map hη_meas.aemeasurable hcont_prod.aestronglyMeasurable]
    have hexp : ∀ ω : Ω, u_fn (η ω) ℓ₁ * u_fn (η ω) ℓ₂ =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          (centeredSpin β h g₀ (σs ℓ₁) i * centeredSpin β h g₀ (σs ℓ₂) j) *
            (η ω i * η ω j) := by
      intro ω; dsimp only [u_fn]
      have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (by positivity)
      calc ((1 / Real.sqrt N) * ∑ i : Fin N, η ω i * centeredSpin β h g₀ (σs ℓ₁) i) *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β h g₀ (σs ℓ₂) j)
          = ((1 / Real.sqrt N) * (1 / Real.sqrt N)) *
              ((∑ i : Fin N, η ω i * centeredSpin β h g₀ (σs ℓ₁) i) *
                (∑ j : Fin N, η ω j * centeredSpin β h g₀ (σs ℓ₂) j)) := by ring
        _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
              (centeredSpin β h g₀ (σs ℓ₁) i * centeredSpin β h g₀ (σs ℓ₂) j) *
                (η ω i * η ω j) := by
              rw [one_div_mul_one_div_rev, hsq, Finset.sum_mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hprod_ij i j).const_mul _]
    congr 1
    simp_rw [integral_finsetSum _ fun j _ ↦ (hprod_ij _ j).const_mul _,
      integral_const_mul, hcov_ij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

private lemma stdGaussianPi_indep_and_law (n : ℕ) :
    iIndepFun (fun (j : Fin n) (z : Fin n → ℝ) ↦ z j)
        (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) ∧
      ∀ j : Fin n, HasLaw (fun z : Fin n → ℝ ↦ z j) (gaussianReal 0 1)
        (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) :=
  ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq⟩⟩

/-- Quenched probe-spin linear vector `(1 / √N) ∑_j y_j * centeredSpin β' h g₀ (σs ℓ) j` on the
joint `(y, z)` sample space `(Fin N → ℝ) × (Fin n → ℝ)`. -/
noncomputable def quenchedProbeVec {N n : ℕ} (β' h : ℝ) (g₀ : Fin N → Fin N → ℝ)
    (σs : Fin n → Fin N → Bool) (p : (Fin N → ℝ) × (Fin n → ℝ)) (ℓ : Fin n) : ℝ :=
  (1 / Real.sqrt N) * ∑ j : Fin N, p.1 j * centeredSpin β' h g₀ (σs ℓ) j

@[simp]
theorem quenchedProbeVec_apply {N n : ℕ} (β' h : ℝ) (g₀ : Fin N → Fin N → ℝ)
    (σs : Fin n → Fin N → Bool) (p : (Fin N → ℝ) × (Fin n → ℝ)) (ℓ : Fin n) :
    quenchedProbeVec β' h g₀ σs p ℓ =
      (1 / Real.sqrt N) * ∑ j : Fin N, p.1 j * centeredSpin β' h g₀ (σs ℓ) j := by rfl

/-- Limit independent Gaussian vector `z_ℓ * σ₀` on `(Fin N → ℝ) × (Fin n → ℝ)`. -/
def limitGaussVec {N n : ℕ} (σ₀ : ℝ) (p : (Fin N → ℝ) × (Fin n → ℝ)) (ℓ : Fin n) : ℝ :=
  p.2 ℓ * σ₀

@[simp]
theorem limitGaussVec_apply {N n : ℕ} (σ₀ : ℝ) (p : (Fin N → ℝ) × (Fin n → ℝ)) (ℓ : Fin n) :
    limitGaussVec σ₀ p ℓ = p.2 ℓ * σ₀ := by rfl

/-- Product measure `P_η.prod (N(0, 1)^{\otimes n})` carrying the smart-path endpoints. -/
noncomputable def smartPathJointMeasure {N n : ℕ} (P_η : Measure (Fin N → ℝ)) :
    Measure ((Fin N → ℝ) × (Fin n → ℝ)) :=
  P_η.prod (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))

/-- Definitional unfolding of `smartPathJointMeasure`. -/
theorem smartPathJointMeasure_def {N n : ℕ} (P_η : Measure (Fin N → ℝ)) :
    smartPathJointMeasure (n := n) P_η =
      P_η.prod (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) := by rfl

/-- When `P_η` is a probability measure, so is `smartPathJointMeasure P_η`. -/
instance instIsProbabilityMeasureSmartPathJoint {N n : ℕ} (P_η : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P_η] : IsProbabilityMeasure (smartPathJointMeasure (n := n) P_η) := by
  rw [smartPathJointMeasure_def]; infer_instance

/-- Gaussian law, zero mean, and diagonal covariance `σ₀^2 δ_{ℓ₁, ℓ₂}` of `limitGaussVec σ₀` under
`smartPathJointMeasure P_η`. -/
theorem limitGaussVec_gaussian_props {N n : ℕ} (P_η : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P_η] (σ₀ : ℝ) :
    let P_ηξ := smartPathJointMeasure (n := n) P_η
    HasGaussianLaw (limitGaussVec (N := N) (n := n) σ₀) P_ηξ ∧
      (∀ ℓ : Fin n, ∫ p, limitGaussVec (N := N) (n := n) σ₀ p ℓ ∂P_ηξ = 0) ∧
      (∀ ℓ₁ ℓ₂ : Fin n,
        ∫ p, limitGaussVec (N := N) (n := n) σ₀ p ℓ₁ *
          limitGaussVec (N := N) (n := n) σ₀ p ℓ₂ ∂P_ηξ =
          if ℓ₁ = ℓ₂ then σ₀ ^ 2 else 0) := by
  intro P_ηξ
  let P_ξ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  obtain ⟨hind_ξ, hlaw_ξ⟩ := stdGaussianPi_indep_and_law n
  have hid_ξ : HasGaussianLaw (id : (Fin n → ℝ) → (Fin n → ℝ)) P_ξ :=
    hind_ξ.hasGaussianLaw fun ℓ ↦ (hlaw_ξ ℓ).hasGaussianLaw
  let Lv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toLinearMap :=
        { toFun := fun z ℓ ↦ z ℓ * σ₀
          map_add' := fun a b ↦ by ext ℓ; simp [add_mul]
          map_smul' := fun c a ↦ by ext ℓ; simp [mul_assoc] }
      cont := continuous_pi fun ℓ ↦ (continuous_apply ℓ).mul continuous_const }
  have hv_ξ : HasGaussianLaw Lv P_ξ := hid_ξ.map_fun Lv
  have hmap_snd : P_ηξ.map Prod.snd = P_ξ := by
    dsimp only [P_ηξ, smartPathJointMeasure]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hv_gauss : HasGaussianLaw (limitGaussVec (N := N) (n := n) σ₀) P_ηξ := by
    refine ⟨(Lv.continuous.measurable.comp measurable_snd).aemeasurable, ?_⟩
    have heq : P_ηξ.map (limitGaussVec (N := N) (n := n) σ₀) = P_ξ.map Lv := by
      rw [← hmap_snd, Measure.map_map Lv.continuous.measurable measurable_snd]; rfl
    rw [heq]; exact hv_ξ.isGaussian_map
  refine ⟨hv_gauss, fun ℓ ↦ ?_, fun ℓ₁ ℓ₂ ↦ ?_⟩
  · have hint : Integrable (fun z : Fin n → ℝ ↦ z ℓ * σ₀) P_ξ :=
      ((hlaw_ξ ℓ).hasGaussianLaw.integrable).mul_const σ₀
    dsimp only [P_ηξ, smartPathJointMeasure, limitGaussVec]
    rw [MeasureTheory.integral_prod _ (hint.comp_snd P_η)]
    simp only [integral_const, smul_eq_mul]
    rw [integral_mul_const, (hlaw_ξ ℓ).integral_eq, integral_id_gaussianReal, zero_mul, mul_zero]
  · have hint_z : ∀ ℓ, Integrable (fun z : Fin n → ℝ ↦ z ℓ) P_ξ :=
      fun ℓ ↦ (hlaw_ξ ℓ).hasGaussianLaw.integrable
    by_cases h12 : ℓ₁ = ℓ₂
    · subst h12; simp only [↓reduceIte]
      have hint : Integrable (fun z : Fin n → ℝ ↦ (z ℓ₁ * σ₀) * (z ℓ₁ * σ₀)) P_ξ := by
        have heq : (fun z : Fin n → ℝ ↦ (z ℓ₁ * σ₀) * (z ℓ₁ * σ₀)) =
            fun z ↦ σ₀ ^ 2 * (z ℓ₁) ^ 2 := by ext z; ring
        rw [heq]
        exact ((((hlaw_ξ ℓ₁).hasGaussianLaw).memLp (p := (2 : ℝ≥0∞))
          (by simp)).integrable_norm_pow' |>.congr (ae_of_all _ fun _ ↦ by simp)).const_mul _
      dsimp only [P_ηξ, smartPathJointMeasure, limitGaussVec]
      rw [MeasureTheory.integral_prod _ (hint.comp_snd P_η)]
      simp only [integral_const, probReal_univ, one_smul]
      have heq : (fun z : Fin n → ℝ ↦ (z ℓ₁ * σ₀) * (z ℓ₁ * σ₀)) =
          fun z ↦ σ₀ ^ 2 * (z ℓ₁) ^ 2 := by ext z; ring
      rw [heq, integral_const_mul]
      have hsq : ∫ z : Fin n → ℝ, (z ℓ₁) ^ 2 ∂P_ξ = 1 := by
        have hm := (hlaw_ξ ℓ₁).map_eq
        calc ∫ z : Fin n → ℝ, (z ℓ₁) ^ 2 ∂P_ξ
            = ∫ x : ℝ, x ^ 2 ∂(P_ξ.map (fun z ↦ z ℓ₁)) :=
              (integral_map (hlaw_ξ ℓ₁).aemeasurable
                ((continuous_pow 2).aestronglyMeasurable)).symm
          _ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by rw [hm]
          _ = 1 := by rw [integral_sq_gaussianReal_zero]; norm_num
      rw [hsq, mul_one]
    · simp only [h12, ↓reduceIte]
      have hint : Integrable (fun z : Fin n → ℝ ↦ (z ℓ₁ * σ₀) * (z ℓ₂ * σ₀)) P_ξ := by
        have heq : (fun z : Fin n → ℝ ↦ (z ℓ₁ * σ₀) * (z ℓ₂ * σ₀)) =
            fun z ↦ σ₀ ^ 2 * (z ℓ₁ * z ℓ₂) := by ext z; ring
        rw [heq]
        exact ((hind_ξ.indepFun h12).integrable_mul (hint_z ℓ₁) (hint_z ℓ₂)).const_mul _
      dsimp only [P_ηξ, smartPathJointMeasure, limitGaussVec]
      rw [MeasureTheory.integral_prod _ (hint.comp_snd P_η)]
      simp only [integral_const, probReal_univ, one_smul]
      have heq : (fun z : Fin n → ℝ ↦ (z ℓ₁ * σ₀) * (z ℓ₂ * σ₀)) =
          fun z ↦ σ₀ ^ 2 * (z ℓ₁ * z ℓ₂) := by ext z; ring
      rw [heq, integral_const_mul,
        (hind_ξ.indepFun h12).integral_fun_mul_eq_mul_integral
          (hint_z ℓ₁).aestronglyMeasurable (hint_z ℓ₂).aestronglyMeasurable,
        (hlaw_ξ ℓ₁).integral_eq, integral_id_gaussianReal, zero_mul, mul_zero]

/-- Joint Gaussian law, zero mean, independence from `limitGaussVec σ₀`, and covariance difference
`replicaCovDiff` for `quenchedProbeVec` on `smartPathJointMeasure (P.map η)`. -/
theorem quenchedProbeVec_joint_props {m N n : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b)
    {species : Fin N → Fin m} {s : Fin m}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hprobe : IsMskProbe Δ2 species s P g η)
    (β' h σ₀ : ℝ) {q : Fin m → ℝ}
    (hσ₀_sq : σ₀ ^ 2 = (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s)
    (g₀ : Fin N → Fin N → ℝ) (σs : Fin n → Fin N → Bool) :
    let P_ηξ := smartPathJointMeasure (n := n) (P.map η)
    HasGaussianLaw (quenchedProbeVec β' h g₀ σs) P_ηξ ∧
      (∀ ℓ : Fin n, ∫ p, quenchedProbeVec β' h g₀ σs p ℓ ∂P_ηξ = 0) ∧
      IndepFun (quenchedProbeVec β' h g₀ σs) (limitGaussVec (N := N) (n := n) σ₀) P_ηξ ∧
      (∀ ℓ₁ ℓ₂ : Fin n,
        (∫ p, quenchedProbeVec β' h g₀ σs p ℓ₁ * quenchedProbeVec β' h g₀ σs p ℓ₂ ∂P_ηξ) -
          (∫ p, limitGaussVec (N := N) (n := n) σ₀ p ℓ₁ *
            limitGaussVec (N := N) (n := n) σ₀ p ℓ₂ ∂P_ηξ) =
        replicaCovDiff Δ2 species s β' h q g₀ σs ℓ₁ ℓ₂) := by
  intro P_ηξ
  let P_η := P.map η
  let P_ξ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hη_meas : Measurable η :=
    Measurable.of_eval ((isMskProbe_def Δ2 species s P g η).mp hprobe).1
  have : IsProbabilityMeasure P_η :=
    (Measure.isProbabilityMeasure_map_iff hη_meas.aemeasurable).mpr ‹_›
  obtain ⟨hu_η, hmean_η, hcov_η⟩ := probe_spin_linear_cov hΔ2 hprobe β' h g₀ σs
  obtain ⟨_, _, hv_cov⟩ := limitGaussVec_gaussian_props (N := N) (n := n) P_η σ₀
  have hu_cont : Continuous (fun y : Fin N → ℝ ↦
      (fun ℓ : Fin n ↦
        (1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h g₀ (σs ℓ) j)) := by
    refine continuous_pi fun ℓ ↦ continuous_const.mul ?_
    fun_prop
  have hmap_fst : P_ηξ.map Prod.fst = P_η := by
    dsimp only [P_ηξ, smartPathJointMeasure, P_η]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hu_gauss : HasGaussianLaw (quenchedProbeVec β' h g₀ σs) P_ηξ := by
    refine ⟨(hu_cont.measurable.comp measurable_fst).aemeasurable, ?_⟩
    have heq : P_ηξ.map (quenchedProbeVec β' h g₀ σs) = P_η.map (fun y ℓ ↦
        (1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h g₀ (σs ℓ) j) := by
      rw [← hmap_fst, Measure.map_map hu_cont.measurable measurable_fst]; rfl
    rw [heq]; exact hu_η.isGaussian_map
  have hfst_snd : IndepFun (Prod.fst : (Fin N → ℝ) × (Fin n → ℝ) → Fin N → ℝ) Prod.snd P_ηξ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    have h1 : (Prod.fst : (Fin N → ℝ) × (Fin n → ℝ) → Fin N → ℝ) ⁻¹' A = A ×ˢ Set.univ := by
      ext p; simp
    have h2 : (Prod.snd : (Fin N → ℝ) × (Fin n → ℝ) → Fin n → ℝ) ⁻¹' B = Set.univ ×ˢ B := by
      ext p; simp
    have h3 : (A ×ˢ (Set.univ : Set (Fin n → ℝ))) ∩ ((Set.univ : Set (Fin N → ℝ)) ×ˢ B) =
        A ×ˢ B := by ext p; simp
    dsimp only [P_ηξ, smartPathJointMeasure, P_η]
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [measure_univ]
  have huv_indep : IndepFun (quenchedProbeVec β' h g₀ σs)
      (limitGaussVec (N := N) (n := n) σ₀) P_ηξ :=
    hfst_snd.comp hu_cont.measurable
      (continuous_pi fun ℓ ↦ (continuous_apply ℓ).mul continuous_const).measurable
  refine ⟨hu_gauss, fun ℓ ↦ ?_, huv_indep, fun ℓ₁ ℓ₂ ↦ ?_⟩
  · have hint : Integrable (fun y : Fin N → ℝ ↦
        (1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h g₀ (σs ℓ) j) P_η :=
      (hu_η.eval ℓ).integrable
    dsimp only [P_ηξ, smartPathJointMeasure, quenchedProbeVec]
    rw [MeasureTheory.integral_prod _ (hint.comp_fst P_ξ)]
    simp only [integral_const, probReal_univ, one_smul]
    exact hmean_η ℓ
  · have h1_2 : MemLp (fun y : Fin N → ℝ ↦
        (1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h g₀ (σs ℓ₁) j) 2 P_η :=
      (hu_η.eval ℓ₁).memLp (by simp)
    have h2_2 : MemLp (fun y : Fin N → ℝ ↦
        (1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h g₀ (σs ℓ₂) j) 2 P_η :=
      (hu_η.eval ℓ₂).memLp (by simp)
    have hint : Integrable (fun y : Fin N → ℝ ↦
        ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h g₀ (σs ℓ₁) j) *
        ((1 / Real.sqrt N) * ∑ j : Fin N, y j * centeredSpin β' h g₀ (σs ℓ₂) j)) P_η :=
      h1_2.integrable_mul h2_2
    have hcu : ∫ p, quenchedProbeVec β' h g₀ σs p ℓ₁ * quenchedProbeVec β' h g₀ σs p ℓ₂ ∂P_ηξ =
        (1 / (N : ℝ)) * ∑ j : Fin N,
          Δ2 s (species j) * centeredSpin β' h g₀ (σs ℓ₁) j *
            centeredSpin β' h g₀ (σs ℓ₂) j := by
      dsimp only [P_ηξ, smartPathJointMeasure, quenchedProbeVec]
      rw [MeasureTheory.integral_prod _ (hint.comp_fst P_ξ)]
      simp only [integral_const, probReal_univ, one_smul]
      exact hcov_η ℓ₁ ℓ₂
    rw [hcu, hv_cov]
    by_cases h12 : ℓ₁ = ℓ₂
    · subst h12; simp only [replicaCovDiff_def, ↓reduceIte, hσ₀_sq]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [replicaCovDiff_def, h12]

end ProbeSpinLinearCov

end Papers.arxiv_2308_09099
