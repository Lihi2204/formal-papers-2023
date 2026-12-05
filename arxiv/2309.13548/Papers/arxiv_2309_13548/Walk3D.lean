module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on
   Multi-Equations Quantum Claw Finding", arXiv:2309.13548, https://arxiv.org/abs/2309.13548,
   DOI: https://doi.org/10.1007/s11128-023-03877-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13548.WalkOrbits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 3D Eigenbasis of Ambainis's Quantum Walk

Exact diagonalization of Ambainis's quantum walk `walkStep` on its 3-dimensional invariant
subspace `span{|A₀⟩, |A₁⟩, |A₂⟩}`, yielding the orthonormal eigenbasis
`{walkUniform, walkEigPlus, walkEigMinus}` with eigenvalues `1, exp(±i θ(m, r))`.

## Main definitions

* `Papers.«arxiv-2309.13548».walkBasisP`, `walkBasisQ`: explicit real orthonormal basis of the
  2D complement `walkUniform^⊥ ∩ span{|A₀⟩, |A₁⟩, |A₂⟩}`.
* `Papers.«arxiv-2309.13548».walkEigPlus`, `walkEigMinus`: explicit unit eigenvectors of
  `walkStep` with eigenvalues `exp (i θ)` and `exp (-i θ)`.

## Main results

* `Papers.«arxiv-2309.13548».walkStep_walkUniform`, `walkStep_walkEigPlus`,
  `walkStep_walkEigMinus`, `walkStep_pow_walkUniform`, `walkStep_pow_walkEigPlus`,
  `walkStep_pow_walkEigMinus`: exact eigenbasis action of `walkStep` and its iterates.
* `Papers.«arxiv-2309.13548».orbitVec2_eq_eigDecomp`: exact expansion of the marked orbit
  vector `|A₂⟩` in `{walkUniform, walkEigPlus, walkEigMinus}`.
-/

public section

namespace Papers.arxiv_2309_13548

open Finset Real

section Walk3D

variable {α : Type*} [DecidableEq α]

/-- Explicit real unit vector `p` in `walkUniform^⊥ ∩ span{A₀, A₁, A₂}` aligned with `|A₂⟩`. -/
noncomputable def walkBasisP (J : Finset α) (r : ℕ) (jStar : α) :
    EuclideanSpace ℂ (WalkVertex J r) :=
  ((-(Real.sqrt ((r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) /
      ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)))) : ℝ) : ℂ) • orbitVec0 J r jStar +
  ((-(Real.sqrt ((r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)))) : ℝ) : ℂ) •
    orbitVec1 J r jStar +
  ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec2 J r jStar

/-- Explicit real unit vector `q` orthogonal to both `walkUniform` and `walkBasisP`. -/
noncomputable def walkBasisQ (J : Finset α) (r : ℕ) (jStar : α) :
    EuclideanSpace ℂ (WalkVertex J r) :=
  ((Real.sqrt (1 / ((J.card - r : ℕ) : ℝ)) : ℝ) : ℂ) • orbitVec0 J r jStar +
  ((-(Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ))) : ℝ) : ℂ) •
    orbitVec1 J r jStar

/-- Unit eigenvector `e₊ = (p + i q) / √2` of `walkStep` with eigenvalue `exp (i θ)`. -/
noncomputable def walkEigPlus (J : Finset α) (r : ℕ) (jStar : α) :
    EuclideanSpace ℂ (WalkVertex J r) :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (walkBasisP J r jStar + Complex.I • walkBasisQ J r jStar)

/-- Unit eigenvector `e₋ = (p - i q) / √2` of `walkStep` with eigenvalue `exp (-i θ)`. -/
noncomputable def walkEigMinus (J : Finset α) (r : ℕ) (jStar : α) :
    EuclideanSpace ℂ (WalkVertex J r) :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (walkBasisP J r jStar - Complex.I • walkBasisQ J r jStar)

theorem walkEigPlus_apply_of_mem_orbitSet2 (J : Finset α) (r : ℕ) (jStar : α)
    {v : WalkVertex J r} (hv : v ∈ orbitSet2 J r jStar) :
    (walkEigPlus J r jStar).ofLp v =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ)) := by
  have h0 := orbitVec0_apply_of_mem_orbitSet2 J r jStar hv
  have h1 := orbitVec1_apply_of_mem_orbitSet2 J r jStar hv
  have h2 : (orbitVec2 J r jStar).ofLp v = ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ) := by
    rw [orbitVec2_eq_finsetUniform, finsetUniform_apply]; simp [hv]
  simp [walkEigPlus, walkBasisP, walkBasisQ, h0, h1, h2]

theorem walkEigMinus_apply_of_mem_orbitSet2 (J : Finset α) (r : ℕ) (jStar : α)
    {v : WalkVertex J r} (hv : v ∈ orbitSet2 J r jStar) :
    (walkEigMinus J r jStar).ofLp v =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ)) := by
  have h0 := orbitVec0_apply_of_mem_orbitSet2 J r jStar hv
  have h1 := orbitVec1_apply_of_mem_orbitSet2 J r jStar hv
  have h2 : (orbitVec2 J r jStar).ofLp v = ((Real.sqrt (orbitSet2 J r jStar).card : ℝ)⁻¹ : ℂ) := by
    rw [orbitVec2_eq_finsetUniform, finsetUniform_apply]; simp [hv]
  simp [walkEigMinus, walkBasisP, walkBasisQ, h0, h1, h2]

private theorem re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (@inner ℂ _ _ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  exact (by rw [← Complex.ofReal_pow, Complex.ofReal_re] : ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2)

private theorem inner_orbit_lincomb (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    @inner ℂ _ _
        (a₀ • orbitVec0 J r jStar + a₁ • orbitVec1 J r jStar + a₂ • orbitVec2 J r jStar)
        (b₀ • orbitVec0 J r jStar + b₁ • orbitVec1 J r jStar + b₂ • orbitVec2 J r jStar) =
      star a₀ * b₀ + star a₁ * b₁ + star a₂ * b₂ := by
  have h00 : @inner ℂ _ _ (orbitVec0 J r jStar) (orbitVec0 J r jStar) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_orbitVec0 J hrm hj]; norm_num
  have h11 : @inner ℂ _ _ (orbitVec1 J r jStar) (orbitVec1 J r jStar) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_orbitVec1 J hrm hj]; norm_num
  have h22 : @inner ℂ _ _ (orbitVec2 J r jStar) (orbitVec2 J r jStar) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_orbitVec2 J hr1 hrm hj]; norm_num
  have h01 := inner_orbitVec0_orbitVec1 J r jStar
  have h02 := inner_orbitVec0_orbitVec2 J r jStar
  have h12 := inner_orbitVec1_orbitVec2 J r jStar
  have h10 : @inner ℂ _ _ (orbitVec1 J r jStar) (orbitVec0 J r jStar) = 0 := by
    rw [← inner_conj_symm, h01, map_zero]
  have h20 : @inner ℂ _ _ (orbitVec2 J r jStar) (orbitVec0 J r jStar) = 0 := by
    rw [← inner_conj_symm, h02, map_zero]
  have h21 : @inner ℂ _ _ (orbitVec2 J r jStar) (orbitVec1 J r jStar) = 0 := by
    rw [← inner_conj_symm, h12, map_zero]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.star_def,
    h00, h11, h22, h01, h02, h12, h10, h20, h21, mul_zero, mul_one, add_zero, zero_add]
  ring

theorem norm_walkBasisP (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : ‖walkBasisP J r jStar‖ = 1 := by
  have hsq : ‖walkBasisP J r jStar‖ ^ 2 = 1 := by
    rw [← re_inner_self_eq_norm_sq, walkBasisP, inner_orbit_lincomb J hr1 hrm hj]
    simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re, neg_mul_neg]
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]
    have hm : (J.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : J.card ≠ 0)
    have hsub : ((J.card - r - 1 : ℕ) : ℝ) = ((J.card - r : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hsub2 : ((J.card - r : ℕ) : ℝ) = (J.card : ℝ) - r := Nat.cast_sub (by omega)
    have hmr_ne : (J.card : ℝ) - r ≠ 0 := by
      rw [← hsub2]; exact_mod_cast (by omega : J.card - r ≠ 0)
    rw [hsub, hsub2]
    field_simp [hm, hmr_ne]
    ring
  nlinarith [norm_nonneg (walkBasisP J r jStar)]

private theorem walkBasisQ_eq_orbit (J : Finset α) (r : ℕ) (jStar : α) :
    walkBasisQ J r jStar =
      ((Real.sqrt (1 / ((J.card - r : ℕ) : ℝ)) : ℝ) : ℂ) • orbitVec0 J r jStar +
      ((-(Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ))) : ℝ) : ℂ) •
        orbitVec1 J r jStar + (0 : ℂ) • orbitVec2 J r jStar := by
  simp [walkBasisQ]

theorem norm_walkBasisQ (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : ‖walkBasisQ J r jStar‖ = 1 := by
  have hsq : ‖walkBasisQ J r jStar‖ ^ 2 = 1 := by
    rw [← re_inner_self_eq_norm_sq, walkBasisQ_eq_orbit, inner_orbit_lincomb J hr1 hrm hj]
    simp only [RCLike.star_def, Complex.conj_ofReal, map_zero, mul_zero, add_zero,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, neg_mul_neg]
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    have hmr : ((J.card - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : J.card - r ≠ 0)
    have hsub : ((J.card - r - 1 : ℕ) : ℝ) = ((J.card - r : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hsub]
    field_simp [hmr]
    ring
  nlinarith [norm_nonneg (walkBasisQ J r jStar)]

theorem inner_walkUniform_walkBasisP (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    @inner ℂ _ _ (walkUniform J r) (walkBasisP J r jStar) = 0 := by
  rw [walkUniform_eq_orbit J hr1 hrm hj, walkBasisP, inner_orbit_lincomb J hr1 hrm hj]
  simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  have hm : (0 : ℝ) < J.card := by exact_mod_cast (by omega : 0 < J.card)
  have hmr : (0 : ℝ) < ((J.card - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J.card - r)
  have hsub : ((J.card - r - 1 : ℕ) : ℝ) = ((J.card - r : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h1 : Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) *
      Real.sqrt ((r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) /
        ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))) =
      ((J.card - r - 1 : ℕ) : ℝ) * Real.sqrt ((r : ℝ) / ((J.card - r : ℕ) : ℝ)) / (J.card : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hrew : ((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ) *
        ((r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))) =
        (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) ^ 2 * ((r : ℝ) / ((J.card - r : ℕ) : ℝ)) := by
      ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have h2 : Real.sqrt (1 / (J.card : ℝ)) *
      Real.sqrt ((r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))) =
      Real.sqrt ((r : ℝ) / ((J.card - r : ℕ) : ℝ)) / (J.card : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hrew : (1 / (J.card : ℝ)) * ((r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))) =
        (1 / (J.card : ℝ)) ^ 2 * ((r : ℝ) / ((J.card - r : ℕ) : ℝ)) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have h3 : Real.sqrt ((r : ℝ) / (J.card : ℝ)) *
      Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) =
      ((J.card - r : ℕ) : ℝ) * Real.sqrt ((r : ℝ) / ((J.card - r : ℕ) : ℝ)) / (J.card : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hrew : ((r : ℝ) / (J.card : ℝ)) * (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) =
        (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) ^ 2 * ((r : ℝ) / ((J.card - r : ℕ) : ℝ)) := by
      field_simp [hm.ne', hmr.ne']
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [mul_neg, mul_neg, h1, h2, h3, hsub]
  ring

theorem inner_walkUniform_walkBasisQ (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    @inner ℂ _ _ (walkUniform J r) (walkBasisQ J r jStar) = 0 := by
  rw [walkUniform_eq_orbit J hr1 hrm hj, walkBasisQ_eq_orbit, inner_orbit_lincomb J hr1 hrm hj]
  simp only [RCLike.star_def, Complex.conj_ofReal, mul_zero, add_zero, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  congr 1
  rw [mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  have hrew : ((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ) * (1 / ((J.card - r : ℕ) : ℝ)) =
      (1 / (J.card : ℝ)) * (((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ)) := by ring
  rw [hrew]
  ring

theorem inner_walkBasisP_walkBasisQ (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    @inner ℂ _ _ (walkBasisP J r jStar) (walkBasisQ J r jStar) = 0 := by
  rw [walkBasisP, walkBasisQ_eq_orbit, inner_orbit_lincomb J hr1 hrm hj]
  simp only [RCLike.star_def, Complex.conj_ofReal, mul_zero, add_zero, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  congr 1
  rw [neg_mul, neg_mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  have hrew : (r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) /
      ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)) * (1 / ((J.card - r : ℕ) : ℝ)) =
      (r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)) *
        (((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ)) := by ring
  rw [hrew]
  ring

/-- `walkStep` fixes the uniform superposition `walkUniform J r`. -/
theorem walkStep_walkUniform (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkStep J (by omega) (walkUniform J r) = walkUniform J r := by
  rw [walkStep_eq_walkDiff2Conj, walkUniform_eq_orbit J hr1 hrm hj]
  have hd1 : walkDiff1 J (by omega)
      (((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec0 J r jStar +
        ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec1 J r jStar +
        ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec2 J r jStar) =
      ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec0 J r jStar +
        ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec1 J r jStar +
        ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec2 J r jStar := by
    simp only [map_add, map_smul, walkDiff1_orbitVec0 J hrm hj, walkDiff1_orbitVec1 J hrm hj,
      walkDiff1_orbitVec2]
    have hmr : (0 : ℝ) < ((J.card - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J.card - r)
    have hsub : ((J.card - r - 1 : ℕ) : ℝ) = ((J.card - r : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hsq0 : Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) *
        Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) =
        ((J.card - r - 1 : ℕ) : ℝ) * Real.sqrt (1 / (J.card : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : ((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) =
          (((J.card - r - 1 : ℕ) : ℝ)) ^ 2 * (1 / (J.card : ℝ)) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hsq1 : Real.sqrt (1 / (J.card : ℝ)) * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) =
        Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    have hc0 : ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
          ((1 - 2 / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) +
        ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) *
          ((2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) =
        ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have : Real.sqrt (1 / (J.card : ℝ)) *
          (2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ)) =
          2 / ((J.card - r : ℕ) : ℝ) * Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) := by
        rw [← hsq1]; ring
      rw [this]; ring
    have hc1 : ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
          ((2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) +
        ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) *
          ((-1 + 2 / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) =
        ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have : Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) *
          (2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ)) =
          2 * ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ) *
            Real.sqrt (1 / (J.card : ℝ)) := by
        calc
          _ = (2 / ((J.card - r : ℕ) : ℝ)) *
              (Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) *
                Real.sqrt ((J.card - r - 1 : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hsq0]; ring
      rw [this, hsub]
      field_simp [hmr.ne']
      ring
    calc
      _ = (((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
              ((1 - 2 / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) +
            ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) *
              ((2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ)) •
            orbitVec0 J r jStar +
          (((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
              ((2 * Real.sqrt ((J.card - r - 1 : ℕ) : ℝ) / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ) +
            ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) *
              ((-1 + 2 / ((J.card - r : ℕ) : ℝ) : ℝ) : ℂ)) •
            orbitVec1 J r jStar +
          ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec2 J r jStar := by module
      _ = _ := by rw [hc0, hc1]
  rw [hd1]
  simp only [map_add, map_smul, walkDiff2Conj_orbitVec0, walkDiff2Conj_orbitVec1 J hr1 hrm hj,
    walkDiff2Conj_orbitVec2 J hr1 hrm hj]
  have hsq1 : Real.sqrt (1 / (J.card : ℝ)) * Real.sqrt r =
      Real.sqrt ((r : ℝ) / (J.card : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hsq2 : Real.sqrt ((r : ℝ) / (J.card : ℝ)) * Real.sqrt r =
      (r : ℝ) * Real.sqrt (1 / (J.card : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hrew : (r : ℝ) / (J.card : ℝ) * (r : ℝ) = (r : ℝ) ^ 2 * (1 / (J.card : ℝ)) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg r)]
  have hc1' : ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) *
        ((-1 + 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
      ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
        ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have : Real.sqrt ((r : ℝ) / (J.card : ℝ)) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) =
        2 * (r : ℝ) / ((r + 1 : ℕ) : ℝ) * Real.sqrt (1 / (J.card : ℝ)) := by
      calc
        _ = (2 / ((r + 1 : ℕ) : ℝ)) * (Real.sqrt ((r : ℝ) / (J.card : ℝ)) * Real.sqrt r) := by ring
        _ = _ := by rw [hsq2]; ring
    rw [this]; push_cast
    have hr1_ne' : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr1_ne']; ring
  have hc2' : ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) *
        ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
      ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
        ((1 - 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have : Real.sqrt (1 / (J.card : ℝ)) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) =
        2 / ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r : ℝ) / (J.card : ℝ)) := by
      rw [← hsq1]; ring
    rw [this]; ring
  calc
    _ = ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • orbitVec0 J r jStar +
        (((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) * ((-1 + 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • orbitVec1 J r jStar +
        (((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) *
            ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((1 - 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • orbitVec2 J r jStar := by module
    _ = _ := by rw [hc1', hc2']

/-- Action of `walkStep` on `walkBasisP`: `W p = cos θ • p - sin θ • q`. -/
theorem walkStep_walkBasisP (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkStep J (by omega) (walkBasisP J r jStar) =
      ((Real.cos (walkAngle J.card r) : ℝ) : ℂ) • walkBasisP J r jStar -
      ((Real.sin (walkAngle J.card r) : ℝ) : ℂ) • walkBasisQ J r jStar := by
  rw [walkStep_eq_walkDiff2Conj, walkBasisP, cos_walkAngle hr1 hrm, sin_walkAngle hr1 hrm]
  set m : ℝ := (J.card : ℝ)
  set d : ℝ := ((J.card - r : ℕ) : ℝ)
  set d1 : ℝ := ((J.card - r - 1 : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := Nat.cast_pos.mpr (by omega)
  have hd1 : 0 < d1 := Nat.cast_pos.mpr (by omega)
  have hd_eq : d = m - r := Nat.cast_sub (by omega)
  have hd1_eq : d1 = d - 1 := by simp only [d1, d]; rw [Nat.cast_sub (by omega)]; simp
  have hd1P : walkDiff1 J (by omega)
      (((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) • orbitVec0 J r jStar +
        ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) • orbitVec1 J r jStar +
        ((Real.sqrt (d / m) : ℝ) : ℂ) • orbitVec2 J r jStar) =
      ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) • orbitVec0 J r jStar +
        ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) • orbitVec1 J r jStar +
        ((Real.sqrt (d / m) : ℝ) : ℂ) • orbitVec2 J r jStar := by
    simp only [map_add, map_smul, walkDiff1_orbitVec0 J hrm hj, walkDiff1_orbitVec1 J hrm hj,
      walkDiff1_orbitVec2]
    have hsqA : Real.sqrt ((r : ℝ) / (m * d)) * Real.sqrt d1 =
        Real.sqrt ((r : ℝ) * d1 / (m * d)) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    have hsqB : Real.sqrt ((r : ℝ) * d1 / (m * d)) * Real.sqrt d1 =
        d1 * Real.sqrt ((r : ℝ) / (m * d)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : (r : ℝ) * d1 / (m * d) * d1 = d1 ^ 2 * ((r : ℝ) / (m * d)) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd1.le]
    have hc0 : ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) * ((1 - 2 / d : ℝ) : ℂ) +
        ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) * ((2 * Real.sqrt d1 / d : ℝ) : ℂ) =
        ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have : Real.sqrt ((r : ℝ) / (m * d)) * (2 * Real.sqrt d1 / d) =
          (2 / d) * Real.sqrt ((r : ℝ) * d1 / (m * d)) := by rw [← hsqA]; ring
      linarith
    have hc1 : ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) *
          ((2 * Real.sqrt d1 / d : ℝ) : ℂ) +
        ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) * ((-1 + 2 / d : ℝ) : ℂ) =
        ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have : Real.sqrt ((r : ℝ) * d1 / (m * d)) * (2 * Real.sqrt d1 / d) =
          (2 * d1 / d) * Real.sqrt ((r : ℝ) / (m * d)) := by
        calc _ = (2 / d) * (Real.sqrt ((r : ℝ) * d1 / (m * d)) * Real.sqrt d1) := by ring
          _ = _ := by rw [hsqB]; ring
      rw [neg_mul, this, hd1_eq]; field_simp [hd.ne']; ring
    calc
      _ = (((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) * ((1 - 2 / d : ℝ) : ℂ) +
            ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) * ((2 * Real.sqrt d1 / d : ℝ) : ℂ)) •
            orbitVec0 J r jStar +
          (((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) * ((2 * Real.sqrt d1 / d : ℝ) : ℂ) +
            ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) * ((-1 + 2 / d : ℝ) : ℂ)) •
            orbitVec1 J r jStar +
          ((Real.sqrt (d / m) : ℝ) : ℂ) • orbitVec2 J r jStar := by module
      _ = _ := by rw [hc0, hc1]
  rw [hd1P]
  simp only [map_add, map_smul, walkDiff2Conj_orbitVec0, walkDiff2Conj_orbitVec1 J hr1 hrm hj,
    walkDiff2Conj_orbitVec2 J hr1 hrm hj, walkBasisQ]
  have h0 : (-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) =
      (1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d)) * (-(Real.sqrt ((r : ℝ) * d1 / (m * d)))) -
        (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (1 / d) := by
    have hrad : Real.sqrt (m * r * d1) * Real.sqrt (1 / d) =
        m * Real.sqrt ((r : ℝ) * d1 / (m * d)) := by
      rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hm.le (Nat.cast_nonneg r)) hd1.le)]
      have hrew : m * r * d1 * (1 / d) = m ^ 2 * ((r : ℝ) * d1 / (m * d)) := by
        field_simp [hm.ne', hd.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le]
    have hmul : (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (1 / d) =
        (2 * m / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt ((r : ℝ) * d1 / (m * d)) := by
      calc _ = (2 / (((r + 1 : ℕ) : ℝ) * d)) *
            (Real.sqrt (m * r * d1) * Real.sqrt (1 / d)) := by ring
        _ = _ := by rw [hrad]; ring
    rw [hmul]; ring
  have h1 : (-(Real.sqrt ((r : ℝ) / (m * d)))) * (-1 + 2 / ((r + 1 : ℕ) : ℝ)) +
      Real.sqrt (d / m) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) =
      (1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d)) * (-(Real.sqrt ((r : ℝ) / (m * d)))) -
        (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) * (-(Real.sqrt (d1 / d))) := by
    have hrad1 : Real.sqrt (d / m) * Real.sqrt r = d * Real.sqrt ((r : ℝ) / (m * d)) := by
      rw [← Real.sqrt_mul (div_nonneg hd.le hm.le)]
      have hrew : d / m * r = d ^ 2 * ((r : ℝ) / (m * d)) := by field_simp [hm.ne', hd.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
    have hrad2 : Real.sqrt (m * r * d1) * Real.sqrt (d1 / d) =
        m * d1 * Real.sqrt ((r : ℝ) / (m * d)) := by
      rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hm.le (Nat.cast_nonneg r)) hd1.le)]
      have hrew : m * r * d1 * (d1 / d) = (m * d1) ^ 2 * ((r : ℝ) / (m * d)) := by
        field_simp [hm.ne', hd.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hm.le hd1.le)]
    have ha : Real.sqrt (d / m) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) =
        (2 * d / ((r + 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (m * d)) := by
      calc _ = (2 / ((r + 1 : ℕ) : ℝ)) * (Real.sqrt (d / m) * Real.sqrt r) := by ring
        _ = _ := by rw [hrad1]; ring
    have hb : (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (d1 / d) =
        (2 * m * d1 / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt ((r : ℝ) / (m * d)) := by
      calc _ = (2 / (((r + 1 : ℕ) : ℝ) * d)) *
            (Real.sqrt (m * r * d1) * Real.sqrt (d1 / d)) := by ring
        _ = _ := by rw [hrad2]; ring
    rw [ha, mul_neg, mul_neg, sub_neg_eq_add, hb, hd1_eq, hd_eq]
    have hr1_ne' : (r : ℝ) + 1 ≠ 0 := by positivity
    have hmd_ne : m - r ≠ 0 := by linarith [hd_eq, hd]
    push_cast; field_simp [hr1_ne', hmd_ne]; ring
  have h2 : (-(Real.sqrt ((r : ℝ) / (m * d)))) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) +
      Real.sqrt (d / m) * (1 - 2 / ((r + 1 : ℕ) : ℝ)) =
      (1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (d / m) := by
    have hrad : Real.sqrt ((r : ℝ) / (m * d)) * Real.sqrt r =
        (r : ℝ) / d * Real.sqrt (d / m) := by
      rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg r) (mul_nonneg hm.le hd.le))]
      have hrew : (r : ℝ) / (m * d) * r = ((r : ℝ) / d) ^ 2 * (d / m) := by
        field_simp [hm.ne', hd.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (Nat.cast_nonneg r) hd.le)]
    have ha : Real.sqrt ((r : ℝ) / (m * d)) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) =
        (2 * r / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (d / m) := by
      calc _ = (2 / ((r + 1 : ℕ) : ℝ)) *
            (Real.sqrt ((r : ℝ) / (m * d)) * Real.sqrt r) := by ring
        _ = _ := by rw [hrad]; ring
    rw [neg_mul, ha, hd_eq]
    have hr1_ne' : (r : ℝ) + 1 ≠ 0 := by positivity
    have hmd_ne : m - r ≠ 0 := by linarith [hd_eq, hd]
    push_cast; field_simp [hr1_ne', hmd_ne]; ring
  have h0C : ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) =
      ((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) -
      ((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((Real.sqrt (1 / d) : ℝ) : ℂ) := by exact_mod_cast h0
  have h1C : ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) *
        ((-1 + 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
      ((Real.sqrt (d / m) : ℝ) : ℂ) * ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      ((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) -
      ((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ) := by exact_mod_cast h1
  have h2C : ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) *
        ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
      ((Real.sqrt (d / m) : ℝ) : ℂ) * ((1 - 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      ((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((Real.sqrt (d / m) : ℝ) : ℂ) := by exact_mod_cast h2
  calc
    _ = ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) • orbitVec0 J r jStar +
        (((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) * ((-1 + 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((Real.sqrt (d / m) : ℝ) : ℂ) * ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
          orbitVec1 J r jStar +
        (((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) *
            ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((Real.sqrt (d / m) : ℝ) : ℂ) * ((1 - 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
          orbitVec2 J r jStar := by module
    _ = (((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) -
          ((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((Real.sqrt (1 / d) : ℝ) : ℂ)) • orbitVec0 J r jStar +
        (((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) -
          ((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ)) • orbitVec1 J r jStar +
        (((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((Real.sqrt (d / m) : ℝ) : ℂ)) • orbitVec2 J r jStar := by
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact congrArg (· • orbitVec0 J r jStar) h0C
      · exact congrArg (· • orbitVec1 J r jStar) h1C
      · exact congrArg (· • orbitVec2 J r jStar) h2C
    _ = _ := by module

/-- Action of `walkStep` on `walkBasisQ`: `W q = sin θ • p + cos θ • q`. -/
theorem walkStep_walkBasisQ (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkStep J (by omega) (walkBasisQ J r jStar) =
      ((Real.sin (walkAngle J.card r) : ℝ) : ℂ) • walkBasisP J r jStar +
      ((Real.cos (walkAngle J.card r) : ℝ) : ℂ) • walkBasisQ J r jStar := by
  rw [walkStep_eq_walkDiff2Conj, walkBasisQ, cos_walkAngle hr1 hrm, sin_walkAngle hr1 hrm]
  set m : ℝ := (J.card : ℝ)
  set d : ℝ := ((J.card - r : ℕ) : ℝ)
  set d1 : ℝ := ((J.card - r - 1 : ℕ) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := Nat.cast_pos.mpr (by omega)
  have hd1 : 0 < d1 := Nat.cast_pos.mpr (by omega)
  have hd_eq : d = m - r := Nat.cast_sub (by omega)
  have hd1_eq : d1 = d - 1 := by simp only [d1, d]; rw [Nat.cast_sub (by omega)]; simp
  have hd1Q : walkDiff1 J (by omega)
      (((Real.sqrt (1 / d) : ℝ) : ℂ) • orbitVec0 J r jStar +
        ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ) • orbitVec1 J r jStar) =
      ((-(Real.sqrt (1 / d)) : ℝ) : ℂ) • orbitVec0 J r jStar +
        ((Real.sqrt (d1 / d) : ℝ) : ℂ) • orbitVec1 J r jStar := by
    simp only [map_add, map_smul, walkDiff1_orbitVec0 J hrm hj, walkDiff1_orbitVec1 J hrm hj]
    have hsqA : Real.sqrt (d1 / d) * Real.sqrt d1 = d1 * Real.sqrt (1 / d) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : d1 / d * d1 = d1 ^ 2 * (1 / d) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd1.le]
    have hsqB : Real.sqrt (1 / d) * Real.sqrt d1 = Real.sqrt (d1 / d) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    have hc0 : ((Real.sqrt (1 / d) : ℝ) : ℂ) * ((1 - 2 / d : ℝ) : ℂ) +
        ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ) * ((2 * Real.sqrt d1 / d : ℝ) : ℂ) =
        ((-(Real.sqrt (1 / d)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have : Real.sqrt (d1 / d) * (2 * Real.sqrt d1 / d) =
          (2 * d1 / d) * Real.sqrt (1 / d) := by
        calc _ = (2 / d) * (Real.sqrt (d1 / d) * Real.sqrt d1) := by ring
          _ = _ := by rw [hsqA]; ring
      rw [neg_mul, this, hd1_eq]; field_simp [hd.ne']; ring
    have hc1 : ((Real.sqrt (1 / d) : ℝ) : ℂ) * ((2 * Real.sqrt d1 / d : ℝ) : ℂ) +
        ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ) * ((-1 + 2 / d : ℝ) : ℂ) =
        ((Real.sqrt (d1 / d) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have : Real.sqrt (1 / d) * (2 * Real.sqrt d1 / d) =
          (2 / d) * Real.sqrt (d1 / d) := by rw [← hsqB]; ring
      linarith
    calc
      _ = (((Real.sqrt (1 / d) : ℝ) : ℂ) * ((1 - 2 / d : ℝ) : ℂ) +
            ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ) * ((2 * Real.sqrt d1 / d : ℝ) : ℂ)) •
            orbitVec0 J r jStar +
          (((Real.sqrt (1 / d) : ℝ) : ℂ) * ((2 * Real.sqrt d1 / d : ℝ) : ℂ) +
            ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ) * ((-1 + 2 / d : ℝ) : ℂ)) •
            orbitVec1 J r jStar := by module
      _ = _ := by rw [hc0, hc1]
  rw [hd1Q]
  simp only [map_add, map_smul, walkDiff2Conj_orbitVec0, walkDiff2Conj_orbitVec1 J hr1 hrm hj,
    walkBasisP]
  have h0 : (-(Real.sqrt (1 / d))) =
      (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) *
        (-(Real.sqrt ((r : ℝ) * d1 / (m * d)))) +
      (1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (1 / d) := by
    have hrad : Real.sqrt (m * r * d1) * Real.sqrt ((r : ℝ) * d1 / (m * d)) =
        (r : ℝ) * d1 * Real.sqrt (1 / d) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : m * r * d1 * ((r : ℝ) * d1 / (m * d)) = ((r : ℝ) * d1) ^ 2 * (1 / d) := by
        field_simp [hm.ne', hd.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have ha : (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) *
        Real.sqrt ((r : ℝ) * d1 / (m * d)) =
        (2 * r * d1 / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (1 / d) := by
      calc _ = (2 / (((r + 1 : ℕ) : ℝ) * d)) *
            (Real.sqrt (m * r * d1) * Real.sqrt ((r : ℝ) * d1 / (m * d))) := by ring
        _ = _ := by rw [hrad]; ring
    rw [mul_neg, ha, hd1_eq, hd_eq]
    have hr1_ne' : (r : ℝ) + 1 ≠ 0 := by positivity
    have hmd_ne : m - r ≠ 0 := by linarith [hd_eq, hd]
    push_cast; field_simp [hr1_ne', hmd_ne]; ring
  have h1 : Real.sqrt (d1 / d) * (-1 + 2 / ((r + 1 : ℕ) : ℝ)) =
      (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) *
        (-(Real.sqrt ((r : ℝ) / (m * d)))) +
      (1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d)) * (-(Real.sqrt (d1 / d))) := by
    have hrad : Real.sqrt (m * r * d1) * Real.sqrt ((r : ℝ) / (m * d)) =
        (r : ℝ) * Real.sqrt (d1 / d) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : m * r * d1 * ((r : ℝ) / (m * d)) = (r : ℝ) ^ 2 * (d1 / d) := by
        field_simp [hm.ne', hd.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg r)]
    have ha : (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) *
        Real.sqrt ((r : ℝ) / (m * d)) =
        (2 * r / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (d1 / d) := by
      calc _ = (2 / (((r + 1 : ℕ) : ℝ) * d)) *
            (Real.sqrt (m * r * d1) * Real.sqrt ((r : ℝ) / (m * d))) := by ring
        _ = _ := by rw [hrad]; ring
    rw [mul_neg, mul_neg, ha, hd_eq]
    have hr1_ne' : (r : ℝ) + 1 ≠ 0 := by positivity
    have hmd_ne : m - r ≠ 0 := by linarith [hd_eq, hd]
    push_cast; field_simp [hr1_ne', hmd_ne]; ring
  have h2 : Real.sqrt (d1 / d) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ)) =
      (2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d)) * Real.sqrt (d / m) := by
    have hrad : Real.sqrt (m * r * d1) * Real.sqrt (d / m) =
        d * Real.sqrt (d1 / d) * Real.sqrt r := by
      rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hm.le (Nat.cast_nonneg r)) hd1.le),
        mul_assoc d, ← Real.sqrt_mul (div_nonneg hd1.le hd.le)]
      have hrew : m * r * d1 * (d / m) = d ^ 2 * (d1 / d * r) := by
        field_simp [hm.ne', hd.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
    calc
      Real.sqrt (d1 / d) * (2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ))
        = (2 / (((r + 1 : ℕ) : ℝ) * d)) * (d * Real.sqrt (d1 / d) * Real.sqrt r) := by
          field_simp [hd.ne']
      _ = (2 / (((r + 1 : ℕ) : ℝ) * d)) * (Real.sqrt (m * r * d1) * Real.sqrt (d / m)) := by
          rw [← hrad]
      _ = _ := by ring
  have h0C : ((-(Real.sqrt (1 / d)) : ℝ) : ℂ) =
      ((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) +
      ((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) * ((Real.sqrt (1 / d) : ℝ) : ℂ) := by
    exact_mod_cast h0
  have h1C : ((Real.sqrt (d1 / d) : ℝ) : ℂ) * ((-1 + 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      ((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) +
      ((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ) := by exact_mod_cast h1
  have h2C : ((Real.sqrt (d1 / d) : ℝ) : ℂ) * ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      ((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
        ((Real.sqrt (d / m) : ℝ) : ℂ) := by exact_mod_cast h2
  calc
    _ = ((-(Real.sqrt (1 / d)) : ℝ) : ℂ) • orbitVec0 J r jStar +
        (((Real.sqrt (d1 / d) : ℝ) : ℂ) * ((-1 + 2 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
          orbitVec1 J r jStar +
        (((Real.sqrt (d1 / d) : ℝ) : ℂ) * ((2 * Real.sqrt r / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) •
          orbitVec2 J r jStar := by module
    _ = (((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((-(Real.sqrt ((r : ℝ) * d1 / (m * d))) : ℝ) : ℂ) +
          ((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) * ((Real.sqrt (1 / d) : ℝ) : ℂ)) •
          orbitVec0 J r jStar +
        (((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((-(Real.sqrt ((r : ℝ) / (m * d))) : ℝ) : ℂ) +
          ((1 - 2 * m / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((-(Real.sqrt (d1 / d)) : ℝ) : ℂ)) • orbitVec1 J r jStar +
        (((2 * Real.sqrt (m * r * d1) / (((r + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) *
            ((Real.sqrt (d / m) : ℝ) : ℂ)) • orbitVec2 J r jStar := by rw [h0C, h1C, h2C]
    _ = _ := by module

/-- `walkEigPlus` is an eigenvector of `walkStep` with eigenvalue `exp (i θ)`. -/
theorem walkStep_walkEigPlus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkStep J (by omega) (walkEigPlus J r jStar) =
      Complex.exp (Complex.I * (walkAngle J.card r : ℂ)) • walkEigPlus J r jStar := by
  rw [walkEigPlus, map_smul, map_add, map_smul, walkStep_walkBasisP J hr1 hrm hj,
    walkStep_walkBasisQ J hr1 hrm hj, mul_comm Complex.I, Complex.exp_mul_I]
  set c : ℂ := ((Real.cos (walkAngle J.card r) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (walkAngle J.card r) : ℝ) : ℂ)
  have hc : Complex.cos (walkAngle J.card r) = c := (Complex.ofReal_cos _).symm
  have hs : Complex.sin (walkAngle J.card r) = s := (Complex.ofReal_sin _).symm
  rw [hc, hs]
  have hcoeffQ : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-s + Complex.I * c) =
      (c + s * Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * s * hI2
  calc
    _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (c + Complex.I * s)) • walkBasisP J r jStar +
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-s + Complex.I * c)) • walkBasisQ J r jStar := by module
    _ = ((c + s * Complex.I) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • walkBasisP J r jStar +
        ((c + s * Complex.I) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I)) •
          walkBasisQ J r jStar := by
        rw [hcoeffQ]; congr 1; congr 1; ring
    _ = _ := by module

/-- `walkEigMinus` is an eigenvector of `walkStep` with eigenvalue `exp (-i θ)`. -/
theorem walkStep_walkEigMinus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    walkStep J (by omega) (walkEigMinus J r jStar) =
      Complex.exp (-Complex.I * (walkAngle J.card r : ℂ)) • walkEigMinus J r jStar := by
  rw [walkEigMinus, map_smul, map_sub, map_smul, walkStep_walkBasisP J hr1 hrm hj,
    walkStep_walkBasisQ J hr1 hrm hj]
  set c : ℂ := ((Real.cos (walkAngle J.card r) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (walkAngle J.card r) : ℝ) : ℂ)
  have hexp : Complex.exp (-Complex.I * (walkAngle J.card r : ℂ)) = c - s * Complex.I := by
    rw [show -Complex.I * (walkAngle J.card r : ℂ) =
        (-(walkAngle J.card r : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hexp]
  have hcoeffQ : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-s - Complex.I * c) =
      (c - s * Complex.I) * (-(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I)) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * s * hI2
  calc
    _ = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (c - Complex.I * s)) • walkBasisP J r jStar +
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-s - Complex.I * c)) • walkBasisQ J r jStar := by module
    _ = ((c - s * Complex.I) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • walkBasisP J r jStar +
        ((c - s * Complex.I) * (-(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I))) •
          walkBasisQ J r jStar := by
        rw [hcoeffQ]; congr 1; congr 1; ring
    _ = _ := by module

/-- Exact power action of `walkStep^t` on `walkUniform`. -/
theorem walkStep_pow_walkUniform (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) (t : ℕ) :
    ((walkStep J (by omega)) ^ t) (walkUniform J r) = walkUniform J r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ']
    change walkStep J (by omega) (((walkStep J (by omega)) ^ t) (walkUniform J r)) = _
    rw [ih, walkStep_walkUniform J hr1 hrm hj]

/-- Exact power action of `walkStep^t` on `walkEigPlus`. -/
theorem walkStep_pow_walkEigPlus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) (t : ℕ) :
    ((walkStep J (by omega)) ^ t) (walkEigPlus J r jStar) =
      Complex.exp (Complex.I * ((t : ℝ) * walkAngle J.card r : ℂ)) • walkEigPlus J r jStar := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ']
    change walkStep J (by omega) (((walkStep J (by omega)) ^ t) (walkEigPlus J r jStar)) = _
    rw [ih, map_smul, walkStep_walkEigPlus J hr1 hrm hj, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Exact power action of `walkStep^t` on `walkEigMinus`. -/
theorem walkStep_pow_walkEigMinus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) (t : ℕ) :
    ((walkStep J (by omega)) ^ t) (walkEigMinus J r jStar) =
      Complex.exp (-Complex.I * ((t : ℝ) * walkAngle J.card r : ℂ)) •
        walkEigMinus J r jStar := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ']
    change walkStep J (by omega) (((walkStep J (by omega)) ^ t) (walkEigMinus J r jStar)) = _
    rw [ih, map_smul, walkStep_walkEigMinus J hr1 hrm hj, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

private theorem inner_pq_lincomb (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) (a₁ a₂ b₁ b₂ : ℂ) :
    @inner ℂ _ _ (a₁ • walkBasisP J r jStar + a₂ • walkBasisQ J r jStar)
        (b₁ • walkBasisP J r jStar + b₂ • walkBasisQ J r jStar) =
      star a₁ * b₁ + star a₂ * b₂ := by
  have hpp : @inner ℂ _ _ (walkBasisP J r jStar) (walkBasisP J r jStar) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkBasisP J hr1 hrm hj]; norm_num
  have hqq : @inner ℂ _ _ (walkBasisQ J r jStar) (walkBasisQ J r jStar) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_walkBasisQ J hr1 hrm hj]; norm_num
  have hpq := inner_walkBasisP_walkBasisQ J hr1 hrm hj
  have hqp : @inner ℂ _ _ (walkBasisQ J r jStar) (walkBasisP J r jStar) = 0 := by
    rw [← inner_conj_symm, hpq, map_zero]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hpp, hqq, hpq, hqp, mul_zero, mul_one, add_zero, zero_add, RCLike.star_def]
  ring

theorem norm_walkEigPlus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : ‖walkEigPlus J r jStar‖ = 1 := by
  have hsq : ‖walkEigPlus J r jStar‖ ^ 2 = 1 := by
    rw [← re_inner_self_eq_norm_sq, walkEigPlus, inner_smul_left, inner_smul_right]
    have h1 := inner_pq_lincomb J hr1 hrm hj 1 Complex.I 1 Complex.I
    simp only [one_smul, star_one, one_mul, RCLike.star_def, Complex.conj_I] at h1
    rw [h1]
    ring_nf
    simp [Complex.I_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_nonneg (walkEigPlus J r jStar)]

theorem norm_walkEigMinus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) : ‖walkEigMinus J r jStar‖ = 1 := by
  have hsq : ‖walkEigMinus J r jStar‖ ^ 2 = 1 := by
    rw [← re_inner_self_eq_norm_sq, walkEigMinus, inner_smul_left, inner_smul_right,
      sub_eq_add_neg, ← neg_smul]
    have h1 := inner_pq_lincomb J hr1 hrm hj 1 (-Complex.I) 1 (-Complex.I)
    simp only [one_smul, star_one, one_mul, RCLike.star_def, map_neg, Complex.conj_I, neg_neg] at h1
    rw [h1]
    ring_nf
    simp [Complex.I_sq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_nonneg (walkEigMinus J r jStar)]

theorem inner_walkUniform_walkEigPlus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    @inner ℂ _ _ (walkUniform J r) (walkEigPlus J r jStar) = 0 := by
  simp [walkEigPlus, inner_smul_right, inner_add_right,
    inner_walkUniform_walkBasisP J hr1 hrm hj, inner_walkUniform_walkBasisQ J hr1 hrm hj]

theorem inner_walkUniform_walkEigMinus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    @inner ℂ _ _ (walkUniform J r) (walkEigMinus J r jStar) = 0 := by
  simp [walkEigMinus, inner_smul_right, inner_sub_right,
    inner_walkUniform_walkBasisP J hr1 hrm hj, inner_walkUniform_walkBasisQ J hr1 hrm hj]

theorem inner_walkEigPlus_walkEigMinus (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    @inner ℂ _ _ (walkEigPlus J r jStar) (walkEigMinus J r jStar) = 0 := by
  rw [walkEigPlus, walkEigMinus, inner_smul_left, inner_smul_right, sub_eq_add_neg, ← neg_smul]
  have h1 := inner_pq_lincomb J hr1 hrm hj 1 Complex.I 1 (-Complex.I)
  simp only [one_smul, star_one, one_mul, RCLike.star_def, Complex.conj_I] at h1
  rw [h1]
  ring_nf
  simp [Complex.I_sq]

/-- Exact expansion of the marked orbit vector `|A₂⟩` in `{walkUniform, walkEigPlus, walkEigMinus}`:
`|A₂⟩ = √(r/m) |u⟩ + √((m-r)/(2m)) |e₊⟩ + √((m-r)/(2m)) |e₋⟩`. -/
theorem orbitVec2_eq_eigDecomp (J : Finset α) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r + 2 ≤ J.card)
    {jStar : α} (hj : jStar ∈ J) :
    orbitVec2 J r jStar =
      ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • walkUniform J r +
      ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (2 * (J.card : ℝ))) : ℝ) : ℂ) •
        walkEigPlus J r jStar +
      ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (2 * (J.card : ℝ))) : ℝ) : ℂ) •
        walkEigMinus J r jStar := by
  have hpe : ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (2 * (J.card : ℝ))) : ℝ) : ℂ) •
        walkEigPlus J r jStar +
      ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (2 * (J.card : ℝ))) : ℝ) : ℂ) •
        walkEigMinus J r jStar =
      ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) • walkBasisP J r jStar := by
    simp only [walkEigPlus, walkEigMinus]
    have hcoeff : ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (2 * (J.card : ℝ))) : ℝ) : ℂ) *
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * 2 =
        ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul]
      congr 1
      have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
        have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos.ne']
        exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
      rw [mul_assoc, h2, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    calc
      _ = (((Real.sqrt (((J.card - r : ℕ) : ℝ) / (2 * (J.card : ℝ))) : ℝ) : ℂ) *
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * 2) • walkBasisP J r jStar := by module
      _ = _ := by rw [hcoeff]
  rw [add_assoc, hpe, walkUniform_eq_orbit J hr1 hrm hj, walkBasisP]
  have hm : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast (by omega : 0 < J.card)
  have hd : (0 : ℝ) < ((J.card - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J.card - r)
  have hc0 : Real.sqrt ((r : ℝ) / (J.card : ℝ)) *
      Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) +
      Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) *
        (-(Real.sqrt ((r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) /
          ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))))) = 0 := by
    rw [mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have hrew : (r : ℝ) / (J.card : ℝ) * (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) =
        ((J.card - r : ℕ) : ℝ) / (J.card : ℝ) *
          ((r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) /
            ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))) := by
      field_simp [hm.ne', hd.ne']
    rw [hrew]; ring
  have hc1 : Real.sqrt ((r : ℝ) / (J.card : ℝ)) * Real.sqrt (1 / (J.card : ℝ)) +
      Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) *
        (-(Real.sqrt ((r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))))) = 0 := by
    rw [mul_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have hrew : (r : ℝ) / (J.card : ℝ) * (1 / (J.card : ℝ)) =
        ((J.card - r : ℕ) : ℝ) / (J.card : ℝ) *
          ((r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ))) := by
      field_simp [hm.ne', hd.ne']
    rw [hrew]; ring
  have hc2 : Real.sqrt ((r : ℝ) / (J.card : ℝ)) * Real.sqrt ((r : ℝ) / (J.card : ℝ)) +
      Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) *
        Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) = 1 := by
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    have hsub : ((J.card - r : ℕ) : ℝ) = (J.card : ℝ) - r := Nat.cast_sub (by omega)
    rw [hsub]; field_simp [hm.ne']; ring
  have hc0C : ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) +
      ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
        ((-(Real.sqrt ((r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) /
          ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)))) : ℝ) : ℂ) = 0 := by exact_mod_cast hc0
  have hc1C : ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) +
      ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
        ((-(Real.sqrt ((r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)))) : ℝ) : ℂ) = 0 := by
    exact_mod_cast hc1
  have hc2C : ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) +
      ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hc2
  symm
  calc
    _ = (((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (((J.card - r - 1 : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) +
          ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((-(Real.sqrt ((r : ℝ) * ((J.card - r - 1 : ℕ) : ℝ) /
              ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)))) : ℝ) : ℂ)) • orbitVec0 J r jStar +
        (((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (1 / (J.card : ℝ)) : ℝ) : ℂ) +
          ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((-(Real.sqrt ((r : ℝ) / ((J.card : ℝ) * ((J.card - r : ℕ) : ℝ)))) : ℝ) : ℂ)) •
          orbitVec1 J r jStar +
        (((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt ((r : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) +
          ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (((J.card - r : ℕ) : ℝ) / (J.card : ℝ)) : ℝ) : ℂ)) •
          orbitVec2 J r jStar := by module
    _ = orbitVec2 J r jStar := by rw [hc0C, hc1C, hc2C]; simp

end Walk3D

end Papers.arxiv_2309_13548
