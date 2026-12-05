module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11678.StepProjections

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Uniform Linear Independence and Condition-Number Summability

The Moré–Trangenstein uniform linear independence equivalence, condition-number summability bounds,
and concrete uniformly linearly independent step sequences for `arXiv:2301.11678v2`:

- **Uniform linear independence and condition-number bounds**: `IsUniformlyLinearlyIndependent`,
  nonsingular scaling invariance, Moré–Trangenstein contraction equivalence, condition-number
  summability, exponential product bounds, and concrete cyclic basis witnesses
  (`cyclicBasisSteps`, `cyclicBasisIterates`).

## Main declarations

- `Papers.«arxiv-2301.11678».IsUniformlyLinearlyIndependent`,
  `Papers.«arxiv-2301.11678».isUniformlyLinearlyIndependent_toEuclideanLin_iff`,
  `Papers.«arxiv-2301.11678».isUniformlyLinearlyIndependent_iff_windowMatProd_contraction`.
- `Papers.«arxiv-2301.11678».tendsto_l2CondNumber_inv_mul`,
  `Papers.«arxiv-2301.11678».summable_l2CondNumber_sub_one`,
  `Papers.«arxiv-2301.11678».norm_windowMatProd_conjStepProj_le_exp`,
  `Papers.«arxiv-2301.11678».cyclicBasisSteps`,
  `Papers.«arxiv-2301.11678».cyclicBasisIterates`,
  `Papers.«arxiv-2301.11678».isUniformlyLinearlyIndependent_cyclicBasisSteps`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 5:
  - Section 5.3, Eq. (5.8) (lines 599–606): `IsUniformlyLinearlyIndependent`,
    `isUniformlyLinearlyIndependent_toEuclideanLin_iff`,
    `isUniformlyLinearlyIndependent_iff_windowMatProd_contraction`.
  - Section 5.4, Theorem 5.6 (lines 772–786, 846–848):
    `tendsto_l2CondNumber_inv_mul`, `summable_l2CondNumber_sub_one`,
    `norm_windowMatProd_conjStepProj_le_exp`.
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Uniform linear independence and Moré–Trangenstein equivalence -/

section UniformLinearIndependence

private lemma inner_toEuclideanLin_transpose_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have hAT : Aᵀ = Aᴴ := by ext i j; simp
  rw [hAT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma isUnit_nonsing_inv_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

private lemma toEuclideanLin_nonsing_inv_mul {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUnit W)
    (x : EuclideanSpace ℝ (Fin n)) : W⁻¹.toEuclideanLin (W.toEuclideanLin x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul W (W.isUnit_iff_isUnit_det.mp hW)]; simp

private lemma norm_toEuclideanLin_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x

/-- A sequence of steps `s : ℕ → EuclideanSpace ℝ (Fin n)` is *uniformly linearly independent* if
there exist a window length `m : ℕ` and a constant `γ > 0` such that eventually for every starting
index `k₀` and every nonzero vector `w`, some nonzero step `s (k₀ + j)` with `j < m` satisfies
`γ * ‖w‖ * ‖s (k₀ + j)‖ ≤ |⟪w, s (k₀ + j)⟫_ℝ|`. -/
def IsUniformlyLinearlyIndependent {n : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ m : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ k₀ in Filter.atTop,
    ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 →
      ∃ j < m, s (k₀ + j) ≠ 0 ∧ γ * ‖w‖ * ‖s (k₀ + j)‖ ≤ |⟪w, s (k₀ + j)⟫_ℝ|

theorem isUniformlyLinearlyIndependent_def {n : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsUniformlyLinearlyIndependent s =
      ∃ m : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ k₀ in Filter.atTop,
        ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 →
          ∃ j < m, s (k₀ + j) ≠ 0 ∧ γ * ‖w‖ * ‖s (k₀ + j)‖ ≤ |⟪w, s (k₀ + j)⟫_ℝ| := by rfl

@[simp, grind =] theorem isUniformlyLinearlyIndependent_iff {n : ℕ}
    {s : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsUniformlyLinearlyIndependent s ↔
      ∃ m : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ k₀ in Filter.atTop,
        ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 →
          ∃ j < m, s (k₀ + j) ≠ 0 ∧ γ * ‖w‖ * ‖s (k₀ + j)‖ ≤ |⟪w, s (k₀ + j)⟫_ℝ| := by rfl

private lemma isUniformlyLinearlyIndependent_toEuclideanLin_of_isUnit {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) {s : ℕ → EuclideanSpace ℝ (Fin n)}
    (hs : IsUniformlyLinearlyIndependent s) :
    IsUniformlyLinearlyIndependent (fun k ↦ M.toEuclideanLin (s k)) := by
  cases n with
  | zero =>
    exact ⟨0, 1, zero_lt_one,
      Filter.Eventually.of_forall fun _ w hw ↦ False.elim (hw (Subsingleton.elim w 0))⟩
  | succ d =>
    obtain ⟨m, γ, hγ, hev⟩ := hs
    have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
    have hcond_pos : 0 < M.l2CondNumber := zero_lt_one.trans_le (Matrix.one_le_l2CondNumber hM)
    refine ⟨m, γ / M.l2CondNumber, div_pos hγ hcond_pos, hev.mono fun k₀ hk₀ w hw ↦ ?_⟩
    let w' := Mᵀ.toEuclideanLin w
    have hw_rec : ((M⁻¹)ᵀ).toEuclideanLin w' = w := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv M hdet, Matrix.transpose_one]; simp
    obtain ⟨j, hj, hs_ne, hinner⟩ := hk₀ w' fun h0 ↦ hw (by rw [← hw_rec, h0, map_zero])
    have hMs_ne : M.toEuclideanLin (s (k₀ + j)) ≠ 0 := fun h0 ↦ hs_ne <| by
      rw [← toEuclideanLin_nonsing_inv_mul hM (s (k₀ + j)), h0, map_zero]
    have hw_norm : ‖w‖ ≤ ‖M⁻¹‖ * ‖w'‖ := by
      rw [← hw_rec]; exact (norm_toEuclideanLin_le _ _).trans_eq <| by
        rw [show (M⁻¹)ᵀ = (M⁻¹)ᴴ by ext a b; simp, Matrix.l2_opNorm_conjTranspose]
    have hprod_le : ‖w‖ * ‖M.toEuclideanLin (s (k₀ + j))‖ ≤
        M.l2CondNumber * (‖w'‖ * ‖s (k₀ + j)‖) := by
      rw [Matrix.l2CondNumber_def]
      linarith [mul_le_mul hw_norm (norm_toEuclideanLin_le M (s (k₀ + j))) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine ⟨j, hj, hMs_ne, ?_⟩
    rw [← inner_toEuclideanLin_transpose_left M w (s (k₀ + j)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hprod_le (div_nonneg hγ.le hcond_pos.le)).trans
      ((by field_simp [hcond_pos.ne'] :
        (γ / M.l2CondNumber) * (M.l2CondNumber * (‖w'‖ * ‖s (k₀ + j)‖)) =
          γ * ‖w'‖ * ‖s (k₀ + j)‖).trans_le hinner)

/-- **Nonsingular linear scaling invariance of uniform linear independence**: for any nonsingular
matrix `M`, `(fun k ↦ M.toEuclideanLin (s k))` is uniformly linearly independent if and only if `s`
is uniformly linearly independent. -/
theorem isUniformlyLinearlyIndependent_toEuclideanLin_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsUniformlyLinearlyIndependent (fun k ↦ M.toEuclideanLin (s k)) ↔
      IsUniformlyLinearlyIndependent s := by
  refine ⟨fun hMs ↦ ?_, isUniformlyLinearlyIndependent_toEuclideanLin_of_isUnit hM⟩
  have h := isUniformlyLinearlyIndependent_toEuclideanLin_of_isUnit
    (isUnit_nonsing_inv_of_isUnit hM) hMs
  rwa [show (fun k ↦ M⁻¹.toEuclideanLin (M.toEuclideanLin (s k))) = s from
    funext fun k ↦ toEuclideanLin_nonsing_inv_mul hM (s k)] at h

private noncomputable def orthProjChain {n : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin n)) (k₀ : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => w
  | r + 1 => (orthComplProj (u (k₀ + r))).toEuclideanLin (orthProjChain u k₀ w r)

private lemma orthProjChain_eq_windowMatProd_conjTranspose {n : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin n)) (k₀ r : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    orthProjChain u k₀ w r =
      (windowMatProd (fun k ↦ orthComplProj (u k)) k₀ r)ᴴ.toEuclideanLin w := by
  induction r with
  | zero => simp [orthProjChain]
  | succ r ih =>
    rw [orthProjChain, ih, windowMatProd_succ, Matrix.conjTranspose_mul,
      orthComplProj_conjTranspose, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma orthProjChain_pythagoras {n : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin n)) (k₀ r : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖orthProjChain u k₀ w (r + 1)‖ ^ 2 +
        ‖orthProjChain u k₀ w r - orthProjChain u k₀ w (r + 1)‖ ^ 2 =
      ‖orthProjChain u k₀ w r‖ ^ 2 := by
  set z := orthProjChain u k₀ w r
  change ‖(orthComplProj (u (k₀ + r))).toEuclideanLin z‖ ^ 2 +
    ‖z - (orthComplProj (u (k₀ + r))).toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2
  by_cases hu : u (k₀ + r) = 0
  · simp [hu]
  · rw [norm_sub_orthComplProj_toEuclideanLin hu z, div_pow, sq_abs]
    exact norm_orthComplProj_toEuclideanLin_sq hu z

private lemma orthProjChain_sum_sq {n : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin n)) (k₀ m : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖orthProjChain u k₀ w m‖ ^ 2 +
      ∑ r ∈ Finset.range m, ‖orthProjChain u k₀ w r - orthProjChain u k₀ w (r + 1)‖ ^ 2 =
      ‖w‖ ^ 2 := by
  induction m with
  | zero => simp [orthProjChain]
  | succ m ih => rw [Finset.sum_range_succ]; linarith [orthProjChain_pythagoras u k₀ m w, ih]

private lemma orthProjChain_telescope {n : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin n)) (k₀ j : ℕ)
    (w : EuclideanSpace ℝ (Fin n)) :
    w = orthProjChain u k₀ w j +
      ∑ r ∈ Finset.range j, (orthProjChain u k₀ w r - orthProjChain u k₀ w (r + 1)) := by
  induction j with
  | zero => simp [orthProjChain]
  | succ j ih =>
    set z := orthProjChain u k₀ w
    rw [Finset.sum_range_succ, ← add_assoc, add_comm (z (j + 1)), show
      ∑ r ∈ Finset.range j, (z r - z (r + 1)) + z (j + 1) + (z j - z (j + 1)) =
        z j + ∑ r ∈ Finset.range j, (z r - z (r + 1)) by abel, ← ih]

private lemma sq_sum_le_card_mul_sum_sq_range (m : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range m, f r) ^ 2 ≤ m * ∑ r ∈ Finset.range m, f r ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    cases m with
    | zero => simp
    | succ k =>
      set S := ∑ r ∈ Finset.range (k + 1), f r; set Q := ∑ r ∈ Finset.range (k + 1), f r ^ 2
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) *
          (((k + 1 : ℕ) + 1) * (Q + f (k + 1) ^ 2) - (S + f (k + 1)) ^ 2) := by
        rw [show ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) + 1) * (Q + f (k + 1) ^ 2) -
            (S + f (k + 1)) ^ 2) = ((k + 1 : ℕ) + 1) * (((k + 1 : ℕ) : ℝ) * Q - S ^ 2) +
              (S - ((k + 1 : ℕ) : ℝ) * f (k + 1)) ^ 2 by ring]
        nlinarith [sq_nonneg (S - ((k + 1 : ℕ) : ℝ) * f (k + 1)), hk_pos]
      linarith [nonneg_of_mul_nonneg_right hnonneg hk_pos]

private lemma orthComplProj_contraction_of_uli {d : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin (d + 1))} (hu : IsUniformlyLinearlyIndependent u) :
    ∃ m : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ k₀ in Filter.atTop,
      ‖windowMatProd (fun k ↦ orthComplProj (u k)) k₀ m‖ ≤ c := by
  let w₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have hw₀_norm : ‖w₀‖ = 1 := by simp [w₀, PiLp.norm_single]
  obtain ⟨m, γ, hγ, hev⟩ := hu
  have hstep : ∀ k₀,
      (∀ w : EuclideanSpace ℝ (Fin (d + 1)), w ≠ 0 →
        ∃ j < m, u (k₀ + j) ≠ 0 ∧ γ * ‖w‖ * ‖u (k₀ + j)‖ ≤ |⟪w, u (k₀ + j)⟫_ℝ|) →
      ∀ w : EuclideanSpace ℝ (Fin (d + 1)), w ≠ 0 →
        γ ^ 2 * ‖w‖ ^ 2 ≤ m * (‖w‖ ^ 2 - ‖orthProjChain u k₀ w m‖ ^ 2) := fun k₀ hk₀ w hw ↦ by
    obtain ⟨j, hj, hu_ne, hinner⟩ := hk₀ w hw
    have hunorm_pos : 0 < ‖u (k₀ + j)‖ := norm_pos_iff.mpr hu_ne
    let δ : ℕ → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun r ↦ orthProjChain u k₀ w r - orthProjChain u k₀ w (r + 1)
    have hj_term : |⟪orthProjChain u k₀ w j, u (k₀ + j)⟫_ℝ| = ‖δ j‖ * ‖u (k₀ + j)‖ := by
      have hn_sub := norm_sub_orthComplProj_toEuclideanLin hu_ne (orthProjChain u k₀ w j)
      change ‖δ j‖ = _ at hn_sub; rw [hn_sub, real_inner_comm, div_mul_cancel₀ _ hunorm_pos.ne']
    have hsum_abs := Finset.abs_sum_le_sum_abs (fun r ↦ ⟪δ r, u (k₀ + j)⟫_ℝ) (Finset.range j)
    have hsum_cs : ∑ r ∈ Finset.range j, |⟪δ r, u (k₀ + j)⟫_ℝ| ≤
        ∑ r ∈ Finset.range j, ‖δ r‖ * ‖u (k₀ + j)‖ :=
      Finset.sum_le_sum fun r _ ↦ abs_real_inner_le_norm (δ r) (u (k₀ + j))
    have hsum_mul : γ * ‖w‖ * ‖u (k₀ + j)‖ ≤ (∑ r ∈ Finset.range m, ‖δ r‖) * ‖u (k₀ + j)‖ :=
      calc
        γ * ‖w‖ * ‖u (k₀ + j)‖ ≤ |⟪orthProjChain u k₀ w j, u (k₀ + j)⟫_ℝ +
              ∑ r ∈ Finset.range j, ⟪δ r, u (k₀ + j)⟫_ℝ| := by
            refine hinner.trans_eq ?_
            conv_lhs => rw [orthProjChain_telescope u k₀ j w]
            rw [inner_add_left, sum_inner]
        _ ≤ ‖δ j‖ * ‖u (k₀ + j)‖ + ∑ r ∈ Finset.range j, ‖δ r‖ * ‖u (k₀ + j)‖ :=
            ((abs_add_le _ _).trans (add_le_add le_rfl hsum_abs)).trans
              (by rw [hj_term]; exact add_le_add le_rfl hsum_cs)
        _ = (∑ r ∈ Finset.range (j + 1), ‖δ r‖) * ‖u (k₀ + j)‖ := by
            rw [Finset.sum_range_succ, add_mul, Finset.sum_mul, add_comm]
        _ ≤ (∑ r ∈ Finset.range m, ‖δ r‖) * ‖u (k₀ + j)‖ := mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj))
              fun _ _ _ ↦ norm_nonneg _) hunorm_pos.le
    have hsq := pow_le_pow_left₀ (by positivity) (le_of_mul_le_mul_right hsum_mul hunorm_pos) 2
    nlinarith [sq_sum_le_card_mul_sum_sq_range m (fun r ↦ ‖δ r‖), orthProjChain_sum_sq u k₀ m w,
      mul_pow γ ‖w‖ 2]
  have hw₀_ne : w₀ ≠ 0 := by rw [← norm_ne_zero_iff, hw₀_norm]; exact one_ne_zero
  obtain ⟨k₁, hk₁⟩ := hev.exists
  obtain ⟨j₀, hj₀, -, -⟩ := hk₁ w₀ hw₀_ne
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj₀)
  have hk₁_w₀ := hstep k₁ hk₁ w₀ hw₀_ne; rw [hw₀_norm, one_pow, mul_one] at hk₁_w₀
  have h1_sub_nonneg : 0 ≤ 1 - γ ^ 2 / m := sub_nonneg.mpr ((div_le_one hm_pos).mpr
    (by nlinarith [sq_nonneg ‖orthProjChain u k₁ w₀ m‖, hm_pos]))
  have hsqrt_lt : Real.sqrt (1 - γ ^ 2 / m) < 1 :=
    (Real.sqrt_lt_sqrt h1_sub_nonneg (by linarith [div_pos (sq_pos_of_pos hγ) hm_pos])).trans_eq
      Real.sqrt_one
  refine ⟨m, Real.sqrt (1 - γ ^ 2 / m), Real.sqrt_nonneg _, hsqrt_lt, hev.mono fun k₀ hk₀ ↦ ?_⟩
  set Q := windowMatProd (fun k ↦ orthComplProj (u k)) k₀ m
  rw [← Matrix.l2_opNorm_conjTranspose Q, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, ← orthProjChain_eq_windowMatProd_conjTranspose]
  by_cases hw : w = 0
  · rw [hw, orthProjChain_eq_windowMatProd_conjTranspose, map_zero, norm_zero, mul_zero]
  · have hdiv : γ ^ 2 / m * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 - ‖orthProjChain u k₀ w m‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos, mul_comm _ (m : ℝ)]; exact hstep k₀ hk₀ w hw
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt h1_sub_nonneg]; linarith

private lemma uli_of_orthComplProj_contraction {d : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin (d + 1))}
    (hcon : ∃ m : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ k₀ in Filter.atTop,
      ‖windowMatProd (fun k ↦ orthComplProj (u k)) k₀ m‖ ≤ c) :
    IsUniformlyLinearlyIndependent u := by
  obtain ⟨m, c, -, hc_lt, hev⟩ := hcon; obtain ⟨k₁, hk₁⟩ := hev.exists
  have hm_pos_nat : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, windowMatProd_zero] at hk₁
    have hone : ‖(1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
    linarith
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  let γ : ℝ := (1 - c) / (2 * m)
  refine ⟨m, γ, div_pos (sub_pos.mpr hc_lt) (by positivity), hev.mono fun k₀ hk₀ w hw ↦ ?_⟩
  by_contra! hnone
  set z := orthProjChain u k₀ w
  have hsmall : ∀ r ≤ m, ‖z r - w‖ ≤ r * γ * ‖w‖ := by
    intro r hr; induction r with
    | zero => simp [z, orthProjChain]
    | succ r ih =>
      have hr_lt : r < m := Nat.lt_of_succ_le hr
      have hdecomp : z (r + 1) - w = ((orthComplProj (u (k₀ + r))).toEuclideanLin w - w) +
          (orthComplProj (u (k₀ + r))).toEuclideanLin (z r - w) := by
        change (orthComplProj (u (k₀ + r))).toEuclideanLin (z r) - w = _; rw [map_sub]; abel
      have hstep1 : ‖(orthComplProj (u (k₀ + r))).toEuclideanLin w - w‖ ≤ γ * ‖w‖ := by
        by_cases hu0 : u (k₀ + r) = 0
        · have h0 : (orthComplProj (u (k₀ + r))).toEuclideanLin w - w = 0 := by simp [hu0]
          rw [h0, norm_zero]; positivity
        · rw [norm_sub_rev, norm_sub_orthComplProj_toEuclideanLin hu0 w, real_inner_comm]
          exact (div_le_iff₀ (norm_pos_iff.mpr hu0)).mpr (hnone r hr_lt hu0).le
      have hstep2 := (norm_orthComplProj_toEuclideanLin_le (u (k₀ + r)) _).trans
        (ih (Nat.le_of_succ_le hr))
      rw [hdecomp, Nat.cast_succ]
      exact ((norm_add_le _ _).trans (add_le_add hstep1 hstep2)).trans_eq (by ring)
  set Q := windowMatProd (fun k ↦ orthComplProj (u k)) k₀ m
  have hzm_le : ‖z m‖ ≤ c * ‖w‖ := by
    rw [show z m = Qᴴ.toEuclideanLin w from orthProjChain_eq_windowMatProd_conjTranspose u k₀ m w]
    exact (norm_toEuclideanLin_le Qᴴ w).trans
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact mul_le_mul_of_nonneg_right hk₀ (norm_nonneg w))
  have hm_bound := hsmall m le_rfl
  rw [show (m : ℝ) * γ = (1 - c) / 2 by dsimp [γ]; field_simp [hm_pos.ne']] at hm_bound
  linarith [norm_le_insert (z m) w, mul_pos (sub_pos.mpr hc_lt) (norm_pos_iff.mpr hw)]

private lemma isUniformlyLinearlyIndependent_iff_orthComplProj_contraction {n : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsUniformlyLinearlyIndependent u ↔
      ∃ m : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ k₀ in Filter.atTop,
        ‖windowMatProd (fun k ↦ orthComplProj (u k)) k₀ m‖ ≤ c := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ ⟨0, 0, le_rfl, zero_lt_one, Filter.Eventually.of_forall fun _ ↦ ?_⟩,
      fun _ ↦ ⟨0, 1, zero_lt_one, Filter.Eventually.of_forall fun _ w hw ↦ ?_⟩⟩
    · simp [Subsingleton.elim (windowMatProd (fun k ↦ orthComplProj (u k)) _ 0) 0]
    · exact False.elim (hw (Subsingleton.elim w 0))
  | succ d => exact ⟨orthComplProj_contraction_of_uli, uli_of_orthComplProj_contraction⟩

/-- **Moré–Trangenstein characterization of uniform linear independence**: for nonsingular `W_star`,
`s` is uniformly linearly independent iff `∃ m, ∃ c ∈ [0, 1)`, eventually
`‖windowMatProd (fun k ↦ scaledStepProj W_star (s k)) k₀ m‖ ≤ c`. -/
theorem isUniformlyLinearlyIndependent_iff_windowMatProd_contraction {n : ℕ}
    {W_star : Matrix (Fin n) (Fin n) ℝ} (hW_star : IsUnit W_star)
    (s : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsUniformlyLinearlyIndependent s ↔
      ∃ m : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ k₀ in Filter.atTop,
        ‖windowMatProd (fun k ↦ scaledStepProj W_star (s k)) k₀ m‖ ≤ c := by
  rw [← isUniformlyLinearlyIndependent_toEuclideanLin_iff (isUnit_nonsing_inv_of_isUnit hW_star) s,
    isUniformlyLinearlyIndependent_iff_orthComplProj_contraction]; simp only [scaledStepProj_def]

end UniformLinearIndependence

/-! ### Condition-number summability and exponential window-product bounds -/

section ConditionSummability

private lemma pow_sub_one_le_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    ∀ q : ℕ, x ^ q - 1 ≤ ((2 : ℝ) ^ q - 1) * (x - 1)
  | 0 => by simp
  | q + 1 => by
    have ih := pow_sub_one_le_of_mem_Icc hx1 hx2 q
    have hxq_nonneg : 0 ≤ x ^ q - 1 := sub_nonneg.mpr (one_le_pow₀ hx1)
    linarith [mul_le_mul_of_nonneg_right hx2 hxq_nonneg,
      mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2),
      show x ^ (q + 1) - 1 = x * (x ^ q - 1) + (x - 1) by ring,
      show 2 * (((2 : ℝ) ^ q - 1) * (x - 1)) + (x - 1) = ((2 : ℝ) ^ (q + 1) - 1) * (x - 1) by ring]

private lemma l2CondNumber_sub_one_le_four_mul {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) (hdist : ‖B - 1‖ < 1 / 2) :
    B.l2CondNumber - 1 ≤ 4 * ‖B - 1‖ := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hone_norm : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  obtain ⟨-, hinv_sub⟩ := norm_inv_le_two_and_norm_inv_sub_one_le hB hdist
  have hB_le : ‖B‖ ≤ 1 + ‖B - 1‖ := by
    have h := norm_add_le (1 : Matrix (Fin n) (Fin n) ℝ) (B - 1)
    rwa [add_sub_cancel, hone_norm] at h
  have hBinv_le : ‖B⁻¹‖ ≤ 1 + 2 * ‖B - 1‖ := by
    have h := norm_add_le (1 : Matrix (Fin n) (Fin n) ℝ) (B⁻¹ - 1)
    rw [add_sub_cancel, hone_norm] at h; linarith
  have hmul := mul_le_mul hB_le hBinv_le (norm_nonneg _) (by positivity)
  rw [← Matrix.l2CondNumber_def] at hmul; nlinarith [norm_nonneg (B - 1)]

private lemma norm_inv_mul_sub_one_le {n : ℕ} {W_star M : Matrix (Fin n) (Fin n) ℝ}
    (hW_star : IsUnit W_star) : ‖W_star⁻¹ * M - 1‖ ≤ ‖W_star⁻¹‖ * ‖M - W_star‖ := by
  rw [show W_star⁻¹ * M - 1 = W_star⁻¹ * (M - W_star) by
    simp [Matrix.mul_sub, Matrix.nonsing_inv_mul W_star (W_star.isUnit_iff_isUnit_det.mp hW_star)]]
  exact norm_mul_le _ _

/-- **Convergence of rescaled condition numbers**: when `1 ≤ n`, every `W k` and `W_star` are
nonsingular, and `W k → W_star`, `(W_star⁻¹ * W k).l2CondNumber` converges to `1`. -/
theorem tendsto_l2CondNumber_inv_mul {n : ℕ} (hn : 1 ≤ n)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {W_star : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ k, IsUnit (W k)) (hW_star : IsUnit W_star)
    (hlim : Filter.Tendsto W Filter.atTop (nhds W_star)) :
    Filter.Tendsto (fun k ↦ (W_star⁻¹ * W k).l2CondNumber) Filter.atTop (nhds 1) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ W_star⁻¹ * W k
  have hB_unit : ∀ k, IsUnit (B k) := fun k ↦ (isUnit_nonsing_inv_of_isUnit hW_star).mul (hW k)
  have htendsto_B : Filter.Tendsto (fun k ↦ ‖B k - 1‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_inv_mul_sub_one_le hW_star)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul ‖W_star⁻¹‖)
  have htendsto_sub : Filter.Tendsto (fun k ↦ (B k).l2CondNumber - 1) Filter.atTop (nhds 0) :=
    squeeze_zero'
      (Filter.Eventually.of_forall fun k ↦ sub_nonneg.mpr (Matrix.one_le_l2CondNumber (hB_unit k)))
      ((htendsto_B.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun k hk ↦
        l2CondNumber_sub_one_le_four_mul hn (hB_unit k) hk)
      (by simpa using htendsto_B.const_mul 4)
  simpa using htendsto_sub.add_const 1

/-- **Condition-number convergence and summability under summable weight perturbations**: when
`1 ≤ n`, every `W k` and `W_star` are nonsingular, and `∑ ‖W k - W_star‖ < ∞`, the rescaled
condition numbers `(W_star⁻¹ * W k).l2CondNumber` converge to `1`,
`(W_star⁻¹ * W k).l2CondNumber - 1` is summable, and `(W_star⁻¹ * W k).l2CondNumber ^ q - 1` is
summable for every `q : ℕ`. -/
theorem summable_l2CondNumber_sub_one {n : ℕ} (hn : 1 ≤ n)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {W_star : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ k, IsUnit (W k)) (hW_star : IsUnit W_star)
    (hsum : Summable (fun k ↦ ‖W k - W_star‖)) :
    Filter.Tendsto (fun k ↦ (W_star⁻¹ * W k).l2CondNumber) Filter.atTop (nhds 1) ∧
      Summable (fun k ↦ (W_star⁻¹ * W k).l2CondNumber - 1) ∧
      ∀ q : ℕ, Summable (fun k ↦ (W_star⁻¹ * W k).l2CondNumber ^ q - 1) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ W_star⁻¹ * W k
  have hB_unit : ∀ k, IsUnit (B k) := fun k ↦ (isUnit_nonsing_inv_of_isUnit hW_star).mul (hW k)
  have hB_cond_ge : ∀ k, 1 ≤ (B k).l2CondNumber := fun k ↦ Matrix.one_le_l2CondNumber (hB_unit k)
  have hsum_B : Summable (fun k ↦ ‖B k - 1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_inv_mul_sub_one_le hW_star)
      (hsum.mul_left ‖W_star⁻¹‖)
  have htendsto_cond := tendsto_l2CondNumber_inv_mul hn hW hW_star
    (tendsto_iff_norm_sub_tendsto_zero.mpr hsum.tendsto_atTop_zero)
  have hev_cond : ∀ᶠ k in Filter.atTop, (B k).l2CondNumber - 1 ≤ 4 * ‖B k - 1‖ :=
    (hsum_B.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun k hk ↦ l2CondNumber_sub_one_le_four_mul hn (hB_unit k) hk
  have hsum_cond : Summable (fun k ↦ (B k).l2CondNumber - 1) :=
    Summable.of_norm_bounded_eventually_nat (hsum_B.mul_left 4) <| hev_cond.mono fun k hk ↦ by
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr (hB_cond_ge k))]
  refine ⟨htendsto_cond, hsum_cond, fun q ↦ ?_⟩
  have hev_le_two : ∀ᶠ k in Filter.atTop, (B k).l2CondNumber ≤ 2 :=
    (htendsto_cond.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ hk ↦ hk.le
  refine Summable.of_norm_bounded_eventually_nat (hsum_cond.mul_left ((2 : ℝ) ^ q - 1))
    (hev_le_two.mono fun k hk ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (hB_cond_ge k)))]
  exact pow_sub_one_le_of_mem_Icc (hB_cond_ge k) hk q

/-- **Uniform exponential bound on conjugated step-projection products**: when `1 ≤ n`, every `W k`
is nonsingular, and `∑ ((W k).l2CondNumber - 1) < ∞`, every finite window product of
`conjStepProj (W k) (s k)` has operator `2`-norm bounded by
`Real.exp (∑' k, ((W k).l2CondNumber - 1))`. -/
theorem norm_windowMatProd_conjStepProj_le_exp {n : ℕ} (hn : 1 ≤ n)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    (hsum : Summable (fun k ↦ (W k).l2CondNumber - 1))
    (s : ℕ → EuclideanSpace ℝ (Fin n)) (k₀ m : ℕ) :
    ‖windowMatProd (fun k ↦ conjStepProj (W k) (s k)) k₀ m‖ ≤
      Real.exp (∑' k, ((W k).l2CondNumber - 1)) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnonneg : ∀ k, 0 ≤ (W k).l2CondNumber - 1 := fun k ↦
    sub_nonneg.mpr (Matrix.one_le_l2CondNumber (hW k))
  have hprod_le : ‖windowMatProd (fun k ↦ conjStepProj (W k) (s k)) k₀ m‖ ≤
      Real.exp (∑ j ∈ Finset.range m, ((W (k₀ + j)).l2CondNumber - 1)) := by
    refine (norm_windowMatProd_le (fun k ↦ conjStepProj (W k) (s k)) k₀ m).trans ?_
    rw [Real.exp_sum]; refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    exact (norm_conjStepProj_le_l2CondNumber _ _).trans
      ((by ring : (W (k₀ + j)).l2CondNumber = ((W (k₀ + j)).l2CondNumber - 1) + 1).trans_le
        (Real.add_one_le_exp _))
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ k₀ + j, add_right_injective k₀⟩
  let f : ℕ → ℝ := fun k ↦ (W k).l2CondNumber - 1
  exact hprod_le.trans (Real.exp_le_exp.mpr ((Finset.sum_map (Finset.range m) emb f).symm.trans_le
    (hsum.sum_le_tsum _ fun k _ ↦ hnonneg k)))

end ConditionSummability

/-! ### Concrete non-degenerate cyclic basis step and iterate witnesses -/

section CyclicBasisWitness

/-- Geometrically decaying cyclic standard-basis steps
`((2 : ℝ)⁻¹ ^ k) • EuclideanSpace.single ⟨k % n, _⟩ 1` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
noncomputable def cyclicBasisSteps (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ((2 : ℝ)⁻¹ ^ k) • EuclideanSpace.single ⟨k % n, Nat.mod_lt k hn⟩ 1

theorem cyclicBasisSteps_def (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    cyclicBasisSteps n hn k =
      ((2 : ℝ)⁻¹ ^ k) • EuclideanSpace.single ⟨k % n, Nat.mod_lt k hn⟩ 1 := by rfl

@[simp, grind =] theorem norm_cyclicBasisSteps (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ‖cyclicBasisSteps n hn k‖ = (2 : ℝ)⁻¹ ^ k := by
  rw [cyclicBasisSteps_def, norm_smul, Real.norm_of_nonneg (by positivity),
    EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

/-- Every step in `cyclicBasisSteps n hn` is nonzero. -/
theorem cyclicBasisSteps_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    ∀ k, cyclicBasisSteps n hn k ≠ 0 := fun k ↦ by
  rw [← norm_ne_zero_iff, norm_cyclicBasisSteps]; positivity

private lemma summable_cyclicBasisSteps_shift (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Summable (fun j : ℕ ↦ cyclicBasisSteps n hn (k + j)) := by
  refine Summable.of_norm ?_
  rw [show (fun j : ℕ ↦ ‖cyclicBasisSteps n hn (k + j)‖) =
      fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ j by ext j; rw [norm_cyclicBasisSteps, pow_add]]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

/-- Iterate sequence `x_star - ∑' j, cyclicBasisSteps n hn (k + j)` whose forward differences equal
`cyclicBasisSteps n hn k` and which converges geometrically to `x_star`. -/
noncomputable def cyclicBasisIterates {n : ℕ} (x_star : EuclideanSpace ℝ (Fin n)) (hn : 1 ≤ n)
    (k : ℕ) : EuclideanSpace ℝ (Fin n) := x_star - ∑' j : ℕ, cyclicBasisSteps n hn (k + j)

theorem cyclicBasisIterates_def {n : ℕ} (x_star : EuclideanSpace ℝ (Fin n)) (hn : 1 ≤ n) (k : ℕ) :
    cyclicBasisIterates x_star hn k = x_star - ∑' j : ℕ, cyclicBasisSteps n hn (k + j) := by rfl

/-- The `k`-th step `cyclicBasisIterates x_star hn (k + 1) - cyclicBasisIterates x_star hn k` equals
`cyclicBasisSteps n hn k`. -/
theorem cyclicBasisIterates_sub_succ {n : ℕ} (x_star : EuclideanSpace ℝ (Fin n)) (hn : 1 ≤ n)
    (k : ℕ) :
    cyclicBasisIterates x_star hn (k + 1) - cyclicBasisIterates x_star hn k =
      cyclicBasisSteps n hn k := by
  have hsum := (summable_cyclicBasisSteps_shift n hn k).tsum_eq_zero_add
  rw [Nat.add_zero, show (fun j : ℕ ↦ cyclicBasisSteps n hn (k + (j + 1))) =
      fun j : ℕ ↦ cyclicBasisSteps n hn (k + 1 + j) from
    funext fun j ↦ congr_arg (cyclicBasisSteps n hn) (by omega)] at hsum
  rw [cyclicBasisIterates_def, cyclicBasisIterates_def, hsum]; abel

/-- The iterate error norms `‖cyclicBasisIterates x_star hn k - x_star‖` are summable. -/
theorem summable_norm_cyclicBasisIterates_sub {n : ℕ} (x_star : EuclideanSpace ℝ (Fin n))
    (hn : 1 ≤ n) : Summable (fun k ↦ ‖cyclicBasisIterates x_star hn k - x_star‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_right 2)
  rw [cyclicBasisIterates_def, sub_sub_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (summable_cyclicBasisSteps_shift n hn k).norm).trans_eq ?_
  rw [show (fun j : ℕ ↦ ‖cyclicBasisSteps n hn (k + j)‖) =
      fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ j by ext j; rw [norm_cyclicBasisSteps, pow_add],
    tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

/-- The iterates `cyclicBasisIterates x_star hn` converge to `x_star`. -/
theorem tendsto_cyclicBasisIterates {n : ℕ} (x_star : EuclideanSpace ℝ (Fin n)) (hn : 1 ≤ n) :
    Filter.Tendsto (cyclicBasisIterates x_star hn) Filter.atTop (nhds x_star) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (summable_norm_cyclicBasisIterates_sub x_star hn).tendsto_atTop_zero

/-- **Uniform linear independence of `cyclicBasisSteps`**: in every positive dimension `1 ≤ n`,
the cyclic standard-basis steps `cyclicBasisSteps n hn` are uniformly linearly independent. -/
theorem isUniformlyLinearlyIndependent_cyclicBasisSteps (n : ℕ) (hn : 1 ≤ n) :
    IsUniformlyLinearlyIndependent (cyclicBasisSteps n hn) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨n, (n : ℝ)⁻¹, inv_pos.mpr hn_pos, Filter.Eventually.of_forall fun k₀ w hw ↦ ?_⟩
  obtain ⟨i₀, -, hi₀_sup⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i : Fin n ↦ |w i|)
  have hw_le : ‖w‖ ≤ (n : ℝ) * |w i₀| := by
    refine (sq_le_sq₀ (norm_pos_iff.mpr hw).le (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow]
    calc
      ∑ i : Fin n, ‖w i‖ ^ 2 ≤ ∑ _i : Fin n, |w i₀| ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hi₀_sup ▸ Finset.le_sup' (fun l : Fin n ↦ |w l|) (Finset.mem_univ i)) 2
      _ = (n : ℝ) * |w i₀| ^ 2 := by simp
      _ ≤ (n : ℝ) ^ 2 * |w i₀| ^ 2 := mul_le_mul_of_nonneg_right
          (by have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith) (sq_nonneg _)
  let j : ℕ := (i₀.val + n - k₀ % n) % n
  have hmod_eq : ⟨(k₀ + j) % n, Nat.mod_lt (k₀ + j) hn⟩ = i₀ := by
    apply Fin.ext
    have hk_lt : k₀ % n < n := Nat.mod_lt k₀ hn
    have hadd : k₀ % n + (i₀.val + n - k₀ % n) = i₀.val + n := by omega
    dsimp only [j]; rw [Nat.add_mod_mod, Nat.add_mod k₀ _ n, Nat.add_mod_mod, hadd,
      Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
  refine ⟨j, Nat.mod_lt _ hn, cyclicBasisSteps_ne_zero n hn (k₀ + j), ?_⟩
  rw [norm_cyclicBasisSteps, cyclicBasisSteps_def, hmod_eq, real_inner_smul_right,
    show ⟪w, EuclideanSpace.single i₀ (1 : ℝ)⟫_ℝ = w i₀ by simp [EuclideanSpace.single,
      PiLp.inner_apply], abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr hn_pos.le))
    (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

end CyclicBasisWitness

end Papers.arxiv_2301_11678
