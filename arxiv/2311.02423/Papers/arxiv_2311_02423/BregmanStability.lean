module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.VariationalStability

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bregman Sublevel Geometry, Dual-Perturbation Stability, and Finite-Excursion Convergence

Deterministic Bregman-sublevel geometry, uniform dual-perturbation stability around pure states,
and the finite-excursion last-iterate convergence bridge for `arXiv:2311.02423v1`
(`Body/GeneralGames.tex:31-60`, `Appendix/App-General.tex:121-431`):

1. **Bregman sublevel sets, Pinsker containment, and interior non-vacuity**
   (`Appendix/App-General.tex:129-142`): `bregmanSublevel`,
   `mem_bregmanSublevel_iff`, `bregmanSublevel_mono`, `bregmanSublevel_subset_ball`, and
   `exists_posDef_mem_bregmanSublevel`.
2. **Exact pure-state relative entropy and uniform dual-perturbation stability**:
   `realRelativeEntropy_pure_mmwMap_eq`, `exists_realRelativeEntropy_mmwMap_add_lt`, and
   `exists_jointRealRelativeEntropy_jointMmwMap_add_lt`.
3. **Deterministic finite-excursion last-iterate convergence**
   (`Appendix/App-General.tex:341-428`): `QuantumGame.IsVariationallyStable.exists_closedBall`
   and `tendsto_mmwPrimalSeq_of_summable_drift_and_cauchy_err`.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_02423

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Spectral, Orthogonal-Decomposition & Log-Sum-Exp Helpers -/

private lemma star_dotProduct_self_eq_norm_sq {m : Type*} [Fintype m] (v : EuclideanSpace ℂ m) :
    star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have h := EuclideanSpace.inner_eq_star_dotProduct v v
  rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at h; exact_mod_cast h.symm

private lemma star_dotProduct_mulVec_eq_inner {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (u v : EuclideanSpace ℂ m) :
    star u.ofLp ⬝ᵥ A.mulVec v.ofLp = ⟪u, Matrix.toEuclideanLin A v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma orth_decomp_pyth {m : Type*} [Fintype m] {u₀ v : EuclideanSpace ℂ m}
    (hu₀ : ‖u₀‖ = 1) (hv : ‖v‖ = 1) :
    ‖⟪u₀, v⟫_ℂ‖ ^ 2 + ‖v - ⟪u₀, v⟫_ℂ • u₀‖ ^ 2 = 1 ∧
      ‖⟪u₀, v⟫_ℂ‖ ≤ 1 ∧ ‖v - ⟪u₀, v⟫_ℂ • u₀‖ ≤ 1 := by
  have horth : ⟪⟪u₀, v⟫_ℂ • u₀, v - ⟪u₀, v⟫_ℂ • u₀⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀]; simp
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel, hv, norm_smul, hu₀, mul_one] at h
  have hp : ‖⟪u₀, v⟫_ℂ‖ ^ 2 + ‖v - ⟪u₀, v⟫_ℂ • u₀‖ ^ 2 = 1 := by
    linarith [sq ‖⟪u₀, v⟫_ℂ‖, sq ‖v - ⟪u₀, v⟫_ℂ • u₀‖]
  exact ⟨hp, by nlinarith [norm_nonneg ⟪u₀, v⟫_ℂ, sq_nonneg ‖v - ⟪u₀, v⟫_ℂ • u₀‖],
    by nlinarith [norm_nonneg (v - ⟪u₀, v⟫_ℂ • u₀), sq_nonneg ‖⟪u₀, v⟫_ℂ‖]⟩

private lemma norm_inner_toEuclideanLin_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (u v : EuclideanSpace ℂ m) :
    ‖⟪u, Matrix.toEuclideanLin A v⟫_ℂ‖ ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  rw [← star_dotProduct_mulVec_eq_inner]
  let M : Matrix m m ℂ := Matrix.of fun a b ↦ v.ofLp a * star (u.ofLp b)
  have htr : star u.ofLp ⬝ᵥ A.mulVec v.ofLp = ⟪Aᴴ, M⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, M, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA : ‖Aᴴ‖ = ‖A‖ := by
    have hsq : ‖Aᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.conjTranspose_apply]
    nlinarith [norm_nonneg Aᴴ, norm_nonneg A]
  have hM : ‖M‖ = ‖u‖ * ‖v‖ := by
    have hsq : ‖M‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, mul_comm, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [M, Complex.normSq_eq_norm_sq, mul_pow]
    nlinarith [norm_nonneg M, mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  rw [htr]; exact (norm_inner_le_norm _ _).trans_eq (by rw [hA, hM, mul_assoc])

private lemma pureStateDensity_mul_self {m : Type*} [Fintype m] {u : EuclideanSpace ℂ m}
    (hu : ‖u‖ = 1) : pureStateDensity u * pureStateDensity u = pureStateDensity u := by
  ext a b; simp only [Matrix.mul_apply, pureStateDensity_apply]
  have htr := trace_pureStateDensity u; rw [hu] at htr
  have h1 : ∑ c : m, star (u.ofLp c) * u.ofLp c = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, pureStateDensity_apply, mul_comm] using htr
  calc ∑ c : m, u.ofLp a * star (u.ofLp c) * (u.ofLp c * star (u.ofLp b))
      = u.ofLp a * star (u.ofLp b) * ∑ c : m, star (u.ofLp c) * u.ofLp c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = u.ofLp a * star (u.ofLp b) := by rw [h1, mul_one]

private lemma eigenvalues_eq_zero_or_of_mul_self_eq_smul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {c : ℝ} (hsq : A * A = c • A) (k : m) :
    hA.eigenvalues k = 0 ∨ hA.eigenvalues k = c := by
  set vk := (hA.eigenvectorBasis k).ofLp
  have hev : A.mulVec vk = (hA.eigenvalues k : ℂ) • vk := by
    simpa [← Complex.coe_smul] using hA.mulVec_eigenvectorBasis k
  have hnorm : star vk ⬝ᵥ vk = 1 := by
    rw [star_dotProduct_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.norm_eq_one k]; simp
  have hmul := congrArg (fun M : Matrix m m ℂ ↦ star vk ⬝ᵥ M.mulVec vk) hsq
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hev, Matrix.mulVec_smul,
    ← Complex.coe_smul, smul_smul, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at hmul
  have hreal : hA.eigenvalues k ^ 2 = c * hA.eigenvalues k :=
    Complex.ofReal_injective (by simpa [sq] using hmul)
  rcases mul_eq_zero.mp (show hA.eigenvalues k * (hA.eigenvalues k - c) = 0 by linarith) with
    h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

private lemma pureStateDensity_mul_cfc_log_self {m : Type*} [Fintype m] [DecidableEq m]
    {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) :
    pureStateDensity ψ * cfc Real.log (pureStateDensity ψ) = 0 := by
  have hH := isHermitian_pureStateDensity ψ
  have hsq : pureStateDensity ψ * pureStateDensity ψ = (1 : ℝ) • pureStateDensity ψ := by
    rw [one_smul, pureStateDensity_mul_self hψ]
  rw [hH.mul_cfc, cfc_congr (g := fun _ : ℝ ↦ (0 : ℝ)) fun x hx ↦ by
    rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH] at hx; obtain ⟨k, rfl⟩ := hx
    rcases eigenvalues_eq_zero_or_of_mul_self_eq_smul hH hsq k with h | h <;> simp [h],
    cfc_const_zero ℝ (pureStateDensity ψ)]

private lemma isHermitian_rayleigh_eq_sum_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : EuclideanSpace ℂ m) :
    RCLike.re (star v.ofLp ⬝ᵥ A.mulVec v.ofLp) =
      ∑ k : m, hA.eigenvalues k * ‖⟪hA.eigenvectorBasis k, v⟫_ℂ‖ ^ 2 := by
  rw [star_dotProduct_mulVec_eq_inner]
  conv_lhs => rw [(hA.eigenvectorBasis.sum_repr' v).symm]
  rw [Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hA, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.re_to_complex, ← Complex.ofReal_pow]

private lemma log_exp_add_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.log (Real.exp a + b) ≤ a + b * Real.exp (-a) := by
  have hfac : Real.exp a + b = Real.exp a * (1 + b * Real.exp (-a)) := by
    rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hfac, Real.log_mul (Real.exp_pos a).ne' (by positivity), Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + b * Real.exp (-a) by positivity)]

private lemma abs_rayleigh_sub_le_of_decomp {m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m m ℂ) {u₀ v : EuclideanSpace ℂ m} (hu₀ : ‖u₀‖ = 1) (hv : ‖v‖ = 1) :
    let r : EuclideanSpace ℂ m := v - ⟪u₀, v⟫_ℂ • u₀
    |RCLike.re (star v.ofLp ⬝ᵥ W.mulVec v.ofLp) -
        RCLike.re (star u₀.ofLp ⬝ᵥ W.mulVec u₀.ofLp)| ≤
      2 * ‖W‖ * ‖r‖ ^ 2 + 2 * ‖W‖ * ‖r‖ := by
  intro r; set a : ℂ := ⟪u₀, v⟫_ℂ; obtain ⟨hpyth, ha_le, _⟩ := orth_decomp_pyth hu₀ hv
  set L := Matrix.toEuclideanLin W
  have hdiff : ⟪v, L v⟫_ℂ - ⟪u₀, L u₀⟫_ℂ = ((-‖r‖ ^ 2 : ℝ) : ℂ) * ⟪u₀, L u₀⟫_ℂ +
      star a * ⟪u₀, L r⟫_ℂ + a * ⟪r, L u₀⟫_ℂ + ⟪r, L r⟫_ℂ := by
    have hstar : (starRingEnd ℂ) a * a = ((1 - ‖r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, show ‖a‖ ^ 2 = 1 - ‖r‖ ^ 2 by linarith]
    conv_lhs => rw [show v = a • u₀ + r by dsimp [r]; abel]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, ← mul_assoc, hstar, Complex.star_def]
    push_cast; ring
  rw [star_dotProduct_mulVec_eq_inner, star_dotProduct_mulVec_eq_inner, ← map_sub, hdiff,
    RCLike.re_to_complex]
  have hW00 := norm_inner_toEuclideanLin_le W u₀ u₀; rw [hu₀, mul_one, mul_one] at hW00
  have hW0r := norm_inner_toEuclideanLin_le W u₀ r; rw [hu₀, mul_one] at hW0r
  have hWr0 := norm_inner_toEuclideanLin_le W r u₀; rw [hu₀, mul_one] at hWr0
  have hWrr := norm_inner_toEuclideanLin_le W r r
  have h1 : ‖((-‖r‖ ^ 2 : ℝ) : ℂ) * ⟪u₀, L u₀⟫_ℂ‖ ≤ ‖W‖ * ‖r‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ‖r‖]
  have h2 : ‖star a * ⟪u₀, L r⟫_ℂ‖ ≤ ‖W‖ * ‖r‖ := by
    rw [norm_mul, norm_star]
    exact (mul_le_mul ha_le hW0r (norm_nonneg _) zero_le_one).trans (by linarith)
  have h3 : ‖a * ⟪r, L u₀⟫_ℂ‖ ≤ ‖W‖ * ‖r‖ := by
    rw [norm_mul]; exact (mul_le_mul ha_le hWr0 (norm_nonneg _) zero_le_one).trans (by linarith)
  have h4 : ‖⟪r, L r⟫_ℂ‖ ≤ ‖W‖ * ‖r‖ ^ 2 := by nlinarith [sq ‖r‖]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h123 := (norm_add_le (((-‖r‖ ^ 2 : ℝ) : ℂ) * ⟪u₀, L u₀⟫_ℂ + star a * ⟪u₀, L r⟫_ℂ)
    (a * ⟪r, L u₀⟫_ℂ)).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-! ### Section 1: Bregman Sublevel Sets, Pinsker Containment, and Pure-State Entropy -/

section BregmanSublevels

/-- Exact formula for Umegaki real relative entropy from a pure state `|ψ⟩⟨ψ|` to `mmwMap Y`:
`D(|ψ⟩⟨ψ| ‖ mmwMap Y) = log(re Tr(exp Y)) - re ⟨ψ, Y ψ⟩`. -/
theorem realRelativeEntropy_pure_mmwMap_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) {Y : Matrix m m ℂ} (hY : Y.IsHermitian) :
    Matrix.realRelativeEntropy (pureStateDensity ψ) (mmwMap Y) =
      Real.log (RCLike.re (NormedSpace.exp Y).trace) -
        RCLike.re (star ψ.ofLp ⬝ᵥ Y.mulVec ψ.ofLp) := by
  have hlog : cfc Real.log (mmwMap Y) =
      Y - Real.log (RCLike.re (NormedSpace.exp Y).trace) • (1 : Matrix m m ℂ) := by
    simpa [mmwMap_def] using hY.neg.cfc_log_gibbsDensity 1
  rw [Matrix.realRelativeEntropy_def, mul_sub, pureStateDensity_mul_cfc_log_self hψ, zero_sub,
    hlog, mul_sub, mul_smul_comm, mul_one, Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_smul,
    (isDensityMatrix_pureStateDensity_iff.mpr hψ).trace,
    Matrix.trace_mul_comm (pureStateDensity ψ) Y, trace_mul_pureStateDensity, map_neg, map_sub,
    RCLike.smul_re, RCLike.one_re, mul_one]; ring

/-- The Bregman (quantum relative-entropy) sublevel set
`{X ∈ jointSpectraplex d | (∀ i, (X i).PosDef) ∧ jointRealRelativeEntropy Xstar X < ε}`
(`Appendix/App-General.tex:129-140`). -/
def bregmanSublevel {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (Xstar : JointMatrix d) (ε : ℝ) : Set (JointMatrix d) :=
  {X ∈ jointSpectraplex d | (∀ i, (X i).PosDef) ∧ jointRealRelativeEntropy Xstar X < ε}

@[simp]
theorem mem_bregmanSublevel_iff {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Xstar X : JointMatrix d} {ε : ℝ} :
    X ∈ bregmanSublevel Xstar ε ↔
      X ∈ jointSpectraplex d ∧ (∀ i, (X i).PosDef) ∧ jointRealRelativeEntropy Xstar X < ε :=
  Iff.rfl

/-- Monotonicity of Bregman sublevel sets in the radius `ε` (`Appendix/App-General.tex:140`). -/
theorem bregmanSublevel_mono {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (Xstar : JointMatrix d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    bregmanSublevel Xstar ε₁ ⊆ bregmanSublevel Xstar ε₂ :=
  fun _ hX ↦ ⟨hX.1, hX.2.1, lt_of_lt_of_le hX.2.2 h⟩

/-- Pinsker containment of Bregman sublevel sets inside Frobenius balls:
`bregmanSublevel Xstar (r ^ 2 / 2) ⊆ Metric.ball Xstar r`. -/
theorem bregmanSublevel_subset_ball {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Xstar : JointMatrix d} (hXstar : Xstar ∈ jointSpectraplex d)
    {r : ℝ} (hr : 0 < r) :
    bregmanSublevel Xstar (r ^ 2 / 2) ⊆ Metric.ball Xstar r := by
  intro X hX; rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  nlinarith [half_norm_sub_sq_le_jointRealRelativeEntropy hXstar hX.1 hX.2.1, hX.2.2,
    norm_nonneg (Xstar - X)]

private lemma realRelativeEntropy_pure_mmwMap_smul_lt {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : Matrix m m ℂ, Y.IsHermitian ∧
      Matrix.realRelativeEntropy (pureStateDensity ψ) (mmwMap Y) < δ := by
  set c : ℝ := max 1 (Real.log ((Fintype.card m : ℝ) / δ) + 1)
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  let Y : Matrix m m ℂ := c • pureStateDensity ψ
  have hY : Y.IsHermitian := (isHermitian_pureStateDensity ψ).smul (IsSelfAdjoint.all c)
  have hspec := eigenvalues_eq_zero_or_of_mul_self_eq_smul hY (by
    dsimp [Y]; rw [smul_mul_assoc, mul_smul_comm, pureStateDensity_mul_self hψ])
  let S : Finset m := Finset.univ.filter fun k ↦ hY.eigenvalues k = c
  have htr_psi := (isDensityMatrix_pureStateDensity_iff.mpr hψ).trace
  have hS_card : (S.card : ℝ) = 1 := by
    have hYtr : RCLike.re Y.trace = c := by
      dsimp [Y]; rw [Matrix.trace_smul, htr_psi]; simp [Complex.real_smul]
    rw [hY.trace_eq_sum_eigenvalues, map_sum] at hYtr
    have hsum : ∑ k : m, hY.eigenvalues k = (S.card : ℝ) * c := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_eq_zero (fun k hk ↦
        (hspec k).resolve_right (by simpa [S] using (Finset.mem_sdiff.mp hk).2)), zero_add,
        Finset.sum_congr rfl (fun k hk ↦ (Finset.mem_filter.mp hk).2), Finset.sum_const,
        nsmul_eq_mul]
    exact mul_right_cancel₀ hc_pos.ne' (by simpa [RCLike.re_to_complex, hsum] using hYtr)
  have htr_exp_le : RCLike.re (NormedSpace.exp Y).trace ≤ Real.exp c + (Fintype.card m : ℝ) := by
    rw [hY.re_trace_exp_eq_sum_exp_eigenvalues, ← Finset.sum_sdiff (Finset.subset_univ S),
      add_comm, Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
      Finset.sum_const, nsmul_eq_mul, hS_card, one_mul, Finset.sum_congr rfl (fun k hk ↦ by
        rw [(hspec k).resolve_right (by simpa [S] using (Finset.mem_sdiff.mp hk).2),
          Real.exp_zero]),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((Finset.univ \ S).card : ℝ) ≤ Fintype.card m := by exact_mod_cast Finset.card_le_univ _
    linarith
  have hray : RCLike.re (star ψ.ofLp ⬝ᵥ Y.mulVec ψ.ofLp) = c := by
    rw [← trace_mul_pureStateDensity]; dsimp [Y]
    rw [smul_mul_assoc, pureStateDensity_mul_self hψ, Matrix.trace_smul, htr_psi]
    simp [Complex.real_smul]
  refine ⟨Y, hY, ?_⟩; rw [realRelativeEntropy_pure_mmwMap_eq hψ hY, hray]
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_lt : Real.exp (-c) < δ / (Fintype.card m : ℝ) :=
    (Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos hcard_pos hδ), inv_div])
  linarith [Real.log_le_log hY.re_trace_exp_pos htr_exp_le, log_exp_add_le c hcard_pos.le,
    (mul_lt_mul_of_pos_left hexp_lt hcard_pos).trans_eq (mul_div_cancel₀ δ hcard_pos.ne')]

/-- Non-vacuity and closure of Bregman sublevel sets around any pure-state profile `Xstar`:
for every `ε > 0` and `ρ > 0`, there exists a Hermitian dual profile `Y₀` such that
`jointMmwMap Y₀ ∈ bregmanSublevel Xstar ε` and `‖jointMmwMap Y₀ - Xstar‖ < ρ`. -/
theorem exists_posDef_mem_bregmanSublevel {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    {Xstar : JointMatrix d} (hXstar : Xstar ∈ jointSpectraplex d)
    (hpure : ∀ i, ∃ ψ : EuclideanSpace ℂ (d i), ‖ψ‖ = 1 ∧ Xstar i = pureStateDensity ψ)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ Y₀ : JointMatrix d, (∀ i, (Y₀ i).IsHermitian) ∧
      jointMmwMap Y₀ ∈ bregmanSublevel Xstar ε ∧ ‖jointMmwMap Y₀ - Xstar‖ < ρ := by
  by_cases hι : Nonempty ι
  · set η : ℝ := min ε (ρ ^ 2 / 2)
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    set δ : ℝ := η / (Fintype.card ι : ℝ)
    have hex : ∀ i, ∃ Yi : Matrix (d i) (d i) ℂ, Yi.IsHermitian ∧
        Matrix.realRelativeEntropy (Xstar i) (mmwMap Yi) < δ := fun i ↦ by
      obtain ⟨ψ, hψ, hXi⟩ := hpure i; rw [hXi]
      exact realRelativeEntropy_pure_mmwMap_smul_lt hψ
        (div_pos (lt_min hε (by positivity)) hcard_pos)
    choose Yf hYf_herm hYf_lt using hex; let Y₀ : JointMatrix d := WithLp.toLp 2 Yf
    have hmem_η : jointMmwMap Y₀ ∈ bregmanSublevel Xstar η :=
      ⟨jointMmwMap_mem_jointSpectraplex hYf_herm, posDef_jointMmwMap hYf_herm, by
        rw [jointRealRelativeEntropy_def]
        refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (g := fun _ ↦ δ) fun i _ ↦ ?_).trans_eq (by simp [δ, mul_div_cancel₀ _ hcard_pos.ne'])
        rw [jointMmwMap_apply]; exact hYf_lt i⟩
    have hball := bregmanSublevel_subset_ball hXstar hρ
      (bregmanSublevel_mono Xstar (min_le_right _ _) hmem_η)
    rw [Metric.mem_ball, dist_eq_norm] at hball
    exact ⟨Y₀, hYf_herm, bregmanSublevel_mono Xstar (min_le_left _ _) hmem_η, hball⟩
  · rw [not_nonempty_iff] at hι
    refine ⟨0, fun i ↦ isEmptyElim i,
      ⟨mem_jointSpectraplex_of_forall fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, ?_⟩, ?_⟩
    · rw [jointRealRelativeEntropy_def, Finset.univ_eq_empty, Finset.sum_empty]; exact hε
    · rw [show jointMmwMap (0 : JointMatrix d) - Xstar = 0 from PiLp.ext fun i ↦ isEmptyElim i,
        norm_zero]; exact hρ

end BregmanSublevels

/-! ### Section 2: Uniform Dual-Perturbation Stability Around Pure States -/

section DualPerturbationStability

/-- Uniform dual-perturbation stability of Umegaki relative entropy at a pure state `|ψ⟩⟨ψ|`:
if `D(|ψ⟩⟨ψ| ‖ mmwMap Y) < ε₀` and `‖W‖ ≤ B₀`, then `D(|ψ⟩⟨ψ| ‖ mmwMap (Y + W)) < ε`. -/
theorem exists_realRelativeEntropy_mmwMap_add_lt {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀)
    (hε : 0 < ε) :
    ∃ ε₀ > 0, ∀ Y W : Matrix m m ℂ, Y.IsHermitian → W.IsHermitian → ‖W‖ ≤ B₀ →
      Matrix.realRelativeEntropy (pureStateDensity ψ) (mmwMap Y) < ε₀ →
      Matrix.realRelativeEntropy (pureStateDensity ψ) (mmwMap (Y + W)) < ε := by
  by_cases hsub : Subsingleton m
  · refine ⟨1, one_pos, fun Y W hY hW _ _ ↦ ?_⟩
    have heq : mmwMap (Y + W) = pureStateDensity ψ := by
      ext a b; obtain rfl : a = b := Subsingleton.elim a b
      have htr : ∀ A : Matrix m m ℂ, A.trace = A a a := fun A ↦ by
        simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_subsingleton _ a]
      rw [← htr (mmwMap (Y + W)), ← htr (pureStateDensity ψ),
        (isDensityMatrix_pureStateDensity_iff.mpr hψ).trace,
        (isDensityMatrix_mmwMap (hY.add hW)).trace]
    rw [heq, Matrix.realRelativeEntropy_self]; exact hε
  · set B : ℝ := B₀ + 1; have hB_pos : 0 < B := by positivity
    set d : ℝ := (Fintype.card m : ℝ); have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    set M : ℝ := max (2 * B + 4 * B ^ 2 / ε + 1) (6 * B + 2 * |Real.log (4 * d / ε)| + 1)
    have hM_ge1 : 2 * B + 4 * B ^ 2 / ε + 1 ≤ M := le_max_left _ _
    have hM_ge2 : 6 * B + 2 * |Real.log (4 * d / ε)| + 1 ≤ M := le_max_right _ _
    have hM_sub_pos : 0 < M - 2 * B := by linarith [show 0 ≤ 4 * B ^ 2 / ε by positivity]
    have hM_pos : 0 < M := by linarith
    set ε₀ : ℝ := min (Real.log (1 + Real.exp (-M))) (min (ε / 4) (M * (ε / (16 * B)) ^ 2))
    refine ⟨ε₀, lt_min (Real.log_pos (by linarith [Real.exp_pos (-M)]))
      (lt_min (by positivity) (by positivity)), fun Y W hY hW hW_le hD_lt ↦ ?_⟩
    have hW_leB : ‖W‖ ≤ B := le_trans hW_le (by linarith)
    obtain ⟨k₀, -, hk₀_max⟩ := Finset.exists_max_image Finset.univ hY.eigenvalues
      Finset.univ_nonempty
    set lmax : ℝ := hY.eigenvalues k₀
    let Y' : Matrix m m ℂ := Y + (-lmax) • (1 : Matrix m m ℂ)
    have hY' : Y'.IsHermitian := hY.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
    rw [← show mmwMap (Y' + W) = mmwMap (Y + W) from by
      rw [show Y' + W = (Y + W) + (-lmax) • (1 : Matrix m m ℂ) by dsimp [Y']; abel]
      exact mmwMap_add_real_smul_one (hY.add hW) (-lmax)]
    rw [← mmwMap_add_real_smul_one hY (-lmax)] at hD_lt
    let u : m → EuclideanSpace ℂ m := fun k ↦ hY.eigenvectorBasis k
    let u₀ : EuclideanSpace ℂ m := u k₀
    have hu₀_norm : ‖u₀‖ = 1 := hY.eigenvectorBasis.orthonormal.norm_eq_one k₀
    let μ : m → ℝ := fun k ↦ hY.eigenvalues k - lmax
    have hμ_k₀ : μ k₀ = 0 := sub_self lmax
    have hray_Y' : ∀ v : EuclideanSpace ℂ m,
        RCLike.re (star v.ofLp ⬝ᵥ Y'.mulVec v.ofLp) = ∑ k : m, μ k * ‖⟪u k, v⟫_ℂ‖ ^ 2 := fun v ↦ by
      dsimp [Y']
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, star_dotProduct_self_eq_norm_sq]
      change (star v.ofLp ⬝ᵥ Y.mulVec v.ofLp + -lmax • ((‖v‖ ^ 2 : ℝ) : ℂ)).re = _
      rw [Complex.add_re, show (star v.ofLp ⬝ᵥ Y.mulVec v.ofLp).re =
          ∑ k : m, hY.eigenvalues k * ‖⟪u k, v⟫_ℂ‖ ^ 2 from
          isHermitian_rayleigh_eq_sum_eigenvalues hY v,
        show (-lmax • ((‖v‖ ^ 2 : ℝ) : ℂ)).re = -lmax * ‖v‖ ^ 2 by
          rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re],
        ← hY.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [μ, u]; ring
    have hexp_Y' : RCLike.re (NormedSpace.exp Y').trace = ∑ k : m, Real.exp (μ k) := by
      have hexp1 : NormedSpace.exp ((-lmax) • (1 : Matrix m m ℂ)) =
          Real.exp (-lmax) • (1 : Matrix m m ℂ) := by
        rw [show (-lmax) • (1 : Matrix m m ℂ) = Matrix.diagonal (fun _ ↦ ((-lmax : ℝ) : ℂ)) by
          ext a b; simp [Matrix.diagonal, Matrix.one_apply, Complex.real_smul], Matrix.exp_diagonal]
        ext a b
        simp [Matrix.diagonal, Matrix.one_apply, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ,
          Complex.real_smul]
      dsimp [Y']
      rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right Y).smul_right (-lmax)), hexp1,
        mul_smul_comm, mul_one, Matrix.trace_smul]
      change (Real.exp (-lmax) • (NormedSpace.exp Y).trace).re = _
      rw [Complex.real_smul, Complex.re_ofReal_mul, show (NormedSpace.exp Y).trace.re =
          ∑ k : m, Real.exp (hY.eigenvalues k) from hY.re_trace_exp_eq_sum_exp_eigenvalues,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.exp_add]; congr 1; dsimp [μ]; ring
    rw [realRelativeEntropy_pure_mmwMap_eq hψ hY', hexp_Y'] at hD_lt
    have hsum_ge1 : (1 : ℝ) ≤ ∑ k : m, Real.exp (μ k) :=
      (by rw [hμ_k₀, Real.exp_zero] : (1 : ℝ) = Real.exp (μ k₀)).trans_le <|
        Finset.single_le_sum (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k₀)
    have hray_psi_np : RCLike.re (star ψ.ofLp ⬝ᵥ Y'.mulVec ψ.ofLp) ≤ 0 := by
      rw [hray_Y' ψ]; exact Finset.sum_nonpos fun k _ ↦
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hk₀_max k (Finset.mem_univ k)))
          (sq_nonneg _)
    have hlog_lt : Real.log (∑ k : m, Real.exp (μ k)) < ε₀ := by linarith [Real.log_nonneg hsum_ge1]
    have hray_psi_gt : -ε₀ < RCLike.re (star ψ.ofLp ⬝ᵥ Y'.mulVec ψ.ofLp) := by
      linarith [Real.log_nonneg hsum_ge1]
    have hμ_gap : ∀ k : m, k ≠ k₀ → μ k < -M := fun k hk ↦ by
      have hpair : 1 + Real.exp (μ k) ≤ ∑ j : m, Real.exp (μ j) := by
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({k₀, k} : Finset m)) (fun j _ _ ↦ (Real.exp_pos (μ j)).le)
        rwa [Finset.sum_pair hk.symm, hμ_k₀, Real.exp_zero] at h2
      have hsum_lt : ∑ j : m, Real.exp (μ j) < Real.exp ε₀ := by
        have := Real.exp_lt_exp.mpr hlog_lt; rwa [Real.exp_log (by linarith)] at this
      have hexp_ε₀ : Real.exp ε₀ ≤ 1 + Real.exp (-M) :=
        (Real.exp_le_exp.mpr (min_le_left _ _)).trans_eq
          (Real.exp_log (by linarith [Real.exp_pos (-M)]))
      exact Real.exp_lt_exp.mp (by linarith)
    have hray_Y'_le : ∀ v : EuclideanSpace ℂ m, ‖v‖ = 1 →
        RCLike.re (star v.ofLp ⬝ᵥ Y'.mulVec v.ofLp) ≤ -M * ‖v - ⟪u₀, v⟫_ℂ • u₀‖ ^ 2 := by
      intro v hv; have hpyth := (orth_decomp_pyth hu₀_norm hv).1
      have herase : ∑ k ∈ Finset.univ.erase k₀, ‖⟪u k, v⟫_ℂ‖ ^ 2 = ‖v - ⟪u₀, v⟫_ℂ • u₀‖ ^ 2 := by
        have hp : ∑ k : m, ‖⟪u k, v⟫_ℂ‖ ^ 2 = 1 := by
          rw [hY.eigenvectorBasis.sum_sq_norm_inner_right v, hv, one_pow]
        linarith [Finset.add_sum_erase Finset.univ (fun k ↦ ‖⟪u k, v⟫_ℂ‖ ^ 2) (Finset.mem_univ k₀)]
      rw [hray_Y' v, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hμ_k₀, zero_mul,
        zero_add, ← herase, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (hμ_gap k (Finset.ne_of_mem_erase hk)).le (sq_nonneg _)
    set rψ : EuclideanSpace ℂ m := ψ - ⟪u₀, ψ⟫_ℂ • u₀
    have hrψ_sq_lt : ‖rψ‖ ^ 2 < ε₀ / M :=
      (lt_div_iff₀ hM_pos).mpr (by linarith only [hray_psi_gt, hray_Y'_le ψ hψ])
    have hrψ_le1 : ‖rψ‖ ≤ 1 := (orth_decomp_pyth hu₀_norm hψ).2.2
    set w₀ : ℝ := RCLike.re (star u₀.ofLp ⬝ᵥ W.mulVec u₀.ofLp)
    have hW_psi_ge : w₀ - 4 * B * ‖rψ‖ ≤ RCLike.re (star ψ.ofLp ⬝ᵥ W.mulVec ψ.ofLp) := by
      have habs := (abs_le.mp (abs_rayleigh_sub_le_of_decomp W hu₀_norm hψ)).1
      nlinarith only [habs, hW_leB, norm_nonneg W, norm_nonneg rψ,
        show ‖rψ‖ ^ 2 ≤ ‖rψ‖ by nlinarith only [hrψ_le1, norm_nonneg rψ]]
    set Z : Matrix m m ℂ := Y' + W; have hZ : Z.IsHermitian := hY'.add hW
    have heig_le : ∀ j : m,
        let rj := hZ.eigenvectorBasis j - ⟪u₀, hZ.eigenvectorBasis j⟫_ℂ • u₀
        hZ.eigenvalues j ≤ w₀ - (M - 2 * B) * ‖rj‖ ^ 2 + 2 * B * ‖rj‖ := by
      intro j rj; set vj := hZ.eigenvectorBasis j
      have hvj : ‖vj‖ = 1 := hZ.eigenvectorBasis.orthonormal.norm_eq_one j
      have hZ_ray : hZ.eigenvalues j = RCLike.re (star vj.ofLp ⬝ᵥ Z.mulVec vj.ofLp) := by
        have hev : Z.mulVec vj.ofLp = (hZ.eigenvalues j : ℂ) • vj.ofLp := by
          simpa [← Complex.coe_smul] using hZ.mulVec_eigenvectorBasis j
        rw [hev, dotProduct_smul, star_dotProduct_self_eq_norm_sq, hvj]; simp
      have hsplit : RCLike.re (star vj.ofLp ⬝ᵥ Z.mulVec vj.ofLp) =
          RCLike.re (star vj.ofLp ⬝ᵥ Y'.mulVec vj.ofLp) +
            RCLike.re (star vj.ofLp ⬝ᵥ W.mulVec vj.ofLp) := by
        dsimp [Z]; rw [Matrix.add_mulVec, dotProduct_add]; exact Complex.add_re _ _
      have hW_b := (abs_le.mp (abs_rayleigh_sub_le_of_decomp W hu₀_norm hvj)).2
      nlinarith only [hZ_ray, hsplit, hW_b, hW_leB, hray_Y'_le vj hvj, sq_nonneg ‖rj‖,
        norm_nonneg rj]
    have heig_all : ∀ j : m, hZ.eigenvalues j ≤ w₀ + B ^ 2 / (M - 2 * B) := fun j ↦ by
      set rj := hZ.eigenvectorBasis j - ⟪u₀, hZ.eigenvectorBasis j⟫_ℂ • u₀
      have hsq : 0 ≤ (M - 2 * B) * (‖rj‖ - B / (M - 2 * B)) ^ 2 := by positivity
      have hexp : (M - 2 * B) * (‖rj‖ - B / (M - 2 * B)) ^ 2 =
          (M - 2 * B) * ‖rj‖ ^ 2 - 2 * B * ‖rj‖ + B ^ 2 / (M - 2 * B) := by
        field_simp [hM_sub_pos.ne']; ring
      linarith only [heig_le j, hsq, hexp]
    let S : Finset m := Finset.univ.filter fun j ↦
      ‖hZ.eigenvectorBasis j - ⟪u₀, hZ.eigenvectorBasis j⟫_ℂ • u₀‖ ^ 2 < (1 / 2 : ℝ)
    have hS_card : S.card ≤ 1 := by
      by_contra hgt; push Not at hgt; obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
      have hcomp (j : m) (hj : j ∈ S) : (1 / 2 : ℝ) < ‖⟪hZ.eigenvectorBasis j, u₀⟫_ℂ‖ ^ 2 := by
        have hpyth := (orth_decomp_pyth hu₀_norm (hZ.eigenvectorBasis.orthonormal.norm_eq_one j)).1
        rw [← inner_conj_symm, RCLike.norm_conj]; linarith only [hpyth, (Finset.mem_filter.mp hj).2]
      have hpair : ‖⟪hZ.eigenvectorBasis j₁, u₀⟫_ℂ‖ ^ 2 +
          ‖⟪hZ.eigenvectorBasis j₂, u₀⟫_ℂ‖ ^ 2 ≤ 1 := by
        rw [← show ∑ j : m, ‖⟪hZ.eigenvectorBasis j, u₀⟫_ℂ‖ ^ 2 = 1 by
          rw [hZ.eigenvectorBasis.sum_sq_norm_inner_right u₀, hu₀_norm, one_pow],
          ← Finset.sum_pair (f := fun j ↦ ‖⟪hZ.eigenvectorBasis j, u₀⟫_ℂ‖ ^ 2) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      linarith only [hpair, hcomp j₁ hj₁, hcomp j₂ hj₂]
    have heig_out : ∀ j ∈ Finset.univ \ S, hZ.eigenvalues j ≤ w₀ - M / 2 + 3 * B := fun j hj ↦ by
      set rj := hZ.eigenvectorBasis j - ⟪u₀, hZ.eigenvectorBasis j⟫_ℂ • u₀
      have hge : (1 / 2 : ℝ) ≤ ‖rj‖ ^ 2 :=
        not_lt.mp (by simpa [S, rj] using (Finset.mem_sdiff.mp hj).2)
      nlinarith only [heig_le j, hge, hM_sub_pos, hB_pos,
        (orth_decomp_pyth hu₀_norm (hZ.eigenvectorBasis.orthonormal.norm_eq_one j)).2.2]
    set a_term : ℝ := B ^ 2 / (M - 2 * B); set b_term : ℝ := d * Real.exp (-M / 2 + 3 * B)
    have htrZ_le : RCLike.re (NormedSpace.exp Z).trace ≤
        Real.exp w₀ * (Real.exp a_term + b_term) := by
      rw [hZ.re_trace_exp_eq_sum_exp_eigenvalues, ← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS_sum : ∑ j ∈ S, Real.exp (hZ.eigenvalues j) ≤ Real.exp w₀ * Real.exp a_term :=
        (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr (heig_all j)).trans <| by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card : (S.card : ℝ) ≤ 1)
            (Real.exp_pos _).le).trans_eq (by rw [one_mul, Real.exp_add])
      have hcomp_sum : ∑ j ∈ Finset.univ \ S, Real.exp (hZ.eigenvalues j) ≤
          Real.exp w₀ * b_term :=
        (Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr (heig_out j hj)).trans <| by
          simp only [Finset.sum_const, nsmul_eq_mul,
            show w₀ - M / 2 + 3 * B = w₀ + (-M / 2 + 3 * B) by ring]
          have hc : ((Finset.univ \ S).card : ℝ) ≤ d := by
            dsimp [d]; exact_mod_cast Finset.card_le_univ _
          exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq
            (by rw [Real.exp_add]; dsimp [b_term]; ring)
      linarith only [hS_sum, hcomp_sum]
    have hlogZ_le : Real.log (RCLike.re (NormedSpace.exp Z).trace) ≤ w₀ + a_term + b_term := by
      have h1 := Real.log_le_log hZ.re_trace_exp_pos htrZ_le
      rw [Real.log_mul (Real.exp_pos w₀).ne' (by positivity), Real.log_exp] at h1
      have ha_nn : 0 ≤ a_term := by positivity
      have hb_nn : 0 ≤ b_term := by positivity
      nlinarith only [h1, hb_nn, log_exp_add_le a_term hb_nn,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha_nn)]
    have ha_le : a_term ≤ ε / 4 := by
      rw [div_le_iff₀ hM_sub_pos]
      nlinarith only [hM_ge1, hε, show (4 * B ^ 2 / ε) * (ε / 4) = B ^ 2 by field_simp [hε.ne']]
    have hb_le : b_term ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [hM_ge2, le_abs_self (Real.log (4 * d / ε))] :
          -M / 2 + 3 * B ≤ -Real.log (4 * d / ε))) hd_pos.le).trans_eq <| by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hd_pos.ne', hε.ne']
    have hε₀_le : ε₀ ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hrψ_term_le : 4 * B * ‖rψ‖ ≤ ε / 4 := by
      have hdiv : ε₀ / M ≤ (ε / (16 * B)) ^ 2 := by
        rw [div_le_iff₀ hM_pos, mul_comm]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hnorm_le : ‖rψ‖ ≤ ε / (16 * B) := by
        nlinarith only [hrψ_sq_lt, hdiv, norm_nonneg rψ, show 0 ≤ ε / (16 * B) by positivity]
      exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq
        (by field_simp [hB_pos.ne']; ring)
    rw [realRelativeEntropy_pure_mmwMap_eq hψ hZ]
    have hZ_psi : RCLike.re (star ψ.ofLp ⬝ᵥ Z.mulVec ψ.ofLp) =
        RCLike.re (star ψ.ofLp ⬝ᵥ Y'.mulVec ψ.ofLp) +
          RCLike.re (star ψ.ofLp ⬝ᵥ W.mulVec ψ.ofLp) := by
      dsimp [Z]; rw [Matrix.add_mulVec, dotProduct_add]; exact Complex.add_re _ _
    linarith only [hlogZ_le, hZ_psi, hray_psi_gt, hW_psi_ge, ha_le, hb_le, hε₀_le, hrψ_term_le]

/-- Componentwise uniform dual-perturbation stability of `jointRealRelativeEntropy` around any
pure-state profile `Xstar`. -/
theorem exists_jointRealRelativeEntropy_jointMmwMap_add_lt {ι : Type*} [Fintype ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    {Xstar : JointMatrix d} {ψstar : ∀ i, EuclideanSpace ℂ (d i)}
    (hψ : ∀ i, ‖ψstar i‖ = 1) (hXstar : ∀ i, Xstar i = pureStateDensity (ψstar i))
    {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 < ε) :
    ∃ ε₀ > 0, ∀ Y W : JointMatrix d,
      (∀ i, (Y i).IsHermitian) → (∀ i, (W i).IsHermitian) → ‖W‖ ≤ B₀ →
      jointRealRelativeEntropy Xstar (jointMmwMap Y) < ε₀ →
      jointRealRelativeEntropy Xstar (jointMmwMap (Y + W)) < ε := by
  by_cases hι : Nonempty ι
  · have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    choose εf hεf_pos hεf_prop using fun i ↦
      exists_realRelativeEntropy_mmwMap_add_lt (hψ i) hB₀ (div_pos hε hcard_pos)
    set ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty εf
    refine ⟨ε₀, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hεf_pos i,
      fun Y W hY hW hW_le hD_lt ↦ ?_⟩
    have hnn : ∀ i, 0 ≤ Matrix.realRelativeEntropy (Xstar i) (jointMmwMap Y i) := fun i ↦ by
      rw [jointMmwMap_apply]
      have hker : LinearMap.ker (mmwMap (Y i)).mulVecLin ≤ LinearMap.ker (Xstar i).mulVecLin := by
        rw [LinearMap.ker_eq_bot.mpr (posDef_mmwMap (hY i)).mulVec_injective]; exact bot_le
      have hden : (Xstar i).IsDensityMatrix := by
        rw [hXstar i]; exact isDensityMatrix_pureStateDensity_iff.mpr (hψ i)
      nlinarith [hden.half_frobenius_norm_sub_sq_le_realRelativeEntropy
        (isDensityMatrix_mmwMap (hY i)) hker, sq_nonneg ‖Xstar i - mmwMap (Y i)‖]
    rw [jointRealRelativeEntropy_def]
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (g := fun _ ↦ ε / (Fintype.card ι : ℝ)) fun i _ ↦ ?_).trans_eq
      (by simp [mul_div_cancel₀ _ hcard_pos.ne'])
    have hDi_lt : Matrix.realRelativeEntropy (pureStateDensity (ψstar i)) (mmwMap (Y i)) <
        εf i := by
      rw [← hXstar i, ← jointMmwMap_apply Y i]
      have hle := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
      rw [← jointRealRelativeEntropy_def] at hle
      linarith [Finset.inf'_le εf (Finset.mem_univ i)]
    rw [jointMmwMap_apply, PiLp.add_apply, hXstar i]
    exact hεf_prop i (Y i) (W i) (hY i) (hW i) ((PiLp.norm_apply_le W i).trans hW_le) hDi_lt
  · rw [not_nonempty_iff] at hι
    refine ⟨1, one_pos, fun _ _ _ _ _ _ ↦ ?_⟩
    rw [jointRealRelativeEntropy_def, Finset.univ_eq_empty, Finset.sum_empty]; exact hε

end DualPerturbationStability

/-! ### Section 3: Deterministic Finite-Excursion Convergence (`App-General.tex:341-428`) -/

section FiniteExcursionConvergence

/-- Every variationally stable equilibrium `Xstar` admits a closed Frobenius ball of positive
radius on which the strict variational-stability inequality holds away from `Xstar`. -/
theorem QuantumGame.IsVariationallyStable.exists_closedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Outcomes : Type*}
    [Fintype Outcomes] {G : QuantumGame ι d Outcomes} {Xstar : JointMatrix d}
    (hVS : G.IsVariationallyStable Xstar) :
    ∃ r_ball > 0, ∀ X ∈ Metric.closedBall Xstar r_ball ∩ jointSpectraplex d, X ≠ Xstar →
      ∑ i, RCLike.re (G.payoffGrad i X * (X i - Xstar i)).trace < 0 := by
  obtain ⟨_, U, hU_nhds, hU⟩ := G.isVariationallyStable_iff.mp hVS
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU_nhds
  exact ⟨r, hr_pos, fun X hX hne ↦ hU X ⟨hr_sub hX.1, hX.2⟩ hne⟩

/-- **Deterministic finite-excursion convergence bridge** (repairing `App-General.tex:358`):
if the `(3MW)` primal sequence `X t = mmwPrimalSeq Y₀ γ Vhat t` eventually stays in a closed
variational-stability ball around `Xstar`, has summable weighted variational drift, and satisfies
the Cauchy-tail condition for cumulative step-size-weighted gradient errors against
`jointProjTraceless (G.jointPayoffGrad (X s))`, with `¬ Summable γ` and `γ t → 0`, then
`X t → Xstar`. -/
theorem tendsto_mmwPrimalSeq_of_summable_drift_and_cauchy_err {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    [∀ i, Nonempty (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) {Xstar : JointMatrix d} {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hVS_ball : ∀ X ∈ Metric.closedBall Xstar r_ball ∩ jointSpectraplex d, X ≠ Xstar →
      ∑ i, RCLike.re (G.payoffGrad i X * (X i - Xstar i)).trace < 0)
    {Y₀ : JointMatrix d} {γ : ℕ → ℝ} {Vhat : ℕ → JointMatrix d}
    (hY₀ : ∀ i, (Y₀ i).IsHermitian) (hV : ∀ s i, (Vhat s i).IsHermitian)
    (hγ_nn : ∀ t, 0 ≤ γ t) (hγ_nsum : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    {T₀ : ℕ}
    (hstay : ∀ t ≥ T₀, mmwPrimalSeq Y₀ γ Vhat t ∈ Metric.closedBall Xstar r_ball)
    (hdrift : Summable fun t ↦
      γ (t + T₀) *
        (-∑ i, RCLike.re
          (G.payoffGrad i (mmwPrimalSeq Y₀ γ Vhat (t + T₀)) *
            (mmwPrimalSeq Y₀ γ Vhat (t + T₀) i - Xstar i)).trace))
    (hcauchy : ∀ δ > 0, ∃ N ≥ T₀, ∀ a ≥ N, ∀ b ≥ a,
      ‖∑ s ∈ Finset.Ico a b,
        γ s • (Vhat s - jointProjTraceless (G.jointPayoffGrad (mmwPrimalSeq Y₀ γ Vhat s)))‖ < δ) :
    Tendsto (mmwPrimalSeq Y₀ γ Vhat) atTop (𝓝 Xstar) := by
  let X := mmwPrimalSeq Y₀ γ Vhat; let Y := mmwDualSeq Y₀ γ Vhat
  let drift : JointMatrix d → ℝ :=
    fun Z ↦ -∑ i, RCLike.re (G.payoffGrad i Z * (Z i - Xstar i)).trace
  let err : ℕ → JointMatrix d := fun s ↦ Vhat s - jointProjTraceless (G.jointPayoffGrad (X s))
  have hYt : ∀ t i, (Y t i).IsHermitian := fun t i ↦ by
    induction t with
    | zero => dsimp [Y]; rw [mmwDualSeq_zero]; exact hY₀ i
    | succ s ih =>
      rw [show Y (s + 1) = Y s + γ s • Vhat s from mmwDualSeq_succ Y₀ γ Vhat s, PiLp.add_apply,
        PiLp.smul_apply]; exact ih.add ((hV s i).smul (IsSelfAdjoint.all (γ s)))
  have hX_eq : ∀ t, X t = jointMmwMap (Y t) := fun t ↦
    PiLp.ext fun i ↦ by dsimp [X, Y]; rw [mmwPrimalSeq_apply, jointMmwMap_apply]
  have hXt_mem : ∀ t, X t ∈ jointSpectraplex d := fun t ↦ by
    rw [hX_eq t]; exact jointMmwMap_mem_jointSpectraplex (hYt t)
  have hY_sub : ∀ {a b : ℕ}, a ≤ b → Y b - Y a = ∑ s ∈ Finset.Ico a b, γ s • Vhat s := by
    intro a b hab; dsimp [Y]
    rw [mmwDualSeq_eq_add_sum, mmwDualSeq_eq_add_sum, add_sub_add_left_eq_sub,
      ← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
  have hgrad_cont : Continuous (fun Z : JointMatrix d ↦ G.jointPayoffGrad Z) := by
    rw [show (fun Z : JointMatrix d ↦ G.jointPayoffGrad Z) =
        WithLp.toLp 2 ∘ fun Z i ↦ G.payoffGrad i Z from funext fun _ ↦ PiLp.ext fun _ ↦ by simp]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ G.continuous_payoffGrad i)
  obtain ⟨C, hC⟩ := (isCompact_jointSpectraplex d).exists_bound_of_continuousOn
    hgrad_cont.continuousOn
  set M_V : ℝ := max C 0 + 1; have hMV_pos : 0 < M_V := by positivity
  have hproj_le : ∀ s : ℕ, ‖jointProjTraceless (G.jointPayoffGrad (X s))‖ ≤ M_V := fun s ↦
    (norm_jointProjTraceless_le _).trans <|
      (hC (X s) (hXt_mem s)).trans (by linarith [le_max_left C 0])
  have hX_inc : ∀ {a b : ℕ}, a ≤ b →
      ‖X b - X a‖ ≤ M_V * (∑ s ∈ Finset.Ico a b, γ s) +
        ‖∑ s ∈ Finset.Ico a b, γ s • err s‖ := by
    intro a b hab
    have hsplit : ∑ s ∈ Finset.Ico a b, γ s • Vhat s =
        (∑ s ∈ Finset.Ico a b, γ s • jointProjTraceless (G.jointPayoffGrad (X s))) +
          ∑ s ∈ Finset.Ico a b, γ s • err s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by dsimp [err]; rw [← smul_add, add_sub_cancel]
    calc ‖X b - X a‖ ≤ ‖Y b - Y a‖ := by
          rw [hX_eq b, hX_eq a]; exact norm_jointMmwMap_sub_le (hYt a) (hYt b)
      _ ≤ ‖∑ s ∈ Finset.Ico a b, γ s • jointProjTraceless (G.jointPayoffGrad (X s))‖ +
            ‖∑ s ∈ Finset.Ico a b, γ s • err s‖ := by rw [hY_sub hab, hsplit]; exact norm_add_le _ _
      _ ≤ M_V * (∑ s ∈ Finset.Ico a b, γ s) + ‖∑ s ∈ Finset.Ico a b, γ s • err s‖ := by
          gcongr; rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ_nn s), mul_comm]
          exact mul_le_mul_of_nonneg_right (hproj_le s) (hγ_nn s)
  have hdrift_cont : Continuous drift := by
    refine Continuous.neg ?_
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (Complex.continuous_re.comp ((G.continuous_payoffGrad i).matrix_mul
        ((PiLp.continuous_apply 2 _ i).sub continuous_const)).matrix_trace).add ih
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  set r : ℝ := min ε r_ball; have hr_pos : 0 < r := lt_min hε hr_ball
  let K : Set (JointMatrix d) :=
    {Z ∈ jointSpectraplex d | r / 2 ≤ ‖Z - Xstar‖ ∧ ‖Z - Xstar‖ ≤ r_ball}
  by_cases hK_ne : K.Nonempty
  · have hK_compact : IsCompact K := (isCompact_jointSpectraplex d).of_isClosed_subset
      ((isClosed_jointSpectraplex d).inter <|
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)) fun _ h ↦ h.1
    obtain ⟨Z₀, hZ₀_mem, hZ₀_min⟩ := hK_compact.exists_isMinOn hK_ne hdrift_cont.continuousOn
    set c : ℝ := drift Z₀
    have hc_pos : 0 < c := neg_pos.mpr (hVS_ball Z₀
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hZ₀_mem.2.2, hZ₀_mem.1⟩ fun h ↦ by
        have := hZ₀_mem.2.1; rw [h, sub_self, norm_zero] at this; linarith)
    set η : ℝ := c * r / (8 * M_V); let f : ℕ → ℝ := fun t ↦ γ (t + T₀) * drift (X (t + T₀))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdrift.hasSum.tendsto_sum_nat (η / 2)
      (by positivity)
    have hdrift_tail : ∀ a ≥ N₁ + T₀, ∀ b ≥ a,
        ∑ s ∈ Finset.Ico a b, γ s * drift (X s) < η := fun a ha b hab ↦ by
      have hshift : ∑ k ∈ Finset.Ico (a - T₀) (b - T₀), f k =
          ∑ s ∈ Finset.Ico a b, γ s * drift (X s) := by
        simpa [f, Nat.sub_add_cancel (by omega : T₀ ≤ a), Nat.sub_add_cancel (by omega : T₀ ≤ b)]
          using Finset.sum_Ico_add' (fun s ↦ γ s * drift (X s)) (a - T₀) (b - T₀) T₀
      have hdiff : ∑ k ∈ Finset.Ico (a - T₀) (b - T₀), f k =
          (∑ k ∈ Finset.range (b - T₀), f k) - ∑ k ∈ Finset.range (a - T₀), f k := by
        rw [← Finset.sum_range_add_sum_Ico f (Nat.sub_le_sub_right hab T₀), add_sub_cancel_left]
      have hb_d := hN₁ (b - T₀) (by omega); have ha_d := hN₁ (a - T₀) (by omega)
      rw [Real.dist_eq] at hb_d ha_d; rw [← hshift, hdiff]
      linarith [(abs_lt.mp hb_d).2, (abs_lt.mp ha_d).1]
    obtain ⟨N₂, _, hN₂⟩ := hcauchy (r / 8) (by positivity)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hγ_zero (r / (8 * M_V)) (by positivity)
    set N₀ : ℕ := max (N₁ + T₀) (max N₂ N₃)
    have hstep_small : ∀ a ≥ N₀, ‖X (a + 1) - X a‖ < r / 4 := fun a ha ↦ by
      have h1 := hX_inc (Nat.le_succ a)
      rw [show ∑ s ∈ Finset.Ico a (a + 1), γ s = γ a by simp] at h1
      have hγa : γ a < r / (8 * M_V) := by
        have := hN₃ a (by omega); rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hγ_nn a)] at this
      have hmul : M_V * γ a < r / 8 :=
        (mul_lt_mul_of_pos_left hγa hMV_pos).trans_eq (by field_simp [hMV_pos.ne'])
      linarith [hN₂ a (by omega) (a + 1) (Nat.le_succ a)]
    have hex_close : ∃ n₀ ≥ N₀, ‖X n₀ - Xstar‖ < r / 2 := by
      by_contra hall; push Not at hall
      have hle_f : ∀ k : ℕ, c * γ (k + N₀) ≤ f (k + (N₀ - T₀)) := fun k ↦ by
        have hmemK : X (k + N₀) ∈ K := ⟨hXt_mem _, hall (k + N₀) (Nat.le_add_left N₀ k),
          by have := hstay (k + N₀) (by omega); rwa [Metric.mem_closedBall, dist_eq_norm] at this⟩
        dsimp [f]; rw [show k + (N₀ - T₀) + T₀ = k + N₀ by omega, mul_comm]
        exact mul_le_mul_of_nonneg_left (hZ₀_min hmemK) (hγ_nn _)
      have hsum_cγ : Summable (fun k ↦ c * γ (k + N₀)) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hc_pos.le (hγ_nn _)) hle_f
          ((summable_nat_add_iff (N₀ - T₀)).mpr hdrift)
      exact hγ_nsum ((summable_nat_add_iff N₀).mp (by
        simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hsum_cγ.mul_left c⁻¹))
    obtain ⟨n₀, hn₀_ge, hn₀_close⟩ := hex_close
    refine ⟨n₀, fun b hb ↦ ?_⟩; rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (min_le_left ε r_ball)
    by_contra hfar; push Not at hfar
    have hn₀_lt_b : n₀ < b := lt_of_le_of_ne hb fun heq ↦ by subst heq; linarith
    let S : Finset ℕ := (Finset.Ico n₀ b).filter fun s ↦ ‖X s - Xstar‖ < r / 2
    have hS_ne : S.Nonempty := ⟨n₀, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, hn₀_lt_b⟩, hn₀_close⟩⟩
    set a : ℕ := S.max' hS_ne
    have ha_Ico : n₀ ≤ a ∧ a < b :=
      Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).1
    have ha_close : ‖X a - Xstar‖ < r / 2 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hlower : r / 4 < ‖X b - X (a + 1)‖ := by
      have htri1 : ‖X b - Xstar‖ ≤ ‖X b - X (a + 1)‖ + ‖X (a + 1) - Xstar‖ := by
        simpa using norm_add_le (X b - X (a + 1)) (X (a + 1) - Xstar)
      have htri2 : ‖X (a + 1) - Xstar‖ ≤ ‖X (a + 1) - X a‖ + ‖X a - Xstar‖ := by
        simpa using norm_add_le (X (a + 1) - X a) (X a - Xstar)
      linarith [hstep_small a (le_trans hn₀_ge ha_Ico.1)]
    have hupper : ‖X b - X (a + 1)‖ < M_V * (∑ s ∈ Finset.Ico (a + 1) b, γ s) + r / 8 := by
      linarith [hX_inc (Nat.succ_le_of_lt ha_Ico.2),
        hN₂ (a + 1) (by omega) b (Nat.succ_le_of_lt ha_Ico.2)]
    have hsum_γ_gt : r / (8 * M_V) < ∑ s ∈ Finset.Ico (a + 1) b, γ s :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hsum_drift_gt : η < ∑ s ∈ Finset.Ico (a + 1) b, γ s * drift (X s) := by
      calc η = c * (r / (8 * M_V)) := by dsimp [η]; ring
        _ < c * (∑ s ∈ Finset.Ico (a + 1) b, γ s) := mul_lt_mul_of_pos_left hsum_γ_gt hc_pos
        _ = ∑ s ∈ Finset.Ico (a + 1) b, γ s * c := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ s ∈ Finset.Ico (a + 1) b, γ s * drift (X s) := Finset.sum_le_sum fun s hs ↦ by
            rw [Finset.mem_Ico] at hs
            have hs_far : r / 2 ≤ ‖X s - Xstar‖ := by
              by_contra hlt; push Not at hlt
              exact not_lt_of_ge (Finset.le_max' S s (Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, hs.2⟩, hlt⟩)) (Nat.lt_of_succ_le hs.1)
            have hs_cb : ‖X s - Xstar‖ ≤ r_ball := by
              have := hstay s (by omega); rwa [Metric.mem_closedBall, dist_eq_norm] at this
            exact mul_le_mul_of_nonneg_left (hZ₀_min ⟨hXt_mem s, hs_far, hs_cb⟩) (hγ_nn s)
    linarith [hdrift_tail (a + 1) (by omega) b (Nat.succ_le_of_lt ha_Ico.2)]
  · refine ⟨T₀, fun t ht ↦ ?_⟩; rw [dist_eq_norm]
    have hcb : ‖X t - Xstar‖ ≤ r_ball := by
      have := hstay t ht; rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have hlt : ‖X t - Xstar‖ < r / 2 := by
      by_contra hge; push Not at hge; exact hK_ne ⟨X t, hXt_mem t, hge, hcb⟩
    linarith [min_le_left ε r_ball]

end FiniteExcursionConvergence
end Papers.arxiv_2311_02423
