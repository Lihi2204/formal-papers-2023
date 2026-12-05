module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy and Antonio Carlos Fernandes,
   "A limit of nonplanar 5-body central configurations is nonplanar", arXiv:2308.12901 (v2),
   https://arxiv.org/abs/2308.12901 (DOI: https://doi.org/10.1007/s00205-023-01949-7). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.DimensionPersistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.NormPow
/-!
# Variational Hessian, Vertical Degeneracies, and Moeckel's Negative Eigenvalue

Variational formulation of Newtonian central configurations via the amended potential
$U + \frac{\lambda}{2} I$, its bilinear Hessian form, vertical projections onto the orthogonal
complement of the configuration's affine direction, the link to the shifted Wintner–Conley matrix
$Z(m, q, \lambda)$, upper-semicontinuity limits of higher-dimensional central configurations, and
Moeckel's negative vertical eigenvalue theorem for non-regular and planar configurations.

## Main declarations

- `Dynamics.momentOfInertia`, `Dynamics.momentOfInertia_eq_massNormSq_recenter`: normalized moment
  of inertia and parallel-axis identity.
- `Dynamics.amendedPotential`, `Dynamics.amendedHessian`, `Dynamics.amendedHessianApply`,
  `Dynamics.amendedHessian_eq_massInner`: amended potential and Hessian bilinear/operator forms.
- `Dynamics.centerOfAttraction_eq_barycenter_and_lam_pos`: center-of-attraction identity and
  positivity of $\lambda$ for $N \ge 2$.
- `Dynamics.hasDerivAt_amendedPotential_pairwise`, `Dynamics.hasDerivAt_amendedPotential`,
  `Dynamics.isCentralConfigWith_iff_critical_amendedPotential`,
  `Dynamics.amendedHessian_eq_mixed_deriv`, `Dynamics.amendedHessian_eq_second_deriv`: first and
  second directional derivatives of the amended potential.
- `Dynamics.IsVerticalDir`, `Dynamics.IsVerticalVec`, `Dynamics.InHessianKer`,
  `Dynamics.IsNontrivialVerticalDegeneracy`: vertical directions, Hessian kernel, and nontrivial
  vertical degeneracies.
- `Dynamics.amendedHessian_eq_zero_of_horizontal_vertical`,
  `Dynamics.amendedHessian_vertical_eq_neg_shiftedWintnerConley`,
  `Dynamics.vecMul_shiftedWintnerConley_inner_eq_zero_of_inHessianKer`,
  `Dynamics.inHessianKer_iff_vecMul_shiftedWintnerConley_of_vertical`,
  `Dynamics.inHessianKer_project_vertical`, `Dynamics.exists_nontrivial_vertical_degeneracy_iff`:
  block-diagonal structure and shifted Wintner–Conley characterization of vertical degeneracies.
- `Dynamics.exists_nontrivial_vertical_degeneracy_of_tendsto_higher_dim`: dimension-jump limit
  obstruction.
- `Dynamics.trace_shiftedWintnerConley_pos_of_nonregular`,
  `Dynamics.exists_neg_vertical_hessian_of_nonregular`,
  `Dynamics.exists_neg_vertical_hessian_of_planar`: negative vertical Hessian eigenvalues for
  non-equilateral and planar ($N \ge 4$) central configurations.
- `Dynamics.exists_centerOfAttraction_witness`,
  `Dynamics.exists_centerOfAttraction_counterexample_fin_one`,
  `Dynamics.exists_isVerticalDir_witness`, `Dynamics.exists_inHessianKer_and_not_witness`,
  `Dynamics.not_exists_nontrivial_vertical_degeneracy_fin_two`,
  `Dynamics.exists_square_centralConfigWith_fin_four`: positive witnesses and sharpness/non-vacuity
  examples.

## Source correspondence

From `AlbouyFernandes_5bodies_v2.tex`:
- Proposition 2.2: `Dynamics.centerOfAttraction_eq_barycenter_and_lam_pos`.
- Proposition 2.3 and equation (2.1): `Dynamics.hasDerivAt_amendedPotential_pairwise`,
  `Dynamics.hasDerivAt_amendedPotential`,
  `Dynamics.isCentralConfigWith_iff_critical_amendedPotential`.
- Section 2 (Hessian quadratic form, §2.4–2.6): `Dynamics.momentOfInertia`,
  `Dynamics.momentOfInertia_eq_massNormSq_recenter`, `Dynamics.amendedPotential`,
  `Dynamics.amendedHessian`, `Dynamics.amendedHessianApply`,
  `Dynamics.amendedHessian_eq_massInner`, `Dynamics.amendedHessian_eq_mixed_deriv`,
  `Dynamics.amendedHessian_eq_second_deriv`,
  `Dynamics.amendedHessian_eq_zero_of_horizontal_vertical`,
  `Dynamics.amendedHessian_vertical_eq_neg_shiftedWintnerConley`.
- Proposition 1.6: `Dynamics.inHessianKer_iff_vecMul_shiftedWintnerConley_of_vertical`.
- Proposition 1.5: `Dynamics.vecMul_shiftedWintnerConley_inner_eq_zero_of_inHessianKer`,
  `Dynamics.inHessianKer_project_vertical`.
- Proposition 2.7: `Dynamics.IsNontrivialVerticalDegeneracy`,
  `Dynamics.exists_nontrivial_vertical_degeneracy_iff`.
- Short proof of Proposition 1.4:
  `Dynamics.exists_nontrivial_vertical_degeneracy_of_tendsto_higher_dim` (using
  `Dynamics.exists_nontrivial_leftKer_of_tendsto_higher_dim` from
  `PaperLib.Dynamics.NBody.DimensionPersistence`).
- Moeckel Theorem 1.3 (and Proposition 4.2):
  `Dynamics.trace_shiftedWintnerConley_pos_of_nonregular`,
  `Dynamics.exists_neg_vertical_hessian_of_nonregular`,
  `Dynamics.exists_neg_vertical_hessian_of_planar`.

## Formalization notes

- Proposition 2.2 omits the hypothesis $N \ge 2$: for $N = 1$, a single positive-mass body has
  $\gamma_1 = 0$, so any $\lambda \in \mathbb{R}$ (including $\lambda \le 0$) solves the equation
  with $q_0 = q_1$, and $\lambda = 0$ solves it with any $q_0 \ne q_G$. Formalized with explicit
  hypothesis `2 ≤ N` in `Dynamics.centerOfAttraction_eq_barycenter_and_lam_pos` and refuted for
  $N = 1$ in `Dynamics.exists_centerOfAttraction_counterexample_fin_one`.
-/

public section

namespace Papers.«arxiv_2308_12901»

open _root_.Dynamics

namespace Dynamics

open scoped InnerProductSpace Matrix

section PairSumHelpers

private lemma sum_filter_lt_add_swap {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (F p.1 p.2 + F p.2 p.1) =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, F a b := by
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hswap : (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.2 p.1 else 0) =
      ∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ (fun _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  have htrich : (∑ x : Fin N × Fin N,
      ((if x.1 < x.2 then F x.1 x.2 else 0) + if x.2 < x.1 then F x.1 x.2 else 0)) =
      ∑ x : Fin N × Fin N, if x.1 ≠ x.2 then F x.1 x.2 else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rcases lt_trichotomy x.1 x.2 with h | h | h <;> simp [h, lt_asymm, ne_of_lt, ne_of_gt]
  rw [htrich, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext b; simp [ne_comm]) (fun _ _ ↦ rfl)

private lemma two_mul_sum_filter_lt_of_symm {N : ℕ} {F : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2 =
      ∑ i : Fin N, ∑ j : Fin N, F i j := by
  have h1 : 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (F p.1 p.2 + F p.2 p.1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [hsymm p.1 p.2, two_mul]
  rw [h1, sum_filter_lt_add_swap]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, zero_add]

private lemma sum_filter_lt_eq_half_sum_symm {N : ℕ} {F : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2 =
      2⁻¹ * ∑ i : Fin N, ∑ j : Fin N, F i j := by
  linarith [two_mul_sum_filter_lt_of_symm hsymm hdiag]

end PairSumHelpers

section MomentOfInertia

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Normalized moment of inertia $M^{-1} \sum_{i < j} m_i m_j \|q_i - q_j\|^2$. -/
noncomputable def momentOfInertia (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  (totalMass m)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2

lemma momentOfInertia_def (m : Fin N → ℝ) (q : Fin N → E) :
    momentOfInertia m q = (totalMass m)⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2 := by rfl

@[simp, grind =]
lemma momentOfInertia_zero_mass (q : Fin N → E) : momentOfInertia 0 q = 0 := by
  simp [momentOfInertia_def]

@[simp, grind =]
lemma momentOfInertia_neg (m : Fin N → ℝ) (q : Fin N → E) :
    momentOfInertia m (-q) = momentOfInertia m q := by
  rw [momentOfInertia_def, momentOfInertia_def]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub (q p.2), sub_neg_eq_add, neg_add_eq_sub, norm_neg]

@[simp]
lemma momentOfInertia_add_const (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    momentOfInertia m (fun i ↦ q i + c) = momentOfInertia m q := by
  rw [momentOfInertia_def, momentOfInertia_def]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by rw [add_sub_add_right_eq_sub]

@[simp, grind =]
lemma momentOfInertia_smul [NormedSpace ℝ E] (m : Fin N → ℝ) (r : ℝ) (q : Fin N → E) :
    momentOfInertia m (r • q) = r ^ 2 * momentOfInertia m q := by
  rw [momentOfInertia_def, momentOfInertia_def, mul_left_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

@[simp, grind =]
lemma momentOfInertia_comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℝ E] (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    momentOfInertia m (ι ∘ q) = momentOfInertia m q := by
  rw [momentOfInertia_def, momentOfInertia_def]; congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, ι.norm_map]

lemma momentOfInertia_nonneg {m : Fin N → ℝ} (hm : ∀ k, 0 ≤ m k) (q : Fin N → E) :
    0 ≤ momentOfInertia m q :=
  mul_nonneg (inv_nonneg.mpr (totalMass_nonneg hm))
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (hm p.1) (hm p.2)) (sq_nonneg _))

lemma momentOfInertia_pos {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → E} (hq : IsCollisionFree q) : 0 < momentOfInertia m q := by
  rw [momentOfInertia_def]
  refine mul_pos (inv_pos.mpr (totalMass_pos (by omega) hm)) (Finset.sum_pos (fun p hp ↦ ?_) ?_)
  · exact mul_pos (mul_pos (hm p.1) (hm p.2))
      (sq_pos_of_pos (hq.norm_sub_pos (Finset.mem_filter.mp hp).2.ne))
  · exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.mk_lt_mk]⟩

end MomentOfInertia

section MomentOfInertiaInner

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When total mass is nonzero, `Dynamics.momentOfInertia m q` equals the barycentric squared
mass norm `Dynamics.massNormSq m (fun i ↦ q i - barycenter m q)`. -/
theorem momentOfInertia_eq_massNormSq_recenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) :
    momentOfInertia m q = massNormSq m (fun i ↦ q i - barycenter m q) := by
  let q₀ : Fin N → E := fun i ↦ q i - barycenter m q
  have hcross : ∑ i : Fin N, ∑ j : Fin N, m i * m j * ⟪q₀ i, q₀ j⟫_ℝ = 0 := by
    have hinner : ∀ i : Fin N, ∑ j : Fin N, m i * m j * ⟪q₀ i, q₀ j⟫_ℝ =
        m i * ⟪q₀ i, ∑ j : Fin N, m j • q₀ j⟫_ℝ := fun i ↦ by
      rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]; ring
    simp_rw [hinner, q₀, sum_smul_sub_barycenter hm q, inner_zero_right, mul_zero,
      Finset.sum_const_zero]
  have hdouble : 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, m i * m j * ‖q₀ i - q₀ j‖ ^ 2 := by
    rw [show (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          m p.1 * m p.2 * ‖q₀ p.1 - q₀ p.2‖ ^ 2 from
      Finset.sum_congr rfl fun p _ ↦ by
        congr 2; dsimp [q₀]; rw [sub_sub_sub_cancel_right]]
    exact two_mul_sum_filter_lt_of_symm (F := fun i j ↦ m i * m j * ‖q₀ i - q₀ j‖ ^ 2)
      (fun i j ↦ by rw [norm_sub_rev (q₀ j) (q₀ i)]; ring) (fun i ↦ by simp)
  have hexpand : ∑ i : Fin N, ∑ j : Fin N, m i * m j * ‖q₀ i - q₀ j‖ ^ 2 =
      2 * totalMass m * massNormSq m q₀ := by
    have hterm : ∀ i j : Fin N, m i * m j * ‖q₀ i - q₀ j‖ ^ 2 =
        m j * (m i * ‖q₀ i‖ ^ 2) - 2 * (m i * m j * ⟪q₀ i, q₀ j⟫_ℝ) +
          m i * (m j * ‖q₀ j‖ ^ 2) := fun i j ↦ by rw [norm_sub_sq_real]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
      mul_zero, sub_zero]
    have hs1 : (∑ i : Fin N, ∑ j : Fin N, m j * (m i * ‖q₀ i‖ ^ 2)) =
        totalMass m * massNormSq m q₀ := by
      rw [totalMass_def, massNormSq_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul]
    have hs2 : (∑ x : Fin N, m x * ∑ i : Fin N, m i * ‖q₀ i‖ ^ 2) =
        totalMass m * massNormSq m q₀ := by
      rw [← Finset.sum_mul, ← totalMass_def, ← massNormSq_eq_sum]
    rw [hs1, hs2]; ring
  rw [momentOfInertia_def]
  have hsum_eq : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2 = totalMass m * massNormSq m q₀ := by linarith
  rw [hsum_eq, inv_mul_cancel_left₀ hm]

end MomentOfInertiaInner

section AmendedPotentialAndHessian

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Amended Newtonian potential $U(m, q) + \frac{\lambda}{2} I(m, q)$. -/
noncomputable def amendedPotential (m : Fin N → ℝ) (lam : ℝ) (q : Fin N → E) : ℝ :=
  newtonianPotential m q + (lam / 2) * momentOfInertia m q

lemma amendedPotential_def (m : Fin N → ℝ) (lam : ℝ) (q : Fin N → E) :
    amendedPotential m lam q = newtonianPotential m q + (lam / 2) * momentOfInertia m q := by rfl

@[simp, grind =]
lemma amendedPotential_zero_mass (lam : ℝ) (q : Fin N → E) : amendedPotential 0 lam q = 0 := by
  simp [amendedPotential_def]

@[simp, grind =]
lemma amendedPotential_neg (m : Fin N → ℝ) (lam : ℝ) (q : Fin N → E) :
    amendedPotential m lam (-q) = amendedPotential m lam q := by simp [amendedPotential_def]

@[simp]
lemma amendedPotential_add_const (m : Fin N → ℝ) (lam : ℝ) (q : Fin N → E) (c : E) :
    amendedPotential m lam (fun i ↦ q i + c) = amendedPotential m lam q := by
  simp [amendedPotential_def]

@[simp, grind =]
lemma amendedPotential_comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℝ E] (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (lam : ℝ)
    (q : Fin N → F) : amendedPotential m lam (ι ∘ q) = amendedPotential m lam q := by
  simp [amendedPotential_def]

end AmendedPotentialAndHessian

section HessianDefs

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bilinear Hessian form of `Dynamics.amendedPotential m lam` at $q$ evaluated on $(u, v)$. -/
noncomputable def amendedHessian (m : Fin N → ℝ) (lam : ℝ) (q u v : Fin N → E) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
    m p.1 * m p.2 *
      (-(1 / ‖q p.1 - q p.2‖ ^ 3 - lam / totalMass m) * ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ +
        3 / ‖q p.1 - q p.2‖ ^ 5 * ⟪q p.1 - q p.2, u p.1 - u p.2⟫_ℝ *
          ⟪q p.1 - q p.2, v p.1 - v p.2⟫_ℝ)

lemma amendedHessian_def (m : Fin N → ℝ) (lam : ℝ) (q u v : Fin N → E) :
    amendedHessian m lam q u v =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 *
          (-(1 / ‖q p.1 - q p.2‖ ^ 3 - lam / totalMass m) *
              ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ +
            3 / ‖q p.1 - q p.2‖ ^ 5 *
              ⟪q p.1 - q p.2, u p.1 - u p.2⟫_ℝ * ⟪q p.1 - q p.2, v p.1 - v p.2⟫_ℝ) := by rfl

/-- Mass-gradient operator representing `Dynamics.amendedHessian` via `Dynamics.massInner`. -/
noncomputable def amendedHessianApply (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) : Fin N → E :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i,
    m j • ((-(1 / ‖q i - q j‖ ^ 3 - lam / totalMass m)) • (u i - u j) +
      (3 / ‖q i - q j‖ ^ 5 * ⟪q i - q j, u i - u j⟫_ℝ) • (q i - q j))

lemma amendedHessianApply_def (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) :
    amendedHessianApply m lam q u = fun i ↦ ∑ j ∈ Finset.univ.erase i,
      m j • ((-(1 / ‖q i - q j‖ ^ 3 - lam / totalMass m)) • (u i - u j) +
        (3 / ‖q i - q j‖ ^ 5 * ⟪q i - q j, u i - u j⟫_ℝ) • (q i - q j)) := by rfl

@[simp, grind =]
lemma amendedHessianApply_apply (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) (i : Fin N) :
    amendedHessianApply m lam q u i = ∑ j ∈ Finset.univ.erase i,
      m j • ((-(1 / ‖q i - q j‖ ^ 3 - lam / totalMass m)) • (u i - u j) +
        (3 / ‖q i - q j‖ ^ 5 * ⟪q i - q j, u i - u j⟫_ℝ) • (q i - q j)) := by rfl

/-- Representation of `Dynamics.amendedHessian` via `Dynamics.massInner` and
`Dynamics.amendedHessianApply`. -/
theorem amendedHessian_eq_massInner (m : Fin N → ℝ) (lam : ℝ) (q u v : Fin N → E) :
    amendedHessian m lam q u v = massInner m (amendedHessianApply m lam q u) v := by
  let F : Fin N → Fin N → ℝ := fun i j ↦
    m i * m j * (-(1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) * ⟪u i - u j, v i⟫_ℝ +
      3 / ‖q i - q j‖ ^ 5 * ⟪q i - q j, u i - u j⟫_ℝ * ⟪q i - q j, v i⟫_ℝ)
  have hrhs : massInner m (amendedHessianApply m lam q u) v =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
    rw [massInner_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [amendedHessianApply_apply, sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [F, real_inner_smul_left, inner_add_left]; ring
  rw [hrhs, ← sum_filter_lt_add_swap F, amendedHessian_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp [F]
  rw [norm_sub_rev (q p.2) (q p.1), ← neg_sub (q p.1) (q p.2), ← neg_sub (u p.1) (u p.2),
    inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_left]
  simp only [inner_sub_right]; ring

lemma amendedHessian_comm (m : Fin N → ℝ) (lam : ℝ) (q u v : Fin N → E) :
    amendedHessian m lam q u v = amendedHessian m lam q v u := by
  rw [amendedHessian_def, amendedHessian_def]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [real_inner_comm (u p.1 - u p.2) (v p.1 - v p.2)]; ring

@[simp, grind =]
lemma amendedHessian_zero_left (m : Fin N → ℝ) (lam : ℝ) (q v : Fin N → E) :
    amendedHessian m lam q 0 v = 0 := by simp [amendedHessian_def]

@[simp, grind =]
lemma amendedHessian_zero_right (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) :
    amendedHessian m lam q u 0 = 0 := by rw [amendedHessian_comm, amendedHessian_zero_left]

@[simp, grind =]
lemma amendedHessian_zero_mass (lam : ℝ) (q u v : Fin N → E) :
    amendedHessian 0 lam q u v = 0 := by simp [amendedHessian_def]

@[simp, grind =]
lemma amendedHessian_add_left (m : Fin N → ℝ) (lam : ℝ) (q u₁ u₂ v : Fin N → E) :
    amendedHessian m lam q (u₁ + u₂) v =
      amendedHessian m lam q u₁ v + amendedHessian m lam q u₂ v := by
  simp only [amendedHessian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (u₁ + u₂) p.1 - (u₁ + u₂) p.2 = (u₁ p.1 - u₁ p.2) + (u₂ p.1 - u₂ p.2) by simp; abel,
    inner_add_left, inner_add_right]; ring

@[simp, grind =]
lemma amendedHessian_add_right (m : Fin N → ℝ) (lam : ℝ) (q u v₁ v₂ : Fin N → E) :
    amendedHessian m lam q u (v₁ + v₂) =
      amendedHessian m lam q u v₁ + amendedHessian m lam q u v₂ := by
  rw [amendedHessian_comm, amendedHessian_add_left, amendedHessian_comm m lam q v₁ u,
    amendedHessian_comm m lam q v₂ u]

@[simp, grind =]
lemma amendedHessian_smul_left (m : Fin N → ℝ) (lam : ℝ) (q : Fin N → E) (c : ℝ)
    (u v : Fin N → E) : amendedHessian m lam q (c • u) v = c * amendedHessian m lam q u v := by
  simp only [amendedHessian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (c • u) p.1 - (c • u) p.2 = c • (u p.1 - u p.2) by simp [smul_sub],
    real_inner_smul_left, real_inner_smul_right]; ring

@[simp, grind =]
lemma amendedHessian_smul_right (m : Fin N → ℝ) (lam : ℝ) (q : Fin N → E) (c : ℝ)
    (u v : Fin N → E) : amendedHessian m lam q u (c • v) = c * amendedHessian m lam q u v := by
  rw [amendedHessian_comm, amendedHessian_smul_left, amendedHessian_comm]

end HessianDefs

section FirstAndSecondDerivatives

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For $N \ge 2$ positive masses and a collision-free configuration satisfying
$\lambda(q_i - q_0) = -(\nabla_M U(q))_i$ for all $i$, the center of attraction $q_0$ equals
the barycenter, $0 < \lambda$, and `Dynamics.IsCentralConfigWith m q lam` holds. -/
theorem centerOfAttraction_eq_barycenter_and_lam_pos (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} (hq : IsCollisionFree q) {lam : ℝ} {q₀ : E}
    (hca : ∀ i, lam • (q i - q₀) = -newtonianGrad m q i) :
    q₀ = barycenter m q ∧ 0 < lam ∧ IsCentralConfigWith m q lam := by
  have hM := totalMass_ne_zero (by omega) hm
  have hsum_zero : ∑ i : Fin N, m i • (lam • (q i - q₀)) = 0 := by
    have hneg : ∑ i : Fin N, m i • (lam • (q i - q₀)) =
        -∑ i : Fin N, m i • newtonianGrad m q i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hca i, smul_neg]
    rw [hneg, sum_smul_newtonianGrad, neg_zero]
  have hinner_const : massInner m (fun i ↦ lam • (q i - q₀)) (fun _ ↦ q₀) = 0 := by
    rw [massInner_def]
    have hs : ∑ i : Fin N, m i * ⟪lam • (q i - q₀), q₀⟫_ℝ =
        ⟪∑ i : Fin N, m i • (lam • (q i - q₀)), q₀⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
    rw [hs, hsum_zero, inner_zero_left]
  have hinner_diff : lam * massNormSq m (fun i ↦ q i - q₀) = newtonianPotential m q := by
    have hq_inner : massInner m (fun i ↦ lam • (q i - q₀)) q = newtonianPotential m q := by
      rw [show (fun i ↦ lam • (q i - q₀)) = -newtonianGrad m q from funext hca,
        massInner_neg_left, massInner_newtonianGrad_self m hq, neg_neg]
    have hsub : massInner m (fun i ↦ lam • (q i - q₀)) (q - fun _ ↦ q₀) =
        newtonianPotential m q := by rw [massInner_sub_right, hq_inner, hinner_const, sub_zero]
    rw [show (fun i ↦ lam • (q i - q₀)) = lam • (fun i ↦ q i - q₀) from rfl,
      show (q - fun _ ↦ q₀) = fun i ↦ q i - q₀ from rfl,
      massInner_smul_left, ← massNormSq_def] at hsub
    exact hsub
  have hq₀_ne : (fun i ↦ q i - q₀) ≠ 0 := fun h0 ↦
    hq.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩)
      ((sub_eq_zero.mp (congr_fun h0 ⟨0, by omega⟩)).trans
        (sub_eq_zero.mp (congr_fun h0 ⟨1, by omega⟩)).symm)
  have hnorm_pos := (massNormSq_pos_iff hm).mpr hq₀_ne
  have hU_pos := newtonianPotential_pos hm hN hq
  have hlam_pos : 0 < lam := by nlinarith
  have hdiff_bary : (lam * totalMass m) • (barycenter m q - q₀) = 0 := by
    have hbary_sum : ∑ i : Fin N, m i • (q i - q₀) = totalMass m • (barycenter m q - q₀) := by
      rw [smul_sub, barycenter_def, smul_inv_smul₀ hM, totalMass_def, Finset.sum_smul]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    have hpull : ∑ i : Fin N, m i • (lam • (q i - q₀)) = lam • ∑ i : Fin N, m i • (q i - q₀) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm (m i) lam (q i - q₀)
    rwa [hpull, hbary_sum, smul_smul] at hsum_zero
  have hq₀_eq : q₀ = barycenter m q :=
    (sub_eq_zero.mp ((smul_eq_zero.mp hdiff_bary).resolve_left (mul_ne_zero hlam_pos.ne' hM))).symm
  exact ⟨hq₀_eq, hlam_pos, isCentralConfigWith_iff.mpr
    ⟨hq, fun k ↦ by rw [← hq₀_eq, hca k, add_neg_cancel]⟩⟩

private lemma hasDerivAt_momentOfInertia_line (m : Fin N → ℝ) (q u : Fin N → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ momentOfInertia m (q + s • u))
      ((2 / totalMass m) * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * ⟪(q + t • u) p.1 - (q + t • u) p.2, u p.1 - u p.2⟫_ℝ) t := by
  have hline : ∀ p : Fin N × Fin N,
      HasDerivAt (fun s : ℝ ↦ ‖(q + s • u) p.1 - (q + s • u) p.2‖ ^ 2)
        (2 * ⟪(q + t • u) p.1 - (q + t • u) p.2, u p.1 - u p.2⟫_ℝ) t := fun p ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ (q p.1 - q p.2) + s • (u p.1 - u p.2))
        (u p.1 - u p.2) t := by
      simpa using ((hasDerivAt_id t).smul_const (u p.1 - u p.2)).const_add (q p.1 - q p.2)
    have hsq := (hasStrictFDerivAt_norm_sq
      ((q p.1 - q p.2) + t • (u p.1 - u p.2))).hasFDerivAt.comp_hasDerivAt t hpath
    refine hsq.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · dsimp [Function.comp_def]; congr 1; simp only [smul_sub]; rw [add_sub_add_comm]
    · simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show q p.1 - q p.2 + t • (u p.1 - u p.2) = (q + t • u) p.1 - (q + t • u) p.2 by
        simp [smul_sub]; abel, mul_comm]
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
    fun p _ ↦ (hline p).const_mul (m p.1 * m p.2)).const_mul (totalMass m)⁻¹
  refine hsum.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [momentOfInertia_def, mul_assoc])
    |>.congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Directional derivative of `Dynamics.amendedPotential m lam` along $s \mapsto q + s u$ at a
collision-free point $q + t u$, expressed as a pairwise sum. -/
theorem hasDerivAt_amendedPotential_pairwise (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) {t : ℝ}
    (ht : IsCollisionFree (q + t • u)) :
    HasDerivAt (fun s : ℝ ↦ amendedPotential m lam (q + s • u))
      (-∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * (1 / ‖(q + t • u) p.1 - (q + t • u) p.2‖ ^ 3 - lam / totalMass m) *
          ⟪(q + t • u) p.1 - (q + t • u) p.2, u p.1 - u p.2⟫_ℝ) t := by
  have hline : ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      HasDerivAt (fun s : ℝ ↦ 1 / ‖(q + s • u) p.1 - (q + s • u) p.2‖)
        (-(1 / ‖(q + t • u) p.1 - (q + t • u) p.2‖ ^ 3) *
          ⟪(q + t • u) p.1 - (q + t • u) p.2, u p.1 - u p.2⟫_ℝ) t := fun p hp ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ (q p.1 - q p.2) + s • (u p.1 - u p.2)) (u p.1 - u p.2) t := by
      simpa using ((hasDerivAt_id t).smul_const (u p.1 - u p.2)).const_add (q p.1 - q p.2)
    have hpath : HasDerivAt (fun s : ℝ ↦ (q + s • u) p.1 - (q + s • u) p.2) (u p.1 - u p.2) t :=
      h0.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [smul_sub]; abel)
    have hr := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1)
      (ht.sub_ne_zero (Finset.mem_filter.mp hp).2.ne)).comp_hasDerivAt t hpath
    refine hr.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [Real.rpow_neg_one, one_div])
      |>.congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [show ‖(q + t • u) p.1 - (q + t • u) p.2‖ ^ ((-1 : ℝ) - 2) =
        1 / ‖(q + t • u) p.1 - (q + t • u) p.2‖ ^ 3 from by
      rw [show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast, one_div]]; ring
  have hU : HasDerivAt (fun s : ℝ ↦ newtonianPotential m (q + s • u))
      (-∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * (1 / ‖(q + t • u) p.1 - (q + t • u) p.2‖ ^ 3) *
          ⟪(q + t • u) p.1 - (q + t • u) p.2, u p.1 - u p.2⟫_ℝ) t := by
    refine (HasDerivAt.fun_sum fun p hp ↦
        (hline p hp).const_mul (m p.1 * m p.2)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simp only [newtonianPotential_def, mul_one_div]) |>.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  refine (hU.add ((hasDerivAt_momentOfInertia_line m q u t).const_mul
    (lam / 2))).congr_of_eventuallyEq (.of_forall fun s ↦ by simp [amendedPotential_def])
    |>.congr_deriv ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma sum_pairs_eq_massInner_grad {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (lam : ℝ)
    (q u : Fin N → E) :
    -∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * (1 / ‖q p.1 - q p.2‖ ^ 3 - lam / totalMass m) *
          ⟪q p.1 - q p.2, u p.1 - u p.2⟫_ℝ =
      massInner m (fun i ↦ newtonianGrad m q i + lam • (q i - barycenter m q)) u := by
  let F : Fin N → Fin N → ℝ := fun a b ↦
    m a * m b * (1 / ‖q a - q b‖ ^ 3 - lam / totalMass m) * ⟪q b - q a, u a⟫_ℝ
  have hrhs : massInner m (fun i ↦ newtonianGrad m q i + lam • (q i - barycenter m q)) u =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, F a b := by
    rw [massInner_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [newtonianGrad_add_smul_sub_barycenter hm, sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [real_inner_smul_left]; dsimp [F]; ring
  rw [hrhs, ← sum_filter_lt_add_swap F, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp [F]
  rw [norm_sub_rev (q p.2) (q p.1), ← neg_sub (q p.1) (q p.2), inner_neg_left, inner_sub_right]
  ring

/-- Directional derivative of `Dynamics.amendedPotential m lam` at a collision-free $q$ when
total mass is nonzero, expressed via `Dynamics.massInner`. -/
theorem hasDerivAt_amendedPotential {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (lam : ℝ)
    {q : Fin N → E} (hq : IsCollisionFree q) (u : Fin N → E) :
    HasDerivAt (fun t : ℝ ↦ amendedPotential m lam (q + t • u))
      (massInner m (fun i ↦ newtonianGrad m q i + lam • (q i - barycenter m q)) u) (0 : ℝ) := by
  have hd := hasDerivAt_amendedPotential_pairwise m lam q u (t := 0) (by simpa using hq)
  simp only [zero_smul, add_zero] at hd
  rwa [sum_pairs_eq_massInner_grad hm lam q u] at hd

/-- For $N \ge 1$ positive masses and collision-free $q$, `Dynamics.IsCentralConfigWith m q lam`
holds iff $q$ is a critical point of `Dynamics.amendedPotential m lam`. -/
theorem isCentralConfigWith_iff_critical_amendedPotential (hN : 1 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} (hq : IsCollisionFree q) {lam : ℝ} :
    IsCentralConfigWith m q lam ↔
      ∀ u : Fin N → E, HasDerivAt (fun t : ℝ ↦ amendedPotential m lam (q + t • u)) 0 (0 : ℝ) := by
  have hM := totalMass_ne_zero (by omega) hm
  constructor
  · intro hcc u
    have hzero : (fun i ↦ newtonianGrad m q i + lam • (q i - barycenter m q)) = 0 :=
      funext hcc.eq_zero
    have hd := hasDerivAt_amendedPotential hM lam hq u
    rwa [hzero, massInner_zero_left] at hd
  · intro hcrit
    let r : Fin N → E := fun i ↦ newtonianGrad m q i + lam • (q i - barycenter m q)
    have hder := (hasDerivAt_amendedPotential hM lam hq r).unique (hcrit r)
    rw [← massNormSq_def] at hder
    exact isCentralConfigWith_iff.mpr
      ⟨hq, fun i ↦ congr_fun ((massNormSq_eq_zero_iff hm).mp hder) i⟩

private lemma eventually_isCollisionFree_add_smul {q : Fin N → E} (hq : IsCollisionFree q)
    (u : Fin N → E) : ∀ᶠ s in nhds (0 : ℝ), IsCollisionFree (q + s • u) := by
  have hcont : Continuous (fun s : ℝ ↦ q + s • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hne : ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
      ∀ᶠ s in nhds (0 : ℝ), (q + s • u) p.1 ≠ (q + s • u) p.2 := fun p hp ↦ by
    have hc : Continuous (fun s : ℝ ↦ (q + s • u) p.1 - (q + s • u) p.2) :=
      ((continuous_apply p.1).comp hcont).sub ((continuous_apply p.2).comp hcont)
    have hq_ne : (q + (0 : ℝ) • u) p.1 - (q + (0 : ℝ) • u) p.2 ≠ 0 := by
      simpa using hq.sub_ne_zero (Finset.mem_filter.mp hp).2
    exact (hc.continuousAt.eventually_ne hq_ne).mono fun _ h ↦ sub_ne_zero.mp h
  rw [← Finset.eventually_all] at hne
  filter_upwards [hne] with s hs
  exact isCollisionFree_iff.mpr fun a b hab ↦ hs (a, b) (by simp [hab])

private lemma hasDerivAt_pair_grad_sum (m : Fin N → ℝ) (lam : ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) (u v : Fin N → E) :
    HasDerivAt (fun s : ℝ ↦ ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * (-(1 / ‖(q + s • u) p.1 - (q + s • u) p.2‖ ^ 3 - lam / totalMass m) *
          ⟪(q + s • u) p.1 - (q + s • u) p.2, v p.1 - v p.2⟫_ℝ))
      (amendedHessian m lam q u v) (0 : ℝ) := by
  have hpair : ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      HasDerivAt (fun s : ℝ ↦ -(1 / ‖(q + s • u) p.1 - (q + s • u) p.2‖ ^ 3 - lam / totalMass m) *
          ⟪(q + s • u) p.1 - (q + s • u) p.2, v p.1 - v p.2⟫_ℝ)
        (-(1 / ‖q p.1 - q p.2‖ ^ 3 - lam / totalMass m) * ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ +
          3 / ‖q p.1 - q p.2‖ ^ 5 * ⟪q p.1 - q p.2, u p.1 - u p.2⟫_ℝ *
            ⟪q p.1 - q p.2, v p.1 - v p.2⟫_ℝ) (0 : ℝ) := fun p hp ↦ by
    let x := q p.1 - q p.2; let d := u p.1 - u p.2; let w := v p.1 - v p.2
    have hx : x ≠ 0 := hq.sub_ne_zero (Finset.mem_filter.mp hp).2.ne
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • d) d (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hr := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-3) (by simpa using hx)).comp_hasDerivAt
      (0 : ℝ) hpath
    have hnorm3 : HasDerivAt (fun s : ℝ ↦ 1 / ‖x + s • d‖ ^ 3)
        ((-3) * (1 / ‖x‖ ^ 5) * ⟪x, d⟫_ℝ) (0 : ℝ) := by
      refine hr.congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
      · dsimp only [Function.comp_def]
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast, one_div]
      · simp only [zero_smul, add_zero, smul_apply, innerSL_apply_apply, smul_eq_mul]
        rw [show ‖x‖ ^ ((-3 : ℝ) - 2) = 1 / ‖x‖ ^ 5 from by
          rw [show (-3 : ℝ) - 2 = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
            Real.rpow_natCast, one_div]]
    have hcoef : HasDerivAt (fun s : ℝ ↦ -(1 / ‖x + s • d‖ ^ 3 - lam / totalMass m))
        (3 / ‖x‖ ^ 5 * ⟪x, d⟫_ℝ) (0 : ℝ) :=
      (hnorm3.sub_const (lam / totalMass m)).neg.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ ⟪x + s • d, w⟫_ℝ) ⟪d, w⟫_ℝ (0 : ℝ) := by
      simpa using hpath.inner ℝ (hasDerivAt_const (0 : ℝ) w)
    refine (hcoef.mul hlin).congr_of_eventuallyEq (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp only [Pi.mul_apply, x, d, w]
      rw [show (q p.1 - q p.2) + s • (u p.1 - u p.2) = (q + s • u) p.1 - (q + s • u) p.2 by
        simp [smul_sub]; abel]
    · simp only [zero_smul, add_zero]; ring
  refine (HasDerivAt.fun_sum fun p hp ↦
      (hpair p hp).const_mul (m p.1 * m p.2)).congr_of_eventuallyEq
    (.of_forall fun s ↦ Finset.sum_congr rfl fun p _ ↦ by ring) |>.congr_deriv ?_
  rw [amendedHessian_def]

/-- Mixed directional second derivative of `Dynamics.amendedPotential m lam` at a collision-free
configuration $q$ along $(u, v)$. -/
theorem amendedHessian_eq_mixed_deriv (m : Fin N → ℝ) (lam : ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) (u v : Fin N → E) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ amendedPotential m lam (q + s • u + t • v)) 0)
      (amendedHessian m lam q u v) (0 : ℝ) := by
  refine (hasDerivAt_pair_grad_sum m lam hq u v).congr_of_eventuallyEq ?_
  filter_upwards [eventually_isCollisionFree_add_smul hq u] with s hs
  rw [(hasDerivAt_amendedPotential_pairwise m lam (q + s • u) v (by simpa using hs)).deriv,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by simp; ring

/-- Second directional derivative of `Dynamics.amendedPotential m lam` along $t \mapsto q + t u$
at a collision-free configuration $q$. -/
theorem amendedHessian_eq_second_deriv (m : Fin N → ℝ) (lam : ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) (u : Fin N → E) :
    HasDerivAt (deriv (fun t : ℝ ↦ amendedPotential m lam (q + t • u)))
      (amendedHessian m lam q u u) (0 : ℝ) := by
  refine (hasDerivAt_pair_grad_sum m lam hq u u).congr_of_eventuallyEq ?_
  filter_upwards [eventually_isCollisionFree_add_smul hq u] with s hs
  rw [(hasDerivAt_amendedPotential_pairwise m lam q u hs).deriv, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by simp; ring

end FirstAndSecondDerivatives

section VerticalGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector $w \in E$ is vertical for $q$ if it belongs to `(vectorSpan ℝ (Set.range q))ᗮ`. -/
def IsVerticalDir (q : Fin N → E) (w : E) : Prop := w ∈ (vectorSpan ℝ (Set.range q))ᗮ

lemma isVerticalDir_def (q : Fin N → E) (w : E) :
    IsVerticalDir q w = (w ∈ (vectorSpan ℝ (Set.range q))ᗮ) := by rfl

@[simp, grind =]
lemma isVerticalDir_iff {q : Fin N → E} {w : E} :
    IsVerticalDir q w ↔ ∀ i j : Fin N, ⟪q i - q j, w⟫_ℝ = 0 := by
  rw [isVerticalDir_def, Submodule.mem_orthogonal]
  refine ⟨fun h i j ↦ h (q i - q j)
    (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)), fun h v hv ↦ ?_⟩
  rw [vectorSpan_def] at hv
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; dsimp only; rw [vsub_eq_sub]; exact h i j
  | zero => exact inner_zero_left w
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [real_inner_smul_left, hx, mul_zero]

lemma IsVerticalDir.inner_sub_eq_zero {q : Fin N → E} {w : E} (hw : IsVerticalDir q w)
    (i j : Fin N) : ⟪q i - q j, w⟫_ℝ = 0 := (isVerticalDir_iff.mp hw) i j

lemma IsVerticalDir.inner_eq_zero_of_mem {q : Fin N → E} {w : E} (hw : IsVerticalDir q w)
    {v : E} (hv : v ∈ vectorSpan ℝ (Set.range q)) : ⟪v, w⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp hw v hv

lemma isVerticalDir_zero (q : Fin N → E) : IsVerticalDir q 0 := by simp [isVerticalDir_iff]

lemma isVerticalDir_smul {q : Fin N → E} (c : ℝ) {w : E} (hw : IsVerticalDir q w) :
    IsVerticalDir q (c • w) := (vectorSpan ℝ (Set.range q))ᗮ.smul_mem c hw

/-- A displacement tuple $u : \mathrm{Fin}\, N \to E$ is vertical for $q$ if every component
$u_k$ satisfies `Dynamics.IsVerticalDir q (u k)`. -/
def IsVerticalVec (q u : Fin N → E) : Prop := ∀ k : Fin N, IsVerticalDir q (u k)

lemma isVerticalVec_def (q u : Fin N → E) :
    IsVerticalVec q u = ∀ k : Fin N, IsVerticalDir q (u k) := by rfl

@[simp, grind =]
lemma isVerticalVec_iff {q u : Fin N → E} :
    IsVerticalVec q u ↔ ∀ k : Fin N, IsVerticalDir q (u k) := by rfl

lemma IsVerticalVec.inner_sub_eq_zero {q u : Fin N → E} (hu : IsVerticalVec q u)
    (i j k l : Fin N) : ⟪q i - q j, u k - u l⟫_ℝ = 0 := by
  rw [inner_sub_right, (hu k).inner_sub_eq_zero, (hu l).inner_sub_eq_zero, sub_zero]

lemma isVerticalVec_smul_dir {q : Fin N → E} {w : E} (hw : IsVerticalDir q w) (ζ : Fin N → ℝ) :
    IsVerticalVec q (fun i ↦ ζ i • w) := fun i ↦ isVerticalDir_smul (ζ i) hw

/-- Membership of $u$ in the kernel of the bilinear form `Dynamics.amendedHessian m lam q`. -/
def InHessianKer (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) : Prop :=
  ∀ v : Fin N → E, amendedHessian m lam q u v = 0

lemma inHessianKer_def (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) :
    InHessianKer m lam q u = ∀ v : Fin N → E, amendedHessian m lam q u v = 0 := by rfl

@[simp, grind =]
lemma inHessianKer_iff {m : Fin N → ℝ} {lam : ℝ} {q u : Fin N → E} :
    InHessianKer m lam q u ↔ ∀ v : Fin N → E, amendedHessian m lam q u v = 0 := by rfl

lemma inHessianKer_const (m : Fin N → ℝ) (lam : ℝ) (q : Fin N → E) (c : E) :
    InHessianKer m lam q (fun _ ↦ c) := fun v ↦ by simp [amendedHessian_def]

/-- For positive masses, `Dynamics.InHessianKer m lam q u` holds iff
`Dynamics.amendedHessianApply m lam q u = 0`. -/
theorem inHessianKer_iff_amendedHessianApply_eq_zero {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {lam : ℝ} {q u : Fin N → E} :
    InHessianKer m lam q u ↔ amendedHessianApply m lam q u = 0 := by
  rw [inHessianKer_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ by rw [amendedHessian_eq_massInner, h, massInner_zero_left]⟩
  have hsq := h (amendedHessianApply m lam q u)
  rw [amendedHessian_eq_massInner, ← massNormSq_def] at hsq
  exact (massNormSq_eq_zero_iff hm).mp hsq

/-- A nontrivial vertical degeneracy of `(m, lam, q)` is a vertical Hessian-kernel vector not of
the affine form $i \mapsto c + L(q_i)$. -/
def IsNontrivialVerticalDegeneracy (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) : Prop :=
  IsVerticalVec q u ∧ InHessianKer m lam q u ∧
    ¬ ∃ (c : E) (L : E →ₗ[ℝ] E), u = fun i ↦ c + L (q i)

lemma isNontrivialVerticalDegeneracy_def (m : Fin N → ℝ) (lam : ℝ) (q u : Fin N → E) :
    IsNontrivialVerticalDegeneracy m lam q u = (IsVerticalVec q u ∧ InHessianKer m lam q u ∧
      ¬ ∃ (c : E) (L : E →ₗ[ℝ] E), u = fun i ↦ c + L (q i)) := by rfl

@[simp, grind =]
lemma isNontrivialVerticalDegeneracy_iff {m : Fin N → ℝ} {lam : ℝ} {q u : Fin N → E} :
    IsNontrivialVerticalDegeneracy m lam q u ↔ IsVerticalVec q u ∧ InHessianKer m lam q u ∧
      ¬ ∃ (c : E) (L : E →ₗ[ℝ] E), u = fun i ↦ c + L (q i) := by rfl

/-- Block-diagonal vanishing: `Dynamics.amendedHessian` vanishes on pairs `(u, v)` with $u$
horizontal and $v$ vertical. -/
theorem amendedHessian_eq_zero_of_horizontal_vertical (m : Fin N → ℝ) (lam : ℝ)
    {q u v : Fin N → E} (hu : ∀ i j : Fin N, u i - u j ∈ vectorSpan ℝ (Set.range q))
    (hv : IsVerticalVec q v) : amendedHessian m lam q u v = 0 := by
  rw [amendedHessian_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h1 : ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ = 0 := by
    rw [inner_sub_right, (hv p.1).inner_eq_zero_of_mem (hu p.1 p.2),
      (hv p.2).inner_eq_zero_of_mem (hu p.1 p.2), sub_zero]
  rw [h1, hv.inner_sub_eq_zero p.1 p.2 p.1 p.2]; ring

/-- For nonzero total mass and a vertical direction $w$, `Dynamics.amendedHessian` along
`(ζ • w, η • w)` reduces to $-\|w\|^2 \sum_j m_j (\zeta^T Z)_j \eta_j$. -/
theorem amendedHessian_vertical_eq_neg_shiftedWintnerConley {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (lam : ℝ) {q : Fin N → E} {w : E} (hw : IsVerticalDir q w) (ζ η : Fin N → ℝ) :
    amendedHessian m lam q (fun i ↦ ζ i • w) (fun i ↦ η i • w) =
      -(‖w‖ ^ 2 * ∑ j : Fin N, m j * (ζ ᵥ* shiftedWintnerConley m q lam) j * η j) := by
  have hrew : amendedHessian m lam q (fun i ↦ ζ i • w) (fun i ↦ η i • w) =
      -(‖w‖ ^ 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * (1 / ‖q p.1 - q p.2‖ ^ 3 - lam / totalMass m) *
          (ζ p.1 - ζ p.2) * (η p.1 - η p.2)) := by
    rw [amendedHessian_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hq_perp : ⟪q p.1 - q p.2, ζ p.1 • w - ζ p.2 • w⟫_ℝ = 0 := by
      rw [← sub_smul, real_inner_smul_right, hw.inner_sub_eq_zero p.1 p.2, mul_zero]
    have huv : ⟪ζ p.1 • w - ζ p.2 • w, η p.1 • w - η p.2 • w⟫_ℝ =
        (ζ p.1 - ζ p.2) * (η p.1 - η p.2) * ‖w‖ ^ 2 := by
      rw [← sub_smul, ← sub_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; ring
    rw [hq_perp, huv]; ring
  rw [hrew, dotProduct_vecMul_shiftedWintnerConley_mul hm q lam ζ η,
    sum_filter_lt_eq_half_sum_symm
      (F := fun i j ↦ m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) *
        (ζ i - ζ j) * (η i - η j))
      (fun i j ↦ by rw [norm_sub_rev (q j) (q i)]; ring) (fun i ↦ by simp)]

end VerticalGeometry

section KernelAndProjection

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_amendedHessianApply_vertical {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (lam : ℝ) {q u : Fin N → E} {w : E} (hw : IsVerticalDir q w) (i : Fin N) :
    ⟪amendedHessianApply m lam q u i, w⟫_ℝ =
      -((fun k ↦ ⟪u k, w⟫_ℝ) ᵥ* shiftedWintnerConley m q lam) i := by
  rw [amendedHessianApply_apply, vecMul_shiftedWintnerConley_apply hm, sum_inner,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hw.inner_sub_eq_zero i j, mul_zero, add_zero, inner_sub_left]; ring

/-- For positive masses, projecting any `Dynamics.InHessianKer` vector onto a vertical direction
$w$ yields a left-kernel vector of `Dynamics.shiftedWintnerConley`. -/
theorem vecMul_shiftedWintnerConley_inner_eq_zero_of_inHessianKer {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {lam : ℝ} {q u : Fin N → E} (hu : InHessianKer m lam q u) {w : E}
    (hw : IsVerticalDir q w) :
    (fun k ↦ ⟪u k, w⟫_ℝ) ᵥ* shiftedWintnerConley m q lam = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i; exact Fin.elim0 i
  · have hM := totalMass_ne_zero hN hm
    have happly := (inHessianKer_iff_amendedHessianApply_eq_zero hm).mp hu
    ext i
    have h0 := inner_amendedHessianApply_vertical (m := m) hM lam (u := u) hw i
    rw [happly, Pi.zero_apply, inner_zero_left] at h0
    rw [Pi.zero_apply]; linarith

/-- For positive masses, a vertical displacement $u$ lies in `Dynamics.InHessianKer` iff its
inner-product components along every vertical direction $w$ lie in the left kernel of
`Dynamics.shiftedWintnerConley`. -/
theorem inHessianKer_iff_vecMul_shiftedWintnerConley_of_vertical {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {lam : ℝ} {q u : Fin N → E} (hu : IsVerticalVec q u) :
    InHessianKer m lam q u ↔
      ∀ w : E, IsVerticalDir q w → (fun k ↦ ⟪u k, w⟫_ℝ) ᵥ* shiftedWintnerConley m q lam = 0 := by
  refine ⟨fun hker w hw ↦ vecMul_shiftedWintnerConley_inner_eq_zero_of_inHessianKer hm hker hw,
    fun hvert ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro v; simp [amendedHessian_def]
  · have hM := totalMass_ne_zero hN hm
    rw [inHessianKer_iff_amendedHessianApply_eq_zero hm]
    ext i
    have hmem : IsVerticalDir q (amendedHessianApply m lam q u i) := by
      rw [amendedHessianApply_apply]
      refine (vectorSpan ℝ (Set.range q))ᗮ.sum_mem fun j _ ↦ isVerticalDir_smul _ ?_
      rw [hu.inner_sub_eq_zero i j i j, mul_zero, zero_smul, add_zero]
      exact isVerticalDir_smul _ ((vectorSpan ℝ (Set.range q))ᗮ.sub_mem (hu i) (hu j))
    have h0 := inner_amendedHessianApply_vertical (m := m) hM lam (u := u) hmem i
    rw [hvert _ hmem, Pi.zero_apply, neg_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at h0
    exact h0

/-- For positive masses, projecting any Hessian-kernel vector $u$ onto a vertical direction $w$
produces a vertical Hessian-kernel vector. -/
theorem inHessianKer_project_vertical {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) {lam : ℝ}
    {q u : Fin N → E} (hu : InHessianKer m lam q u) {w : E} (hw : IsVerticalDir q w) :
    IsVerticalVec q (fun i ↦ ⟪u i, w⟫_ℝ • w) ∧
      InHessianKer m lam q (fun i ↦ ⟪u i, w⟫_ℝ • w) := by
  have hvert := isVerticalVec_smul_dir hw (fun i ↦ ⟪u i, w⟫_ℝ)
  refine ⟨hvert, (inHessianKer_iff_vecMul_shiftedWintnerConley_of_vertical hm hvert).mpr
    fun w' _ ↦ ?_⟩
  have hker := vecMul_shiftedWintnerConley_inner_eq_zero_of_inHessianKer hm hu hw
  have hscale : (fun k ↦ ⟪⟪u k, w⟫_ℝ • w, w'⟫_ℝ) = ⟪w, w'⟫_ℝ • (fun k ↦ ⟪u k, w⟫_ℝ) := by
    ext k; simp [real_inner_smul_left, mul_comm]
  rw [hscale, Matrix.smul_vecMul, hker, smul_zero]

private lemma exists_linearMap_iff_inner_vertical_affine (hN : 1 ≤ N) {q u : Fin N → E}
    (hu : IsVerticalVec q u) :
    (∃ (c : E) (L : E →ₗ[ℝ] E), u = fun i ↦ c + L (q i)) ↔
      ∀ w : E, IsVerticalDir q w →
        ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), (fun i ↦ ⟪u i, w⟫_ℝ) = fun i ↦ c + φ (q i) := by
  constructor
  · rintro ⟨c, L, rfl⟩ w _
    exact ⟨⟪c, w⟫_ℝ, (innerSL ℝ w).toLinearMap.comp L, funext fun i ↦ by
      simp [inner_add_left, real_inner_comm]⟩
  · intro haff
    let i₀ : Fin N := ⟨0, by omega⟩
    let T₀ : (Fin N → ℝ) →ₗ[ℝ] E :=
      { toFun := fun r ↦ ∑ i, r i • (q i - q i₀)
        map_add' := fun r s ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c r ↦ by
          simp_rw [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply] }
    let T₁ : (Fin N → ℝ) →ₗ[ℝ] E :=
      { toFun := fun r ↦ ∑ i, r i • (u i - u i₀)
        map_add' := fun r s ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c r ↦ by
          simp_rw [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply] }
    have hker : LinearMap.ker T₀ ≤ LinearMap.ker T₁ := fun r hr ↦ by
      rw [LinearMap.mem_ker] at hr ⊢
      let w : E := T₁ r
      have hw : IsVerticalDir q w := by
        dsimp [w, T₁]
        exact Submodule.sum_mem _ fun i _ ↦
          isVerticalDir_smul _ (Submodule.sub_mem _ (hu i) (hu i₀))
      obtain ⟨c, φ, hφ⟩ := haff w hw
      have hsq : ‖w‖ ^ 2 = 0 := calc
        ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
        _ = ∑ i, r i * (⟪u i, w⟫_ℝ - ⟪u i₀, w⟫_ℝ) := by
          dsimp [w, T₁]; rw [sum_inner]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, inner_sub_left]
        _ = ∑ i, r i * φ (q i - q i₀) := Finset.sum_congr rfl fun i _ ↦ by
          have hi := congr_fun hφ i; have hi₀ := congr_fun hφ i₀
          rw [hi, hi₀, map_sub]; ring
        _ = φ (T₀ r) := by
          dsimp [T₀]; rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        _ = 0 := by rw [hr, map_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let T_V : LinearMap.range T₀ →ₗ[ℝ] E :=
      (T₀.ker.liftQ T₁ hker).comp T₀.quotKerEquivRange.symm.toLinearMap
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range T₀)
    let L : E →ₗ[ℝ] E := T_V.comp (Submodule.projectionOnto (LinearMap.range T₀) Q hQ)
    refine ⟨u i₀ - L (q i₀), L, funext fun i ↦ ?_⟩
    have hT0_i : T₀ (Pi.single i (1 : ℝ)) = q i - q i₀ := by simp [T₀, Pi.single_apply]
    have hT1_i : T₁ (Pi.single i (1 : ℝ)) = u i - u i₀ := by simp [T₁, Pi.single_apply]
    have hLi : L (q i) - L (q i₀) = u i - u i₀ := by
      rw [← map_sub]; dsimp [L]
      rw [Submodule.projectionOnto_apply_left hQ ⟨q i - q i₀, ⟨Pi.single i 1, hT0_i⟩⟩,
        show (⟨q i - q i₀, ⟨Pi.single i 1, hT0_i⟩⟩ : LinearMap.range T₀) =
          ⟨T₀ (Pi.single i 1), LinearMap.mem_range_self T₀ (Pi.single i 1)⟩ from
            Subtype.ext hT0_i.symm]
      dsimp [T_V]
      rw [T₀.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply,
        hT1_i]
    calc u i = u i₀ + (u i - u i₀) := by abel
      _ = u i₀ + (L (q i) - L (q i₀)) := by rw [hLi]
      _ = (u i₀ - L (q i₀)) + L (q i) := by abel

/-- For $N \ge 2$ positive masses, a central configuration admitting a nonzero vertical direction
has a nontrivial vertical degeneracy iff $\mathrm{rank}\, Z + \dim \mathrm{aff}(q) \le N - 2$. -/
theorem exists_nontrivial_vertical_degeneracy_iff {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 2 ≤ N) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hw : ∃ w : E, w ≠ 0 ∧ IsVerticalDir q w) :
    (∃ u : Fin N → E, IsNontrivialVerticalDegeneracy m lam q u) ↔
      (shiftedWintnerConley m q lam).rank + configDim q ≤ N - 2 := by
  rw [← exists_nontrivial_leftKer_iff hm hN hq]
  constructor
  · rintro ⟨u, hu_vert, hu_ker, hu_nontriv⟩
    have hnot : ¬ ∀ w : E, IsVerticalDir q w →
        ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), (fun i ↦ ⟪u i, w⟫_ℝ) = fun i ↦ c + φ (q i) :=
      fun hall ↦
        hu_nontriv ((exists_linearMap_iff_inner_vertical_affine (by omega) hu_vert).mpr hall)
    push Not at hnot
    obtain ⟨w, hw_dir, hw_not⟩ := hnot
    exact ⟨fun i ↦ ⟪u i, w⟫_ℝ,
      (inHessianKer_iff_vecMul_shiftedWintnerConley_of_vertical hm hu_vert).mp hu_ker w hw_dir,
      by simpa using hw_not⟩
  · rintro ⟨ζ, hζ_ker, hζ_not⟩
    obtain ⟨w, hw_ne, hw_dir⟩ := hw
    let u : Fin N → E := fun i ↦ ζ i • w
    have hu_vert := isVerticalVec_smul_dir hw_dir ζ
    have hu_ker : InHessianKer m lam q u := by
      rw [inHessianKer_iff_vecMul_shiftedWintnerConley_of_vertical hm hu_vert]
      intro w' _
      have hscale : (fun k ↦ ⟪u k, w'⟫_ℝ) = ⟪w, w'⟫_ℝ • ζ := by
        ext k; simp [u, real_inner_smul_left, mul_comm]
      rw [hscale, Matrix.smul_vecMul, hζ_ker, smul_zero]
    have hu_nontriv : ¬ ∃ (c : E) (L : E →ₗ[ℝ] E), u = fun i ↦ c + L (q i) := by
      rintro ⟨c, L, heq⟩
      have hw_sq : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw_ne)).ne'
      let ψ : E →ₗ[ℝ] ℝ := (‖w‖ ^ 2)⁻¹ • (innerSL ℝ w).toLinearMap
      refine hζ_not ⟨ψ c, ψ.comp L, funext fun i ↦ ?_⟩
      have hi := congr_arg ψ (congr_fun heq i)
      dsimp [u, ψ] at hi
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm (ζ i),
        inv_mul_cancel_left₀ hw_sq] at hi
      simpa [ψ, inner_add_right, mul_add] using hi
    exact ⟨u, hu_vert, hu_ker, hu_nontriv⟩

/-- Any configuration with affine dimension strictly below `Module.finrank ℝ E` admits a nonzero
vertical direction. -/
lemma exists_ne_zero_isVerticalDir_of_configDim_lt [FiniteDimensional ℝ E] {q : Fin N → E}
    (hdim : configDim q < Module.finrank ℝ E) :
    ∃ w : E, w ≠ 0 ∧ IsVerticalDir q w := by
  have hsum := (vectorSpan ℝ (Set.range q)).finrank_add_finrank_orthogonal
  rw [← configDim_def] at hsum
  have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ (Set.range q))ᗮ := by omega
  have hbot : (vectorSpan ℝ (Set.range q))ᗮ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hpos; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨w, hw_ne, hw_mem⟩

end KernelAndProjection

section DimensionalLimit

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Limit obstruction when the limit configuration admits a nonzero vertical direction: a
$d$-dimensional central configuration of $N \ge 2$ bodies approximated by higher-dimensional central
configurations admits a `Dynamics.IsNontrivialVerticalDegeneracy`. -/
theorem exists_nontrivial_vertical_degeneracy_of_tendsto_higher_dim {ι : Type*} {l : Filter ι}
    [Filter.NeBot l] {m : ι → Fin N → ℝ} {mLim : Fin N → ℝ} {q : ι → Fin N → E}
    {qLim : Fin N → E} {d : ℕ} (hN : 2 ≤ N) (hm : Filter.Tendsto m l (nhds mLim))
    (hq : Filter.Tendsto q l (nhds qLim)) (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k)
    (hmLim_pos : ∀ k, 0 < mLim k) (hcc : ∀ᶠ κ in l, IsCentralConfig (m κ) (q κ))
    (hccLim : IsCentralConfig mLim qLim) (hdimLim : configDim qLim = d)
    (hdim : ∀ᶠ κ in l, d < configDim (q κ))
    (hw : ∃ w : E, w ≠ 0 ∧ IsVerticalDir qLim w) :
    ∃ (lamLim : ℝ), IsCentralConfigWith mLim qLim lamLim ∧
      ∃ u : Fin N → E, IsNontrivialVerticalDegeneracy mLim lamLim qLim u := by
  obtain ⟨lamLim, hlamLim, ζ, hζ_ker, hζ_not⟩ :=
    exists_nontrivial_leftKer_of_tendsto_higher_dim hN hm hq hm_pos hmLim_pos hcc hccLim hdimLim
      hdim
  have hsum_le := (exists_nontrivial_leftKer_iff hmLim_pos hN hlamLim).mp ⟨ζ, hζ_ker, hζ_not⟩
  exact ⟨lamLim, hlamLim,
    (exists_nontrivial_vertical_degeneracy_iff hmLim_pos hN hlamLim hw).mpr hsum_le⟩

end DimensionalLimit

section MoeckelNegativeEigenvalue

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For positive masses, a non-equilateral central configuration has strictly positive trace
`0 < (shiftedWintnerConley m q lam).trace`. -/
theorem trace_shiftedWintnerConley_pos_of_nonregular {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hne : ¬ ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖q i - q j‖ = ‖q k - q l‖) :
    0 < (shiftedWintnerConley m q lam).trace :=
  (trace_shiftedWintnerConley_nonneg hm hq).lt_of_ne'
    ((trace_shiftedWintnerConley_eq_zero_iff hm hq).not.mpr hne)

private lemma exists_neg_eigenvalue_of_isSymm {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {x : Fin N → ℝ} (hx : dotProduct x (A *ᵥ x) < 0) :
    ∃ (ζ : Fin N → ℝ) (ν : ℝ), ν < 0 ∧ ζ ≠ 0 ∧ A *ᵥ ζ = ν • ζ := by
  classical
  have hHerm : A.IsHermitian := hA
  have hnot_psd : ¬ A.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at hnn; linarith
  rw [hHerm.posSemidef_iff_eigenvalues_nonneg] at hnot_psd
  change ¬ (∀ j, 0 ≤ hHerm.eigenvalues j) at hnot_psd
  push Not at hnot_psd
  obtain ⟨j, hj⟩ := hnot_psd
  exact ⟨⇑(hHerm.eigenvectorBasis j), hHerm.eigenvalues j, hj,
    (WithLp.ofLp_eq_zero 2).ne.mpr (hHerm.eigenvectorBasis.orthonormal.ne_zero j),
    hHerm.mulVec_eigenvectorBasis j⟩

private lemma exists_euclid_neg_eigenvector {m : Fin N → ℝ} (hM : totalMass m ≠ 0)
    {q : Fin N → E} {lam : ℝ} {w : E} (hw_ne : w ≠ 0) (hw_dir : IsVerticalDir q w)
    {e : Fin N → ℝ}
    (he_neg : dotProduct e (-(shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ e) < 0) :
    ∃ (u : Fin N → E) (ν : ℝ), ν < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
      ∀ v : Fin N → E, amendedHessian m lam q u v = ν * ∑ i, ⟪u i, v i⟫_ℝ := by
  let A : Matrix (Fin N) (Fin N) ℝ := -(shiftedWintnerConley m q lam * Matrix.diagonal m)
  obtain ⟨ζ, ν, hν_lt, hζ_ne, hζ_eig⟩ :=
    exists_neg_eigenvalue_of_isSymm (isSymm_shiftedWintnerConley_mul_diagonal m q lam).neg he_neg
  let u : Fin N → E := fun i ↦ ζ i • w
  have hu_ne : u ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hζ_ne; exact Function.ne_iff.mpr ⟨k, smul_ne_zero hk hw_ne⟩
  refine ⟨u, ν, hν_lt, hu_ne, isVerticalVec_smul_dir hw_dir ζ, fun v ↦ ?_⟩
  have hsym := (isSymm_shiftedWintnerConley_mul_diagonal m q lam).eq
  rw [amendedHessian_eq_massInner, massInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_vert_term : m i * ⟪amendedHessianApply m lam q u i, v i⟫_ℝ =
      -(m i * ((fun k ↦ ⟪u k, v i⟫_ℝ) ᵥ* shiftedWintnerConley m q lam) i) := by
    rw [amendedHessianApply_apply, sum_inner, Finset.mul_sum,
      vecMul_shiftedWintnerConley_apply hM, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(isVerticalVec_smul_dir hw_dir ζ).inner_sub_eq_zero i j i j, mul_zero, zero_smul,
      add_zero, real_inner_smul_left, real_inner_smul_left, inner_sub_left]; ring
  have hvec : ((fun k ↦ ⟪u k, v i⟫_ℝ) ᵥ* shiftedWintnerConley m q lam) i =
      ⟪w, v i⟫_ℝ * ∑ j, ζ j * shiftedWintnerConley m q lam j i := by
    rw [Matrix.vecMul_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [u, real_inner_smul_left, Matrix.col_apply]; ring
  have hmul : m i * ∑ j, ζ j * shiftedWintnerConley m q lam j i = -(A *ᵥ ζ) i := by
    dsimp [A]
    rw [Matrix.neg_mulVec, Pi.neg_apply, neg_neg, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : shiftedWintnerConley m q lam i j * m j = shiftedWintnerConley m q lam j i * m i := by
      simpa [Matrix.mul_diagonal] using congr_fun (congr_fun hsym j) i
    simp only [Matrix.mul_diagonal]; linear_combination -ζ j * hij
  have heig_i := congr_fun hζ_eig i
  rw [Pi.smul_apply, smul_eq_mul] at heig_i
  rw [h_vert_term, hvec, mul_left_comm (m i), hmul, heig_i]
  simp [u, real_inner_smul_left]; ring

private lemma exists_mass_neg_eigenvector {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hM : totalMass m ≠ 0) {q : Fin N → E} {lam : ℝ} {w : E} (hw_ne : w ≠ 0)
    (hw_dir : IsVerticalDir q w) {e : Fin N → ℝ}
    (he_neg : dotProduct e (-(shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ e) < 0) :
    ∃ (u : Fin N → E) (ν' : ℝ), ν' < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
      amendedHessianApply m lam q u = ν' • u ∧
      ∀ v : Fin N → E, amendedHessian m lam q u v = ν' * massInner m u v := by
  let A : Matrix (Fin N) (Fin N) ℝ := -(shiftedWintnerConley m q lam * Matrix.diagonal m)
  let s : Fin N → ℝ := fun k ↦ (Real.sqrt (m k))⁻¹
  let Dinv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal s
  let S : Matrix (Fin N) (Fin N) ℝ := Dinv * A * Dinv
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      (isSymm_shiftedWintnerConley_mul_diagonal m q lam).neg.eq, ← Matrix.mul_assoc]
  let ye : Fin N → ℝ := fun k ↦ Real.sqrt (m k) * e k
  have hS_quad : dotProduct ye (S *ᵥ ye) = dotProduct e (A *ᵥ e) := by
    have hD_ye : Dinv *ᵥ ye = e := by
      ext k; simp [Dinv, s, ye, Matrix.mulVec_diagonal,
        inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hm k)).ne']
    have hve : ye ᵥ* Dinv = e := by
      rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose]; exact hD_ye
    calc ye ⬝ᵥ S *ᵥ ye = ye ⬝ᵥ Dinv *ᵥ (A *ᵥ (Dinv *ᵥ ye)) := by
          simp only [S, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (ye ᵥ* Dinv) ⬝ᵥ A *ᵥ e := by rw [hD_ye, Matrix.dotProduct_mulVec]
      _ = e ⬝ᵥ A *ᵥ e := by rw [hve]
  obtain ⟨y, ν', hν'_lt, hy_ne, hy_eig⟩ :=
    exists_neg_eigenvalue_of_isSymm hS_symm (hS_quad.symm ▸ he_neg)
  let ζ : Fin N → ℝ := fun k ↦ s k * y k
  have hζ_ne : ζ ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy_ne
    exact Function.ne_iff.mpr ⟨k, mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (hm k)).ne') hk⟩
  let u : Fin N → E := fun i ↦ ζ i • w
  have hu_ne : u ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hζ_ne; exact Function.ne_iff.mpr ⟨k, smul_ne_zero hk hw_ne⟩
  have hZζ : ζ ᵥ* shiftedWintnerConley m q lam = (-ν') • ζ := by
    have hAζ : A *ᵥ ζ = ν' • (fun k ↦ m k * ζ k) := by
      have h1 : Dinv *ᵥ y = ζ := by ext k; simp [Dinv, ζ, Matrix.mulVec_diagonal]
      have h2 : Dinv *ᵥ (A *ᵥ ζ) = ν' • y := by
        dsimp [S] at hy_eig; rwa [← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec] at hy_eig
      ext k
      have hk := congr_fun h2 k
      simp only [Dinv, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk
      have hsk : s k * (m k * ζ k) = y k := by
        dsimp [ζ, s]; field_simp [(Real.sqrt_pos.mpr (hm k)).ne']; rw [Real.sq_sqrt (hm k).le]
      rw [← hsk] at hk
      exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (hm k)).ne')
        (by rw [hk]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    ext i
    have hAi := congr_fun hAζ i
    have hsym := (isSymm_shiftedWintnerConley_mul_diagonal m q lam).eq
    have hi1 : (A *ᵥ ζ) i = -(m i * (ζ ᵥ* shiftedWintnerConley m q lam) i) := by
      dsimp [A]; rw [Matrix.neg_mulVec, Pi.neg_apply, neg_inj, Matrix.mulVec, dotProduct,
        Matrix.vecMul_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : shiftedWintnerConley m q lam i j * m j =
          shiftedWintnerConley m q lam j i * m i := by
        simpa [Matrix.mul_diagonal] using congr_fun (congr_fun hsym j) i
      simp only [Matrix.mul_diagonal, Matrix.col_apply]; rw [hij]; ring
    rw [hi1, Pi.smul_apply, smul_eq_mul] at hAi
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_left_cancel₀ (hm i).ne' (by linarith)
  have hu_eig : amendedHessianApply m lam q u = ν' • u := by
    ext i; rw [amendedHessianApply_apply, Pi.smul_apply]
    have hq0 : ∀ j ∈ Finset.univ.erase i,
        m j • ((-(1 / ‖q i - q j‖ ^ 3 - lam / totalMass m)) • (u i - u j) +
          (3 / ‖q i - q j‖ ^ 5 * ⟪q i - q j, u i - u j⟫_ℝ) • (q i - q j)) =
        (-(m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) * (ζ i - ζ j))) • w := fun j _ ↦ by
      rw [(isVerticalVec_smul_dir hw_dir ζ).inner_sub_eq_zero i j i j, mul_zero, zero_smul,
        add_zero, show u i - u j = (ζ i - ζ j) • w by simp [u, sub_smul], smul_smul, smul_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl hq0]
    simp_rw [neg_smul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_smul, ← vecMul_shiftedWintnerConley_apply hM, hZζ,
      Pi.smul_apply, smul_eq_mul, ← neg_smul, neg_mul, neg_neg, ← smul_smul]
  exact ⟨u, ν', hν'_lt, hu_ne, isVerticalVec_smul_dir hw_dir ζ, hu_eig, fun v ↦ by
    rw [amendedHessian_eq_massInner, hu_eig, massInner_smul_left]⟩

/-- For $N \ge 2$ positive masses, every non-equilateral central configuration admitting a nonzero
vertical direction has a negative vertical direction, Euclidean negative eigenvector, and
mass-weighted negative eigenvector for `Dynamics.amendedHessian`. -/
theorem exists_neg_vertical_hessian_of_nonregular (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hne : ¬ ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖q i - q j‖ = ‖q k - q l‖)
    {w : E} (hw_ne : w ≠ 0) (hw_dir : IsVerticalDir q w) :
    (∃ u : Fin N → E, IsVerticalVec q u ∧ amendedHessian m lam q u u < 0) ∧
      (∃ (u : Fin N → E) (ν : ℝ), ν < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
        ∀ v : Fin N → E, amendedHessian m lam q u v = ν * ∑ i, ⟪u i, v i⟫_ℝ) ∧
      (∃ (u : Fin N → E) (ν' : ℝ), ν' < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
        amendedHessianApply m lam q u = ν' • u ∧
        ∀ v : Fin N → E, amendedHessian m lam q u v = ν' * massInner m u v) := by
  have hM := totalMass_ne_zero (by omega) hm
  have htr := trace_shiftedWintnerConley_pos_of_nonregular hm hq hne
  have hex_diag : ∃ i : Fin N, 0 < shiftedWintnerConley m q lam i i := by
    by_contra hnone; push Not at hnone
    have hle0 : (shiftedWintnerConley m q lam).trace ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnone i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_diag
  let e : Fin N → ℝ := Pi.single i₀ 1
  have he_dot : ∑ j : Fin N, m j * (e ᵥ* shiftedWintnerConley m q lam) j * e j =
      m i₀ * shiftedWintnerConley m q lam i₀ i₀ := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [e, hj])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
    rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [e, hi])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
    simp [e]
  have hneg_val : amendedHessian m lam q (fun k ↦ e k • w) (fun k ↦ e k • w) < 0 := by
    rw [amendedHessian_vertical_eq_neg_shiftedWintnerConley hM lam hw_dir e e, he_dot]
    exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hw_ne)) (mul_pos (hm i₀) hi₀))
  have he_neg : dotProduct e (-(shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ e) < 0 := by
    have hquad : dotProduct e (-(shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ e) =
        -(∑ j : Fin N, m j * (e ᵥ* shiftedWintnerConley m q lam) j * e j) := by
      rw [Matrix.neg_mulVec, dotProduct_neg, neg_inj, dotProduct]
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.vecMul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mul_diagonal, Matrix.col_apply]; ring
    rw [hquad, he_dot]; exact neg_lt_zero.mpr (mul_pos (hm i₀) hi₀)
  exact ⟨⟨fun k ↦ e k • w, isVerticalVec_smul_dir hw_dir e, hneg_val⟩,
    exists_euclid_neg_eigenvector hM hw_ne hw_dir he_neg,
    exists_mass_neg_eigenvector hm hM hw_ne hw_dir he_neg⟩

/-- For $N \ge 4$ positive masses, every planar ($d \le 2$) central configuration admitting a
nonzero vertical direction has negative vertical eigenvectors for `Dynamics.amendedHessian`. -/
theorem exists_neg_vertical_hessian_of_planar (hN : 4 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) (hplanar : configDim q ≤ 2)
    {w : E} (hw_ne : w ≠ 0) (hw_dir : IsVerticalDir q w) :
    (∃ u : Fin N → E, IsVerticalVec q u ∧ amendedHessian m lam q u u < 0) ∧
      (∃ (u : Fin N → E) (ν : ℝ), ν < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
        ∀ v : Fin N → E, amendedHessian m lam q u v = ν * ∑ i, ⟪u i, v i⟫_ℝ) ∧
      (∃ (u : Fin N → E) (ν' : ℝ), ν' < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
        amendedHessianApply m lam q u = ν' • u ∧
        ∀ v : Fin N → E, amendedHessian m lam q u v = ν' * massInner m u v) :=
  exists_neg_vertical_hessian_of_nonregular (by omega) hm hq (fun heq ↦ by
    have hdim := configDim_eq_of_equilateral hq.isCollisionFree heq; omega) hw_ne hw_dir

end MoeckelNegativeEigenvalue

section Witnesses

/-- Positive witness on `Fin 2 → E` for any nontrivial inner-product space `E`: a symmetric
two-body configuration satisfies the center-of-attraction equation with `q₀ = barycenter m q`,
`0 < lam`, and `Dynamics.IsCentralConfigWith m q lam`. -/
theorem exists_centerOfAttraction_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E) (lam : ℝ) (q₀ : E),
      (∀ k, 0 < m k) ∧ IsCollisionFree q ∧
        (∀ i, lam • (q i - q₀) = -newtonianGrad m q i) ∧
        q₀ = barycenter m q ∧ 0 < lam ∧ IsCentralConfigWith m q lam := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := ‖v₀‖⁻¹ • v₀; have hv : ‖v‖ = 1 := by simp [v, norm_smul, hv₀]
  let m : Fin 2 → ℝ := fun _ ↦ 1; let q : Fin 2 → E := ![-v, v]
  have hcc : IsCentralConfigWith m q (1 / 4) := isCentralConfigWith_pair_neg_self hv
  have hbary : barycenter m q = 0 := by
    rw [barycenter_def, Fin.sum_univ_two]; simp [m, q]
  have hca : ∀ i, (1 / 4 : ℝ) • (q i - 0) = -newtonianGrad m q i := fun i ↦ by
    have hi := hcc.eq_zero i
    rw [hbary] at hi
    exact eq_neg_of_add_eq_zero_right hi
  exact ⟨m, q, 1 / 4, 0, fun _ ↦ zero_lt_one, hcc.isCollisionFree, hca,
    centerOfAttraction_eq_barycenter_and_lam_pos (by decide) (fun _ ↦ zero_lt_one)
      hcc.isCollisionFree hca⟩

/-- Sharpness counterexample for $N = 1$: without $N \ge 2$, a single positive-mass body at the
origin satisfies the center-of-attraction equation both with negative multiplier `lam = -1` and
with `lam = 0` and an arbitrary center `q₀ ≠ barycenter m q`. -/
theorem exists_centerOfAttraction_counterexample_fin_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 1 → ℝ) (q : Fin 1 → E) (q₀ : E),
      (∀ k, 0 < m k) ∧ IsCollisionFree q ∧
        (∀ i, (-1 : ℝ) • (q i - 0) = -newtonianGrad m q i) ∧
        (∀ i, (0 : ℝ) • (q i - q₀) = -newtonianGrad m q i) ∧
        q₀ ≠ barycenter m q := by
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : E)
  let m : Fin 1 → ℝ := fun _ ↦ 1; let q : Fin 1 → E := 0
  have hcf : IsCollisionFree q :=
    isCollisionFree_iff.mpr fun a b hab ↦ absurd (Subsingleton.elim a b) hab
  refine ⟨m, q, q₀, fun _ ↦ zero_lt_one, hcf, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp [q]
  · simp [q]
  · simpa [q] using hq₀

/-- Witness on `Fin 2 → E` in dimension $\ge 2$ for `Dynamics.IsVerticalDir` and its negation. -/
theorem exists_isVerticalDir_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ (q : Fin 2 → E) (w v : E), w ≠ 0 ∧ IsVerticalDir q w ∧ ¬ IsVerticalDir q v := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := ‖v₀‖⁻¹ • v₀; have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, hv₀]
  let q : Fin 2 → E := ![-v, v]
  have hq_dim : configDim q ≤ 1 := by
    rw [configDim_le_one_iff, collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, v, fun x ⟨i, hi⟩ ↦ ?_⟩; subst hi
    fin_cases i <;> [exact ⟨-1, by simp [q]⟩; exact ⟨1, by simp [q]⟩]
  obtain ⟨w, hw_ne, hw_dir⟩ :=
    exists_ne_zero_isVerticalDir_of_configDim_lt (by omega : configDim q < Module.finrank ℝ E)
  refine ⟨q, w, v, hw_ne, hw_dir, fun h ↦ ?_⟩
  have h0 := h.inner_sub_eq_zero 1 0
  rw [show q 1 - q 0 = (2 : ℝ) • v by simp [q]; module, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hv_norm] at h0; norm_num at h0

/-- Non-vacuity and non-tautology witness on `Fin 2 → E` for `Dynamics.InHessianKer`. -/
theorem exists_inHessianKer_and_not_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (lam : ℝ) (q u₁ u₂ : Fin 2 → E),
      (∀ k, 0 < m k) ∧ IsCentralConfigWith m q lam ∧ u₁ ≠ 0 ∧
        InHessianKer m lam q u₁ ∧ ¬ InHessianKer m lam q u₂ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := ‖v₀‖⁻¹ • v₀; have hv : ‖v‖ = 1 := by simp [v, norm_smul, hv₀]
  let m : Fin 2 → ℝ := fun _ ↦ 1; let q : Fin 2 → E := ![-v, v]
  have hcc : IsCentralConfigWith m q (1 / 4) := isCentralConfigWith_pair_neg_self hv
  have hM : totalMass m = 2 := by simp [m, totalMass_def]
  have hnorm01 : ‖q 0 - q 1‖ = 2 := by
    rw [show q 0 - q 1 = -((2 : ℝ) • v) by simp [q]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv, mul_one]
  refine ⟨m, 1 / 4, q, fun _ ↦ v, q, fun _ ↦ zero_lt_one, hcc,
    Function.ne_iff.mpr ⟨0, fun h ↦ by simp [h] at hv⟩, inHessianKer_const m (1 / 4) q v,
    fun hker ↦ ?_⟩
  have hqq := hker q
  have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
  rw [amendedHessian_def, hfilt, Finset.sum_singleton, hnorm01, hM, real_inner_self_eq_norm_sq,
    hnorm01] at hqq; norm_num [m] at hqq

/-- No $2$-body central configuration admits a `Dynamics.IsNontrivialVerticalDegeneracy`. -/
theorem not_exists_nontrivial_vertical_degeneracy_fin_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 2 → ℝ} {q : Fin 2 → E}
    {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    ¬ ∃ u : Fin 2 → E, IsNontrivialVerticalDegeneracy m lam q u := by
  rintro ⟨u, _, _, hu_nontriv⟩; refine hu_nontriv ?_
  have hne : q 1 - q 0 ≠ 0 := hq.isCollisionFree.sub_ne_zero (by decide)
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : E →ₗ[ℝ] ℝ, φ₀ (q 1 - q 0) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp hnone)
  let φ : E →ₗ[ℝ] ℝ := (φ₀ (q 1 - q 0))⁻¹ • φ₀
  have hφ : φ (q 1 - q 0) = 1 := by dsimp [φ]; exact inv_mul_cancel₀ hφ₀
  let L : E →ₗ[ℝ] E := φ.smulRight (u 1 - u 0)
  refine ⟨u 0 - L (q 0), L, funext fun i ↦ ?_⟩
  fin_cases i
  · simp
  · have hsub : L (q 1) - L (q 0) = u 1 - u 0 := by rw [← map_sub]; simp [L, hφ]
    change u 1 = u 0 - L (q 0) + L (q 1)
    calc u 1 = u 0 + (u 1 - u 0) := by abel
      _ = u 0 + (L (q 1) - L (q 0)) := by rw [hsub]
      _ = (u 0 - L (q 0)) + L (q 1) := by abel

/-- Explicit $4$-body square central configuration in `EuclideanSpace ℝ (Fin 3)` witnessing a
negative vertical eigenvalue of `Dynamics.amendedHessian`. -/
theorem exists_square_centralConfigWith_fin_four :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
      (w : EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ IsCentralConfigWith m q lam ∧ configDim q ≤ 2 ∧
        w ≠ 0 ∧ IsVerticalDir q w ∧
        (∃ (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) (ν : ℝ),
          ν < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
            ∀ v, amendedHessian m lam q u v = ν * ∑ i, ⟪u i, v i⟫_ℝ) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e₀ := b 0; let e₁ := b 1; let e₂ := b 2
  let q : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁, -e₀, -e₁]
  let m : Fin 4 → ℝ := fun _ ↦ 1; let lam : ℝ := 1 / Real.sqrt 2 + 1 / 4
  have horth : ∀ i j : Fin 3, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := fun i j hij ↦ b.orthonormal.2 hij
  have hnorm1 : ∀ i : Fin 3, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm1 0, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm1 1, one_pow]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := horth 0 1 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have hq0 : q 0 = e₀ := rfl; have hq1 : q 1 = e₁ := rfl
  have hq2 : q 2 = -e₀ := rfl; have hq3 : q 3 = -e₁ := rfl
  have hnorm_sq : ∀ i j : Fin 4, i ≠ j →
      ‖q i - q j‖ ^ 2 = if (i.1 + j.1) % 2 = 0 then 4 else 2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> try exact absurd rfl hij
    all_goals
      rw [← real_inner_self_eq_norm_sq]
      simp only [Fin.isValue, hq0, hq1, hq2, hq3, sub_neg_eq_add, inner_sub_left, inner_sub_right,
        inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        he₀_sq, he₁_sq, h01, h10]; norm_num
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun i j hij h ↦ by
    have hsq := hnorm_sq i j hij; rw [h, sub_self, norm_zero] at hsq
    split_ifs at hsq <;> norm_num at hsq
  have hbary : barycenter m q = 0 := by
    simp only [barycenter_def, totalMass_def, m, Fin.sum_univ_four, one_smul, hq0, hq1, hq2, hq3]
    rw [show e₀ + e₁ + -e₀ + -e₁ = 0 by abel, smul_zero]
  have hd : ∀ i j : Fin 4, ‖q i - q j‖ =
      if i = j then 0 else if (i.1 + j.1) % 2 = 0 then 2 else Real.sqrt 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]; rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq i j hij]
      split_ifs <;> [rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; rfl]
  have hcc : IsCentralConfigWith m q lam := by
    refine isCentralConfigWith_iff.mpr ⟨hcf, fun k ↦ ?_⟩
    rw [hbary, sub_zero, newtonianGrad_def]; dsimp only
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Fin.sum_univ_four]
    have hsq2_3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt zero_le_two, mul_comm]
    fin_cases k <;> [skip; skip; skip; skip]
    all_goals
      simp only [Fin.isValue, m, sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0),
        div_zero, smul_zero, sub_zero, hd, ↓reduceIte,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      simp only [hq0, hq1, hq2, hq3, hsq2_3, lam]
      module
  have hplanar : configDim q ≤ 2 := by
    rw [configDim_def]; let S := Submodule.span ℝ (Set.range ![e₀, e₁])
    have hmem : ∀ k : Fin 4, q k ∈ S := fun k ↦ by
      fin_cases k <;> [exact Submodule.subset_span ⟨0, rfl⟩; exact Submodule.subset_span ⟨1, rfl⟩;
        exact S.neg_mem (Submodule.subset_span ⟨0, rfl⟩);
        exact S.neg_mem (Submodule.subset_span ⟨1, rfl⟩)]
    have hle : vectorSpan ℝ (Set.range q) ≤ S := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      dsimp only; rw [vsub_eq_sub]; exact S.sub_mem (hmem i) (hmem j)
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card (Set.range ![e₀, e₁])).trans (by
      simpa using Fintype.card_range_le ![e₀, e₁]))
  have hw_ne : e₂ ≠ 0 := fun h ↦ by have := hnorm1 2; simp [e₂, h] at this
  have hw_dir : IsVerticalDir q e₂ := by
    rw [isVerticalDir_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [q, e₀, e₁, e₂, inner_sub_left, inner_add_left, inner_neg_left,
        horth 0 2 (by decide), horth 1 2 (by decide)]
  exact ⟨m, q, lam, e₂, fun _ ↦ zero_lt_one, hcc, hplanar, hw_ne, hw_dir,
    (exists_neg_vertical_hessian_of_planar (by decide) (fun _ ↦ zero_lt_one) hcc hplanar
      hw_ne hw_dir).2.1⟩

end Witnesses

end Dynamics

end Papers.«arxiv_2308_12901»
