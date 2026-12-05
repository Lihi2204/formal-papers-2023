module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v1),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13134.Defs
public import Papers.arxiv_2305_13134.Basic

/-!
# Quadratic Function Synthesis and Inner Approximation

Formalizes the quadratic-function existence criteria and the inner-approximation inclusion
$\mathcal{M}_\downarrow \subseteq \mathcal{M}$ from Section 5 and Appendix A.1 of
`arXiv:2305.13134v1` (Kuwaranancharoen and Sundaram, *The Minimizer of the Sum of Two Strongly
Convex Functions*).

## Main declarations

* `quadGradCondition_iff_inner`: equivalence between the ball-and-angle condition and the
  strict-secant / collinear-gradient inner-product form.
* `exists_quadClass_grad_iff_inner`: inner-product characterization of gradient realizability
  in $\mathcal{Q}^{(n)}(x^*, \sigma)$ for $n \ge 2$.
* `exists_quadClass_grad_iff_two`: Lemma A.2 (`lem: function exist`).
* `exists_quadClass_grad_iff`: Proposition 5.1 (`prop: function exist n-dim`).
* `exists_iUnion_quadClass_grad_iff`: Corollary 5.2 (`cor: function exist union`).
* `mem_admissibleAngleSet_iff`, `exists_iUnion_quadClass_of_mem_admissibleAngleSet`:
  membership equivalence and quadratic synthesis from the admissible angle set $\Phi_i(x)$.
* `sSup_admissibleAngleSet_eq_phiTilde`: supremum identity $\sup \Phi_i(x) = \tilde{\phi}_i(x)$.
* `exists_grad_with_strict_angles`: existence of a shared gradient vector of norm $L$ with
  strictly admissible angles for both functions whenever $\varphi(x) > 0$.
* `quadPairs_nonempty_of_mem_innerApprox`: quadratic pair realization for every point in
  $\mathcal{M}_\downarrow$.
* `innerApprox_subset_solutionRegion`: Proposition 5.3 (`prop: angle sc`),
  $\mathcal{M}_\downarrow \subseteq \mathcal{M}$ in all dimensions.

## Source correspondence

* `contents/sec-inner.tex`:
  `\label{prop: function exist n-dim}`,
  `\eqref{def: Phi}`, supremum identity below `\eqref{def: Phi}`, `\label{prop: angle sc}`.
* `contents/supp-inner.tex`:
  `\label{lem: function exist}`, proof of `\ref{prop: function exist n-dim}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_13134

open Set Metric InnerProductGeometry
open scoped InnerProductSpace Matrix

section PrivateHelpers

private lemma toEuclideanLin_eigenvectorBasis' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (i : Fin n) :
    Matrix.toEuclideanLin Q ((isSymm_to_isHermitian hQ).eigenvectorBasis i) =
      (isSymm_to_isHermitian hQ).eigenvalues i •
        (isSymm_to_isHermitian hQ).eigenvectorBasis i := by
  ext j
  change (Q.mulVec ((isSymm_to_isHermitian hQ).eigenvectorBasis i).ofLp) j = _
  rw [(isSymm_to_isHermitian hQ).mulVec_eigenvectorBasis i]
  rfl

private lemma isotropic_mem_quadClass {n : ℕ} [NeZero n]
    (xStar : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    quadFun (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(σ • xStar)) 0 ∈ quadClass xStar σ := by
  let Q : Matrix (Fin n) (Fin n) ℝ := σ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hQ : Q.IsSymm := by simp [Q, Matrix.IsSymm]
  have hQu : ∀ u : EuclideanSpace ℝ (Fin n), Matrix.toEuclideanLin Q u = σ • u := by
    intro u
    simp only [Q, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
  have hmin : minEigenvalue Q hQ = σ := by
    rw [minEigenvalue_eq_iff_rayleigh hQ σ]
    refine ⟨fun u ↦ ?_, ⟨unitVecE1 n, ?_, ?_⟩⟩
    · rw [hQu u, real_inner_smul_left, real_inner_self_eq_norm_sq]
    · intro h0
      have hn1 := norm_unitVecE1 n
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    · rw [hQu (unitVecE1 n), real_inner_smul_left, real_inner_self_eq_norm_sq]
  refine ⟨Q, hQ, -(σ • xStar), 0, rfl, hmin, ?_⟩
  rw [hQu xStar, neg_neg]

private lemma gradient_isotropic {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadFun (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(σ • xStar)) 0) x =
      σ • (x - xStar) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := σ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hQ : Q.IsSymm := by simp [Q, Matrix.IsSymm]
  have hQu : Matrix.toEuclideanLin Q x = σ • x := by
    simp only [Q, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
  rw [gradient_quadFun hQ, hQu, smul_sub, sub_eq_add_neg]

private lemma exists_orth_ne_zero {n : ℕ} (hn : 2 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ ⟪w, u⟫_ℝ = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have := congr_arg Fin.val h
    simp [i0, i1] at this
  by_cases hw0 : w i0 = 0
  · refine ⟨EuclideanSpace.single i0 1, ?_, ?_⟩
    · intro h
      have hval := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i0) h
      simp at hval
    · simp [EuclideanSpace.inner_single_right, hw0]
  · refine ⟨w i1 • EuclideanSpace.single i0 1 - w i0 • EuclideanSpace.single i1 1, ?_, ?_⟩
    · intro h
      have hval := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i1) h
      simp [hi.symm, hw0] at hval
    · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      simp only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      ring

private lemma norm_unitDir {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ xStar) :
    ‖unitDir xStar x‖ = 1 := by
  have hd : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [unitDir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    inv_mul_cancel₀ hd.ne']

private lemma norm_smul_unitDir {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ xStar) :
    ‖x - xStar‖ • unitDir xStar x = x - xStar := by
  have hd : ‖x - xStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [unitDir_def, smul_smul, mul_inv_cancel₀ hd, one_smul]

private lemma inner_orthonormal_comb {n : ℕ} {u e : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (heu : ⟪e, u⟫_ℝ = 0) (c₁ s₁ c₂ s₂ : ℝ) :
    ⟪c₁ • u + s₁ • e, c₂ • u + s₂ • e⟫_ℝ = c₁ * c₂ + s₁ * s₂ := by
  have hue : ⟪u, e⟫_ℝ = 0 := by rw [real_inner_comm, heu]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hu, he, heu, hue]
  ring

end PrivateHelpers

section QuadraticSynthesis

/-- Equivalence between the ball-and-angle condition from Proposition 5.1 and the inner-product
characterization $\sigma \|x_0 - x^*\|^2 < \langle g, x_0 - x^* \rangle \lor
g = \sigma (x_0 - x^*)$. -/
theorem quadGradCondition_iff_inner {n : ℕ} {xStar x₀ g : EuclideanSpace ℝ (Fin n)}
    (hneq : x₀ ≠ xStar) {σ : ℝ} (hσ : 0 < σ) :
    (x₀ ∈ Metric.closedBall xStar (‖g‖ / σ) ∧
      angle g (x₀ - xStar) ∈
        ({0} : Set ℝ) ∪ Set.Ico 0 (Real.arccos (σ / ‖g‖ * ‖x₀ - xStar‖))) ↔
    σ * ‖x₀ - xStar‖ ^ 2 < ⟪g, x₀ - xStar⟫_ℝ ∨ g = σ • (x₀ - xStar) := by
  set v : EuclideanSpace ℝ (Fin n) := x₀ - xStar
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hneq
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  constructor
  · rintro ⟨hball, hang⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have hσv_le : σ * ‖v‖ ≤ ‖g‖ := by
      have h1 := (le_div_iff₀ hσ).mp hball
      linarith
    have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le (mul_pos hσ hv_pos) hσv_le
    have harg_nn : 0 ≤ σ / ‖g‖ * ‖v‖ := by positivity
    have harg_le : σ / ‖g‖ * ‖v‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hg_pos]
      exact hσv_le
    rcases hang with h0 | ⟨_, hlt⟩
    · rw [Set.mem_singleton_iff] at h0
      have hcos : Real.cos (angle g v) = 1 := by rw [h0, Real.cos_zero]
      rw [cos_angle] at hcos
      have hinner : ⟪g, v⟫_ℝ = ‖g‖ * ‖v‖ := by
        have hden : ‖g‖ * ‖v‖ ≠ 0 := (mul_pos hg_pos hv_pos).ne'
        exact (div_eq_one_iff_eq hden).mp hcos
      rcases lt_or_eq_of_le hσv_le with hlt' | heq'
      · left
        rw [hinner, sq]
        nlinarith
      · right
        have hsq : ‖g - σ • v‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg hσ.le, hinner, ← heq']
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · left
      have hm1 : angle g v ∈ Set.Icc 0 Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      have hm2 : Real.arccos (σ / ‖g‖ * ‖v‖) ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hcos_lt : Real.cos (Real.arccos (σ / ‖g‖ * ‖v‖)) < Real.cos (angle g v) :=
        Real.strictAntiOn_cos hm1 hm2 hlt
      rw [Real.cos_arccos (by linarith) harg_le, cos_angle] at hcos_lt
      have hden_pos : 0 < ‖g‖ * ‖v‖ := mul_pos hg_pos hv_pos
      have hmul := (lt_div_iff₀ hden_pos).mp hcos_lt
      have hlhs : σ / ‖g‖ * ‖v‖ * (‖g‖ * ‖v‖) = σ * ‖v‖ ^ 2 := by
        field_simp [hg_pos.ne']
      linarith
  · rintro (hgt | heq)
    · have hcs : ⟪g, v⟫_ℝ ≤ ‖g‖ * ‖v‖ := real_inner_le_norm g v
      have hσv_lt : σ * ‖v‖ < ‖g‖ := by
        have : σ * ‖v‖ * ‖v‖ < ‖g‖ * ‖v‖ := by nlinarith
        exact lt_of_mul_lt_mul_right this hv_pos.le
      have hg_pos : 0 < ‖g‖ := lt_trans (mul_pos hσ hv_pos) hσv_lt
      have hball : x₀ ∈ Metric.closedBall xStar (‖g‖ / σ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hσ]
        linarith
      refine ⟨hball, Or.inr ⟨angle_nonneg _ _, ?_⟩⟩
      have harg_nn : 0 ≤ σ / ‖g‖ * ‖v‖ := by positivity
      have harg_le : σ / ‖g‖ * ‖v‖ ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hg_pos]
        exact hσv_lt.le
      have hm1 : angle g v ∈ Set.Icc 0 Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      have hm2 : Real.arccos (σ / ‖g‖ * ‖v‖) ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      refine (Real.strictAntiOn_cos.lt_iff_gt hm2 hm1).mp ?_
      rw [Real.cos_arccos (by linarith) harg_le, cos_angle]
      have hden_pos : 0 < ‖g‖ * ‖v‖ := mul_pos hg_pos hv_pos
      rw [lt_div_iff₀ hden_pos]
      have hlhs : σ / ‖g‖ * ‖v‖ * (‖g‖ * ‖v‖) = σ * ‖v‖ ^ 2 := by
        field_simp [hg_pos.ne']
      linarith
    · subst heq
      refine ⟨?_, Or.inl ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_of_nonneg hσ.le,
          mul_div_cancel_left₀ _ hσ.ne']
      · rw [Set.mem_singleton_iff, angle_smul_left_of_pos _ _ hσ, angle_self hv_ne]

/-- Inner-product characterization of gradient realizability in $\mathcal{Q}^{(n)}(x^*, \sigma)$
for $n \ge 2$: a gradient $g$ at $x_0$ is realized by some $f \in \mathcal{Q}^{(n)}(x^*, \sigma)$
if and only if $\sigma \|x_0 - x^*\|^2 < \langle g, x_0 - x^* \rangle$ or
$g = \sigma (x_0 - x^*)$. -/
theorem exists_quadClass_grad_iff_inner {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {xStar x₀ g : EuclideanSpace ℝ (Fin n)} {σ : ℝ} :
    (∃ f ∈ quadClass xStar σ, gradient f x₀ = g) ↔
      σ * ‖x₀ - xStar‖ ^ 2 < ⟪g, x₀ - xStar⟫_ℝ ∨ g = σ • (x₀ - xStar) := by
  set v : EuclideanSpace ℝ (Fin n) := x₀ - xStar
  constructor
  · rintro ⟨f, ⟨Q, hQ, b, c, rfl, hmin, hstat⟩, hgrad⟩
    have hg : g = Matrix.toEuclideanLin Q v := by
      rw [← hgrad, gradient_quadFun hQ, ← neg_neg b, ← hstat, map_sub, sub_eq_add_neg]
    have hge : σ * ‖v‖ ^ 2 ≤ ⟪g, v⟫_ℝ := by
      rw [hg, ← hmin]
      exact minEigenvalue_mul_norm_sq_le_inner hQ v
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl hlt
    · right
      let hH := isSymm_to_isHermitian hQ
      let e := hH.eigenvectorBasis
      have hnorm : ‖v‖ ^ 2 = ∑ i : Fin n, ⟪e i, v⟫_ℝ ^ 2 := by
        have hparseval := e.sum_sq_norm_inner_right v
        simpa [Real.norm_eq_abs, sq_abs] using hparseval.symm
      have hsum0 : ∑ i : Fin n, (hH.eigenvalues i - σ) * ⟪e i, v⟫_ℝ ^ 2 = 0 := by
        have hspec : ⟪g, v⟫_ℝ = ∑ i : Fin n, hH.eigenvalues i * ⟪e i, v⟫_ℝ ^ 2 := by
          rw [hg]
          exact inner_toEuclideanLin_eq_sum_eigenvalues hQ v
        have hsub : ∑ i : Fin n, (hH.eigenvalues i - σ) * ⟪e i, v⟫_ℝ ^ 2 =
            (∑ i : Fin n, hH.eigenvalues i * ⟪e i, v⟫_ℝ ^ 2) -
              σ * (∑ i : Fin n, ⟪e i, v⟫_ℝ ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsub, ← hspec, ← hnorm, heq, sub_self]
      have hterm0 : ∀ i : Fin n, (hH.eigenvalues i - σ) * ⟪e i, v⟫_ℝ ^ 2 = 0 := by
        have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ (hH.eigenvalues i - σ) * ⟪e i, v⟫_ℝ ^ 2 := fun i _ ↦ by
          have hle : σ ≤ hH.eigenvalues i := hmin ▸ minEigenvalue_le_eigenvalues hQ i
          exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
      have hcoeff : ∀ i : Fin n, hH.eigenvalues i * ⟪e i, v⟫_ℝ = σ * ⟪e i, v⟫_ℝ := by
        intro i
        have hi := mul_eq_zero.mp (hterm0 i)
        rcases hi with h1 | h2
        · rw [sub_eq_zero.mp h1]
        · rw [sq_eq_zero_iff.mp h2, mul_zero, mul_zero]
      have hv_repr : v = ∑ i : Fin n, ⟪e i, v⟫_ℝ • e i := (e.sum_repr' v).symm
      rw [hg]
      calc Matrix.toEuclideanLin Q v
          = Matrix.toEuclideanLin Q (∑ i : Fin n, ⟪e i, v⟫_ℝ • e i) := by rw [← hv_repr]
        _ = ∑ i : Fin n, (hH.eigenvalues i * ⟪e i, v⟫_ℝ) • e i := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, toEuclideanLin_eigenvectorBasis' hQ i, smul_smul, mul_comm]
        _ = ∑ i : Fin n, (σ * ⟪e i, v⟫_ℝ) • e i := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
        _ = σ • ∑ i : Fin n, ⟪e i, v⟫_ℝ • e i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
        _ = σ • v := by rw [← hv_repr]
  · rintro (hgt | heq)
    · let w : EuclideanSpace ℝ (Fin n) := g - σ • v
      let α : ℝ := ⟪w, v⟫_ℝ
      have hα_pos : 0 < α := by
        have : α = ⟪g, v⟫_ℝ - σ * ‖v‖ ^ 2 := by
          simp only [α, w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        linarith
      let Q : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ σ * (1 : Matrix (Fin n) (Fin n) ℝ) i j + w i * w j / α
      have hQ : Q.IsSymm := by
        ext i j
        simp only [Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply, eq_comm]
        ring
      have hQu : ∀ u : EuclideanSpace ℝ (Fin n),
          Matrix.toEuclideanLin Q u = σ • u + (⟪w, u⟫_ℝ / α) • w := by
        intro u
        ext i
        change (Q.mulVec u.ofLp) i = _
        simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        have h1 : ∑ j : Fin n, σ * (1 : Matrix (Fin n) (Fin n) ℝ) i j * u.ofLp j =
            σ * u.ofLp i := by
          have : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j * u.ofLp j = u.ofLp i := by
            have := congr_fun (Matrix.one_mulVec u.ofLp) i
            simpa [Matrix.mulVec, dotProduct] using this
          rw [← this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have h2 : ∑ j : Fin n, w.ofLp i * w.ofLp j / α * u.ofLp j =
            ⟪w, u⟫_ℝ / α * w.ofLp i := by
          have hinner : ⟪w, u⟫_ℝ = ∑ j : Fin n, w.ofLp j * u.ofLp j := by
            simp [PiLp.inner_apply, mul_comm]
          rw [hinner, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        calc ∑ j : Fin n, (σ * (1 : Matrix (Fin n) (Fin n) ℝ) i j +
              w.ofLp i * w.ofLp j / α) * u.ofLp j
            = (∑ j : Fin n, σ * (1 : Matrix (Fin n) (Fin n) ℝ) i j * u.ofLp j) +
                (∑ j : Fin n, w.ofLp i * w.ofLp j / α * u.ofLp j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = σ * u.ofLp i + ⟪w, u⟫_ℝ / α * w.ofLp i := by rw [h1, h2]
      have hray : ∀ u : EuclideanSpace ℝ (Fin n),
          ⟪Matrix.toEuclideanLin Q u, u⟫_ℝ = σ * ‖u‖ ^ 2 + ⟪w, u⟫_ℝ ^ 2 / α := by
        intro u
        rw [hQu u, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        ring
      have hmin : minEigenvalue Q hQ = σ := by
        rw [minEigenvalue_eq_iff_rayleigh hQ σ]
        refine ⟨fun u ↦ ?_, ?_⟩
        · rw [hray u]
          have hnn : 0 ≤ ⟪w, u⟫_ℝ ^ 2 / α := div_nonneg (sq_nonneg _) hα_pos.le
          linarith
        · obtain ⟨u₀, hu₀_ne, hu₀_orth⟩ := exists_orth_ne_zero hn w
          refine ⟨u₀, hu₀_ne, ?_⟩
          rw [hray u₀, hu₀_orth]
          simp
      let b : EuclideanSpace ℝ (Fin n) := -(Matrix.toEuclideanLin Q xStar)
      refine ⟨quadFun Q b 0, ⟨Q, hQ, b, 0, rfl, hmin, by simp [b]⟩, ?_⟩
      have hgrad_v : Matrix.toEuclideanLin Q x₀ + b = Matrix.toEuclideanLin Q v := by
        simp only [b, v]
        rw [map_sub, sub_eq_add_neg]
      rw [gradient_quadFun hQ, hgrad_v, hQu v, show ⟪w, v⟫_ℝ = α from rfl, div_self hα_pos.ne',
        one_smul]
      simp [w]
    · refine ⟨quadFun (σ • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(σ • xStar)) 0,
        isotropic_mem_quadClass xStar σ, ?_⟩
      rw [gradient_isotropic, ← heq]

/-- Proposition 5.1 (`prop: function exist n-dim`): for $n \ge 2$, $x_0 \neq x^*$, and
$\sigma > 0$, there exists $f \in \mathcal{Q}^{(n)}(x^*, \sigma)$ with $\nabla f(x_0) = g$
if and only if $x_0 \in \overline{\mathcal{B}}(x^*, \|g\| / \sigma)$ and
$\angle(g, x_0 - x^*) \in \{0\} \cup [0, \arccos(\frac{\sigma}{\|g\|}\|x_0 - x^*\|))$. -/
theorem exists_quadClass_grad_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {xStar x₀ g : EuclideanSpace ℝ (Fin n)} (hneq : x₀ ≠ xStar)
    {σ : ℝ} (hσ : 0 < σ) :
    (∃ f ∈ quadClass xStar σ, gradient f x₀ = g) ↔
      x₀ ∈ Metric.closedBall xStar (‖g‖ / σ) ∧
      angle g (x₀ - xStar) ∈
        ({0} : Set ℝ) ∪ Set.Ico 0 (Real.arccos (σ / ‖g‖ * ‖x₀ - xStar‖)) :=
  (exists_quadClass_grad_iff_inner hn).trans (quadGradCondition_iff_inner hneq hσ).symm

/-- Lemma A.2 (`lem: function exist`): two-dimensional specialization of Proposition 5.1. -/
theorem exists_quadClass_grad_iff_two {xStar x₀ g : EuclideanSpace ℝ (Fin 2)}
    (hneq : x₀ ≠ xStar) {σ : ℝ} (hσ : 0 < σ) :
    (∃ f ∈ quadClass xStar σ, gradient f x₀ = g) ↔
      x₀ ∈ Metric.closedBall xStar (‖g‖ / σ) ∧
      angle g (x₀ - xStar) ∈
        ({0} : Set ℝ) ∪ Set.Ico 0 (Real.arccos (σ / ‖g‖ * ‖x₀ - xStar‖)) :=
  exists_quadClass_grad_iff (n := 2) le_rfl hneq hσ

/-- Corollary 5.2 (`cor: function exist union`): for $n \ge 2$, $x_0 \neq x^*$, $\sigma > 0$,
$L > 0$, and $\|g\| = L$, there exists $f \in \bigcup_{\hat{\sigma} \ge \sigma}
\mathcal{Q}^{(n)}(x^*, \hat{\sigma})$ with $\nabla f(x_0) = g$ if and only if
$x_0 \in \overline{\mathcal{B}}(x^*, L / \sigma)$ and
$\angle(g, x_0 - x^*) \in \{0\} \cup [0, \arccos(\frac{\sigma}{L}\|x_0 - x^*\|))$. -/
theorem exists_iUnion_quadClass_grad_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {xStar x₀ g : EuclideanSpace ℝ (Fin n)} (hneq : x₀ ≠ xStar)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (hg : ‖g‖ = L) :
    (∃ f ∈ ⋃ σHat ≥ σ, quadClass xStar σHat, gradient f x₀ = g) ↔
      x₀ ∈ Metric.closedBall xStar (L / σ) ∧
      angle g (x₀ - xStar) ∈
        ({0} : Set ℝ) ∪ Set.Ico 0 (Real.arccos (σ / L * ‖x₀ - xStar‖)) := by
  constructor
  · rintro ⟨f, hf, hgrad⟩
    simp only [Set.mem_iUnion, exists_prop] at hf
    rcases hf with ⟨σHat, hσle, hfHat⟩
    have hσHat : 0 < σHat := lt_of_lt_of_le hσ hσle
    have hcond := (exists_quadClass_grad_iff hn hneq hσHat).mp ⟨f, hfHat, hgrad⟩
    rw [hg] at hcond
    rcases hcond with ⟨hball, hang⟩
    refine ⟨Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_left hL.le hσ hσle) hball, ?_⟩
    rcases hang with h0 | ⟨hnn, hlt⟩
    · exact Or.inl h0
    · right
      refine ⟨hnn, lt_of_lt_of_le hlt ?_⟩
      apply Real.arccos_le_arccos
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hσle hL.le) (norm_nonneg _)
  · intro hcond
    rw [← hg] at hcond
    obtain ⟨f, hf, hgrad⟩ := (exists_quadClass_grad_iff hn hneq hσ).mpr hcond
    refine ⟨f, ?_, hgrad⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨σ, le_rfl, hf⟩

end QuadraticSynthesis

section AdmissibleAnglesAndInnerApprox

/-- Characterization of membership in the admissible angle set $\Phi(x)$ in terms of the
ball-and-angle condition of Corollary 5.2. -/
theorem mem_admissibleAngleSet_iff {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)}
    {σ L θ : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    θ ∈ admissibleAngleSet xStar σ L x ↔
      x ∈ Metric.closedBall xStar (L / σ) ∧
      θ ∈ ({0} : Set ℝ) ∪ Set.Ico 0 (Real.arccos (σ / L * ‖x - xStar‖)) := by
  have harg : gradLowerBound σ xStar x / L = σ / L * ‖x - xStar‖ := by
    rw [gradLowerBound_def, mul_div_right_comm]
  rcases lt_trichotomy (gradLowerBound σ xStar x) L with hlt | heq | hgt
  · rw [mem_admissibleAngleSet_of_lt hlt, harg]
    have hball : x ∈ Metric.closedBall xStar (L / σ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hσ]
      rw [gradLowerBound_def] at hlt
      linarith
    have hpos : 0 < Real.arccos (σ / L * ‖x - xStar‖) := by
      rw [← harg, Real.arccos_pos]
      exact (div_lt_one hL).mpr hlt
    constructor
    · intro hθ
      exact ⟨hball, Or.inr hθ⟩
    · rintro ⟨_, h0 | hθ⟩
      · rw [Set.mem_singleton_iff] at h0
        exact ⟨h0.symm.le, h0.symm ▸ hpos⟩
      · exact hθ
  · rw [mem_admissibleAngleSet_of_eq heq]
    have hball : x ∈ Metric.closedBall xStar (L / σ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hσ]
      rw [gradLowerBound_def] at heq
      linarith
    have h1 : σ / L * ‖x - xStar‖ = 1 := by
      rw [← harg, heq, div_self hL.ne']
    rw [h1, Real.arccos_one]
    simp [hball]
  · have hempty : admissibleAngleSet xStar σ L x = ∅ := by
      classical
      change (if gradLowerBound σ xStar x < L then
        Set.Ico 0 (Real.arccos (gradLowerBound σ xStar x / L))
        else if gradLowerBound σ xStar x = L then {0} else ∅) = ∅
      split_ifs
      · linarith
      · linarith
      · rfl
    have hnball : x ∉ Metric.closedBall xStar (L / σ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hσ]
      rw [gradLowerBound_def] at hgt
      linarith
    simp [hempty, hnball]

/-- Quadratic synthesis from membership in the admissible angle set $\Phi(x)$: for $n \ge 2$,
$x_0 \neq x^*$, $\sigma > 0$, $L > 0$, and $\|g\| = L$, if
$\angle(g, x_0 - x^*) \in \Phi(x_0)$, then there exists
$f \in \bigcup_{\hat{\sigma} \ge \sigma} \mathcal{Q}^{(n)}(x^*, \hat{\sigma})$ with
$\nabla f(x_0) = g$. -/
theorem exists_iUnion_quadClass_of_mem_admissibleAngleSet {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {xStar x₀ g : EuclideanSpace ℝ (Fin n)} (hneq : x₀ ≠ xStar)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (hg : ‖g‖ = L)
    (hmem : angle g (x₀ - xStar) ∈ admissibleAngleSet xStar σ L x₀) :
    ∃ f ∈ ⋃ σHat ≥ σ, quadClass xStar σHat, gradient f x₀ = g :=
  (exists_iUnion_quadClass_grad_iff hn hneq hσ hL hg).mpr
    ((mem_admissibleAngleSet_iff hσ hL).mp hmem)

/-- Supremum identity below eq. (24): for $x \in \overline{\mathcal{B}}(x^*, L / \sigma)$
with $\sigma > 0$ and $L > 0$, $\sup \Phi(x) = \tilde{\phi}(x)$. -/
theorem sSup_admissibleAngleSet_eq_phiTilde {n : ℕ}
    {xStar x : EuclideanSpace ℝ (Fin n)} {σ L : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hx : x ∈ Metric.closedBall xStar (L / σ)) :
    sSup (admissibleAngleSet xStar σ L x) = phiTilde xStar σ L x := by
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hσ] at hx
  have hle : gradLowerBound σ xStar x ≤ L := by
    rw [gradLowerBound_def]
    linarith
  have harg : gradLowerBound σ xStar x / L = σ / L * ‖x - xStar‖ := by
    rw [gradLowerBound_def, mul_div_right_comm]
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hset : admissibleAngleSet xStar σ L x = Set.Ico 0 (phiTilde xStar σ L x) := by
      ext θ
      rw [mem_admissibleAngleSet_of_lt hlt, Set.mem_Ico, harg, phiTilde_def]
    have hpos : 0 < phiTilde xStar σ L x := by
      rw [phiTilde_def, ← harg, Real.arccos_pos]
      exact (div_lt_one hL).mpr hlt
    rw [hset, csSup_Ico hpos]
  · have hset : admissibleAngleSet xStar σ L x = {0} := by
      ext θ
      rw [mem_admissibleAngleSet_of_eq heq, Set.mem_singleton_iff]
    rw [hset, csSup_singleton, phiTilde_def, ← harg, heq, div_self hL.ne', Real.arccos_one]

/-- Angle-vector existence helper: whenever $x \in \mathrm{dom}(\varphi)$ satisfies
$\tilde{\phi}_1(x) > 0$, $\tilde{\phi}_2(x) > 0$, and $\varphi(x) > 0$, there exists a vector
$g \in \mathbb{R}^n$ with $\|g\| = L$, $\angle(g, x - x_1^*) < \tilde{\phi}_1(x)$, and
$\angle(-g, x - x_2^*) < \tilde{\phi}_2(x)$. -/
theorem exists_grad_with_strict_angles {n : ℕ}
    {x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    (hx : x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L)
    (hφ₁ : 0 < phiTilde x₁Star σ₁ L x) (hφ₂ : 0 < phiTilde x₂Star σ₂ L x)
    (hgap : 0 < varphiGap x₁Star x₂Star σ₁ σ₂ L x) :
    ∃ g : EuclideanSpace ℝ (Fin n), ‖g‖ = L ∧
      angle g (x - x₁Star) < phiTilde x₁Star σ₁ L x ∧
      angle (-g) (x - x₂Star) < phiTilde x₂Star σ₂ L x := by
  rcases (mem_validDomain_iff.mp hx) with ⟨⟨hx1_ball, hx2_ball⟩, hx1, hx2⟩
  set u : EuclideanSpace ℝ (Fin n) := unitDir x₁Star x
  set w : EuclideanSpace ℝ (Fin n) := -unitDir x₂Star x
  set φ₁ : ℝ := phiTilde x₁Star σ₁ L x
  set φ₂ : ℝ := phiTilde x₂Star σ₂ L x
  set ψ : ℝ := psiAngle x₁Star x₂Star x
  have hu_norm : ‖u‖ = 1 := norm_unitDir hx1
  have hw_norm : ‖w‖ = 1 := by rw [norm_neg]; exact norm_unitDir hx2
  have hd1 : 0 < ‖x - x₁Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hd2 : 0 < ‖x - x₂Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
  have hψ_eq : ψ = angle u w := psiAngle_eq_angle_unitDir_neg hne hx1 hx2
  have hψ_nn : 0 ≤ ψ := by rw [hψ_eq]; exact angle_nonneg u w
  have hφ₁_le : φ₁ ≤ Real.pi / 2 := (phiTilde_mem_Icc hσ₁ hL hx1_ball).2
  have hφ₂_le : φ₂ ≤ Real.pi / 2 := (phiTilde_mem_Icc hσ₂ hL hx2_ball).2
  have hψ_lt_sum : ψ < φ₁ + φ₂ := by
    rw [varphiGap_def] at hgap
    linarith
  have hψ_lt_pi : ψ < Real.pi := by linarith
  have hangle_g1 : ∀ v : EuclideanSpace ℝ (Fin n),
      angle (L • v) (x - x₁Star) = angle v u := fun v ↦ by
    rw [← norm_smul_unitDir hx1, angle_smul_left_of_pos _ _ hL,
      angle_smul_right_of_pos _ _ hd1]
  have hangle_g2 : ∀ v : EuclideanSpace ℝ (Fin n),
      angle (-(L • v)) (x - x₂Star) = angle v w := fun v ↦ by
    have hneg2 : -(x - x₂Star) = ‖x - x₂Star‖ • w := by
      simp only [w, smul_neg, norm_smul_unitDir hx2]
    calc angle (-(L • v)) (x - x₂Star)
        = angle (-(L • v)) (-(-(x - x₂Star))) := by rw [neg_neg]
      _ = angle (L • v) (-(x - x₂Star)) := angle_neg_neg _ _
      _ = angle (L • v) (‖x - x₂Star‖ • w) := by rw [hneg2]
      _ = angle v w := by
          rw [angle_smul_left_of_pos _ _ hL, angle_smul_right_of_pos _ _ hd2]
  rcases eq_or_lt_of_le hψ_nn with hψ0 | hψ_pos
  · refine ⟨L • u, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hL.le, hu_norm, mul_one]
    · rw [hangle_g1, angle_self (by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm)]
      exact hφ₁
    · rw [hangle_g2, ← hψ_eq, ← hψ0]
      exact hφ₂
  · let a : ℝ := max 0 (ψ - φ₂)
    let b : ℝ := min φ₁ ψ
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨hφ₁, by linarith⟩, ⟨hψ_pos, by linarith⟩⟩
    let θ : ℝ := (a + b) / 2
    have hθ_nn : 0 ≤ θ := by
      have ha : 0 ≤ a := le_max_left 0 (ψ - φ₂)
      dsimp only [θ]
      linarith
    have hθ_lt_φ₁ : θ < φ₁ := by
      have hb : b ≤ φ₁ := min_le_left φ₁ ψ
      dsimp only [θ]
      linarith
    have hθ_lt_ψ : θ < ψ := by
      have hb : b ≤ ψ := min_le_right φ₁ ψ
      dsimp only [θ]
      linarith
    have hψ_sub_lt_φ₂ : ψ - θ < φ₂ := by
      have ha : ψ - φ₂ ≤ a := le_max_right 0 (ψ - φ₂)
      dsimp only [θ]
      linarith
    have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_lt_pi
    have huw : ⟪u, w⟫_ℝ = Real.cos ψ := by
      rw [hψ_eq, cos_angle, hu_norm, hw_norm, mul_one, div_one]
    let p : EuclideanSpace ℝ (Fin n) := w - Real.cos ψ • u
    have hpu : ⟪p, u⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm,
        real_inner_comm, huw]
      ring
    have hp_norm_sq : ‖p‖ ^ 2 = Real.sin ψ ^ 2 := by
      rw [norm_sub_sq_real, hw_norm, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, real_inner_comm, huw, Real.sin_sq]
      ring
    have hp_norm : ‖p‖ = Real.sin ψ := by
      nlinarith [norm_nonneg p, hsin_pos]
    let e₂ : EuclideanSpace ℝ (Fin n) := (Real.sin ψ)⁻¹ • p
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hp_norm,
        inv_mul_cancel₀ hsin_pos.ne']
    have he₂u : ⟪e₂, u⟫_ℝ = 0 := by
      rw [real_inner_smul_left, hpu, mul_zero]
    have hw_decomp : w = Real.cos ψ • u + Real.sin ψ • e₂ := by
      simp only [e₂, p, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
      abel
    let v : EuclideanSpace ℝ (Fin n) := Real.cos θ • u + Real.sin θ • e₂
    have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have hvv := inner_orthonormal_comb hu_norm he₂_norm he₂u
        (Real.cos θ) (Real.sin θ) (Real.cos θ) (Real.sin θ)
      have hpyth := Real.cos_sq_add_sin_sq θ
      dsimp only [v]
      linarith
    have hv_norm : ‖v‖ = 1 := by
      nlinarith [norm_nonneg v]
    have hvu : angle v u = θ := by
      apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨hθ_nn, by linarith⟩
      rw [cos_angle, hv_norm, hu_norm, mul_one, div_one]
      simpa [v] using inner_orthonormal_comb hu_norm he₂_norm he₂u (Real.cos θ) (Real.sin θ) 1 0
    have hvw : angle v w = ψ - θ := by
      apply Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith, by linarith⟩
      rw [cos_angle, hv_norm, hw_norm, mul_one, div_one, hw_decomp]
      have hinner := inner_orthonormal_comb hu_norm he₂_norm he₂u
        (Real.cos θ) (Real.sin θ) (Real.cos ψ) (Real.sin ψ)
      dsimp only [v]
      rw [hinner, Real.cos_sub]
      ring
    refine ⟨L • v, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hL.le, hv_norm, mul_one]
    · rw [hangle_g1, hvu]
      exact hθ_lt_φ₁
    · rw [hangle_g2, hvw]
      exact hψ_sub_lt_φ₂

/-- Every point in the inner approximation $\mathcal{M}_\downarrow$ is realized by a pair of
strongly convex quadratic functions in $\mathcal{F}_{\mathcal{Q}}(x)$ for every $n \ge 1$. -/
theorem quadPairs_nonempty_of_mem_innerApprox {n : ℕ} [NeZero n]
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ innerApprox x₁Star x₂Star σ₁ σ₂ L) :
    (quadPairs x₁Star x₂Star σ₁ σ₂ L x).Nonempty := by
  rcases (mem_innerApprox_iff.mp hx) with hstrict | htan
  · rcases (mem_strictAngleSet_iff.mp hstrict) with ⟨hx_dom, hlt⟩
    rcases (mem_validDomain_iff.mp hx_dom) with ⟨⟨hx1_ball, hx2_ball⟩, hx1, hx2⟩
    have hd1 : 0 < ‖x - x₁Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hd2 : 0 < ‖x - x₂Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
    have hψ_eq : psiAngle x₁Star x₂Star x = angle (unitDir x₁Star x) (-unitDir x₂Star x) :=
      psiAngle_eq_angle_unitDir_neg hne hx1 hx2
    by_cases hn2 : 2 ≤ n
    · have hφ₁_mem := phiTilde_mem_Icc hσ₁ hL hx1_ball
      have hφ₂_mem := phiTilde_mem_Icc hσ₂ hL hx2_ball
      have hψ_nn : 0 ≤ psiAngle x₁Star x₂Star x := (psiAngle_mem_Icc hne hx1 hx2).1
      have hsynth : ∀ g : EuclideanSpace ℝ (Fin n), ‖g‖ = L →
          angle g (x - x₁Star) ∈
            ({0} : Set ℝ) ∪ Set.Ico 0 (Real.arccos (σ₁ / L * ‖x - x₁Star‖)) →
          angle (-g) (x - x₂Star) ∈
            ({0} : Set ℝ) ∪ Set.Ico 0 (Real.arccos (σ₂ / L * ‖x - x₂Star‖)) →
          (quadPairs x₁Star x₂Star σ₁ σ₂ L x).Nonempty := by
        intro g hg h1 h2
        obtain ⟨f₁, hf₁, hg₁⟩ :=
          (exists_iUnion_quadClass_grad_iff hn2 hx1 hσ₁ hL hg).mpr ⟨hx1_ball, h1⟩
        have hng : ‖-g‖ = L := by rw [norm_neg]; exact hg
        obtain ⟨f₂, hf₂, hg₂⟩ :=
          (exists_iUnion_quadClass_grad_iff hn2 hx2 hσ₂ hL hng).mpr ⟨hx2_ball, h2⟩
        simp only [Set.mem_iUnion, exists_prop] at hf₁ hf₂
        refine ⟨(f₁, f₂), hf₁, hf₂, ?_, ?_, ?_⟩
        · rw [hg₁, hg₂, neg_neg]
        · rw [hg₁, hg₂, norm_neg]
        · rw [hg₁, hg]
      rcases eq_or_lt_of_le hφ₁_mem.1 with hφ₁0 | hφ₁_pos
      · let g : EuclideanSpace ℝ (Fin n) := L • unitDir x₁Star x
        have hg : ‖g‖ = L := by
          rw [norm_smul, Real.norm_of_nonneg hL.le, norm_unitDir hx1, mul_one]
        have hang1 : angle g (x - x₁Star) = 0 := by
          rw [← norm_smul_unitDir hx1, angle_smul_left_of_pos _ _ hL,
            angle_smul_right_of_pos _ _ hd1,
            angle_self (by intro h; have := norm_unitDir hx1; rw [h, norm_zero] at this
                           norm_num at this)]
        have hang2 : angle (-g) (x - x₂Star) = psiAngle x₁Star x₂Star x := by
          have hneg2 : -(x - x₂Star) = ‖x - x₂Star‖ • (-unitDir x₂Star x) := by
            simp [smul_neg, norm_smul_unitDir hx2]
          calc angle (-g) (x - x₂Star)
              = angle (-g) (-(-(x - x₂Star))) := by rw [neg_neg]
            _ = angle g (-(x - x₂Star)) := angle_neg_neg _ _
            _ = angle (L • unitDir x₁Star x) (‖x - x₂Star‖ • (-unitDir x₂Star x)) := by
                rw [hneg2]
            _ = angle (unitDir x₁Star x) (-unitDir x₂Star x) := by
                rw [angle_smul_left_of_pos _ _ hL, angle_smul_right_of_pos _ _ hd2]
            _ = psiAngle x₁Star x₂Star x := hψ_eq.symm
        refine hsynth g hg (Or.inl hang1) (Or.inr ⟨angle_nonneg _ _, ?_⟩)
        rw [hang2, ← phiTilde_def]
        linarith
      · rcases eq_or_lt_of_le hφ₂_mem.1 with hφ₂0 | hφ₂_pos
        · let g : EuclideanSpace ℝ (Fin n) := -(L • unitDir x₂Star x)
          have hg : ‖g‖ = L := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg hL.le, norm_unitDir hx2, mul_one]
          have hang2 : angle (-g) (x - x₂Star) = 0 := by
            rw [show -g = L • unitDir x₂Star x by simp [g], ← norm_smul_unitDir hx2,
              angle_smul_left_of_pos _ _ hL, angle_smul_right_of_pos _ _ hd2,
              angle_self (by intro h; have := norm_unitDir hx2; rw [h, norm_zero] at this
                             norm_num at this)]
          have hang1 : angle g (x - x₁Star) = psiAngle x₁Star x₂Star x := by
            calc angle g (x - x₁Star)
                = angle (L • (-unitDir x₂Star x)) (‖x - x₁Star‖ • unitDir x₁Star x) := by
                    simp [g, smul_neg, norm_smul_unitDir hx1]
              _ = angle (-unitDir x₂Star x) (unitDir x₁Star x) := by
                    rw [angle_smul_left_of_pos _ _ hL, angle_smul_right_of_pos _ _ hd1]
              _ = angle (unitDir x₁Star x) (-unitDir x₂Star x) := angle_comm _ _
              _ = psiAngle x₁Star x₂Star x := hψ_eq.symm
          refine hsynth g hg (Or.inr ⟨angle_nonneg _ _, ?_⟩) (Or.inl hang2)
          rw [hang1, ← phiTilde_def]
          linarith
        · have hgap : 0 < varphiGap x₁Star x₂Star σ₁ σ₂ L x := by
            rw [varphiGap_def]
            linarith
          obtain ⟨g, hg, h1, h2⟩ :=
            exists_grad_with_strict_angles hne hσ₁ hσ₂ hL hx_dom hφ₁_pos hφ₂_pos hgap
          exact hsynth g hg
            (Or.inr ⟨angle_nonneg _ _, by simpa [phiTilde_def] using h1⟩)
            (Or.inr ⟨angle_nonneg _ _, by simpa [phiTilde_def] using h2⟩)
    · have hn1 : n = 1 := by
        have hpos := Nat.pos_of_ne_zero (NeZero.ne n)
        omega
      subst hn1
      set u : EuclideanSpace ℝ (Fin 1) := unitDir x₁Star x
      set w : EuclideanSpace ℝ (Fin 1) := -unitDir x₂Star x
      have hu_norm : ‖u‖ = 1 := norm_unitDir hx1
      have hw_norm : ‖w‖ = 1 := by rw [norm_neg]; exact norm_unitDir hx2
      have htail0 : ∀ z : EuclideanSpace ℝ (Fin 1), tailVec z = 0 := by
        intro z
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        simp [hi]
      have hu0_sq : (u 0) ^ 2 = 1 := by
        have h := norm_sq_eq_first_sq_add_tailVec_sq u
        rw [hu_norm, htail0 u, norm_zero] at h
        linarith
      have hw0_sq : (w 0) ^ 2 = 1 := by
        have h := norm_sq_eq_first_sq_add_tailVec_sq w
        rw [hw_norm, htail0 w, norm_zero] at h
        linarith
      have huw : ⟪u, w⟫_ℝ = u 0 * w 0 := by
        simp [PiLp.inner_apply, mul_comm]
      have huw_sq : ⟪u, w⟫_ℝ ^ 2 = 1 := by
        rw [huw]
        nlinarith
      have huw_one : ⟪u, w⟫_ℝ = 1 := by
        rcases sq_eq_one_iff.mp huw_sq with h1 | hm1
        · exact h1
        · exfalso
          have hcos : Real.cos (psiAngle x₁Star x₂Star x) = Real.cos Real.pi := by
            rw [hψ_eq, cos_angle, hu_norm, hw_norm, mul_one, div_one, hm1, Real.cos_pi]
          have hpi : psiAngle x₁Star x₂Star x = Real.pi :=
            Real.injOn_cos (psiAngle_mem_Icc hne hx1 hx2)
              ⟨Real.pi_pos.le, le_rfl⟩ hcos
          have hφ₁_le := (phiTilde_mem_Icc hσ₁ hL hx1_ball).2
          have hφ₂_le := (phiTilde_mem_Icc hσ₂ hL hx2_ball).2
          linarith
      have hu_eq_w : u = w := by
        have hsq : ‖u - w‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hu_norm, hw_norm, huw_one]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      let s₁ : ℝ := L / ‖x - x₁Star‖
      let s₂ : ℝ := L / ‖x - x₂Star‖
      have hs₁ : σ₁ ≤ s₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hσ₁] at hx1_ball
        rw [le_div_iff₀ hd1]
        linarith
      have hs₂ : σ₂ ≤ s₂ := by
        rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hσ₂] at hx2_ball
        rw [le_div_iff₀ hd2]
        linarith
      let f₁ := quadFun (s₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-(s₁ • x₁Star)) 0
      let f₂ := quadFun (s₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-(s₂ • x₂Star)) 0
      have hg₁ : gradient f₁ x = L • u := by
        rw [gradient_isotropic, ← norm_smul_unitDir hx1, smul_smul,
          div_mul_cancel₀ _ hd1.ne']
      have hg₂ : gradient f₂ x = -(L • u) := by
        rw [gradient_isotropic, ← norm_smul_unitDir hx2, smul_smul,
          div_mul_cancel₀ _ hd2.ne', hu_eq_w]
        simp [w]
      refine ⟨(f₁, f₂), ⟨s₁, hs₁, isotropic_mem_quadClass x₁Star s₁⟩,
        ⟨s₂, hs₂, isotropic_mem_quadClass x₂Star s₂⟩, ?_, ?_, ?_⟩
      · rw [hg₁, hg₂, neg_neg]
      · rw [hg₁, hg₂, norm_neg]
      · rw [hg₁, norm_smul, Real.norm_of_nonneg hL.le, hu_norm, mul_one]
  · rcases (mem_tangentSet_iff.mp htan) with ⟨hd, hd1, hd2⟩
    let v₁ : EuclideanSpace ℝ (Fin n) := x - x₁Star
    let v₂ : EuclideanSpace ℝ (Fin n) := x - x₂Star
    have hv12 : v₁ - v₂ = x₂Star - x₁Star := by simp [v₁, v₂]
    have hinner : ⟪v₁, v₂⟫_ℝ = -(‖v₁‖ * ‖v₂‖) := by
      have hsum : ‖v₁ - v₂‖ = ‖v₁‖ + ‖v₂‖ := by
        rw [hv12, hd, hd1, hd2]
        ring
      have hsq : ‖v₁ - v₂‖ ^ 2 = (‖v₁‖ + ‖v₂‖) ^ 2 := congr_arg (· ^ 2) hsum
      rw [norm_sub_sq_real] at hsq
      linarith
    have hbal : σ₁ • v₁ = -(σ₂ • v₂) := by
      have hsq : ‖σ₁ • v₁ + σ₂ • v₂‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hσ₁.le,
          Real.norm_of_nonneg hσ₂.le, real_inner_smul_left, real_inner_smul_right,
          hinner, hd1, hd2]
        field_simp [hσ₁.ne', hσ₂.ne']
        ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    let f₁ := quadFun (σ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(σ₁ • x₁Star)) 0
    let f₂ := quadFun (σ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(σ₂ • x₂Star)) 0
    have hg₁ : gradient f₁ x = σ₁ • v₁ := gradient_isotropic x₁Star σ₁ x
    have hg₂ : gradient f₂ x = σ₂ • v₂ := gradient_isotropic x₂Star σ₂ x
    refine ⟨(f₁, f₂), ⟨σ₁, le_rfl, isotropic_mem_quadClass x₁Star σ₁⟩,
      ⟨σ₂, le_rfl, isotropic_mem_quadClass x₂Star σ₂⟩, ?_, ?_, ?_⟩
    · rw [hg₁, hg₂, hbal]
    · rw [hg₁, hg₂, hbal, norm_neg]
    · rw [hg₁, norm_smul, Real.norm_of_nonneg hσ₁.le, hd1, mul_div_cancel₀ _ hσ₁.ne']

/-- Proposition 5.3 (`prop: angle sc`): the inner approximation is contained in the potential
solution region, $\mathcal{M}_\downarrow \subseteq \mathcal{M}$, for every dimension $n$. -/
theorem innerApprox_subset_solutionRegion {n : ℕ}
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star)
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 < L) :
    innerApprox x₁Star x₂Star σ₁ σ₂ L ⊆ solutionRegion x₁Star x₂Star σ₁ σ₂ L := by
  have : NeZero n := ⟨by
    intro hn0
    subst hn0
    exact hne (Subsingleton.elim _ _)⟩
  intro x hx
  obtain ⟨⟨f₁, f₂⟩, ⟨s₁, hs₁, hf₁⟩, ⟨s₂, hs₂, hf₂⟩, hgrad, hnorm, hle⟩ :=
    quadPairs_nonempty_of_mem_innerApprox hne hσ₁ hσ₂ hL hx
  refine ⟨f₁, strongConvexClass_mono hs₁
      (quadClass_subset_strongConvexClass (le_trans hσ₁.le hs₁) hf₁),
    f₂, strongConvexClass_mono hs₂
      (quadClass_subset_strongConvexClass (le_trans hσ₂.le hs₂) hf₂),
    hgrad, hnorm, hle⟩

end AdmissibleAnglesAndInnerApprox

end Papers.arxiv_2305_13134
